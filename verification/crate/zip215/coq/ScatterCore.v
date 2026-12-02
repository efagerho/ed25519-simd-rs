(* The 58-byte scatter routine on the core machine, for every record: it
   returns through RET at the caller's stack pointer and stores only into
   the RDX bytes at RSI, whatever the count and the indices it reads. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions.
From Ed25519Simd.Zip215 Require Caller.
Import ListNotations. Local Open Scope Z_scope.

Definition code := Eval vm_compute in Caller.image (fun _=>0) Caller.Scatter.
Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition start := Eval vm_compute in block 0 3.
Definition clear := Eval vm_compute in block 10 3.
Definition guard := Eval vm_compute in block 18 3.
Definition body := Eval vm_compute in block 28 7.
Definition success := Eval vm_compute in block 49 2.
Definition failure := Eval vm_compute in block 55 2.
Lemma blocks : decode_block 3 [(0,code)] 0=Some start /\ decode_block 3 [(0,code)] 10=Some clear /\
 decode_block 3 [(0,code)] 18=Some guard /\ decode_block 7 [(0,code)] 28=Some body /\
 decode_block 2 [(0,code)] 49=Some success /\ decode_block 2 [(0,code)] 55=Some failure.
Proof. vm_compute;repeat split. Qed.

(* From its first byte, under permissions that fetch the symbol and read the
   80-byte record at RDI and the return slot, and a store policy that allows
   the output: the routine returns, and every byte outside the output keeps
   its entry value. *)
Definition returns (text:list Z) := forall perm pol o c,
 let meta:=reg c RDI in let out:=reg c RSI in let len:=reg c RDX in let top:=reg c RSP in
 loaded c o text -> 0<=o /\ o+Z.of_nat(length text)<=2^64 -> rip c=w64 o ->
 (forall j,(j<length text)%nat -> writable pol (o+Z.of_nat j)=false /\ G.executable perm (o+Z.of_nat j)=true) ->
 meta+80<=2^64 -> top+8<=2^64 -> out+len<=2^64 ->
 (forall x,meta<=x<meta+80 -> G.readable perm x=true) -> (forall x,top<=x<top+8 -> G.readable perm x=true) ->
 (forall x,out<=x<out+len -> writable pol x=true) ->
 exists n t,G.run perm pol n c=Some t /\ reg t RSP=w64(top+8) /\ rip t=load 8 t top /\
   forall x,~(out<=x<out+len) -> byte t x=byte c x.

Section Scatter.
Variables (perm:G.permissions) (pol:policy) (o meta out len top:Z).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (record:0<=meta /\ meta+80<=2^64) (slot:0<=top /\ top+8<=2^64) (array:0<=out /\ 0<=len<2^64 /\ out+len<=2^64)
 (read_record:forall x,meta<=x<meta+80 -> G.readable perm x=true)
 (read_slot:forall x,top<=x<top+8 -> G.readable perm x=true)
 (write_array:forall x,out<=x<out+len -> writable pol x=true).

Definition count s := load 8 s (meta+72).
Definition index s j := load 8 s (meta+Z.of_nat j*8+8).
Definition held s j := reg s RDI=meta /\ reg s RSI=out /\ reg s RDX=len /\ reg s RSP=top /\ reg s R8=Z.of_nat j.
Definition kept s t := forall x,~(out<=x<out+len) -> byte t x=byte s x.
Definition exits s t := reg t RSP=w64(top+8) /\ rip t=load 8 t top /\ kept s t.
Definition finishes s := exists n t,G.run perm pol n s=Some t /\ exits s t.

Lemma ends s (good:bool) : loaded s o code -> rip s=w64(o+(if good then 49 else 55)) -> reg s RSP=top ->
 exists t,G.run perm pol 2 s=Some t /\ exits s t.
Proof.
 intros Map PC SP;unfold exits,kept;destruct good.
 - symbolic Map fit ro fetch (proj1(proj2(proj2(proj2(proj2 blocks))))).
   all: try (intros x _;sym_eval;reflexivity).
 - symbolic Map fit ro fetch (proj2(proj2(proj2(proj2(proj2 blocks))))).
   all: try (intros x _;sym_eval;reflexivity).
Qed.

Lemma after s n u : G.run perm pol n s=Some u -> kept s u -> finishes u -> finishes s.
Proof.
 intros First K (k & t & Rest & SP & PC & K');exists (n+k)%nat,t.
 split;[exact (Permissions.run_append _ _ _ _ _ _ _ First Rest)|].
 split;[exact SP|split;[exact PC|intros x X;rewrite K',K by exact X;reflexivity]].
Qed.
Lemma ending s (good:bool) : loaded s o code -> rip s=w64(o+(if good then 49 else 55)) -> reg s RSP=top -> finishes s.
Proof. intros Map PC SP;destruct (ends s good Map PC SP) as (t & Run & R);exists 2%nat,t;exact (conj Run R). Qed.

Lemma refused s j : (j<8)%nat -> loaded s o code -> rip s=w64(o+18) -> held s j -> len<=index s j -> finishes s.
Proof.
 intros J Map PC (DI & SI & DX & SP & R8') Out;unfold index in Out.
 assert (Step:exists u,G.run perm pol 3 s=Some u /\ rip u=w64(o+55) /\ reg u RSP=top /\ kept s u).
 { unfold kept;symbolic Map fit ro fetch (proj1(proj2(proj2 blocks)));try (intros x _;sym_eval;reflexivity). }
 destruct Step as (u & Run & At & SP' & K).
 apply (after s 3 u Run K),(ending u false);[exact (run_loaded _ _ _ _ _ _ _ Run Map ro)|exact At|exact SP'].
Qed.

Lemma iteration s j n : (j<n)%nat -> (n<=8)%nat -> loaded s o code -> rip s=w64(o+18) -> held s j ->
 reg s RCX=Z.of_nat n -> 0<=index s j<len ->
 exists t,G.run perm pol 10 s=Some t /\ rip t=w64(o+(if (S j<?n)%nat then 18 else 49)) /\
 held t (S j) /\ reg t RCX=Z.of_nat n /\ kept s t.
Proof.
 intros J N Map PC (DI & SI & DX & SP & R8') CX Idx;unfold index,kept in *.
 change 10%nat with (3+7)%nat.
 destruct (Nat.ltb_spec (S j) n) as [More|Last].
 all: symbolic_then Map fit ro fetch (proj1(proj2(proj2 blocks))).
 all: intros _ M;symbolic M fit ro fetch (proj1(proj2(proj2(proj2 blocks)))).
 all: try (unfold held;sym_eval;repeat split;lia).
 all: intros x X;sym_eval;reflexivity.
Qed.

Lemma loop n : (n<=8)%nat -> forall fuel j s,(fuel+j=n)%nat -> (j<n)%nat -> loaded s o code ->
 rip s=w64(o+18) -> held s j -> reg s RCX=Z.of_nat n -> finishes s.
Proof.
 intros N;induction fuel as [|fuel IH];intros j s Left J Map PC Held CX;[lia|].
 destruct (Z_lt_ge_dec (index s j) len) as [In|Out].
 - destruct (iteration s j n J N Map PC Held CX ltac:(unfold index;split;[apply load8_range|exact In]))
     as (u & Run & At & Held' & CX' & K).
   apply (after s 10 u Run K);pose proof (run_loaded _ _ _ _ _ _ _ Run Map ro) as M.
   destruct (Nat.ltb_spec (S j) n) as [More|Last].
   + exact (IH (S j) u ltac:(lia) More M At Held' CX').
   + apply (ending u true M At),Held'.
 - exact (refused s j ltac:(lia) Map PC Held ltac:(lia)).
Qed.

Lemma entry s : loaded s o code -> rip s=w64 o -> reg s RDI=meta -> reg s RSI=out -> reg s RDX=len ->
 reg s RSP=top -> finishes s.
Proof.
 intros Map PC DI SI DX SP;pose proof (load8_range s (meta+72)) as Range.
 destruct (Z_lt_ge_dec 8 (count s)) as [Big|Small];unfold count in *.
 - assert (Step:exists u,G.run perm pol 3 s=Some u /\ rip u=w64(o+55) /\ reg u RSP=top /\ kept s u).
   { unfold kept;symbolic Map fit ro fetch (proj1 blocks);try (intros x _;sym_eval;reflexivity). }
   destruct Step as (u & Run & At & SP' & K).
   apply (after s 3 u Run K),(ending u false);[exact (run_loaded _ _ _ _ _ _ _ Run Map ro)|exact At|exact SP'].
 - destruct (Z.eq_dec (load 8 s (meta+72)) 0) as [Zero|Some'].
   + assert (Step:exists u,G.run perm pol 6 s=Some u /\ rip u=w64(o+49) /\ reg u RSP=top /\ kept s u).
     { unfold kept;change 6%nat with (3+3)%nat.
       symbolic_then Map fit ro fetch (proj1 blocks).
       intros _ M;symbolic M fit ro fetch (proj1(proj2 blocks));try (intros x _;sym_eval;reflexivity). }
     destruct Step as (u & Run & At & SP' & K).
     apply (after s 6 u Run K),(ending u true);[exact (run_loaded _ _ _ _ _ _ _ Run Map ro)|exact At|exact SP'].
   + set (n:=Z.to_nat (load 8 s (meta+72))).
     assert (Step:exists u,G.run perm pol 6 s=Some u /\ rip u=w64(o+18) /\ held u 0 /\
       reg u RCX=Z.of_nat n /\ kept s u).
     { unfold kept,held,n;rewrite Z2Nat.id by lia;change 6%nat with (3+3)%nat.
       symbolic_then Map fit ro fetch (proj1 blocks).
       intros _ M;symbolic M fit ro fetch (proj1(proj2 blocks)).
       all: try match goal with |- rip ?S=w64(o+10) =>
         assert (B:negb ((w64 (load 8 s (meta+72)-8)=?0) || (load 8 s (meta+72)<?8))=false)
           by (destruct (Z.eq_dec (load 8 s (meta+72)) 8) as [E|E];[rewrite E;reflexivity|
               rewrite (proj2 (Z.ltb_lt _ 8)) by lia;rewrite orb_true_r;reflexivity]);
         subst S;rewrite rip_with_pc,B;reflexivity end.
       all: try (intros x _;sym_eval;reflexivity).
       all: try (sym_eval;repeat split;lia). }
     destruct Step as (u & Run & At & Held & CX & K).
     apply (after s 6 u Run K),(loop n ltac:(unfold n;lia) n 0 u ltac:(lia) ltac:(unfold n;lia)
       (run_loaded _ _ _ _ _ _ _ Run Map ro) At Held CX).
Qed.
End Scatter.

Theorem returned : returns code.
Proof.
 intros perm pol o c meta out len top Map Fit PC Text Record Slot Array Reads Ret Writes.
 destruct (entry perm pol o meta out len top Fit (fun j J=>proj1 (Text j J)) (fun j J=>proj2 (Text j J))
   ltac:(split;[apply reg_range|exact Record]) ltac:(split;[apply reg_range|exact Slot])
   ltac:(split;[apply reg_range|split;[apply reg_range|exact Array]]) Reads Ret Writes c Map PC eq_refl eq_refl eq_refl eq_refl)
   as (n & t & Run & SP & At & K).
 exists n,t;split;[exact Run|split;[exact SP|split;[exact At|exact K]]].
Qed.
