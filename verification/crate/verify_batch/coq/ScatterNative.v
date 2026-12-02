(* The 58-byte scatter routine on the core machine. It reads the active
   count, eight indices and eight flag bytes from an 80-byte record and
   writes one byte per active lane to the output array: the lane's flag
   ANDed with the lane's bit of the mask in EAX. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions.
From Ed25519Simd.Zip215 Require ScatterBytes.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=Zip215.ScatterBytes.symbol_bytes.

Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition start := Eval vm_compute in block 0 3.
Definition clear := Eval vm_compute in block 10 3.
Definition guard := Eval vm_compute in block 18 3.
Definition body := Eval vm_compute in block 28 7.
Definition success := Eval vm_compute in block 49 2.
Lemma blocks : decode_block 3 [(0,code)] 0=Some start /\ decode_block 3 [(0,code)] 10=Some clear /\
 decode_block 3 [(0,code)] 18=Some guard /\ decode_block 7 [(0,code)] 28=Some body /\
 decode_block 2 [(0,code)] 49=Some success.
Proof. vm_compute;repeat split. Qed.

Definition count c meta := load 8 c (meta+72).
Definition index c meta j := load 8 c (meta+Z.of_nat j*8+8).
Definition flag c meta j := byte c (meta+Z.of_nat j).
(* The byte lane [j] receives. *)
Definition value c meta mask j := Z.land (flag c meta j) (mask/2^Z.of_nat j) mod 256.

Lemma low_land a b : Z.land a b mod 256=Z.land (a mod 256) b mod 256.
Proof.
 change 256 with (2^8);rewrite <-!Z.land_ones by lia;apply Z.bits_inj;intro i;rewrite !Z.land_spec.
 destruct (Z.testbit a i),(Z.testbit b i),(Z.testbit (Z.ones 8) i);reflexivity.
Qed.
Lemma low_keep a y : (a-a mod 256+y) mod 256=y mod 256.
Proof.
 rewrite (Z.mod_eq a 256) by lia;replace (a-(a-256*(a/256))+y) with (y+(a/256)*256) by ring.
 apply Z.mod_add;lia.
Qed.

Section Scatter.
Variables (perm:G.permissions) (pol:policy) (o meta top out len mask:Z).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (record:0<=meta /\ meta+80<=2^64) (slot:0<=top /\ top+16<=2^64) (array:0<=out /\ out+len<=2^64)
 (read_record:forall x,meta<=x<meta+80 -> G.readable perm x=true)
 (read_slot:forall x,top<=x<top+8 -> G.readable perm x=true)
 (write_array:forall x,out<=x<out+len -> writable pol x=true)
 (apart:out+len<=meta \/ meta+80<=out) (apart_slot:out+len<=top \/ top+8<=out)
 (bits:0<=mask<2^32).

Definition held c j := reg c RDI=meta /\ reg c RSI=out /\ reg c RDX=len /\ reg c RSP=top /\ reg c R8=Z.of_nat j.

Lemma iteration c j n m : (j<n)%nat -> (n<=8)%nat -> loaded c o code -> rip c=w64(o+18) -> held c j ->
 reg c RCX=Z.of_nat n -> reg c RAX=m -> 0<=m<2^32 -> 0<=index c meta j<len ->
 exists t,G.run perm pol 10 c=Some t /\ rip t=w64(o+(if (S j<?n)%nat then 18 else 49)) /\
 held t (S j) /\ reg t RCX=Z.of_nat n /\ reg t RAX=m/2 /\
 (forall r,r<>RAX -> r<>R8 -> r<>R9 -> r<>R10 -> reg t r=reg c r) /\
 byte t (out+index c meta j)=Z.land (flag c meta j) m mod 256 /\
 (forall x,x<>out+index c meta j -> byte t x=byte c x).
Proof.
 intros J N Map PC (DI & SI & DX & SP & R8') CX AX Mask Idx;unfold index,flag in *.
 change 10%nat with (3+7)%nat.
 destruct (Nat.ltb_spec (S j) n) as [More|Last].
 all: symbolic_then Map fit ro fetch (proj1(proj2(proj2 blocks))).
 all: intros _ M;symbolic M fit ro fetch (proj1(proj2(proj2(proj2 blocks)))).
 all: try (unfold held;sym_eval;repeat split;lia).
 all: try (apply w64_small;split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
 all: try (intros r A B C D;sym_eval;reflexivity).
 all: try (intros x X;sym_eval;reflexivity).
 all: change (2^8) with 256;rewrite low_keep,low_land,low_keep,byte_byte;apply Z.mod_mod;lia.
Qed.

Lemma shifted j : mask/2^Z.of_nat j/2=mask/2^Z.of_nat (S j) /\ 0<=mask/2^Z.of_nat j<2^32.
Proof.
 split.
 - rewrite Z.div_div by lia;f_equal;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring.
 - split;[apply Z.div_pos;lia|apply (Z.le_lt_trans _ mask);[apply Z.div_le_upper_bound;[lia|]|lia]].
   pose proof (Z.pow_pos_nonneg 2 (Z.of_nat j) ltac:(lia) ltac:(lia));nia.
Qed.

(* The meta record and the return slot lie outside the array, so a lane's
   reads see the bytes they had at entry. *)
Definition record_kept (c t:state) := forall x,meta<=x<meta+80 -> byte t x=byte c x.
Lemma index_kept c t j : (j<8)%nat -> record_kept c t -> index t meta j=index c meta j.
Proof. intros J K;unfold index;apply load_ext;intros k Kk;apply K;cbn in Kk;lia. Qed.
Lemma flag_kept c t j : (j<8)%nat -> record_kept c t -> flag t meta j=flag c meta j.
Proof. intros J K;apply K;lia. Qed.

Definition distinct c n := forall i k,(i<n)%nat -> (k<n)%nat -> index c meta i=index c meta k -> i=k.

Lemma fill n fuel : forall j c,(fuel+j=n)%nat -> (n<=8)%nat -> loaded c o code ->
 rip c=w64(o+(if (j<?n)%nat then 18 else 49)) -> held c j -> reg c RCX=Z.of_nat n -> reg c RAX=mask/2^Z.of_nat j ->
 (forall i,(j<=i<n)%nat -> 0<=index c meta i<len) -> distinct c n ->
 exists t,G.run perm pol (10*fuel) c=Some t /\ rip t=w64(o+49) /\ held t n /\ reg t RCX=Z.of_nat n /\
 (forall r,r<>RAX -> r<>R8 -> r<>R9 -> r<>R10 -> reg t r=reg c r) /\ record_kept c t /\
 (forall i,(j<=i<n)%nat -> byte t (out+index c meta i)=value c meta mask i) /\
 (forall x,(forall i,(j<=i<n)%nat -> x<>out+index c meta i) -> byte t x=byte c x).
Proof.
 induction fuel as [|fuel IH];intros j c Left Eight Map PC Held CX AX Idx Apart.
 - replace j with n in * by lia;rewrite Nat.ltb_irrefl in PC.
   exists c;split;[reflexivity|split;[exact PC|split;[exact Held|split;[exact CX|split;[intros;reflexivity|]]]]].
   split;[intros x _;reflexivity|split;[intros;lia|intros;reflexivity]].
 - assert (J:(j<n)%nat) by lia;rewrite (proj2 (Nat.ltb_lt j n) J) in PC.
   destruct (shifted j) as [Div Range].
   destruct (iteration c j n _ J Eight Map PC Held CX AX Range (Idx j ltac:(lia)))
     as (u & Run & At & Held' & CX' & AX' & Regs & Here & Rest).
   rewrite Div in AX'.
   assert (Keep:record_kept c u).
   { intros x X;apply Rest;specialize (Idx j ltac:(lia));destruct apart;lia. }
   assert (Idx':forall i,(S j<=i<n)%nat -> 0<=index u meta i<len) by
     (intros i I;rewrite (index_kept c u i ltac:(lia) Keep);apply Idx;lia).
   assert (Apart':distinct u n) by
     (intros i k I K E;rewrite !(index_kept c u) in E by (lia||exact Keep);exact (Apart i k I K E)).
   replace (10*S fuel)%nat with (10+10*fuel)%nat by lia.
   destruct (IH (S j) u ltac:(lia) Eight (run_loaded _ _ _ _ _ _ _ Run Map ro) At Held' CX' AX' Idx' Apart')
     as (t & Tail & End & Final & CX'' & Regs' & Keep' & Rows & Others).
   exists t;split;[exact (Permissions.run_append _ _ _ _ _ _ _ Run Tail)|].
   split;[exact End|split;[exact Final|split;[exact CX''|split;[|split;[|split]]]]].
   + intros r A B C D;rewrite Regs' by assumption;apply Regs;assumption.
   + intros x X;rewrite Keep' by exact X;apply Keep,X.
   + intros i I;destruct (Nat.eq_dec i j) as [->|Later].
     * rewrite Others;[unfold value;rewrite Here;reflexivity|].
       intros i I' E;rewrite (index_kept c u i ltac:(lia) Keep) in E.
       assert (i=j) by (apply (Apart i j);lia);lia.
     * rewrite <-(index_kept c u i ltac:(lia) Keep),Rows by lia;unfold value;rewrite (flag_kept c u i ltac:(lia) Keep);reflexivity.
   + intros x X;rewrite Others;[apply Rest,X;lia|].
     intros i I;rewrite (index_kept c u i ltac:(lia) Keep);apply X;lia.
Qed.

Lemma begin c n : loaded c o code -> rip c=w64 o -> reg c RDI=meta -> count c meta=Z.of_nat n -> (0<n<=8)%nat ->
 exists h,G.run perm pol 6 c=Some h /\ rip h=w64(o+18) /\ reg h RCX=Z.of_nat n /\ reg h R8=0 /\
 (forall r,r<>RCX -> r<>R8 -> reg h r=reg c r) /\ (forall x,byte h x=byte c x).
Proof.
 intros Map PC DI Count N;unfold count in Count.
 destruct (Nat.eq_dec n 8) as [Eight|Short].
 2: assert (Wrap:w64 (Z.of_nat n-8)=Z.of_nat n-8+2^64) by (unfold w64,trunc;symmetry;apply (Z.mod_unique_pos _ _ (-1));lia).
 all: change 6%nat with (3+3)%nat;symbolic_then Map fit ro fetch (proj1 blocks).
 all: intros _ M;symbolic M fit ro fetch (proj1(proj2 blocks)).
 all: try (intros r A B;sym_eval;reflexivity);try (intros x;sym_eval;reflexivity).
Qed.

(* A record with [n] active lanes, each index inside the array. *)
Theorem scattered c n : loaded c o code -> rip c=w64 o -> reg c RDI=meta -> reg c RSI=out -> reg c RDX=len ->
 reg c RSP=top -> reg c RAX=mask -> count c meta=Z.of_nat n -> (0<n<=8)%nat ->
 (forall i,(i<n)%nat -> 0<=index c meta i<len) -> distinct c n ->
 exists k t,G.run perm pol k c=Some t /\ rip t=load 8 c top /\ reg t RSP=top+8 /\ reg t RAX=1 /\
 (forall r,r<>RAX -> r<>RCX -> r<>R8 -> r<>R9 -> r<>R10 -> r<>RSP -> reg t r=reg c r) /\
 (forall i,(i<n)%nat -> byte t (out+index c meta i)=value c meta mask i) /\
 (forall x,(forall i,(i<n)%nat -> x<>out+index c meta i) -> byte t x=byte c x).
Proof.
 intros Map PC DI SI DX SP AX Count N Idx Apart.
 destruct (begin c n Map PC DI Count N) as (h & First & At & CX & R8' & Regs0 & Same).
 assert (KeepH:record_kept c h) by (intros x _;apply Same).
 pose proof (run_loaded _ _ _ _ _ _ _ First Map ro) as M2.
 destruct (fill n n 0 h ltac:(lia) ltac:(lia) M2 ltac:(rewrite (proj2 (Nat.ltb_lt 0 n)) by lia;exact At)
   ltac:(unfold held;rewrite !Regs0 by discriminate;repeat split;assumption) CX
   ltac:(change (2^Z.of_nat 0) with 1;rewrite Z.div_1_r,Regs0 by discriminate;exact AX)
   ltac:(intros i I;rewrite (index_kept c h i ltac:(lia) KeepH);apply Idx;lia)
   ltac:(intros i k I K E;rewrite !(index_kept c h) in E by (lia||exact KeepH);exact (Apart i k I K E)))
   as (t & Loop & End & (DI' & SI' & DX' & SP' & R8'') & CX' & Regs & Keep & Rows & Others).
 exists (6+(10*n+2))%nat.
 eapply (run_seq _ _ _ _ _ (fun u=>u=h));[exists h;split;[exact First|reflexivity]|intros u _ ->].
 eapply (run_seq _ _ _ _ _ (fun u=>u=t));[exists t;split;[exact Loop|reflexivity]|intros u _ ->].
 assert (Slot:load 8 t top=load 8 c top).
 { apply load_ext;intros i I;cbn in I;rewrite Others;[apply Same|].
   intros k K;specialize (Idx k ltac:(lia));rewrite (index_kept c h k ltac:(lia) KeepH);destruct apart_slot;lia. }
 symbolic (run_loaded _ _ _ _ _ _ _ Loop M2 ro) fit ro fetch (proj2(proj2(proj2(proj2 blocks)))).
 - intros r A B C D E F;sym_eval;rewrite Regs,Regs0 by assumption;reflexivity.
 - intros i I;sym_eval;rewrite <-(index_kept c h i ltac:(lia) KeepH),Rows by lia;unfold value.
   rewrite (flag_kept c h i ltac:(lia) KeepH);reflexivity.
 - intros x X;sym_eval;rewrite Others;[apply Same|].
   intros i I;rewrite (index_kept c h i ltac:(lia) KeepH);apply X;lia.
Qed.
End Scatter.
