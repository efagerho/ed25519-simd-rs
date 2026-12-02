(* The common prepare code from the return of the scalar check to the entry
   of the decoder, proved on the core machine: the live-mask test, the loop
   that copies both 32-byte encodings of each lane into the scratch buffer,
   and the call. One permission-checked run reads only the pointer table
   and the encodings, and stores only the copies and the return address. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.Decode Require DecoderBytes.
From Ed25519Simd.VerifyBatch Require EncodingAccess.
Import ListNotations. Local Open Scope Z_scope.
Local Notation text:=CommonBytes.symbol_bytes.

Definition block off n : list BlockWalk.instruction := match decode_block n [(0,text)] off with Some ops=>ops | None=>[] end.
Definition test_block:=Eval vm_compute in block 65 2.
Definition start_block:=Eval vm_compute in block 73 2.
Definition copy_block:=Eval vm_compute in block 78 10.
Definition call_block:=Eval vm_compute in block 122 4.
Lemma blocks : decode_block 2 [(0,text)] 65=Some test_block /\ decode_block 2 [(0,text)] 73=Some start_block /\
 decode_block 10 [(0,text)] 78=Some copy_block /\ decode_block 4 [(0,text)] 122=Some call_block.
Proof. vm_compute;repeat split. Qed.

Lemma load_same s t a : (forall x,a<=x<a+8 -> byte t x=byte s x) -> load 8 t a=load 8 s a.
Proof. intro E;symmetry;apply load_ext;intros k K;symmetry;apply E;lia. Qed.
Lemma aligned32 x b : x mod 32=0 -> (b && negb (x mod 32 =? 0))%bool=false.
Proof. intros ->;apply andb_false_r. Qed.

Section Copy.
Variables (bias stack scratch table:Z) (ptr:nat->bool->Z) (pol:policy).
Local Notation o:=(bias+CommonBytes.address).
Local Notation perm:=(EncodingAccess.permissions bias table ptr).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length text)<=2^64)
 (ro:forall j,(j<length text)%nat -> writable pol (o+Z.of_nat j)=false)
 (scratch_fit:0<=scratch /\ scratch+1024<2^64) (scratch_aligned:scratch mod 32=0)
 (table_fit:0<=table /\ table+128<=2^64)
 (ptr_fit:forall j sig,(j<8)%nat -> 0<=ptr j sig /\ ptr j sig+32<=2^64)
 (stack_fit:8<=stack<2^64)
 (write_scratch:forall x,scratch<=x<scratch+512 -> writable pol x=true)
 (write_slot:forall x,stack-8<=x<stack -> writable pol x=true)
 (ptr_ro:forall j sig x,(j<8)%nat -> ptr j sig<=x<ptr j sig+32 -> writable pol x=false)
 (table_apart:table+128<=scratch \/ scratch+512<=table) (slot_apart:scratch+512<=stack-8 \/ stack<=scratch).

Local Lemma text_length : Z.of_nat (length text)=286.
Proof. reflexivity. Qed.
Local Lemma fetch j : (j<length text)%nat -> G.executable perm (o+Z.of_nat j)=true.
Proof. intro J;apply Permissions.within_spec;unfold PrepareCopies.common;lia. Qed.
Local Lemma read_table x : table<=x<table+128 -> G.readable perm x=true.
Proof. intro X;apply RegionAccess.byte_region with (base:=table) (size:=128);[now left|exact X]. Qed.
Local Lemma read_ptr j sig x : (j<8)%nat -> ptr j sig<=x<ptr j sig+32 -> G.readable perm x=true.
Proof.
 intros J X;apply RegionAccess.byte_region with (base:=ptr j sig) (size:=32);[|exact X].
 right;apply in_flat_map;exists j;split;[apply in_seq;lia|destruct sig;cbn;tauto].
Qed.
(* The encodings lie apart from the scratch copies. *)
Local Lemma ptr_apart j sig : (j<8)%nat -> ptr j sig+32<=scratch \/ scratch+512<=ptr j sig.
Proof.
 intro J;destruct (Z_le_gt_dec (ptr j sig+32) scratch);[now left|];destruct (Z_le_gt_dec (scratch+512) (ptr j sig));[now right|].
 exfalso;specialize (ptr_ro j sig (Z.max (ptr j sig) scratch) J ltac:(lia));rewrite write_scratch in ptr_ro by lia;discriminate.
Qed.

(* The registers at the loop head of iteration [j]. *)
Definition held j c := reg c RBX=scratch /\ reg c RCX=32*Z.of_nat j /\ reg c R15=table+8*Z.of_nat j.

Lemma iteration c j : (j<8)%nat -> loaded c o text -> rip c=w64(o+78) -> held j c ->
 load 8 c (table+8*Z.of_nat j)=ptr j false -> load 8 c (table+64+8*Z.of_nat j)=ptr j true ->
 exists t,G.run perm pol 10 c=Some t /\ rip t=w64(o+(if (S j=?8)%nat then 122 else 78)) /\ held (S j) t /\
 (forall r,r<>RDI -> r<>RSI -> r<>RCX -> r<>R15 -> reg t r=reg c r) /\
 (forall k,0<=k<32 -> byte t (scratch+32*Z.of_nat j+k)=byte c (ptr j false+k) /\
   byte t (scratch+32*Z.of_nat j+256+k)=byte c (ptr j true+k)) /\
 (forall x,~(scratch+32*Z.of_nat j<=x<scratch+32*Z.of_nat j+32) -> ~(scratch+32*Z.of_nat j+256<=x<scratch+32*Z.of_nat j+288) ->
   byte t x=byte c x) /\ (forall z i,(2<=z)%nat -> lane t z i=lane c z i).
Proof.
 intros J Map PC (BX & CX & R15) Key Sig.
 pose proof text_length as Len.
 pose proof (fun x=>read_ptr j false x J) as RK;pose proof (fun x=>read_ptr j true x J) as RS;pose proof read_table as RT.
 replace (table+64+8*Z.of_nat j) with (table+8*Z.of_nat j+64) in Sig by ring.
 pose proof (ptr_fit j false J);pose proof (ptr_fit j true J).
 pose proof (ptr_apart j false J);pose proof (ptr_apart j true J).
 assert (Al:(scratch+32*Z.of_nat j) mod 32=0).
 { rewrite Z.add_mod,scratch_aligned by lia;rewrite Z.mul_comm,Z.mod_mul by lia;reflexivity. }
 assert (Al2:(scratch+32*Z.of_nat j+256) mod 32=0).
 { rewrite Z.add_mod,Al by lia;reflexivity. }
 unfold held.
 symbolic Map fit ro fetch (proj1 (proj2 (proj2 blocks))) using (apply aligned32;first [exact Al|exact Al2]).
 all: try (rewrite PC;f_equal;ring).
 all: try (lazymatch goal with |- forall r:gpr,_ => intros r;destruct r;intros;first [exfalso;congruence|reflexivity] end).
 all: try (lazymatch goal with |- forall j,(j<8)%nat -> _ => fail | |- forall j k,(k<4)%nat -> _ => fail
   | |- _ => intros;sym_eval;reflexivity end).
 - f_equal;destruct (Nat.eqb_spec (S j) 8) as [E|E].
   + replace j with 7%nat by lia;reflexivity.
   + rewrite <-(Z.mod_unique (32*Z.of_nat j+32-256) (2^32) (-1) (32*Z.of_nat j+32-256+2^32)) by lia.
     destruct (Z.eqb_spec (32*Z.of_nat j+32-256+2^32) 0);[lia|reflexivity].
 - intros k K;split;sym_eval;f_equal;ring.
Qed.

Definition cells c := forall i (sig:bool),(i<8)%nat -> load 8 c (table+(if sig then 64 else 0)+8*Z.of_nat i)=ptr i sig.
Local Lemma table_kept s t : cells s -> (forall x,table<=x<table+128 -> byte t x=byte s x) -> cells t.
Proof. intros C E i sig I;rewrite (load_same s t) by (intros x X;apply E;destruct sig;lia);apply C,I. Qed.

(* Rows [j] to 7 are copied by the remaining iterations. *)
Lemma fill fuel : forall j c,(fuel+j=8)%nat -> loaded c o text ->
 rip c=w64(o+(if (j=?8)%nat then 122 else 78)) -> held j c -> cells c ->
 exists t,G.run perm pol (10*fuel) c=Some t /\ rip t=w64(o+122) /\ held 8 t /\
 (forall r,r<>RDI -> r<>RSI -> r<>RCX -> r<>R15 -> reg t r=reg c r) /\
 (forall i (sig:bool) k,(j<=i<8)%nat -> 0<=k<32 ->
   byte t (scratch+32*Z.of_nat i+(if sig then 256 else 0)+k)=byte c (ptr i sig+k)) /\
 (forall x,~(scratch+32*Z.of_nat j<=x<scratch+256) -> ~(scratch+256+32*Z.of_nat j<=x<scratch+512) -> byte t x=byte c x).
Proof.
 induction fuel as [|fuel IH];intros j c Left Map PC Held Cells.
 - replace j with 8%nat in * by lia;exists c;split;[reflexivity|].
   split;[exact PC|split;[exact Held|split;[intros;reflexivity|split;[intros;lia|intros;reflexivity]]]].
 - assert (J:(j<8)%nat) by lia;rewrite (proj2 (Nat.eqb_neq j 8) ltac:(lia)) in PC.
   replace (10*S fuel)%nat with (10+10*fuel)%nat by lia.
   pose proof (Cells j false J) as C0;pose proof (Cells j true J) as C1;rewrite Z.add_0_r in C0.
   destruct (iteration c j J Map PC Held C0 C1) as (u & Run & At & Regs & Same & Rows & Rest & _).
   assert (Cu:cells u) by (apply (table_kept c u Cells);intros x X;apply Rest;lia).
   destruct (IH (S j) u ltac:(lia) (run_loaded _ _ _ _ _ _ _ Run Map ro) At Regs Cu)
     as (t & Tail & End & Final & Same' & Rows' & Rest').
   exists t;split;[exact (Permissions.run_append _ _ _ _ _ _ _ Run Tail)|].
   split;[exact End|split;[exact Final|split;[|split]]].
   + intros r A B C D;rewrite Same' by assumption;apply Same;assumption.
   + intros i sig k I K;destruct (Nat.eq_dec i j) as [->|Later].
     * rewrite Rest' by (destruct sig;lia);destruct (Rows k K) as [R0 R1];destruct sig;
       [replace (scratch+32*Z.of_nat j+256+k) with (scratch+32*Z.of_nat j+256+k) by ring;exact R1|rewrite Z.add_0_r;exact R0].
     * rewrite Rows' by lia;pose proof (ptr_fit i sig ltac:(lia));pose proof (ptr_apart i sig ltac:(lia)).
       apply Rest;lia.
   + intros x X Y;rewrite Rest' by lia;apply Rest;lia.
Qed.

(* 65: the live test, the mask in R14 and the loop counter. *)
Lemma enter c : loaded c o text -> rip c=w64(o+65) -> 0<reg c RAX<2^32 ->
 exists t,G.run perm pol 4 c=Some t /\ rip t=w64(o+78) /\ reg t R14=reg c RAX /\ reg t RCX=0 /\
 (forall r,r<>R14 -> r<>RCX -> reg t r=reg c r) /\ (forall x,byte t x=byte c x) /\ (forall z i,lane t z i=lane c z i).
Proof.
 intros Map PC AX;pose proof text_length as Len.
 change 4%nat with (2+2)%nat.
 symbolic_then Map fit ro fetch (proj1 blocks).
 intros Run1 Map1.
 symbolic Map1 fit ro fetch (proj1 (proj2 blocks)).
 all: try (rewrite PC;f_equal;ring).
 all: try (lazymatch goal with |- forall r:gpr,_ => intros r;destruct r;intros;first [exfalso;congruence|reflexivity] end).
 all: try (lazymatch goal with |- forall j,(j<8)%nat -> _ => fail | |- forall j k,(k<4)%nat -> _ => fail
   | |- _ => intros;sym_eval;reflexivity end).
Qed.

(* 122: the decoder arguments and the call. *)
Lemma call c : loaded c o text -> rip c=w64(o+122) -> reg c RBX=scratch -> reg c RSP=stack ->
 exists t,G.run perm pol 4 c=Some t /\ rip t=w64(bias+DecoderBytes.address) /\ reg t RSP=stack-8 /\
 load 8 t (stack-8)=w64(o+142) /\ reg t RDI=scratch+1024 /\ reg t RSI=scratch /\ reg t RDX=2 /\
 (forall r,r<>RSP -> r<>RDI -> r<>RSI -> r<>RDX -> reg t r=reg c r) /\
 (forall x,~(stack-8<=x<stack) -> byte t x=byte c x) /\ (forall z i,lane t z i=lane c z i).
Proof.
 intros Map PC BX SP;pose proof text_length as Len.
 symbolic Map fit ro fetch (proj2 (proj2 (proj2 blocks))).
 all: try (rewrite PC;f_equal;ring).
 all: try (lazymatch goal with |- forall r:gpr,_ => intros r;destruct r;intros;first [exfalso;congruence|reflexivity] end).
 all: try (lazymatch goal with |- forall j,(j<8)%nat -> _ => fail | |- forall j k,(k<4)%nat -> _ => fail
   | |- _ => intros;sym_eval;reflexivity end).
 f_equal;unfold CommonBytes.address,DecoderBytes.address;lia.
Qed.

(* From the scalar return with a live mask to the decoder entry: both
   encodings of every lane are in the scratch buffer, the stack holds the
   return to common+142, and nothing else is stored. *)
Theorem copy c : loaded c o text -> rip c=w64(o+65) -> reg c RSP=stack -> reg c RBX=scratch -> reg c R15=table ->
 0<reg c RAX<2^32 -> cells c ->
 exists t,G.run perm pol 88 c=Some t /\ rip t=w64(bias+DecoderBytes.address) /\ reg t RSP=stack-8 /\
 load 8 t (stack-8)=w64(o+142) /\ reg t RDI=scratch+1024 /\ reg t RSI=scratch /\ reg t RDX=2 /\
 reg t R14=reg c RAX /\ reg t R15=table+64 /\
 (forall r,r<>RSP -> r<>RDI -> r<>RSI -> r<>RDX -> r<>RCX -> r<>R14 -> r<>R15 -> reg t r=reg c r) /\
 (forall j (sig:bool) k,(j<8)%nat -> 0<=k<32 -> byte t (scratch+32*Z.of_nat j+(if sig then 256 else 0)+k)=byte c (ptr j sig+k)) /\
 (forall x,~(scratch<=x<scratch+512) -> ~(stack-8<=x<stack) -> byte t x=byte c x).
Proof.
 intros Map PC SP BX R15 AX Cells.
 destruct (enter c Map PC AX) as (u & X1 & PC1 & R14_1 & CX1 & G1 & B1 & _).
 pose proof (run_loaded _ _ _ _ _ _ _ X1 Map ro) as Map1.
 assert (Cu:cells u) by (apply (table_kept c u Cells);intros x X;apply B1).
 destruct (fill 8 0 u eq_refl Map1 PC1 ltac:(unfold held;rewrite (G1 RBX),(G1 State.R15) by discriminate;rewrite BX,R15,CX1;cbn [Z.of_nat];split;[|split];ring) Cu)
   as (v & X2 & PC2 & (BX2 & CX2 & R15_2) & G2 & Rows & Rest).
 pose proof (run_loaded _ _ _ _ _ _ _ X2 Map1 ro) as Map2.
 destruct (call v Map2 PC2 BX2 ltac:(rewrite G2,G1 by discriminate;exact SP))
   as (t & X3 & PC3 & SP3 & Ret3 & DI3 & SI3 & DX3 & G3 & B3 & _).
 exists t;split.
 { change 88%nat with (4+(10*8+4))%nat.
   exact (Permissions.run_append _ _ _ _ _ _ _ X1 (Permissions.run_append _ _ _ _ _ _ _ X2 X3)). }
 split;[exact PC3|split;[exact SP3|split;[exact Ret3|split;[exact DI3|split;[exact SI3|split;[exact DX3|]]]]]].
 split;[rewrite G3,G2 by discriminate;exact R14_1|].
 split;[rewrite G3 by discriminate;rewrite R15_2;cbn [Z.of_nat];ring|].
 split;[intros r A B C D E F H;rewrite G3,G2,G1 by assumption;reflexivity|].
 split.
 - intros j sig k J K;pose proof (ptr_fit j sig J);pose proof (ptr_apart j sig J).
   rewrite B3 by (destruct sig;lia);rewrite Rows by (cbn [Z.of_nat];lia);apply B1.
 - intros x X Y;rewrite B3,Rest by (cbn [Z.of_nat];lia);apply B1.
Qed.
End Copy.
