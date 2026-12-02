(* The deferred ladder's 31 remaining digit pairs and the return: the
   counter starts at 31, each round leaves the head of the next one, and the
   last falls through to the epilogue, which restores the six saved
   registers and returns. Compiled as FullLadder.LoopNative. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core Require Access.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Policy Symbolic.
From Machine.core.theory Require Permissions SysV ByteRanges.
From Machine Require Import sym.regions.MemoryGeometry.
From Curve25519.group Require Import Affine Representation DoubleScalar.
From Ed25519Simd Require Import Wide51 PointResults.
From Ed25519Simd.StageRound Require Audit ObjectBytes.
From Ed25519Simd.LadderStep Require Audit.
From Ed25519Simd.FullLadder Require Import LinkedBytes Operands Accumulator Audit RoundNative.
From Ed25519Simd.FullLadder Require Frame.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=LinkedBytes.symbol_bytes.
Module SA := Ed25519Simd.StageRound.Audit.

Definition start := Eval vm_compute in block 812 1.
Definition epilogue := Eval vm_compute in block 870 8.
Lemma blocks : decode_block 1 [(0,code)] 812=Some start /\ decode_block 8 [(0,code)] 870=Some epilogue.
Proof. vm_compute;split;reflexivity. Qed.

Section Loop.
Variables (slide:Z) (c0:state) (B:point) (A:nat->point) (full:bool).
Local Notation o:=(slide+entry_pc).
Local Notation top:=(reg c0 RSP).
Local Notation pt:=(reg c0 RDI).
Local Notation base:=(base_of c0).
Local Notation perm:=(permissions slide c0).
Local Notation pol:=(store_policy c0).
Hypotheses (P:placement slide c0) (Mode:reg c0 R9=bits full)
 (Fits:forall a n,In (a,n) (external_ranges c0) -> fits64 a n)
 (Digits:signed_digits c0) (Tables:valid_tables c0 B A)
 (stage:SA.native Ed25519Simd.StageRound.ObjectBytes.symbol_bytes) (step:LA.ladder_contract).

Definition kept c t:=forall x,~(pt<=x<pt+1280) -> ~(base-1360<=x<base+3520) -> byte t x=byte c x.

Lemma kept_images c t : kept c t -> forall a bs,In (a,bs) texts -> loaded c (slide+a) bs -> loaded t (slide+a) bs.
Proof.
 intros K a bs I M i Ii;rewrite K;[apply M,Ii| |].
 all: destruct (loaded_images _ _ P _ _ (Frame.text_image _ _ I)) as [_ [D E]];pose proof (Frame.base_range _ _ P);
   unfold ByteRanges.disjoint in *;lia.
Qed.
Lemma kept_sources c t : kept c t -> forall a m x,In (a,m) (external_ranges c0) -> a<=x<a+m -> byte t x=byte c x.
Proof.
 intros K a m x I X;apply K;destruct (source_regions _ _ P _ _ I) as [D E];pose proof (Frame.base_range _ _ P);
 unfold ByteRanges.disjoint in *;lia.
Qed.
Lemma kept_slot c t y : kept c t -> top-64<=y -> y+8<=top+8 -> load 8 t y=load 8 c y.
Proof.
 intros K L H;apply load_ext;intros i I;apply K;pose proof (Frame.base_range _ _ P);pose proof (Frame.point _ _ P);lia.
Qed.

Definition loop_post c t:=rip t=w64(o+870) /\ reg t RSP=base /\ reg t RBP=top-8 /\ kept c t /\
 strict (words t pt) /\ extended full (words t pt) (accumulated c0 B A 32) /\ (full=false -> zero_t (words t pt)).

Theorem rounds n : forall c,(n<31)%nat -> head slide c0 B A n c -> exists k t,G.run perm pol k c=Some t /\ loop_post c t.
Proof.
 induction n as [|n IH];intros c N H;
   destruct (round slide c0 B A full P Mode Fits Digits Tables stage step _ c N H) as
   (k & t & Run & PC & SP & BP & BX & R12' & R13' & R14' & R15' & K & Strict & Value & Zero).
 - exists k,t;split;[exact Run|];rewrite Bool.andb_true_r in Value,Zero.
   split;[exact PC|split;[exact SP|split;[exact BP|split;[exact K|split;[exact Strict|split;[exact Value|exact Zero]]]]]].
 - cbn [Nat.eqb] in PC;rewrite Bool.andb_false_r in Value.
   destruct (IH t ltac:(lia)) as (k' & u & Run' & Post).
   + constructor;try assumption.
     * rewrite R15';lia.
     * rewrite (kept_slot c t) by (assumption || lia);exact (challenge _ _ _ _ _ _ H).
     * rewrite (kept_slot c t) by (assumption || lia);exact (mode _ _ _ _ _ _ H).
     * intros a bs I;apply (kept_images c t K _ _ I (texts_loaded _ _ _ _ _ _ H _ _ I)).
     * intros a m x I X;rewrite (kept_sources c t K _ _ _ I X);exact (sources _ _ _ _ _ _ H _ _ _ I X).
     * intros j J;exact (proj1 (Value j J)).
   + exists (k+k')%nat,u;split;[exact (Permissions.run_append _ _ _ _ _ _ _ Run Run')|].
     destruct Post as (PC' & SP' & BP' & K' & Rest);split;[exact PC'|split;[exact SP'|split;[exact BP'|split]]].
     * intros x X Y;rewrite K',K by assumption;reflexivity.
     * exact Rest.
Qed.

(* The epilogue pops the six saved registers from below the return word. *)
Theorem returned c : loaded c o code -> rip c=w64(o+870) -> reg c RBP=top-8 ->
 exists t,G.run perm pol 8 c=Some t /\ rip t=load 8 c top /\ reg t RSP=w64(top+8) /\
 reg t R15=load 8 c (top-48) /\ reg t R14=load 8 c (top-40) /\ reg t R13=load 8 c (top-32) /\
 reg t R12=load 8 c (top-24) /\ reg t RBX=load 8 c (top-16) /\ reg t RBP=load 8 c (top-8) /\
 forall x,byte t x=byte c x.
Proof.
 intros Map PC BP;pose proof (Frame.stack _ _ P) as Top.
 pose proof (Frame.read_stack slide c0) as RS.
 assert (Own:In (entry_pc,code) texts) by (left;reflexivity).
 pose proof (Frame.text_fit _ _ P _ _ Own) as Fit;pose proof (Frame.text_ro _ _ P _ _ Own) as RO.
 assert (X:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
   by (intros j J;apply (Frame.text_exec slide c0 _ _ Own);lia).
 assert (Len:Z.of_nat(length code)=885) by reflexivity.
 symbolic Map Fit RO X (proj2 blocks).
 all: try (f_equal;lia).
 all: intros x;sym_eval;reflexivity.
Qed.
End Loop.
