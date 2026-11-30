From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.LinkedCalls sym.cursors.WordSemantics
 sym.cursors.MappedFetch sym.cursors.LinkedRun sym.regions.ByteMemory sym.regions.MemoryGeometry.
From Machine Require sym.assembly.ProgramLayout.
From Machine.core Require Bits State Instr Encode.
From Machine.core.theory Require BitWords.
Import ListNotations. Local Open Scope Z_scope.

(* The separate opmask bank is explicit on both sides of each instruction.
   Every transfer checks its full encoding at the current absolute RIP. *)
Definition bank := (nat->nat->bool)%type.
Inductive transfer := Signs (k src:nat) | ToGpr (dst k:nat).
Definition ToEax := ToGpr 0.
Definition core_of op := match op with
 | Signs k src=>Instr.VPMOVQ2M k src | ToGpr dst k=>Instr.KMOVWrk (ProgramLayout.gpr_nat dst) k end.
Definition encoding op := Encode.encode (core_of op).
Definition valid op := match op with Signs k src=>(k<?8)%nat && (src<?32)%nat | ToGpr dst k=>(dst<?16)%nat && (k<?8)%nat end.
Definition sign_bits s r j := (j<?8)%nat && Z.testbit (vectors s j r) 63.
Definition mask16 := Bits.bits_value 16.
Definition effect s (ks:bank) op := match op with
 | Signs k src=>(s,put ks k (sign_bits s src))
 | ToGpr dst k=>(set s dst (mask16 (ks k)),ks) end.
Definition tick op p (ks:bank) :=
 if valid op then checked_block p (Some(encoding op)) (Some(effect (machine p) ks op)) else None.

Lemma tick_inv op p ks q k : tick op p ks=Some(q,k) ->
 valid op=true /\ fetches p (encoding op)=true /\
 let '(s,out):=effect (machine p) ks op in
 q=Cursor (word(ip p+Z.of_nat(length(encoding op)))) s (carry p) (log p) /\ k=out.
Proof.
 unfold tick,checked_block;cbn [bind];destruct (valid op), (fetches _ _);try discriminate.
 destruct (effect _ _ _) as [s out];intros [= <- <-];auto.
Qed.

(* KMOVW observes only its source mask. A caller can therefore discard all
   incoming opmasks once the source has been overwritten. *)
Lemma move_same dst k p (a b:bank) q out :
 (forall j,a k j=b k j) -> tick (ToGpr dst k) p a=Some(q,out) ->
 tick (ToGpr dst k) p b=Some(q,b).
Proof.
 intros Bits. assert (M:mask16 (a k)=mask16 (b k)).
 { apply BitWords.bits_value_ext;auto. }
 unfold tick,checked_block;cbn [bind];destruct (valid (ToGpr dst k));[|discriminate];destruct (fetches p (encoding (ToGpr dst k)));[|discriminate].
 cbn [effect];rewrite M;intros [= <- <-];reflexivity.
Qed.
Lemma fetched op p ks : valid op=true -> mapped (mem(machine p)) (ip p) (encoding op) ->
 fits64 (ip p) (Z.of_nat(length(encoding op))) ->
 tick op p ks=let '(t,next):=effect (machine p) ks op in
 Some(Cursor (word(ip p+Z.of_nat(length(encoding op)))) t (carry p) (log p),next).
Proof.
 intros V M F;unfold tick;rewrite V;destruct (effect _ _ _) as [s out].
 apply checked_mapped;auto.
Qed.
Lemma kmov_value b : 0<=mask16 b<2^16 /\ forall j,(j<16)%nat -> Z.testbit (mask16 b) (Z.of_nat j)=b j.
Proof. apply (BitWords.bits_value_spec 16 b). Qed.
Example kmov_extended_register : encoding (ToGpr 10 2)=[0xc5;0x78;0x93;0xd2].
Proof. reflexivity. Qed.
Lemma low_mask_byte b : (forall j,(8<=j)%nat -> b j=false) -> 0<=mask16 b<256.
Proof.
 intro High;change (0<=Bits.bits_value (8+8) b<256).
 rewrite BitWords.zero_extended by exact High;exact (proj1(BitWords.bits_value_spec 8 b)).
Qed.
Lemma sign_word s src : 0<=mask16 (sign_bits s src)<256 /\ forall j,(j<8)%nat ->
 Z.testbit (mask16 (sign_bits s src)) (Z.of_nat j)=Z.testbit (vectors s j src) 63.
Proof.
 split;[apply low_mask_byte;intros j J;unfold sign_bits;now rewrite (proj2(Nat.ltb_ge j 8) J)|].
 intros j J;rewrite (proj2(kmov_value _) j ltac:(lia));unfold sign_bits;now rewrite (proj2(Nat.ltb_lt j 8) J).
Qed.

Lemma subimage m base text off fragment : mapped m base text ->
 (off+length fragment<=length text)%nat -> firstn (length fragment) (skipn off text)=fragment ->
 mapped m (base+Z.of_nat off) fragment.
Proof.
 intros Map Len Bound j J;replace (base+Z.of_nat off+Z.of_nat j) with (base+Z.of_nat(off+j)) by lia.
 rewrite Map by lia;rewrite <-Bound;rewrite nth_firstn,nth_skipn,(proj2(Nat.ltb_lt _ _) J);reflexivity.
Qed.
