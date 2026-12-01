From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.LinkedCalls sym.cursors.WordSemantics
 sym.cursors.MappedFetch sym.cursors.LinkedRun sym.regions.ByteMemory sym.regions.MemoryGeometry.
From Machine Require sym.assembly.ProgramLayout sym.cursors.ScalarBytes sym.cursors.Correspond.
From Machine.core Require Bits State Instr Encode.
From Machine.core.theory Require BitWords.
Import ListNotations. Local Open Scope Z_scope.

(* The separate opmask bank is explicit on both sides of each instruction.
   Every transfer checks its full encoding at the current absolute RIP. *)
Definition bank := (nat->nat->bool)%type.
(* A transfer is VPMOVQ2M or KMOVW from an opmask to a general register. *)
Definition Signs k src := Instr.VPMOVQ2M k src.
Definition ToGpr dst k := Instr.KMOVWrk (ProgramLayout.gpr_nat dst) k.
Definition ToEax := ToGpr 0.
Definition valid i := match i with Instr.VPMOVQ2M _ _ | Instr.KMOVWrk _ _=>Instr.valid i | _=>false end.
Definition sign_bits s r j := (j<?8)%nat && Z.testbit (vectors s j r) 63.
Definition mask16 := Bits.bits_value 16.
Definition effect s (ks:bank) i := match i with
 | Instr.VPMOVQ2M k src=>(s,put ks k (sign_bits s src))
 | Instr.KMOVWrk dst k=>(set s (ScalarBytes.gn dst) (mask16 (ks k)),ks)
 | _=>(s,ks) end.
Definition tick op p (ks:bank) :=
 if valid op then checked_block p (Some(Encode.encode op)) (Some(effect (machine p) ks op)) else None.

Lemma effect_ToGpr s ks dst k : (dst<16)%nat -> effect s ks (ToGpr dst k)=(set s dst (mask16 (ks k)),ks).
Proof. intro D;unfold ToGpr;cbn [effect];now rewrite Correspond.gn_gpr_nat. Qed.

Lemma tick_inv op p ks q k : tick op p ks=Some(q,k) ->
 valid op=true /\ fetches p (Encode.encode op)=true /\
 let '(s,out):=effect (machine p) ks op in
 q=Cursor (word(ip p+Z.of_nat(length(Encode.encode op)))) s (carry p) (log p) /\ k=out.
Proof.
 unfold tick,checked_block;cbn [bind];destruct (valid op), (fetches _ _);try discriminate.
 destruct (effect _ _ _) as [s out];intros [= <- <-];auto.
Qed.

Lemma fetched op p ks : valid op=true -> mapped (mem(machine p)) (ip p) (Encode.encode op) ->
 fits64 (ip p) (Z.of_nat(length(Encode.encode op))) ->
 tick op p ks=let '(t,next):=effect (machine p) ks op in
 Some(Cursor (word(ip p+Z.of_nat(length(Encode.encode op)))) t (carry p) (log p),next).
Proof.
 intros V M F;unfold tick;rewrite V;destruct (effect _ _ _) as [s out].
 apply checked_mapped;auto.
Qed.
Lemma kmov_value b : 0<=mask16 b<2^16 /\ forall j,(j<16)%nat -> Z.testbit (mask16 b) (Z.of_nat j)=b j.
Proof. apply (BitWords.bits_value_spec 16 b). Qed.
Example kmov_extended_register : Encode.encode (ToGpr 10 2)=[0xc5;0x78;0x93;0xd2].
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
