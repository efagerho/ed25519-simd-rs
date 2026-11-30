From Coq Require Import ZArith Bool List Lia.
From Machine.core.theory Require BitWords.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.ByteMemory sym.regions.FlatMemory.
From Ed25519Simd.PostHash Require Import Lanes.
From Ed25519Simd.PrepareChunk Require Import Caller Staging.
Import ListNotations. Local Open Scope Z_scope.

Definition bit m j := Z.testbit m (Z.of_nat j).
Definition key_mask decoded := octet decoded 0.
Definition eligible_mask scalars decoded := Z.land (Z.land scalars (key_mask decoded)) (octet decoded 1).
Definition selected_ptr p decoded j := if bit (key_mask decoded) j
 then scratch p+table_offset j else identity_ptr p.
Definition flag_byte m j := Z.abs (if bit m j then -1 else 0).
Definition flags m j := negb (flag_byte m j=?0).
Lemma flag_exact m j : flag_byte m j=Z.b2z(bit m j) /\ flags m j=bit m j.
Proof. unfold flags,flag_byte;destruct(bit m j);split;reflexivity. Qed.
Lemma eligible_bit s d j :
 bit (eligible_mask s d) j=(bit s j && bit (key_mask d) j && bit (octet d 1) j)%bool.
Proof. unfold bit,eligible_mask;now rewrite !Z.land_spec. Qed.

Definition final_flag s d := flags (eligible_mask s d).
Inductive path := NoScalars | NoKeys | Built.
Definition dispatch s d :=
 if reaches common Scalars (s=?0) Finish then (NoScalars,false)
 else if reaches common Decode (eligible_mask s d=?0) Reject then (NoKeys,false)
 else (Built,true).

Lemma flag_nonzero m : 0<=m<256 -> (m<>0 <-> exists j,(j<8)%nat /\ bit m j=true).
Proof.
 intro Bound;apply (BitWords.nonzero_lanes 8 m);[exact Bound|reflexivity].
Qed.
Lemma ready_correct s d : 0<=s<256 ->
 (snd (dispatch s d)=true <-> exists j,(j<8)%nat /\ final_flag s d j=true).
Proof.
 intros S;unfold dispatch.
 assert (ScalarBranch:forall z,reaches common Scalars z Finish=z) by (destruct z;reflexivity).
 assert (KeyBranch:forall z,reaches common Decode z Reject=z) by (destruct z;reflexivity).
 rewrite ScalarBranch,KeyBranch.
 assert (B:0<=eligible_mask s d<256).
 { unfold eligible_mask,octet;change 256 with (2^8).
   rewrite <-Z.land_ones,Z.land_assoc,Z.land_ones by lia;apply Z.mod_pos_bound;lia. }
 assert (Zero:eligible_mask s d=0 -> forall j, final_flag s d j=false).
 { intros E j;unfold final_flag;rewrite E.
   assert (Zr:flags 0 j=false) by (rewrite (proj2(flag_exact _ _));apply Z.bits_0).
   exact Zr. }
 destruct (Z.eqb_spec s 0) as [V|N].
 { assert (E:eligible_mask s d=0) by (unfold eligible_mask;rewrite V,!Z.land_0_l;reflexivity).
   split;[discriminate|intros [j [_ F]];rewrite (Zero E) in F;discriminate]. }
 destruct (Z.eqb_spec (eligible_mask s d) 0) as [E|E].
 { split;[discriminate|intros [j [_ F]];rewrite (Zero E) in F;discriminate]. }
 split;[intros _|reflexivity];apply (flag_nonzero _ B) in E as [j [J F]].
   exists j;split;[exact J|unfold final_flag;now rewrite (proj2(flag_exact _ _))].
Qed.
