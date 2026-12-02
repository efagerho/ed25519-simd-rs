(* The digit buffers and tables named by the entry registers, read from a
   core state. Each lane holds 64 signed radix-16 digits of s at RCX and of k
   at R8. RSI points to eight projective key tables, RDX to the affine table
   of B. Round [n] selects one affine and two projective rows. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits State.
From ProofArithmetic Require Import Radix.
From Curve25519 Require Import SignedRadix16 group.Affine group.Representation.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.StageRound Require Audit.
From Curve25519.group Require Import DoubleScalar.
Import ListNotations. Local Open Scope Z_scope.
Module S := Ed25519Simd.StageRound.Audit.

Definition digit c (r:gpr) (lane i:nat) := signed_byte (byte c (reg c r+64*Z.of_nat lane+Z.of_nat i)).
Definition digit_list c r j := map (digit c r j) (seq 0 64).
Definition key_table c (j:nat) := load 8 c (reg c RSI+8*Z.of_nat j).
(* The ranges the ladder reads besides its own stack and accumulator. *)
Definition external_ranges c := [(reg c RSI,64);(reg c RDX,273*120);(reg c RCX,512);(reg c R8,512)] ++
 map (fun j=>(key_table c j,17*160)) (seq 0 8).
Definition table_address c j (affine:bool) d :=
 if affine then reg c RDX+120*(136+d) else key_table c j+160*(8+d).
Definition table_row c j aff d (i:nat) := load 8 c (table_address c j aff d+8*Z.of_nat i).
Definition weight c j n k := match k with
 | S.Base=>digit c RCX j (2*n)%nat+16*digit c RCX j (S (2*n))
 | S.Odd=> -digit c R8 j (S (2*n)) | S.Even=> -digit c R8 j (2*n)%nat end.
Definition affine k := match k with S.Base=>true|_=>false end.
Definition operand_point c B A j n k := scale (weight c j n k) (if affine k then B else A j).
Definition legal_index (aff:bool) d := if aff then -136<=d<=136 else -8<=d<=8.
Definition valid_tables c B A := forall j aff d,(j<8)%nat -> legal_index aff d ->
 let a:=table_row c j aff d in
 (forall i,(i<(if aff then 15 else 20))%nat -> 0<=a i<2^52) /\
 represents_cache (scalar_cache aff a) (scale d (if aff then B else A j)).
Definition signed_digits c := forall r j k,(r=RCX \/ r=R8) -> (j<8)%nat -> (k<64)%nat -> -8<=digit c r j k<8.

Lemma legal_weight c j n k : signed_digits c -> (n<32)%nat -> (j<8)%nat -> legal_index (affine k) (weight c j n k).
Proof.
 intros D N J;assert (B:forall r p,(r=RCX \/ r=R8) -> (p<=1)%nat -> -8<=digit c r j (2*n+p)<8)
   by (intros r p R P;apply D;auto;lia).
 pose proof (B RCX 0%nat ltac:(auto) ltac:(lia));pose proof (B RCX 1%nat ltac:(auto) ltac:(lia)).
 pose proof (B R8 0%nat ltac:(auto) ltac:(lia));pose proof (B R8 1%nat ltac:(auto) ltac:(lia)).
 destruct k;unfold affine,weight,legal_index;rewrite ?Nat.add_0_r,?Nat.add_1_r in *;lia.
Qed.

(* Words that equal the selected rows describe the operand of that round. *)
Lemma selected_words c B A n k a : valid_tables c B A ->
 (forall j,(j<8)%nat -> legal_index (affine k) (weight c j n k)) ->
 (forall i j,(i<(if affine k then 15 else 20))%nat -> (j<8)%nat -> cell a i j=table_row c j (affine k) (weight c j n k) i) ->
 cache_bounds (affine k) a /\ forall j,(j<8)%nat ->
 represents_cache (cache_values (affine k) a j) (operand_point c B A j n k).
Proof.
 intros T Index Word;split.
 - intros i j I J;rewrite Word by (destruct k;assumption);apply (proj1(T j _ _ J (Index j J))),I.
 - intros j J;unfold operand_point.
   replace (cache_values (affine k) a j) with (scalar_cache (affine k) (table_row c j (affine k) (weight c j n k))) by
    (unfold scalar_cache,cache_values,cache_from_fields,word_coordinate,field_at;
     destruct k;cbn [affine];f_equal;try match goal with |-Some _=Some _=>f_equal end;
     apply Radix51.limbs_ext;intros i I;symmetry;apply Word;cbn;auto;lia).
   exact (proj2(T j _ _ J (Index j J))).
Qed.

(* Points the accumulator represents after [n] digit pairs. *)
Definition accumulated c B A n j := digit_ladder (digit c RCX j) (digit c R8 j) B (A j) n.
Lemma accumulated_value c B A j :
 accumulated c B A 32 j=combination (number 16 (digit_list c RCX j)) (number 16 (digit_list c R8 j)) B (A j).
Proof. apply full_ladder_value. Qed.
