From Coq Require Import List ZArith NArith Strings.Byte Bool Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics BitWords ByteRanges.
From Machine Require Import sym.regions.MemoryGeometry.
From SHA512 Require Import LengthTrailer Spec.
From Ed25519Simd.Sha512Challenge Require Import Output Loader Lanes.
Import ListNotations.
Local Open Scope Z_scope.

Definition sp s := reg s RSP.
Definition dst s := reg s RDI.
Definition frame s := (sp s-8) - (sp s-8) mod 64 - 704.
Definition writable s x := frame s-8 <= x < sp s \/ dst s <= x < dst s+512.
Definition source s addr n := fits64 addr n /\
 (n=0 \/ (disjoint (dst s) 512 addr n /\ disjoint (frame s-8) (sp s-frame s+8) addr n)).
Record placement s pc size ro : Prop := {
 stack_fits : 0 <= frame s-8 /\ sp s+8 < 2^64;
 out_fits : fits64 (dst s) 512 /\ disjoint (dst s) 512 (frame s-8) (sp s-frame s+16);
 image_fits : source s pc size /\ source s ro 832 /\ ro mod 64=0;
 tables_fit : source s (reg s RSI) 256 /\ source s (reg s RDX) 256 /\
              source s (reg s RCX) 64 /\ source s (reg s R8) 64;
 slices_fit : forall j,(j<8)%nat ->
   0 <= message_length s j < 2^63 /\
   source s (load 8 s (reg s RCX + 8*Z.of_nat j)) (message_length s j)
}.

Definition length_word m row :=
  let n:=w64 (m+64) in
  match row with O => Z.shiftr n 61 | S O => w64 (Z.shiftl n 3)
   | _ => Z.shiftr (w64 (m+80)) 7 end.
Definition length_value s row j:=length_word (message_length s j) row.
Definition bounded_lengths s := forall j, (j<8)%nat -> 0<=message_length s j<2^63.
Lemma length_words s j : bounded_lengths s -> (j<8)%nat ->
 (forall r,word64 (length_value s r j)) /\
 length_value s 2%nat j = Z.of_nat (last_block (challenge_input s j)) /\
 big_endian 8 (Z.to_N (length_value s 0%nat j)) ++
 big_endian 8 (Z.to_N (length_value s 1%nat j)) = trailer (challenge_input s j).
Proof.
  intros Sizes J. specialize (Sizes j J). unfold length_value,length_word.
  set (m:=message_length s j) in *. rewrite !(w64_small (m+_)) by lia.
  rewrite !Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  split.
  - intros [|[|r]]; unfold w64, word64;
      first [apply Z.mod_pos_bound; lia | split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia].
  - split.
    + unfold last_block. rewrite challenge_size, Nat2Z.inj_div, Nat2Z.inj_add, Nat2Z.inj_sub,
        Nat2Z.inj_add, Z2Nat.id by (fold m; lia). fold m. f_equal; lia.
    + unfold trailer. rewrite challenge_size, Nat2N.inj_add, Z_nat_N.
      rewrite N.shiftr_div_pow2, N.shiftl_mul_pow2.
      unfold Spec.word, w64. rewrite !Z2N.inj_div, Z2N.inj_mod, Z2N.inj_mul,
        !Z2N.inj_add by lia. fold m. now rewrite N.add_comm.
Qed.

(* R8 increases twice per block. The largest temporary used by LEA in the
   row helper also fits a qword, including the last iteration of the longest
   Rust slice. Remainders on lanes which borrow are never used as addresses. *)
Lemma offset_fits s t : bounded_lengths s -> (t<=Lanes.maximum (challenge_input s))%nat ->
  word64 (128*Z.of_nat t+128).
Proof.
 intros L T.
 assert (Lane:forall j,(j<8)%nat -> 128*Z.of_nat (last_block (challenge_input s j))+128<2^64).
 { intros j J. unfold last_block. rewrite challenge_size.
   set (n:=Z.to_nat (message_length s j)). replace (64+n-64+80)%nat with (n+80)%nat by lia.
   pose proof (Nat.div_mod (n+80) 128 ltac:(lia)).
   pose proof (L _ J). unfold n in *. lia. }
 assert (H : forall js:list nat,(forall j,In j js -> (j<8)%nat) ->
   128*Z.of_nat (fold_right Nat.max 0%nat (map (fun j=>last_block (challenge_input s j)) js))+128<2^64).
 { induction js as [|j js IH];intro B;[vm_compute;reflexivity|].
   cbn [fold_right map]. rewrite Nat2Z.inj_max. specialize (IH ltac:(intros;apply B;now right)).
   specialize (Lane j ltac:(apply B;now left)). lia. }
 specialize (H (seq 0 8) ltac:(intros j I;apply in_seq in I;lia)).
 unfold Lanes.maximum in T. unfold word64;lia.
Qed.
