From Coq Require Import List ZArith Strings.Byte Lia.
From Machine.core Require Import State.
From SHA512 Require Spec Facts.
Import ListNotations.
Local Open Scope Z_scope.

Definition input_bytes (m : Z -> Z) addr n :=
  map (fun i => Spec.low_byte (Z.to_N (m (addr + Z.of_nat i)))) (seq 0 n).

Definition message_length (entry : state) lane :=
  load 8 entry (reg entry R8 + 8 * Z.of_nat lane).

(* Read all five arguments at function entry. Each message length is a byte
   count. The Rust caller can supply independent lengths and aliased inputs. *)
Definition challenge_input (entry : state) (lane : nat) : list Byte.byte :=
  let j := Z.of_nat lane in
  let ptr := load 8 entry (reg entry RCX + 8*j) in
  input_bytes (byte entry) (reg entry RSI + 32*j) 32 ++                (* R *)
  input_bytes (byte entry) (reg entry RDX + 32*j) 32 ++                (* A *)
  input_bytes (byte entry) ptr (Z.to_nat (message_length entry lane)).

(* Functional postcondition for the returning machine execution. Read physical
   bytes directly, so a word swap, byte swap, or lane swap changes the result. *)
Definition challenge_digests (entry : state) (after : Z -> Z) : Prop :=
  forall lane, (lane < 8)%nat ->
    let out := reg entry RDI in
    map (fun i => after (out + 64 * Z.of_nat (i / 8) + 8 * Z.of_nat lane +
                         Z.of_nat (i mod 8))) (seq 0 64) =
    map (fun b => Z.of_N (Byte.to_N b)) (Spec.sha512 (challenge_input entry lane)).

Lemma challenge_size entry lane :
  length (challenge_input entry lane) = (64 + Z.to_nat (message_length entry lane))%nat.
Proof.
  unfold challenge_input, input_bytes. rewrite !app_length, !map_length, !seq_length. lia.
Qed.
