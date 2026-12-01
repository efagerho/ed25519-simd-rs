From Machine.core Require Bits State.
From Coq Require Import ZArith Lia.
From Machine Require Import sym.assembly.Instructions sym.regions.ByteMemory sym.regions.FlatMemory.
Local Open Scope Z_scope.

Notation word := Bits.w64 (only parsing).

Lemma small_relative o a b : -2^62<a<2^62 -> 0<=b<2^32 -> word(o+a)-o=b -> a=b.
Proof.
 intros A B Eq;unfold word in Eq;pose proof(Z.div_mod (o+a) (2^64) ltac:(lia)) as D.
 assert ((o+a)/2^64=0) by lia;lia.
Qed.
Definition signed_value half n := let u := n mod (2*half) in
 if u <? half then u else u-2*half.

(* The index of a general register in a register file. *)
Definition gn (r : State.gpr) : nat := Z.to_nat (State.gpr_num r).

Definition store_word flat addr value := write_bytes flat addr 8 (word_byte value).
Definition push_words (rs : nat -> Z) flat value :=
 let sp := word (rs 4%nat - 8) in
 (put rs 4 sp, store_word flat sp value).
Definition advance_rsp (rs : nat -> Z) := put rs 4 (word (rs 4%nat + 8)).
Definition stack_top (rs : nat -> Z) flat := read_word flat (word (rs 4%nat)).
