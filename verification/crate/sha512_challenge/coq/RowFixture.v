(* A mapped symbol with zero lengths, offset one and a disjoint pointer
   array. Exhausted lanes have no permission to read that array. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Program ImageMemory.
From Mutations Require Code.
Local Open Scope Z_scope.

Definition entry start := State start
 (fun r=>match r with R8=>1 | R9=>16384 | R11=>8192 | _=>0 end)
 (fun _ _=>0x8080808080808080) (fun _ _=>false) None None
 (fun a=>nth (Z.to_nat a) Code.symbol_bytes 0).
Lemma image_loaded start : loaded (entry start) 0 Code.symbol_bytes.
Proof.
 intros i I. unfold State.byte;change ((nth (Z.to_nat(0+Z.of_nat i)) Code.symbol_bytes 0) mod 256=nth i Code.symbol_bytes 0).
 rewrite Z.add_0_l,Nat2Z.id. apply Z.mod_small.
 apply ImageMemory.byte_range;[vm_compute;reflexivity|exact I].
Qed.
