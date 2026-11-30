(* Linked text and literal images shared by SHA instruction counterexamples. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import State.
From Machine.core.theory Require Import Program ImageMemory.
From Mutations Require Code Literals.
Local Open Scope Z_scope.

Definition code:=Code.symbol_bytes.
Definition literal:=Literals.symbol_bytes.
Definition pc:=Code.address.
Definition ro:=Literals.address.
Definition images:=((pc,code)::(ro,literal)::nil)%list.
Definition image:=ImageMemory.contents images (fun _=>0).
Lemma mapped s : mem s=image -> loaded s pc code /\ loaded s ro literal.
Proof.
 intro Memory.
 assert (Map:forall a bs,In (a,bs) images -> loaded s (0+a) bs).
 { apply (ImageMemory.mapped images 0 (fun _=>0));[vm_compute;reflexivity|].
   intro x;rewrite Z.add_0_l,Memory;reflexivity. }
 split;[exact (Map _ _ (or_introl eq_refl))|exact (Map _ _ (or_intror(or_introl eq_refl)))].
Qed.
