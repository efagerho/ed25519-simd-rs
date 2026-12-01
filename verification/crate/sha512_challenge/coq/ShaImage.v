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
Lemma octet a : image a mod 256=image a.
Proof.
 assert (Range:forall bs k,ImageMemory.valid_bytes bs=true -> 0<=nth k bs 0<256).
 { intros bs k Valid;destruct (Nat.lt_ge_cases k (length bs)) as [I|O];
     [exact (ImageMemory.byte_range bs k Valid I)|rewrite nth_overflow by exact O;lia]. }
 apply Z.mod_small;unfold image,images;cbn [ImageMemory.contents].
 destruct (Images.within a (pc,code));[apply Range;vm_compute;reflexivity|].
 destruct (Images.within a (ro,literal));[apply Range;vm_compute;reflexivity|lia].
Qed.
Lemma mapped s : (forall a,byte s a=image a) -> loaded s pc code /\ loaded s ro literal.
Proof.
 intro Memory.
 assert (Map:forall a bs,In (a,bs) images -> loaded (with_mem s image) (0+a) bs).
 { apply (ImageMemory.mapped images 0 (fun _=>0));[vm_compute;reflexivity|intro x;now rewrite Z.add_0_l]. }
 assert (Same:forall x,byte s x=byte (with_mem s image) x) by (intro x;rewrite Memory;exact (eq_sym (octet x))).
 split;intros i I;rewrite Same;[exact (Map _ _ (or_introl eq_refl) i I)|exact (Map _ _ (or_intror(or_introl eq_refl)) i I)].
Qed.
