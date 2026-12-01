(* The eight passes share one read policy. It includes the field operands and
   the checked cached-add call at the builder's actual placement. *)
From Coq Require Import List ZArith Bool.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.MemoryGeometry.
From Machine.core Require State.
From Machine.core.theory Require Permissions Images.
From Machine Require sym.cursors.CursorProgram.
From Ed25519Simd.KeyTable Require Import CallLayout.
From Ed25519Simd.KeyTable Require BuilderBlocks FieldAccess CoreAdd NativeEntry TableStart.
Local Open Scope Z_scope.
Module C:=CursorProgram.
Definition permissions bias e:=Permissions.join (BuilderBlocks.field_permissions bias e) (CoreAdd.permissions bias e).
Definition physical root bias e p ks q out:=forall pol,
 (forall x,writable e x -> State.writable pol x=true) -> Images.readonly bias FieldAccess.images pol ->
 C.checked_fragment root (writable e) pol (permissions bias e) p ks q out.
Lemma field root bias e p ks q out:BuilderBlocks.checked root bias e p ks q out -> physical root bias e p ks q out.
Proof.
 intros B pol P RO;eapply BuilderBlocks.widen;[|exact (B pol P RO)].
 split;intros x X;apply orb_true_iff;now left.
Qed.
Section Site.
Variables (root:cpu) (bias:Z) (e:layout).
Hypothesis site:environment root bias e.
Local Definition member bias o bs:=exists a,o=bias+a /\ In(a,bs) children.
Local Lemma builder_member:member bias (base bias) text.
Proof. eexists;split;[reflexivity|apply builder_in]. Qed.
Local Lemma loaded o bs:member bias o bs -> fits64 o (Z.of_nat(length bs)) /\ available root (writable e) o bs.
Proof. intros [a [-> I]];exact (symbols _ _ _ (site_images site) _ _ I). Qed.
Lemma initialization pol p init q ks : (forall x,CallLayout.writable e x -> State.writable pol x=true) ->
 NativeEntry.execute (CallLayout.base bias) CallLayout.text p=Some init ->
 TableStart.execute bias init=Some q ->
 C.fixed root (CallLayout.writable e) pol (16+(72+3)) p ks q ks.
Proof.
 intros Permit Start Begin.
 pose proof (C.segment_procedure root _ pol (member bias) Permit loaded _ _ 16 builder_member _ _ ks Start) as Prologue.
 eapply C.fixed_compose;[exact Prologue|].
 eapply (C.counted_bind root _ pol 72 3);[| |exact Begin];
   apply (C.segment_procedure root _ pol (member bias) Permit loaded);exact builder_member.
Qed.
End Site.
