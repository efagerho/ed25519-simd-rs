(* Lift a counted cursor certificate through a decoded, read-checked block.
   All addresses refer to the actual table builder call and linked image. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun core.theory.WriteTrace sym.regions.MemoryGeometry.
From Machine.core Require State Bits.
From Machine.core.theory Require Permissions BlockAccess GuardedRun Images.
From Machine Require sym.cursors.CursorProgram sym.cursors.Related.
From Ed25519Simd.KeyTable Require Import CallLayout.
From Ed25519Simd.KeyTable Require FieldAccess.
Import ListNotations. Local Open Scope Z_scope.
Module C:=CursorProgram.
Module G:=Machine.core.Access.

Definition field_permissions bias e:=FieldAccess.permissions bias (point_ptr e) (stage e).
Definition checked root bias e p ks q out:=forall pol,
 (forall x,writable e x -> State.writable pol x=true) -> Images.readonly bias FieldAccess.images pol ->
 C.checked_fragment root (writable e) pol (field_permissions bias e) p ks q out.

Lemma compose root allowed pol perm p ks q k r out:
 C.checked_fragment root allowed pol perm p ks q k ->
 C.checked_fragment root allowed pol perm q k r out ->
 C.checked_fragment root allowed pol perm p ks r out.
Proof.
 intros [[xs X] First] [[ys Y] Last];constructor.
 - exists (xs++ys);now rewrite Y,X,app_assoc.
 - intros c At Paid;pose proof Paid as Mid;rewrite Y in Mid;apply Forall_app in Mid as [Mid _].
   destruct (First c At Mid) as (a&u&A&U);destruct (Last u U Paid) as (b&t&B&T).
   exists (a+b)%nat,t;split;[eapply Permissions.run_append;eassumption|exact T].
Qed.
Lemma widen root allowed pol p q c ks d out : GuardedRun.includes q p ->
 C.checked_fragment root allowed pol p c ks d out -> C.checked_fragment root allowed pol q c ks d out.
Proof.
 intros [X R] [Tail Go];constructor;[exact Tail|]. intros s At Paid;destruct (Go s At Paid) as (n&t&A&T).
 exists n,t;split;[eapply Permissions.run_weaken_permissions;eassumption|exact T].
Qed.
Section Code.
Variables (root:cpu) (bias:Z) (e:layout).
Hypothesis site:environment root bias e.
Local Notation perm:=(field_permissions bias e).
Local Notation allowed:=(writable e).

Lemma member a bs:In(a,bs) FieldAccess.images -> In(a,bs) children.
Proof. intros [<-|[<-|[<-|[]]]];first [apply builder_in|apply decoder_in|apply helper_in]. Qed.
Lemma mapped p ks s : C.at_cursor root allowed p ks s -> Images.images_ok bias FieldAccess.images s.
Proof.
 intros [_ [W [Paid R]]] a bs M;pose proof (member _ _ M) as I.
 destruct (symbols _ _ _ (site_images site) _ _ I) as [Fit Img];split;[|exact Fit].
 apply (Related.rd_image W R);exact (proj1 (CursorSegment.current Img Paid)).
Qed.

Lemma certify n p ks q out (pre:State.state->Prop) :
 (forall pol,(forall x,allowed x -> State.writable pol x=true) -> C.fixed root allowed pol n p ks q out) ->
 (forall s,C.at_cursor root allowed p ks s -> pre s) ->
 (forall pol,Images.readonly bias FieldAccess.images pol ->
  BlockAccess.fragment perm pol bias FieldAccess.images n pre (fun _=>True)) ->
 checked root bias e p ks q out.
Proof.
 intros Fixed Start Check pol Permit RO;destruct (Fixed pol Permit) as [Suffix Go];constructor;[exact Suffix|].
 intros s At Paid;destruct (Go s At Paid) as [t [Run End]].
 exists n,t;split;[exact (proj1 (Check pol RO s t (mapped _ _ _ At) (Start _ At) Run))|exact End].
Qed.
Lemma no_reads off n :
 (forall pol,BlockAccess.operands perm pol (base bias) text off n (fun _=>True)) ->
 forall p ks q,ip p=base bias+off -> segment (base bias) text n p=Some q ->
 checked root bias e p ks q ks.
Proof.
 intros Code p ks q PC Run;eapply certify with (pre:=fun s=>State.rip s=Bits.w64(base bias+off) /\ True).
 - intros pol Permit;eapply (C.fixed_segment root allowed pol (fun a bs=>a=base bias /\ bs=text) Permit).
   + intros a bs [-> ->];exact (symbols _ _ _ (site_images site) _ _ builder_in).
   + split;reflexivity.
   + exact Run.
 - intros s [At _];split;[now rewrite At,PC|exact I].
 - intros pol RO;apply (BlockAccess.symbol_fragment perm pol bias FieldAccess.images origin text off n _ _ RO (BlockAccess.mapped_executable _ _) (or_introl eq_refl)),Code.
Qed.
End Code.
