(* Lift straight-line instruction refinements to a run on the bytes in memory.
   The client chooses the symbolic state, its invariant, and the observable
   frame. Each step must establish its actual fallthrough address. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics RoundTrip Program.
From Machine.core.theory Require Permissions.
Module Guard := Machine.core.Access.
Import ListNotations. Local Open Scope Z_scope.

Section Block.
Context {op model : Type}.
Variable ins : op -> instr.
Variable update : model -> op -> model.
Variable tracks : model -> state -> Prop.
Variable frame : state -> state -> Prop.
Variable accept : op -> bool.
Variable pol : policy.
Variable protected : Z -> Prop.

Hypothesis frame_refl : forall c, frame c c.
Hypothesis frame_trans : forall c u t, frame c u -> frame u t -> frame c t.
Hypothesis encodable : forall x, accept x=true -> valid (ins x)=true.
Hypothesis local_step : forall x m c next, accept x=true -> tracks m c ->
  exists u, exec pol (ins x) next c=Some u /\ rip u=w64 next /\
    (forall a, protected a -> byte u a=byte c a) /\ frame c u /\ tracks (update m x) u.

Definition bytes ops := flat_map (fun x=>encode (ins x)) ops.

Local Lemma sequence all_ops (fetchable:Z -> Prop) (steps:nat -> state -> state -> Prop)
 (empty:forall c,steps 0%nat c c)
 (advance:forall x m c u t a rest n,In x all_ops -> accept x=true -> tracks m c -> rip c=a ->
   loaded c a (encode (ins x)++rest) -> 0<=a -> a+Z.of_nat(length(encode(ins x)))<=2^64 ->
   (forall j,(j<length(encode(ins x)))%nat -> fetchable (a+Z.of_nat j)) ->
   exec pol (ins x) (a+Z.of_nat(length(encode(ins x)))) c=Some u ->
   steps n u t -> steps (S n) c t) ops : incl ops all_ops -> forall m c a,
  forallb accept ops=true -> tracks m c -> loaded c a (bytes ops) ->
  0<=a -> a+Z.of_nat(length (bytes ops))<=2^64 -> rip c=w64 a ->
  (forall i,(i<length (bytes ops))%nat -> protected (a+Z.of_nat i) /\ fetchable (a+Z.of_nat i)) ->
  exists t, steps (length ops) c t /\ frame c t /\
    rip t=w64(a+Z.of_nat(length (bytes ops))) /\ tracks (fold_left update ops m) t.
Proof.
  induction ops as [|x xs IH];intros Included m c a Good Start Map Lo Hi At Safe.
  - exists c;split;[apply empty|split;[apply frame_refl|]].
    cbn [bytes flat_map length Z.of_nat fold_left];rewrite Z.add_0_r;auto.
  - apply andb_true_iff in Good as [X Xs].
    pose proof (encodable _ X) as Valid.
    destruct (encode_length _ Valid) as [Len _].
    set (head:=encode(ins x)) in *.
    change (loaded c a (head ++ bytes xs)) in Map.
    change (a+Z.of_nat(length (head ++ bytes xs))<=2^64) in Hi.
    rewrite length_app,Nat2Z.inj_add in Hi.
    destruct (local_step x m c (a+Z.of_nat(length head)) X Start)
      as [u [Exec [Next [Mem [F U]]]]].
    assert (Tail:loaded u (a+Z.of_nat(length head)) (bytes xs)).
    { intros i I. rewrite Mem;[apply (loaded_suffix _ _ _ _ Map i I)|].
      rewrite <-Z.add_assoc,<-Nat2Z.inj_add;apply Safe.
      change (length head+i<length (head ++ bytes xs))%nat;rewrite length_app;lia. }
    destruct (IH (fun z Z=>Included z (or_intror Z)) (update m x) u _ Xs U Tail ltac:(lia) ltac:(lia)
      ltac:(exact Next) ltac:(intros i I;rewrite <-Z.add_assoc,<-Nat2Z.inj_add;
        apply Safe;change (length head+i<length (head++bytes xs))%nat;rewrite length_app;lia)) as [t [Run [F' [End T]]]].
    exists t;split.
    + eapply (advance x m c u t a (bytes xs));try eassumption.
      * apply Included;now left.
      * rewrite At;apply w64_small;lia.
      * fold head;lia.
      * intros j J;fold head in J;apply Safe;change (j<length(head++bytes xs))%nat;rewrite length_app;lia.
    + split;[eapply frame_trans;eassumption|].
    split;[change (rip t=w64(a+Z.of_nat(length (head ++ bytes xs))));rewrite End,length_app,Nat2Z.inj_add;f_equal;ring|exact T].
Qed.

Theorem execute ops : forall m c a,
  forallb accept ops=true -> tracks m c -> loaded c a (bytes ops) ->
  0<=a -> a+Z.of_nat(length (bytes ops))<=2^64 -> rip c=w64 a ->
  (forall i,(i<length (bytes ops))%nat -> protected (a+Z.of_nat i)) ->
  exists t, run pol (length ops) c=Some t /\ frame c t /\
    rip t=w64(a+Z.of_nat(length (bytes ops))) /\ tracks (fold_left update ops m) t.
Proof.
 intros m c a Good Track Image Lo Hi PC Code.
 eapply (sequence ops (fun _=>True) (fun n s t=>run pol n s=Some t));try eassumption.
 - reflexivity.
 - intros x z s u t ip rest n Member X T At Map _ _ _ One Tail.
   cbn [run];rewrite (step_encoded pol s ip (ins x) rest (encodable _ X) Map At),One;exact Tail.
 - apply incl_refl.
 - intros;split;auto.
Qed.

Theorem execute_checked permissions ops
 (Read:forall x m c next,In x ops -> accept x=true -> tracks m c ->
   Permissions.data_allowed (Guard.readable permissions) c next (ins x)) : forall m c a,
  forallb accept ops=true -> tracks m c -> loaded c a (bytes ops) ->
  0<=a -> a+Z.of_nat(length (bytes ops))<=2^64 -> rip c=w64 a ->
  (forall i,(i<length (bytes ops))%nat -> protected (a+Z.of_nat i) /\ Guard.executable permissions (a+Z.of_nat i)=true) ->
  exists t, Guard.run permissions pol (length ops) c=Some t /\ frame c t /\
    rip t=w64(a+Z.of_nat(length (bytes ops))) /\ tracks (fold_left update ops m) t.
Proof.
 intros m c a Good Track Image Lo Hi PC Code.
 eapply (sequence ops (fun x=>Guard.executable permissions x=true)
   (fun n s t=>Guard.run permissions pol n s=Some t));try eassumption.
 - reflexivity.
 - intros x z s u t ip rest n Member X T At Map Low High Text One Tail.
   assert (Permit:Guard.permitted permissions s (length(encode(ins x))) (ins x)=true).
   { unfold Guard.permitted;apply andb_true_iff;split.
     - rewrite At;apply Permissions.span_checked;auto.
     - apply forallb_forall;intros [addr width] I;apply (Read _ _ _ _ Member X T addr width I). }
   cbn [Guard.run];rewrite (Permissions.checked_encoded _ _ _ _ _ _ (encodable _ X) Map At Permit),One;exact Tail.
 - apply incl_refl.
Qed.
End Block.


Section ReadOnly.
Context {op model : Type}.
Variables (ins:op->instr) (update:model->op->model) (tracks:model->state->Prop) (frame:state->state->Prop) (accept:op->bool) (pol:policy).
Hypotheses
  (Refl:forall c, frame c c)
  (Trans:forall c u t, frame c u -> frame u t -> frame c t)
  (Valid:forall x, accept x=true -> valid (ins x)=true)
  (Op:forall (x:op) (m:model) c next, accept x=true -> tracks m c ->
   exists u, exec pol (ins x) next c=Some u /\ rip u=w64 next /\
      (forall a, byte u a=byte c a) /\ frame c u /\ tracks (update m x) u).

Local Lemma read_step x m c next : accept x=true -> tracks m c ->
 exists u,exec pol (ins x) next c=Some u /\ rip u=w64 next /\
   (forall a,True -> byte u a=byte c a) /\ frame c u /\ tracks (update m x) u.
Proof.
 intros Good Tr;destruct (Op x m c next Good Tr) as (u & One & PC & Mem & F & End).
 exists u;split;[exact One|split;[exact PC|split;[intros;apply Mem|auto]]].
Qed.

Corollary read_only ops m c a :
  forallb accept ops=true -> tracks m c -> loaded c a (bytes ins ops) ->
  0<=a -> a+Z.of_nat(length(bytes ins ops))<=2^64 -> rip c=w64 a ->
  exists t,run pol (length ops) c=Some t /\ frame c t /\
    rip t=w64(a+Z.of_nat(length(bytes ins ops))) /\ tracks (fold_left update ops m) t.
Proof.
 intros. eapply (execute ins update tracks frame accept pol (fun _=>True) Refl Trans Valid read_step);eauto.
Qed.

Corollary read_only_checked permissions ops
 (Read:forall x m c next,In x ops -> accept x=true -> tracks m c ->
   Permissions.data_allowed (Guard.readable permissions) c next (ins x)) m c a :
 forallb accept ops=true -> tracks m c -> loaded c a (bytes ins ops) ->
 0<=a -> a+Z.of_nat(length(bytes ins ops))<=2^64 -> rip c=w64 a ->
 (forall i,(i<length(bytes ins ops))%nat -> Guard.executable permissions (a+Z.of_nat i)=true) ->
 exists t,Guard.run permissions pol (length ops) c=Some t /\ frame c t /\
   rip t=w64(a+Z.of_nat(length(bytes ins ops))) /\ tracks (fold_left update ops m) t.
Proof.
 intros. eapply (execute_checked ins update tracks frame accept pol (fun _=>True)
   Refl Trans Valid read_step permissions ops Read);eauto.
Qed.
End ReadOnly.
