(* Use a recorded region trace as a witness for execution on the core.
   Its event prefixes supply buffer reads, write permissions and popped
   words. The live core state supplies every operand at the decoded site. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.regions.ExecutionProperties sym.regions.WordBounds
  sym.regions.MemoryTrace sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.ByteExecution.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Policy Images BlockWalk.
From Machine Require Import sym.regions.Transfers sym.regions.Buffers sym.regions.Operations.
From Machine.core.theory Require BlockAccess.
From Machine Require sym.regions.RegionAccess.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint body_sites p off ops : list (Z * Blocks.operation) := match ops with
  | [] => [] | op :: tail => (off, op) :: body_sites p (off + Z.of_nat (length (op_bytes p op))) tail end.
Definition sites p := flat_map (fun sec => match sec with
  | Code b => body_sites p (start b) (body b) | Padding _ => [] end) (sections p).
Definition no_align (x : Z * Blocks.operation) := match snd x with AlignRsp64 => false | _ => true end.
Lemma align_free p : forallb no_align (sites p)=true ->
  forall loc off c op, In (off,op) (sites p) -> alignment loc c op.
Proof.
  intros All loc off c op I. apply forallb_forall with (x:=(off,op)) in All; [|exact I].
  destruct op; exact Logic.I || discriminate.
Qed.

Definition checked p raw (x : Z * Blocks.operation) :=
  (decode_block (length (code p (snd x))) [(0,raw)] (fst x), valid_op p (snd x) && translates p (snd x)).
Definition expected p (x : Z * Blocks.operation) := (Some (code p (snd x)), true).
Definition certificate p raw := map (checked p raw) (sites p) = map (expected p) (sites p) /\
  Transfers.certificate p raw.

Definition data_after p es d := effects p (data_effects es) d.
Lemma data_after_app p a b d : data_after p (a++b) d = data_after p b (data_after p a d).
Proof. unfold data_after, effects. now rewrite data_effects_app, fold_left_app. Qed.
Lemma replay_app p loc a b : forall d flat, replay p loc (a++b) d flat =
  replay p loc b (data_after p a d) (replay p loc a d flat).
Proof.
  induction a as [|e a IH]; intros d flat; [reflexivity|]. destruct e; apply IH.
Qed.

Section Path.
Variables (p : program) (l : layout) (loc : placement) (pol : policy) (tracked : cell -> Prop) (raw : list Z).
Local Notation base := (code_base loc).
Local Notation images := ([(0,raw)]).
Hypothesis Cert : certificate p raw.
Hypothesis Out : readonly base images pol.
Hypothesis Rows : addresses loc l.
Hypothesis Map : forall a, vector_ok l a false = true -> tracked (VectorCell a).
Hypothesis Slots : forall a, return_ok l a = true -> w64 (address_of loc a) = address_of loc a.
Hypothesis Align : forall off c op, In (off,op) (sites p) -> alignment loc c op.

Section Trace.
Variable live : pointer -> Prop.
Local Notation segment := (RegionAccess.segment loc l raw pol live).

Record access_trace es d flat : Prop := {
  write_trace : forall x, writes_at loc es x -> writable pol x = true;
  read_trace : forall pre tail, es=pre++tail ->
    vector_reads loc tracked (data_after p pre d) (replay p loc pre d flat);
  pop_region : forall a target,In (Pop a target) es -> live a;
  pop_trace : forall pre a target tail, es=pre++Pop a target::tail ->
    read_word (replay p loc pre d flat) (address_of loc a)=w64 (pc_word loc target)
}.

Lemma trace_split a b d flat : access_trace (a++b) d flat ->
  access_trace a d flat /\ access_trace b (data_after p a d) (replay p loc a d flat).
Proof.
  intros [Write Read Live Pop]. split; constructor.
  - intros x [e [w [I H]]]. apply Write. exists e,w; split; [apply in_or_app;left;exact I|exact H].
  - intros pre tail ->. eapply Read. now rewrite app_assoc.
  - intros ptr tgt I;apply (Live _ tgt),in_or_app;now left.
  - intros pre x t tail ->. apply (Pop pre x t (tail++b)). now rewrite <-app_assoc.
  - intros x [e [w [I H]]]. apply Write. exists e,w; split; [apply in_or_app;right;exact I|exact H].
  - intros pre tail ->. rewrite <-data_after_app,<-replay_app. eapply Read. now rewrite app_assoc.
  - intros ptr tgt I;apply (Live _ tgt),in_or_app;now right.
  - intros pre x t tail ->. rewrite <-replay_app. eapply Pop. now rewrite app_assoc.
Qed.

Lemma permitted_cell es d flat e cell n : access_trace es d flat -> In e es ->
  destination e = Some cell -> Z.of_nat n = FlatMemory.width cell -> permitted pol (cell_address loc cell) n = true.
Proof.
  intros H I Dest Size. unfold permitted. apply forallb_forall. intros k K. apply in_seq in K.
  apply (write_trace _ _ _ H). exists e,cell. split; [exact I|]. split; [exact Dest|]. unfold inside. lia.
Qed.

Definition ends off ops := off + Z.of_nat (length (flat_map (op_bytes p) ops)).
Lemma body_run ops : forall off c mid es d flat s,
  (forall x, In x (body_sites p off ops) -> In x (sites p)) ->
  access_trace (map DataOp es) d flat -> exec_body p l c ops = Some (mid,es) ->
  gpr_words (Blocks.gpr c) -> images_ok base images s -> rip s = w64 (base + off) ->
  matches loc c d flat s ->
  exists n t, segment n s t /\ rip t = w64 (base + ends off ops) /\
    kmasks t=kmasks s /\ matches loc mid (effects p es d) (saved p loc es d flat) t.
Proof.
  induction ops as [|op ops IH]; intros off c mid es d flat s Sites Trace E W Im PC M.
  - injection E as <- <-. exists O,s. split; [apply RegionAccess.empty|]. split; [unfold ends;now rewrite Z.add_0_r|exact (conj eq_refl M)].
  - rewrite exec_cons in E. destruct (exec_op p l c op) as [[u head]|] eqn:Op; [|discriminate].
    destruct (exec_body p l u ops) as [[last tail]|] eqn:Rest; [|discriminate]. injection E as <- <-.
    rewrite map_app in Trace. destruct (trace_split _ _ _ _ Trace) as [First Later].
    assert (Inside : In (off,op) (sites p)) by (apply Sites;now left).
    pose proof (member_map_eq _ _ _ (proj1 Cert) _ Inside) as Check.
    unfold checked, expected in Check; cbn [fst snd] in Check. injection Check as D V.
    apply andb_true_iff in V as [V Lift].
    assert (Read : reads loc l d s).
    { destruct M as [_ [_ [_ Bytes]]]. eapply flat_reads; [exact Bytes|exact (read_trace _ _ _ First [] _ eq_refl)|exact Map]. }
    assert (Store : stores loc pol head).
    { intros r a I. eapply (permitted_cell _ _ _ (DataOp (Write r a)) (VectorCell a) 64 First);
      [now apply in_map|reflexivity|reflexivity]. }
    destruct (operation p l loc c d flat s off op u head pol V Lift W M PC Rows Read (Align _ c _ Inside) Op Store)
      as [t [X [P Mt]]].
    pose proof (execute_sound _ _ _ _ Out _ _ _ _ Im D X) as Run.
    assert (Head : segment (length (code p op)) s t).
    { constructor;[exact Run|]. intros perm [Text [Vectors _]].
      eapply BlockAccess.execute_checked;[exact Out|exact Text|exact Im|exact D| |exact X].
      eapply RegionAccess.body_reads;[exact V|exact Lift|exact (proj1 M)|exact Rows|exact Vectors|exact Op]. }
    set (next := off + Z.of_nat (length (op_bytes p op))).
    assert (Next : rip t = w64 (base+next)) by (rewrite P,code_bytes; unfold next; f_equal; ring).
    change (access_trace (map DataOp tail) (data_after p (map DataOp head) d) (saved p loc head d flat)) in Later.
    unfold data_after in Later. rewrite data_events in Later.
    destruct (IH next u last tail (effects p head d) (saved p loc head d flat) t
      ltac:(intros x I;apply Sites;now right) Later Rest
      (proj1 (op_preserves_words _ _ _ _ _ _ W Op)) (images_after _ _ _ _ _ _ Out Im Run) Next Mt)
      as [n [v [R [End [Masks Mat]]]]].
    exists (length (code p op)+n)%nat,v. split; [eapply RegionAccess.append;eassumption|]. split.
    + rewrite End. unfold ends,next. cbn [flat_map]. rewrite length_app,Nat2Z.inj_add. f_equal; ring.
    + split;[rewrite Masks;exact (execute_masks _ _ _ _ _ _ (operation_masks p op) X)|].
      unfold saved in *. rewrite map_app,replay_app. unfold data_after. rewrite data_events.
      unfold effects in *. now rewrite fold_left_app.
Qed.

Lemma transfer_shape c next e last es : transfer_recorded l c next e = Some (last,es) ->
  es=[] \/ exists a t, return_ok l a = true /\ (es=[Push a t] \/ es=[Pop a t]).
Proof.
  destruct e; cbn [transfer_recorded]; repeat match goal with
    |- context [match ?x with _ => _ end] => destruct x eqn:? end;
    intros H; try discriminate; injection H as <- <-; eauto 8.
Qed.

Lemma exit_run b c last es d flat s : In (Code b) (sections p) ->
  transfer_recorded l c (after p b) (terminator b) = Some (last,es) ->
  access_trace es d flat -> images_ok base images s ->
  rip s = w64 (base + ends (start b) (body b)) -> matches loc c d flat s ->
  exists k t, segment k s t /\ rip t = w64 (pc_word loc (Blocks.rip last)) /\
    kmasks t=kmasks s /\ matches loc last (data_after p es d) (replay p loc es d flat) t.
Proof.
  intros InB E A Im PC [R [F [L B]]].
  assert (Site : In (after p b,terminator b) (exits p)).
  { apply in_flat_map. exists (Code b); split; [exact InB|now left]. }
  assert (Start : ends (start b) (body b) = exit_offset (after p b) (terminator b)).
  { unfold ends,exit_offset,after,block_bytes. rewrite length_app,Nat2Z.inj_add; ring. }
  rewrite Start in PC.
  pose proof (transfer_shape _ _ _ _ _ E) as Shape.
  assert (OK : Forall (slot_ok loc pol s) es).
  { destruct Shape as [->|[a [target [Good [-> | ->]]]]]; constructor; try constructor.
    - apply Slots,Good.
    - apply (permitted_cell _ _ _ (Push a target) (ReturnSlot a) 8 A); [now left|reflexivity|reflexivity].
    - apply Slots,Good.
    - rewrite (flat_load 8 _ _ B). exact (pop_trace _ _ _ A [] a target [] eq_refl). }
  destruct (Transfers.certified _ _ (proj2 Cert) _ _ Site loc pol l c last es s Im R F PC E OK)
    as [t [Run [End [Reg [Flag [Mem [Vec [Masks _]]]]]]]].
  eexists _,t. split.
  { constructor;[exact Run|]. intros perm [Text [_ ReadSlot]].
    assert (Dec:decoded images (after p b) (terminator b)).
    { pose proof (member_map_eq _ _ _ (proj2 Cert) _ Site) as D.
      unfold Transfers.actual in D;cbn [fst snd] in D;unfold decoded;destruct (exit_line _);auto. }
    eapply RegionAccess.exit_checked;[exact Im|exact Text|exact PC|exact Dec|exact R|exact ReadSlot|exact (pop_region _ _ _ A)|exact E|exact Run]. }
  split; [exact End|]. split; [exact Masks|]. split; [exact Reg|]. split; [exact Flag|].
  unfold data_after. rewrite (proj1 (transfer_events _ _ _ _ _ _ E)). split.
  - intros j z J. unfold lane. rewrite Vec. apply L,J.
  - intro x. rewrite Mem. destruct Shape as [->|[a [target [_ [-> | ->]]]]]; try apply B.
    cbn [stack_bytes fold_left replay write_event]. unfold write_bytes. destruct (_ && _)%bool; [reflexivity|apply B].
Qed.

Lemma lookup_block ss off b : lookup ss off = Some b -> start b = off /\ In (Code b) ss.
Proof.
  induction ss as [|[h|bs] rest IH]; cbn [lookup]; try discriminate.
  - destruct (start h =? off) eqn:S.
    + intros [= <-]. split; [now apply Z.eqb_eq|now left].
    + intro H. destruct (IH H); split; [assumption|now right].
  - intro H. destruct (IH H); split; [assumption|now right].
Qed.

Theorem recorded_run fuel : forall c last es d flat s,
  record_path fuel p l c = Some (last,es) -> access_trace es d flat ->
  gpr_words (Blocks.gpr c) -> images_ok base images s ->
  rip s = w64 (pc_word loc (Blocks.rip c)) -> matches loc c d flat s ->
  exists k t, segment k s t /\ rip t = w64 (pc_word loc (Blocks.rip last)) /\
    kmasks t=kmasks s /\ matches loc last (data_after p es d) (replay p loc es d flat) t.
Proof.
  induction fuel as [|n IH]; intros c last es d flat s Path A W Im PC M;
    cbn [record_path Blocks.walk] in Path; destruct (Blocks.rip c) eqn:At; try discriminate;
    try solve [injection Path as <- <-; exists O,s; split; [apply RegionAccess.empty|]; split; [now rewrite At|exact (conj eq_refl M)]].
  unfold dispatch_recorded at 1 in Path; unfold at_block at 1 in Path. rewrite At in Path.
  destruct (lookup (sections p) address) as [b|] eqn:Look; [|discriminate].
  unfold run_block at 1 in Path;unfold finish_block at 1 in Path. destruct (exec_body p l c (body b)) as [[mid ops]|] eqn:Body; [|discriminate].
  destruct (transfer_recorded l mid (after p b) (terminator b)) as [[u transfers]|] eqn:Exit; [|discriminate].
  cbn [option_map] in Path. fold (record_path n p l u) in Path.
  destruct (record_path n p l u) as [[v tail]|] eqn:Path'; [|discriminate]. injection Path as <- <-.
  destruct (lookup_block _ _ _ Look) as [Start InB].
  destruct (trace_split _ _ _ _ A) as [AtBlock Later].
  destruct (trace_split _ _ _ _ AtBlock) as [AtBody AtExit]. unfold data_after in AtExit; rewrite data_events in AtExit.
  assert (InSites : forall x, In x (body_sites p (start b) (body b)) -> In x (sites p)).
  { intros x I. apply in_flat_map. exists (Code b). auto. }
  destruct (body_run _ (start b) c mid ops d flat s InSites AtBody Body W Im
    ltac:(rewrite Start; exact PC) M) as [k [t [First [End [K1 Mt]]]]].
  destruct (exit_run b mid u transfers _ _ t InB Exit AtExit
    (images_after _ _ _ _ _ _ Out Im (RegionAccess.plain First)) End Mt) as [j [u' [Second [End' [K2 Mu]]]]].
  destruct (body_preserves_words _ _ _ _ _ _ W Body) as [Wmid _].
  assert (Wu : gpr_words (Blocks.gpr u)) by (eapply transfer_preserves_words; [exact Wmid|unfold Blocks.transfer; now rewrite Exit]).
  rewrite data_after_app,replay_app in Later. unfold data_after at 2 3 in Later. rewrite ?data_events in Later.
  destruct (IH _ _ _ _ _ _ Path' Later Wu (images_after _ _ _ _ _ _ Out
    (images_after _ _ _ _ _ _ Out Im (RegionAccess.plain First)) (RegionAccess.plain Second)) End' Mu) as [m [endstate [Third [Back [K3 Final]]]]].
  exists (k+(j+m))%nat,endstate. split; [eapply RegionAccess.append; [exact First|eapply RegionAccess.append;eassumption]|].
  split; [exact Back|]. split; [now rewrite K3,K2,K1|]. rewrite !replay_app,!data_after_app. unfold data_after in *. rewrite !data_events. exact Final.
Qed.

End Trace.

(* The byte-result premise of each routine already contains the prefix
   witnesses. The final abstract data is unique since ordinary Blocks.step
   is deterministic and Caller has no successor. *)
Theorem byte_run_with_access initial final before after s writable_bytes :
  returns p l initial final -> byte_execution p l loc tracked writable_bytes initial final before after ->
  (forall x, writable_bytes x -> writable pol x = true) ->
  images_ok base images s -> rip s = w64 (pc_word loc (Blocks.rip (fst initial))) ->
  matches loc (fst initial) (snd initial) before s ->
  exists k t, RegionAccess.segment loc l raw pol (RegionAccess.pop_region loc (fst initial) writable_bytes) k s t /\ rip t = w64 (caller_pc loc) /\
    kmasks t=kmasks s /\ matches loc (fst final) (snd final) after t.
Proof.
  intros Ret [W [_ [_ [_ [fuel [es [E [-> [Write [Read Pop]]]]]]]]]] Allow Im PC M.
  assert (Trace : access_trace (RegionAccess.pop_region loc (fst initial) writable_bytes) es (snd initial) before).
  { constructor.
    - intros x X. apply Allow,Write,X.
    - intros pre tail Eq. exact (proj2 (proj2 (Read _ _ Eq))).
    - intros a t Member;destruct (RegionAccess.pop_source _ _ _ _ (proj2(proj2(record_path_sound _ _ _ _ _ _ E))) Member)
        as [Incoming|[word Pushed]];[now left|right].
      intros x Inside;apply Write;exists (Push a word),(ReturnSlot a);auto.
    - exact Pop. }
  pose proof (proj1 (record_path_sound _ _ _ _ _ _ E)) as Path.
  pose proof (path_returns _ _ _ _ _ _ Path (snd initial)) as Run.
  replace (fst initial,snd initial) with initial in Run by now destruct initial.
  pose proof (return_unique _ _ _ _ _ Ret Run) as Same.
  destruct (recorded_run _ _ _ _ _ _ _ _ E Trace (proj1 (W initial (here _ _ _))) Im PC M) as [k [t [X [Back Post]]]].
  exists k,t. split; [exact X|]. split; [rewrite (proj2 Ret) in Back;exact Back|].
  apply (f_equal (@snd _ _)) in Same. cbn [snd] in Same. now rewrite Same.
Qed.
End Path.
