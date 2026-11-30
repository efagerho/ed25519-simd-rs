(* Compose fetched fragments across calls, preserving opmasks and the exact
   cursor reached. The caller supplies confinement once for the combined run. *)
From Coq Require Import List ZArith.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.MemoryGeometry
 core.theory.WriteTrace.
From Machine Require sym.masks.MaskTransfer sym.masks.MaskedWords sym.masks.MaskedResult sym.masks.PredicateBlock sym.masks.PredicateFlags.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Access BlockWalk.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.cursors.ScalarWords sym.cursors.CursorSegment.
From Machine Require sym.cursors.FetchSim sym.cursors.CursorPath sym.masks.BlockSim sym.masks.MaskSim sym.cursors.FetchAccess.
Import ListNotations. Local Open Scope Z_scope.

Definition at_cursor e allowed p bank c :=
 State.rip c=Bits.w64(ip p) /\ well_formed(machine p) /\ accounted e allowed p /\
 related (machine p) (carry p) bank c.

(* A counted scalar segment preserves the mask bank and its exact instruction
   count. Both cursors refer to the same immutable image and store policy. *)
Lemma counted e allowed pol o text n p q bank c :
 (forall x,allowed x -> State.writable pol x=true) ->
 fits64 o (Z.of_nat(length text)) -> available e allowed o text ->
 at_cursor e allowed p bank c -> accounted e allowed q ->
 segment o text n p=Some q ->
 exists t,Step.run pol n c=Some t /\ at_cursor e allowed q bank t.
Proof.
 intros Permit Fit [Map Apart] [PC [W [Paid R]]] End Run.
 destruct (FetchSim.segment_sim pol allowed Permit o text n p q bank c Fit Apart Run
   ltac:(intros ws E;pose proof (proj1 End) as Safe;rewrite E in Safe;now apply Forall_app in Safe as [_ Safe])
   (image_after _ _ _ _ _ Paid Map Apart) W R PC) as (t & Steps & Rel & At).
 exists t;split;[exact Steps|exact (conj At (conj (ScalarWords.segment_wf _ _ _ _ _ W Run) (conj End Rel)))].
Qed.

(* A byte-fetched block checked for reads and writes yields a cursor at
   its exact architectural destination, with the same incoming mask bank. *)
Lemma checked_counted e allowed perm pol o text n p off last ws :
 FetchAccess.checked perm pol allowed o text n
   (ScalarBytes.State (ScalarBytes.Running off) (machine p) (carry p)) ->
 available e allowed o text -> ip p=o+off ->
 MappedFetch.run n (ScalarBytes.fetch o text) (ScalarBytes.State (ScalarBytes.Running off) (machine p) (carry p))=Some(last,ws) ->
 confined allowed ws -> forall ks c,at_cursor e allowed p ks c ->
 exists t,Machine.core.Access.run perm pol n c=Some t /\ at_cursor e allowed (finish o p (last,ws)) ks t.
Proof.
 intros Check Image PC Raw Safe ks c [IP [W [Paid R]]].
 assert (At:FetchSim.tied o (ScalarBytes.State (ScalarBytes.Running off) (machine p) (carry p)) ks c)
   by (split;[exact R|change (State.rip c=Bits.w64(o+off));now rewrite <-PC]).
 destruct (Check _ _ _ _ (proj1(CursorSegment.current Image Paid)) W At Raw Safe) as (t & Run & End).
 destruct (CursorSegment.advance _ _ _ Image Paid PC Raw Safe) as [Trace Done].
 exists t;split;[exact Run|exact (conj (FetchSim.tied_pc _ _ _ _ End)
   (conj (ScalarWords.segment_wf _ _ _ _ _ W Trace) (conj Done (FetchSim.tied_state _ _ _ _ End))))].
Qed.

Section Program.
Variables (e:cpu) (allowed:Z->Prop) (pol:State.policy).

Record execution_fragment (execute:nat->State.state->option State.state) p (ks:MaskTransfer.bank) q (out:MaskTransfer.bank) : Prop := {
 suffix : exists ws,log q=log p++ws;
 native : forall c,at_cursor e allowed p ks c -> confined allowed (log q) ->
   exists n t,execute n c=Some t /\ at_cursor e allowed q out t
}.

Definition fragment := execution_fragment (Step.run pol).
Definition checked_fragment perm := execution_fragment (Machine.core.Access.run perm pol).

Lemma forget_reads perm p ks q out : checked_fragment perm p ks q out -> fragment p ks q out.
Proof.
 intros [Tail Run];constructor;[exact Tail|]. intros c At Safe.
 destruct (Run c At Safe) as (n & t & Steps & End).
 exists n,t;split;[exact (Access.run_erases _ _ _ _ _ Steps)|exact End].
Qed.

Lemma compose p ks q k r out : fragment p ks q k -> fragment q k r out ->
 fragment p ks r out.
Proof.
 intros [Left Run] [[tail Right] Next];constructor.
 - destruct Left as [xs L];exists (xs++tail);now rewrite Right,L,app_assoc.
 - intros c Initial Final. pose proof Final as Middle.
   rewrite Right in Middle;apply Forall_app in Middle as [Middle _].
   destruct (Run c Initial Middle) as [n [u [A U]]].
   destruct (Next u U Final) as [m [t [B T]]].
   exists (n+m)%nat,t;split;[eapply BlockWalk.run_app;eassumption|exact T].
Qed.

Variable image : Z->list Z->Prop.
Hypothesis permits : forall x,allowed x -> State.writable pol x=true.
Hypothesis placed : forall o bs,image o bs -> fits64 o (Z.of_nat(length bs)) /\ available e allowed o bs.

Lemma scalar p q ks : CursorPath.path image p q -> fragment p ks q ks.
Proof.
 intro Path;constructor;[exact (CursorPath.suffix _ _ _ Path)|].
 intros c [PC [W [Paid R]]] Safe.
 destruct (CursorPath.sound image e allowed pol permits placed _ _ Path Safe Paid W ks c R PC)
   as [n [t [Run [End At]]]].
 exists n,t;split;[exact Run|]. split;[exact At|split;[eapply CursorPath.preserves_words;eassumption|]].
 split;[split;[exact Safe|]|exact End].
 destruct Paid as [_ Mem];clear -Path Mem.
 revert Mem;induction Path as [p|o bs l p q last Im Run Rest IH];intro Mem;[exact Mem|apply IH].
 destruct l;[eapply segment_memory|eapply returning_memory];eassumption.
Qed.

(* Fixed-size blocks retain their instruction count so that a caller can
   check the decoded operands on exactly the same physical execution. *)
Record fixed n p (ks:MaskTransfer.bank) q (out:MaskTransfer.bank) : Prop := {
 fixed_suffix : exists ws,log q=log p++ws;
 fixed_native : forall c,at_cursor e allowed p ks c -> confined allowed (log q) ->
   exists t,Step.run pol n c=Some t /\ at_cursor e allowed q out t
}.

Lemma forget_count n p ks q out : fixed n p ks q out -> fragment p ks q out.
Proof.
 intros [Tail Run];constructor;[exact Tail|]. intros c Cur Safe.
 destruct (Run c Cur Safe) as (t & Steps & End);exists n,t;auto.
Qed.

Lemma fixed_compose a b p ks q k r out : fixed a p ks q k -> fixed b q k r out ->
 fixed (a+b) p ks r out.
Proof.
 intros [[xs X] First] [[ys Y] Last];constructor.
 - exists (xs++ys);now rewrite Y,X,app_assoc.
 - intros c Cur Safe;pose proof Safe as Mid;rewrite Y in Mid;apply Forall_app in Mid as [Mid _].
   destruct (First _ Cur Mid) as (u & Go & At);destruct (Last _ At Safe) as (t & Back & End).
   exists t;split;[eapply BlockWalk.run_app;eassumption|exact End].
Qed.

Lemma fixed_segment o bs n p q ks : image o bs -> segment o bs n p=Some q -> fixed n p ks q ks.
Proof.
 intros Im Run;constructor;[exact (CursorPath.extends o bs (CursorPath.Count n) p q Run)|].
 intros c Cur Safe;destruct (placed o bs Im) as [Fit Available].
 eapply counted;[exact permits|exact Fit|exact Available|exact Cur|split;[exact Safe|]|exact Run].
 eapply segment_memory;[exact (proj2(proj1(proj2(proj2 Cur))))|exact Run].
Qed.

(* A procedure preserves the caller's mask bank. Its count composes through
   the same option bind that runs the two cursor computations. *)
Definition counted_procedure n (f:cursor->option cursor) :=
 forall p q ks,f p=Some q -> fixed n p ks q ks.

Lemma counted_bind n m f g : counted_procedure n f -> counted_procedure m g ->
 counted_procedure (n+m) (fun p=>bind (f p) g).
Proof.
 intros First Last p q ks Run;destruct (f p) as [u|] eqn:Go;[|discriminate].
 eapply fixed_compose;[exact (First _ _ ks Go)|exact (Last _ _ ks Run)].
Qed.

Lemma segment_procedure o text n : image o text -> counted_procedure n (segment o text n).
Proof. intros Im p q ks Run;exact (fixed_segment o text n p q ks Im Run). Qed.

(* A mixed procedure may update the opmask bank. The next procedure
   receives the exact bank returned by its predecessor. *)
Definition counted_masks n (f:cursor->MaskTransfer.bank->option(cursor*MaskTransfer.bank)) :=
 forall p ks q out,f p ks=Some(q,out) -> fixed n p ks q out.

Lemma counted_keep n f : counted_procedure n f ->
 counted_masks n (fun p ks=>option_map (fun q=>(q,ks)) (f p)).
Proof.
 intros Run p ks q out;destruct (f p) as [u|] eqn:Done;[|discriminate].
 intros [= <- <-];exact (Run _ _ ks Done).
Qed.

Lemma masks_then n m f g : counted_masks n f -> counted_masks m g ->
 counted_masks (n+m) (fun p ks=>bind (f p ks) (fun '(q,k)=>g q k)).
Proof.
 intros F G p ks q out;destruct (f p ks) as [[u k]|] eqn:First;[|discriminate].
 intros Last;eapply fixed_compose;[exact (F _ _ _ _ First)|exact (G _ _ _ _ Last)].
Qed.

Lemma scalar_then n m f g : counted_procedure n f -> counted_masks m g ->
 counted_masks (n+m) (fun p ks=>bind (f p) (fun q=>g q ks)).
Proof.
 intros F G p ks q out;destruct (f p) as [u|] eqn:First;[|discriminate].
 intros Last;eapply fixed_compose;[exact (F _ _ ks First)|exact (G _ _ _ _ Last)].
Qed.

(* Register-only operators reuse the entry's memory and store history. *)
Lemma register_block p ks q out n : log q=log p -> mem(machine q)=mem(machine p) ->
 (well_formed(machine p) -> well_formed(machine q)) ->
 (forall c,well_formed(machine p) -> related (machine p) (carry p) ks c ->
   State.rip c=Bits.w64(ip p) -> exists t,Step.run pol n c=Some t /\
   related (machine q) (carry q) out t /\ State.rip t=Bits.w64(ip q)) -> fixed n p ks q out.
Proof.
 intros L M W Run;constructor;[exists [];now rewrite app_nil_r|].
 intros c [PC [WF [[_ Mem] R]]] Safe.
 destruct (Run c WF R PC) as [t [Steps [End At]]].
 exists t;split;[exact Steps|split;[exact At|split;[auto|split;[split;[exact Safe|]|exact End]]]].
 intro x;rewrite M,L;apply Mem.
Qed.

Lemma masked_count o ops p ks q out : MaskedResult.execute o ops p ks=Some(q,out) -> fixed (length ops) p ks q out.
Proof.
 intro Run.
 unfold MaskedResult.execute in Run;destruct (MaskedResult.assemble _ _) as [bs|] eqn:Enc;[|discriminate].
 pose proof Run as E;apply checked_inv in E as [v [Ev [_ ->]]].
 destruct (MaskedResult.stable _ _ _ _ _ _ Ev) as [_ [M [_ W]]].
 eapply register_block;[reflexivity|exact M|exact W|].
 intro c;apply (BlockSim.masked_block_sim pol o ops);unfold MaskedResult.execute;now rewrite Enc.
Qed.
Lemma masked o ops p ks q out : MaskedResult.execute o ops p ks=Some(q,out) -> fragment p ks q out.
Proof. intro H;eapply forget_count,masked_count,H. Qed.

Lemma predicate_count o ops p ks q out : PredicateBlock.execute o ops p ks=Some(q,out) -> fixed (length ops) p ks q out.
Proof.
 intro Run;pose proof (PredicateBlock.unchanged _ _ _ _ _ _ Run) as Same.
 eapply register_block;[|now rewrite Same|now rewrite Same|intro c;exact (BlockSim.predicate_sim pol _ _ _ _ _ _ c Run)].
 unfold PredicateBlock.execute in Run;destruct (MaskedWords.assemble _ _) as [bs|];[|discriminate].
 apply checked_inv in Run as [v [_ [_ ->]]];reflexivity.
Qed.
Lemma predicate o ops p ks q out : PredicateBlock.execute o ops p ks=Some(q,out) -> fragment p ks q out.
Proof. intro H;eapply forget_count,predicate_count,H. Qed.

Lemma flag_test k p ks q : PredicateFlags.test k p ks=Some q -> fragment p ks q ks.
Proof.
 intro Test;pose proof Test as View;unfold PredicateFlags.test in View.
 destruct (k<?8)%nat;[|discriminate]. destruct (fetches _ _);[|discriminate].
 injection View as <-. apply (forget_count 1);eapply register_block;try reflexivity;[intros W;exact W|].
 intros c W R At;destruct (MaskSim.test_sim pol _ _ _ _ c Test W R At) as [v [Tick End]].
 exists v;split;[cbn [Step.run];now rewrite Tick|exact End].
Qed.

Lemma transfer_count op p ks q out : MaskTransfer.tick op p ks=Some(q,out) -> fixed 1 p ks q out.
Proof.
 intro Run;constructor.
 - destruct (MaskTransfer.tick_inv _ _ _ _ _ Run) as [_ [_ E]].
   destruct (MaskTransfer.effect _ _ _) as [s k];destruct E as [-> _];exists [];now rewrite app_nil_r.
 - intros c [PC [W [[_ Mem] R]]] Safe.
   destruct (MaskSim.tick_sim pol _ _ _ _ _ _ Run W R PC) as [t [One [End At]]].
   destruct (MaskSim.tick_frame _ _ _ _ _ Run W) as [Wq [M [L _]]].
   exists t;split;[cbn [Step.run];now rewrite One|].
   split;[exact At|split;[exact Wq|split;[split;[exact Safe|]|exact End]]].
   intro x;rewrite M,L;apply Mem.
Qed.
Lemma transfer op p ks q out : MaskTransfer.tick op p ks=Some(q,out) -> fragment p ks q out.
Proof. intro H;eapply forget_count,transfer_count,H. Qed.
(* Apply these rules to the original option-valued procedures. Each bind
   uses the registers and opmask bank actually returned by its predecessor. *)
Definition certifies (f:cursor -> MaskTransfer.bank -> option(cursor*MaskTransfer.bank)) :=
 forall p ks q out,f p ks=Some(q,out) -> fragment p ks q out.
Lemma sequence f g : certifies f -> certifies g ->
 certifies (fun p ks=>bind (f p ks) (fun '(q,k)=>g q k)).
Proof.
 intros F G p ks r out;destruct (f p ks) as [[q k]|] eqn:A;[|discriminate].
 intro B;eapply compose;[exact (F _ _ _ _ A)|exact (G _ _ _ _ B)].
Qed.
Lemma keep f : CursorPath.follows image f ->
 certifies (fun p ks=>option_map (fun q=>(q,ks)) (f p)).
Proof.
 intros F p ks q out;destruct (f p) as [u|] eqn:A;[|discriminate].
 intros [= <- <-];apply scalar;exact (F _ _ A).
Qed.
Lemma stay : certifies (fun p ks=>Some(p,ks)).
Proof.
 intros p ks q out [= <- <-];constructor;[exists [];now rewrite app_nil_r|].
 intros c Start _;exists 0%nat,c;auto.
Qed.
Lemma enter_scalar f g : CursorPath.follows image f -> certifies g ->
 certifies (fun p ks=>bind (f p) (fun q=>g q ks)).
Proof.
 intros F G p ks r out;destruct (f p) as [q|] eqn:A;[|discriminate].
 intro B;eapply compose;[apply scalar;exact (F _ _ A)|exact (G _ _ _ _ B)].
Qed.
End Program.
