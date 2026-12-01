(* Lift a scalar cursor that returns through a branch or a counted loop.
   Its invariant supplies the readable operands of each reachable instruction.
   Instruction fetch, stores and the destination state use the core semantics. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds
 sym.cursors.MappedFetch core.theory.WriteTrace sym.regions.MemoryGeometry.
From Machine Require sym.cursors.ScalarBytes sym.cursors.ScalarWords.
From Machine.core Require Import Bits State Decode Step.
From Machine.core.theory Require Permissions Basics BlockAccess Images.
From Machine Require Import sym.cursors.Related sym.cursors.FetchSim.
Import ListNotations. Local Open Scope Z_scope.
Module L:=ScalarBytes.
Module G:=Machine.core.Access.

(* A caller may already have an exact instruction count and a certified
   straight-line prefix ending in a control transfer. Reuse that run and
   check the operand permissions on its physical entry state. *)
Theorem block perm writes allowed o text off n (pre:State.state->Prop) st cf bank c last ws :
 (forall x,allowed x <-> State.writable writes x=true) ->
 fits64 o (Z.of_nat(length text)) ->
 (forall x,o<=x<o+Z.of_nat(length text) -> ~allowed x) ->
 (forall j,(j<length text)%nat -> G.executable perm (o+Z.of_nat j)=true) ->
 BlockAccess.operands perm writes o text off n pre -> pre c ->
 MappedFetch.mapped (LinkedCalls.mem st) o text -> well_formed st ->
 tied o (L.State (L.Running off) st cf) bank c ->
 MappedFetch.run n (L.fetch o text) (L.State (L.Running off) st cf)=Some(last,ws) ->
 confined allowed ws ->
 exists t,G.run perm writes n c=Some t /\ tied o last bank t.
Proof.
 intros Allows Fit Apart Exec Operands Pre Map W T Trace Safe.
 pose proof (run_lift _ _ _ _ _ _ _ Trace Safe Map Apart) as Live.
 destruct (run_sim writes allowed (fun x=>proj1(Allows x)) _ _ _ _ _ _ _ _
   Fit Apart Live Safe Map W T) as (t & Run & End).
 exists t;split;[|exact End].
 eapply BlockAccess.run_symbol;[exact (rd_image W (tied_state _ _ _ _ T) Map)|exact Fit|
   |exact Exec|exact Operands|exact (tied_pc _ _ _ _ T)|exact Pre|exact Run].
 intros j J;apply Bool.not_true_is_false;intro X;apply (Apart (o+Z.of_nat j) ltac:(lia)),Allows,X.
Qed.

(* A certified prefix consumes the exact count and preserves the live mask
   bank on any scalar trace from this state. Composition splits that same
   trace, so the suffix receives the CPU and memory produced by the prefix. *)
Definition checked perm writes allowed o text n st := forall last ws ks c,
 mapped (LinkedCalls.mem (L.cpu_state st)) o text -> well_formed (L.cpu_state st) ->
 tied o st ks c -> MappedFetch.run n (L.fetch o text) st=Some(last,ws) ->
 confined allowed ws -> exists u,G.run perm writes n c=Some u /\ tied o last ks u.

Lemma checked_block perm writes allowed o text off n st cf pre :
 (forall x,allowed x <-> State.writable writes x=true) ->
 fits64 o (Z.of_nat(length text)) ->
 (forall x,o<=x<o+Z.of_nat(length text) -> ~allowed x) ->
 (forall j,(j<length text)%nat -> G.executable perm (o+Z.of_nat j)=true) ->
 BlockAccess.operands perm writes o text off n pre ->
 (forall ks c,well_formed st -> related st cf ks c -> pre c) ->
 checked perm writes allowed o text n (L.State (L.Running off) st cf).
Proof.
 intros W Fit RO X Ops Pre last ws ks c Im Words At Run Safe.
 eapply block;[exact W|exact Fit|exact RO|exact X|exact Ops| |exact Im|exact Words|exact At|exact Run|exact Safe].
 exact (Pre _ _ Words (tied_state _ _ _ _ At)).
Qed.

Lemma checked_append perm writes allowed o text n m st :
 (forall x,o<=x<o+Z.of_nat(length text) -> ~allowed x) ->
 checked perm writes allowed o text n st ->
 (forall mid ws,MappedFetch.run n (L.fetch o text) st=Some(mid,ws) ->
    checked perm writes allowed o text m mid) ->
 checked perm writes allowed o text (n+m) st.
Proof.
 intros RO Head Tail last ws ks c Im Words At Run Safe.
 destruct (MappedFetch.run_split _ n _ _ _ _ Run) as (mid & pre & rest & Prefix & Suffix & ->).
 apply Forall_app in Safe as [Own More].
 destruct (Head _ _ _ _ Im Words At Prefix Own) as (u & First & Mid).
 assert (Map:mapped (LinkedCalls.mem (L.cpu_state mid)) o text).
 { rewrite (L.steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ Prefix));exact (keep_image _ _ _ _ _ Im RO Own). }
 pose proof (ScalarWords.mapped_run_wf _ _ _ _ _ _ Words (run_lift _ _ _ _ _ _ _ Prefix Own Im RO)) as W.
 destruct (Tail _ _ Prefix _ _ _ _ Map W Mid Suffix More) as (v & Last & End).
 exists v;split;[exact (Permissions.run_append _ _ _ _ _ _ _ First Last)|exact End].
Qed.

Section Routine.
Variables (origin:Z) (text:list Z) (permissions:G.permissions) (writes:State.policy).
Variable allowed:Z->Prop.
Hypothesis permits:forall x,allowed x -> State.writable writes x=true.
Hypothesis fit:fits64 origin (Z.of_nat(length text)).
Hypothesis executable:forall j,(j<length text)%nat -> G.executable permissions (origin+Z.of_nat j)=true.
Variable invariant:L.state->Prop.
Hypothesis preserve:forall st t ws,invariant st -> L.fetch origin text st=Some(t,ws) -> invariant t.
Hypothesis operands:forall off s cf ks c,invariant (L.State (L.Running off) s cf) ->
 well_formed s -> related s cf ks c -> exists n i,
 Images.fetch [(0,text)] off=Some(n,i) /\
 Permissions.data_allowed (G.readable permissions) c (origin+off+Z.of_nat n) i.

Local Lemma one st ks c t ws : MappedFetch.mapped (LinkedCalls.mem (L.cpu_state st)) origin text ->
 well_formed (L.cpu_state st) -> tied origin st ks c -> invariant st ->
 L.fetch origin text st=Some(t,ws) -> confined allowed ws ->
 exists u,G.step permissions writes c=Some u /\ tied origin t ks u.
Proof.
 intros Map W T Inv F Safe;destruct st as [[off|back] s cf];[|discriminate].
 destruct (operands _ _ _ _ _ Inv W (tied_state _ _ _ _ T)) as (n & i & D & Data).
 assert (Im:Images.images_ok origin [(0,text)] c).
 { apply Images.one_image;[|exact fit].
   exact (rd_image W (tied_state _ _ _ _ T) Map). }
 assert (Ex:BlockAccess.executable (G.executable permissions) origin [(0,text)]).
 { apply BlockAccess.one_executable;exact executable. }
 pose proof (tied_pc _ _ _ _ T) as PC.
 destruct (fetch_sim writes _ _ _ _ _ _ _ fit Map W T F
   (Forall_impl _ (fun w A x X=>permits x (A x X)) Safe)) as (u & S & U).
 exists u;split;[|exact U].
 rewrite (BlockAccess.fetched _ _ _ _ _ _ _ _ Im Ex PC D Data).
 now rewrite (Images.fetch_step _ _ _ _ _ _ _ Im PC D) in S.
Qed.

Local Lemma run n : forall st ks c t ws,
 (forall x,origin<=x<origin+Z.of_nat(length text) -> ~allowed x) ->
 MappedFetch.run n (MappedFetch.fetch origin (length text)) st=Some(t,ws) ->
 confined allowed ws -> MappedFetch.mapped (LinkedCalls.mem (L.cpu_state st)) origin text ->
 well_formed (L.cpu_state st) -> tied origin st ks c -> invariant st ->
 exists u,G.run permissions writes n c=Some u /\ tied origin t ks u.
Proof.
 induction n as [|n IH];intros st ks c t ws Apart R Safe Map W T Inv.
 - injection R as <- <-;exists c;exact (conj eq_refl T).
 - cbn [MappedFetch.run] in R.
   destruct (MappedFetch.fetch _ _ st) as [[mid own]|] eqn:F;[|discriminate].
   destruct (MappedFetch.run n _ mid) as [[last tail]|] eqn:Rest;[|discriminate].
   injection R as <- <-;apply Forall_app in Safe as [Own Tail].
   pose proof F as At;unfold MappedFetch.fetch in At;rewrite (snapshot_mapped _ _ _ Map) in At.
   destruct (one _ _ _ _ _ Map W T Inv At Own) as (u & Step & Next).
   assert (Map':MappedFetch.mapped (LinkedCalls.mem (L.cpu_state mid)) origin text).
   { rewrite (fetched_memory _ _ _ _ _ F);exact (keep_image _ _ _ _ _ Map Apart Own). }
   destruct (IH _ _ _ _ _ Apart Rest Tail Map' (ScalarWords.fetched_wf _ _ _ _ _ W At)
     Next (preserve _ _ _ Inv At)) as (v & More & End).
   exists v;split;[cbn [G.run];now rewrite Step|exact End].
Qed.

Theorem returning fuel e p q ks c : available e allowed origin text ->
 accounted e allowed p -> accounted e allowed q -> well_formed (machine p) ->
 related (machine p) (carry p) ks c -> State.rip c=w64(ip p) ->
 invariant (L.State (L.Running (ip p-origin)) (machine p) (carry p)) ->
 LinkedRun.returning origin (length text) fuel p=Some q ->
 exists n u,(n<=fuel)%nat /\ G.run permissions writes n c=Some u /\
 related (machine q) (carry q) ks u /\ State.rip u=w64(ip q).
Proof.
 intros [Image Apart] Paid End W R PC Inv Ret;unfold LinkedRun.returning in Ret.
 destruct (until_return _ _ _) as [[t ws]|] eqn:Until;[|discriminate];injection Ret as <-.
 destruct (returned_run _ _ _ _ _ _ Until) as (n & back & N & Trace & _).
 assert (Safe:confined allowed ws).
 { pose proof (proj1 End) as All;apply Forall_app in All as [_ Safe];exact Safe. }
 assert (T:tied origin (L.State (L.Running (ip p-origin)) (machine p) (carry p)) ks c).
 { split;[exact R|change (rip c=w64(origin+(ip p-origin)));rewrite PC;f_equal;ring]. }
 destruct (run _ _ _ _ _ _ Apart Trace Safe (image_after _ _ _ _ _ Paid Image Apart) W T Inv) as (u & Run & [Rel At]).
 exists n,u;split;[exact N|split;[exact Run|split;[exact Rel|]]].
 rewrite At;unfold LinkedRun.finish,absolute;cbn;now destruct (L.loc t).
Qed.
End Routine.
