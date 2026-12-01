(* Lift the bytes and scalar segments of a linked batch child from an actual
   caller state. Placement and the store policy are shared across callees. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.ScalarWords core.theory.WriteTrace.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Program BlockAccess BlockWalk Images.
From Machine Require Import sym.cursors.Related sym.cursors.FetchSim.
From Machine Require sym.cursors.CursorPath sym.cursors.CursorProgram.
From Ed25519Simd.VerifyBatch Require Import Return LoadedImage BatchScalar.
Import ListNotations. Local Open Scope Z_scope.

Section Site.
Variables (pol:Equations.policy) (bias:Z) (e:cpu).
Hypothesis site:LoadedImage.environment pol bias e.
Local Notation cur:=(CursorProgram.at_cursor e (Return.writable e)).
Local Notation policy:=(Return.store_policy e).
Lemma loaded q bank s addr bs : cur q bank s -> In (addr,bs) (LoadedImage.children pol) ->
 Machine.core.theory.Program.loaded s (bias+addr) bs.
Proof.
 intros [_ [WF [Paid R]]] Symbol;apply (rd_image WF R).
 exact (proj1 (BatchScalar.mapped_now _ _ _ (LoadedImage.site_image site) _ _ _ Paid Symbol)).
Qed.

Lemma current_images sections p bank s :
 (forall a bs,In (a,bs) sections -> In (a,bs) (LoadedImage.children pol)) ->
 cur p bank s -> Images.images_ok bias sections s.
Proof.
 intros Member At a bs Here;specialize (Member _ _ Here).
 split;[exact (loaded _ _ _ _ _ At Member)|exact (proj1(LoadedImage.symbols _ _ _ _ (LoadedImage.site_image site) _ _ Member))].
Qed.

Lemma readonly_images sections :
 (forall a bs,In (a,bs) sections -> In (a,bs) (LoadedImage.children pol)) ->
 Images.readonly bias sections policy.
Proof.
 intros Member a bs Here j J;apply Bool.not_true_is_false;intro Write.
 eapply (LoadedImage.immutable _ _ _ _ (LoadedImage.site_image site) (bias+a+Z.of_nat j)).
 - left;exists a,bs;split;[apply Member,Here|unfold LoadedImage.extent;lia].
 - now apply Return.store_policy_spec.
Qed.

Lemma segment addr bs n p q bank s : In (addr,bs) (LoadedImage.children pol) ->
 cur p bank s -> accounted e (Return.writable e) q -> segment (bias+addr) bs n p=Some q ->
 exists t,Step.run policy n s=Some t /\ cur q bank t.
Proof.
 intro Im;apply CursorProgram.counted.
 - intro x;apply (proj2(store_policy_spec e x)).
 - exact (proj1 (LoadedImage.symbols _ _ _ _ (LoadedImage.site_image site) _ _ Im)).
 - exact (LoadedImage.symbol_available (LoadedImage.site_image site) Im).
Qed.

Lemma checked_block addr bs perm off n pre p ks c t :
 In (addr,bs) (LoadedImage.children pol) ->
 (forall j,(j<length bs)%nat -> Machine.core.Access.executable perm (bias+addr+Z.of_nat j)=true) ->
 BlockAccess.operands perm policy (bias+addr) bs off n pre -> cur p ks c ->
 ip p=bias+addr+off -> pre c -> Step.run policy n c=Some t ->
 Machine.core.Access.run perm policy n c=Some t.
Proof.
 intros Sym Fetch Data Cur At Before Run;pose proof (LoadedImage.site_image site) as Image.
 eapply BlockAccess.run_symbol;[exact (loaded _ _ _ _ _ Cur Sym)|
   exact (proj1(LoadedImage.symbols _ _ _ _ Image _ _ Sym))| |exact Fetch|exact Data|
   exact (eq_trans (proj1 Cur) (f_equal Bits.w64 At))|exact Before|exact Run].
 intros j J;apply Bool.not_true_is_false;intro H.
 apply (LoadedImage.immutable _ _ _ _ Image (bias+addr+Z.of_nat j));
   [left;exists addr,bs;split;[exact Sym|unfold LoadedImage.extent;lia]|now apply Return.store_policy_spec].
Qed.

Lemma segments addr bs a b p q r ks c : In (addr,bs) (LoadedImage.children pol) ->
 cur p ks c -> accounted e (Return.writable e) r ->
 LinkedRun.segment (bias+addr) bs a p=Some q -> LinkedRun.segment (bias+addr) bs b q=Some r ->
 exists t,Step.run policy (a+b) c=Some t /\ cur r ks t.
Proof.
 intros Im Cur End A B. destruct (CursorPath.extends _ _ (CursorPath.Count b) _ _ B) as [ws H].
 assert (Mid:accounted e (Return.writable e) q).
 { split;[pose proof (proj1 End) as Safe;rewrite H in Safe;apply Forall_app in Safe;exact (proj1 Safe)|
   eapply LinkedRun.segment_memory;[exact (proj2(proj1(proj2(proj2 Cur))))|exact A]]. }
 destruct (segment _ _ _ _ _ _ _ Im Cur Mid A) as (u & First & At).
 destruct (segment _ _ _ _ _ _ _ Im At End B) as (t & Last & Done).
 exists t;split;[eapply Policy.run_append;eassumption|exact Done].
Qed.
End Site.

(* The enclosing entry and every child share one placement and store policy. *)
From Ed25519Simd.VerifyBatch Require Import Audit.
From Machine Require Import sym.cursors.CursorPath.
From Machine Require Import sym.regions.MemoryGeometry.
Definition child_images pol bias o bs:=exists a,o=bias+a /\ In (a,bs) (LoadedImage.children pol).
Lemma children_placed pol bias e : LoadedImage.environment pol bias e -> forall o bs,
 child_images pol bias o bs -> fits64 o (Z.of_nat(length bs)) /\ available e (writable e) o bs.
Proof.
 intros [_ I] o bs [a [-> Im]];split;[exact (proj1(LoadedImage.symbols _ _ _ _ I _ _ Im))|
   exact (LoadedImage.symbol_available I Im)].
Qed.
Definition images pol bias pc text o bs := (o=bias+pc /\ bs=text) \/ child_images pol bias o bs.
Lemma placed pol bias pc text e : admissible pol bias pc text e -> (0<Scatter.count e)%nat ->
 forall o bs,images pol bias pc text o bs -> fits64 o (Z.of_nat(length bs)) /\ available e (writable e) o bs.
Proof.
 intros Adm Live;pose proof (callee_image _ _ _ _ _ Adm Live) as Im.
 intros o bs [[-> ->]|[a [-> InText]]].
 - destruct (batch_inputs _ _ _ _ _ Adm Live) as [_ [_ [[Fit Sep] _]]].
   exact (conj Fit (conj (entry_text _ _ _ _ _ Adm) Sep)).
 - exact (conj (proj1 (LoadedImage.symbols _ _ _ _ Im _ _ InText))
               (LoadedImage.symbol_available Im InText)).
Qed.

Theorem path_on_core pol bias pc text e p q bank t :
 admissible pol bias pc text e -> (0<Scatter.count e)%nat ->
 path (images pol bias pc text) p q -> accounted e (writable e) p -> well_formed(machine p) ->
 accounted e (writable e) q -> related (machine p) (carry p) bank t -> State.rip t=Bits.w64(ip p) ->
 exists n v,Step.run (store_policy e) n t=Some v /\ related (machine q) (carry q) bank v /\ State.rip v=Bits.w64(ip q).
Proof.
 intros Adm Live Path Paid Words Written R IP.
 eapply (CursorPath.sound _ e (writable e) (store_policy e) (fun x=>proj2(store_policy_spec e x)));
    [exact (placed _ _ _ _ _ Adm Live)|exact Path|exact (proj1 Written)|exact Paid|exact Words|exact R|exact IP].
Qed.
