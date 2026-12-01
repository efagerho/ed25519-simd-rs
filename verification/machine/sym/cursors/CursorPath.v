(* Compose byte-fetched scalar fragments across symbol boundaries. A cursor
   carries its cumulative store events. Confinement of the final log covers
   every fragment, including a same-value store at any intermediate PC. *)
From Coq Require Import ZArith List Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.ScalarWords
 sym.regions.MemoryGeometry core.theory.WriteTrace.
From Machine.core Require Bits State Step.
From Machine.core.theory Require BlockWalk.
From Machine Require Import sym.cursors.Related sym.cursors.FetchSim.
Import ListNotations.
Local Open Scope Z_scope.

Inductive limit := Count (n:nat) | Return (fuel:nat).
Definition execute o text l := match l with
 | Count n => segment o text n
 | Return fuel => returning o (length text) fuel end.

Section Path.
Variable image : Z -> list Z -> Prop.
Inductive path : cursor -> cursor -> Prop :=
 | stop p : path p p
 | more o code l p q last : image o code -> execute o code l p=Some q ->
     path q last -> path p last.

Lemma append p q t : path p q -> path q t -> path p t.
Proof.
 intros First Rest;induction First;[exact Rest|eapply more;eauto].
Qed.

(* A procedure assembled from segments has one continuous fetched path.
   These rules compose evidence without exposing intermediate store logs. *)
Definition follows (f:cursor->option cursor) := forall p q,f p=Some q -> path p q.
Lemma counts o code n : image o code -> follows (segment o code n).
Proof. intros I p q Run;eapply (more o code (Count n));[exact I|exact Run|apply stop]. Qed.
Lemma sequence f g : follows f -> follows g -> follows (fun p=>bind (f p) g).
Proof.
 intros F G p q;destruct (f p) as [u|] eqn:First;[|discriminate].
 intro Rest;eapply append;[exact (F _ _ First)|exact (G _ _ Rest)].
Qed.

Lemma preserves_words p q : path p q -> well_formed(machine p) -> well_formed(machine q).
Proof.
 induction 1 as [p|o code l p q last Im Run Tail IH];intro W;[exact W|apply IH].
 destruct l;[eapply segment_wf|eapply returning_wf];eassumption.
Qed.

Lemma extends o bs l p q : execute o bs l p=Some q -> exists ws, log q=log p++ws.
Proof.
 destruct l;cbn [execute];unfold segment,returning;
   match goal with |- context [option_map _ ?computation] =>
     destruct computation as [[s ws]|];[intros [= <-];now exists ws|discriminate] end.
Qed.

Lemma suffix p t : path p t -> exists ws,log t=log p++ws.
Proof.
 induction 1 as [p|o bs l p q t Im Run Rest [tail E]].
 - exists [];now rewrite app_nil_r.
 - destruct (extends _ _ _ _ _ Run) as [ws F]. exists (ws++tail);now rewrite E,F,app_assoc.
Qed.

Variable (e:cpu) (allowed:Z->Prop) (pol:State.policy).
Hypothesis permits : forall x,allowed x -> State.writable pol x=true.
Hypothesis placed : forall o bs,image o bs -> fits64 o (Z.of_nat(length bs)) /\ available e allowed o bs.

Theorem sound p t : path p t -> confined allowed (log t) -> accounted e allowed p ->
 well_formed(machine p) -> forall ks c,related (machine p) (carry p) ks c -> State.rip c=Bits.w64(ip p) ->
 exists n v,Step.run pol n c=Some v /\ related (machine t) (carry t) ks v /\ State.rip v=Bits.w64(ip t).
Proof.
 induction 1 as [p|o bs l p q t Im Run Rest IH];intros Safe Paid W ks c R PC.
 - exists 0%nat,c;auto.
 - destruct (suffix _ _ Rest) as [tail Ext]. pose proof Safe as All.
   rewrite Ext in All;apply Forall_app in All as [QSafe _].
   assert (Own:forall ws,log q=log p++ws -> confined allowed ws).
   { intros ws E;rewrite E in QSafe;now apply Forall_app in QSafe as [_ QSafe]. }
   destruct (placed _ _ Im) as [Fit [Map Apart]].
   pose proof (image_after _ _ _ _ _ Paid Map Apart) as Live.
   assert (One:exists k u,Step.run pol k c=Some u /\ related (machine q) (carry q) ks u /\
     State.rip u=Bits.w64(ip q) /\ well_formed(machine q) /\ replays e q).
   { destruct l as [n|fuel];cbn [execute] in Run.
     - destruct (segment_sim pol allowed permits _ _ _ _ _ _ _ Fit Apart Run Own Live W R PC) as [u [Steps [U At]]].
       exists n,u;split;[exact Steps|split;[exact U|split;[exact At|]]].
       split;[eapply segment_wf;eassumption|eapply segment_memory;[exact (proj2 Paid)|exact Run]].
     - destruct (returning_sim pol allowed permits _ _ _ _ _ _ _ Fit Apart Run Own Live W R PC) as [n [u [_ [Steps [U At]]]]].
       exists n,u;split;[exact Steps|split;[exact U|split;[exact At|]]].
       split;[eapply returning_wf;eassumption|eapply returning_memory;[exact (proj2 Paid)|exact Run]]. }
   destruct One as [k [u [One [U [At [Wq Q]]]]]].
   destruct (IH Safe (conj QSafe Q) Wq ks u U At) as [n [v [Run' End]]].
   exists (k+n)%nat,v;split;[eapply Policy.run_append;eassumption|exact End].
Qed.
End Path.
