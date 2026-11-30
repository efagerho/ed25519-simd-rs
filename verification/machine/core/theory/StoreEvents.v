(* Recover the exact written bytes from a successful core run.
   Each step reports its executing RIP. The events cover exactly the bytes
   that a store policy must permit, even when their contents did not change. *)
From Coq Require Import List Bool ZArith Lia.
From Machine.core Require Import Bits Instr Decode State Step.
From Machine.core.theory Require Policy.
From Machine.core.theory Require WriteTrace ByteRanges.
Import ListNotations. Local Open Scope Z_scope.
Module W:=WriteTrace.

Definition permits pol (ws:list W.store):=
 forallb (fun w=>permitted pol (W.address w) (W.size w)) ws.

Lemma permitted_events pol ws : permits pol ws=true <->
 W.confined (fun x=>writable pol x=true) ws.
Proof.
 unfold permits,W.confined;rewrite forallb_forall,Forall_forall;split;intros H w InW.
 - intros x X;exact (Policy.permitted_in _ _ _ x (H w InW) X).
 - unfold permitted;apply forallb_forall;intros i I;apply in_seq in I;apply (H w InW);
     unfold W.touches;lia.
Qed.

Definition replayed s t ws:=forall x,byte t x=W.replay (byte s) ws x.
Definition event ip a n f:=W.Store ip a n (fun i=>f i mod 256).
Definition gates (op:policy->option state) t ws:=forall pol,
 op pol=if permits pol ws then Some t else None.
Definition recorded ip (op:policy->option state) s t ws:=
 Forall (fun w=>W.pc w=ip) ws /\ gates op t ws /\ replayed s t ws.

Lemma primitive ip pol s a n f t : store pol s a n f=Some t ->
 recorded ip (fun p=>store p s a n f) s t [event ip a n f].
Proof.
 unfold store;destruct (permitted pol a n);[intros [= <-]|discriminate].
 split;[repeat constructor|split].
 - intros p;unfold permits;cbn;now rewrite andb_true_r.
 - intros x;unfold byte,W.replay,W.commit,event;cbn [fold_left W.address W.size W.payload with_mem mem].
   unfold write_mem,ByteRanges.write_bytes;destruct ((a<=?x)&&(x<?a+Z.of_nat n));reflexivity.
Qed.

Lemma merge s u t xs ys : replayed s u xs -> replayed u t ys -> replayed s t (xs++ys).
Proof.
 intros A B x;rewrite W.replay_app,B;apply W.replay_ext,A.
Qed.

Lemma lanes ip pol base on v : forall n j s t,store_lanes pol s base on v j n=Some t ->
 exists ws,recorded ip (fun p=>store_lanes p s base on v j n) s t ws.
Proof.
 induction n as [|n IH];intros j s t;cbn [store_lanes].
 - intros [= <-];exists [];split;[apply Forall_nil|split;[intro p|intro x];reflexivity].
 - destruct (on j);[|apply IH].
   destruct (store pol s _ 8 _) as [u|] eqn:First;[|discriminate].
   intro Tail;destruct (IH (S j) u t Tail) as (ws & Sites & Continue & End).
   destruct (primitive ip _ _ _ _ _ _ First) as [Site [Begin Start]].
   exists (event ip (base+8*Z.of_nat j) 8 (byte_of (v j))::ws);split;[constructor;[reflexivity|exact Sites]|split].
   + intros p;rewrite Begin;cbn [permits forallb W.address W.size event];rewrite andb_true_r.
     destruct (permitted p _ 8);[apply Continue|reflexivity].
   + exact (merge _ _ _ _ _ Start End).
Qed.

(* All memory writes in exec go through store or store_lanes. Decomposing
   that definition supplies the address, width and payload of each event. *)
Lemma instruction pol i next s t : exec pol i next s=Some t ->
 exists ws,recorded (rip s) (fun p=>exec p i next s) s t ws.
Proof.
 intros H;destruct i;unfold exec in H|-*;Policy.crack H;
 match goal with E:Some _=Some ?u |- _ => apply Policy.some_inj in E;subst u end.
 all: try solve [exists [];split;[apply Forall_nil|split;[|intro x;reflexivity]];intro;
   repeat match goal with E:?x=_ |- context[?x] => rewrite E end;reflexivity].
 all: match goal with
 | P:store ?policy ?before ?a ?n ?val=Some ?u |- _ =>
   destruct (primitive (rip s) _ _ _ _ _ _ P) as [Sites [Gate Mem]];
   exists [event (rip s) a n val];split;[exact Sites|split;[|exact Mem]]
 | P:store_lanes ?policy ?before ?a ?on ?v ?j ?n=Some ?u |- _ =>
   destruct (lanes (rip s) _ _ _ _ _ _ _ _ P) as (ws & Sites & Gate & Mem);
   exists ws;split;[exact Sites|split;[|exact Mem]]
 end.
 all: let outer:=fresh "outer" in intro outer;
   repeat match goal with E:?x=_ |- context[?x] => rewrite E end;
   rewrite Gate;destruct (permits outer _);reflexivity.
Qed.

Inductive trace : state -> nat -> state -> list W.store -> Prop :=
 | done s : trace s 0 s []
 | next s t u n own tail : recorded (rip s) (fun p=>step p s) s t own ->
   trace t n u tail -> trace s (S n) u (own++tail).

Theorem of_run pol n : forall s t,run pol n s=Some t -> exists ws,trace s n t ws.
Proof.
 induction n as [|n IH];intros s t;cbn [run];[intros [= <-];exists [];constructor|].
 destruct (step pol s) as [u|] eqn:Head;[|discriminate]. intro Tail.
 destruct (IH _ _ Tail) as [ws Rest];unfold step in Head.
 destruct (decode (window s)) as [[len i]|] eqn:D;[|discriminate].
 destruct (instruction _ _ _ _ _ Head) as [own Data].
 exists (own++ws);eapply next;[|exact Rest];unfold step;rewrite D;exact Data.
Qed.

Theorem replay s n t ws : trace s n t ws -> replayed s t ws.
Proof. induction 1 as [s|s u t n own tail [_ [_ Head]] Path IH];[intro x;reflexivity|eapply merge;eassumption]. Qed.
Theorem policies s n t ws : trace s n t ws -> gates (fun p=>run p n s) t ws.
Proof.
 induction 1 as [s|s u t n own tail [_ [Head _]] Path IH];intro p;[reflexivity|].
 cbn [run];rewrite Head;unfold permits;rewrite forallb_app;
 destruct (forallb _ own);[apply IH|reflexivity].
Qed.

(* A caller that consumes only an abstract result may recover the history
   from one actual run. The stored bytes come from the core instructions. *)
Theorem history pol n s t region before after :
 run pol n s=Some t -> (forall x,writable pol x=true -> region x) ->
 (forall x,byte s x=before x) -> (forall x,byte t x=after x) ->
 exists ws,W.confined region ws /\ forall x,after x=W.replay before ws x.
Proof.
 intros Run Allowed Input Output;destruct (of_run _ _ _ _ Run) as [ws Path].
 pose proof (policies _ _ _ _ Path pol) as Gates;cbv beta in Gates;rewrite Run in Gates.
 destruct (permits pol ws) eqn:Safe;[|discriminate];apply permitted_events in Safe.
 exists ws;split;[eapply Forall_impl;[|exact Safe];intros w P x X;apply Allowed,P,X|].
 intro x;rewrite <-Output,(replay _ _ _ _ Path);apply W.replay_ext,Input.
Qed.
