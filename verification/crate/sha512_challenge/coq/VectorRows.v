(* Iterate a checked row load while retaining every earlier vector row.
   The client proves the instructions for one row at its actual address. *)
From Coq Require Import ZArith List Lia.
From Machine.core Require Import Bits State Access.
From Machine.core.theory Require Import Basics Reads.
From Machine.core.theory Require Permissions.
Local Open Scope Z_scope.
Module Guard:=Machine.core.Access.

Definition frame (s t:state):=(forall g,reg t g=reg s g) /\ (forall a,byte t a=byte s a) /\
 (forall k j,kbit t k j=kbit s k j) /\ zf t=zf s /\ cf t=cf s.
Lemma same s : frame s s.
Proof. repeat split;reflexivity. Qed.
Lemma trans_frame s u t : frame s u -> frame u t -> frame s t.
Proof.
 intros [G [M [K [Z C]]]] [G' [M' [K' [Z' C']]]];split;[intro;now rewrite G',G|].
 split;[intro;now rewrite M',M|split;[intros;now rewrite K',K|split;congruence]].
Qed.

Definition stored first (value:nat->nat->Z) (s t:state) n :=
 frame s t /\ (forall i j,(i<n)%nat -> (j<8)%nat -> lane t (first+i)%nat j=value i j) /\
 forall z j,(z<first \/ first+n<=z)%nat -> lane t z j=lane s z j.

Section Loads.
Variables (p:Guard.permissions) (pol:policy) (first limit ticks:nat) (site:nat->Z) (value:nat->nat->Z) (s:state).
Hypothesis row:forall i,(i<limit)%nat -> forall u,frame s u -> rip u=w64(site i) ->
 exists t,Guard.run p pol ticks u=Some t /\ rip t=w64(site (S i)) /\ frame u t /\
 (forall j,(j<8)%nat -> lane t (first+i)%nat j=value i j) /\
 forall z j,z<>(first+i)%nat -> lane t z j=lane u z j.

Theorem load_rows n : (n<=limit)%nat -> rip s=w64(site 0%nat) ->
 exists t,Guard.run p pol (n*ticks)%nat s=Some t /\ rip t=w64(site n) /\ stored first value s t n.
Proof.
 intros N At;induction n as [|i IH].
 - exists s;split;[reflexivity|split;[exact At|split;[apply same|split;[intros;lia|auto]]]].
 - destruct (IH ltac:(lia)) as (u & Run & PC & F & Prior & Other).
   destruct (row i ltac:(lia) u F PC) as (t & One & End & G & New & Kept).
   exists t;split;[replace (S i*ticks)%nat with (i*ticks+ticks)%nat by lia;eapply Permissions.run_append;eassumption|].
   split;[exact End|split;[exact (trans_frame _ _ _ F G)|split]].
   + intros k j K J;destruct (Nat.eq_dec k i) as [->|Diff];[apply New,J|rewrite Kept by lia;apply Prior;lia].
   + intros z j Z;rewrite Kept by lia;apply Other;lia.
Qed.
End Loads.
