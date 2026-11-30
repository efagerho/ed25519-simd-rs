From Coq Require Import List ZArith.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch sym.cursors.ScalarBytes
 sym.cursors.ScalarWords sym.regions.WordBounds core.theory.WriteTrace.
From Machine Require sym.cursors.StoreHistory.
Local Open Scope Z_scope.

Definition valid_cursor entry allowed p :=
 accounted entry allowed p /\ well_formed (machine p).

(* A cursor that accounts for all preceding stores can still fetch each
   byte of an immutable symbol from the original entry image. *)
Lemma current {e allowed o text p} : available e allowed o text ->
 accounted e allowed p -> available (machine p) allowed o text.
Proof.
 intros [Image Apart] Paid;split;[exact (image_after _ _ _ _ _ Paid Image Apart)|exact Apart].
Qed.

(* A caller that only needs the resulting cursor need not establish register
   bounds. Both forms use the same original image and recorded stores. *)
Theorem advance e allowed o text n p off t ws :
 available e allowed o text -> accounted e allowed p -> ip p=o+off ->
 run n (ScalarBytes.fetch o text) (State (Running off) (machine p) (carry p))=Some(t,ws) ->
 confined allowed ws -> let q:=finish o p (t,ws) in
 segment o text n p=Some q /\ accounted e allowed q.
Proof.
 intros Image Paid PC R Safe;destruct (current Image Paid) as [Map Apart].
 destruct (segment_history _ _ _ _ _ _ _ _ PC Map Apart R Safe) as [Step History].
 exact (conj Step (account_history _ _ _ _ Paid History)).
Qed.

Arguments advance {e allowed} o text n {p off t ws} _ _ _ _ _.

Theorem checked e allowed local o text n p off t ws :
 LinkedRun.available e allowed o text ->
 (forall x,local x -> allowed x) -> valid_cursor e allowed p ->
 ip p=o+off ->
 run n (ScalarBytes.fetch o text) (State (Running off) (machine p) (carry p))=Some(t,ws) ->
 confined local ws -> let q:=finish o p (t,ws) in
 segment o text n p=Some q /\ valid_cursor e allowed q /\ StoreHistory.extends local p q.
Proof.
 intros Image Sub [Paid W] PC Run Safe q;destruct (current Image Paid) as [Map Apart].
 destruct (segment_history local o text n p off t ws PC Map
   (fun x X L=>Apart x X (Sub x L)) Run Safe) as [Step Log].
 split;[exact Step|split;[split|exact Log]].
 - exact (StoreHistory.account _ _ _ _ Paid (StoreHistory.lend _ _ _ _ Sub Log)).
 - exact (segment_wf _ _ _ _ _ W Step).
Qed.

Arguments checked {e allowed local o text n p off t ws} _ _ _ _ _ _.
