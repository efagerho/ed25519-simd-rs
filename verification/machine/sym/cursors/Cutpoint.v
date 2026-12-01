From Coq Require Import List Bool ZArith Lia.
From Machine Require Import sym.cursors.WordSemantics sym.cursors.LinkedCalls sym.cursors.ScalarBytes sym.cursors.MappedFetch core.theory.WriteTrace.
Import ListNotations. Local Open Scope Z_scope.

(* Test the actual machine state at each boundary. Exhaustion and failed
   fetches both fail, including a failed fetch immediately before the exit. *)
Fixpoint until (fuel:nat) (at_exit:state->bool) (next:tick) s : option (state*list store) :=
 if at_exit s then Some (s,[]) else
 match fuel with
 | O => None
 | S k => match next s with
          | Some (mid,own) => option_map (fun '(t,tail) => (t,own++tail)) (until k at_exit next mid)
          | None => None end
 end.

Lemma sound fuel stop next : forall s t ws, until fuel stop next s=Some(t,ws) ->
 exists n, (n<=fuel)%nat /\ run n next s=Some(t,ws) /\ stop t=true.
Proof.
 induction fuel as [|fuel IH];intros s t ws H;cbn [until] in H;
 destruct (stop s) eqn:E;try discriminate;
 try solve [injection H as <- <-;exists 0%nat;split;[lia|auto]].
 destruct (next s) as [[mid own]|] eqn:F;[|discriminate].
 destruct (until fuel stop next mid) as [[last tail]|] eqn:R;[|discriminate].
 injection H as <- <-;destruct (IH _ _ _ R) as [n [B [Run End]]].
 exists (S n);split;[lia|split;[cbn [run];now rewrite F,Run|exact End]].
Qed.

(* At a terminal boundary every successful fixed-length execution ending
   there is the first hit. No assumption about the branch path is needed. *)
Lemma terminal_exact stop next (terminal:forall s,stop s=true -> next s=None) n :
 forall fuel s t ws, (n<=fuel)%nat -> run n next s=Some(t,ws) -> stop t=true ->
 until fuel stop next s=Some(t,ws).
Proof.
 induction n as [|n IH];intros fuel s t ws B R End.
 - injection R as <- <-;destruct fuel;cbn [until];now rewrite End.
 - destruct fuel as [|fuel];[lia|]. cbn [run] in R;cbn [until].
   destruct (stop s) eqn:E;[rewrite (terminal s E) in R;discriminate|].
   destruct (next s) as [[mid own]|] eqn:F;[|discriminate].
   destruct (run n next mid) as [[last tail]|] eqn:T;[|discriminate].
   injection R as <- <-;now rewrite (IH fuel _ _ _ ltac:(lia) T End).
Qed.

Definition outside size s := match loc s with
 | Returned _ => true
 | Running pc => (pc <? 0) || (Z.of_nat size <=? pc)
 end.

Lemma outside_terminal o size s : outside size s=true -> MappedFetch.fetch o size s=None.
Proof.
 destruct s as [[pc|ip] s c];[|reflexivity].
 unfold outside,MappedFetch.fetch,ScalarBytes.fetch;cbn [loc cpu_state].
 destruct (pc<?0);[reflexivity|]. cbn;intro Far;apply Z.leb_le in Far.
 rewrite skipn_all2;[reflexivity|].
 assert (L:forall m a k,length (snapshot m a k)=k).
 { intros m a k;revert a;induction k;cbn;auto. }
 rewrite L;lia.
Qed.

