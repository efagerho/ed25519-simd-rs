From Coq Require Import List ZArith Lia Bool.
From Ed25519Simd.VerifyBatch Require Import Policy.
From Machine Require Import sym.cursors.LinkedCalls.
Local Open Scope nat_scope.

Definition count e := Z.to_nat (regs e 6%nat).
Definition position e := output_index (mem e) (regs e 7%nat).
Definition indices e :=
 (forall i,i<count e -> position e i<count e) /\
 (forall i j,i<count e -> j<count e -> position e i=position e j -> i=j).
Definition prefix e policy n out := forall i,i<n ->
 exists v:bool,out (position e i)=Z.b2z v /\ (v=true <->signature_accepts policy (read_input (mem e) (regs e 7%nat) i)).

(* Rust allocates one bool per descriptor. Distinct in-range positions cover
   every byte of this allocation, even when the descriptors were sorted. *)
Lemma indices_cover e : indices e -> forall j,j<count e ->
 exists i,i<count e /\ position e i=j.
Proof.
 intros [Bounds Unique] j J. set (xs:=seq 0 (count e)).
 assert (InRange:forall i, In i xs <-> i<count e).
 { intros i;unfold xs;rewrite in_seq;lia. }
 assert (Mapped:forall l,incl l xs -> NoDup l -> NoDup (map (position e) l)).
 { intros l Incl N;induction N as [|i l Fresh N IH];cbn;constructor.
   - intro H;apply in_map_iff in H as [k [Eq K]]. apply Fresh.
     assert (k=i) by (apply Unique;[apply InRange,Incl;right|apply InRange,Incl;left|];auto).
     congruence.
   - apply IH;intros k K;apply Incl;right;assumption. }
 assert (Subset:incl (map (position e) xs) xs).
 { intros i H;apply in_map_iff in H as [k [<- K]]. apply InRange,Bounds,InRange,K. }
 assert (Cover:incl xs (map (position e) xs)).
 { apply NoDup_length_incl;[apply Mapped;[apply incl_refl|apply seq_NoDup]|rewrite map_length;lia|exact Subset]. }
 apply InRange in J;apply Cover in J;apply in_map_iff in J as [i [Eq I]].
 exists i;split;[apply InRange,I|exact Eq].
Qed.
