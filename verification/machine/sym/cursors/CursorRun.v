(* A physical return from precisely the CPU supplied by the caller.
   Composing two runs passes the reached registers, bytes and masks on. *)
From Coq Require Import List ZArith.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.StoreHistory core.theory.WriteTrace sym.regions.MemoryGeometry.
From Machine.core Require Bits State Step.
From Machine.core.theory Require BlockWalk Policy Access.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.cursors.FetchSim.
Local Open Scope Z_scope.

Definition reaches pol p q := forall bank c,State.rip c=Bits.w64(ip p) ->
 related (machine p) (carry p) bank c -> exists n t,Step.run pol n c=Some t /\
 State.rip t=Bits.w64(ip q) /\ related (machine q) (carry q) bank t.

Definition checked perm pol p q := forall bank c,State.rip c=Bits.w64(ip p) ->
 related (machine p) (carry p) bank c -> exists n t,Machine.core.Access.run perm pol n c=Some t /\
 State.rip t=Bits.w64(ip q) /\ related (machine q) (carry q) bank t.

Lemma erase perm pol p q : checked perm pol p q -> reaches pol p q.
Proof.
 intros Body bank c IP R;destruct (Body _ _ IP R) as (n & t & Run & End).
 exists n,t;split;[eapply Access.run_erases;exact Run|exact End].
Qed.

Lemma then_checked perm pol p q r : checked perm pol p q -> checked perm pol q r -> checked perm pol p r.
Proof.
 intros First Next bank c PC R;destruct (First _ _ PC R) as (n & u & A & IP & Mid).
 destruct (Next _ _ IP Mid) as (k & t & B & End);exists (n+k)%nat,t;split;[eapply Access.run_append;eassumption|exact End].
Qed.

Lemma then_run pol p q r : reaches pol p q -> reaches pol q r -> reaches pol p r.
Proof.
 intros First Next bank c PC R;destruct (First _ _ PC R) as (n & u & A & IP & Mid).
 destruct (Next _ _ IP Mid) as (k & t & B & End);exists (n+k)%nat,t;split;[eapply BlockWalk.run_app;eassumption|exact End].
Qed.

Lemma weaken inner outer p q : Policy.includes outer inner -> reaches inner p q -> reaches outer p q.
Proof.
 intros Loan Body bank c PC R;destruct (Body _ _ PC R) as (n & t & Run & End).
 exists n,t;split;[eapply Policy.run_weaken;eassumption|exact End].
Qed.

Lemma scalar pol (region:Z->Prop) o text n p q :
 (forall x,region x -> State.writable pol x=true) -> fits64 o (Z.of_nat(length text)) ->
 (forall x,o<=x<o+Z.of_nat(length text) -> ~region x) ->
 MappedFetch.mapped (mem(machine p)) o text -> well_formed(machine p) ->
 LinkedRun.segment o text n p=Some q -> StoreHistory.extends region p q -> reaches pol p q.
Proof.
 intros Permit Fit Apart Map W Body [ws [Log [Safe _]]] bank c PC R.
 destruct (FetchSim.segment_sim pol region Permit o text n p q bank c Fit Apart Body)
   as (t & Run & End & IP);[|exact Map|exact W|exact R|exact PC|].
 - intros xs E;rewrite Log in E;apply app_inv_head in E;now subst xs.
 - exists n,t;auto.
Qed.
