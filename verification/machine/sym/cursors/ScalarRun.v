(* Start a certified scalar fragment from the physical state left by an
   arbitrary callee. Its caller-clobbered registers, flags and masks come
   directly from that state. No cursor history is needed at the handoff. *)
From Coq Require Import List ZArith.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Program.
From Machine Require sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.cursors.ScalarWords.
From Machine Require sym.cursors.LinkedCalls.
From Machine.core.theory Require WriteTrace.
From Machine Require sym.regions.MemoryGeometry.
From Machine Require sym.cursors.StateView sym.cursors.Related sym.cursors.FetchSim.
Local Open Scope Z_scope.

Theorem from_state pol allowed o text off n s last ws :
 (forall x,allowed x -> State.writable pol x=true) ->
 MemoryGeometry.fits64 o (Z.of_nat(length text)) ->
 (forall x,o<=x<o+Z.of_nat(length text) -> ~allowed x) ->
 Program.loaded s o text -> State.rip s=Bits.w64(o+off) ->
 MappedFetch.run n (ScalarBytes.fetch o text)
   (ScalarBytes.State (ScalarBytes.Running off) (StateView.cpu s) (State.cf s))=Some(last,ws) ->
 WriteTrace.confined allowed ws ->
 exists t,Step.run pol n s=Some t /\
   FetchSim.tied o last (State.kmasks s) t /\ LinkedCalls.well_formed (ScalarBytes.cpu_state last).
Proof.
 intros Allow Range Apart Text IP Steps Safe.
 set (start:=ScalarBytes.State (ScalarBytes.Running off) (StateView.cpu s) (State.cf s)) in *.
 pose proof (MappedFetch.run_lift o text allowed n start last ws Steps Safe Text Apart) as Live.
 destruct (FetchSim.run_sim pol allowed Allow o text n start (State.kmasks s) s last ws Range Apart
   Live Safe Text (StateView.words s) (FetchSim.Tied o start (State.kmasks s) s (StateView.represents s) IP)) as (t & Run & End).
 exists t;split;[exact Run|split;[exact End|]].
 exact (ScalarWords.mapped_run_wf _ _ _ start _ _ (StateView.words s) Live).
Qed.
