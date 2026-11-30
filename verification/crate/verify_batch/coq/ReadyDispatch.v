From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds sym.cursors.WordSemantics
 sym.cursors.MappedFetch sym.regions.MemoryGeometry core.theory.WriteTrace sym.regions.FlatMemory.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require HashEntry PreparedReturn.
Local Open Scope Z_scope.

Definition execute pol bias pc text p ks:=match pol with
 | Zip215=>HashEntry.execute bias pc text p ks end.
Definition observe pol bias pc text p ks:=bind (PreparedReturn.observe bias p ks)
  (fun '(a,b)=>execute pol bias pc text a b).
Definition site pol:=match pol with Zip215=>HashEntry.callee end.
From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Record reached pol bias e q:Prop:=Reached {
 pc:ip q=bias+site pol; writes:accounted e (writable e) q; words:well_formed(machine q);
 flags:forall j,(j<8)%nat -> let v:=mem(machine q)(PrepareOutputs.dest e+64+Z.of_nat j) in
   (v=0 \/ v=1) /\ (v=1 <-> EligibleLanes.candidate e j)
}.
Theorem checked pol bias pc text e p ks : HashEntry.bound pc text -> LoadedImage.environment pol bias e ->
 fits64 (bias+pc) (Z.of_nat(length text)) -> mapped (mem e) (bias+pc) text ->
 (forall x,bias+pc<=x<bias+pc+Z.of_nat(length text) -> ~writable e x) ->
 PreparedReturn.result pol bias (bias+pc) e p -> exists q bank,execute pol bias pc text p ks=Some(q,bank) /\ reached pol bias e q /\
 match pol with Zip215=>HashEntry.entry bias pc e p q end.
Proof.
 intros C Site Fit Image Sep Done;destruct pol.
 - assert (PC:ip p=bias+pc+385).
   { rewrite (PreparedReturn.pc _ _ _ _ _ Done);unfold PreparedReturn.destination;change (word(bias+pc+385)=bias+pc+385);apply word_fits;
       destruct C as [_ [_ [N _]]];destruct Fit;unfold word64;lia. }
   destruct(HashEntry.checked Zip215 bias pc text e p ks C Site Fit Image Sep PC (PreparedReturn.success _ _ _ _ _ Done)
      ltac:(rewrite (PreparedReturn.stack _ _ _ _ _ Done);unfold common_top;ring)
      (PreparedReturn.scratch_reg _ _ _ _ _ Done) (PreparedReturn.writes _ _ _ _ _ Done) (PreparedReturn.words _ _ _ _ _ Done)
      (EligibilityFrame.inputs _ _ _ _ _ (PreparedReturn.caller _ _ _ _ _ Done))) as [q [k [Run Q]]].
   exists q,k;split;[exact Run|split;[constructor|exact Q]];[exact (HashEntry.target _ _ _ _ _ Q)|exact (HashEntry.writes _ _ _ _ _ Q)|
        exact (HashEntry.words _ _ _ _ _ Q)|].
   intros j J;cbv zeta;rewrite (HashEntry.other_bytes _ _ _ _ _ Q);[apply (PreparedReturn.flags _ _ _ _ _ Done j J)|unfold PrepareOutputs.dest,span;lia].
Qed.
(* Resume from the restored preparation frame. *)
Theorem from_screen pol bias pc text e scalar d t : HashEntry.bound pc text ->
 LoadedImage.environment pol bias e -> (bias+DecoderFrame.origin) mod 64=0 ->
 fits64 (bias+pc) (Z.of_nat(length text)) -> mapped (mem e) (bias+pc) text ->
 (forall x,bias+pc<=x<bias+pc+Z.of_nat(length text) -> ~writable e x) ->
 ScalarInputs.recoded e (machine scalar) -> BatchDecode.entry pol bias e d ->
 BatchDecode.handoff pol e scalar d -> EligibleLanes.checked_trace pol bias e d t ->
 EligibilityFrame.context pol bias (bias+pc) e (EligibleLanes.stopped t) ->
 regs(machine(EligibleLanes.stopped t)) 14%nat<>0 ->
 exists p ks q bank,
 PreparedReturn.observe bias (EligibleLanes.stopped t) (EligibleLanes.masks t)=Some(p,ks) /\
 PreparedReturn.result pol bias (bias+pc) e p /\ execute pol bias pc text p ks=Some(q,bank) /\
 reached pol bias e q /\ match pol with Zip215=>HashEntry.entry bias pc e p q end.
Proof.
 intros Code Site Al Fit Map Sep Digits Entry Handoff Check Frame Live.
 pose proof Site as [P Image].
 assert (Enc:PreparedInputs.operands e (machine(EligibleLanes.stopped t))).
 { eapply PreparedInputs.from_decoder;[exact P|exact Digits|exact Handoff| |exact Check].
   destruct Entry as [_ [_ [_ [_ [_ [_ [_ Data]]]]]]];exact Data. }
 destruct (PreparedReturn.from_eligible _ _ _ _ _ _ (EligibleLanes.masks t) Site Al (proj2 Check)
   Frame (PreparedTables.input _ _ _ _ _ P Check) Enc Live) as [p [ks [Prep Done]]].
 destruct (checked pol bias pc text e p ks Code Site Fit Map Sep Done) as [q [bank [Go [At Child]]]].
 exists p,ks,q,bank;auto.
Qed.
End Iteration.
