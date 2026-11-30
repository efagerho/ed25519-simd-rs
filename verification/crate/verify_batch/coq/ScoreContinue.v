From Coq Require Import List ZArith Lia.
From Machine Require sym.cursors.CursorSegment.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.WordSemantics sym.regions.WordBounds
 sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.cursors.InstructionRoute sym.regions.ByteMemory core.theory.WriteTrace.
From Ed25519Simd.VerifyBatch Require Import Policy Image Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require RejectExecution Scattered ScoreTail.
Import ListNotations. Local Open Scope Z_scope.

Definition jump:list line:=
 ltac:(InstructionRoute.decoded_lines Image.local_code 539%nat 1%nat).
Lemma image pc dst text : matches pc dst text -> linked text jump.
Proof. intros [<- Fits];constructor;[split;[lia|reflexivity]|constructor]. Qed.
Lemma jump_step pc dst text o s c : matches pc dst text ->
 run 1 (ScalarBytes.fetch o text) (State (Running 539) s c)=Some(State (Running 574) s c,[]).
Proof. intro Shape;apply (InstructionRoute.checked _ _ _ (image _ _ _ Shape));reflexivity. Qed.
Definition execute origin text p:=bind (segment origin text 1 p) (fun cont=>
 option_map (RejectExecution.classify cont) (RejectFinish.leave origin text cont)).

From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Theorem checked_with (values:ByteRanges.bytes->Prop) bias pc dst text e p :
 matches pc dst text -> RejectFinish.bound text -> placement e ->
 mapped (mem e) (bias+pc) text -> (forall x,bias+pc<=x<bias+pc+Z.of_nat(length text) -> ~writable e x) ->
 ip p=bias+pc+539 -> regs(machine p) 4%nat=Rows.frame e -> accounted e (writable e) p ->
 regs(machine p) 12%nat=BatchWindow.next_count e -> BatchWindow.saved_caller e (machine p) -> ChunkContext.bindings e (machine p) ->
 (regs(machine p) 0%nat=1 /\ values(mem(machine p))) -> well_formed(machine p) ->
 exists r,execute (bias+pc) text p=Some r /\ RejectExecution.post_with values (bias+pc) e r.
Proof.
 intros Image Exit P Map Sep At Stack Paid Left Saved Bindings Output Bytes.
 set (o:=bias+pc) in *.
 pose proof (jump_step _ _ _ o (machine p) (carry p) Image) as Step.
 destruct(CursorSegment.advance o text 1 (conj Map Sep) Paid At Step (Forall_nil _)) as [Jump Acc].
 set (cont:=LinkedRun.finish o p (State(Running 574)(machine p)(carry p),[])) in *.
 assert (Continued:RejectDispatch.continued bias pc e cont) by (exact (conj eq_refl (conj Stack (conj Acc Left)))).
 destruct(RejectFinish.next _ _ _ _ _ Exit P (conj Map Sep) Continued (conj (BatchWindow.raw_saved _ _ (proj1 Saved)) (proj2 Saved))) as [q [Done Post]].
 exists(RejectExecution.classify cont q);split;[unfold execute;rewrite Jump;change (option_map (RejectExecution.classify cont) (RejectFinish.leave (bias+pc) text cont)=Some(RejectExecution.classify cont q));now rewrite Done|].
 exact (RejectExecution.classified_with values o e cont q P Left Saved Bindings Post Output Bytes).
Qed.

Theorem checked bias pc dst text e p :
 matches pc dst text -> RejectFinish.bound text -> placement e ->
 mapped (mem e) (bias+pc) text -> (forall x,bias+pc<=x<bias+pc+Z.of_nat(length text) -> ~writable e x) ->
 ip p=bias+pc+539 -> regs(machine p) 4%nat=Rows.frame e -> accounted e (writable e) p ->
 regs(machine p) 12%nat=BatchWindow.next_count e -> BatchWindow.saved_caller e (machine p) -> ChunkContext.bindings e (machine p) ->
 RejectOutputs.outputs e (machine p) -> well_formed(machine p) ->
 exists r,execute (bias+pc) text p=Some r /\ RejectExecution.post (bias+pc) e r.
Proof. exact (checked_with (RejectExecution.zero_results e) bias pc dst text e p). Qed.
End Iteration.
