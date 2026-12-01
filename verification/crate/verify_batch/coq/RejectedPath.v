From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.WordSemantics sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.ScalarWords sym.cursors.MappedFetch
 sym.regions.ByteMemory sym.regions.MemoryGeometry sym.regions.FlatMemory.
From Ed25519Simd.VerifyBatch Require Import Policy Image Return LoadedImage BatchScalar PrepareUnwind RejectExecution.
From Ed25519Simd.VerifyBatch Require RejectDispatch RejectFinish EligibilityFrame.
Local Open Scope Z_scope.

Definition permissions pol bias pc text e:=Machine.core.theory.Permissions.join (UnwindAccess.access pol bias e)
 (RejectExecution.permissions bias pc text e).
Definition guarded pol bias pc text e p r := forall dst ks c,Image.matches pc dst text ->
 CursorProgram.at_cursor e (writable e) p ks c -> exists n u,
 Machine.core.Access.run (permissions pol bias pc text e) (store_policy e) n c=Some u /\
 CursorProgram.at_cursor e (writable e) (RejectExecution.at_end r) ks u.

From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Theorem checked decoded pol bias pc text e p :
 RejectDispatch.bound pc text -> RejectFinish.bound text -> LoadedImage.environment pol bias e ->
 fits64 (bias+pc) (Z.of_nat(length text)) -> offset Continue<Z.of_nat(length text) ->
 mapped (mem e) (bias+pc) text -> (forall x,bias+pc<=x<bias+pc+Z.of_nat(length text)->~writable e x) ->
 (0<BatchWindow.remaining e)%nat -> Scatter.indices e -> EligibilityFrame.context pol bias (bias+pc) e p ->
 accounted e (writable e) p -> well_formed(machine p) -> regs(machine p) 4%nat=common_top pol e-104 ->
 ip p=bias+PrepareNative.common+unwind_offset decoded -> return_value decoded (machine p) mod 2^32=0 ->
 exists r,guarded pol bias pc text e p r /\ RejectExecution.post (bias+pc) e r.
Proof.
 intros ScatterCode ExitCode Site Range Len Map Apart N Idx [Links Outputs Meta [Slots BP] Layout] Acc Bytes SP Start Zero.
 destruct(rejected_at decoded pol bias (bias+pc) e p Site Start SP Acc Links Outputs Zero) as (q & Unwind & Checked & Again).
 destruct Again as [At [Stack [AX [Memory [Log [Args [Left [Kept [Scratch NextRow]]]]]]]]].
 assert (Paid:accounted e (writable e) q) by
   (split;[rewrite Log;apply Acc|intros x;rewrite Memory,Log;apply Acc]).
 assert(Words:well_formed(machine q)).
 { exact (segment_wf _ _ _ _ _ Bytes Unwind). }
 destruct(finish_checked pol bias pc text e q ScatterCode ExitCode Site Range Len Map Apart N Idx Paid At Stack Args Left
    ltac:(now rewrite AX) ltac:(now rewrite Memory)
    ltac:(split;[now rewrite Memory|now rewrite Kept]) Words ltac:(constructor;[exact(conj Scratch Args)|exact NextRow|rewrite Memory;exact(WrapperInputs.tables _ _ Layout)]))
   as (r & Finish & Scatter & Post).
 exists r;split;[|exact Post].
 intros dst ks c Shape Cur;destruct (Checked _ _ Cur) as (n & t & Head & Mid).
 destruct (Scatter _ _ _ Shape Mid) as (m & u & Last & Done).
 exists (n+m)%nat,u;split;[exact (Machine.core.theory.Permissions.run_join _ _ _ _ _ _ _ _ Head Last)|exact Done].
Qed.
End Iteration.
