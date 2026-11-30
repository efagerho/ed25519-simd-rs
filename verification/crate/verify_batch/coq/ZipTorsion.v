From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch sym.regions.WordBounds sym.cursors.WordSemantics
 sym.cursors.StoreHistory sym.regions.RegionResult sym.regions.FlatMemory sym.regions.ByteMemory core.theory.WriteTrace sym.regions.MemoryGeometry.
From Machine.core Require State.
From Machine.sym Require WalkSound.
From Machine Require sym.cursors.CursorProgram.
Import List.ListNotations.
From Machine Require sym.masks.MaskCall.
From Ed25519Simd.routes Require FramePointer.
From Curve25519.group Require Import Affine Representation.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.Torsion Require Object Native.
From Ed25519Simd.Zip215 Require Object.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require ZipTorsionCall.
Local Open Scope Z_scope.
Module N:=Torsion.Native.
Local Notation target:=Decode.HelperBytes.address.
Local Notation image:=Decode.HelperBytes.symbol_bytes.
Local Notation pc:=(ScoreSetup.callee Zip215).
Definition area e x:=ScoreFrame.buffer e-1040<=x<ScoreFrame.buffer e-8.

From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Lemma layout bias parent e caller p:LoadedImage.environment Zip215 bias e ->
 ZipTorsionCall.called bias parent e caller p ->
 N.placement (bias+target) image 3 p /\ forall x,area e x -> writable e x.
Proof.
 intros Site Call;pose proof Site as [P I];destruct(stack_ok _ P) as [[L H] _];destruct(scratch_ok _ P) as [[D DH] _].
 pose proof(ZipTorsionCall.stack _ _ _ _ _ Call) as SP;pose proof(ZipTorsionCall.point _ _ _ _ _ Call) as DI.
 pose proof(ZipTorsionCall.decoded _ _ _ _ _ Call) as SI;pose proof(Z.mod_pos_bound (ScoreFrame.top e-48) 64 ltac:(lia)) as Pad.
 assert (Safe:forall x,area e x -> writable e x) by (intros x X;left;unfold area,ScoreFrame.buffer,FramePointer.bottom,ScoreFrame.top,Rows.frame,sp,span in *;lia).
 destruct(mapped_now _ _ _ I _ _ _ (ZipTorsionCall.writes _ _ _ _ _ Call) ZipTorsionCall.child_image) as [Code Sep].
 split;[constructor|exact Safe].
 - exact (ZipTorsionCall.address _ _ _ _ _ Call).
 - rewrite SP;unfold ScoreFrame.buffer,FramePointer.bottom;set(a:=ScoreFrame.top e-48).
   replace (a-a mod 64-1280-8) with (56+(a/64-21)*64) by (pose proof(Z.div_mod a 64 ltac:(lia));lia).
   rewrite Z.mod_add by lia;reflexivity.
 - rewrite SP;unfold fits64,ScoreFrame.buffer,FramePointer.bottom,ScoreFrame.top,Rows.frame,sp in *;lia.
 - intros b [->| ->];[rewrite DI|rewrite SI];unfold fits64,ScoreFrame.buffer,FramePointer.bottom,ScoreFrame.top,Rows.frame,sp,BatchDecode.point,BatchDecode.point_offset in *;lia.
 - exact Code.
 - intros x [Text|[b [[->| ->] X]]];unfold N.stack;rewrite SP.
   + intros Bad;apply (Sep x Text),Safe;unfold area;lia.
   + unfold N.operand in X;rewrite DI in X;lia.
   + unfold N.operand in X;rewrite SI in X;destruct(scratch_stack _ P);unfold disjoint,BatchDecode.point,BatchDecode.point_offset,
       ScoreFrame.buffer,FramePointer.bottom,ScoreFrame.top,Rows.frame,sp in *;lia.
Qed.

(* The scatter instruction intersects eligibility with the mask. Before that
   intersection the arithmetic result is specified for each eligible lane. *)
Definition bit q j:=Z.testbit (regs(machine q) 0%nat) (Z.of_nat j)=true.
Record result bias parent e caller q:Prop:=Result {
 back:ip q=bias+pc+62; writes:accounted e (writable e) q; words:well_formed(machine q);
 frame:ScoreSaved.frame bias parent e caller (machine q); outputs:ScoreSaved.outputs e (machine q);
 valid:ZipResume.live e (machine q); flags:ZipResume.flags e (machine q);
 byte:0<=regs(machine q) 0%nat<256;
 accepts:forall j,(j<8)%nat -> HashLayout.eligible Zip215 e j ->
   (bit q j <-> signature_accepts Zip215 (HashLayout.row e j))
}.

Definition permissions bias s:=WalkSound.permissions s (bias+target) [(0,image)] (fun _=>20%nat) 1032.

Theorem checked bias parent e caller p bank s : LoadedImage.environment Zip215 bias e ->
 ZipTorsionCall.called bias parent e caller p -> CursorProgram.at_cursor e (writable e) p bank s ->
 exists n t q,WalkSound.Guard.run (permissions bias s) (store_policy e) n s=Some t /\
 CursorProgram.at_cursor e (writable e) q (State.kmasks t) t /\ result bias parent e caller q.
Proof.
 intros Site Call Cur;pose proof (LoadedImage.site_image Site) as I;pose proof Cur as [IP [W [Paid Rel]]].
 destruct(layout _ _ _ _ _ Site Call) as [Place Loan].
 assert (DI:N.point p 7%nat=ScorePoint.accumulator e (machine p)) by
  (unfold N.point,ScorePoint.accumulator;now rewrite (ZipTorsionCall.point _ _ _ _ _ Call)).
 assert (SI:N.point p 6%nat=DecodedRows.buffer true e (machine p)) by
  (unfold N.point,DecodedRows.buffer;now rewrite (ZipTorsionCall.decoded _ _ _ _ _ Call)).
 destruct(ZipTorsionCall.operands _ _ _ _ _ Call) as [Bound Group [Bounds [Ys Geo]]].
 assert (Inputs:Torsion.Audit.input_bounds (N.point p 7%nat) (N.point p 6%nat)).
 { rewrite DI,SI;intros row j R J;split;[exact (strict_split _ Bound _ _ R J)|intro;apply Bounds;assumption]. }
 pose proof(proj1(proj2 Zip215.Object.image_ok)) as Image.
 destruct (N.core_call (bias+target) image 3 p bank s
   ltac:(rewrite Image;apply Torsion.Object.assembled_torsion_correct) ltac:(lia)
   (proj1(symbols _ _ _ _ I _ _ ZipTorsionCall.child_image)) Place W Inputs Rel IP)
   as (n & t & mask & Run & Ret & Byte & Bits).
 pose proof (ZipTorsionCall.stack _ _ _ _ _ Call) as SP.
 destruct (MaskCall.handoff e (writable e) (store_policy e) _ _ _ _ _ _ _ _ Cur Run Ret
   ltac:(rewrite SP;intros x X;apply Loan;unfold area;lia) (fun x=>proj2(store_policy_spec e x)))
   as (q & Checked & At & [Back Stack AX Keep Bytes]).
 exists n,t,q;split;[exact Checked|split;[exact At|constructor]].
 - now rewrite Back,SP,(ZipTorsionCall.link _ _ _ _ _ Call).
 - exact (proj1(proj2(proj2 At))).
 - exact (proj1(proj2 At)).
 - eapply ScoreSaved.keep;[exact (ZipTorsionCall.frame _ _ _ _ _ Call)|apply Keep;lia|].
   intros x X;apply Bytes;rewrite SP;unfold ScoreSaved.area,ScoreFrame.buffer,FramePointer.bottom in *;
   pose proof (Z.mod_pos_bound (ScoreFrame.top e-48) 64 ltac:(lia));unfold ScoreFrame.top,Rows.frame,sp in *;lia.
 - eapply ScoreSaved.keep_outputs;[exact (ZipTorsionCall.outputs _ _ _ _ _ Call)|].
   intros g G;apply Keep;cbv [sysv_saved In] in G;intuition lia.
 - intros j J;rewrite Keep by lia;exact (ZipTorsionCall.mask _ _ _ _ _ Call j J).
 - intros j J;cbv zeta;rewrite Bytes;[exact (ZipTorsionCall.eligibility _ _ _ _ _ Call j J)|].
   rewrite SP;unfold ScoreFrame.buffer,FramePointer.bottom,ScoreFrame.top;
   pose proof (Z.mod_pos_bound (ScoreFrame.top e-48) 64 ltac:(lia));unfold ScoreFrame.top in *;lia.
 - now rewrite AX.
 - intros j J On;unfold bit;rewrite AX.
   pose proof On as [S [[R DR] [A DA]]].
   destruct(Geo j R J DR) as [Rep Z1].
   pose proof(proj2(Bits j J) (ScorePoint.product e j A) R) as Law;rewrite DI,SI in Law.
   specialize(Law (Group j A J On DA) Rep Z1).
   exact (iff_trans Law (Optimized.zip215_decoded _ _ _ S DA DR)).
Qed.
End Iteration.
