(* The decoder and key-table builder call the same field product, with
   operands already in registers. Its two nested calls read only their
   saved return words. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.MemoryGeometry.
From Machine.core Require Import State Instr Step.
From Machine.core.theory Require Permissions BlockAccess Images RegisterCalls Reads Policy.
From Machine Require sym.cursors.CursorProgram.
From Ed25519Simd.routes Require VectorProcedure.
From Ed25519Simd.Decode Require NativeProduct DecoderKernel DecoderBytes HelperBytes.
Import ListNotations. Local Open Scope Z_scope.
Module C:=CursorProgram.
Module K:=DecoderKernel.
Definition images:=[(DecoderBytes.address,DecoderBytes.symbol_bytes);(HelperBytes.address,HelperBytes.symbol_bytes)].
Definition ticks:=(length(K.body K.Seed)+length(K.body K.Convolve)+length(K.body K.Fold)+length(K.body K.Carry)+4)%nat.

Lemma return_route link : RegisterCalls.route (ticks+1) 3 images (DecoderBytes.address+0xa79) [link]=Some(link,[]).
Proof. vm_compute;reflexivity. Qed.

Section Count.
Variables (root:cpu) (allowed:Z->Prop) (pol:State.policy) (image:Z->list Z->Prop) (bias:Z).
Hypotheses (permits:forall x,allowed x -> State.writable pol x=true)
 (placed:forall a bs,image a bs -> fits64 a (Z.of_nat(length bs)) /\ available root allowed a bs)
 (decoder:image (bias+DecoderBytes.address) DecoderBytes.symbol_bytes)
 (helper:image (bias+HelperBytes.address) HelperBytes.symbol_bytes).
Local Ltac basic := apply (C.segment_procedure root allowed pol image permits placed);assumption.
Local Ltac wrapped := apply (VectorProcedure.wrapped_count root allowed pol image permits placed);
 [assumption|assumption|].
Lemma counted : C.counted_procedure root allowed pol ticks (NativeProduct.product bias).
Proof.
 change ticks with ((1+((length(K.body K.Seed)+((1+(length(K.body K.Convolve)+1))+length(K.body K.Fold)))+1))+length(K.body K.Carry))%nat.
 unfold NativeProduct.product,NativeProduct.columns,VectorProcedure.then_run,NativeProduct.native.
 apply C.counted_bind;[wrapped|basic].
 apply C.counted_bind;[basic|];apply C.counted_bind;[wrapped;basic|basic].
Qed.
End Count.

(* The memory-operand entry loads five radix-51 limbs before joining the
   register-only kernel. The caller supplies the bounds of its live R8
   operand and the three return slots, including this procedure's own RET. *)
Definition loaded_ticks:=(5+(ticks+1))%nat.
Section Loaded.
Variables (bias rhs top:Z) (perm:Machine.core.Access.permissions) (writes:policy).
Local Notation GRun:=Machine.core.Access.run.
Local Notation o:=(bias+DecoderBytes.address).
Local Notation code:=DecoderBytes.symbol_bytes.
Hypotheses (text:BlockAccess.executable (Machine.core.Access.executable perm) bias images)
 (ro:Images.readonly bias images writes) (room:fits64 rhs 320) (stack:0<=top-24 /\ top<2^64)
 (row:forall a,rhs<=a -> a+64<=rhs+320 -> Machine.core.Access.span_ok (Machine.core.Access.readable perm) a 64=true)
 (slot:forall a,top-24<=a -> a+8<=top -> Machine.core.Access.span_ok (Machine.core.Access.readable perm) a 8=true).

Local Definition frame link caller s:=reg s RSP=top-8 /\ load 8 s (top-8)=Bits.w64(bias+link) /\ RegisterCalls.arguments caller s.
Local Lemma loads link caller : BlockAccess.block_contract perm writes o code 0xa57 5
 (fun s=>reg s R8=rhs /\ frame link caller s)
 (fun t=>rip t=Bits.w64(bias+(DecoderBytes.address+0xa79)) /\ frame link caller t).
Proof.
 destruct room as [Lo Hi];BlockAccess.decode_operands.
 Local Ltac limb Ptr := unfold Permissions.data_allowed;apply Permissions.single_span;unfold ea;cbn [tuple disp_value];
   rewrite Ptr,Basics.w64_small by lia;apply row;lia.
 do 4 (apply BlockAccess.invariant_cons;[intros s [Ptr _];limb Ptr|intros s t P E;BlockAccess.successful E;exact P|]).
 intros s [Ptr SP];split;[limb Ptr|intros t E;BlockAccess.successful E;split;[rewrite Reads.rip_with_pc;f_equal;cbn [Z.of_nat];ring|exact SP]].
Qed.

(* The caller's own return word is part of the shadow stack. Every
   uninterrupted caller can therefore resume its next block with the same
   argument registers, even if other registers carried field values. *)
Theorem returning link s t : Images.images_ok bias images s ->
 rip s=Bits.w64(bias+(DecoderBytes.address+0xa79)) -> reg s RSP=top-8 ->
 load 8 s (top-8)=Bits.w64(bias+link) -> Step.run writes (ticks+1) s=Some t ->
 GRun perm writes (ticks+1) s=Some t /\ rip t=Bits.w64(bias+link) /\ reg t RSP=top /\ RegisterCalls.arguments s t.
Proof.
 intros Map PC SP Link Raw;assert (Child:RegisterCalls.pointer top [link]=top-8) by (unfold RegisterCalls.pointer;cbn;ring).
 destruct (RegisterCalls.checked_route perm writes bias images top 3 ro text stack slot _ _ _ _ _ _ _ (return_route link)
   Map PC ltac:(cbn;lia) ltac:(now rewrite Child) ltac:(cbn [RegisterCalls.saved];rewrite Child;auto) Raw)
   as (Body & End & Rest & _ & Args).
 replace (RegisterCalls.pointer top []) with top in Rest by (unfold RegisterCalls.pointer;cbn;ring);auto.
Qed.

Theorem invoke_return off width rel s t :
 Images.fetch images off=Some(width,CALL rel) -> off+Z.of_nat width+rel=DecoderBytes.address+0xa57 ->
 Images.images_ok bias images s -> rip s=Bits.w64(bias+off) -> reg s R8=rhs -> reg s RSP=top ->
 Step.run writes (1+loaded_ticks) s=Some t ->
 GRun perm writes (1+loaded_ticks) s=Some t /\ rip t=Bits.w64(bias+(off+Z.of_nat width)) /\
 reg t RSP=top /\ RegisterCalls.arguments s t.
Proof.
 intros F Target Im PC Arg SP Run;destruct (Policy.run_prefix writes loaded_ticks 1 s t Run) as (a & Call & Tail).
 destruct (RegisterCalls.direct_call _ _ _ _ _ _ _ _ _ _ text Im F PC SP ltac:(destruct stack;lia) Call)
   as (Push & Child & Top & Word & Args).
 assert (Ma:=Images.images_after _ _ _ _ _ _ ro Im Call).
 destruct (Policy.run_prefix writes (ticks+1) 5 a t Tail) as (b & Load & Kernel).
 rewrite Target in Child;rewrite Z.add_assoc in Child.
 assert (Entry:reg a R8=rhs /\ frame (off+Z.of_nat width) s a).
 { split;[rewrite Args by discriminate;exact Arg|exact (conj Top (conj Word Args))]. }
 destruct (BlockAccess.image_block _ _ _ _ _ _ _ _ _ _ _ _ ro text (or_introl eq_refl) Ma (loads _ _) Child Entry Load)
   as (Rows & IP & Stack & Link & GP).
 destruct (returning _ _ _ (Images.images_after _ _ _ _ _ _ ro Ma Load) IP Stack Link Kernel) as (Body & End & Rest & Same).
 split;[eapply Permissions.run_append;[exact Push|];eapply Permissions.run_append;eassumption|].
 split;[exact End|split;[exact Rest|intros r N;rewrite Same,GP by exact N;reflexivity]].
Qed.

Corollary invoke off width rel s t :
 Images.fetch images off=Some(width,CALL rel) -> off+Z.of_nat width+rel=DecoderBytes.address+0xa57 ->
 Images.images_ok bias images s -> rip s=Bits.w64(bias+off) -> reg s R8=rhs -> reg s RSP=top ->
 Step.run writes (1+loaded_ticks) s=Some t -> GRun perm writes (1+loaded_ticks) s=Some t.
Proof. intros Call Target Map PC Arg SP Raw;exact (proj1(invoke_return off width rel s t Call Target Map PC Arg SP Raw)). Qed.
End Loaded.
