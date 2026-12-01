(* Returning from preparation reads five saved GPRs and one return address. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.ScalarBytes sym.cursors.LinkedRun
 sym.cursors.MappedFetch sym.cursors.WordSemantics sym.cursors.InstructionRoute sym.regions.MemoryGeometry.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Permissions Basics BlockAccess BlockWalk Policy.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.cursors.FetchAccess sym.cursors.CursorProgram.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require Import Image Return BatchScalar.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition permissions o (text:list Z) sp size:=G.Permissions
 (Permissions.within o (Z.of_nat(length text))) (Permissions.within sp size).
Definition common_perm bias pol e:=permissions (bias+PrepareNative.common) CommonBytes.symbol_bytes (common_top pol e-40) 48.
Definition access pol bias e:=match pol with Equations.Zip215=>common_perm bias pol e end.

Local Ltac pop_slots Slot :=
 repeat (eapply BlockAccess.pop_reads;[discriminate|eassumption|lia|apply Slot;lia|intros ? ?]);
 split;[unfold Permissions.data_allowed;cbn [G.operand_reads];apply Permissions.single_span;apply Slot;lia|intros;exact I].

Definition restore_ops:=Eval vm_compute in
 match BlockWalk.decode_block 7 [(0,CommonBytes.symbol_bytes)] 260 with Some ops=>ops|None=>[] end.

Lemma restore_reads read writes o off top c : State.reg c State.RSP=top-104 ->
 112<=top -> top+8<2^64 ->
 (forall a,top-40<=a -> a+8<=top+8 -> G.span_ok read a 8=true) ->
 BlockAccess.reads read writes o off restore_ops c.
Proof.
 intros SP L H Slot;eapply BlockAccess.add_rsp_reads;[exact SP|lia|intros u Next];pop_slots Slot.
Qed.

Section Unwind.
Variables (pol:Equations.policy) (bias:Z) (e:cpu).
Hypothesis site:LoadedImage.environment pol bias e.
Local Notation writes:=(store_policy e).
Local Notation allowed:=(writable e).
Local Notation top:=(common_top pol e).

Local Lemma block addr text base size off k s cf pre : In (addr,text) (LoadedImage.children pol) ->
 BlockAccess.operands (permissions (bias+addr) text base size) writes (bias+addr) text off k pre ->
 (forall ks c,well_formed s -> related s cf ks c -> pre c) ->
 FetchAccess.checked (permissions (bias+addr) text base size) writes allowed (bias+addr) text k
   (PrepareNative.at_pc off s cf).
Proof.
 intros Symbol Ops P;pose proof (LoadedImage.site_image site) as Im.
 eapply FetchAccess.checked_block;[intro x;symmetry;apply store_policy_spec|
 exact (proj1 (LoadedImage.symbols _ _ _ _ Im _ _ Symbol))|exact (proj2(LoadedImage.symbol_available Im Symbol))|
 |exact Ops|exact P];intros j J;apply Permissions.within_spec;lia.
Qed.

Local Ltac no_reads symbol := eapply block with (pre:=fun _=>True);
 [exact symbol|BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor|intros;exact I].

Local Lemma common_tail (decoded:bool) s cf : regs s 4%nat=top-104 ->
 let o:=bias+PrepareNative.common in
 FetchAccess.checked (common_perm bias pol e) writes allowed o CommonBytes.symbol_bytes
 (if decoded then 8 else 7)%nat (PrepareNative.at_pc (if decoded then 258 else 260) s cf).
Proof.
 intro SP;cbv zeta;destruct (stack_ok _ (LoadedImage.site_placement site)) as [[L H] _].
 assert (Room:112<=top /\ top+8<2^64) by (unfold common_top,Rows.frame,sp in *;destruct pol;lia).
 assert (Slot:forall a,top-40<=a -> a+8<=top+8 -> G.span_ok (G.readable (common_perm bias pol e)) a 8=true)
   by (intros;apply Permissions.span_within;cbn [Z.of_nat];lia).
 destruct decoded. all: eapply block with (pre:=fun c=>State.reg c State.RSP=top-104);
 [exact (in_common pol)|BlockAccess.decode_operands;intros c Ptr|intros ks c W R;exact (eq_trans (rd_reg _ _ _ _ W R State.RSP) SP)].
 1: eapply BlockAccess.follow_register with (src:=State.RSP) (dst:=State.RSP);
   [exact Ptr|intros ? ? []|intros u E;injection E as <-;reflexivity|clear c Ptr;intros c Ptr].
 all: eapply restore_reads;[exact Ptr|lia|lia|exact Slot].
Qed.

Lemma common (decoded:bool) s cf : regs s 4%nat=top-104 ->
 (if decoded then 0 else regs s 0%nat) mod 2^32=0 ->
 FetchAccess.checked (common_perm bias pol e) writes allowed (bias+PrepareNative.common) CommonBytes.symbol_bytes
 (if decoded then 8 else 9)%nat (PrepareNative.at_pc (if decoded then 258 else 65) s cf).
Proof.
 intros SP Zero;destruct decoded;[exact (common_tail true _ _ SP)|].
 change (FetchAccess.checked (common_perm bias pol e) writes allowed (bias+PrepareNative.common)
   CommonBytes.symbol_bytes (2+7) (PrepareNative.at_pc 65 s cf)).
 apply FetchAccess.checked_append;[exact (proj2(LoadedImage.symbol_available (LoadedImage.site_image site) (in_common pol)))|no_reads (in_common pol)|].
 intros mid ws First;pose proof (test_zero_taken (bias+PrepareNative.common) CommonBytes.symbol_bytes 65 2 6 false 187 0 s cf
    ltac:(lia) ltac:(certify_linked) Zero) as Guard.
 change (65+Z.of_nat 2+Z.of_nat 6+187) with 260 in Guard;unfold PrepareNative.at_pc in First;rewrite Guard in First;injection First as <- <-;apply (common_tail false);exact SP.
Qed.
End Unwind.
