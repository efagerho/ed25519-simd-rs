(* Match the state after the physical exponentiation to the cursor consumed
   by root selection. The caller retains its live sign masks across pow2. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.RegionCursor
 sym.regions.KnownRegisters sym.regions.WordBounds sym.regions.RegionResult sym.regions.ByteMemory sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Import Basics Images.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related sym.regions.RegionABI.
From Machine Require sym.regions.RegionRun sym.regions.Transfers sym.regions.Operations.
From Ed25519Simd.Pow2 Require Import Pow2ABI Pow2Memory Pow2Bytes.
From Ed25519Simd.Pow2 Require FrameProof Object ObjectBytes Native.
From Ed25519Simd.VerifyBatch Require Import Audit.
From Ed25519Simd.VerifyBatch Require LoadedImage BatchScalar DecoderPower PowerWrites KeySquare.
Import ListNotations. Local Open Scope Z_scope.

Definition permissions pol bias e:=Ed25519Simd.Pow2.Audit.permissions
 (DecoderPower.locations pol bias e) Ed25519Simd.Pow2.ObjectBytes.symbol_bytes.

Section Chunk.
Context {iteration:BatchWindow.t}.
Theorem from_entry pol bias e p r bank s :
 LoadedImage.environment pol bias e -> DecoderPower.entry pol bias e p ->
 PowerWrites.execute pol bias e p=Some r -> PowerWrites.returned pol bias e p r ->
 cursor_at e p bank s -> exists n t,Machine.core.Access.run (permissions pol bias e) (Return.store_policy e) n s=Some t /\ cursor_at e (resumed r) bank t.
Proof.
 intros Site Entry Run [Call [Legacy [Returned [WF Paid]]]] [PC [W [Log R]]].
 set (loc:=DecoderPower.locations pol bias e) in *.
 set (st:=PowerWrites.initial pol bias e p) in *.
 set (raw:=Ed25519Simd.Pow2.ObjectBytes.symbol_bytes).
 set (last:=final_state r) in *;set (q:=resumed r) in *.
 destruct Site as [Placement Image].
 pose proof (DecoderPower.placement_ok _ _ _ (LoadedImage.Environment Placement Image)) as Place;fold loc in Place.
 pose proof (PowerWrites.entry_arguments pol bias e p Entry W Place) as Args.
 pose proof (proj2(proj2(proj2(concrete_entry_representable _ _ _ _ (flag(machine p)) _ Args)))) as Values.
 assert (M:Operations.matches loc (fst st) (snd st) (mem(machine p)) s).
 { eapply (RegionABI.import_cursor loc st p bank);[exact W|exact R|exact Values|reflexivity|intros;reflexivity]. }
 pose proof (BatchScalar.mapped_now _ _ _ Image _ _ _ Log (DecoderPower.power_in pol)) as [Map Apart].
 assert (Im:images_ok (code_base loc) [(0,raw)] s).
 { apply Images.one_image.
   - exact (rd_image W R Map).
   - exact (proj1 (LoadedImage.symbols _ _ _ _ Image _ _ (DecoderPower.power_in pol))). }
 assert (RO:Images.readonly (code_base loc) [(0,raw)] (Return.store_policy e)).
 { intros at_ bs [Eq|[]] j J;injection Eq as <- <-;rewrite Z.add_0_r.
   apply not_true_is_false;rewrite Return.store_policy_spec.
   apply Apart;change (DecoderPower.power bias<=DecoderPower.power bias+Z.of_nat j<DecoderPower.power bias+Z.of_nat(length raw)).
   lia. }
 assert (Allow:forall x,writable_byte loc x -> State.writable (Return.store_policy e) x=true).
 { intros x H;apply Return.store_policy_spec;left;unfold Return.span.
   change (KeySquare.link_slot pol e+8<=x<KeySquare.link_slot pol e+8+640 \/
     KeySquare.link_slot pol e-1928+1928-1936<=x<KeySquare.link_slot pol e-1928+1928-8) in H.
   pose proof (KeySquare.depth pol e);lia. }
 assert (Start:State.rip s=Bits.w64(pc_word loc (Blocks.rip(fst st)))).
 { change (State.rip s=Bits.w64(DecoderPower.power bias+0));rewrite Z.add_0_r,PC,(proj1 Entry);reflexivity. }
 pose proof (RegionRun.byte_run_with_access PowerWrites.program abi_layout loc (Return.store_policy e) mapped raw
   Ed25519Simd.Pow2.Object.native_sites RO (Ed25519Simd.Pow2.Native.rows _ _ Place) (fun a H=>H) (Ed25519Simd.Pow2.Native.slots _ _ Place)
   st last (mem(machine p)) (mem(machine q)) s _
   (did_return Call) (byte_guarantee Call) (fun fuel=>RegionRun.align_free _ Ed25519Simd.Pow2.Object.native_alignment loc _ fuel _) Allow Im Start M) as Body.
 assert (Known:known_registers (fst st)).
 { intros reg Unknown;specialize (Values reg);change (resolve_scalar loc (Blocks.gpr (fst st) reg)=Some(LinkedCalls.regs(machine p) reg)) in Values.
   rewrite Unknown in Values;discriminate. }
 destruct (RegionABI.resume _ _ _ _ _ _ _ _ _ _ Run (did_return Call) Known R Body) as [n [t [Steps [At End]]]].
 exists n,t;split;[|exact (conj At (conj WF (conj Paid End)))].
 apply (RegionAccess.checked Steps),Ed25519Simd.Pow2.Native.permitted_reads with (size:=DecoderPower.size).
 - exact Place.
 - reflexivity.
Qed.
Lemma reload pol bias e p r bank t : LoadedImage.environment pol bias e ->
 PowerWrites.returned pol bias e p r -> cursor_at e (resumed r) bank t ->
 Machine.core.Access.step (PowerCall.reload_permissions bias) (Return.store_policy e) t=Some (PowerCall.reloaded bias t).
Proof.
 intros [_ Image] [_ [_ [Back _]]] [IP [W [Paid R]]].
 destruct (LoadedImage.symbols _ _ _ _ Image _ _ (BatchDecode.decode_in pol)) as [[Lo Hi] _].
 change (0<=bias+PowerCall.decoder) in Lo;change (bias+PowerCall.decoder+2984<=2^64) in Hi.
 destruct (proj1(LoadedImage.symbols _ _ _ _ Image _ _ (BatchDecode.helper_in pol))) as [Hlo Hhi].
 change (0<=bias+DecoderFrame.helper) in Hlo.
 change (bias+DecoderFrame.helper+Z.of_nat(length Decode.HelperBytes.symbol_bytes)<=2^64) in Hhi.
 assert (0xde0+8<=Z.of_nat(length Decode.HelperBytes.symbol_bytes)) by (vm_compute;discriminate).
 apply PowerCall.reload_step;[exact Lo|exact Hi|unfold DecoderFrame.at_literal;lia|unfold DecoderFrame.at_literal;lia| |].
 - destruct (BatchScalar.mapped_now _ _ _ Image _ _ _ Paid (BatchDecode.decode_in pol)) as [Map _].
   exact (rd_image W R Map).
 - rewrite IP,Back;apply w64_small;change (0<=bias+PowerCall.decoder+126<2^64);lia.
Qed.

Lemma stored pol e q bank t : cursor_at e q bank t -> PowerWrites.powers pol e q ->
 PowerWrites.stored_powers pol e (State.byte t).
Proof.
 intros [_ [W [_ R]]] Values sig j J;destruct (Values sig j J) as [B V].
 assert (Same:forall k,Pow2Bytes.buffer_words (State.byte t) (KeySquare.link_slot pol e+8) k=
   Pow2Bytes.buffer_words (mem(machine q)) (KeySquare.link_slot pol e+8) k) by exact (RegionABI.words_eq _ _ (rd_mem _ _ _ _ W R) _).
 split.
 - intros i I;unfold Wide51.cell;rewrite Same;exact (B i I).
 - erewrite Wide51.field_at_ext;[exact V|intros;apply Same|destruct sig;lia|exact J].
Qed.
End Chunk.
