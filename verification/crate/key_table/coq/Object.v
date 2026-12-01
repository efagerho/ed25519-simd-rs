From Coq Require Import List ZArith Bool Lia.
From Ed25519Simd.CachedAdd Require Object ObjectBytes.
From Ed25519Simd.Decode Require Import Kernels Program DecoderBytes HelperBytes.
From Ed25519Simd.KeyTable Require Import Fields Frame Image Rows Audit Correct ObjectBytes CachedBytes.
Import ListNotations. Local Open Scope Z_scope.

Theorem component_checks : component_facts
 ObjectBytes.address ObjectBytes.symbol_bytes DecoderBytes.address DecoderBytes.symbol_bytes
 HelperBytes.address HelperBytes.symbol_bytes CachedBytes.address CachedBytes.symbol_bytes.
Proof.
 constructor.
 - unfold image. split;[apply blocks_checked;vm_compute;reflexivity|].
   split;[vm_compute;reflexivity|]. split;[repeat constructor;vm_compute;discriminate|].
   vm_compute;split;reflexivity.
 - vm_compute;split;reflexivity.
 - exact Object.assembled_cached_add_correct.
 - exists code;split;[vm_compute;repeat split;reflexivity|].
   split;[apply frame_ok;vm_compute;reflexivity|].
   split;[apply field_frame_ok;vm_compute;reflexivity|]. split.
   + assert (B:forallb (fun v=>let d:=Instructions.destination v in (d<?5)%nat || ((10<=?d)&&(d<?15))%nat)
                       (Kernels.carry code)=true) by reflexivity.
     intros v H;apply forallb_forall with (x:=v) in B;auto.
     rewrite orb_true_iff,andb_true_iff,!Nat.ltb_lt,Nat.leb_le in B;exact B.
   + intros count flat sp point_ptr table_ptr incoming N Place _ Scratch W.
     destruct(frame_geometry sp (proj1 Place)) as [Align [Depth _]].
     split;[exact Align|split;[exact Depth|]]. apply result_correct;auto.
     split;[vm_compute;reflexivity|destruct op;vm_compute;reflexivity].
Qed.

From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.RegionResult sym.regions.ByteMemory.
From Machine.core Require State Step.
From Machine.core.theory Require Permissions Basics Images Memory.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.regions.RegionABI sym.cursors.StateView.
From Ed25519Simd.KeyTable Require CallLayout.

Theorem cursor_call : NativeBuilder.contract
 ObjectBytes.address ObjectBytes.symbol_bytes DecoderBytes.address DecoderBytes.symbol_bytes
 HelperBytes.address HelperBytes.symbol_bytes CachedBytes.address CachedBytes.symbol_bytes.
Proof. apply NativeBuilder.checked;repeat constructor;vm_compute;discriminate || reflexivity. Qed.

Local Lemma allowed s x : State.writable (stores s) x=true <->
 CallLayout.footprint (State.reg s State.RSP) (State.reg s State.RDI) (State.reg s State.RSI) x.
Proof. apply NativeBuilder.stores_spec. Qed.

Theorem assembled_key_table_correct : key_table_contract
 ObjectBytes.address ObjectBytes.symbol_bytes DecoderBytes.address DecoderBytes.symbol_bytes
 HelperBytes.address HelperBytes.symbol_bytes CachedBytes.address CachedBytes.symbol_bytes.
Proof.
 constructor.
 - intros bias s sp pt dst images IP Eight Place Align Map RO.
   pose (p:=initial (bias+ObjectBytes.address) (StateView.cpu s) (State.cf s)).
   assert (Loaded:CallLayout.loaded_images images (machine p) bias (NativeBuilder.buffers p)).
   { constructor;intros a bs Member;destruct (Map a bs Member) as [Bytes Fits].
     split;[exact Fits|split;[exact Bytes|]].
     intros x Range Own.
     assert (At:x=bias+a+Z.of_nat(Z.to_nat(x-(bias+a)))) by lia.
     rewrite At in Own;apply (proj2 (allowed s _)) in Own.
     rewrite (RO _ _ Member (Z.to_nat(x-(bias+a))) ltac:(lia)) in Own;discriminate. }
   destruct (cursor_call bias p (State.kmasks s) eq_refl Eight (StateView.words s) Place Align Loaded)
     as (q & bank & _ & Result & Body).
   destruct (Body (stores s) (fun x H=>proj2 (allowed s x) H) s IP (StateView.represents s))
     as (u & Prefix & Centers & n & t & Run & End & Rel).
   pose proof (NativeBuilder.words _ _ Result) as W.
   exists u;split;[exact Prefix|split;[exact Centers|]].
   exists n,t;split;[exact Run|split].
   + rewrite End,(NativeBuilder.return_pc _ _ Result).
     change (Bits.w64(read_word (State.byte s) sp)=State.load 8 s sp).
     rewrite RegionABI.reads_any;apply Basics.w64_small,Memory.load8_range.
   + split;[rewrite (rd_reg _ _ _ _ W Rel State.RSP);apply (NativeBuilder.return_sp _ _ Result)|].
     split.
     * intros g In;rewrite (rd_reg _ _ _ _ W Rel),(NativeBuilder.saved_registers _ _ Result) by exact In.
       exact (RegionABI.reg_at s g).
     * assert (Rows:NativeTable.contents dst (buffer_words (State.byte s) pt) (State.byte t)).
       { eapply NativeTable.preserve;[|exact (NativeBuilder.table _ _ Result)].
         intros x _;apply (rd_mem _ _ _ _ W Rel). }
       split;[exact (proj1 Rows)|intros;apply NativeTable.signed_entry;assumption].
 - exact (linked_layout _ _ _ _ _ _ _ _ component_checks).
 - destruct (table_execution _ _ _ _ _ _ _ _ component_checks) as (k & Bound & _ & _ & _ & Run).
   exists k;split;[exact Bound|];intros;apply Run;auto.
Qed.
