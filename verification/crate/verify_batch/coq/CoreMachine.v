(* Entry-to-return consequences of the public contract for empty batches
   and batches of noncanonical scalars of any length. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.MemoryGeometry.
From Machine Require sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.cursors.LinkedRun
  sym.masks.MaskedResult.
From Ed25519Simd.VerifyBatch Require Import Policy Scatter Return Audit.
From Ed25519Simd.VerifyBatch Require Object ZipBytes.
From Ed25519Simd.VerifyBatch Require PrepareVectors.
From Machine.core Require Bits State Step.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related sym.cursors.ScalarSim sym.cursors.FetchSim.
From Machine Require sym.masks.BlockSim sym.cursors.StateView.
From Machine.core.theory Require BlockWalk.
Import ListNotations.
Local Open Scope Z_scope.

Theorem zip215_empty_batch_runs bias c :
 let e:=StateView.cpu c in let pc:=ZipBytes.address in let text:=ZipBytes.symbol_bytes in
 caller_conditions Zip215 bias pc text e -> count e=0%nat ->
 State.rip c=Bits.w64(bias+pc) -> empty_execution (bias+pc) text c.
Proof.
 intros e pc text A Empty IP.
 destruct (verify _ _ _ Object.cofactored_kernel_correct bias c IP A)
   as (n & t & _ & Checked & _ & Back & SP & AX & Saved & _ & Mem & _).
 destruct (Checked Empty) as [-> Run].
 exists t;exact (conj Run (conj Back (conj SP (conj AX (conj Saved (Mem Empty)))))).
Qed.

(* The mathematical rejection follows from the full entry-to-return theorem,
   including when the batch spans several windows and indices are permuted. *)
Theorem noncanonical_batches_return bias c :
 let e:=StateView.cpu c in let pc:=ZipBytes.address in let text:=ZipBytes.symbol_bytes in
 caller_conditions Zip215 bias pc text e -> ScalarReject.all_noncanonical e ->
 State.rip c=Bits.w64(bias+pc) ->
 exists n t,Machine.core.Access.run (ScalarReject.permissions Zip215 bias pc text e) (Return.store_policy e) n c=Some t /\ batch_return Zip215 c t /\
 forall j,(j<count e)%nat -> State.byte t (output e+Z.of_nat(position e j))=0.
Proof.
 intros e pc text A Bad IP;destruct (verify _ _ _ Object.cofactored_kernel_correct bias c IP A)
   as (n & t & _ & _ & Checked & Result);exists n,t;split;[exact (Checked _ (Screened.scalars _ _ _ _ _ Bad))|split;[exact Result|]].
 destruct Result as [_ [_ [_ [_ [_ [_ Out]]]]]];intros j J;destruct (Out j J) as ([|] & Byte & Law);[|exact Byte].
 destruct (proj1 Law eq_refl) as [Canon _];change (ScalarReject.original_scalar e j<Scalar.L) in Canon;specialize (Bad j J);lia.
Qed.

(* At least one malformed component in every row prevents the entry
   from reaching hashing and scoring, including across padded windows. *)
Theorem screened_batches_return bias c :
 let e:=StateView.cpu c in let pc:=ZipBytes.address in let text:=ZipBytes.symbol_bytes in
 caller_conditions Zip215 bias pc text e -> Screened.all_ineligible e -> State.rip c=Bits.w64(bias+pc) ->
 exists n t,Machine.core.Access.run (Screened.permissions Zip215 bias pc text e) (Return.store_policy e) n c=Some t /\
 batch_return Zip215 c t /\ forall j,(j<count e)%nat -> State.byte t (output e+Z.of_nat(position e j))=0.
Proof.
 intros e pc text A Bad IP;destruct (verify _ _ _ Object.cofactored_kernel_correct bias c IP A)
   as (n & t & _ & _ & Checked & Result);exists n,t;split;[exact (Checked _ (Screened.points _ _ _ _ _ Bad))|split;[exact Result|]].
 destruct Result as [_ [_ [_ [_ [_ [_ Out]]]]]];intros j J;destruct (Out j J) as ([|] & Byte & Law);[|exact Byte].
 exfalso;apply (Bad j J). pose proof (Optimized.accepted_eligible _ _ (proj1 Law eq_refl)) as Sig;exact Sig.
Qed.

(* Blocks of opmask and masked vector operations.

   [BlockSim.masked_block_sim] and [BlockSim.predicate_sim] hold for every
   list the batch proof executes with [MaskedResult.execute] or
   [PredicateBlock.execute]: each operation is assembled as the core encoding
   of its core instruction, so an execution of the list is as many steps of
   the core machine as the list has operations. One of them in full: the
   block that builds the pointer vectors for the preparation call. *)
Corollary prepare_pointers_run pol o p ks q bank c :
  MaskedResult.execute o PrepareVectors.pointers p ks = Some (q, bank) ->
  well_formed (LinkedRun.machine p) ->
  related (LinkedRun.machine p) (LinkedRun.carry p) ks c ->
  State.rip c = Bits.w64 (LinkedRun.ip p) ->
  exists c', Step.run pol 5 c = Some c' /\
    related (LinkedRun.machine q) (LinkedRun.carry q) bank c' /\
    State.rip c' = Bits.w64 (LinkedRun.ip q).
Proof.
  apply (BlockSim.masked_block_sim pol o PrepareVectors.pointers).
Qed.

(* These linked symbols have no inline data. Re-encoding the core
   disassembly must account for every byte, including the last RET. *)
From Ed25519Simd.Sha512Challenge Require ObjectBytes.
From Machine.core.theory Require Program.

Theorem policy_helpers_decode : Forall Program.instruction_text
  [Sha512Challenge.ObjectBytes.symbol_bytes].
Proof.
  repeat (apply Forall_cons; [apply (Program.certify_text 1500); vm_compute; reflexivity|]).
  constructor.
Qed.
