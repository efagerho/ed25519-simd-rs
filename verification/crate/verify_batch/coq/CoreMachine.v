(* Entry-to-return consequences of the public contract for empty batches
   and batches of noncanonical scalars of any length. *)
From Coq Require Import List ZArith Lia.
From Ed25519Simd.VerifyBatch Require Import Policy Scatter Return Audit.
From Ed25519Simd.VerifyBatch Require Object ZipBytes.
From Machine.core Require Bits State Step.
Import ListNotations.
Local Open Scope Z_scope.

Theorem zip215_empty_batch_runs bias c :
 let pc:=ZipBytes.address in let text:=ZipBytes.symbol_bytes in
 caller_conditions Zip215 bias pc text c -> count c=0%nat ->
 State.rip c=Bits.w64(bias+pc) -> empty_execution (bias+pc) text c.
Proof.
 intros pc text A Empty IP.
 destruct (verify _ _ _ Object.cofactored_kernel_correct bias c IP A)
   as (n & t & _ & Checked & _ & Back & SP & AX & Saved & _ & Mem & _).
 destruct (Checked Empty) as [-> Run].
 exists t;exact (conj Run (conj Back (conj SP (conj AX (conj Saved (Mem Empty)))))).
Qed.

(* The mathematical rejection follows from the full entry-to-return theorem,
   including when the batch spans several windows and indices are permuted. *)
Theorem noncanonical_batches_return bias c :
 let pc:=ZipBytes.address in let text:=ZipBytes.symbol_bytes in
 caller_conditions Zip215 bias pc text c -> ScalarReject.all_noncanonical c ->
 State.rip c=Bits.w64(bias+pc) ->
 exists n t,Machine.core.Access.run (ScalarReject.permissions Zip215 bias pc text c) (Return.store_policy c) n c=Some t /\ batch_return Zip215 c t /\
 forall j,(j<count c)%nat -> State.byte t (output c+Z.of_nat(position c j))=0.
Proof.
 intros pc text A Bad IP;destruct (verify _ _ _ Object.cofactored_kernel_correct bias c IP A)
   as (n & t & _ & _ & Checked & Result);exists n,t;split;[exact (Checked _ (Screened.scalars _ _ _ _ _ Bad))|split;[exact Result|]].
 destruct Result as [_ [_ [_ [_ [_ [_ Out]]]]]];intros j J;destruct (Out j J) as ([|] & Byte & Law);[|exact Byte].
 destruct (proj1 Law eq_refl) as [Canon _];change (ScalarReject.original_scalar c j<Scalar.L) in Canon;specialize (Bad j J);lia.
Qed.

(* At least one malformed component in every row prevents the entry
   from reaching hashing and scoring, including across padded windows. *)
Theorem screened_batches_return bias c :
 let pc:=ZipBytes.address in let text:=ZipBytes.symbol_bytes in
 caller_conditions Zip215 bias pc text c -> Screened.all_ineligible c -> State.rip c=Bits.w64(bias+pc) ->
 exists n t,Machine.core.Access.run (Screened.permissions Zip215 bias pc text c) (Return.store_policy c) n c=Some t /\
 batch_return Zip215 c t /\ forall j,(j<count c)%nat -> State.byte t (output c+Z.of_nat(position c j))=0.
Proof.
 intros pc text A Bad IP;destruct (verify _ _ _ Object.cofactored_kernel_correct bias c IP A)
   as (n & t & _ & _ & Checked & Result);exists n,t;split;[exact (Checked _ (Screened.points _ _ _ _ _ Bad))|split;[exact Result|]].
 destruct Result as [_ [_ [_ [_ [_ [_ Out]]]]]];intros j J;destruct (Out j J) as ([|] & Byte & Law);[|exact Byte].
 exfalso;apply (Bad j J). pose proof (Optimized.accepted_eligible _ _ (proj1 Law eq_refl)) as Sig;exact Sig.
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
