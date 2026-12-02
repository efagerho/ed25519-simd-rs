(* Interpret a kernel return on screened descriptors in terms of the
   original caller inputs. The descriptor relation is the handoff premise. *)
From Coq Require Import List ZArith.
From Machine.core Require State Step Bits.
From Ed25519 Require Simd0376.
From Ed25519Simd.VerifyBatch Require Import Policy Scatter Return Audit Object.
From Ed25519Simd.VerifyBatch Require AdmissionImage PointClassifier AdmissionCall AdmissionEmpty ZipBytes.
Local Open Scope Z_scope.

Theorem prepared_batch bias entry (source:nat->input) :
 State.rip entry=Bits.w64 (bias+ZipBytes.address) ->
 caller_conditions Zip215 bias ZipBytes.address ZipBytes.symbol_bytes entry ->
 (forall i,(i<count entry)%nat ->
   read_input (State.byte entry) (State.reg entry State.RDI) i=Simd0376.prepared (source i)) ->
 exists n final, Machine.core.Access.run (BatchAccess.permissions Zip215 bias ZipBytes.address ZipBytes.symbol_bytes entry) (store_policy entry) n entry=Some final /\
   batch_return Zip215 entry final /\
   forall i,(i<count entry)%nat -> exists v:bool,
   State.byte final (output entry+Z.of_nat(position entry i))=Z.b2z v /\
   (v=true <-> Simd0376.accepts (source i)).
Proof.
 intros PC C Rows.
 destruct (Object.execution bias entry PC C)
   as (n & final & _ & _ & Checked & Return).
 exists n,final;split;[exact (Checked _ (or_intror eq_refl))|split;[exact Return|]].
 destruct Return as [_ [_ [_ [_ [_ [_ Verdict]]]]]].
 intros i I;destruct (Verdict i I) as (v & V & Spec).
 exists v;split;[exact V|]. rewrite Spec,Rows by exact I.
 apply Simd0376.prepared_accepts.
Qed.
