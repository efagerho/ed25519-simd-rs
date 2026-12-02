(* The core state at the return of the signature-scalar check, where the
   decoder segment starts. Every field is a canonical read of that state. *)
From Coq Require Import List ZArith.
From Machine.core Require Bits State.
From Curve25519 Require Scalar SignedRadix16.
From ProofArithmetic Require Radix.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require Rows BatchWindow BatchScalar ScalarReject ScalarInputs.
Local Open Scope Z_scope.

Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition digits e (c:State.state) j :=
 map (fun k=>SignedRadix16.signed_byte (State.byte c (scratch e+512+64*Z.of_nat j+Z.of_nat k))) (seq 0 64).
Record scalar_return pol bias e (c:State.state) : Prop := ScalarReturn {
 return_pc : State.rip c=Bits.w64(bias+PrepareChunk.CommonBytes.address+65);
 return_stack : State.reg c State.RSP=BatchScalar.common_top pol e-104;
 scalar_mask : 0<=State.reg c State.RAX<256;
 scalar_bits : forall j,(j<8)%nat -> (Z.testbit (State.reg c State.RAX) (Z.of_nat j)=true <->
   ScalarReject.original_scalar e (BatchWindow.row e j)<Scalar.L);
 scalar_digits : forall j,(j<8)%nat -> let x:=ScalarReject.original_scalar e (BatchWindow.row e j) in
   let ds:=digits e c j in
   if x <? Scalar.L then Forall (fun d=> -8<=d<8) ds /\ Radix.number 16 ds=x else ds=repeat 0 64;
 scratch_base : State.reg c State.RBX=scratch e;
 pointer_table : State.reg c State.R15=Rows.frame e+512;
 prepared : State.reg c State.R13=Rows.frame e+768;
 identity : State.reg c State.R12=State.reg e State.R8;
 pointers : forall j (sig:bool),(j<8)%nat ->
   State.load 8 c (Rows.frame e+512+(if sig then 64 else 0)+8*Z.of_nat j)=ScalarInputs.encoding_ptr e j sig;
 original : forall x,~writable e x -> State.byte c x=State.byte e x
}.
End Iteration.
