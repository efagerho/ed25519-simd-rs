(* The Rust ABI and its observable result on the caller's original bytes. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Import State Bits.
From Machine.core.theory Require Import Images.
From Machine.core.theory Require SysV.
From Machine.sym.cursors Require StateView.
From Ed25519 Require Simd0376.
From Ed25519Simd.VerifyBatch Require Import Policy Scatter Return Audit.
From Ed25519Simd.VerifyBatch Require AdmissionAccess AdmissionCall AdmissionHandoff AdmissionKernel AdmissionLoop ZipBytes.
Local Open Scope Z_scope.

Definition stores s:=State.Policy (fun x=>
 State.writable (AdmissionHandoff.policy s) x || State.writable (store_policy (StateView.cpu s)) x).

Record caller bias s:Prop:=Caller {
 wrapper_images:images_ok bias AdmissionCall.images s;
 kernel_layout:caller_conditions Zip215 bias ZipBytes.address ZipBytes.symbol_bytes (StateView.cpu s);
 mutable_rows:0<AdmissionLoop.total s -> AdmissionKernel.live_layout bias s
}.

Definition contract pc := forall bias s,State.rip s=w64(bias+pc) -> caller bias s ->
 exists n final,Machine.core.Access.run (AdmissionAccess.permissions bias s) (stores s) n s=Some final /\
 State.rip final=load 8 s (reg s RSP) /\ reg final RSP=reg s RSP+8 /\ reg final RAX=1 /\
 (forall g,In g SysV.callee_saved -> reg final g=reg s g) /\
 (forall x,State.writable (stores s) x=false -> byte final x=byte s x) /\
 (reg s RSI=0 -> forall x,byte final x=byte s x) /\
 forall i,(i<Z.to_nat (reg s RSI))%nat -> exists v:bool,
 byte final (reg s RDX+Z.of_nat(output_index (byte s) (reg s RDI) i))=Z.b2z v /\
 (v=true <-> Simd0376.accepts (read_input (byte s) (reg s RDI) i)).
