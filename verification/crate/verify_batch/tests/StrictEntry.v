(* A canonical S=0 would reach point decoding in the inner kernel. The Rust
   entry rejects the zero public key and redirects only the signature field. *)
From Coq Require Import List ZArith Bool.
From Coq Require Import FSets.FMapPositive.
From Machine.core Require Import State Bits.
From Machine.core Require Access.
From Machine.core.theory Require Search.
From Ed25519Simd.SignatureScalar Require OrderBytes.
From Ed25519Simd.VerifyBatch Require CoreReject RejectedBatch StrictBytes PointBytes.
Import ListNotations. Local Open Scope Z_scope.
Module F:=RejectedBatch.
Definition extra:=[(StrictBytes.address,StrictBytes.symbol_bytes);(PointBytes.address,PointBytes.symbol_bytes)].
Definition linked:=fold_left (fun m '(a,bs)=>F.install (Z.to_pos a) bs m) extra F.linked.
Definition memory x:=if F.rows<=?x then
 (if F.in_range F.signature 64 x then 0 else F.inputs x)
 else match PositiveMap.find (Z.to_pos x) linked with Some b=>b|None=>F.inputs x end.
Definition entry:=with_mem (CoreReject.entry StrictBytes.address) memory.
Definition sentinel:=StrictBytes.address+73.
Definition permissions:=Access.Permissions
 (fun x=>Access.executable (CoreReject.access 40 (sentinel+32) 32) x ||
   existsb (fun '(p,bs)=>F.in_range p (Z.of_nat(length bs)) x) extra)
 (fun x=>Access.readable (CoreReject.access 40 (sentinel+32) 32) x || F.in_range (F.rows+64) 32 x).
Definition stores n:=State.Policy (fun x=>F.allowed x || F.in_range (F.rows+8) n x).
Definition result s:=CoreReject.result StrictBytes.address s && (load 8 s (F.rows+8)=?sentinel)
 && (load 8 s (F.rows+16)=?F.rows+200) && (load 8 s (F.signature+32)=?0).

Example original_row_rejected:
 exists n s,Access.run permissions (stores 8) n entry=Some s /\ CoreReject.returned s=true /\ result s=true.
Proof. apply (Search.checked_run _ _ _ _ 650);vm_compute;reflexivity. Qed.

Example denied_pointer_byte:forall n s,Access.run permissions (stores 7) n entry=Some s ->
 CoreReject.returned s=false.
Proof. apply (Search.stopped_misses _ _ _ 650);vm_compute;reflexivity. Qed.
