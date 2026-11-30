(* A full nonempty, padded signature rejection from the ZIP-215 entry, with
   all fetches, calls, stores and returns on the same flat machine. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require State Step Access.
From Machine.core.theory Require Search.
From Ed25519Simd.SignatureScalar Require OrderBytes.
From Ed25519Simd.VerifyBatch Require Import Policy.
From Ed25519Simd.VerifyBatch Require RejectedBatch ZipBytes.
Import ListNotations. Local Open Scope Z_scope.
Module F := RejectedBatch.

Definition cpu_at pc s := State.State pc
  (fun r=>LinkedCalls.regs s (Z.to_nat (State.gpr_num r)))
  (fun _ _=>0) (fun _ _=>true) None None (LinkedCalls.mem s).
Definition entry pc:=cpu_at pc F.initial.

Definition access descriptor_bytes scalar scalar_bytes := Access.Permissions
 (fun x=>existsb (fun '(pc,bs)=>negb (pc=?OrderBytes.address) &&
   F.in_range pc (Z.of_nat(length bs)) x) F.symbols)
 (fun x=>F.private x || F.in_range F.rows descriptor_bytes x || F.in_range scalar scalar_bytes x ||
   F.in_range OrderBytes.address 32 x || F.in_range F.stack 8 x).
Definition returned c := (State.rip c=?F.ret) && (State.reg c State.RSP=?F.stack+8).
Definition result pc t:=(State.reg t State.RAX=?1) && (State.byte t F.output=?0) &&
 forallb (fun r=>State.reg t r=?State.reg (entry pc) r)
   [State.RBX;State.RBP;State.R12;State.R13;State.R14;State.R15].

Example one_window pc : In pc [ZipBytes.address] ->
 exists n t,Access.run (access 40 (F.signature+32) 32) (State.Policy F.allowed) n (entry pc)=Some t /\
 returned t=true /\ result pc t=true.
Proof.
 intros [<-|[]];apply (Search.checked_run _ _ _ _ 600);vm_compute;reflexivity.
Qed.

Theorem original_verdict pol : let pc:=match pol with Zip215=>ZipBytes.address end in
 exists n t,Access.run (access 40 (F.signature+32) 32) (State.Policy F.allowed) n (entry pc)=Some t /\
 returned t=true /\ result pc t=true /\
 (State.byte t F.output=1 <-> signature_accepts pol (read_input (State.byte (entry pc)) F.rows 0)).
Proof.
 intro pc;assert (Member:In pc [ZipBytes.address])
   by (destruct pol;cbn [pc In];tauto).
 destruct (one_window _ Member) as (n & t & Run & Ret & OK).
 exists n,t;split;[exact Run|split;[exact Ret|split;[exact OK|]]].
 apply andb_true_iff in OK as [Result _];apply andb_true_iff in Result as [_ Byte];apply Z.eqb_eq in Byte.
 split;[lia|intros [Canon _];change (2^256-1<Curve25519.Scalar.L) in Canon;vm_compute in Canon;discriminate].
Qed.

(* Removing one byte of S prevents a return from the linked entry. *)
Example truncated_scalar : forall pc, In pc [ZipBytes.address] ->
 forall n t,Access.run (access 40 (F.signature+32) 31) (State.Policy F.allowed) n (entry pc)=Some t ->
 returned t=false.
Proof.
 intros pc [<-|[]];apply (Search.stopped_misses _ _ returned 600);vm_compute;reflexivity.
Qed.
