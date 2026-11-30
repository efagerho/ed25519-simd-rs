(* The first eight descriptors publish to indices 1..8. The ninth publishes
   to index 0 from a padded tail. Every S equals 2^256-1. *)
From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.Instructions sym.cursors.LinkedCalls sym.cursors.WordSemantics sym.regions.FlatMemory.
From Machine.core Require State Access.
From Machine.core.theory Require Search.
From Ed25519Simd.VerifyBatch Require Import Policy.
From Ed25519Simd.VerifyBatch Require RejectedBatch CoreReject ScalarReject ZipBytes.
Import ListNotations. Local Open Scope Z_scope.

Local Notation rows:=RejectedBatch.rows.
Local Notation out:=RejectedBatch.output.
Definition image x:=
 if x<?rows then RejectedBatch.image x
 else if x<?rows+360 then
   word_byte (nth (Z.to_nat (((x-rows) mod 40)/8))
      [rows+640;(if x<?rows+320 then rows+512 else rows+832);rows+768;0;((x-rows)/40+1) mod 9] 0) ((x-rows) mod 8)
 else if ((rows+544<=?x)&&(x<?rows+576)) || ((rows+864<=?x)&&(x<?rows+896)) then 255
 else if (out<=?x)&&(x<?out+9) then 254
 else RejectedBatch.inputs x.
Definition initial:=CPU (put (regs RejectedBatch.initial) 6 9) (vectors RejectedBatch.initial) None image.
Local Definition write x:=RejectedBatch.private x || RejectedBatch.in_range out 9 x.
Local Definition tail_write x:=RejectedBatch.private x || (x=?out).
Local Definition pc pol:=match pol with Zip215=>ZipBytes.address end.
Local Definition text pol:=match pol with Zip215=>ZipBytes.symbol_bytes end.
Local Definition access pol:=ScalarReject.permissions pol 0 (pc pol) (text pol) initial.
Local Definition next_window pc s:=(State.rip s=?pc+56) && (State.reg s State.R12=?1) &&
 (State.reg s State.RBX=?rows+320).
Local Definition first_outputs s:=(State.byte s out=?254) &&
 forallb (fun j=>State.byte s (out+1+Z.of_nat j)=?0) (seq 0 8).
Local Definition final_outputs s:=(State.reg s State.RAX=?1) &&
 forallb (fun j=>State.byte s (out+Z.of_nat j)=?0) (seq 0 9).

(* Earlier output positions lose write permission at the back edge. The
   same core state, including its byte memory, starts the padded tail. *)
Example both_windows_return pol :
 exists n mid m t,
 Access.run (access pol) (State.Policy write) n (CoreReject.cpu_at (pc pol) initial)=Some mid /\
 next_window (pc pol) mid=true /\ first_outputs mid=true /\
 Access.run (access pol) (State.Policy tail_write) m mid=Some t /\ CoreReject.returned t=true /\ final_outputs t=true.
Proof.
 set (tail:=Search.check (access pol) (State.Policy tail_write) CoreReject.returned final_outputs 600).
 assert (Test:Search.check (access pol) (State.Policy write) (next_window (pc pol))
    (fun s=>first_outputs s && tail s) 600 (CoreReject.cpu_at (pc pol) initial)=true)
   by (destruct pol;vm_compute;reflexivity).
 destruct (Search.checked_run _ _ _ _ _ _ Test) as (n & mid & Prefix & At & After).
 apply andb_true_iff in After as [First Last].
 destruct (Search.checked_run _ _ _ _ _ _ Last) as (m & t & End & Return & Output).
 exists n,mid,m,t;auto 7.
Qed.

(* Only the ninth row points to this S. Its last byte is required after the
   first eight rejection bytes have already been published. *)
Example tail_requires_its_scalar pol :
 let grant:=access pol in
 let cut:=Access.Permissions (Access.executable grant)
   (fun x=>Access.readable grant x && negb (x=?rows+895)) in
 forall n t,Access.run cut (State.Policy write) n (CoreReject.cpu_at (pc pol) initial)=Some t ->
   CoreReject.returned t=false.
Proof.
 intros grant cut;apply (Search.stopped_misses _ _ CoreReject.returned 1200);
 destruct pol;vm_compute;reflexivity.
Qed.
