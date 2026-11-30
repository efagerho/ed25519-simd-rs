(* Exercise the linked masked message load with the permissions of the second
   batch window. Two live descriptors remain. Padding repeats the last one. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Bits State Step Encode Access.
From Machine.core.theory Require ImageMemory.
From Machine Require Import sym.cursors.LinkedCalls.
From Ed25519Simd.Sha512Challenge Require Image ObjectBytes.
From Ed25519Simd.VerifyBatch Require HashAccess.
Import ListNotations. Local Open Scope Z_scope.
Module SHA:=Sha512Challenge.Image.

Local Definition rows:=32768.
Local Definition payload j:=2048+32*j.
Local Definition descriptors x:=
 let j:=(x-rows)/40 in let k:=(x-rows) mod 40 in
 if (16<=?k)&&(k<?24) then Bits.byte_of (payload j) (k-16)
 else if (24<=?k)&&(k<?32) then Bits.byte_of (if j=?8 then 3 else 2) (k-24) else 0.
Local Definition caller:=CPU (fun r=>match r with
 | 4%nat=>8192 | 1%nat=>16384 | 6%nat=>10 | 7%nat=>rows | _=>0 end)
 (fun _ _=>0) None descriptors.
Local Definition bias:=2^30.
Local Definition origin:=bias+Sha512Challenge.ObjectBytes.address.
Local Definition load_offset:=Eval vm_compute in
 (SHA.offset (SHA.Partial 0) SHA.listing+
  length (flat_map Encode.encode (firstn 5 (SHA.partial_ops 8))))%nat.
Local Definition load_bytes:=Eval vm_compute in
 firstn 15 (skipn load_offset Sha512Challenge.ObjectBytes.symbol_bytes).
Local Definition read_message on ptr bytes:=
 let permissions:=@HashAccess.permissions (BatchWindow.at_memory 8 descriptors) bias caller on in
 let pc:=origin+Z.of_nat load_offset in
 let s:=State.State pc (fun r=>match r with State.R10=>ptr | _=>0 end) (fun _ _=>0)
   (fun k i=>Nat.eqb k 2 && Nat.ltb i bytes) None None
   (ImageMemory.contents [(pc,load_bytes)] (fun _=>91)) in
 option_map (fun t=>State.lane t 8 0%nat) (Access.step permissions (State.Policy (fun _=>false)) s).

Example selected_first :
 read_message (Nat.eqb 0) (payload 8) 3=Some 0x5b5b5b /\
 read_message (Nat.eqb 0) (payload 8) 4=None /\
 read_message (Nat.eqb 0) (payload 7) 1=None /\
 read_message (Nat.eqb 0) (payload 9) 1=None.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example padded_last :
 read_message (Nat.eqb 7) (payload 9) 2=Some 0x5b5b /\
 read_message (Nat.eqb 7) (payload 9) 3=None /\
 read_message (fun _=>false) (payload 9) 1=None /\
 read_message (fun _=>false) (payload 9) 0=Some 0.
Proof. vm_compute;repeat split;reflexivity. Qed.
