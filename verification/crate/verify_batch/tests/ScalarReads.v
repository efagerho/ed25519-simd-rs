(* Two rows remain after the first window. Run preparation pointer staging and the first pair of YMM loads in the linked S checker. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Bits State Access.
From Machine.core.theory Require ImageMemory.
From Machine Require Import sym.cursors.LinkedCalls.
From Ed25519Simd.VerifyBatch Require Import Policy.
From Ed25519Simd.VerifyBatch Require ScalarAccess.
Import ListNotations. Local Open Scope Z_scope.

Local Definition base:=2^30.
Local Definition top:=8192.
Local Definition frame:=top-1000.
Local Definition rows:=32768.
Local Definition sig j:=65536+128*j.
Local Definition descriptors x:=let k:=(x-rows) mod 40 in
 if (8<=?k)&&(k<?16) then Bits.byte_of (sig ((x-rows)/40)) (k-8) else 0.
Local Definition caller:=CPU (fun r=>match r with 4%nat=>top | 6%nat=>10 | 7%nat=>rows | _=>0 end)
 (fun _ _=>0) None descriptors.
Local Definition check shift hole:=
 let p:=@ScalarAccess.permissions (BatchWindow.at_memory 8 descriptors) Zip215 base caller in
 let table:=frame+576 in
 let images:=map (fun '(a,bs)=>(base+a,bs)) (ScalarAccess.wrappers Zip215)++
   [(base+PrepareNative.scalar,firstn 18 SignatureScalar.ObjectBytes.symbol_bytes)] in
 let memory:=ImageMemory.contents images (fun x=>
   if (table<=?x)&&(x<?table+64) then
     let ptr:=if x<?table+8 then sig 8+shift else sig 9 in Bits.byte_of ptr ((x-table) mod 8)
   else 0) in
 let start:=State.State (base+BatchScalar.first_symbol Zip215)
   (fun r=>match r with State.RSP=>frame-8 | State.RSI=>frame+512 | State.RDI=>16384 | _=>0 end)
   (fun _ _=>0) (fun _ _=>false) None None memory in
 option_map State.rip (Access.run
   (Access.Permissions (Access.executable p) (fun x=>Access.readable p x && negb(x=?hole)))
   (State.Policy (fun x=>(top-2048<=?x)&&(x<?top))) 21 start).

Example scalar_operands :
 check 0 (sig 8+31)=Some(base+PrepareNative.scalar+18) /\
 check 0 (frame+639)=None /\ check 0 (sig 8+63)=None /\ check 0 (sig 9+63)=None /\
 check (-32) 0=None /\ check (-128) 0=None.
Proof. vm_compute;repeat split;reflexivity. Qed.
