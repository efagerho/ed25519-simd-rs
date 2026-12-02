(* The output is writable and unreadable. The eighth active lane exercises
   the last index, the last flag and the final byte of the metadata count. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Bits State Access.
From Machine.core.theory Require ImageMemory.
From Ed25519Simd.Zip215 Require ScatterBytes.
From Ed25519Simd.VerifyBatch Require ScatterAccess.
Import ListNotations. Local Open Scope Z_scope.

Local Definition base:=256.
Local Definition metadata:=1024.
Local Definition stack:=2048.
Local Definition output:=4096.
Local Definition code:=Zip215.ScatterBytes.symbol_bytes.
Local Definition entry count invalid:=State.State base
 (fun r=>match r with State.RDI=>metadata | State.RSP=>stack | State.RSI=>output |
   State.RDX=>8 | State.RAX=>0x85 | _=>0 end)
 (fun _ _=>0) (fun _ _=>false) None None
 (ImageMemory.contents [(base,code)] (fun x=>
   if x<?metadata+8 then 1
   else if x<?metadata+72 then
     let j:=(x-metadata-8)/8 in Bits.byte_of (if invalid && (j=?7) then 8 else 7-j) ((x-metadata) mod 8)
   else if x<?metadata+80 then Bits.byte_of count (x-metadata-72)
   else if x<?stack+8 then Bits.byte_of 42 (x-stack) else 0)).
Local Definition execute count invalid hole n:=
 let p:=ScatterAccess.permissions base metadata stack in
 Access.run (Access.Permissions (Access.executable p) (fun x=>Access.readable p x && negb (x=?hole)))
   (State.Policy (fun x=>(output<=?x)&&(x<?output+8))) n (entry count invalid).
Local Definition returned t status:=(State.rip t=?42) && (State.reg t State.RSP=?stack+8) && (State.reg t State.RAX=?status).
Example eight_lanes :
 (match execute 8 false 0 88 with Some t=>returned t 1 &&
   forallb (fun i=>State.byte t (output+Z.of_nat i)=?Z.b2z(Z.testbit 0x85 (7-Z.of_nat i))) (seq 0 8)
 | None=>false end)=true.
Proof. vm_compute;reflexivity. Qed.

Example missing_byte : Forall (fun hole=>execute 8 false hole 88=None)
 [metadata+7;metadata+71;metadata+79;stack+7].
Proof. repeat (constructor;[vm_compute;reflexivity|]);constructor. Qed.

(* Invalid counts and indices exit before reading an unused flag. *)
Example early_exit :
 (match execute 9 false metadata 5 with Some t=>returned t 0 |None=>false end)=true /\
 (match execute 0 false metadata 8 with Some t=>returned t 1 |None=>false end)=true /\
 (match execute 8 true (metadata+7) 81 with Some t=>returned t 0 |None=>false end)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
