From Coq Require Import List ZArith Bool FSets.FMapPositive.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.ByteMemory sym.regions.FlatMemory.
From Curve25519 Require Import Field Radix51.
From Ed25519Simd.Decode Require DecoderBytes.
From Ed25519Simd.VerifyBatch Require Import DecoderUnpack DecoderSave BatchDecode.
From Ed25519Simd.VerifyBatch Require RejectedBatch.
Local Open Scope Z_scope.

(* Lane zero encodes 2. All other lanes encode p+1 and set the sign bit.
   Start immediately after the word transpose, with all mask bits dirty. *)
Definition code_end:=DecoderBytes.address+Z.of_nat(length DecoderBytes.symbol_bytes).
Definition scratch:=64*(code_end/64+2).
Definition image:=RejectedBatch.install (Z.to_pos DecoderBytes.address) DecoderBytes.symbol_bytes (PositiveMap.empty Z).
Definition memory x:=match PositiveMap.find (Z.to_pos x) image with Some b=>b |None=>0 end.
Definition key j:=if Nat.eqb j 0 then 2 else 2^255+prime+1.
Definition source j (r:nat):=match r with
 | 29%nat=>2^51-1 | 0%nat=>key j mod 2^64 | 4%nat=>key j/2^64 mod 2^64
 | 2%nat=>key j/2^128 mod 2^64 | 6%nat=>key j/2^192 mod 2^64 | _=>0 end.
Definition initial:=CPU (fun r=>if Nat.eqb r 7 then scratch+1024 else scratch) source None memory.
Definition trial:=let p:=Cursor (DecoderBytes.address+355) initial None nil in
 match unpack 0 p (fun _ _=>true) with None=>false | Some (y,_)=>match preserve 0 y with
 | None=>false | Some q=>let s:=machine q in (ip q=?DecoderBytes.address+497) && (regs s 0%nat=?254) &&
 (Nat.eqb (length(log q)) 5) && forallb (fun j=>Radix51.limbs (digits false initial s j)=? key j mod 2^255) (seq 0 8)
 end end.
Example signs_and_noncanonical_y : trial=true.
Proof. lazy;reflexivity. Qed.

From Machine.core Require State Access.
From Machine.core.theory Require ImageMemory.
From Ed25519Simd.VerifyBatch Require PowerCall.
Import ListNotations.

(* The first decoder instruction after pow2 returns is a RIP-relative
   broadcast. Its eight bytes belong to the relocated field helper. *)
Local Definition reload_at denied_fetch denied_read :=
 let slide:=8192 in let base:=slide+PowerCall.decoder in
 let s:=State.State (base+126) (fun _=>0) (fun _ _=>77) (fun _ _=>false) None None
   (ImageMemory.contents [(base,DecoderBytes.symbol_bytes);
     (slide+DecoderFrame.helper,Decode.HelperBytes.symbol_bytes)] (fun _=>0)) in
 let p:=PowerCall.reload_permissions slide in
 Access.step (Access.Permissions (fun x=>Access.executable p x && negb(x=?denied_fetch))
   (fun x=>Access.readable p x && negb(x=?denied_read))) (State.Policy (fun _=>false)) s.

Example power_return_literal :
 (match reload_at (-1) (-1) with Some t=>(State.rip t,State.lane t 28 0,State.lane t 28 7)
  | None=>(0,0,0) end)=(8192+PowerCall.decoder+136,DecoderFrame.constant 0,DecoderFrame.constant 0) /\
 reload_at (8192+PowerCall.decoder+135) (-1)=None /\
 reload_at (-1) (8192+DecoderFrame.at_literal 0+7)=None.
Proof. repeat split;vm_compute;reflexivity. Qed.
