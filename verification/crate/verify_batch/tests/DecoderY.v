From Coq Require Import List ZArith Bool.
From Machine.core Require State Step Access.
From Machine.core.theory Require ImageMemory.
From Curve25519 Require Import Field Radix51.
From Ed25519Simd.Decode Require DecoderBytes.
Import ListNotations. Local Open Scope Z_scope.

(* Lane zero encodes 2. All other lanes encode p+1 and set the sign bit.
   Start immediately after the word transpose, with all mask bits dirty. *)
Definition code_end:=DecoderBytes.address+Z.of_nat(length DecoderBytes.symbol_bytes).
Definition scratch:=64*(code_end/64+2).
Definition key j:=if Nat.eqb j 0 then 2 else 2^255+prime+1.
Definition source j (r:nat):=match r with
 | 29%nat=>2^51-1 | 0%nat=>key j mod 2^64 | 4%nat=>key j/2^64 mod 2^64
 | 2%nat=>key j/2^128 mod 2^64 | 6%nat=>key j/2^192 mod 2^64 | _=>0 end.
Definition initial:=State.State (DecoderBytes.address+355) (fun r=>if State.gpr_eqb r State.RDI then scratch+1024 else scratch)
 (fun r j=>source j r) (fun _ _=>true) None None
 (ImageMemory.contents [(DecoderBytes.address,DecoderBytes.symbol_bytes)] (fun _=>0)).
Definition y s j:=fun i=>State.load 8 s (scratch+1024+320+64*Z.of_nat i+8*Z.of_nat j).
Definition trial:=match Step.run (State.Policy (fun _=>true)) 22 initial with
 | None=>false
 | Some s=>((State.rip s =? DecoderBytes.address+497) && (State.reg s State.RAX =? 254) &&
   forallb (fun j=>Radix51.limbs (y s j) =? key j mod 2^255) (seq 0 8))%bool end.
Example signs_and_noncanonical_y : trial=true.
Proof. vm_compute;reflexivity. Qed.

From Ed25519Simd.Decode Require HelperBytes FieldLiterals.
From Ed25519Simd.VerifyBatch Require DecoderInputAccess.

(* The first decoder instruction after pow2 returns is a RIP-relative
   broadcast. Its eight bytes belong to the relocated field helper, inside
   the 32 bytes the resumed decoder may read. *)
Local Definition reload_at denied_fetch denied_read :=
 let slide:=8192 in let base:=slide+DecoderBytes.address in
 let s:=State.State (base+126) (fun _=>0) (fun _ _=>77) (fun _ _=>false) None None
   (ImageMemory.contents [(base,DecoderBytes.symbol_bytes);
     (slide+HelperBytes.address,HelperBytes.symbol_bytes)] (fun _=>0)) in
 let p:=DecoderInputAccess.entry slide in
 Access.step (Access.Permissions (fun x=>Access.executable p x && negb(x=?denied_fetch))
   (fun x=>Access.readable p x && negb(x=?denied_read))) (State.Policy (fun _=>false)) s.

Example power_return_literal :
 (match reload_at (-1) (-1) with Some t=>(State.rip t,State.lane t 28 0,State.lane t 28 7)
  | None=>(0,0,0) end)=(8192+DecoderBytes.address+136,FieldLiterals.constant 0,FieldLiterals.constant 0) /\
 reload_at (8192+DecoderBytes.address+135) (-1)=None /\
 reload_at (-1) (8192+HelperBytes.address+0xde0+7)=None.
Proof. repeat split;vm_compute;reflexivity. Qed.
