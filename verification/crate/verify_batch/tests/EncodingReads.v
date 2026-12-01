(* One window with two distinct encodings; padded lanes reuse the second.
   Rerun the linked scalar-return-to-decoder path with one byte withheld. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Bits State Access.
From Machine.core.theory Require Permissions ImageMemory.
From Ed25519Simd.VerifyBatch Require DecoderInputAccess DecoderSquareAccess DecoderSetupAccess DecoderFrame EncodingAccess PrepareCopies.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.Decode Require DecoderBytes HelperBytes PowAddress.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Local Definition slide:=2^30.
Local Definition pointers:=8192.
Local Definition destination:=16384.
Local Definition top:=32768.
Local Definition ptr j (sig:bool):=65536+(if sig then 2048 else 0)+128*Z.of_nat (Nat.min j 1).
Local Definition initial_bytes x :=
 if Permissions.within pointers 128 x then
   let k:=x-pointers in Bits.byte_of (ptr (Z.to_nat(k mod 64/8)) (64<=?k)) (k mod 8)
 else x mod 251.
Inductive checkpoint:=DecoderEntry|Transposed|Squared|PowerEntry.
Local Definition square_sp:=DecoderFrame.top (top-8)-8.
Local Definition execute checkpoint deny_fetch deny_read deny_write :=
 let origin:=slide+PrepareCopies.common in
 let st:=State.State (origin+65)
   (fun r=>match r with State.RAX=>1 | State.RBX=>destination | State.R15=>pointers | State.RSP=>top | _=>0 end)
   (fun _ _=>0) (fun _ _=>false) None None
   (ImageMemory.contents [(origin,CommonBytes.symbol_bytes);(slide+DecoderBytes.address,DecoderBytes.symbol_bytes);
     (slide+HelperBytes.address,HelperBytes.symbol_bytes)] initial_bytes) in
 let p:=EncodingAccess.permissions slide pointers ptr in
 let input:=Permissions.join p (Permissions.join (DecoderInputAccess.entry slide) (DecoderInputAccess.encoding slide destination)) in
 let p:=match checkpoint with DecoderEntry=>p | Transposed=>input
   | Squared=>Permissions.join input (DecoderSquareAccess.permissions slide (destination+1024) square_sp)
   | PowerEntry=>Permissions.union (p::DecoderSetupAccess.pair_phases slide destination (destination+256)
       (destination+1024) (destination+2304) square_sp) end in
 let point_store:=match checkpoint with PowerEntry=>Permissions.within (destination+1024) 2560
   | _=>Permissions.within (destination+1344) 320 end in
 let guard:=G.Permissions (fun x=>G.executable p x && negb(x=?deny_fetch))
     (fun x=>G.readable p x && negb(x=?deny_read)) in
 option_map (fun t=>(State.rip t,State.byte t (destination+255),State.byte t (destination+511)))
   (G.run guard (State.Policy (fun x=>(Permissions.within destination 512 x || point_store x || Permissions.within (top-1024) 1024 x)
     && negb(x=?deny_write))) (match checkpoint with DecoderEntry=>88 | Transposed=>119 | Squared=>119+DecoderSquareAccess.ticks
       | PowerEntry=>88+DecoderSetupAccess.pair_ticks+5 end)%nat st).
Local Definition copy:=execute DecoderEntry.

Example padded_encoding_bytes :
 copy (-1) (ptr 1 true+32) (-1)=
 Some (slide+DecoderBytes.address,initial_bytes (ptr 1 false+31),initial_bytes (ptr 1 true+31)).
Proof. vm_compute;reflexivity. Qed.

Example required_encoding_bytes :
 copy (-1) (pointers+127) (-1)=None /\ copy (-1) (ptr 0 false+31) (-1)=None /\
 copy (-1) (ptr 1 true+31) (-1)=None /\ copy (slide+PrepareCopies.common+141) (-1) (-1)=None /\
 copy (-1) (-1) (destination+511)=None.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example from_scalar_through_first_transpose :
 execute Transposed (-1) (destination+256) (-1)=Some (slide+DecoderBytes.address+355,
   initial_bytes (ptr 1 false+31),initial_bytes (ptr 1 true+31)) /\
 execute Transposed (-1) (DecoderInputAccess.field slide+31) (-1)=None /\
 execute Transposed (-1) (destination+255) (-1)=None /\
 execute Transposed (-1) (DecoderInputAccess.indices slide+127) (-1)=None /\
 execute Transposed (slide+DecoderBytes.address+354) (-1) (-1)=None.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example first_square_reads :
 execute Squared (-1) (destination+1664) (-1)=Some (slide+DecoderBytes.address+509,
   initial_bytes (ptr 1 false+31),initial_bytes (ptr 1 true+31)) /\
 execute Squared (-1) (destination+1663) (-1)=None /\
 execute Squared (-1) (square_sp-17) (-1)=None /\
 execute Squared (-1) (square_sp-1) (-1)=None /\
 execute Squared (slide+HelperBytes.address+0xcb0) (-1) (-1)=None.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example both_setups_enter_power :
 execute PowerEntry (-1) (destination+512) (-1)=Some (slide+PowAddress.address,
   initial_bytes (ptr 1 false+31),initial_bytes (ptr 1 true+31)).
Proof. vm_compute;reflexivity. Qed.

Example required_second_setup_bytes :
 execute PowerEntry (-1) (destination+511) (-1)=None /\
 execute PowerEntry (-1) (destination+2304+319) (-1)=None /\
 execute PowerEntry (-1) (destination+2304+959) (-1)=None /\
 execute PowerEntry (-1) (slide+HelperBytes.address+0xe18+7) (-1)=None /\
 execute PowerEntry (-1) (slide+DecoderBytes.address+0xb80+7) (-1)=None /\
 execute PowerEntry (-1) (square_sp+7) (-1)=None /\
 execute PowerEntry (slide+DecoderBytes.address+125) (-1) (-1)=None.
Proof. vm_compute;repeat split;reflexivity. Qed.
