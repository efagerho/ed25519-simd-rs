(* Follow the physical decoder continuation on eight distinct power and
   uv values. An inaccessible last byte must stop the run before comparison. *)
From Coq Require Import List ZArith Bool FSets.FMapPositive.
From Machine.core Require Bits State Access.
From Machine.core.theory Require Permissions.
From Curve25519 Require Field Radix51.
From Ed25519Simd.Decode Require DecoderBytes HelperBytes.
From Ed25519Simd.VerifyBatch Require DecoderInputAccess DecoderRootAccess RejectedBatch.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Local Definition slide:=2^30.
Local Definition power:=32768.
Local Definition point:=16384.
Local Definition uv:=point+960.
Local Definition sp:=power-8.
Local Definition word row seed x:=Bits.byte_of (seed+(x-row)/8) ((x-row) mod 8).
Local Definition data x:=if Permissions.within power 64 x then word power 1 x
 else if Permissions.within uv 64 x then word uv 3 x else 0.
Local Definition install base bytes:=RejectedBatch.install (Z.to_pos (slide+base)) bytes.
Local Definition image:=install DecoderBytes.address DecoderBytes.symbol_bytes
 (install HelperBytes.address HelperBytes.symbol_bytes (PositiveMap.empty Z)).
Local Definition memory x:=match PositiveMap.find (Z.to_pos x) image with Some b=>b | None=>data x end.
Local Definition result denied_fetch denied_read denied_write:=
 let o:=slide+DecoderBytes.address in
 let start:=State.State (o+126)
   (fun r=>match r with State.RBX=>point | State.RSP=>power | _=>0 end)
   (fun _ _=>0) (fun _ _=>false) None None
   memory in
 let p:=Permissions.join (DecoderInputAccess.entry slide) (DecoderRootAccess.permissions slide power uv sp) in
 let guard:=G.Permissions (fun x=>G.executable p x && negb(x=?denied_fetch)) (fun x=>G.readable p x && negb(x=?denied_read)) in
 option_map (fun s=>(State.rip s,map (fun j=>Radix51.limbs (fun i=>State.lane s i j) mod Field.prime) (seq 0 8)))
   (G.run guard (State.Policy (fun x=>Permissions.within (sp-24) 32 x && negb(x=?denied_write)))
     (9+DecoderRootAccess.test_ticks) start).

Example all_root_products :
 result (-1) (power+320) (-1)=Some (slide+DecoderBytes.address+952,[3;16;45;96;175;288;441;640]).
Proof. vm_compute;reflexivity. Qed.

Example required_root_bytes :
 result (-1) (DecoderInputAccess.field slide+31) (-1)=None /\ result (-1) (power+319) (-1)=None /\
 result (-1) (uv+319) (-1)=None /\ result (-1) (sp-17) (-1)=None /\
 result (slide+DecoderBytes.address+951) (-1) (-1)=None /\ result (-1) (-1) (sp+7)=None.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* Four cases in each half of the vector: q=+1, q=-1, u=0, and an
   invalid root. Start with dirty masks and forbid all stores. *)
Local Definition digit n i:=n/2^(51*Z.of_nat i) mod 2^51.
Local Definition numerator x:=
 let offset:=x-point in let j:=offset mod 64/8 in
 Bits.byte_of (digit (if j mod 4=?2 then Field.prime else 3) (Z.to_nat(offset/64))) (offset mod 8).
Local Definition root_digit r j:=match r with
 | 29%nat=>2^51-1 | _=>digit (match (j mod 4)%nat with
   | 0%nat=>Field.prime+1 | 1%nat=>Field.prime-1 | _=>12 end) r end.
Local Definition decision denied_fetch denied_read:=
 let base:=slide+DecoderBytes.address in
 let start:=State.State (base+952) (fun r=>match r with State.RDI=>point | _=>0 end) root_digit
   (fun _ _=>true) None None (fun x=>if Permissions.within point 320 x then numerator x else memory x) in
 let p:=DecoderRootAccess.comparisons slide point in
 let guard:=G.Permissions (fun x=>G.executable p x && negb(x=?denied_fetch)) (fun x=>G.readable p x && negb(x=?denied_read)) in
 option_map (fun s=>(State.rip s,State.reg s State.R10,map (State.kbit s 4) (seq 0 8)))
   (G.run guard (State.Policy (fun _=>false)) 19 start).

Example masks_from_root_test :
 decision (-1) (point+320)=Some (slide+DecoderBytes.address+1076,119,[false;true;false;false;false;true;false;false]) /\
 decision (-1) (point+319)=None /\ decision (-1) (slide+DecoderBytes.address+0xb98+7)=None /\
 decision (slide+DecoderBytes.address+1075) (-1)=None.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* At root selection the raw candidate X=1 is in the saved row and the
   corrected candidate is in registers. Exercise both with both signs. *)
From Ed25519Simd.Decode Require FieldLiterals.
From Ed25519Simd.VerifyBatch Require DecoderCoordinateAccess.
Local Definition coordinate_registers r:=match r with
 | State.RDI=>point | State.RSI=>power | State.RSP=>sp | State.R9=>204 | State.R10=>119 | _=>0 end.
Local Definition coordinate_memory x:=
 if Permissions.within power 320 x then Bits.byte_of (if x<?power+64 then 1 else 0) ((x-power) mod 8)
 else if Permissions.within (point+320) 320 x then
   Bits.byte_of (if x<?point+384 then 3+(x-point-320)/8 else 0) ((x-point) mod 8)
 else if Permissions.within (point+960) 64 x then Bits.byte_of 1 ((x-point) mod 8)
 else if Permissions.within sp 8 x then Bits.byte_of 4095 (x-sp) else memory x.
Local Definition coordinate_start off:=State.State (slide+DecoderBytes.address+off) coordinate_registers
 (fun r _=>if (r <? 28)%nat then digit Field.sqrt_m1 r else FieldLiterals.constant (r-28))
 (fun r j=>(r=?4)%nat && Nat.odd j) None None coordinate_memory.
Local Definition coordinate_run off ticks fetch read store:=
 let p:=DecoderCoordinateAccess.permissions slide point power sp in
 G.run (G.Permissions (fun x=>G.executable p x && negb(x=?fetch)) (fun x=>G.readable p x && negb(x=?read)))
  (State.Policy (fun x=>(Permissions.within point 1280 x || Permissions.within (sp-24) 24 x) && negb(x=?store))) ticks (coordinate_start off).
Local Definition coordinate_at s row j:=Radix51.limbs (fun i=>State.load 8 s (point+row+64*Z.of_nat i+8*Z.of_nat j)) mod Field.prime.
Local Definition expected_x j:=
 let x:=if Nat.odd j then Field.sqrt_m1 else 1 in
 if Bool.eqb (Z.odd x) (Z.testbit 204 (Z.of_nat j)) then x else Field.prime-x.

Example selected_coordinates :
 option_map (fun s=>(State.rip s,State.reg s State.R8,State.reg s State.R10,map (coordinate_at s 0) (seq 0 8)))
 (coordinate_run 1124 33 (-1) (-1) (-1))=
 Some (slide+DecoderBytes.address+1340,point+320,119,map expected_x (seq 0 8)).
Proof. vm_compute;reflexivity. Qed.

Example coordinate_return :
 option_map (fun s=>(State.rip s,State.reg s State.RSP,State.reg s State.RAX,map (coordinate_at s 640) (seq 0 8)))
 (coordinate_run 1345 14 (-1) (-1) (-1))=Some(4095,sp+8,119,repeat 1 8).
Proof. vm_compute;reflexivity. Qed.

Example required_coordinate_bytes :
 coordinate_run 1076 7 (-1) (power+319) (-1)=None /\
 coordinate_run 1119 6 (-1) (slide+HelperBytes.address+0xe20+39) (-1)=None /\
 coordinate_run 1124 6 (-1) (point+960+319-8) (-1)=None /\
 coordinate_run 1345 14 (-1) (sp+7) (-1)=None /\
 coordinate_run 1345 14 (slide+DecoderBytes.address+1434) (-1) (-1)=None /\
 coordinate_run 1345 14 (-1) (-1) (point+1279)=None.
Proof. vm_compute;repeat split;reflexivity. Qed.
