(* The two production symbols before the cofactored kernel. Derive both
   exceptional constants from the y coordinate certified by PointAdmission. *)
From Coq Require Import List ZArith.
From Curve25519 Require Import Field.
From Curve25519.group Require Import PointAdmission.
From Machine.core Require Import Bits State Instr Encode.
From Machine.core.theory Require LocatedBlock.
From Ed25519Simd.VerifyBatch Require StrictBytes PointBytes ZipBytes.
Import ListNotations. Local Open Scope Z_scope.

Local Definition fixed (i:instr) := fun _:Z => i.
Local Definition branch cc dest pc :=
 let rel := dest-pc-2 in
 if fits_signed 8 rel then JCC cc true rel else JCC cc false (dest-pc-6).
Local Definition jump dest pc :=
 let rel := dest-pc-2 in
 if fits_signed 8 rel then JMP true rel else JMP false (dest-pc-5).
Local Definition assembled := LocatedBlock.assemble_at (fun pc op=>valid (op pc)) (fun pc op=>encode (op pc)).
Local Definition at_word r off := Mem r None (if off =? 0 then NoDisp else Disp8 off).
Local Definition load64 dst base off := fixed (MOVrm W64 dst (at_word base off)).
Local Definition cmp_word off imm := fixed (ALUmi Cmp W64 (at_word RDI off) imm Imm8).
Local Definition cmp_reg a b := fixed (ALUrr Cmp W64 a b).
Local Definition limb n i := (n / 2^(64*i)) mod 2^64.
(* Branch targets are byte offsets within the linked point symbol. *)
Local Definition yes := 45.
Local Definition low := 51.
Local Definition no := 73.
Local Definition high := 76.
Local Definition first_order8 := 104.
Local Definition second_order8 := 159.
Local Definition order8_words n := [
 fixed (MOVri64 RAX (limb n 0));fixed (ALUrm Cmp W64 RAX (at_word RDI 0));branch CondNE yes;
 fixed (MOVri64 RAX (limb n 2));fixed (ALUrm Cmp W64 RAX (at_word RDI 16));branch CondNE yes;
 load64 RAX RDI 24;fixed (SHL1 W64 RAX);fixed (MOVri64 RDX (2*limb n 3));
 cmp_reg RAX RDX;branch CondE no;jump yes].
Local Definition point_code := [
 load64 RDX RDI 8;fixed (TESTrr W64 RDX RDX);branch CondE low;
 fixed (ALUri Cmp W64 RDX (-1) Imm8);branch CondE high;
 fixed (MOVri64 RAX (limb order8_y 1));cmp_reg RDX RAX;branch CondE first_order8;
 fixed (MOVri64 RAX (limb (prime-order8_y) 1));cmp_reg RDX RAX;branch CondE second_order8;
 fixed (MOVri32 RAX 1);fixed RET;
 cmp_word 0 1;branch CondA yes;cmp_word 16 0;branch CondNE yes;
 load64 RAX RDI 24;fixed (SHL1 W64 RAX);branch CondNE yes;
 fixed (ALUrr Xor W32 RAX RAX);fixed RET;
 cmp_word 0 (-20);branch CondB yes;cmp_word 16 (-1);branch CondNE yes;
 load64 RAX RDI 24;fixed (SHL1 W64 RAX);fixed (ALUri Cmp W64 RAX (-2) Imm8);
 branch CondE no;jump yes] ++ order8_words order8_y ++ order8_words (prime-order8_y).

Local Definition entry_code :=
 let start:=StrictBytes.address in
 let row:=start+17 in let reject:=start+42 in let next:=start+53 in
 let handoff:=start+68 in let sentinel:=start+73 in
 let classifier:=fun pc=>CALL (PointBytes.address-pc-5) in
 [fixed (TESTrr W64 RSI RSI);branch CondE handoff;fixed (PUSH RDI);fixed (PUSH RDX);
  fixed (ALUri Sub W64 RSP 8 Imm8);fixed (MOVrr W64 R10 RDI);fixed (MOVrr W64 R11 RSI);
  load64 RDI R10 0;classifier;fixed (TESTrr W32 RAX RAX);branch CondE reject;
  load64 RDI R10 8;classifier;fixed (TESTrr W32 RAX RAX);branch CondNE next;
  (fun pc=>LEA RAX (RipRel (sentinel-pc-7)));fixed (MOVmr W64 (at_word R10 8) RAX);
  fixed (ALUri Add W64 R10 40 Imm8);fixed (DEC W64 R11);branch CondNE row;
  fixed (ALUri Add W64 RSP 8 Imm8);fixed (POP RDX);fixed (POP RDI);
  (fun pc=>JMP false (ZipBytes.address-pc-5))].

Definition linked :=
 assembled 0 point_code = Some PointBytes.symbol_bytes /\
 option_map (fun code=>code++repeat 255 64) (assembled StrictBytes.address entry_code)
   = Some StrictBytes.symbol_bytes.

Theorem checked : linked.
Proof. vm_compute;split;reflexivity. Qed.
