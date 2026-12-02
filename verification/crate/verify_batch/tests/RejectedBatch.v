(* Exercise the complete single-row return, including the repeated tail row.
   The caller supplies a noncanonical S and an output byte initially set to 1. *)
From Coq Require Import List ZArith Bool Lia FSets.FMapPositive.
From Machine.core Require Bits State.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.SignatureScalar Require ObjectBytes OrderBytes.
From Ed25519Simd.Zip215 Require ScatterBytes.
From Ed25519Simd.VerifyBatch Require ZipBytes.
Import ListNotations. Local Open Scope Z_scope.

Definition symbols := [(ZipBytes.address,ZipBytes.symbol_bytes);
 (CommonBytes.address,CommonBytes.symbol_bytes);
 (SignatureScalar.ObjectBytes.address,SignatureScalar.ObjectBytes.symbol_bytes);
 (OrderBytes.address,OrderBytes.symbol_bytes);(Zip215.ScatterBytes.address,Zip215.ScatterBytes.symbol_bytes)].
Definition image_end := fold_left Z.max
  (map (fun '(a,bs)=>a+Z.of_nat(length bs)) symbols) 0.
Definition rows := 64*(image_end/64+2).
Definition signature := rows+128.
Definition scratch := rows+1024.
Definition output := rows+28000.
Definition stack := rows+60008.
Definition ret := 12345.
Definition inputs x :=
 if (rows<=?x)&&(x<?rows+40) then Bits.byte_of
   (nth (Z.to_nat ((x-rows)/8)) [rows+64;signature;rows+200;0;0] 0) ((x-rows) mod 8)
 else if (signature+32<=?x)&&(x<?signature+64) then 255
 else if (stack<=?x)&&(x<?stack+8) then Bits.byte_of ret (x-stack)
 else if x=?output then 1 else 0.
Fixpoint install (p:positive) bs (m:PositiveMap.t Z) := match bs with
 | []=>m | b::rest=>install (Pos.succ p) rest (PositiveMap.add p b m) end.
Definition linked := fold_left (fun m '(a,bs)=>install (Z.to_pos a) bs m) symbols (PositiveMap.empty Z).
Definition image x := if rows<=?x then inputs x else
 match PositiveMap.find (Z.to_pos x) linked with Some b=>b | None=>inputs x end.
Definition registers r := match r with
 | State.RDI=>rows | State.RSI=>1 | State.RDX=>output | State.RCX=>scratch | State.RSP=>stack
 | _=>100+State.gpr_num r end.
Definition start pc := State.State pc registers (fun _ _=>0) (fun _ _=>true) None None image.

Definition in_range a n x := (a<=?x)&&(x<?a+n).
Definition private x := in_range (stack-16384) 16384 x || in_range scratch 25344 x.
Definition allowed x := private x || (x=?output).
