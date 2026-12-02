From Coq Require Import List ZArith Bool Strings.String.
From Machine.core Require Instr State Encode.
From Machine Require Import core.theory.SymbolicMasks sym.masks.MaskTrace core.theory.SymbolicRows tests.model.Oracle.
From Machine Require sym.assembly.Instructions.
Import ListNotations. Local Open Scope Z_scope.

Definition threshold := 2^63.
Definition union := Instr.KBIN Instr.KOR 6 5 5.
Definition prefix := Encode.encode (Instr.KMOVQkr 5 State.RSI) ++ Encode.encode union ++
 Encode.encode (Instr.VPMOVM2B 5 6) ++
 Encode.encode (Instr.VMOVstore false (Instr.Mem State.RDI None (Instr.Disp8 1)) 0 5) ++ Encode.encode (Instructions.Load 0 7 0).
Definition ops target := [Compare BelowU 1 0 0 (Rip target); Union 3 1 1;
 Compare EqualQ 2 0 0 (Rip target); Union 1 1 2;
 Compare EqualQ 2 1 0 (Reg 0); Compare AtLeastU 4 0 0 (Rip target); MoveImm false 1; Splat 1;
 SymbolicMasks.Add 0 3 0 1; Blend 4 2 1 0; Compare AtLeastU 2 4 0 (Rip target)].
Definition suffix := Encode.encode (Store 0 4) ++ MaskTrace.encoding (KmovEax 2) ++ [0xc3].
Definition listing t := link (Z.of_nat (List.length prefix)) (ops t).
Definition middle t := match SymbolicMasks.assemble (listing t) with Some bs=>bs | None=>[] end.
Definition target := Z.of_nat (List.length (prefix++middle 0++suffix)).
Definition bytes := prefix++middle target++suffix++[0;0;0;0;0;0;0;128].
Definition sample seed j := if Z.testbit seed (Z.of_nat j) then threshold else
 if Z.testbit seed (8+Z.of_nat j) then threshold-1 else 2^64-1.
Definition result seed j := SymbolicMasks.run j (fun _=>threshold) (Z.of_nat (List.length prefix)) (listing target)
 (Lane (fun _=>sample seed j) (fun _=>true) 0).
Definition union_bit seed j :=
 let initial:=Lane (fun _=>0) (fun k=>(k=?5)%nat && Z.testbit seed (Z.of_nat j)) 0 in
 mask (SymbolicMasks.step j (fun _=>0) 0 initial union) 6%nat.
Definition observe seed := [seed;mask_word 16 (fun j=>Z.b2z(mask (result seed j) 2%nat));mask_word 64 (fun j=>Z.b2z(union_bit seed j))]++
 map (fun j=>SymbolicMasks.zmm (result seed j) 4%nat) (seq 0 8).
Definition seeds := [0;255;0xff00;0x55aa;0x2d93;0x8000000000018003;0xffffffffffffffff].
Definition report inputs := String.concat "|"%string (numbers bytes::map (fun seed=>numbers(observe seed)) inputs).
