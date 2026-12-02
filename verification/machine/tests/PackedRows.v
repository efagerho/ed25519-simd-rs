From Coq Require Import List ZArith.
From Machine Require Import core.theory.SymbolicRows.
Import ListNotations. Local Open Scope Z_scope.

Definition code := [Imm false 0; Broadcast false 0; AddRow 1 0 0; AddRow 17 0 1;
 Imm false 0x1f8; Broadcast true 3; Sub 4 1 3; And 5 17 3;
 Unpack false 18 4 5; Unpack true 19 4 5; Shuffle 2 18 19 0x1b;
 Store 2 2; AddRow 20 17 2; ShiftQ true 6 20 5; ShiftQ false 7 6 3;
 AddQ 8 20 7; Store 3 8; Upper; Store 4 2; Store 5 20].
Definition seeds := [0;1;127;128;255].
Example operands_checked : forallb (checked false 6) code=true. Proof. reflexivity. Qed.
