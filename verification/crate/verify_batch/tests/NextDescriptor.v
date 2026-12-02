(* Execute the damaged ADD in the linked first staging block. In a nine-row
   batch the next RBX names row seven, whose index has already been used. *)
From Coq Require Import List ZArith.
From Machine.core Require State Step.
From Ed25519Simd.VerifyBatch Require Import Image ZipBytes.
Local Open Scope Z_scope.

Definition code:=65536.
Definition rows:=4096.
Definition image x:=
 if ((code<=?x)&&(x<?code+Z.of_nat(length symbol_bytes)))%bool then nth (Z.to_nat(x-code)) symbol_bytes 0
 else if ((rows<=?x)&&(x<?rows+360)&&((x-rows) mod 40=?32))%bool then ((x-rows)/40+1) mod 9 else 0.
Definition before_add:=State.State (code+offset PrepareArgs-7)
 (fun r=>match r with State.RBX=>rows | _=>0 end) (fun _ _=>0) (fun _ _=>true) None None image.

Example repeats_row_seven:
 match Step.run State.open 1 before_add with
 | Some s=>((State.reg s State.RBX=?rows+7*40)&&(State.load 8 s (State.reg s State.RBX+32)=?8)&&
   (State.load 8 before_add (rows+8*40+32)=?0))%bool
 | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
