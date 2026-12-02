From Coq Require Import List ZArith Bool.
From Machine.core Require State Step.
From Ed25519Simd.VerifyBatch Require Import ZipBytes.
Import ListNotations. Local Open Scope Z_scope.

(* Lane zero has message pointer 73 and length 2. The other lanes are
   disabled, with nonzero values left in their incoming vector registers. *)
Definition base:=65536.
Definition stack:=4096.
Definition image x:=if (base<=?x)&&(x<?base+Z.of_nat(length symbol_bytes)) then nth (Z.to_nat(x-base)) symbol_bytes 0
 else if x=?stack+640 then 73 else if x=?stack+704 then 2 else 0.
Definition initial:=State.State (base+407) (fun _=>stack) (fun _ _=>91) (fun _ j=>Nat.eqb j 0) None None image.
Example damaged_load_gives_the_pointer_as_length :
 match Step.run State.open 1 initial with
 | Some s=>((State.rip s=?base+415) && (State.lane s 0 0=?73) && negb (State.lane s 0 0=?State.load 8 initial (stack+704)) &&
   (State.lane s 0 1=?0))%bool
 | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
