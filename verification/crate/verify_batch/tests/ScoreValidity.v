From Coq Require Import List ZArith Bool.
From Machine.core Require State Step.
From Ed25519Simd.VerifyBatch Require ZipBytes.
Import ListNotations. Local Open Scope Z_scope.

Definition base:=65536.
Definition tables:=4096.
Definition image x:=if (base<=?x)&&(x<?base+Z.of_nat(length ZipBytes.symbol_bytes))
 then nth (Z.to_nat(x-base)) ZipBytes.symbol_bytes 0
 else if x=?tables+64 then 1 else if x=?tables+72 then 165 else 0.
Definition initial:=State.State (base+478)
 (fun r=>match r with State.RDI=>tables | _=>2^64-1 end) (fun _ _=>0) (fun _ _=>false) None None image.

Example damaged_scorer_reads_one_lane_as_the_validity_mask :
 match Step.run State.open 1 initial with
 | Some s=>((State.rip s=?base+482) && (State.reg s State.RDX=?1) && negb (State.reg s State.RDX=?image(tables+72)))%bool
 | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
