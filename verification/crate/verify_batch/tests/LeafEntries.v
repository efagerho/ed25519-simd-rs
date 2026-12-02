(* The four public arithmetic contracts admit concrete x86 states loaded with
   the independently extracted ELF bytes. Check every cached-add flag pair. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Program ImageMemory.
From Ed25519Simd Require PointCore PointFrame.
From Ed25519Simd.Pow2 Require Audit ObjectBytes.
From Ed25519Simd.Double4 Require Audit ObjectBytes.
From Ed25519Simd.CachedAdd Require Audit ObjectBytes.
From Ed25519Simd.Scalar Require Audit ObjectBytes.
Import ListNotations. Local Open Scope Z_scope.

Local Definition cpu raw dx cx:=State 4096
 (fun r=>match r with RDI=>65536 | RSI=>131072 | RSP=>262152 | RDX=>dx | RCX=>cx | _=>0 end)
 (fun _ _=>0) (fun _ _=>false) None None (ImageMemory.contents [(4096,raw)] (fun _=>0)).

Local Lemma loaded raw dx cx : ImageMemory.valid_bytes raw=true ->
 Program.loaded (cpu raw dx cx) (rip (cpu raw dx cx)) raw.
Proof.
 intro Good;change (Program.loaded (cpu raw dx cx) (0+4096) raw).
 eapply (ImageMemory.mapped [(4096,raw)] 0 (fun _=>0));
 [change ((ImageMemory.valid_bytes raw && true && true)%bool=true);now rewrite Good
 |reflexivity|now left].
Qed.

Local Ltac place := vm_compute;intuition discriminate.

Example pow2 : let raw:=Pow2.ObjectBytes.symbol_bytes in let s:=cpu raw 196608 0 in
 Program.loaded s (rip s) raw /\ Pow2Memory.valid_placement (Pow2.Audit.placement s) (Z.of_nat(length raw)).
Proof. split;[apply loaded;vm_compute;reflexivity|place]. Qed.

Example double4 : let raw:=Double4.ObjectBytes.symbol_bytes in let s:=cpu raw 0 0 in
 Program.loaded s (rip s) raw /\ PointFrame.point_placement (PointCore.location s 0) (Z.of_nat(length raw)) (PointCore.pad s).
Proof. split;[apply loaded;vm_compute;reflexivity|place]. Qed.

Example cached_add full affine : let raw:=CachedAdd.ObjectBytes.symbol_bytes in
 let s:=cpu raw (CachedAddABI.flag_word full) (CachedAddABI.flag_word affine) in
 Program.loaded s (rip s) raw /\
 CachedAddMemory.valid_placement affine (PointCore.location s (reg s RSI)) (Z.of_nat(length raw)) (PointCore.pad s) /\
 reg s RDX=CachedAddABI.flag_word full /\ reg s RCX=CachedAddABI.flag_word affine.
Proof. destruct full,affine; (split;[apply loaded;vm_compute;reflexivity|place]). Qed.

Example scalar : let raw:=Scalar.ObjectBytes.symbol_bytes in let s:=cpu raw 0 0 in
 Program.loaded s (rip s) raw /\ ScalarMemory.valid_placement (Scalar.Audit.layout s) (Z.of_nat(length raw)).
Proof. split;[apply loaded;vm_compute;reflexivity|place]. Qed.
