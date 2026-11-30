From ProofArithmetic Require Import Interval.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.assembly.Instructions.
From Curve25519 Require Import Field Radix51 DeferredCarry.
From Ed25519Simd Require Import Wide51.
From Curve25519 Require Import FieldPolynomial.
From Ed25519Simd Require Import FieldSymbolic.
From Ed25519Simd Require Export FieldKernel.
From Ed25519Simd.CachedAdd Require Import Program.
Import ListNotations. Open Scope Z_scope.
Inductive kernel := PrepareAB | PrepareFG | PrepareEH | Independent | Pair | Single | CarryY.
Definition kernel_id k := match k with PrepareAB=>0%nat | PrepareFG=>2%nat | PrepareEH=>3%nat |
 Independent=>10%nat | Pair=>11%nat | Single=>12%nat | CarryY=>9%nat end.
Definition code k := fragment_code add_cached_program (kernel_id k).
Definition bias := subtraction_bias.
Definition input_bound k i :=
 if Nat.ltb i 10 then
   match k with
   | PrepareFG => folded_column_bound
   | PrepareAB | PrepareEH => 2^64-1
   | CarryY => if Nat.ltb i 5 then folded_column_bound else 2^64-1
   | Single => if Nat.ltb i 5 then split-1 else 2^64-1
   | Independent | Pair => split-1
   end
 else 2^64-1.
Definition needs_bias k := match k with PrepareAB | PrepareFG | PrepareEH=>true | _=>false end.
Definition initial k := FieldKernel.input_register (input_bound k) (needs_bias k) bias.
Definition right_bound k := match k with PrepareAB | PrepareEH=>folded_column_bound | _=>split-1 end.
Definition loads k := FieldKernel.aligned_values (right_bound k).
Definition hints (k:kernel) : list interval := [].
Definition target k start :=
 match k with
 | PrepareAB=>if Nat.eqb start 0 then minus(packE memvar 5)(packE memvar 0)
               else Plus(packE memvar 5)(packE memvar 0)
 | PrepareFG=>if Nat.eqb start 0 then minus(packE regvar 0)(packE regvar 5)
               else Plus(packE regvar 0)(packE regvar 5)
 | PrepareEH=>if Nat.eqb start 0 then minus(packE memvar 5)(packE memvar 0)
               else Plus(packE memvar 5)(packE memvar 0)
 | Independent=>let src:=if Nat.eqb start 0 then 5%nat else 0%nat in
    Times(packE regvar src)(packE memvar src)
 | CarryY=>packE regvar 0
 | Pair | Single=>Times(packE regvar start)(packE memvar 0) end.
Definition output_starts k := match k with
 | PrepareFG | PrepareEH=>[0%nat;10%nat] | Single | CarryY=>[0%nat] | _=>[0%nat;5%nat] end.
Definition bound k i := match k with
 | PrepareAB | PrepareFG | PrepareEH=>split-1
 | Independent | Single=>folded_column_bound | _=>output_bound i end.
Definition check_kernel k := FieldKernel.check_kernel
 (code k) (initial k) (hints k) (loads k) (output_starts k) (bound k) (target k).

Theorem PrepareAB_checked : check_kernel PrepareAB=true.
Proof. vm_compute;reflexivity. Qed.
Theorem PrepareFG_checked : check_kernel PrepareFG=true.
Proof. vm_compute;reflexivity. Qed.
Theorem PrepareEH_checked : check_kernel PrepareEH=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Independent_checked : check_kernel Independent=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Pair_checked : check_kernel Pair=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Single_checked : check_kernel Single=true.
Proof. vm_compute;reflexivity. Qed.
Theorem CarryY_checked : check_kernel CarryY=true.
Proof. vm_compute;reflexivity. Qed.
