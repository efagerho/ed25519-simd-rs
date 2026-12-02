From Coq Require Import List ZArith Lia Bool.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Program.
From Machine.core.theory Require Permissions.
From Ed25519Simd.Zip215 Require Import ScatterCore.
Import ListNotations. Local Open Scope Z_scope.
Module G := Machine.core.Access.

(* Reverse the actual JAE to JB. The record's only index is the output
   length, so the mutant stores just beyond the one-byte output at 100. Under
   a policy allowing only that byte the run stops at the store, before RET. *)
Local Definition mutant := firstn 26 code ++ [0x72] ++ skipn 27 code.
Local Definition origin := 4096.
Local Definition entry := State origin
 (fun g=>match g with RSI=>100 | RDX=>1 | RSP=>200 | _=>0 end) (fun _ _=>0) (fun _ _=>false) None None
 (fun a=>if (origin<=?a) && (a<?origin+58) then nth (Z.to_nat (a-origin)) mutant 0
         else if (a=?72)||(a=?8) then 1 else 0).
Local Definition perm := G.Permissions (Permissions.within origin 58) (fun _=>true).
Local Definition pol := Policy (fun x=>x=?100).

Local Lemma stack_kept n : (n<=11)%nat -> option_map (fun t=>reg t RSP) (G.run perm pol n entry)=Some 200.
Proof. intro N;do 12 (destruct n as [|n];[vm_compute;reflexivity|]);lia. Qed.
Local Lemma stops : G.run perm pol 12 entry=None.
Proof. vm_compute;reflexivity. Qed.

Example reversed_guard : ~returns mutant.
Proof.
 intro Safe.
 assert (Len:length mutant=58%nat) by reflexivity.
 destruct (Safe perm pol origin entry) as (n & t & Run & SP & _).
 - intros i I;rewrite Len in I;unfold byte,entry;cbn [mem].
   replace (origin<=?origin+Z.of_nat i) with true by (symmetry;apply Z.leb_le;lia).
   replace (origin+Z.of_nat i<?origin+58) with true by (symmetry;apply Z.ltb_lt;lia).
   replace (origin+Z.of_nat i-origin) with (Z.of_nat i) by ring;rewrite Nat2Z.id.
   apply Z.mod_small;do 58 (destruct i as [|i];[vm_compute;split;[intro H;discriminate H|reflexivity]|]);lia.
 - rewrite Len;unfold origin;lia.
 - reflexivity.
 - intros j J;rewrite Len in J;split;[cbn [pol writable];apply Z.eqb_neq;unfold origin;lia|].
   cbn [perm G.executable];apply Permissions.within_spec;unfold origin;lia.
 - vm_compute;intro H;discriminate H.
 - vm_compute;intro H;discriminate H.
 - vm_compute;intro H;discriminate H.
 - intros;reflexivity.
 - intros;reflexivity.
 - intros x X;cbn [pol writable];apply Z.eqb_eq;change (100<=x<100+1) in X;lia.
 - destruct (Nat.le_gt_cases n 11) as [Short|Long].
   + pose proof (stack_kept n Short) as K;rewrite Run in K;injection K as K.
     rewrite K in SP;vm_compute in SP;discriminate.
   + replace n with (12+(n-12))%nat in Run by lia.
     destruct (Permissions.run_prefix _ _ _ _ _ _ Run) as (u & First & _);rewrite stops in First;discriminate.
Qed.
