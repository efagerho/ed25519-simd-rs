(* Replacing PUSH RBP by RET returns to the caller without computing a
   digest. Disprove the execution field alone on a valid five-argument call. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import State Instr Decode Step.
From Machine Require sym.cursors.StateView.
From Ed25519Simd.Sha512Challenge Require Full Returned CallFrame Frame Output.
From Mutations Require Import ShaImage.
Local Open Scope Z_scope.

Definition base:=2^40.
Definition args r:=match r with
 | RSP=>base+4096 | RDI=>base+8192 | RSI=>base+12288 | RDX=>base+12544
 | RCX=>base+12800 | R8=>base+12864 | _=>0 end.
Definition entry:=State pc args (fun _ _=>0) (fun _ _=>false) None None image.
Definition back:=with_pc (set_reg entry RSP (base+4104)) 0.

Lemma layout : CallFrame.placement entry pc code ro.
Proof.
 constructor.
 - vm_compute;intuition congruence.
 - vm_compute;intuition congruence.
 - vm_compute;intuition congruence.
 - vm_compute;intuition congruence.
 - intros j J;do 8 (destruct j;[vm_compute;intuition congruence|]);lia.
Qed.

Example first : step (CallFrame.policy entry) entry=Some back.
Proof.
 unfold step;assert (D:decode (window entry)=Some (1%nat,RET)) by (vm_compute;reflexivity).
 rewrite D;cbn [exec];unfold back.
 replace (load 8 entry (reg entry RSP)) with 0 by (vm_compute;reflexivity).
 reflexivity.
Qed.
Example stopped : step (CallFrame.policy entry) back=None.
Proof. vm_compute;reflexivity. Qed.

Theorem missing_digest : ~Full.native pc code ro literal.
Proof.
 intro Native;destruct (mapped entry octet) as [Text Table].
 destruct (Native 0 entry layout Text Table eq_refl) as (n & t & Run & Result).
 apply Machine.core.theory.Permissions.run_erases in Run.
 destruct n as [|[|n]].
 - injection Run as <-. pose proof (Returned.return_stack _ _ Result) as SP.
   vm_compute in SP;discriminate.
 - cbn [run] in Run;rewrite first in Run;injection Run as <-.
   pose proof (Returned.digests _ _ Result 0%nat ltac:(lia)) as Hash.
   apply (f_equal (fun bs=>nth 0 bs 0)) in Hash;vm_compute in Hash;discriminate.
 - cbn [run] in Run;rewrite first in Run;cbn [run] in Run;rewrite stopped in Run;discriminate.
Qed.
