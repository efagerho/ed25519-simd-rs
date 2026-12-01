(* The Rust entrypoint's verdict on the original descriptor and signature
   bytes, including strict point admission, the cofactored kernel and RET. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import State Bits.
From Machine.core Require Step.
From Machine.core.theory Require Import Basics Images.
From Machine.core.theory Require Policy Permissions BlockWalk Memory SysV.
From Machine Require sym.cursors.StateView.
From Ed25519 Require Simd0376.
From Ed25519Simd.VerifyBatch Require Import Policy Scatter Return Audit.
From Ed25519Simd.VerifyBatch Require Admission AdmissionEmpty AdmissionLoop AdmissionCall AdmissionFrame
 AdmissionAccess AdmissionKernel AdmissionHandoff AdmissionInputs StrictBytes ZipBytes.
Import ListNotations. Local Open Scope Z_scope.

From Ed25519Simd.VerifyBatch Require Import EntryContract.

Theorem assembled_verify_batch_correct : contract StrictBytes.address.
Proof.
 intros bias s PC [Im Kernel Rows];set (e:=StateView.cpu s).
 assert (Limit:0<=AdmissionLoop.total s<2^64) by apply w64_range.
 assert (End:0<=reg s RSP+8<2^64) by exact (caller_sp _ _ _ _ _ Kernel).
 destruct (Z.eq_dec (AdmissionLoop.total s) 0) as [Zero|Nonempty].
 - assert (Maps:images_ok bias AdmissionEmpty.images s).
   { intros a bs [E|[E|[]]];injection E as <- <-.
     - apply Im;now left.
     - split;[exact (entry_text _ _ _ _ _ Kernel)|exact (entry_range _ _ _ _ _ Kernel)]. }
   destruct (AdmissionEmpty.returns bias s Maps PC Zero ltac:(lia))
    as (n & u & Run & Ip & Sp & Ax & Saved & Mem).
   exists n,u;split.
   + unfold AdmissionAccess.permissions;change (reg s RSI=0) in Zero;rewrite Zero,Z.eqb_refl.
     eapply Permissions.run_weaken;[| | |exact Run];[intros x W;discriminate|auto|auto].
   + rewrite Ip,Sp,Ax,w64_small by lia;repeat split.
     * intros g Member;apply Saved;intros ->;simpl in Member;intuition discriminate.
     * intros;unfold byte;now rewrite Mem.
     * intros;unfold byte;now rewrite Mem.
     * intros i I;change (i<Z.to_nat (AdmissionLoop.total s))%nat in I;rewrite Zero in I;lia.
 - assert (Live:0<AdmissionLoop.total s) by lia;specialize (Rows Live).
   destruct (AdmissionHandoff.execute bias s (AdmissionKernel.loop_layout _ _ Rows)
     (AdmissionKernel.wrapper_readonly _ _ Rows) Im PC Live)
    as (m & t & First & Next & Regs & Words).
   pose proof (Permissions.run_erases _ _ _ _ _ First) as Raw.
   assert (Agree:forall x,AdmissionKernel.protected s x -> byte t x=byte s x).
   { intros x Keep;rewrite (Machine.core.theory.Policy.run_confined _ _ _ _ Raw x Keep);reflexivity. }
   pose proof (AdmissionKernel.conditions bias s t Rows Regs Words Agree Kernel) as Ready.
   pose proof (images_after _ _ _ _ _ _ (AdmissionKernel.wrapper_readonly _ _ Rows) Im Raw) as ImT.
   pose proof (AdmissionInputs.prepared bias s t Words Agree (AdmissionKernel.payload_disjoint _ _ Rows)
      (proj1 (ImT _ _ (or_introl eq_refl)))) as Prepared.
   assert (Di:reg t RDI=reg s RDI) by (apply Regs;discriminate).
   assert (N:count (StateView.cpu t)=count e).
   { change (Z.to_nat (reg t RSI)=Z.to_nat (reg s RSI));rewrite Regs by discriminate;reflexivity. }
   destruct (Admission.prepared_batch bias t (AdmissionInputs.source s) Next Ready
     ltac:(rewrite N,Di;exact Prepared)) as (k & final & Last & Ret & Verdict).
   destruct Ret as [Ip [Sp [Ax [Saved _]]]].
   assert (Checked:Machine.core.Access.run (AdmissionAccess.permissions bias s) (stores s) (m+k) s=Some final).
   { unfold AdmissionAccess.permissions;change (reg s RSI<>0) in Nonempty;rewrite (proj2 (Z.eqb_neq _ _) Nonempty).
     eapply Permissions.run_append.
     - eapply Permissions.run_weaken;[| | |exact First];intros x H;apply orb_true_iff;now left.
     - destruct (AdmissionAccess.kernel_bound bias s t Regs Words) as [Fetch Read].
       rewrite (AdmissionKernel.stores s t Regs) in Last.
       eapply Permissions.run_weaken;[| | |exact Last];intros x H;apply orb_true_iff;right;[exact H|now apply Fetch|now apply Read]. }
   pose proof (Permissions.run_erases _ _ _ _ _ Checked) as Run.
   assert (Top:reg t RSP=reg s RSP) by (apply Regs;discriminate).
   exists (m+k)%nat,final;split;[exact Checked|].
   split;[rewrite Ip,Top;apply Memory.load_ext;intros i I;apply Agree,(AdmissionKernel.return_disjoint _ _ Rows);unfold AdmissionLoop.top;lia|].
   split;[now rewrite Sp,Top|];split;[exact Ax|];split.
   + intros g Member;destruct Member as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
     rewrite Saved by (vm_compute;tauto);apply Regs;discriminate.
   + split;[intros x W;rewrite (Machine.core.theory.Policy.run_confined _ _ _ _ Run x W);reflexivity|].
     split;[intro E;contradiction|].
     intros i I;change (i<count e)%nat in I;specialize (Verdict i ltac:(now rewrite N)).
     rewrite (AdmissionKernel.position_same bias s t Regs Words i I) in Verdict.
     change (output (StateView.cpu t)) with (reg t RDX) in Verdict;rewrite Regs in Verdict by discriminate.
     exact Verdict.
Qed.
