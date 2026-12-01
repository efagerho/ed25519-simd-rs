(* Hoist the kernel's read permissions back to the original Rust arguments.
   Screening can replace only a signature pointer, by the linked sentinel. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Permissions GuardedRun BlockAccess.
From Machine Require Import sym.cursors.LinkedCalls.
From Machine Require sym.cursors.StateView.
From Ed25519Simd.VerifyBatch Require Import Policy Scatter Return.
From Ed25519Simd.VerifyBatch Require AdmissionKernel AdmissionLoop AdmissionHandoff AdmissionEmpty
 BatchAccess ReadyCore HashAccess ScoreAccess ZipBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Definition kernel bias e:=BatchAccess.permissions Zip215 bias ZipBytes.address ZipBytes.symbol_bytes e.
Definition sentinel bias:=G.Permissions (fun _=>false) (Permissions.within (AdmissionLoop.sentinel bias) 64).
Definition permissions bias s:=
 if reg s RSI=?0 then AdmissionEmpty.permissions bias (reg s RSP) else
 Permissions.join (AdmissionHandoff.permissions bias s) (Permissions.join (kernel bias (StateView.cpu s)) (sentinel bias)).

Section Screening.
Variables (bias:Z) (s t:state).
Let e:=StateView.cpu s. Let u:=StateView.cpu t.
Hypothesis regs_kept:forall g,g<>RAX -> g<>R10 -> g<>R11 -> reg t g=reg s g.
Hypothesis fields:AdmissionLoop.descriptor_words bias s (Z.to_nat(AdmissionLoop.total s)) t.
Local Lemma arg n : In n [1;2;4;6;7;8;9]%nat -> regs u n=regs e n.
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];apply regs_kept;discriminate. Qed.
Local Ltac args:=repeat rewrite (arg _) by (cbn [In];tauto).
Local Lemma size : count u=count e.
Proof. unfold count;args;reflexivity. Qed.
Local Lemma row i f:(i<count e)%nat -> In f AdmissionLoop.fields ->
 descriptor (mem u) (regs u 7%nat) i f=
 if (f=?8) && negb (AdmissionLoop.accepted s i) then AdmissionLoop.sentinel bias
 else descriptor (mem e) (regs e 7%nat) i f.
Proof. exact (AdmissionKernel.row bias s t regs_kept fields i f). Qed.

Local Notation pc:=ZipBytes.address. Local Notation text:=ZipBytes.symbol_bytes.
Local Notation w i m := (BatchWindow.at_memory i (mem m)) (only parsing).
Local Lemma messages i : (i<count e)%nat ->
 @HashAccess.ranges (w i u) bias u (fun _=>true)=@HashAccess.ranges (w i e) bias e (fun _=>true).
Proof.
 intro I;unfold HashAccess.ranges,Rows.frame,Return.scratch;args;f_equal;apply map_ext_in;intros j J.
 unfold NativeHash.field,BatchWindow.row,BatchWindow.remaining;cbn [BatchWindow.first];rewrite size.
 set(idx:=ChunkRows.lane i (match i with O=>count e|S _=>(count e-i)%nat end) j).
 assert (Bound:(idx<count e)%nat).
 { apply (@BatchWindow.live_row (w i e) e j);rewrite BatchWindow.rest;change (0<count e-i)%nat;lia. }
 change ((descriptor (mem u) (regs u 7%nat) idx 16,descriptor (mem u) (regs u 7%nat) idx 24)=
         (descriptor (mem e) (regs e 7%nat) idx 16,descriptor (mem e) (regs e 7%nat) idx 24)).
 rewrite (row idx 16),(row idx 24) by (auto;cbn [AdmissionLoop.fields In];tauto). reflexivity.
Qed.

Local Lemma ready i : (i<count e)%nat ->
 @ReadyCore.permissions (w i u) Zip215 bias pc text u=@ReadyCore.permissions (w i e) Zip215 bias pc text e.
Proof.
 intro I;unfold ReadyCore.permissions,HashCallCore.publication_permissions,HashAccess.permissions.
 rewrite (messages i I).
 unfold ReadyCore.dispatch_permissions,TableEntry.frame,TableEntry.point,TableEntry.tables,BatchScalar.common_top,
   ScoreBodyCore.permissions,ScoreAccess.permissions,CandidateAccess.data,ScorePublishCore.permissions,
   ScorePublishCore.scatter_permissions,Rows.frame,Return.sp,Return.scratch;args;reflexivity.
Qed.

Local Lemma windows : BatchAccess.windows Zip215 bias pc text u = BatchAccess.windows Zip215 bias pc text e.
Proof. unfold BatchAccess.windows;rewrite size;apply map_ext_in;intros i I;apply ready;apply in_seq in I;lia. Qed.

Local Lemma signature i off x : (i<count e)%nat -> (off=0 \/ off=32) ->
 Permissions.within (ScalarReject.sig_ptr u i+off) 32 x=true ->
 Permissions.within (ScalarReject.sig_ptr e i+off) 32 x=true \/ G.readable (sentinel bias) x=true.
Proof.
 intros I O;unfold ScalarReject.sig_ptr;rewrite row by (auto;cbn [AdmissionLoop.fields In];tauto).
 rewrite Z.eqb_refl;cbn [andb];destruct (negb (AdmissionLoop.accepted s i));[|auto].
 intro H;right;change (Permissions.within (AdmissionLoop.sentinel bias) 64 x=true);apply Permissions.within_spec;apply Permissions.within_spec in H;lia.
Qed.

Local Lemma scalar x : ScalarReject.readable bias u x=true ->
 ScalarReject.readable bias e x=true \/ G.readable (sentinel bias) x=true.
Proof.
 unfold ScalarReject.readable,Return.sp;rewrite size;args;intros X;apply orb_true_iff in X as [X|X].
 - left;apply orb_true_iff;now left.
 - apply existsb_exists in X as (i & Member & X).
   destruct (signature i 32 x ltac:(apply in_seq in Member;lia) (or_intror eq_refl) X) as [Y|Y];[left|now right].
   apply orb_true_iff;right;apply existsb_exists;exists i;auto.
Qed.
Local Lemma encoded i x : (i<count e)%nat -> Screened.encoded u i x=true ->
 Screened.encoded e i x=true \/ G.readable (sentinel bias) x=true.
Proof.
 intros I X;apply orb_true_iff in X as [K|Sig].
 - unfold Screened.encoded;rewrite (row i 0) in K by (auto;cbn [AdmissionLoop.fields In];tauto).
   left;apply orb_true_iff;now left.
 - rewrite <-(Z.add_0_r (ScalarReject.sig_ptr u i)) in Sig.
   destruct (signature i 0 x I (or_introl eq_refl) Sig) as [Y|Y];[left|now right].
   apply orb_true_iff;right;now rewrite Z.add_0_r in Y.
Qed.
Local Lemma screened x : G.readable (Screened.permissions Zip215 bias pc text u) x=true ->
 G.readable (Screened.permissions Zip215 bias pc text e) x=true \/ G.readable (sentinel bias) x=true.
Proof.
 intro X;apply orb_true_iff in X as [X|X].
 - destruct (scalar x X) as [Y|Y];[left;apply orb_true_iff;now left|now right].
 - apply orb_true_iff in X as [X|X].
   + left;apply orb_true_iff;right;apply orb_true_iff;left.
     unfold Screened.ranges,Return.sp,Return.scratch in X|-*;repeat rewrite (arg _) in X by (cbn [In];tauto);exact X.
   + rewrite size in X;apply existsb_exists in X as (i & Member & X).
     destruct (encoded i x ltac:(apply in_seq in Member;lia) X) as [Y|Y];[left|now right].
     apply orb_true_iff;right;apply orb_true_iff;right;apply existsb_exists;exists i;auto.
Qed.

Theorem kernel_bound : GuardedRun.includes (Permissions.join (kernel bias e) (sentinel bias)) (kernel bias u).
Proof.
 unfold kernel,BatchAccess.permissions;rewrite windows;split;intros x X.
 - apply orb_true_iff;now left.
 - apply orb_true_iff in X as [X|X];[|apply orb_true_iff;left;apply orb_true_iff;now right].
   destruct (screened x X) as [Y|Y];apply orb_true_iff;[left;apply orb_true_iff;now left|now right].
Qed.
End Screening.
