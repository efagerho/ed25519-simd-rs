From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Memory Program.
From Machine.core.theory Require Policy Permissions GuardedRun ByteRanges BlockAccess Symbolic SysV.
From Machine Require sym.regions.MemoryGeometry.
From Ed25519Simd.VerifyBatch Require Import Policy Scatter Audit.
From Ed25519Simd.VerifyBatch Require Return Image BatchRun BatchAccess ScalarRejectAccess ScreenCoverage EmptyCore
 PrologueNative TableCertificate ZipBytes.
Local Open Scope Z_scope.

Record batch_code pol pc text : Prop := {
 certificate_linked : VerifyBatch.Image.matches pc (destination pol) text;
 screening_code : DispatchBounds.bound pc text;
 scoring_code : ScoreSetup.bound pol pc text;
 native_code : BatchRun.code pc text
}.

Local Lemma entry_certificate : batch_code Zip215 ZipBytes.address ZipBytes.symbol_bytes.
Proof.
 constructor;
 [vm_compute;split;reflexivity
 |repeat constructor;vm_compute;discriminate || reflexivity
 |repeat constructor;vm_compute;discriminate || reflexivity
 |repeat split;vm_compute;reflexivity].
Qed.

(* The empty batch: TEST, JE, MOV EAX,1 and RET with no data read but the
   return slot and no store. *)
Lemma empty_execution_checked pol pc text bias entry :
 PrologueNative.bound text -> caller_conditions pol bias pc text entry ->
 count entry=0%nat -> State.rip entry=Bits.w64(bias+pc) ->
 empty_execution (bias+pc) text entry.
Proof.
 intros Code C N PC.
 pose proof (entry_range _ _ _ _ _ C) as [Lo Hi];pose proof (caller_sp _ _ _ _ _ C) as SP8.
 change (BitWords.word64 (reg entry RSP+8)) in SP8;unfold BitWords.word64 in SP8.
 pose proof (Return.reg_range entry RSP) as W4.
 assert (SI:reg entry RSI=0).
 { pose proof (Return.reg_range entry RSI);change (Z.to_nat (reg entry RSI)=0%nat) in N;lia. }
 destruct (PrologueNative.empty (EmptyCore.access (bias+pc) text (reg entry RSP)) EmptyCore.no_stores (bias+pc) text
   (reg entry RSP) Code (entry_range _ _ _ _ _ C) ltac:(intros;reflexivity)
   ltac:(intros j J;apply Permissions.within_spec;lia) entry ltac:(lia)
   ltac:(intros i I;exact (entry_text _ _ _ _ _ C i I)) PC SI eq_refl
   ltac:(intros x X;apply Permissions.within_spec;exact X))
   as (t & Run & IP & SP & AX & Kept & Bytes).
 exists t;split;[exact Run|split;[exact IP|split;[exact SP|split;[exact AX|split;[|exact Bytes]]]]].
 intros g G;apply Kept;intro E;subst g;cbn in G;intuition discriminate.
Qed.

Theorem execution :
 batch_execution Zip215 ZipBytes.address ZipBytes.symbol_bytes
   (fun bias=>BatchAccess.requests Zip215 bias ZipBytes.address ZipBytes.symbol_bytes).
Proof.
 set(pc:=ZipBytes.address);set(text:=ZipBytes.symbol_bytes).
 pose proof entry_certificate as Code;fold pc text in Code.
 intros bias entry IP Caller.
 destruct (Nat.eqb_spec (count entry) 0) as [Empty|More].
 - destruct (empty_execution_checked _ _ _ _ _ (BatchRun.prologue_code _ _ (native_code _ _ _ Code)) Caller Empty IP)
     as (t & Steps & Back & SP & AX & Saved & Mem).
   exists 4%nat,t;split.
   + eapply Policy.run_weaken;[|eapply Permissions.run_erases;exact Steps];intros x X;discriminate.
   + split;[intros _;exact (conj eq_refl Steps)|split].
     { intros perm Req;destruct (BatchAccess.scalar Zip215 bias pc text entry _ (ScalarRejectAccess.empty Zip215 bias pc text entry) perm Req) as [Fetch Read].
       eapply Permissions.run_weaken;[|exact Fetch|exact Read|exact Steps];intros x X;discriminate. }
     unfold batch_return;split;[exact Back|split;[exact SP|split;[exact AX|split;[exact Saved|]]]].
     split;[intros x _;apply Mem|split;[intros _;exact Mem|intros i I;lia]].
 - assert (Live:(0<count entry)%nat) by lia.
   destruct (BatchRun.live Zip215 bias pc text entry Caller (certificate_linked _ _ _ Code)
     (screening_code _ _ _ Code) (scoring_code _ _ _ Code) (native_code _ _ _ Code) Live IP)
     as (n & t & [Run Checked] & [Kept [AX [Back [SP Saved]]]] & Prefix).
   exists n,t;split;[exact Run|split;[intro Empty;exfalso;apply More,Empty|split;[exact Checked|]]].
   unfold batch_return.
   split;[rewrite Back;apply Machine.core.theory.Symbolic.w64_load8|split;[exact SP|split;[exact AX|split]]].
   + exact Saved.
   + split;[intros x X;exact (Kept x X)|split;[lia|]].
     intros i I;exact (Prefix i I).
Qed.

Theorem cofactored_kernel_correct : batch_contract Zip215 ZipBytes.address ZipBytes.symbol_bytes.
Proof.
 constructor;[exact (certificate_linked _ _ _ entry_certificate)|exact TableCertificate.static_tables_correct|].
 intros bias entry PC Caller;destruct (execution bias entry PC Caller) as (n & t & Run & Empty & Guard & Result).
 exists n,t;split;[exact Run|split;[exact Empty|split;[|exact Result]]].
 intros p Req;apply Guard;now left.
Qed.
