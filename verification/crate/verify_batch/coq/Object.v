From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.MemoryGeometry.
From Ed25519Simd.VerifyBatch Require Import Policy Image Scatter Return Audit.
From Ed25519Simd.VerifyBatch Require BatchRun ChunkRestart ChunkStaging Prologue TableCertificate ZipBytes.
From Machine.core Require State Step.
From Machine.core.theory Require Policy Access Basics Memory.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related.
From Machine Require sym.cursors.StateView sym.regions.RegionABI.
Local Open Scope Z_scope.

Record batch_code pol pc text : Prop := {
 empty_code : EmptyCore.image text;
 certificate_linked : matches pc (destination pol) text;
 prologue_code : Prologue.bound text;
 screening_code : DispatchBounds.bound pc text;
 scoring_code : ScoreSetup.bound pol pc text;
 restart_code : ChunkRestart.code text (destination pol Prepare-pc)
}.

Lemma verified pol pc text : matches pc (destination pol) text -> EmptyCore.image text -> Prologue.bound text -> ChunkRows.Selection.bound text -> TailWrites.bound text -> StageWrites.bound text (destination pol Prepare-pc) -> offset Continue<Z.of_nat(length text) -> RejectDispatch.bound pc text -> RejectFinish.bound text -> ChunkStaging.preserves_bp text=true -> StageAccess.bound text (destination pol Prepare-pc) -> HashEntry.bound pc text -> ScoreSetup.bound pol pc text ->
 batch_code pol pc text.
Proof.
 intros Image Bytes Setup Select Pad Transfer Length ScatterCode ExitCode LoopBP Transpose Hash Scorer.
 assert (CallerCode:DispatchBounds.bound pc text) by
   (exact (conj Hash (conj ScatterCode (conj ExitCode Length)))).
 assert (Restart:ChunkRestart.code text (destination pol Prepare-pc)) by exact (conj Select (conj Pad (conj Transfer (conj LoopBP Transpose)))).
 exact (Build_batch_code pol pc text Bytes Image Setup CallerCode Scorer Restart).
Qed.

Local Lemma entry_certificate : batch_code Zip215 ZipBytes.address ZipBytes.symbol_bytes.
Proof.
 apply verified;
 [vm_compute;split;reflexivity
 |vm_compute;repeat split;reflexivity
 |repeat constructor
 |repeat constructor
 |repeat constructor
 |vm_compute;repeat split;reflexivity
 |vm_compute;reflexivity
 |repeat constructor;vm_compute;discriminate || reflexivity
 |repeat constructor;vm_compute;discriminate || reflexivity
 |vm_compute;reflexivity
 |vm_compute;reflexivity
 |repeat constructor;vm_compute;discriminate || reflexivity
 |repeat constructor;vm_compute;discriminate || reflexivity].
Qed.

Lemma empty_execution_checked pol pc text bias entry :
 EmptyCore.image text -> admissible pol bias pc text (StateView.cpu entry) ->
 count (StateView.cpu entry)=0%nat -> State.rip entry=Bits.w64(bias+pc) ->
 empty_execution (bias+pc) text entry.
Proof.
 intros Code A N PC. set(e:=StateView.cpu entry) in *.
 destruct (EmptyCore.returns (bias+pc) text e _ _ entry Code
   (entry_range _ _ _ _ _ A) (entry_text _ _ _ _ _ A) (cpu_words _ _ _ _ _ A)
   (caller_sp _ _ _ _ _ A) N (StateView.represents entry) PC) as [t [Run Post]]. pose proof (Return.empty e (StateView.words entry) (caller_sp _ _ _ _ _ A)) as Facts.
 destruct (empty_return e) as [addr cpu];destruct Post as [R At];destruct Facts as [Addr [AX [SP [Saved Mem]]]].
 exists t;split;[exact Run|].
 assert (Read:read_word (mem e) (sp e)=State.load 8 entry (State.reg entry State.RSP)) by apply RegionABI.reads_any.
 split;[rewrite At,Addr,Read;apply Basics.w64_small,Memory.load8_range|].
 split;[rewrite (Related.rel_reg _ _ _ _ R State.RSP);change (Correspond.gn State.RSP) with 4%nat;
   rewrite SP;apply Basics.w64_small,(caller_sp _ _ _ _ _ A)|].
 split;[rewrite (Related.rel_reg _ _ _ _ R State.RAX);change (Correspond.gn State.RAX) with 0%nat;now rewrite AX|].
 split.
 - intros g G;rewrite (Related.rel_reg _ _ _ _ R),Saved by exact G. unfold e,StateView.cpu;
   cbn [regs];rewrite RegionABI.reg_at;apply Basics.w64_idem.
 - intro x;rewrite (Related.rel_mem _ _ _ _ R),Mem. unfold e,StateView.cpu;cbn [mem];unfold State.byte;now rewrite Z.mod_mod by lia.
Qed.

Theorem execution :
 batch_execution Zip215 ZipBytes.address ZipBytes.symbol_bytes
   (fun bias=>BatchAccess.requests Zip215 bias ZipBytes.address ZipBytes.symbol_bytes).
Proof.
 set(pc:=ZipBytes.address);set(text:=ZipBytes.symbol_bytes).
 pose proof entry_certificate as Code;fold pc text in Code.

 intros bias entry IP Caller;pose (e:=StateView.cpu entry).
 pose proof (core_admissible _ _ _ _ _ Caller) as Adm;fold e in Adm.
 destruct (Nat.eqb_spec (count e) 0) as [Empty|More].
 - destruct (empty_execution_checked _ _ _ _ _ (empty_code _ _ _ Code) Adm Empty IP) as (t & Steps & Back & SP & AX & Saved & Mem).
   exists 4%nat,t;split.
   + eapply Policy.run_weaken;[|eapply Access.run_erases;exact Steps];intros x X;discriminate.
   + split;[intros _;exact (conj eq_refl Steps)|split].
     { intros perm Req;destruct (BatchAccess.scalar Zip215 bias pc text e _ (ScalarRejectAccess.empty Zip215 bias pc text e) perm Req) as [Fetch Read].
       eapply Access.run_weaken;[|exact Fetch|exact Read|exact Steps];intros x X;discriminate. }
     unfold batch_return;fold e;split;[exact Back|split;[exact SP|split;[exact AX|split;[exact Saved|]]]].
     split;[intros x _;apply Mem|split;[intros _;exact Mem|intros i I;lia]].
 - assert (Live:(0<count e)%nat) by lia.
   destruct (BatchRun.live Zip215 bias pc text e Adm (certificate_linked _ _ _ Code)
     (screening_code _ _ _ Code) (scoring_code _ _ _ Code) (restart_code _ _ _ Code) entry Live
     (prologue_code _ _ _ Code) (StateView.represents entry) IP)
     as (n & t & q & ks & [Run Checked] & At & [Paid [Bytes [OK [Back [Stack Saved]]]]] & Prefix).
   destruct At as [PC [W [_ R]]];exists n,t;split;[exact Run|split;[intro Empty;exfalso;apply More,Empty|split;[exact Checked|]]].
   unfold batch_return;fold e.
   split.
   + rewrite PC,Back;change (read_word (mem e) (sp e)) with (read_word (State.byte entry) (State.reg entry State.RSP)).
     rewrite RegionABI.reads_any;apply Basics.w64_small,Memory.load8_range.
   + rewrite (rd_reg _ _ _ _ W R State.RSP),(rd_reg _ _ _ _ W R State.RAX).
     split;[exact Stack|split;[exact OK|split]].
     * intros g G;rewrite (rd_reg _ _ _ _ W R),Saved by exact G;unfold e,StateView.cpu;cbn [regs];apply RegionABI.reg_at.
     * split.
       -- intros x X;change (State.mem t x mod 256=State.mem entry x mod 256);f_equal.
          apply (Policy.run_confined _ _ _ _ Run);apply Bool.not_true_is_false;intros B;apply X,Return.store_policy_spec,B.
       -- split;[lia|intros i I;rewrite (rd_mem _ _ _ _ W R);exact (Prefix i I)].
Qed.

Theorem cofactored_kernel_correct : batch_contract Zip215 ZipBytes.address ZipBytes.symbol_bytes.
Proof.
 constructor;[exact (certificate_linked _ _ _ entry_certificate)|exact TableCertificate.static_tables_correct|].
 intros bias entry PC Caller;destruct (execution bias entry PC Caller) as (n & t & Run & Empty & Guard & Result).
 exists n,t;split;[exact Run|split;[exact Empty|split;[|exact Result]]].
 intros p Req;apply Guard;now left.
Qed.
