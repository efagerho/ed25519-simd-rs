(* Every window starts at the core state the last one reached. Earlier
   output positions are protected even when the caller permutes the indices. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Memory Program.
From Machine.core.theory Require Permissions GuardedRun ByteRanges SysV Policy.
From Machine Require sym.regions.MemoryGeometry.
From Curve25519 Require Import Scalar.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.Zip215 Require ScatterBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Audit.
From Ed25519Simd.VerifyBatch Require Return Rows Image LoadedImage BatchWindow ChunkRows CallerSpills ScalarReject
 ScalarInputs BatchScalar ChunkStaging ScalarCall ScalarReturn RejectNative ExitNative RejectedPath WindowRun
 SelectionNative StageAccess PrologueNative ChunkBegin DecoderCore BatchAccess ScalarRejectAccess ScreenCoverage
 EligibilityFrame HashLayout.
Local Open Scope Z_scope.
Local Notation writable:=Return.writable.
Local Notation store_policy:=Return.store_policy.

Definition prefix_at pol e n (m:Z->Z):=Scatter.prefix e pol n (fun j=>m(Return.output e+Z.of_nat j)).

Lemma append_window pol e first n (m m':Z->Z) : (first+n=Scatter.count e)%nat -> (0<n)%nat ->
 prefix_at pol e first m ->
 (forall i,(i<first)%nat -> m'(Return.output e+Z.of_nat(Scatter.position e i))=m(Return.output e+Z.of_nat(Scatter.position e i))) ->
 @ScoredChunk.outputs (BatchWindow.at_memory first m) pol e m' ->
 prefix_at pol e (first+Nat.min n 8) m'.
Proof.
 intros T N Old Same New i I;destruct (lt_dec i first) as [Earlier|Current].
 - rewrite Same by exact Earlier;apply Old,Earlier.
 - set(w:=BatchWindow.at_memory first m) in *.
   assert (J:(i-first<Nat.min (@BatchWindow.remaining w e) 8)%nat)
     by (rewrite BatchWindow.rest;change (i-first<Nat.min (Scatter.count e-first) 8)%nat;lia).
   specialize(New (i-first)%nat J);change (@BatchWindow.first w) with first in New.
   now replace (first+(i-first))%nat with i in New by lia.
Qed.

Lemma scalar_zero {w:BatchWindow.t} pol bias e c : (0<BatchWindow.remaining e)%nat ->
 ScalarReturn.scalar_return pol bias e c -> ScalarReject.all_noncanonical e -> reg c RAX=0.
Proof.
 intros Live R Bad;pose proof (ScalarReturn.scalar_mask _ _ _ _ R) as Byte.
 apply Z.bits_inj;intros k;rewrite Z.bits_0;destruct (Z_lt_ge_dec k 0) as [Neg|Pos];[apply Z.testbit_neg_r,Neg|].
 destruct (Z_lt_ge_dec k 8) as [Low|High].
 - destruct (Z.testbit (reg c RAX) k) eqn:Bit;[|reflexivity].
   pose proof (proj1 (ScalarReturn.scalar_bits _ _ _ _ R (Z.to_nat k) ltac:(lia))) as Canon.
   rewrite Z2Nat.id in Canon by lia;specialize (Canon Bit).
   specialize (Bad _ (BatchWindow.live_row e (Z.to_nat k) Live));lia.
 - replace (reg c RAX) with (reg c RAX mod 2^8) by (apply Z.mod_small,Byte).
   apply Z.mod_pow2_bits_high;lia.
Qed.

(* The code the native windows run, as decoded from the linked symbol. *)
Record code pc text : Prop := Code {
 prologue_code : PrologueNative.bound text;
 choose_code : SelectionNative.bound text;
 stage_code : StageAccess.bound text (CommonBytes.address-pc);
 reject_code : RejectNative.bound text (ScatterBytes.address-(pc+VerifyBatch.Image.offset VerifyBatch.Image.Continue));
 exit_code : ExitNative.bound text
}.

Section Batch.
Variables (pol:Equations.policy) (bias pc:Z) (text:list Z) (e:State.state).
Hypotheses (adm:caller_conditions pol bias pc text e) (shape:VerifyBatch.Image.matches pc (destination pol) text)
 (bound:DispatchBounds.bound pc text) (scorer:ScoreSetup.bound pol pc text) (native:code pc text).
Local Notation run:=(GuardedRun.execution (BatchAccess.requests pol bias pc text e) (store_policy e)).

(* A state at Choose before window [first] with [n] rows left. *)
Record header first n (s:state) : Prop := Header {
 at_choose : rip s=w64(bias+pc+VerifyBatch.Image.offset VerifyBatch.Image.Choose);
 frame : reg s RSP=Rows.frame e;
 rows : reg s RBX=ChunkRows.base e first;
 left : reg s R12=Z.of_nat n;
 context : reg s R15=Return.scratch e /\ reg s R13=reg e RSI /\ reg s R14=Return.output e;
 frame_pointer : reg s RBP=reg e RBP;
 spills : CallerSpills.saved e (byte s);
 tables : CallerSpills.table_arguments e (byte s);
 untouched : forall x,~writable e x -> byte s x=byte e x
}.
Local Lemma site (Live:(0<Scatter.count e)%nat) : LoadedImage.environment pol bias e.
Proof. destruct (batch_inputs _ _ _ _ _ adm Live) as [P _];exact (LoadedImage.Environment P (callee_image _ _ _ _ _ adm Live)). Qed.

(* One window, from Choose to the window decision. *)
Lemma one {w:BatchWindow.t} s : (0<BatchWindow.remaining e)%nat ->
 header BatchWindow.first (BatchWindow.remaining e) s ->
 (forall x,BatchWindow.earlier e x -> byte s x=BatchWindow.before x) ->
 exists n t,run n s t /\ WindowRun.finished pol bias pc e t.
Proof.
 intros N Head Earlier;pose proof (BatchWindow.total e N) as Total.
 assert (Full:(0<Scatter.count e)%nat) by lia.
 destruct (batch_inputs _ _ _ _ _ adm Full) as [P [[Rows Slices] [[Fit Sep] [_ [Idx _]]]]].
 pose proof (site Full) as Site.
 assert (Sigs:ScalarInputs.borrowed e) by (intros j J;exact (proj1(proj2(Slices j J)))).
 destruct Head as [PC SP BX Left [R15 [R13 R14]] BP Spills Tables Kept].
 (* Staging. *)
 destruct (ChunkStaging.checked (bias+pc) (CommonBytes.address-pc) text e BatchWindow.first (BatchWindow.remaining e)
   (choose_code _ _ native) (stage_code _ _ native) Fit P Rows N Total (entry_text _ _ _ _ _ adm) Sep
   s PC SP BX Left R15 R13 R14 BP Spills Tables Kept) as (t1 & Run1 & Staged & Above1).
 assert (Run1':run (ChunkRows.length (BatchWindow.remaining e)+42) s t1).
 { eapply GuardedRun.checked;[|exact Run1];apply BatchAccess.scalar,ScalarRejectAccess.staging;exact Total. }
 (* The scalar call. *)
 destruct (ScalarCall.through_window pol bias pc e Site N Sigs Rows t1 Staged)
   as (k2 & u & Run2 & SR & [Links Outputs Meta USpills UBP Inputs] & Above2).
 assert (Run2':run k2 t1 u).
 { eapply GuardedRun.checked;[|exact Run2];apply BatchAccess.scalar,ScalarRejectAccess.scalar,N. }
 pose proof (GuardedRun.append _ _ _ _ _ _ _ Run1' Run2') as Before.
 pose proof (Return.out_stack _ P) as OutStack.
 pose proof (Return.out_scratch _ P) as OutScratch.
 pose proof (Return.stack_ok _ P) as [[Lo Hi] _].
 assert (Outputs_kept:forall x,BatchWindow.earlier e x -> byte u x=BatchWindow.before x).
 { intros x X;rewrite <-(Earlier x X);destruct X as (_ & O & _).
   unfold BatchWindow.output_byte,Return.span in O.
   rewrite Above2;[apply Above1|..];unfold ByteRanges.disjoint,Rows.frame,Return.sp in *;lia. }
 destruct (Z.eq_dec (reg u RAX) 0) as [Zero|Valid].
 - (* No canonical S: the rejection path. *)
   destruct (RejectedPath.rejected pol bias pc text e Site (reject_code _ _ native) (exit_code _ _ native) Fit
     (entry_text _ _ _ _ _ adm) Sep N Idx false u (ScalarReturn.return_pc _ _ _ _ SR) (ScalarReturn.return_stack _ _ _ _ SR)
     ltac:(intros _;rewrite Zero;reflexivity) Links Outputs Meta
     (conj (BatchWindow.attach _ _ USpills Outputs_kept) UBP) Inputs (ScalarReturn.original _ _ _ _ SR))
     as (m & v & Run3 & End).
   exists (ChunkRows.length (BatchWindow.remaining e)+42+k2+m)%nat,v;split.
   + eapply GuardedRun.append;[exact Before|eapply GuardedRun.checked;[apply BatchAccess.scalar,ScalarRejectAccess.rejection|exact Run3]].
   + apply WindowRun.rejected_outputs;[|exact End].
     intros j J Live [Valid _];change (ScalarReject.original_scalar e (BatchWindow.row e j)<L) in Valid.
     apply (ScalarReturn.scalar_bits _ _ _ _ SR j J) in Valid;rewrite Zero,Z.bits_0 in Valid;discriminate.
 - (* The decoder, from the scalar return on the core state. *)
   destruct (DecoderCore.window_done pol bias pc text e adm Full (DecoderCore.decoder_aligned _ _ _ _ _ adm Full)
     (reject_code _ _ native) (exit_code _ _ native)
     u shape bound scorer N SR Valid
     (EligibilityFrame.Context _ _ _ _ _ Links Outputs Meta (conj (BatchWindow.attach _ _ USpills Outputs_kept) UBP) Inputs))
     as (m & v & Tail & Guard & End).
   exists (ChunkRows.length (BatchWindow.remaining e)+42+k2+m)%nat,v;split;[|exact End].
   eapply GuardedRun.append;[exact Before|split;[exact (Permissions.run_erases _ _ _ _ _ Tail)|]].
   intros perm [[Bad|Bad]| ->].
   + exfalso;apply Valid;exact (scalar_zero _ _ _ _ N SR Bad).
   + destruct (ScreenCoverage.screening pol bias pc text e N) as [Fetch Read].
     refine (Permissions.run_weaken_permissions _ _ _ _ Fetch Read _ _ (Guard _)).
     intros j J On;apply HashLayout.candidate in On;exact (Bad _ (BatchWindow.live_row e j N) On).
   + exact (BatchAccess.window _ _ _ _ _ _ _ _ N Tail).
Qed.

(* The caller's return: the bytes it does not lend, RAX and the SysV return. *)
Definition exit t:=(forall x,~writable e x -> byte t x=byte e x) /\ reg t RAX=1 /\ WindowRun.returned e t.

Lemma loop n : forall first s,(0<n)%nat -> (first+n=Scatter.count e)%nat ->
 header first n s -> prefix_at pol e first (byte s) ->
 exists steps t,run steps s t /\ exit t /\ prefix_at pol e (Scatter.count e) (byte t).
Proof.
 induction n as [n IH] using lt_wf_ind;intros first s Live Total Head Prior.
 set(w:=BatchWindow.at_memory first (byte s)).
 assert (N:@BatchWindow.remaining w e=n) by (rewrite BatchWindow.rest;change (Scatter.count e-first=n)%nat;lia).
 assert (Full:(0<Scatter.count e)%nat) by lia.
 destruct (batch_inputs _ _ _ _ _ adm Full) as [P [[Rows _] [_ [_ [Idx _]]]]].
 destruct (@one w s ltac:(lia) ltac:(rewrite N;exact Head) ltac:(intros;reflexivity)) as (k & t & Steps & End).
 destruct End as (Kept & AX & Values & [[Short Fin]|[Long Next]]).
 - exists k,t;split;[exact Steps|].
   split;[exact (conj Kept (conj AX (WindowRun.final_abi _ _ _ Fin)))|].
   change (@BatchWindow.remaining w e<=8)%nat in Short;rewrite N in Short.
   replace (Scatter.count e) with (first+Nat.min n 8)%nat by lia.
   apply (append_window pol e first n (byte s) (byte t) Total Live Prior);[|exact Values].
   destruct first as [|i];[intros;lia|].
   destruct Fin as [_ Saved];exact (@BatchWindow.previous w e _ P Idx ltac:(change (S i<=Scatter.count e)%nat;lia) Saved).
 - change (8<@BatchWindow.remaining w e)%nat in Long;rewrite N in Long.
   destruct Next as (PC & SP & Left & [Saved BP] & [[C15 [C13 C14]] Desc Tab]).
   rewrite N in Left.
   pose proof (append_window pol e first n (byte s) (byte t) Total Live Prior
     (@BatchWindow.previous w e _ P Idx ltac:(change (first<=Scatter.count e)%nat;lia) Saved) Values) as Out.
   assert (Head':header (first+8) (n-8) t).
   { constructor.
     - exact PC.
     - exact SP.
     - change (reg t RBX=ChunkRows.base e (first+8));specialize (Desc ltac:(rewrite N;lia)).
       change (reg t RBX=w64(reg e RDI+(40*Z.of_nat first+320))) in Desc;rewrite Desc.
       destruct Rows as [[L H] _];unfold ChunkRows.base;rewrite w64_small by lia;rewrite Nat2Z.inj_add;ring.
     - rewrite Left;f_equal;lia.
     - exact (conj C15 (conj C13 C14)).
     - exact BP.
     - exact (BatchWindow.raw_saved _ _ Saved).
     - exact Tab.
     - exact Kept. }
   destruct (IH (n-8)%nat ltac:(lia) (first+8)%nat t ltac:(lia) ltac:(lia) Head'
     ltac:(replace (first+8)%nat with (first+Nat.min n 8)%nat by lia;exact Out))
     as (z & u & Tail & Q).
   exists (k+z)%nat,u;split;[exact (GuardedRun.append _ _ _ _ _ _ _ Steps Tail)|exact Q].
Qed.

Theorem live : (0<Scatter.count e)%nat -> rip e=w64(bias+pc) ->
 exists n t,run n e t /\ exit t /\ prefix_at pol e (Scatter.count e) (byte t).
Proof.
 intros Live PC;destruct (batch_inputs _ _ _ _ _ adm Live) as [P [_ [[Fit Sep] _]]].
 destruct (ChunkBegin.checked (bias+pc) text e (prologue_code _ _ native) Fit (entry_text _ _ _ _ _ adm) Sep P Live PC)
   as (t & Run & PC' & SP & BX & Left & R13 & R14 & R15 & BP & Spills & Tables & _).
 assert (Run':run 15 e t) by (eapply GuardedRun.checked;[apply BatchAccess.scalar,ScalarRejectAccess.entry|exact Run]).
 assert (Head:header 0 (Scatter.count e) t).
 { constructor;try assumption.
   - unfold ChunkRows.base;rewrite BX;ring.
   - exact (conj R15 (conj R13 R14)).
   - intros x X;rewrite (Machine.core.theory.Symbolic.run_outside _ _ _ _ _ Run x);[reflexivity|].
     apply Bool.not_true_is_false;intro W;apply X,Return.store_policy_spec,W. }
 destruct (loop (Scatter.count e) 0%nat t Live eq_refl Head ltac:(intros i I;lia))
   as (m & u & Tail & Q).
 exists (15+m)%nat,u;split;[exact (GuardedRun.append _ _ _ _ _ _ _ Run' Tail)|exact Q].
Qed.
End Batch.
