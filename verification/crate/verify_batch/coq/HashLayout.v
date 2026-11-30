From Coq Require Import List ZArith Lia Bool.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.ByteMemory.
From Curve25519.group Require Import PrimeField Affine Decompression.
From Ed25519Simd.VerifyBatch Require Import Policy.
From Ed25519Simd.VerifyBatch Require HashEntry PreparedReturn.
From Ed25519Simd.Sha512Challenge Require Frame ObjectBytes LiteralBytes.
From Ed25519Simd.VerifyBatch Require Import Return Audit.
Local Open Scope Z_scope.

From Ed25519Simd.VerifyBatch Require BatchWindow.
Module F:=Sha512Challenge.Frame.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition row e j:=read_input (mem e) (regs e 7%nat) (BatchWindow.row e j).
Definition eligible pol e j:=Optimized.eligible_input pol (row e j).
Definition active pol e:=exists j,(j<8)%nat /\ eligible pol e j.
Definition selection pol e on:=forall j,(j<8)%nat -> (on j=true <-> eligible pol e j).
Definition flags pol e s:=selection pol e (HashLengths.enabled e s).

Lemma candidate e j : EligibleLanes.candidate e j <-> eligible Zip215 e j.
Proof.
 unfold EligibleLanes.candidate,eligible,Optimized.eligible_input;rewrite !RootDecision.signed_encoding.
 unfold BatchDecode.original_encoding,ScalarReject.original_scalar,row;unfold Equations.eligible;tauto.
Qed.
Lemma candidate_of pol e j : eligible pol e j -> EligibleLanes.candidate e j.
Proof. rewrite candidate;destruct pol;trivial. Qed.
Lemma zip_flags bias origin e q : PreparedReturn.result Zip215 bias origin e q -> flags Zip215 e (machine q).
Proof. intros Q j J;unfold HashLengths.enabled;rewrite negb_true_iff,Z.eqb_neq,<-candidate;
 destruct(PreparedReturn.flags _ _ _ _ _ Q j J) as [Bit On];intuition lia. Qed.
(* Construct the callee placement from its actual argument registers and
   the original borrowed slices for this window. *)
Theorem placement pol bias pc text e p q :
 Audit.admissible pol bias pc text e -> (0<BatchWindow.remaining e)%nat ->
 flags pol e (machine p) -> HashEntry.entry bias pc e p q ->
 F.placement (machine q) (bias+HashEntry.callee)
   (Z.of_nat(length Sha512Challenge.ObjectBytes.symbol_bytes)) (bias+Sha512Challenge.LiteralBytes.address).
Proof.
 intros Adm Live Flags Q;pose proof (BatchWindow.total e Live) as Total.
 assert (N:(0<Scatter.count e)%nat) by lia.
 destruct (Audit.batch_inputs _ _ _ _ _ Adm N) as [Place [[_ Borrow] [_ [_ [_ Layout]]]]].
 pose proof (Audit.callee_image _ _ _ _ _ Adm N) as Image.
 destruct (HashEntry.args _ _ _ _ _ Q) as [SP [DI [SI [DX [CX R8]]]]].
 set(s:=machine q) in *;set(f:=Rows.frame e) in *.
 assert (Top:F.sp s=f-8) by exact SP.
 assert (Out:F.dst s=f) by exact DI.
 pose proof (proj1(Return.stack_ok _ Place)) as Stack.
 pose proof (proj1(Return.scratch_ok _ Place)) as Scratch.
 pose proof (Return.scratch_stack _ Place) as Apart.
 assert (Bounds:Return.sp e-16384<=F.frame s-8 /\ F.frame s<=F.sp s-8).
 { unfold F.frame;rewrite Top;pose proof (Z.mod_pos_bound (f-8-8) 64 ltac:(lia));unfold f,Rows.frame,Return.sp in *;lia. }
 assert (Source:forall a n,0<=n -> Audit.separate_input e a n -> F.source s a n).
 { intros a n Len [Fits Away];split;[exact Fits|destruct (Z.eq_dec n 0) as [->|NZ];[now left|right]].
   split;apply ByteRanges.disjoint_of_exclusion;try lia;intros x InSource Overlap;
     apply (Away x InSource);left;unfold Return.span;rewrite ?Out in *;
     rewrite Top in *;unfold f,Rows.frame,Return.sp in *;lia. }
 assert (Symbol:forall addr bs,In (addr,bs) (LoadedImage.children pol) ->
    F.source s (bias+addr) (Z.of_nat(length bs))).
 { intros addr bs InText;apply Source;[lia|split].
   - exact (proj1 (LoadedImage.symbols _ _ _ _ Image _ _ InText)).
   - exact (proj2 (LoadedImage.symbol_available Image InText)). }
 assert (Static:F.source s (bias+Sha512Challenge.LiteralBytes.address) 832).
 { apply (Symbol _ Sha512Challenge.LiteralBytes.symbol_bytes);apply in_or_app;left;do 4 right;now left. }
 assert (Local:forall a n,0<=n -> MemoryGeometry.fits64 a n ->
   ByteRanges.disjoint f 512 a n -> ByteRanges.disjoint (F.frame s-8) (F.sp s-F.frame s+8) a n ->
   F.source s a n) by (intros;split;[assumption|right;now rewrite Out]).
 constructor.
 - unfold MemoryGeometry.fits64 in Stack;unfold f,Rows.frame,Return.sp in *;lia.
 - rewrite Out,Top;unfold MemoryGeometry.fits64,ByteRanges.disjoint,f,Rows.frame,Return.sp in *;lia.
 - split;[apply (Symbol _ Sha512Challenge.ObjectBytes.symbol_bytes);apply in_or_app;left;do 3 right;now left|].
   split;[exact Static|rewrite Z.add_mod,(Audit.load_alignment _ _ _ Layout) by lia;
     change (Sha512Challenge.LiteralBytes.address mod 64) with 0;reflexivity].
 - rewrite SI,DX,CX,R8;split;[|split;[|split]];apply Local;
     unfold MemoryGeometry.fits64,ByteRanges.disjoint in *;rewrite Top in *;
     unfold f,Rows.frame,Return.sp in *;lia.
 - intros j J;unfold s;rewrite (HashEntry.lengths _ _ _ _ _ Q j J),(HashEntry.messages _ _ _ _ _ Q j J).
   pose proof (BatchWindow.live_row e j Live) as I.
   destruct (Borrow _ I) as [_ [_ [Size Away]]].
   unfold HashLengths.length;destruct (HashLengths.enabled e (machine p) j) eqn:On.
   + assert (Nonneg:0<=Policy.descriptor (mem e) (regs e 7%nat) (BatchWindow.row e j) 24)
       by apply (proj1 (ByteRanges.read_word_bound _ _ (proj2(proj2(Return.initial_cpu _ Place))))).
     split;[split;[exact Nonneg|apply (Audit.sha_lengths _ _ _ Layout _ I),(proj1(Flags _ J)),On]|
       apply Source;[exact Nonneg|exact (conj Size Away)]].
   + split;[lia|split;[|now left]];unfold MemoryGeometry.fits64 in *.
     pose proof (ByteRanges.read_word_bound (mem e) (regs e 7%nat+40*Z.of_nat(BatchWindow.row e j)+16)
       (proj2(proj2(Return.initial_cpu _ Place)))) as Addr;unfold Policy.descriptor,BitWords.word64 in *;lia.
Qed.
End Iteration.
