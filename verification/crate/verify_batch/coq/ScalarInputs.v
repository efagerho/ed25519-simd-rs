From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.WordSemantics sym.regions.WordBounds sym.cursors.LinkedCalls
 sym.cursors.LinkedRun sym.cursors.MappedFetch sym.regions.ByteMemory sym.regions.FlatMemory sym.regions.MemoryGeometry core.theory.WriteTrace.
From Ed25519Simd.SignatureScalar Require Object ObjectBytes OrderBytes Audit Program.
From Curve25519 Require Import Scalar.
From ProofArithmetic Require Import Radix.
From Ed25519Simd.VerifyBatch Require Import Policy ScalarReject Digest Rows Return LoadedImage PrepareNative.
From Ed25519Simd.VerifyBatch Require TailCopy PrepareCopies WrapperInputs.
From Ed25519Simd.VerifyBatch Require BatchWindow.
From Ed25519Simd.PrepareChunk Require Dispatch.
Local Open Scope Z_scope.

Definition borrowed e := forall j,(j<Scatter.count e)%nat ->
 let a:=sig_ptr e j in fits64 a 64 /\ (forall x,a<=x<a+64 -> ~writable e x).
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition encoding_ptr e j (sig:bool) :=
 descriptor (mem e) (regs e 7%nat) (BatchWindow.row e j) (if sig then 8 else 0).
Definition matrix e s := PrepareCopies.table_view (mem s) (Rows.frame e+512) (encoding_ptr e).
Definition copy_ready e s := byte_memory (mem s) /\ matrix e s /\
 regs s 3%nat=Return.scratch e /\ regs s 15%nat=Rows.frame e+512 /\ regs s 13%nat=Rows.frame e+768 /\ regs s 12%nat=regs e 8%nat /\ WrapperInputs.layout e (mem s).

Definition recoded e s := 0<=regs s 0%nat<256 /\ forall j,(j<8)%nat ->
 let x:=original_scalar e (BatchWindow.row e j) in let ds:=SignatureScalar.Audit.digits s (scratch e+512) j in
 (Z.testbit (regs s 0%nat) (Z.of_nat j)=true <-> x<L) /\
 (if x <? L then Forall (fun d=> -8<=d<8) ds /\ number 16 ds=x else ds=repeat 0 64).

Definition code := SignatureScalar.ObjectBytes.symbol_bytes.
Definition size := Z.of_nat (length code).
Lemma scalar_in pol : In (PrepareNative.scalar,code) (children pol).
Proof. apply in_or_app;left;right;left;reflexivity. Qed.
Lemma order_in pol : In (OrderBytes.address,OrderBytes.symbol_bytes) (children pol).
Proof. apply in_or_app;left;do 2 right;left;reflexivity. Qed.

Lemma call_inputs pol bias e child top :
 LoadedImage.environment pol bias e -> accounted e (writable e) child ->
 sp e-1200<=top<=sp e-1000 ->
 regs(machine child) 7%nat=scratch e+512 -> regs(machine child) 6%nat=top-104 ->
 regs(machine child) 4%nat=top-112 -> borrowed e -> (0<BatchWindow.remaining e)%nat ->
 (forall j,(j<8)%nat -> SignatureScalar.Audit.ptr (machine child) j=word(32+sig_ptr e (BatchWindow.row e j))) ->
 SignatureScalar.Audit.placement (machine child) (bias+PrepareNative.scalar) size (bias+OrderBytes.address) /\
 MappedFetch.mapped (mem(machine child)) (bias+OrderBytes.address) OrderBytes.symbol_bytes /\
 (forall j,(j<8)%nat -> SignatureScalar.Audit.scalar (machine child) j=original_scalar e (BatchWindow.row e j)).
Proof.
 intros Site Prev Top Dst Src SP Borrow Full Ptr;pose proof Site as [Place Image].
 assert (Pointers: forall j,(j<8)%nat -> SignatureScalar.Audit.ptr (machine child) j=sig_ptr e (BatchWindow.row e j)+32).
 { intros j J;rewrite Ptr by exact J;destruct (Borrow _ (BatchWindow.live_row e j Full)) as [[Lo Hi] _].
   rewrite word_fits by (unfold word64;lia);ring. }
 assert (Source:forall a n, 0<n -> fits64 a n ->
   (forall x,a<=x<a+n -> ~writable e x) -> SignatureScalar.Audit.source (machine child) a n).
 { intros a n N Fit Away;split;[exact Fit|]. rewrite Dst;apply ByteRanges.disjoint_of_exclusion;[lia|exact N|].
   intros x X In;apply (Away x X);right;left;unfold span;lia. }
 assert (Code: forall a bytes, In (a,bytes) (children pol) -> 0<Z.of_nat(length bytes) ->
   SignatureScalar.Audit.source (machine child) (bias+a) (Z.of_nat(length bytes))).
 { intros a bytes I N;apply Source;[exact N|exact (proj1(symbols _ _ _ _ Image _ _ I))|].
   intros x X;apply (immutable _ _ _ _ Image);left;exists a,bytes;auto. }
 destruct (stack_ok _ Place) as [[Lo Hi] _].
 assert (P:SignatureScalar.Audit.placement (machine child) (bias+PrepareNative.scalar) size (bias+OrderBytes.address)).
 { constructor.
   - rewrite Dst;destruct(scratch_ok _ Place) as [[SL SH] _];unfold fits64;lia.
   - exact (Code _ _ (scalar_in _) ltac:(vm_compute;reflexivity)).
   - exact (Code _ _ (order_in _) ltac:(vm_compute;reflexivity)).
   - rewrite Src;split;[unfold fits64;lia|rewrite Dst;destruct(scratch_stack _ Place);unfold disjoint;lia].
   - intros j J;rewrite Pointers by exact J;destruct (Borrow _ (BatchWindow.live_row e j Full)) as [[A U] K].
     apply Source;[lia|unfold fits64;lia|intros x X;apply K;lia].
   - rewrite SP;split;[unfold fits64;lia|rewrite Dst;destruct(scratch_stack _ Place);unfold disjoint;lia].
   - rewrite SP;lia. }
 assert (Literal: MappedFetch.mapped (mem(machine child)) (bias+OrderBytes.address) OrderBytes.symbol_bytes).
 { eapply image_after;[exact Prev|exact (proj2(symbols _ _ _ _ Image _ _ (order_in _)))|].
   intros x X;apply (immutable _ _ _ _ Image);left;eexists _,_;split;[apply order_in|exact X]. }
 split;[exact P|split;[exact Literal|]]. intros j J.
 unfold SignatureScalar.Audit.scalar;rewrite Pointers by exact J;unfold original_scalar,read_input;cbn [s_bytes].
   rewrite read_octets by exact (proj2 (proj2 (initial_cpu _ Place)));fold (sig_ptr e (BatchWindow.row e j)).
   apply preserved_read with (outside:=fun x=>~writable e x).
   - destruct Prev as [W M];intros x X;rewrite M;apply (WriteTrace.frame _ _ W),X.
   - intros k K;change (0<=k<32) in K;destruct (Borrow _ (BatchWindow.live_row e j Full)) as [_ Away];apply Away;lia.
Qed.

Theorem from_call pol bias e child masks top ip s :
 LoadedImage.environment pol bias e -> accounted e (writable e) child ->
 well_formed (machine child) -> sp e-1200<=top<=sp e-1000 ->
 regs(machine child) 7%nat=scratch e+512 -> regs(machine child) 6%nat=top-104 ->
 regs(machine child) 4%nat=top-112 -> borrowed e -> (0<BatchWindow.remaining e)%nat ->
 (forall j,(j<8)%nat -> SignatureScalar.Audit.ptr (machine child) j=word(32+sig_ptr e (BatchWindow.row e j))) ->
 SignatureScalar.Program.run PrepareNative.scalar size OrderBytes.address bias (machine child) masks=(ip,s) ->
 byte_memory (mem s) /\ recoded e s.
Proof.
 intros Site Prev Words Top Dst Src SP Borrow Full Ptr Run.
 destruct (call_inputs pol bias e child top Site Prev Top Dst Src SP Borrow Full Ptr) as [P [Literal Original]].
 pose proof (SignatureScalar.Audit.returns_correct _ _ _ _ SignatureScalar.Object.assembled_signature_scalar_correct
     bias (machine child) masks P Words Literal) as [_ H]. fold code in H;fold size PrepareNative.scalar in H.
 rewrite Run in H;destruct H as [_ [_ [_ [_ [Bytes [Mask Result]]]]]]. split;[exact Bytes|split;[exact Mask|]].
 intros j J;specialize(Result j J);cbv zeta in Result|-*;rewrite Dst in Result.
 now rewrite (Original j J) in Result.
Qed.

Lemma zero_rejects pol e s : recoded e s -> regs s 0%nat mod 2^32=0 ->
 forall j,(j<8)%nat -> (j<BatchWindow.remaining e)%nat -> ~signature_accepts pol (read_input (mem e) (regs e 7%nat) (BatchWindow.first+j)).
Proof.
 intros [Mask Bits] Zero j J Live [Valid _]. rewrite Z.mod_small in Zero by lia.
 change (original_scalar e (BatchWindow.first+j)<L) in Valid;specialize (Bits j J);rewrite BatchWindow.own_row in Bits by exact Live.
 apply (proj2 (proj1 Bits)) in Valid.
 rewrite Zero,Z.bits_0 in Valid;discriminate.
Qed.

(* The caller can select the early-return case directly from its input bytes,
   before constructing any CPU inside the assembly. *)
Definition noncanonical_chunk e := forall j,(j<BatchWindow.active e)%nat ->
 L<=original_scalar e (BatchWindow.first+j).
Lemma canonical_lane e : ~noncanonical_chunk e ->
 exists j,(j<BatchWindow.active e)%nat /\ original_scalar e (BatchWindow.first+j)<L.
Proof.
 intro NotAll;set (eligible:=fun j=>original_scalar e (BatchWindow.first+j)<?L).
 destruct (existsb eligible (seq 0 (BatchWindow.active e))) eqn:E.
 - apply existsb_exists in E as [j [In Test]];apply in_seq in In;exists j.
   split;[lia|apply Z.ltb_lt,Test].
 - exfalso;apply NotAll;intros j J;apply Z.ltb_ge.
   change (eligible j=false);destruct (eligible j) eqn:Test;[|reflexivity].
   assert (Found:existsb eligible (seq 0 (BatchWindow.active e))=true).
   { apply existsb_exists;exists j;split;[apply in_seq;lia|exact Test]. }
   congruence.
Qed.
Lemma zero_iff e s : (0<BatchWindow.remaining e)%nat -> recoded e s ->
 regs s 0%nat mod 2^32=0 <-> noncanonical_chunk e.
Proof.
 intros Live [Mask Bits];rewrite Z.mod_small by lia;split.
 - intros Zero j J;specialize(Bits j ltac:(unfold BatchWindow.active in J;lia));rewrite BatchWindow.own_row in Bits by (unfold BatchWindow.active in J;lia).
   destruct Bits as [[_ Valid] _];destruct (Z_lt_ge_dec (original_scalar e (BatchWindow.first+j)) L);[|lia].
   apply Valid in l;rewrite Zero,Z.bits_0 in l;discriminate.
 - intro Bad;destruct (Z.eq_dec (regs s 0%nat) 0);[assumption|].
   destruct (proj1 (PrepareChunk.Dispatch.flag_nonzero _ Mask) n) as [j [J Bit]].
   change (Z.testbit (regs s 0%nat) (Z.of_nat j)=true) in Bit;apply (proj1 (proj1(Bits j J))) in Bit.
   specialize (Bad (Nat.min j (BatchWindow.remaining e-1)) ltac:(unfold BatchWindow.active;lia)).
   change (original_scalar e (BatchWindow.first+Nat.min j (BatchWindow.remaining e-1))<L) in Bit;lia.
Qed.
End Iteration.

Lemma mask_zero {w:BatchWindow.t} e s : (0<BatchWindow.remaining e)%nat ->
 recoded e s -> all_noncanonical e -> regs s 0%nat mod 2^32=0.
Proof.
 intros Live [Byte Bits] Bad. assert (Zero:regs s 0%nat=0).
 { apply Z.bits_inj;intros k;rewrite Z.bits_0. destruct (Z_lt_ge_dec k 0) as [Neg|Pos];
     [apply Z.testbit_neg_r,Neg|].
   destruct (Z_lt_ge_dec k 8) as [Low|High].
   - destruct (Z.testbit (regs s 0%nat) k) eqn:Bit;[|reflexivity].
     pose proof (proj1 (proj1 (Bits (Z.to_nat k) ltac:(lia)))) as Canon.
     rewrite Z2Nat.id in Canon by lia;specialize (Canon Bit).
     specialize (Bad _ (BatchWindow.live_row e (Z.to_nat k) Live));lia.
   - replace (regs s 0%nat) with (regs s 0%nat mod 2^8) by (apply Z.mod_small,Byte).
     apply Z.mod_pow2_bits_high;lia. }
 now rewrite Zero.
Qed.
