(* The decoder from its entry to the CALL of the finish subroutine, proved on
   the core machine: the prologue, both setups, the exponentiation call into
   pow2 under its core contract, and the reload before the first finish. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Images Symbolic SysV.
From Machine.core.theory Require Permissions BitWords.
From Machine Require sym.regions.RegionAccess sym.regions.FlatMemory.
From Curve25519 Require Import Radix51 Radix51Digits DecompressionRadix51.
From Ed25519Simd.Decode Require Decode NativeProduct FieldLiterals DecoderBytes HelperBytes ProductAccess Unpack PowAddress.
From Ed25519Simd.VerifyBatch Require Import DecoderCalls SetupNative.
From Ed25519Simd.VerifyBatch Require DecoderInputAccess DecoderSetupAccess.
From Ed25519Simd.Pow2 Require Audit Object ObjectBytes Pow2Spec Pow2Memory Pow2ABI.
From Ed25519Simd Require Wide51.
From Curve25519.group Require Decompression.
Import ListNotations. Local Open Scope Z_scope.
Local Notation kernel:=NativeProduct.kernel.
Local Notation code:=DecoderBytes.symbol_bytes.
Local Notation d:=DecoderBytes.address.
Local Notation h:=HelperBytes.address.

Local Notation raw:=ObjectBytes.symbol_bytes.
(* The decoder, the field helper and pow2 as linked. *)
Definition linked:=images++[(PowAddress.address,raw)].
Lemma pow_in : In (PowAddress.address,raw) linked.
Proof. apply in_or_app;right;left;reflexivity. Qed.

Definition prologue_block:=Eval vm_compute in SetupNative.block 0 15.
Definition test_block:=Eval vm_compute in SetupNative.block 73 3.
Definition select_block:=Eval vm_compute in SetupNative.block 82 3.
Definition power_block:=Eval vm_compute in SetupNative.block 101 5.
Definition reload_block:=Eval vm_compute in SetupNative.block 126 5.
Definition finish_block:=Eval vm_compute in SetupNative.block 176 3.
Lemma blocks : decode_block 15 [(0,code)] 0=Some prologue_block /\ decode_block 3 [(0,code)] 73=Some test_block /\
 decode_block 3 [(0,code)] 82=Some select_block /\ decode_block 5 [(0,code)] 101=Some power_block /\
 decode_block 5 [(0,code)] 126=Some reload_block /\ decode_block 3 [(0,code)] 176=Some finish_block.
Proof. vm_compute;repeat split. Qed.

(* The decoder's frame below the five saved registers, 64-byte aligned. *)
Definition frame_top stack:=stack-40-(stack-40) mod 64-640.
Lemma land_align x : 0<=x<2^64 -> w64 (Z.land x (-64))=x-x mod 64.
Proof.
 intro X;assert (E:Z.land x (-64)=x-x mod 64).
 { apply Z.bits_inj;intro n;destruct (Z_lt_ge_dec n 0);[rewrite !Z.testbit_neg_r by lia;reflexivity|].
   replace (x-x mod 64) with (Z.shiftl (Z.shiftr x 6) 6).
   - rewrite Z.land_spec,Z.shiftl_spec by lia;destruct (Z_lt_ge_dec n 6).
     + rewrite (Z.testbit_neg_r _ (n-6)) by lia;change (-64) with (Z.lnot 63);rewrite Z.lnot_spec by lia.
       change 63 with (Z.ones 6);rewrite Z.ones_spec_low by lia;apply andb_false_r.
     + rewrite Z.shiftr_spec by lia;replace (n-6+6) with n by ring;change (-64) with (Z.lnot 63);rewrite Z.lnot_spec by lia.
       change 63 with (Z.ones 6);rewrite Z.ones_spec_high by lia;apply andb_true_r.
   - rewrite Z.shiftl_mul_pow2,Z.shiftr_div_pow2 by lia;pose proof (Z.div_mod x 64 ltac:(lia));change (2^6) with 64;lia. }
 rewrite E;apply w64_small;pose proof (Z.mod_pos_bound x 64 ltac:(lia));pose proof (Z.mod_le x 64 ltac:(lia) ltac:(lia));lia.
Qed.

Lemma apart_ro pol a n b m : (forall x,a<=x<a+n -> writable pol x=false) ->
 (forall x,b<=x<b+m -> writable pol x=true) -> 0<n -> 0<m -> a+n<=b \/ b+m<=a.
Proof.
 intros R W N M;destruct (Z_le_gt_dec (a+n) b);[now left|];destruct (Z_le_gt_dec (b+m) a);[now right|].
 exfalso;specialize (R (Z.max a b) ltac:(lia));specialize (W (Z.max a b) ltac:(lia));congruence.
Qed.

(* The unpacked limbs and the sign of an encoding depend on its 32 bytes only. *)
Lemma qword_same s s' a n j : (forall x,a<=x<a+256 -> byte s x=byte s' x) -> (n<4)%nat -> (j<8)%nat ->
 Unpack.qword (byte s) a n j=Unpack.qword (byte s') a n j.
Proof.
 intros E N J;unfold Unpack.qword;rewrite Unpack.transpose_ok by lia.
 change (load 8 s (a+8*Z.of_nat (4*j+n))=load 8 s' (a+8*Z.of_nat (4*j+n))).
 symmetry;apply SetupNative.load_same;intros x X;symmetry;apply E;lia.
Qed.
Lemma unpack_same s s' a j : (forall x,a<=x<a+256 -> byte s x=byte s' x) -> (j<8)%nat ->
 Unpack.unpack (byte s) a j=Unpack.unpack (byte s') a j.
Proof.
 intros E J;unfold Unpack.unpack;cbv beta zeta.
 rewrite !(qword_same s s' a _ j E) by lia;reflexivity.
Qed.
Lemma sign_same s s' a j : (forall x,a<=x<a+256 -> byte s x=byte s' x) -> (j<8)%nat ->
 Unpack.sign (byte s) a j=Unpack.sign (byte s') a j.
Proof. intros E J;unfold Unpack.sign;rewrite (qword_same s s' a 3 j E) by lia;reflexivity. Qed.

(* The bounds and values pow2 states for the two halves of its output. *)
Lemma power_values s t u inp outp (sig:bool) j y : (j<8)%nat ->
 (forall x,outp<=x<outp+640 -> byte u x=byte t x) ->
 Pow2Spec.pow2_spec (ByteRanges.buffer_words (byte s) inp) (ByteRanges.buffer_words (byte s) (inp+1280))
   (ByteRanges.buffer_words (byte t) outp) ->
 (forall (side:bool) i k,(i<5)%nat -> (k<8)%nat -> 0<=load 8 s (inp+(if side then 1280 else 0)+64*Z.of_nat i+8*Z.of_nat k)<split) ->
 (forall i,(i<5)%nat -> load 8 s (inp+(if sig then 1280 else 0)+64*Z.of_nat i+8*Z.of_nat j)=Decode.uv kernel y i) ->
 let w i:=load 8 u (outp+(if sig then 320 else 0)+64*Z.of_nat i+8*Z.of_nat j) in
 squared w /\ Decode.value w=Decompression.power (Decode.value (Decode.uv kernel y)) Decompression.exponent.
Proof.
 intros J Same Spec Bd Uv w.
 assert (Cell:forall s b i k,Wide51.cell (ByteRanges.buffer_words (byte s) b) i k=load 8 s (b+64*Z.of_nat i+8*Z.of_nat k)).
 { intros s0 b i k;unfold Wide51.cell,ByteRanges.buffer_words;change (ByteRanges.read_word (byte s0)) with (load 8 s0).
   f_equal;lia. }
 destruct (Spec ltac:(intros i k I K;rewrite !Cell;split;
     [generalize (Bd false i k I K)|generalize (Bd true i k I K)];cbn [Z.add];rewrite ?Z.add_0_r;auto) sig j J)
   as [Bounds Value].
 assert (W:forall i,(i<5)%nat -> w i=Wide51.cell (ByteRanges.buffer_words (byte t) outp) ((if sig then 5 else 0)+i) j).
 { intros i I;rewrite Cell;unfold w;rewrite (SetupNative.load_same t u) by (intros x X;apply Same;destruct sig;lia).
   f_equal;destruct sig;lia. }
 split.
 - intros i I;specialize (Bounds i I);rewrite <-W in Bounds by exact I.
   destruct i as [|[|[|[|[|i]]]]];try lia;cbn in Bounds|-*;lia.
 - unfold Decode.value;change (pack w) with (limbs w);rewrite (limbs_ext w (fun i=>Wide51.cell (ByteRanges.buffer_words (byte t) outp) ((if sig then 5 else 0)+i) j) W).
   rewrite <-Decompression.pow_value by (vm_compute;discriminate).
   assert (F:Wide51.field_at (if sig then ByteRanges.buffer_words (byte s) (inp+1280) else ByteRanges.buffer_words (byte s) inp) 0 j=
     pack (Decode.uv kernel y)).
   { unfold Wide51.field_at,pack;apply limbs_ext;intros i I;rewrite <-Uv by exact I.
     destruct sig;rewrite Cell;f_equal;lia. }
   rewrite <-F;apply PrimeField.residue_eq;exact Value.
Qed.

Section Pair.
Variables (bias stack base src:Z) (pol:policy).
Local Notation o:=(bias+d).
Local Notation T:=(frame_top stack).
Hypotheses (ro_linked:readonly bias linked pol) (code_aligned:(bias+d) mod 64=0) (base_aligned:base mod 64=0) (stack_fit:4096<=stack<2^64) (base_fit:0<=base /\ base+2560<2^64)
 (src_fit:0<=src /\ src+512<2^64)
 (write_stack:forall x,stack-4096<=x<stack -> writable pol x=true)
 (apart:base+2560<=stack-4096 \/ stack<=base)
 (write_point:forall x,base<=x<base+2560 -> writable pol x=true)
 (src_below:src+512<=base) (src_apart:src+512<=stack-4096 \/ stack<=src).
Local Lemma ro : readonly bias images pol.
Proof. intros a bs I;apply ro_linked,in_or_app;now left. Qed.
Local Lemma linked_images c : images_ok bias linked c -> images_ok bias images c.
Proof. intros M a bs I;apply M,in_or_app;now left. Qed.
Local Lemma after_linked perm c u n : images_ok bias linked c -> G.run perm pol n c=Some u -> images_ok bias linked u.
Proof. intros M Run;exact (images_after _ _ _ _ _ _ ro_linked M (Permissions.run_erases _ _ _ _ _ Run)). Qed.

Local Lemma decoder c : images_ok bias images c -> loaded c o code /\ (0<=o /\ o+Z.of_nat(length code)<=2^64).
Proof. intro M;destruct (M _ _ (or_introl eq_refl)) as [Map Fit];exact (conj Map Fit). Qed.
Local Lemma code_ro j : (j<length code)%nat -> writable pol (o+Z.of_nat j)=false.
Proof. apply (ro _ _ (or_introl eq_refl)). Qed.
Local Lemma code_length : Z.of_nat (length code)=2984.
Proof. reflexivity. Qed.
Local Lemma image_apart a bs : In (a,bs) images -> 0<Z.of_nat(length bs) ->
 bias+a+Z.of_nat(length bs)<=stack-4096 \/ stack<=bias+a.
Proof.
 intros I L;replace stack with (stack-4096+4096) at 2 by ring.
 apply apart_ro with (pol:=pol);[|intros x X;apply write_stack;lia|lia|lia].
 intros x X;replace x with (bias+a+Z.of_nat (Z.to_nat (x-(bias+a)))) by lia;apply (ro _ _ I);lia.
Qed.
Local Lemma frame_bounds : stack-743<=T<=stack-680 /\ T mod 64=0.
Proof. unfold frame_top;pose proof (Z.mod_pos_bound (stack-40) 64 ltac:(lia));split;[lia|].
 rewrite Zminus_mod,(Zminus_mod (stack-40)),Z.mod_mod by lia;rewrite Z.sub_diag;reflexivity. Qed.

(* 0: the saved registers, the frame, the constants and the first setup call. *)
Lemma prologue c : images_ok bias images c -> rip c=w64(o+0) -> reg c RSP=stack -> reg c RDX=2 ->
 exists t,G.run (DecoderInputAccess.entry bias) pol 15 c=Some t /\ rip t=w64(bias+(d+244)) /\
 reg t RSP=T-8 /\ load 8 t (T-8)=w64(o+73) /\ reg t RBP=stack-8 /\ reg t RBX=reg c RDI /\ reg t R12=2 /\
 (forall r,r<>RSP -> r<>RBP -> r<>RBX -> r<>R12 -> reg t r=reg c r) /\
 load 8 t (stack-8)=reg c RBP /\ load 8 t (stack-16)=reg c RBX /\ load 8 t (stack-24)=reg c R12 /\
 load 8 t (stack-32)=reg c R13 /\ load 8 t (stack-40)=reg c R14 /\
 (forall x,~(stack-40<=x<stack) -> ~(T-8<=x<T) -> byte t x=byte c x) /\
 forall j k,(k<4)%nat -> lane t (28+k) j=FieldLiterals.constant k.
Proof.
 intros M PC SP DX;destruct (decoder c M) as [Map Fit];destruct (M _ _ (or_intror (or_introl eq_refl))) as [Help HFit].
 assert (X:forall j,(j<length code)%nat -> G.executable (DecoderInputAccess.entry bias) (o+Z.of_nat j)=true)
   by (intros;apply DecoderInputAccess.fetch;assumption).
 pose proof code_length as Len.
 assert (HLen:Z.of_nat(length HelperBytes.symbol_bytes)=3656) by reflexivity.
 let displacement:=eval vm_compute in (d-h) in assert (Hd:h=d-displacement) by reflexivity.
 assert (RF:forall x,bias+h+0xde0<=x<bias+h+0xe00 -> G.readable (DecoderInputAccess.entry bias) x=true).
 { intros x Hx;apply RegionAccess.byte_region with (base:=DecoderInputAccess.field bias) (size:=32);
   [now left|unfold DecoderInputAccess.field;lia]. }
 pose proof frame_bounds as [FB FA].
 pose proof (image_apart _ _ (or_intror (or_introl eq_refl)) ltac:(rewrite HLen;lia)) as HS;rewrite HLen in HS.
 pose proof (Z.mod_pos_bound (stack-40) 64 ltac:(lia)) as MB.
 assert (ET:T=stack-40-(stack-40) mod 64-640) by reflexivity.
 symbolic Map Fit code_ro X (proj1 blocks) using aligned.
 all: try (rewrite PC;f_equal;ring).
 all: try (lazymatch goal with |- forall r:gpr,_ => intros r;destruct r;intros;first [exfalso;congruence|reflexivity] end).
 all: try (lazymatch goal with |- forall j,(j<8)%nat -> _ => fail | |- forall j k,(k<4)%nat -> _ => fail
   | |- _ => intros;sym_eval;reflexivity end).
 - rewrite ET;replace (stack-40-(stack-40) mod 64-640-8) with (stack-40-(stack-40) mod 64-648) by ring.
   rewrite load_stored_same;apply w64_small;lia.
 - intros j k K;destruct k as [|[|[|[|k]]]];[| | | |lia];cbn [Nat.add];sym_eval;
   match goal with |- load 8 _ ?a=FieldLiterals.constant ?k =>
     replace a with (bias+h+(0xde0+8*Z.of_nat k)) by (rewrite Hd;cbn [Z.of_nat];ring) end;
   rewrite (literal _ _ _ _ Help) by (cbn [Z.of_nat];lia);vm_compute;reflexivity.
Qed.

Local Lemma glue_x j : (j<length code)%nat -> G.executable (DecoderSetupAccess.glue bias) (o+Z.of_nat j)=true.
Proof. intro J;apply Permissions.within_spec;lia. Qed.

(* 73: the key mask to R13, the signature inputs, and the second setup call. *)
Lemma switch c : images_ok bias images c -> rip c=w64(o+73) -> reg c RSP=T -> reg c R12=2 ->
 reg c RBX=base -> reg c RSI=src -> 0<=reg c RAX<256 ->
 exists t,G.run (DecoderSetupAccess.glue bias) pol 6 c=Some t /\ rip t=w64(bias+(d+244)) /\
 reg t RSP=T-8 /\ load 8 t (T-8)=w64(o+101) /\ reg t R13=reg c RAX /\ reg t RDI=base+1280 /\ reg t RSI=src+256 /\
 (forall r,r<>RSP -> r<>R13 -> r<>RDI -> r<>RSI -> reg t r=reg c r) /\
 (forall x,~(T-8<=x<T) -> byte t x=byte c x) /\ (forall z j,lane t z j=lane c z j).
Proof.
 intros M PC SP N BX SI AX;destruct (decoder c M) as [Map Fit].
 pose proof code_length as Len;pose proof frame_bounds as [FB FA].
 change 6%nat with (3+3)%nat.
 symbolic_then Map Fit code_ro glue_x (proj1 (proj2 blocks)) using aligned.
 intros Run1 Map1.
 symbolic Map1 Fit code_ro glue_x (proj1 (proj2 (proj2 blocks))) using aligned.
 all: try (rewrite PC;f_equal;ring).
 all: try (lazymatch goal with |- forall r:gpr,_ => intros r;destruct r;intros;first [exfalso;congruence|reflexivity] end).
 all: try (lazymatch goal with |- forall j,(j<8)%nat -> _ => fail | |- forall j k,(k<4)%nat -> _ => fail
   | |- _ => intros;sym_eval;reflexivity end).
Qed.

(* 101: the signature mask to R14, the pow2 arguments and the call. *)
Lemma power_call c : images_ok bias images c -> rip c=w64(o+101) -> reg c RSP=T -> reg c RBX=base -> 0<=reg c RAX<256 ->
 exists t,G.run (DecoderSetupAccess.glue bias) pol 5 c=Some t /\ rip t=w64(bias+PowAddress.address) /\
 reg t RSP=T-8 /\ load 8 t (T-8)=w64(o+126) /\ reg t R14=reg c RAX /\ reg t RDX=base+2240 /\ reg t RSI=base+960 /\
 reg t RDI=T /\ (forall r,r<>RSP -> r<>R14 -> r<>RDX -> r<>RSI -> r<>RDI -> reg t r=reg c r) /\
 (forall x,~(T-8<=x<T) -> byte t x=byte c x) /\ (forall z j,lane t z j=lane c z j).
Proof.
 intros M PC SP BX AX;destruct (decoder c M) as [Map Fit].
 pose proof code_length as Len;pose proof frame_bounds as [FB FA].
 symbolic Map Fit code_ro glue_x (proj1 (proj2 (proj2 (proj2 blocks)))) using aligned.
 all: try (rewrite PC;f_equal;ring).
 all: try (lazymatch goal with |- forall r:gpr,_ => intros r;destruct r;intros;first [exfalso;congruence|reflexivity] end).
 all: try (lazymatch goal with |- forall j,(j<8)%nat -> _ => fail | |- forall j k,(k<4)%nat -> _ => fail
   | |- _ => intros;sym_eval;reflexivity end).
 f_equal;unfold PowAddress.address,DecoderBytes.address;lia.
Qed.

(* 126: the constants again and the arguments of the finish call for the key. *)
Lemma resume c : images_ok bias images c -> rip c=w64(o+126) -> reg c RSP=T -> reg c RBX=base -> 0<=reg c R13<256 ->
 exists t,G.run (DecoderInputAccess.entry bias) pol 8 c=Some t /\ rip t=w64(o+185) /\
 reg t RSP=T /\ reg t RDI=base /\ reg t RSI=T /\ reg t R9=reg c R13 /\
 (forall r,r<>RDI -> r<>RSI -> r<>R9 -> reg t r=reg c r) /\
 (forall x,byte t x=byte c x) /\ forall j k,(k<4)%nat -> lane t (28+k) j=FieldLiterals.constant k.
Proof.
 intros M PC SP BX R13;destruct (decoder c M) as [Map Fit];destruct (M _ _ (or_intror (or_introl eq_refl))) as [Help HFit].
 assert (X:forall j,(j<length code)%nat -> G.executable (DecoderInputAccess.entry bias) (o+Z.of_nat j)=true)
   by (intros;apply DecoderInputAccess.fetch;assumption).
 pose proof code_length as Len;pose proof frame_bounds as [FB FA].
 assert (HLen:Z.of_nat(length HelperBytes.symbol_bytes)=3656) by reflexivity.
 let displacement:=eval vm_compute in (d-h) in assert (Hd:h=d-displacement) by reflexivity.
 assert (RF:forall x,bias+h+0xde0<=x<bias+h+0xe00 -> G.readable (DecoderInputAccess.entry bias) x=true).
 { intros x Hx;apply RegionAccess.byte_region with (base:=DecoderInputAccess.field bias) (size:=32);
   [now left|unfold DecoderInputAccess.field;lia]. }
 pose proof (image_apart _ _ (or_intror (or_introl eq_refl)) ltac:(rewrite HLen;lia)) as HS;rewrite HLen in HS.
 change 8%nat with (5+3)%nat.
 symbolic_then Map Fit code_ro X (proj1 (proj2 (proj2 (proj2 (proj2 blocks))))) using aligned.
 intros Run1 Map1.
 symbolic Map1 Fit code_ro X (proj2 (proj2 (proj2 (proj2 (proj2 blocks))))) using aligned.
 all: try (rewrite PC;f_equal;ring).
 all: try (lazymatch goal with |- forall r:gpr,_ => intros r;destruct r;intros;first [exfalso;congruence|reflexivity] end).
 all: try (lazymatch goal with |- forall j,(j<8)%nat -> _ => fail | |- forall j k,(k<4)%nat -> _ => fail
   | |- _ => intros;sym_eval;reflexivity end).
 intros j k K;destruct k as [|[|[|[|k]]]];[| | | |lia];cbn [Nat.add];sym_eval;
 match goal with |- load 8 _ ?a=FieldLiterals.constant ?k =>
   replace a with (bias+h+(0xde0+8*Z.of_nat k)) by (rewrite Hd;cbn [Z.of_nat];ring) end;
 rewrite (literal _ _ _ _ Help) by (cbn [Z.of_nat];lia);vm_compute;reflexivity.
Qed.

(* The exponentiation, from the entry of pow2 to its return, by its core contract. *)
Lemma power loc c : FlatMemory.origin loc 1=base+960 -> FlatMemory.origin loc 2=base+2240 -> FlatMemory.origin loc 3=T ->
 FlatMemory.origin loc 4=T-8-1928 -> FlatMemory.code_base loc=bias+PowAddress.address ->
 images_ok bias linked c -> rip c=w64(bias+PowAddress.address) -> reg c RSP=T-8 -> load 8 c (T-8)=w64(o+126) ->
 reg c RSI=base+960 -> reg c RDX=base+2240 -> reg c RDI=T ->
 exists n t,G.run (Audit.permissions loc raw) pol n c=Some t /\ rip t=w64(o+126) /\ reg t RSP=T /\
 (forall g,In g callee_saved -> reg t g=reg c g) /\
 (forall x,~(T<=x<T+640) -> ~(T-1944<=x<T-16) -> byte t x=byte c x) /\
 Pow2Spec.pow2_spec (ByteRanges.buffer_words (byte c) (base+960)) (ByteRanges.buffer_words (byte c) (base+2240))
   (ByteRanges.buffer_words (byte t) T).
Proof.
 intros O1 O2 O3 O4 CB M PC SP Ret SI DX DI.
 destruct (M _ _ pow_in) as [Map Fit].
 destruct (decoder c (linked_images c M)) as [DMap DFit];pose proof code_length as Len.
 pose proof frame_bounds as [FB FA].
 assert (Size:0<Z.of_nat(length raw)) by (vm_compute;reflexivity).
 assert (Outside:~(PowAddress.address<=d+126<PowAddress.address+Z.of_nat(length raw))) by
   (vm_compute;intuition discriminate).
 assert (RIP:rip c=bias+PowAddress.address) by (rewrite PC;apply w64_small;lia).
 assert (Code:bias+PowAddress.address+Z.of_nat(length raw)<=stack-4096 \/ stack<=bias+PowAddress.address).
 { replace stack with (stack-4096+4096) at 2 by ring.
   apply apart_ro with (pol:=pol);[|intros x X;apply write_stack;lia|lia|lia].
   intros x X;replace x with (bias+PowAddress.address+Z.of_nat (Z.to_nat (x-(bias+PowAddress.address)))) by lia.
   apply (ro_linked _ _ pow_in);lia. }
 assert (Valid:Pow2Memory.valid_placement (Audit.placement c) (Z.of_nat (length raw))).
 { cbv [Pow2Memory.valid_placement Pow2Memory.entry_rsp Audit.placement FlatMemory.origin FlatMemory.code_base FlatMemory.caller_pc
     Pow2ABI.input_a Pow2ABI.input_b Pow2ABI.output Pow2ABI.stack MemoryGeometry.fits64 ByteRanges.disjoint].
   rewrite SI,DX,DI,SP,RIP,Ret,w64_small by lia.
   assert (A16:(T-8) mod 16=8).
   { replace (T-8) with (8+(T/64*4-1)*16) by (pose proof (Z.div_mod T 64 ltac:(lia));lia).
     rewrite Z.mod_add by lia;reflexivity. }
   rewrite Z.sub_add.
   repeat split;lia. }
 destruct (Audit.core_return _ Object.assembled_symbol_correct c ltac:(rewrite RIP;exact Map) Valid)
   as (k & t & Run & (Back & Top & Saved) & Spec).
 assert (Out:forall x,writable (Audit.policy (Audit.placement c)) x=true <-> T<=x<T+640 \/ T-1944<=x<T-16).
 { intro x;unfold Audit.policy,Audit.placement,Pow2Memory.entry_rsp;cbn.
   change (((reg c RDI <=? x) && (x <? reg c RDI+640)) || ((reg c RSP-1928+1928-1936 <=? x) && (x <? reg c RSP-1928+1928-8))=true <->
     T<=x<T+640 \/ T-1944<=x<T-16).
   rewrite SP,DI,orb_true_iff,!andb_true_iff,!Z.leb_le,!Z.ltb_lt;lia. }
 assert (Regions:Audit.regions (Audit.placement c)=Audit.regions loc).
 { cbv [Audit.regions Pow2Memory.entry_rsp Pow2ABI.input_a Pow2ABI.input_b Pow2ABI.output Pow2ABI.stack].
   rewrite O1,O2,O3,O4;cbn [Audit.placement FlatMemory.origin];rewrite SI,DX,DI,SP;reflexivity. }
 exists k,t;split.
 - eapply Permissions.run_weaken;[| | |exact Run].
   + intros x X;apply Out in X;apply write_stack;lia.
   + intros x X;unfold Audit.permissions,RegionAccess.permissions in *;cbn [G.executable Audit.placement FlatMemory.code_base] in *.
     rewrite CB,<-RIP;exact X.
   + intros x X;unfold Audit.permissions,RegionAccess.permissions in *;cbn [G.readable] in *;rewrite <-Regions;exact X.
 - split;[rewrite Back,SP;exact Ret|split;[rewrite Top,SP;replace (T-8+8) with T by ring;apply w64_small;lia|split]].
   + intros g G;apply Saved,SysV.saved_number,G.
   + split;[intros x A B;apply (run_outside _ _ _ _ _ Run);destruct (writable _ x) eqn:E;[apply Out in E;lia|reflexivity]|].
     rewrite SI,DX,DI in Spec;exact Spec.
Qed.

Local Notation point sig:=(base+(if sig:bool then 1280 else 0)).
Local Notation source sig:=(src+(if sig:bool then 256 else 0)).

(* From the decoder entry to the CALL of the finish subroutine for the key:
   both points are set up, pow2 has stored both powers, the constants are
   loaded again, and the arguments of the call are in place. *)
Theorem to_finish perm loc c :
 covers perm (DecoderInputAccess.entry bias) -> covers perm (DecoderSetupAccess.glue bias) ->
 (forall sig,covers perm (DecoderInputAccess.encoding bias (source sig))) ->
 (forall sig,covers perm (DecoderSquareAccess.permissions bias (point sig) (T-8))) ->
 (forall sig,covers perm (DecoderSetupAccess.permissions bias (point sig) (T-8))) ->
 covers perm (Audit.permissions loc raw) ->
 FlatMemory.origin loc 1=base+960 -> FlatMemory.origin loc 2=base+2240 -> FlatMemory.origin loc 3=T ->
 FlatMemory.origin loc 4=T-8-1928 -> FlatMemory.code_base loc=bias+PowAddress.address ->
 images_ok bias linked c -> rip c=w64(o+0) -> reg c RSP=stack -> reg c RDI=base -> reg c RSI=src -> reg c RDX=2 ->
 exists n t,G.run perm pol n c=Some t /\ rip t=w64(o+185) /\ reg t RSP=T /\
 reg t RDI=base /\ reg t RSI=T /\ reg t RBX=base /\ reg t R12=2 /\ reg t RBP=stack-8 /\ reg t R15=reg c R15 /\
 reg t R9=reg t R13 /\ 0<=reg t R13<256 /\ 0<=reg t R14<256 /\
 load 8 t (stack-8)=reg c RBP /\ load 8 t (stack-16)=reg c RBX /\ load 8 t (stack-24)=reg c R12 /\
 load 8 t (stack-32)=reg c R13 /\ load 8 t (stack-40)=reg c R14 /\
 (forall j k,(k<4)%nat -> lane t (28+k) j=FieldLiterals.constant k) /\
 (forall x,~(base<=x<base+2560) -> ~(T-1944<=x<stack) -> byte t x=byte c x) /\
 forall (sig:bool) j,(j<8)%nat ->
  let y:=Unpack.unpack (byte c) (source sig) j in
  let w i:=load 8 t (T+(if sig then 320 else 0)+64*Z.of_nat i+8*Z.of_nat j) in
  Z.testbit (reg t (if sig then R14 else R13)) (Z.of_nat j)=Unpack.sign (byte c) (source sig) j /\
  split_field y /\ squared w /\ Decode.value w=Decompression.power (Decode.value (Decode.uv kernel y)) Decompression.exponent /\
  forall i,(i<5)%nat -> load 8 t (point sig+64*Z.of_nat i+8*Z.of_nat j)=u_digits (Decode.yy kernel y) i /\
   load 8 t (point sig+320+64*Z.of_nat i+8*Z.of_nat j)=y i /\
   load 8 t (point sig+640+64*Z.of_nat i+8*Z.of_nat j)=v_digits (Decode.yy kernel y) i /\
   load 8 t (point sig+960+64*Z.of_nat i+8*Z.of_nat j)=Decode.uv kernel y i.
Proof.
 intros Ce Cg Cw Cs Cu Cp O1 O2 O3 O4 CB M0 PC0 SP0 DI0 SI0 DX0.
 pose proof frame_bounds as [FB FA].
 assert (Ws:forall x,T-8-24<=x<T-8 -> writable pol x=true) by (intros x X;apply write_stack;lia).
 assert (TF:0<=T-8-24 /\ T-8+8<2^64) by lia.
 (* 0 *)
 destruct (prologue c (linked_images c M0) PC0 SP0 DX0)
   as (s1 & X1 & PC1 & SP1 & Ret1 & BP1 & BX1 & N1 & G1 & S8 & S16 & S24 & S32 & S40 & B1 & K1).
 pose proof (after_linked _ _ _ _ M0 X1) as M1.
 (* 244, key *)
 destruct (SetupNative.setup bias (T-8) (base+0) (src+0) pol ro code_aligned ltac:(rewrite Z.add_0_r;exact base_aligned)
   ltac:(lia) ltac:(lia) TF ltac:(lia)
   ltac:(intros x X;apply write_point;lia) Ws perm s1 (Cw false) (Cs false) (Cu false) (linked_images _ M1)
   ltac:(rewrite PC1;f_equal;ring) SP1 ltac:(rewrite G1,Z.add_0_r by discriminate;exact DI0) ltac:(rewrite G1,Z.add_0_r by discriminate;exact SI0) K1)
   as (n2 & s2 & X2 & PC2 & SP2 & G2 & K2 & AX2 & B2 & V2).
 pose proof (after_linked _ _ _ _ M1 X2) as M2.
 assert (Ex:forall x,~(base<=x<base+2560) -> ~(T-1944<=x<stack) -> byte s1 x=byte c x) by (intros;apply B1;lia).
 (* 73 *)
 destruct (switch s2 (linked_images _ M2) ltac:(rewrite PC2;exact Ret1) ltac:(rewrite SP2;ring)
   ltac:(rewrite G2 by discriminate;exact N1) ltac:(rewrite G2,BX1 by discriminate;exact DI0)
   ltac:(rewrite G2,G1 by discriminate;exact SI0) AX2)
   as (s3 & X3 & PC3 & SP3 & Ret3 & R13_3 & DI3 & SI3 & G3 & B3 & L3).
 pose proof (after_linked _ _ _ _ M2 X3) as M3.
 (* 244, signature *)
 destruct (SetupNative.setup bias (T-8) (base+1280) (src+256) pol ro code_aligned
   ltac:(apply aligned_plus;[exact base_aligned|reflexivity]) ltac:(lia) ltac:(lia) TF ltac:(lia)
   ltac:(intros x X;apply write_point;lia) Ws perm s3 (Cw true) (Cs true) (Cu true) (linked_images _ M3)
   ltac:(rewrite PC3;f_equal;ring) SP3 DI3 SI3 ltac:(intros j k K;rewrite L3;exact (K2 j k K)))
   as (n4 & s4 & X4 & PC4 & SP4 & G4 & K4 & AX4 & B4 & V4).
 pose proof (after_linked _ _ _ _ M3 X4) as M4.
 assert (BX4:reg s4 RBX=base) by (rewrite G4,G3,G2,BX1 by discriminate;exact DI0).
 (* 101 *)
 destruct (power_call s4 (linked_images _ M4) ltac:(rewrite PC4;exact Ret3) ltac:(rewrite SP4;ring) BX4 AX4)
   as (s5 & X5 & PC5 & SP5 & Ret5 & R14_5 & DX5 & SI5 & DI5 & G5 & B5 & L5).
 pose proof (after_linked _ _ _ _ M4 X5) as M5.
 (* pow2 *)
 destruct (power loc s5 O1 O2 O3 O4 CB M5 PC5 SP5 Ret5 SI5 DX5 DI5) as (n6 & s6 & X6 & PC6 & SP6 & G6 & B6 & Spec).
 pose proof (after_linked _ _ _ _ M5 X6) as M6.
 assert (Saved:forall g,g<>RSP -> g<>RAX -> g<>R8 -> g<>R13 -> g<>R14 -> g<>RDI -> g<>RSI -> g<>RDX ->
   In g callee_saved -> reg s6 g=reg s1 g).
 { intros g A B C D E F H I In;rewrite G6 by exact In;rewrite G5,G4,G3,G2 by assumption;reflexivity. }
 assert (R13_6:reg s6 R13=reg s2 RAX) by (rewrite G6 by (cbn;tauto);rewrite G5,G4 by discriminate;exact R13_3).
 assert (R14_6:reg s6 R14=reg s4 RAX) by (rewrite G6 by (cbn;tauto);exact R14_5).
 (* 126 *)
 destruct (resume s6 (linked_images _ M6) PC6 SP6 ltac:(rewrite Saved by (discriminate || cbn;tauto);rewrite BX1;exact DI0)
   ltac:(rewrite R13_6;exact AX2))
   as (t & X7 & PC7 & SP7 & DI7 & SI7 & R9_7 & G7 & B7 & K7).
 exists (15+(n2+(6+(n4+(5+(n6+8))))))%nat,t;split.
 { refine (Permissions.run_append _ _ _ _ _ _ _ (covered _ _ _ _ _ _ Ce X1) _).
   refine (Permissions.run_append _ _ _ _ _ _ _ X2 _).
   refine (Permissions.run_append _ _ _ _ _ _ _ (covered _ _ _ _ _ _ Cg X3) _).
   refine (Permissions.run_append _ _ _ _ _ _ _ X4 _).
   refine (Permissions.run_append _ _ _ _ _ _ _ (covered _ _ _ _ _ _ Cg X5) _).
   refine (Permissions.run_append _ _ _ _ _ _ _ (covered _ _ _ _ _ _ Cp X6) _).
   exact (covered _ _ _ _ _ _ Ce X7). }
 assert (Later:forall x,~(base<=x<base+2560) -> ~(T-1944<=x<T+640) -> byte t x=byte s1 x).
 { intros x P S;rewrite B7,B6,B5,B4,B3,B2 by lia;reflexivity. }
 assert (Rt:forall g,g<>RSP -> g<>RAX -> g<>R8 -> g<>R13 -> g<>R14 -> g<>RDI -> g<>RSI -> g<>RDX -> g<>R9 ->
   In g callee_saved -> reg t g=reg s1 g).
 { intros g A B C D E F H I J In;rewrite G7 by assumption;apply Saved;assumption. }
 split;[exact PC7|split;[exact SP7|split;[exact DI7|split;[exact SI7|]]]].
 split;[rewrite Rt by (discriminate || cbn;tauto);rewrite BX1;exact DI0|].
 split;[rewrite Rt by (discriminate || cbn;tauto);exact N1|].
 split;[rewrite Rt by (discriminate || cbn;tauto);exact BP1|].
 split;[rewrite Rt by (discriminate || cbn;tauto);rewrite G1 by discriminate;reflexivity|].
 split;[rewrite R9_7,G7 by discriminate;reflexivity|].
 split;[rewrite G7,R13_6 by discriminate;exact AX2|].
 split;[rewrite G7,R14_6 by discriminate;exact AX4|].
 split;[rewrite (SetupNative.load_same s1 t) by (intros x X;apply Later;lia);exact S8|].
 split;[rewrite (SetupNative.load_same s1 t) by (intros x X;apply Later;lia);exact S16|].
 split;[rewrite (SetupNative.load_same s1 t) by (intros x X;apply Later;lia);exact S24|].
 split;[rewrite (SetupNative.load_same s1 t) by (intros x X;apply Later;lia);exact S32|].
 split;[rewrite (SetupNative.load_same s1 t) by (intros x X;apply Later;lia);exact S40|].
 split;[exact K7|].
 split;[intros x P S;rewrite Later by lia;apply Ex;assumption|].
 assert (Slots:forall (sig:bool) j,(j<8)%nat ->
   Z.testbit (reg s5 (if sig then R14 else R13)) (Z.of_nat j)=Unpack.sign (byte c) (source sig) j /\
   forall i,(i<5)%nat ->
   load 8 s5 (point sig+64*Z.of_nat i+8*Z.of_nat j)=u_digits (Decode.yy kernel (Unpack.unpack (byte c) (source sig) j)) i /\
   load 8 s5 (point sig+320+64*Z.of_nat i+8*Z.of_nat j)=Unpack.unpack (byte c) (source sig) j i /\
   load 8 s5 (point sig+640+64*Z.of_nat i+8*Z.of_nat j)=v_digits (Decode.yy kernel (Unpack.unpack (byte c) (source sig) j)) i /\
   load 8 s5 (point sig+960+64*Z.of_nat i+8*Z.of_nat j)=Decode.uv kernel (Unpack.unpack (byte c) (source sig) j) i).
 { intros sig j J;destruct sig;cbv iota.
   - destruct (V4 j J) as [Bit Vals].
     assert (E:forall x,src+256<=x<src+256+256 -> byte s3 x=byte c x) by (intros x X;rewrite B3,B2 by lia;apply Ex;lia).
     rewrite (unpack_same s3 c _ j E J) in Vals;rewrite (sign_same s3 c _ j E J) in Bit.
     split;[rewrite R14_5;exact Bit|].
     intros i I;destruct (Vals i I) as (U0 & U1 & U2 & U3).
     rewrite !(SetupNative.load_same s4 s5) by (intros x X;apply B5;lia).
     exact (conj U0 (conj U1 (conj U2 U3))).
   - destruct (V2 j J) as [Bit Vals].
     assert (E:forall x,src+0<=x<src+0+256 -> byte s1 x=byte c x) by (intros x X;apply Ex;lia).
     rewrite (unpack_same s1 c _ j E J) in Vals;rewrite (sign_same s1 c _ j E J) in Bit.
     split;[rewrite G5,G4,R13_3 by discriminate;exact Bit|].
     intros i I;destruct (Vals i I) as (U0 & U1 & U2 & U3).
     rewrite !(SetupNative.load_same s2 s5) by (intros x X;rewrite B5,B4,B3 by lia;reflexivity).
     exact (conj U0 (conj U1 (conj U2 U3))). }
 assert (Bd:forall (side:bool) i k,(i<5)%nat -> (k<8)%nat ->
   0<=load 8 s5 (base+960+(if side then 1280 else 0)+64*Z.of_nat i+8*Z.of_nat k)<split).
 { intros side i k I K;destruct (Slots side k K) as [_ V];destruct (V i I) as (_ & _ & _ & U3).
   replace (base+960+(if side then 1280 else 0)+64*Z.of_nat i+8*Z.of_nat k) with (point side+960+64*Z.of_nat i+8*Z.of_nat k)
     by (destruct side;lia).
   rewrite U3;destruct (Unpack.unpack_correct (byte c) (source side) k (SetupNative.bytes_ok c) K) as [Y _].
   pose proof (proj1 (proj2 (proj2 (proj2 (Decode.setup_ok kernel _ (proj1 NativeProduct.multiplication) Y))))) as UV.
   specialize (UV i I);unfold split in UV|-*;lia. }
 replace (base+2240) with (base+960+1280) in Spec by ring.
 intros sig j J y w;destruct (Slots sig j J) as [Bit V].
 split.
 { rewrite <-Bit;destruct sig;rewrite G7,G6 by (discriminate || cbn;tauto);reflexivity. }
 split;[exact (proj1 (Unpack.unpack_correct (byte c) (source sig) j (SetupNative.bytes_ok c) J))|].
 split.
 2:split.
 1,2:refine (proj1 (power_values s5 s6 t (base+960) T sig j y J (fun x X=>B7 x) Spec Bd _)) ||
   refine (proj2 (power_values s5 s6 t (base+960) T sig j y J (fun x X=>B7 x) Spec Bd _)).
 1,2:intros i I;destruct (V i I) as (_ & _ & _ & U3);etransitivity;[|exact U3];f_equal;destruct sig;lia.
 intros i I;destruct (V i I) as (U0 & U1 & U2 & U3).
 assert (PT:0<=(if sig then 1280 else 0)<=1280) by (destruct sig;lia).
 rewrite !(SetupNative.load_same s5 t) by (intros x X;rewrite B7,B6 by lia;reflexivity).
 exact (conj U0 (conj U1 (conj U2 U3))).
Qed.
End Pair.
