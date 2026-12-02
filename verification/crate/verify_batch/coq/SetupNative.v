(* The decoder's setup subroutine (decoder+244 to the RET at decoder+900),
   proved on the core machine. From 32-byte encodings at [src] it stores the
   radix-51 limbs of y, u, v and u*v in the four 320-byte slots at [pt] and
   returns the sign bits in EAX. Each block runs under the permissions of its
   decoder phase; the field kernels are entered through [DecoderCalls]. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Images Symbolic.
From Machine.core.theory Require Permissions BitWords.
From Machine Require Import sym.assembly.Instructions.
From Machine Require sym.assembly.KernelCalls sym.regions.RegionAccess.
From Curve25519 Require Import Radix51 Radix51Digits DecompressionRadix51.
From Ed25519Simd.Decode Require Kernels Power Decode NativeProduct FieldLiterals DecoderBytes HelperBytes ProductAccess Unpack Scale.
From Ed25519Simd.VerifyBatch Require Import DecoderCalls.
From Ed25519Simd.VerifyBatch Require DecoderInputAccess DecoderSquareAccess DecoderSetupAccess.
Import ListNotations. Local Open Scope Z_scope.
Local Notation kernel:=NativeProduct.kernel.
Local Notation code:=DecoderBytes.symbol_bytes.
Local Notation d:=DecoderBytes.address.
Local Notation h:=HelperBytes.address.

Definition block off n : list BlockWalk.instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition words_block:=Eval vm_compute in block 244 16.
Definition unpack_block:=Eval vm_compute in block 355 23.
Definition scale_block:=Eval vm_compute in block 509 43.
Definition factors_block:=Eval vm_compute in block 784 11.
Definition back_block:=Eval vm_compute in block 865 6.
Lemma blocks : decode_block 16 [(0,code)] 244=Some words_block /\ decode_block 23 [(0,code)] 355=Some unpack_block /\
 decode_block 43 [(0,code)] 509=Some scale_block /\ decode_block 11 [(0,code)] 784=Some factors_block /\
 decode_block 6 [(0,code)] 865=Some back_block.
Proof. vm_compute;repeat split. Qed.
Lemma sites : calls 504 0xa57 /\ calls 779 0xa7e /\ calls 860 0xa57.
Proof. vm_compute;repeat split. Qed.

(* A run under the permissions of one phase is a run under any permissions
   that allow at least its fetches and operand reads. *)
Definition covers (perm p:G.permissions) := (forall x,G.executable p x=true -> G.executable perm x=true) /\
 (forall x,G.readable p x=true -> G.readable perm x=true).
Lemma covered perm p pol n s t : covers perm p -> G.run p pol n s=Some t -> G.run perm pol n s=Some t.
Proof. intros [X R];apply Permissions.run_weaken_permissions;assumption. Qed.
Lemma covers_member phases p : In p phases -> covers (Permissions.union phases) p.
Proof.
 induction phases as [|q phases IH];intros In;[contradiction|].
 destruct In as [<-|In];split;intros x H;cbn [Permissions.union Permissions.join G.executable G.readable];apply orb_true_iff;
 [left;exact H|left;exact H|right;apply (IH In),H|right;apply (IH In),H].
Qed.

Lemma byte_mask f : (forall j,(8<=j)%nat -> f j=false) -> w64 (bits_value 16 f)=bits_value 8 f.
Proof.
 intro High;destruct (proj1 (BitWords.bits_value_spec 16 f)) as [L H].
 change (2^Z.of_nat 16) with 65536 in H;rewrite w64_small by lia.
 exact (BitWords.zero_extended 8 8 f High).
Qed.
Lemma mask_bits f : (forall j,(8<=j)%nat -> f j=false) ->
 0<=w64 (bits_value 16 f)<256 /\ forall j,(j<8)%nat -> Z.testbit (w64 (bits_value 16 f)) (Z.of_nat j)=f j.
Proof.
 intro High;rewrite (byte_mask f High);destruct (BitWords.bits_value_spec 8 f) as [R B].
 change (2^Z.of_nat 8) with 256 in R;exact (conj R B).
Qed.
Lemma mask51 x : w64 (Z.land x (radix-1))=Z.land x (Z.ones 51).
Proof.
 change (radix-1) with (Z.ones 51);rewrite Z.land_ones by lia;apply w64_small.
 pose proof (Z.mod_pos_bound x (2^51) ltac:(lia));lia.
Qed.
Lemma low_mask x : Z.land (w64 x) (Z.ones 51)=Z.land x (Z.ones 51).
Proof.
 rewrite !Z.land_ones by lia;unfold w64.
 symmetry;apply Znumtheory.Zmod_div_mod;[lia|lia|exists (2^13);reflexivity].
Qed.
Lemma shr_small x n : 0<=x<2^64 -> 0<=n -> w64 (Z.shiftr x n)=Z.shiftr x n.
Proof. intros X N;apply w64_small,BitWords.shr_range;assumption. Qed.
Lemma lane_bound s z j : 0<=lane s z j<2^64.
Proof. rewrite <-w64_lane;apply w64_range. Qed.
Lemma w64_madd52 b a x y : w64 (madd52 b a x y)=madd52 b a x y. Proof. apply w64_idem. Qed.
Lemma w64_mullq a b : w64 (vpmullq a b)=vpmullq a b. Proof. apply w64_idem. Qed.
Lemma w64_land_mask x : w64 (Z.land x (radix-1))=Z.land x (radix-1).
Proof.
 apply w64_small;change (radix-1) with (Z.ones 51);rewrite Z.land_ones by lia.
 pose proof (Z.mod_pos_bound x (2^51) ltac:(lia));lia.
Qed.
Ltac words64 := rewrite ?w64_madd52,?w64_mullq,?w64_land_mask,?w64_vpaddq,?w64_vpsubq,?w64_idem.

(* Field values depend on the five limbs only. *)
Lemma feed_ext x x' y y' : (forall i,(i<5)%nat -> x i=x' i) -> (forall i,(i<5)%nat -> y i=y' i) ->
 forall r,Power.feed x y r=Power.feed x' y' r.
Proof.
 intros X Y r;unfold Power.feed;destruct (Kernels.constant r);[reflexivity|].
 destruct (Nat.ltb_spec r 5);[apply X;lia|destruct (Nat.ltb_spec r 10);[apply Y;lia|reflexivity]].
Qed.
Lemma mul_ext x x' y y' : (forall i,(i<5)%nat -> x i=x' i) -> (forall i,(i<5)%nat -> y i=y' i) ->
 forall i,Decode.mul kernel x y i=Decode.mul kernel x' y' i.
Proof. intros X Y i;unfold Decode.mul,Power.apply_kernel;apply Instructions.run_ext;[reflexivity|apply feed_ext;assumption]. Qed.
Lemma scale_ext x x' : (forall i,(i<5)%nat -> x i=x' i) -> forall i,(i<5)%nat ->
 Scale.scaled x i=Scale.scaled x' i /\ Scale.difference x i=Scale.difference x' i.
Proof.
 intros E i I;unfold Scale.difference;
 do 5 (destruct i as [|i];[unfold Scale.scaled,Scale.low,Scale.high,Scale.scale_input;cbn [Nat.eqb];rewrite !E by lia;split;reflexivity|]);lia.
Qed.
Lemma reduced_ext x x' : (forall i,(i<5)%nat -> x i=x' i) -> forall i,(i<5)%nat -> Scale.reduced x i=Scale.reduced x' i.
Proof. intros E i I;do 5 (destruct i as [|i];[unfold Scale.reduced;rewrite !E by lia;reflexivity|]);lia. Qed.

(* The carry kernel reduces the five differences. *)
Definition carry_code:list Instructions.instruction:=
 flat_map (fun i=>[Shr (10+i) i 51;And i i 29]) (seq 0 5)++
 [Madd 0 false 14 28]++map (fun i=>Add i i (9+i)) (seq 1 4).
Lemma carry_high load r i : (28<=i)%nat -> Instructions.run load (Kernels.carry kernel) r i=r i.
Proof.
 intro I;assert (F:Kernels.field_frame (Kernels.carry kernel) (Kernels.live Kernels.Multiply))
   by (apply Kernels.field_frame_ok;vm_compute;reflexivity).
 exact (proj2 (F load load r r (fun _ _=>eq_refl)) i I).
Qed.
Lemma carry_lane load r x :
 (forall i,(i<5)%nat -> r i=x i) -> r 28%nat=19 -> r 29%nat=radix-1 ->
 forall i,(i<5)%nat -> Instructions.run load (Kernels.carry kernel) r i=Scale.reduced x i.
Proof.
 assert (Code:Kernels.carry kernel=carry_code) by (vm_compute;reflexivity).
 intros R K M i I;rewrite Code;destruct i as [|[|[|[|[|i]]]]];try lia;
 cbv beta iota zeta delta [carry_code seq flat_map map app Instructions.run fold_left
   put Nat.eqb bits operand_bits Instructions.destination Step.vbin_lane Instructions.Shr Instructions.And Instructions.Madd
   Instructions.madd Instructions.Add Scale.reduced Nat.add];rewrite ?K,?M,!R by lia;reflexivity.
Qed.

Section Setup.
Variables (bias top pt src:Z) (pol:policy).
Local Notation o:=(bias+d).
Hypotheses (ro:readonly bias images pol) (code_aligned:o mod 64=0) (point_aligned:pt mod 64=0)
 (pt_fit:0<=pt /\ pt+1280<=2^64) (src_fit:0<=src /\ src+256<=2^64) (top_fit:0<=top-24 /\ top+8<2^64)
 (apart:pt+1280<=top-24 \/ top+8<=pt)
 (write_point:forall x,pt<=x<pt+1280 -> writable pol x=true)
 (write_stack:forall x,top-24<=x<top -> writable pol x=true).
Local Notation encoding:=(DecoderInputAccess.encoding bias src).
Local Notation squaring:=(DecoderSquareAccess.permissions bias pt top).
Local Notation setting:=(DecoderSetupAccess.permissions bias pt top).

Local Lemma decoder c : images_ok bias images c -> loaded c o code /\ (0<=o /\ o+Z.of_nat(length code)<=2^64).
Proof. intro M;destruct (M _ _ (or_introl eq_refl)) as [Map Fit];exact (conj Map Fit). Qed.
Local Lemma code_ro j : (j<length code)%nat -> writable pol (o+Z.of_nat j)=false.
Proof. apply (ro _ _ (or_introl eq_refl)). Qed.
Local Lemma code_length : Z.of_nat (length code)=2984.
Proof. reflexivity. Qed.
Local Lemma mapped perm : G.executable perm=BlockAccess.image_byte bias images ->
 forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true.
Proof. intros E j J;rewrite E;exact (BlockAccess.mapped_executable bias images _ _ (or_introl eq_refl) j J). Qed.
Local Lemma after perm c u n : images_ok bias images c -> G.run perm pol n c=Some u -> images_ok bias images u.
Proof. intros M Run;exact (images_after _ _ _ _ _ _ ro M (Permissions.run_erases _ _ _ _ _ Run)). Qed.

(* 244: the four words of each encoding, one lane per encoding. *)
Lemma words c : images_ok bias images c -> rip c=w64(o+244) -> reg c RSI=src ->
 exists t,G.run encoding pol 16 c=Some t /\ rip t=w64(bias+(d+355)) /\ (forall r,reg t r=reg c r) /\
 (forall x,byte t x=byte c x) /\ (forall z j,(10<=z)%nat -> lane t z j=lane c z j) /\
 forall j,(j<8)%nat -> lane t 0 j=load 8 c (src+32*Z.of_nat j) /\ lane t 4 j=load 8 c (src+32*Z.of_nat j+8) /\
  lane t 2 j=load 8 c (src+32*Z.of_nat j+16) /\ lane t 6 j=load 8 c (src+32*Z.of_nat j+24).
Proof.
 intros M PC SI;destruct (decoder c M) as [Map Fit].
 assert (X:forall j,(j<length code)%nat -> G.executable encoding (o+Z.of_nat j)=true) by (intros;apply DecoderInputAccess.fetch;assumption).
 assert (RS:forall x,src<=x<src+256 -> G.readable encoding x=true).
 { intros x Hx;apply RegionAccess.byte_region with (base:=src) (size:=256);[now left|lia]. }
 assert (RI:forall x,o+0xb00<=x<o+0xb80 -> G.readable encoding x=true).
 { intros x Hx;apply RegionAccess.byte_region with (base:=DecoderInputAccess.indices bias) (size:=128);
   [now right;left|unfold DecoderInputAccess.indices,DecoderInputAccess.base;lia]. }
 pose proof code_length as Len.
 symbolic Map Fit code_ro X (proj1 blocks) using aligned.
 all: try (rewrite PC;f_equal;ring).
 all: try (lazymatch goal with |- forall r:gpr,_ => intros r;destruct r;intros;first [exfalso;congruence|reflexivity] end).
 all: try (lazymatch goal with |- forall j,(j<8)%nat -> _ => fail | |- forall j k,(k<4)%nat -> _ => fail
   | |- _ => intros;sym_eval;reflexivity end).
 assert (Idx:forall j,(j<8)%nat -> vload c (o+2816) j=2*Z.of_nat j /\ vload c (o+2880) j=2*Z.of_nat j+1).
 { intros j J;unfold vload.
   replace (o+2816+8*Z.of_nat j) with (o+(2816+8*Z.of_nat j)) by ring.
   replace (o+2880+8*Z.of_nat j) with (o+(2880+8*Z.of_nat j)) by ring.
   rewrite !(literal _ _ _ _ Map) by lia.
   do 8 (destruct j as [|j];[split;vm_compute;reflexivity|]);lia. }
 intros j J;destruct (Idx j J) as [I0 I1];rewrite I0,I1;clear I0 I1.
 do 8 (destruct j as [|j];[cbn [Z.of_nat Pos.of_succ_nat Pos.succ];sym_eval;
  repeat match goal with |- context[shuffle_source ?a ?b ?m ?i] =>
    let v:=eval vm_compute in (shuffle_source a b m i) in change (shuffle_source a b m i) with v end;
  cbv beta iota zeta;sym_eval;unfold vload;repeat split;f_equal;lia|]);lia.
Qed.

(* 355: the sign mask in EAX and the five limbs of y, stored to slot 1. *)
Lemma unpack c : images_ok bias images c -> rip c=w64(o+355) -> reg c RDI=pt ->
 (forall j,lane c 29 j=radix-1) ->
 exists t,G.run squaring pol 23 c=Some t /\ rip t=w64(bias+(d+504)) /\ reg t R8=pt+320 /\
 (forall r,r<>RAX -> r<>R8 -> reg t r=reg c r) /\
 (forall x,~(pt+320<=x<pt+640) -> byte t x=byte c x) /\
 (forall z j,(6<=z)%nat -> lane t z j=lane c z j) /\
 0<=reg t RAX<256 /\ (forall j,(j<8)%nat -> Z.testbit (reg t RAX) (Z.of_nat j)=Z.testbit (lane c 6 j) 63) /\
 forall j,(j<8)%nat -> forall i,(i<5)%nat ->
   lane t i j=five (Unpack.masked (lane c 0 j)) (Unpack.splice (lane c 0 j) (lane c 4 j) 51 13)
    (Unpack.splice (lane c 4 j) (lane c 2 j) 38 26) (Unpack.splice (lane c 2 j) (lane c 6 j) 25 39)
    (Unpack.masked (vpsrlq (lane c 6 j) 12)) i /\
   load 8 t (pt+320+64*Z.of_nat i+8*Z.of_nat j)=lane t i j.
Proof.
 intros M PC DI Mask;destruct (decoder c M) as [Map Fit].
 pose proof (mapped squaring eq_refl) as X.
 pose proof code_length as Len.
 symbolic Map Fit code_ro X (proj1 (proj2 blocks)) using aligned.
 all: try (rewrite PC;f_equal;ring).
 all: try (lazymatch goal with |- forall r:gpr,_ => intros r;destruct r;intros;first [exfalso;congruence|reflexivity] end).
 all: try (lazymatch goal with |- forall j,(j<8)%nat -> _ => fail | |- forall j k,(k<4)%nat -> _ => fail
   | |- _ => intros;sym_eval;reflexivity end).
 - apply mask_bits;intros j J;sym_eval;destruct (Nat.ltb_spec j 8);[lia|destruct (j<?64)%nat;reflexivity].
 - apply mask_bits;intros j J;sym_eval;destruct (Nat.ltb_spec j 8);[lia|destruct (j<?64)%nat;reflexivity].
 - intros j J;match goal with |- context[bits_value 16 ?f] =>
     assert (High:forall k,(8<=k)%nat -> f k=false) by (intros k K;sym_eval;destruct (Nat.ltb_spec k 8);[lia|destruct (k<?64)%nat;reflexivity]);
     rewrite (proj2 (mask_bits f High) j J) end.
   sym_eval;rewrite (proj2 (Nat.ltb_lt j 64)) by lia;rewrite (proj2 (Nat.ltb_lt j 8)) by lia;reflexivity.
 - intros j J i I;do 5 (destruct i as [|i];[cbn [Z.of_nat];sym_eval;split;[|reflexivity];
     rewrite Mask;unfold Unpack.splice,Unpack.masked,vpsrlq,vpsllq;cbn [five Z.of_nat Pos.of_succ_nat Pos.succ];
     rewrite mask51;rewrite ?low_mask,?w64_idem,?shr_small by (apply lane_bound || lia);reflexivity|]);lia.
Qed.

(* 509: u in slot 0 and the biased differences in the five registers. *)
Lemma scale c : images_ok bias images c -> rip c=w64(o+509) -> reg c RDI=pt ->
 (forall j k,(k<4)%nat -> lane c (28+k) j=FieldLiterals.constant k) ->
 exists t,G.run setting pol 43 c=Some t /\ rip t=w64(bias+(d+779)) /\ (forall r,reg t r=reg c r) /\
 (forall x,~(pt<=x<pt+320) -> byte t x=byte c x) /\
 (forall z j,(28<=z)%nat -> lane t z j=lane c z j) /\
 forall j,(j<8)%nat -> forall i,(i<5)%nat ->
   lane t i j=Scale.difference (fun i=>lane c i j) i /\
   load 8 t (pt+64*Z.of_nat i+8*Z.of_nat j)=Scale.scaled (fun i=>lane c i j) i.
Proof.
 intros M PC DI C;destruct (decoder c M) as [Map Fit];destruct (M _ _ (or_intror (or_introl eq_refl))) as [Help HFit].
 pose proof (mapped setting eq_refl) as X;pose proof code_length as Len.
 assert (HLen:Z.of_nat(length HelperBytes.symbol_bytes)=3656) by reflexivity.
 let displacement:=eval vm_compute in (d-h) in assert (Hd:h=d-displacement) by reflexivity.
 assert (R1:forall x,bias+h+0xe18<=x<bias+h+0xe20 -> G.readable setting x=true).
 { intros x Hx;apply RegionAccess.byte_region with (base:=bias+h+0xe18) (size:=8);[now left|lia]. }
 assert (R2:forall x,o+0xb80<=x<o+0xb88 -> G.readable setting x=true).
 { intros x Hx;apply RegionAccess.byte_region with (base:=bias+d+0xb80) (size:=8);[now right;left|lia]. }
 symbolic Map Fit code_ro X (proj1 (proj2 (proj2 blocks))) using aligned.
 all: try (rewrite PC;f_equal;ring).
 all: try (lazymatch goal with |- forall r:gpr,_ => intros r;destruct r;intros;first [exfalso;congruence|reflexivity] end).
 all: try (lazymatch goal with |- forall j,(j<8)%nat -> _ => fail | |- forall j k,(k<4)%nat -> _ => fail
   | |- _ => intros;sym_eval;reflexivity end).
 intros j J i I.
 assert (L1:load 8 c (o+2944)=1) by (rewrite (literal _ _ _ _ Map) by lia;vm_compute;reflexivity).
 let offset:=eval vm_compute in (h+0xe18-d) in
 assert (L2:load 8 c (o+offset)=121666) by (replace (o+offset) with (bias+h+0xe18) by (rewrite Hd;ring);
   rewrite (literal _ _ _ _ Help) by lia;vm_compute;reflexivity).
 assert (C0:lane c 28 j=19) by exact (C j 0%nat ltac:(lia)).
 assert (C1:lane c 29 j=radix-1) by exact (C j 1%nat ltac:(lia)).
 assert (C2:lane c 30 j=(radix-19)*1024) by exact (C j 2%nat ltac:(lia)).
 assert (C3:lane c 31 j=(radix-1)*1024) by exact (C j 3%nat ltac:(lia)).
 do 5 (destruct i as [|i];[cbn [Z.of_nat];split;sym_eval;rewrite ?C0,?C1,?C2,?C3,?L1,?L2;
   unfold Scale.difference,Scale.scaled,Scale.low,Scale.high,Scale.scale_input;cbn [Nat.eqb];words64;reflexivity|]).
 lia.
Qed.

(* 784: v to slot 2, u back from slot 0, and the operand pointer. *)
Lemma factors c : images_ok bias images c -> rip c=w64(o+784) -> reg c RDI=pt ->
 exists t,G.run setting pol 11 c=Some t /\ rip t=w64(bias+(d+860)) /\ reg t R8=pt+640 /\
 (forall r,r<>R8 -> reg t r=reg c r) /\ (forall x,~(pt+640<=x<pt+960) -> byte t x=byte c x) /\
 (forall z j,(5<=z)%nat -> lane t z j=lane c z j) /\
 forall j,(j<8)%nat -> forall i,(i<5)%nat ->
   load 8 t (pt+640+64*Z.of_nat i+8*Z.of_nat j)=lane c i j /\ lane t i j=load 8 c (pt+64*Z.of_nat i+8*Z.of_nat j).
Proof.
 intros M PC DI;destruct (decoder c M) as [Map Fit].
 pose proof (mapped setting eq_refl) as X.
 assert (RP:forall x,pt<=x<pt+320 -> G.readable setting x=true).
 { intros x Hx;apply RegionAccess.byte_region with (base:=pt) (size:=320);[cbn;tauto|lia]. }
 pose proof code_length as Len.
 symbolic Map Fit code_ro X (proj1 (proj2 (proj2 (proj2 blocks)))) using aligned.
 all: try (rewrite PC;f_equal;ring).
 all: try (lazymatch goal with |- forall r:gpr,_ => intros r;destruct r;intros;first [exfalso;congruence|reflexivity] end).
 all: try (lazymatch goal with |- forall j,(j<8)%nat -> _ => fail | |- forall j k,(k<4)%nat -> _ => fail
   | |- _ => intros;sym_eval;reflexivity end).
 intros j J i I;do 5 (destruct i as [|i];[cbn [Z.of_nat];split;sym_eval;unfold vload;try reflexivity;f_equal;lia|]);lia.
Qed.

(* 865: u*v to slot 3 and the return. *)
Lemma back c : images_ok bias images c -> rip c=w64(o+865) -> reg c RDI=pt -> reg c RSP=top ->
 exists t,G.run setting pol 6 c=Some t /\ rip t=load 8 c top /\ reg t RSP=top+8 /\
 (forall r,r<>RSP -> reg t r=reg c r) /\ (forall x,~(pt+960<=x<pt+1280) -> byte t x=byte c x) /\
 (forall z j,lane t z j=lane c z j) /\
 forall j,(j<8)%nat -> forall i,(i<5)%nat -> load 8 t (pt+960+64*Z.of_nat i+8*Z.of_nat j)=lane c i j.
Proof.
 intros M PC DI SP;destruct (decoder c M) as [Map Fit].
 pose proof (mapped setting eq_refl) as X.
 assert (RS:forall x,top<=x<top+8 -> G.readable setting x=true).
 { intros x Hx;apply RegionAccess.byte_region with (base:=top-24) (size:=32);[cbn;tauto|lia]. }
 pose proof code_length as Len.
 symbolic Map Fit code_ro X (proj2 (proj2 (proj2 (proj2 blocks)))) using aligned.
 all: try (rewrite PC;f_equal;ring).
 all: try (lazymatch goal with |- forall r:gpr,_ => intros r;destruct r;intros;first [exfalso;congruence|reflexivity] end).
 all: try (lazymatch goal with |- forall j,(j<8)%nat -> _ => fail | |- forall j k,(k<4)%nat -> _ => fail
   | |- _ => intros;sym_eval;reflexivity end).
 intros j J i I;do 5 (destruct i as [|i];[cbn [Z.of_nat];sym_eval;reflexivity|]);lia.
Qed.

(* CALL 0xa57 with the constants in every lane. *)
Local Lemma product_all perm site rhs c : BlockAccess.executable (G.executable perm) bias images ->
 (forall x,top-24<=x<top -> G.readable perm x=true) ->
 calls site 0xa57 -> images_ok bias images c -> rip c=w64(bias+(d+site)) ->
 reg c RSP=top -> reg c R8=rhs -> 0<=rhs /\ rhs+320<=2^64 -> rhs mod 64=0 -> rhs+320<=top-24 \/ top<=rhs ->
 (forall x,rhs<=x<rhs+320 -> G.readable perm x=true) ->
 (forall j k,(k<4)%nat -> lane c (28+k) j=FieldLiterals.constant k) ->
 exists t,G.run perm pol product_ticks c=Some t /\ rip t=w64(bias+(d+(site+5))) /\ reg t RSP=top /\
 KernelCalls.kept top 3 c t /\ (forall j k,(k<4)%nat -> lane t (28+k) j=FieldLiterals.constant k) /\
 forall j,(j<8)%nat -> forall i,(i<5)%nat ->
 lane t i j=Decode.mul kernel (fun i=>lane c i j) (fun i=>load 8 c (rhs+64*Z.of_nat i+8*Z.of_nat j)) i.
Proof.
 intros Text Slots Route M PC SP R8 Fit Al Apart Rows Constants.
 assert (Fr:0<=top-24 /\ top<2^64) by lia.
 destruct (DecoderCalls.enter bias top perm pol ro Text Fr Slots write_stack _ _ _ Route M PC SP)
   as (a & Run1 & PCa & SPa & Reta & Keepa & La).
 destruct (DecoderCalls.loads bias top perm pol ro Text a rhs (after _ _ _ _ M Run1) PCa
   ltac:(destruct Keepa as [G _];rewrite G by discriminate;exact R8) Fit Al Rows)
   as (b & Run2 & PCb & Keepb & SPb & Bb & Lb).
 destruct (DecoderCalls.body bias top perm pol ro Text Fr Slots write_stack 0xa79 _ _ (d+(site+5)) b
   DecoderCalls.product_route (proj1 DecoderCalls.encoded) (after _ _ _ _ (after _ _ _ _ M Run1) Run2) PCb
   ltac:(rewrite SPb;exact SPa) ltac:(transitivity (load 8 a (top-8));[apply load_ext;intros;apply Bb|exact Reta]))
   as (t & Run3 & PCt & SPt & Keept & Lt).
 exists t;split;[exact (Permissions.run_append _ _ _ _ _ _ _ Run1 (Permissions.run_append _ _ _ _ _ _ _ Run2 Run3))|].
 split;[exact PCt|split;[exact SPt|split]].
 - exact (KernelCalls.kept_trans _ _ _ _ _ Keepa (KernelCalls.kept_trans _ _ _ _ _ Keepb Keept)).
 - split.
   { intros j k K;destruct (Lb j) as [Same _].
     rewrite (Lt (fun _ _=>0));change (Kernels.product kernel) with (Kernels.body kernel Kernels.Multiply).
     rewrite (DecoderCalls.high_lanes _ (proj2 NativeProduct.multiplication)) by lia.
     rewrite Same,La by lia;apply Constants,K. }
   intros j J n N;destruct (Lb j) as [Same New].
   assert (In:forall i,(i<5)%nat -> lane b i j=lane c i j /\ lane b (5+i) j=load 8 c (rhs+64*Z.of_nat i+8*Z.of_nat j)).
   { intros i I;rewrite Same,New,La by lia;split;[reflexivity|apply load_ext;intros k K].
     destruct Keepa as (_ & _ & _ & _ & B);apply B;cbn [Z.of_nat Pos.of_succ_nat] in *;lia. }
   rewrite (Lt (fun _ _=>0));apply NativeProduct.lane_product;[exact In|intros k K|exact N].
   rewrite Same,La by lia;apply Constants,K.
Qed.

Lemma yy_mul y : Decode.yy kernel y=Decode.mul kernel y y.
Proof. reflexivity. Qed.
Lemma uv_mul y : Decode.uv kernel y=Decode.mul kernel (u_digits (Decode.yy kernel y)) (v_digits (Decode.yy kernel y)).
Proof. reflexivity. Qed.
Local Lemma kept_bytes c t : KernelCalls.kept top 3 c t -> forall x,~(top-24<=x<top) -> byte t x=byte c x.
Proof. intros (_ & _ & _ & _ & B) x X;apply B;change (8*Z.of_nat 3) with 24;lia. Qed.
Local Lemma load_same s t a : (forall x,a<=x<a+8 -> byte t x=byte s x) -> load 8 t a=load 8 s a.
Proof. intro E;symmetry;apply load_ext;intros k K;symmetry;apply E;lia. Qed.
Local Lemma bytes_ok s : ByteRanges.byte_memory (byte s).
Proof. intro x;unfold byte;apply Z.mod_pos_bound;lia. Qed.

(* The setup subroutine from its entry to its return. *)
Theorem setup perm c : covers perm encoding -> covers perm squaring -> covers perm setting ->
 images_ok bias images c -> rip c=w64(o+244) -> reg c RSP=top -> reg c RDI=pt -> reg c RSI=src ->
 (forall j k,(k<4)%nat -> lane c (28+k) j=FieldLiterals.constant k) ->
 exists n t,G.run perm pol n c=Some t /\ rip t=load 8 c top /\ reg t RSP=top+8 /\
 (forall r,r<>RAX -> r<>R8 -> r<>RSP -> reg t r=reg c r) /\
 (forall j k,(k<4)%nat -> lane t (28+k) j=FieldLiterals.constant k) /\ 0<=reg t RAX<256 /\
 (forall x,~(pt<=x<pt+1280) -> ~(top-24<=x<top) -> byte t x=byte c x) /\
 forall j,(j<8)%nat -> let y:=Unpack.unpack (byte c) src j in
  Z.testbit (reg t RAX) (Z.of_nat j)=Unpack.sign (byte c) src j /\ forall i,(i<5)%nat ->
  load 8 t (pt+64*Z.of_nat i+8*Z.of_nat j)=u_digits (Decode.yy kernel y) i /\
  load 8 t (pt+320+64*Z.of_nat i+8*Z.of_nat j)=y i /\
  load 8 t (pt+640+64*Z.of_nat i+8*Z.of_nat j)=v_digits (Decode.yy kernel y) i /\
  load 8 t (pt+960+64*Z.of_nat i+8*Z.of_nat j)=Decode.uv kernel y i.
Proof.
 intros Cw Cs Cu M0 PC0 SP0 DI0 SI0 K0.
 destruct sites as (S504 & S779 & S860).
 pose proof (BlockAccess.mapped_executable bias images) as Text.
 assert (SlotsS:forall x,top-24<=x<top -> G.readable squaring x=true)
   by (intros x X;apply RegionAccess.byte_region with (base:=top-24) (size:=24);[cbn;tauto|lia]).
 assert (SlotsU:forall x,top-24<=x<top -> G.readable setting x=true)
   by (intros x X;apply RegionAccess.byte_region with (base:=top-24) (size:=32);[cbn;tauto|lia]).
 assert (Fr:0<=top-24 /\ top<2^64) by lia.
 (* 244 *)
 destruct (words c M0 PC0 SI0) as (s1 & X1 & PC1 & G1 & B1 & Hi1 & W1).
 pose proof (after _ _ _ _ M0 X1) as M1.
 (* 355 *)
 destruct (unpack s1 M1 ltac:(rewrite PC1;f_equal;lia) ltac:(rewrite G1;exact DI0)
   ltac:(intro j;rewrite Hi1 by lia;exact (K0 j 1%nat ltac:(lia))))
   as (s2 & X2 & PC2 & R8_2 & G2 & B2 & Hi2 & Range2 & Bits2 & L2).
 pose proof (after _ _ _ _ M1 X2) as M2.
 (* 504 *)
 destruct (product_all squaring 504 (pt+320) s2 Text SlotsS S504 M2 PC2
   ltac:(rewrite G2 by discriminate;rewrite G1;exact SP0) R8_2
   ltac:(lia) ltac:(apply aligned_plus;[exact point_aligned|reflexivity]) ltac:(lia)
   ltac:(intros x X;apply RegionAccess.byte_region with (base:=pt+320) (size:=320);[now left|lia])
   ltac:(intros j k K;rewrite Hi2,Hi1 by lia;exact (K0 j k K))) as (s3 & X3 & PC3 & SP3 & Keep3 & C3 & L3).
 pose proof (after _ _ _ _ M2 X3) as M3.
 assert (DI3:reg s3 RDI=pt) by (rewrite (proj1 Keep3),G2,G1 by discriminate;exact DI0).
 (* 509 *)
 destruct (scale s3 M3 ltac:(rewrite PC3;f_equal;lia) DI3 C3) as (s4 & X4 & PC4 & G4 & B4 & Hi4 & L4).
 pose proof (after _ _ _ _ M3 X4) as M4.
 (* 779 *)
 destruct (DecoderCalls.carry bias top setting pol ro Text Fr SlotsU write_stack 779 s4 S779 M4
   ltac:(rewrite PC4;f_equal;lia) ltac:(rewrite G4;exact SP3)) as (s5 & X5 & PC5 & SP5 & Keep5 & L5).
 pose proof (after _ _ _ _ M4 X5) as M5.
 assert (DI5:reg s5 RDI=pt) by (rewrite (proj1 Keep5),G4 by discriminate;exact DI3).
 (* 784 *)
 destruct (factors s5 M5 ltac:(rewrite PC5;f_equal;lia) DI5) as (s6 & X6 & PC6 & R8_6 & G6 & B6 & Hi6 & L6).
 pose proof (after _ _ _ _ M5 X6) as M6.
 assert (C5:forall j k,(k<4)%nat -> lane s5 (28+k) j=FieldLiterals.constant k).
 { intros j k K;rewrite (L5 (fun _ _=>0)),carry_high by lia;rewrite Hi4 by lia;exact (C3 j k K). }
 (* 860 *)
 destruct (product_all setting 860 (pt+640) s6 Text SlotsU S860 M6 PC6
   ltac:(rewrite G6 by discriminate;exact SP5) R8_6
   ltac:(lia) ltac:(apply aligned_plus;[exact point_aligned|reflexivity]) ltac:(lia)
   ltac:(intros x X;apply RegionAccess.byte_region with (base:=pt+640) (size:=320);[cbn;tauto|lia])
   ltac:(intros j k K;rewrite Hi6 by lia;exact (C5 j k K))) as (s7 & X7 & PC7 & SP7 & Keep7 & C7 & L7).
 pose proof (after _ _ _ _ M6 X7) as M7.
 assert (DI7:reg s7 RDI=pt) by (rewrite (proj1 Keep7),G6 by discriminate;exact DI5).
 (* 865 *)
 destruct (back s7 M7 ltac:(rewrite PC7;f_equal;lia) DI7 SP7) as (t & X8 & PC8 & SP8 & G8 & B8 & Hi8 & L8).
 assert (F7:forall x,~(pt<=x<pt+1280) -> ~(top-24<=x<top) -> byte s7 x=byte c x).
 { intros x P S;rewrite (kept_bytes _ _ Keep7),B6,(kept_bytes _ _ Keep5),B4,(kept_bytes _ _ Keep3),B2,B1 by lia;reflexivity. }
 assert (Regs:forall r,r<>RAX -> r<>R8 -> r<>RSP -> reg t r=reg c r).
 { intros r A R S;rewrite G8,(proj1 Keep7),G6,(proj1 Keep5),G4,(proj1 Keep3),G2,G1 by assumption;reflexivity. }
 assert (AX:reg t RAX=reg s2 RAX) by (rewrite G8,(proj1 Keep7),G6,(proj1 Keep5),G4,(proj1 Keep3) by discriminate;reflexivity).
 exists (16+(23+(product_ticks+(43+(carry_ticks+(11+(product_ticks+6)))))))%nat,t.
 split.
 { refine (Permissions.run_append _ _ _ _ _ _ _ (covered _ _ _ _ _ _ Cw X1) _).
   refine (Permissions.run_append _ _ _ _ _ _ _ (covered _ _ _ _ _ _ Cs X2) _).
   refine (Permissions.run_append _ _ _ _ _ _ _ (covered _ _ _ _ _ _ Cs X3) _).
   refine (Permissions.run_append _ _ _ _ _ _ _ (covered _ _ _ _ _ _ Cu X4) _).
   refine (Permissions.run_append _ _ _ _ _ _ _ (covered _ _ _ _ _ _ Cu X5) _).
   refine (Permissions.run_append _ _ _ _ _ _ _ (covered _ _ _ _ _ _ Cu X6) _).
   refine (Permissions.run_append _ _ _ _ _ _ _ (covered _ _ _ _ _ _ Cu X7) _).
   exact (covered _ _ _ _ _ _ Cu X8). }
 split;[rewrite PC8;apply load_same;intros x X;apply F7;lia|].
 split;[exact SP8|split;[exact Regs|split]].
 { intros j k K;rewrite Hi8;exact (C7 j k K). }
 split;[rewrite AX;exact Range2|split].
 { intros x P S;rewrite B8 by lia;exact (F7 x P S). }
 intros j J y.
 assert (Y:forall i,(i<5)%nat -> lane s2 i j=y i).
 { destruct (W1 j J) as (w0 & w1 & w2 & w3).
   intros i I;rewrite (proj1 (L2 j J i I));unfold y,Unpack.unpack,Unpack.qword;rewrite !Unpack.transpose_ok by lia.
   change (ByteRanges.read_word (byte c)) with (load 8 c).
   replace (src+8*Z.of_nat (4*j+0)) with (src+32*Z.of_nat j) by lia.
   replace (src+8*Z.of_nat (4*j+1)) with (src+32*Z.of_nat j+8) by lia.
   replace (src+8*Z.of_nat (4*j+2)) with (src+32*Z.of_nat j+16) by lia.
   replace (src+8*Z.of_nat (4*j+3)) with (src+32*Z.of_nat j+24) by lia.
   rewrite <-w0,<-w1,<-w2,<-w3;reflexivity. }
 split.
 { rewrite AX,(Bits2 j J);destruct (W1 j J) as (_ & _ & _ & w3);rewrite w3.
   unfold Unpack.sign,Unpack.qword;rewrite Unpack.transpose_ok by lia.
   change (ByteRanges.read_word (byte c)) with (load 8 c).
   replace (src+8*Z.of_nat (4*j+3)) with (src+32*Z.of_nat j+24) by lia;reflexivity. }
 destruct (Unpack.unpack_correct (byte c) src j (bytes_ok c) J) as [Split _];fold y in Split.
 destruct (Decode.mul_ok kernel y y (proj1 NativeProduct.multiplication) Split Split) as [Bd [Low _]].
 rewrite <-yy_mul in Bd,Low.
 assert (H3:forall i,(i<5)%nat -> lane s3 i j=Decode.yy kernel y i).
 { intros i I;rewrite (L3 j J i I),yy_mul;apply mul_ext;intros k K;[apply Y,K|rewrite (proj2 (L2 j J k K));apply Y,K]. }
 assert (H4:forall i,(i<5)%nat -> lane s4 i j=Scale.difference (Decode.yy kernel y) i /\ load 8 s4 (pt+64*Z.of_nat i+8*Z.of_nat j)=Scale.scaled (Decode.yy kernel y) i).
 { intros i I;destruct (L4 j J i I) as [A B];destruct (scale_ext _ _ H3 i I) as [S D];rewrite A,B,S,D;split;reflexivity. }
 assert (C4:forall k,(k<4)%nat -> lane s4 (28+k) j=FieldLiterals.constant k) by (intros k K;rewrite Hi4 by lia;exact (C3 j k K)).
 assert (H5:forall i,(i<5)%nat -> lane s5 i j=Scale.reduced (Scale.difference (Decode.yy kernel y)) i).
 { intros i I;rewrite (L5 (fun _ _=>0));apply carry_lane;[intros k K;exact (proj1 (H4 k K))|exact (C4 0%nat ltac:(lia))|exact (C4 1%nat ltac:(lia))|exact I]. }
 assert (S6:forall i,(i<5)%nat -> lane s6 i j=Scale.scaled (Decode.yy kernel y) i /\ load 8 s6 (pt+640+64*Z.of_nat i+8*Z.of_nat j)=Scale.reduced (Scale.difference (Decode.yy kernel y)) i).
 { intros i I;destruct (L6 j J i I) as [A B];rewrite A,B,H5 by exact I;split;[|reflexivity].
   rewrite <-(proj2 (H4 i I));apply load_same;intros x X;apply (kept_bytes _ _ Keep5);lia. }
 pose proof (Scale.scale_native (Decode.yy kernel y) Bd Low) as Scaled.
 assert (U:forall i,(i<5)%nat -> Scale.scaled (Decode.yy kernel y) i=u_digits (Decode.yy kernel y) i) by (intros i I;exact (proj1 (Scaled i I))).
 assert (V:forall i,(i<5)%nat -> Scale.reduced (Scale.difference (Decode.yy kernel y)) i=v_digits (Decode.yy kernel y) i) by (intros i I;exact (proj2 (proj2 (Scaled i I)))).
 intros i I;split;[|split;[|split]].
 - rewrite <-U by exact I;rewrite <-(proj2 (H4 i I)).
   apply load_same;intros x X;rewrite B8,(kept_bytes _ _ Keep7),B6,(kept_bytes _ _ Keep5) by lia;reflexivity.
 - rewrite <-(Y i I),<-(proj2 (L2 j J i I)).
   apply load_same;intros x X;rewrite B8,(kept_bytes _ _ Keep7),B6,(kept_bytes _ _ Keep5),B4,(kept_bytes _ _ Keep3) by lia;reflexivity.
 - rewrite <-V by exact I;rewrite <-(proj2 (S6 i I)).
   apply load_same;intros x X;rewrite B8,(kept_bytes _ _ Keep7) by lia;reflexivity.
 - rewrite (L8 j J i I),(L7 j J i I).
   rewrite uv_mul;apply mul_ext;intros k K;[rewrite (proj1 (S6 k K));apply U,K|rewrite (proj2 (S6 k K));apply V,K].
Qed.
End Setup.
