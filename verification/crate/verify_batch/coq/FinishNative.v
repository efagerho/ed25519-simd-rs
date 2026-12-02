(* The decoder's coordinate finish (offset 901 through its RET) on core
   states: square and multiply the selected power, test the root, adjust by
   sqrt(-1), fix the sign and store the extended point, in one checked run. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Images Symbolic.
From Machine.core.theory Require Permissions BitWords.
From Machine Require Import sym.assembly.Instructions.
From Machine Require sym.assembly.KernelCalls.
From Curve25519 Require Import Radix51 Radix51Digits.
From Ed25519Simd.Decode Require Kernels Power Decode NativeProduct FieldLiterals DecoderBytes HelperBytes ProductAccess Scale.
From Ed25519Simd.VerifyBatch Require Import DecoderCalls.
Import ListNotations. Local Open Scope Z_scope.
Local Notation kernel:=NativeProduct.kernel.
Local Notation code:=DecoderBytes.symbol_bytes.
Local Notation d:=DecoderBytes.address.
Local Notation h:=HelperBytes.address.

Definition block off n : list BlockWalk.instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition power_loads:=Eval vm_compute in block 901 5.
Definition operand_pointer:=Eval vm_compute in block 940 1.
Definition tests:=Eval vm_compute in block 952 20.
Definition raw_stores:=Eval vm_compute in block 1084 5.
Definition select:=Eval vm_compute in block 1124 6.
Definition signs:=Eval vm_compute in block 1163 27.
Definition outputs:=Eval vm_compute in block 1345 14.
Lemma blocks : decode_block 5 [(0,code)] 901=Some power_loads /\ decode_block 1 [(0,code)] 940=Some operand_pointer /\
 decode_block 20 [(0,code)] 952=Some tests /\ decode_block 5 [(0,code)] 1084=Some raw_stores /\
 decode_block 6 [(0,code)] 1124=Some select /\ decode_block 27 [(0,code)] 1163=Some signs /\
 decode_block 14 [(0,code)] 1345=Some outputs.
Proof. vm_compute;repeat split. Qed.
Lemma sites : calls 935 0x59b /\ calls 947 0xa57 /\ calls 1079 0xa57 /\ calls 1119 0xa23 /\ calls 1340 0xa57.
Proof. vm_compute;repeat split. Qed.

(* A masked load reads the enabled lanes of a readable row. *)
Lemma masked_spans read (b:nat->bool) a : (forall j,(j<8)%nat -> G.span_ok read (a+8*Z.of_nat j) 8=true) ->
 spans read (flat_map (fun j=>if b j then [(a+8*Z.of_nat j,8%nat)] else []) (seq 0 8)).
Proof.
 intro All;apply spans_spec;intros x n M;apply in_flat_map in M as (j & J & M);apply in_seq in J.
 destruct (b j);[destruct M as [E|[]];injection E as <- <-;apply All;lia|destruct M].
Qed.

Definition parity_native (x:nat->Z):=
 let a0:=w64 (Z.shiftr (vpaddq (x 0%nat) 19) 51) in let a1:=w64 (Z.shiftr (vpaddq a0 (x 1%nat)) 51) in
 let a2:=w64 (Z.shiftr (vpaddq a1 (x 2%nat)) 51) in let a3:=w64 (Z.shiftr (vpaddq a2 (x 3%nat)) 51) in
 let a4:=w64 (Z.shiftr (vpaddq a3 (x 4%nat)) 51) in negb (Z.land (w64 (Z.lxor (x 0%nat) a4)) 1 =? 0).
Definition signed (x:nat->Z) (sign:bool) i:=if xorb (parity_native x) sign then Scale.native_neg x i else x i.
Lemma w64_if (b:bool) x y : w64 (if b then x else y)=if b then w64 x else w64 y.
Proof. now destruct b. Qed.

(* Kernel results depend on the five limbs of each operand only. *)
Lemma feed_ext x x' y y' : (forall i,(i<5)%nat -> x i=x' i) -> (forall i,(i<5)%nat -> y i=y' i) ->
 forall r,Power.feed x y r=Power.feed x' y' r.
Proof.
 intros X Y r;unfold Power.feed;destruct (Kernels.constant r);[reflexivity|].
 destruct (Nat.ltb_spec r 5);[apply X;lia|destruct (Nat.ltb_spec r 10);[apply Y;lia|reflexivity]].
Qed.
Lemma mul_ext x x' y y' : (forall i,(i<5)%nat -> x i=x' i) -> (forall i,(i<5)%nat -> y i=y' i) ->
 forall i,Decode.mul kernel x y i=Decode.mul kernel x' y' i.
Proof. intros X Y i;unfold Decode.mul,Power.apply_kernel;apply Instructions.run_ext;[reflexivity|apply feed_ext;assumption]. Qed.
Lemma sq_ext x x' : (forall i,(i<5)%nat -> x i=x' i) -> forall i,Decode.sq kernel x i=Decode.sq kernel x' i.
Proof. intros X i;unfold Decode.sq,Power.apply_kernel;apply Instructions.run_ext;[reflexivity|apply feed_ext;assumption]. Qed.
Lemma high_test_ext h h' delta : (forall i,(i<5)%nat -> h i=h' i) -> high_test h delta=high_test h' delta.
Proof. intro H;unfold high_test;rewrite !H by lia;reflexivity. Qed.
Lemma signed_ext x x' sign : (forall i,(i<5)%nat -> x i=x' i) -> forall i,(i<5)%nat -> signed x sign i=signed x' sign i.
Proof.
 intros X i I;unfold signed,parity_native,Scale.native_neg,finite,five;rewrite !X by lia;reflexivity.
Qed.

Lemma shift_range v : 0<=v<2^64 -> 0<=Z.shiftr v 51<2^64.
Proof. intro V;rewrite Z.shiftr_div_pow2 by lia;split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia. Qed.
Lemma low_bit v : Z.land (w64 v) 1=Z.land v 1.
Proof.
 change 1 with (Z.ones 1);rewrite !Z.land_ones by lia;unfold w64,trunc.
 symmetry;apply Znumtheory.Zmod_div_mod;[lia|lia|exists (2^63);reflexivity].
Qed.
Lemma parity_bounded x : bounded x -> parity_native x=Scale.parity_after x.
Proof.
 intro B;assert (R:forall i,(i<5)%nat -> 0<=x i<2^64) by (intros i I;specialize (B i I);unfold radix in B;lia).
 unfold parity_native,Scale.parity_after,vpaddq,Bits.vpaddq,Bits.vpsrlq;cbn [Z.of_nat].
 rewrite low_bit.
 repeat match goal with |- context[w64 (Z.shiftr ?v 51)] =>
   rewrite (w64_small (Z.shiftr v 51)) by (apply shift_range,w64_range) end.
 rewrite !(Z.add_comm (Z.shiftr _ 51)).
 reflexivity.
Qed.
Lemma signed_spec x sign : bounded x -> forall i,(i<5)%nat ->
 signed x sign i=(if xorb (canonical_odd x) sign then finite (neg_digits x) else x) i.
Proof.
 intros B i I;unfold signed;rewrite parity_bounded,Scale.parity_after_ok,Scale.native_neg_ok by exact B.
 destruct (xorb _ _);reflexivity.
Qed.

Section Finish.
Variables (bias top pt pw ret:Z) (perm:G.permissions) (pol:policy).
Local Notation o:=(bias+d).
Hypotheses (ro:readonly bias images pol) (text:BlockAccess.executable (G.executable perm) bias images)
 (frame:0<=top-24 /\ top+8<2^64)
 (point:0<=pt /\ pt+1280<=2^64) (point_aligned:pt mod 64=0)
 (power:0<=pw /\ pw+320<=2^64) (power_aligned:pw mod 64=0)
 (apart_point:pt+1280<=top-24 \/ top+8<=pt) (apart_power:pw+320<=top-24 \/ top+8<=pw) (apart_rows:pt+1280<=pw \/ pw+320<=pt)
 (read_low:forall x,pt<=x<pt+640 -> G.readable perm x=true)
 (read_high:forall x,pt+960<=x<pt+1280 -> G.readable perm x=true)
 (read_power:forall x,pw<=x<pw+320 -> G.readable perm x=true)
 (read_stack:forall x,top-24<=x<top+8 -> G.readable perm x=true)
 (read_literals:forall x,o+0xb80<=x<o+0xba8 -> G.readable perm x=true)
 (read_sqrt:forall x,bias+h+0xe20<=x<bias+h+0xe48 -> G.readable perm x=true)
 (write_point:forall x,pt<=x<pt+1280 -> writable pol x=true)
 (write_stack:forall x,top-24<=x<top -> writable pol x=true).

Definition slot c s j : nat -> Z := fun i=>load 8 c (pt+320*Z.of_nat s+64*Z.of_nat i+8*Z.of_nat j).
Definition power_row c j : nat -> Z := fun i=>load 8 c (pw+64*Z.of_nat i+8*Z.of_nat j).

Local Lemma decoder c : images_ok bias images c -> loaded c o code /\ (0<=o /\ o+Z.of_nat(length code)<=2^64).
Proof. intro M;destruct (M _ _ (or_introl eq_refl)) as [Map Fit];exact (conj Map Fit). Qed.
Local Lemma code_ro j : (j<length code)%nat -> writable pol (o+Z.of_nat j)=false.
Proof. apply (ro _ _ (or_introl eq_refl)). Qed.
Local Lemma code_x j : (j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true.
Proof. apply (text _ _ (or_introl eq_refl)). Qed.
Local Ltac side := first [aligned|apply masked_spans;intros ? ?;sym_side].

Local Lemma load_power c : images_ok bias images c -> rip c=w64(o+901) -> reg c RSI=pw ->
 exists t,G.run perm pol 5 c=Some t /\ rip t=w64(bias+(d+935)) /\ (forall r,reg t r=reg c r) /\
 (forall x,byte t x=byte c x) /\ (forall k j,kbit t k j=kbit c k j) /\ zf t=zf c /\ cf t=cf c /\
 (forall z j,(5<=z)%nat -> lane t z j=lane c z j) /\
 forall j,(j<8)%nat -> forall i,(i<5)%nat -> lane t i j=power_row c j i.
Proof.
 intros M PC SI;destruct (decoder c M) as [Map Fit].
 symbolic Map Fit code_ro code_x (proj1 blocks) using side.
 all: lazymatch goal with
 | |- rip _=_ => rewrite PC;f_equal;ring
 | |- forall j,(j<8)%nat -> _ => intros j J i I;unfold power_row;do 5 (destruct i as [|i];[sym_eval;unfold vload;f_equal;lia|]);lia
 | |- forall z j,(5<=z)%nat -> _ => intros;sym_eval;reflexivity
 | |- forall r,reg _ r=_ => intros;sym_eval;reflexivity
 | |- forall x,byte _ x=_ => intros;sym_eval;reflexivity
 | |- forall k j,kbit _ k j=_ => intros;sym_eval;reflexivity
 | |- _ => idtac
 end.
Qed.
Local Lemma operand_lea c : images_ok bias images c -> rip c=w64(o+940) -> reg c RDI=pt ->
 exists t,G.run perm pol 1 c=Some t /\ rip t=w64(bias+(d+947)) /\ reg t R8=pt+960 /\
 (forall r,r<>R8 -> reg t r=reg c r) /\ (forall x,byte t x=byte c x) /\ (forall k j,kbit t k j=kbit c k j) /\
 zf t=zf c /\ cf t=cf c /\ forall z j,lane t z j=lane c z j.
Proof.
 intros M PC DI;destruct (decoder c M) as [Map Fit].
 symbolic Map Fit code_ro code_x (proj1 (proj2 blocks)) using side.
 all: lazymatch goal with
 | |- rip _=_ => rewrite PC;f_equal;ring
 | |- forall r,r<>_ -> _ => intros;sym_eval;reflexivity
 | |- forall x,byte _ x=_ => intros;sym_eval;reflexivity
 | |- forall k j,kbit _ k j=_ => intros;sym_eval;reflexivity
 | |- forall z j,lane _ z j=_ => intros;sym_eval;reflexivity
 | |- _ => idtac
 end.
Qed.

Definition literal_at off:=le_value (firstn 8 (skipn (Z.to_nat off) code)).
Lemma literal_values : literal_at 0xb80=1 /\ literal_at 0xb88=radix-19 /\ literal_at 0xb90=radix-18 /\
 literal_at 0xb98=radix-20 /\ literal_at 0xba0=2*(radix-19).
Proof. vm_compute;repeat split. Qed.

Lemma code_length : Z.of_nat (length code)=2984.
Proof. vm_compute;reflexivity. Qed.
Local Lemma lit c off v : loaded c o code -> literal_at off=v -> 0<=off -> off+8<=2984 -> load 8 c (o+off)=v.
Proof. intros Map L A B;rewrite (literal _ _ _ _ Map) by (rewrite ?code_length;lia);exact L. Qed.
Lemma lane_range s z j : 0<=lane s z j<2^64.
Proof. rewrite <-w64_lane;apply w64_range. Qed.
Lemma w64_land a b : 0<=a<2^64 -> 0<=b<2^64 -> w64 (Z.land a b)=Z.land a b.
Proof.
 intros A B;unfold w64,trunc;rewrite <-Z.land_ones,<-Z.land_assoc,(Z.land_ones b) by lia.
 rewrite Z.mod_small by lia;reflexivity.
Qed.
Lemma land_range a b : 0<=a<2^64 -> 0<=b<2^64 -> 0<=Z.land a b<2^64.
Proof. intros A B;rewrite <-(w64_land a b A B);apply w64_range. Qed.
Ltac words := repeat match goal with
 | |- context[w64 (Z.land ?a ?b)] => rewrite (w64_land a b) by
     (repeat first [apply lane_range|apply load8_range|apply land_range];fail)
 end.
Ltac nat_tests J := repeat match goal with |- context[(?a <? ?b)%nat] =>
 let E:=fresh in assert (E:(a <? b)%nat=true) by (apply Nat.ltb_lt;lia);rewrite E;clear E end;cbn [andb orb].
Ltac atoms := repeat match goal with |- context[?a =? ?b] => destruct (a =? b) end;reflexivity.

Lemma byte_mask f : (forall j,(8<=j)%nat -> f j=false) -> w64 (bits_value 16 f)=bits_value 8 f.
Proof.
 intro High;destruct (proj1 (BitWords.bits_value_spec 16 f)) as [L H].
 change (2^Z.of_nat 16) with 65536 in H;rewrite w64_small by lia.
 exact (BitWords.zero_extended 8 8 f High).
Qed.
Ltac falsify := repeat progress (rewrite ?Bool.andb_false_r,?Bool.orb_false_r;cbn [andb orb]);try reflexivity.

Local Lemma test_masks c : images_ok bias images c -> rip c=w64(o+952) -> reg c RDI=pt -> reg c RSI=pw ->
 (forall j,lane c 29 j=radix-1) ->
 exists t,G.run perm pol 20 c=Some t /\ rip t=w64(bias+(d+1079)) /\ reg t R8=pw /\
 (forall r,r<>R8 -> r<>R10 -> reg t r=reg c r) /\ (forall x,byte t x=byte c x) /\ 0<=reg t R10<256 /\
 (forall z j,(5<=z<10 \/ 12<=z)%nat -> lane t z j=lane c z j) /\
 forall j,(j<8)%nat -> (forall i,(i<5)%nat -> lane t i j=vload c (pt+64*Z.of_nat i) j) /\
 kbit t 4 j=high_test (fun i=>lane c i j) (-1) /\
 Z.testbit (reg t R10) (Z.of_nat j)=(high_test (fun i=>lane c i j) 1 || high_test (fun i=>vload c (pt+64*Z.of_nat i) j) 0 ||
   high_test (fun i=>lane c i j) (-1))%bool.
Proof.
 intros M PC DI SI Mask;destruct (decoder c M) as [Map Fit].
 pose proof code_length as Len.
 symbolic Map Fit code_ro code_x (proj1 (proj2 (proj2 blocks))) using side.
 all: match goal with |- context[w64 (bits_value 16 ?f)] =>
   assert (High:forall j,(8<=j)%nat -> f j=false) by
     (intros j J;sym_eval;unfold enabled,selected;cbn [Nat.eqb orb];sym_eval;
      rewrite (proj2 (Nat.ltb_ge j 8) J);falsify);rewrite (byte_mask f High) | |- _ => idtac end.
 all: lazymatch goal with
 | |- rip _=_ => rewrite PC;f_equal;ring
 | |- forall r,r<>_ -> _ => intros;sym_eval;reflexivity
 | |- forall x,byte _ x=_ => intros;sym_eval;reflexivity
 | |- 0<=bits_value 8 ?f => exact (proj1 (proj1 (BitWords.bits_value_spec 8 f)))
 | |- bits_value 8 ?f<256 => exact (proj2 (proj1 (BitWords.bits_value_spec 8 f)))
 | |- forall z j,_ -> lane _ z j=_ => intros;sym_eval;reflexivity
 | |- forall j,(j<8)%nat -> _ => idtac
 end.
 intros j J;split;[|split].
 - intros i I;do 5 (destruct i as [|i];[sym_eval;reflexivity|]);lia.
 - sym_eval;unfold enabled,selected;cbn [Nat.eqb orb];sym_eval;unfold high_test;cbn [Z.of_nat];sym_clean.
   rewrite ?Mask,?(lit c 2968 (radix-20) Map) by (try reflexivity;lia).
   nat_tests J;words;replace (radix-19+-1) with (radix-20) by ring;atoms.
 - match goal with |- Z.testbit (bits_value 8 ?f) _=_ => rewrite (proj2 (BitWords.bits_value_spec 8 f) j J) end.
   sym_eval;unfold enabled,selected;cbn [Nat.eqb orb];sym_eval;unfold high_test;cbn [Z.of_nat];sym_clean.
   rewrite ?Mask,?(lit c 2952 (radix-19) Map),?(lit c 2960 (radix-18) Map),?(lit c 2968 (radix-20) Map) by (try reflexivity;lia).
   nat_tests J;words;replace (radix-19+-1) with (radix-20) by ring;replace (radix-19+1) with (radix-18) by ring;atoms.
Qed.

Local Lemma raw_stores_block c : images_ok bias images c -> rip c=w64(o+1084) -> reg c RDI=pt ->
 exists t,G.run perm pol 5 c=Some t /\ rip t=w64(bias+(d+1119)) /\ (forall r,reg t r=reg c r) /\
 (forall k j,kbit t k j=kbit c k j) /\ (forall z j,lane t z j=lane c z j) /\
 (forall j i,(j<8)%nat -> (i<5)%nat -> load 8 t (pt+960+64*Z.of_nat i+8*Z.of_nat j)=lane c i j) /\
 (forall x,x<pt+960 \/ pt+1280<=x -> byte t x=byte c x).
Proof.
 intros M PC DI;destruct (decoder c M) as [Map Fit].
 pose proof code_length as Len.
 symbolic Map Fit code_ro code_x (proj1 (proj2 (proj2 (proj2 blocks)))) using side.
 all: lazymatch goal with
 | |- rip _=_ => rewrite PC;f_equal;ring
 | |- forall j i,(j<8)%nat -> _ => intros j i J I;do 5 (destruct i as [|i];[cbn [Z.of_nat];sym_eval;reflexivity|]);lia
 | |- _ => intros;sym_eval;reflexivity
 end.
Qed.

Local Lemma select_block c : images_ok bias images c -> rip c=w64(o+1124) -> reg c RDI=pt ->
 exists t,G.run perm pol 6 c=Some t /\ rip t=w64(bias+(d+1163)) /\ (forall r,reg t r=reg c r) /\ (forall x,byte t x=byte c x) /\
 (forall z j,(5<=z)%nat -> lane t z j=lane c z j) /\
 forall j,(j<8)%nat -> forall i,(i<5)%nat -> lane t i j=if kbit c 4 j then lane c i j else load 8 c (pt+960+64*Z.of_nat i+8*Z.of_nat j).
Proof.
 intros M PC DI;destruct (decoder c M) as [Map Fit].
 pose proof code_length as Len.
 symbolic Map Fit code_ro code_x (proj1 (proj2 (proj2 (proj2 (proj2 blocks))))) using side.
 all: lazymatch goal with
 | |- rip _=_ => rewrite PC;f_equal;ring
 | |- forall j,(j<8)%nat -> _ => intros j J i I;do 5 (destruct i as [|i];[
     cbn [Z.of_nat];sym_eval;unfold masked,enabled,selected;cbn [Nat.eqb orb];sym_eval;nat_tests J;
     destruct (kbit c 4 j);cbn [negb];sym_clean;[reflexivity|unfold vload;f_equal;lia]|]);lia
 | |- _ => intros;sym_eval;reflexivity
 end.
Qed.

Local Lemma signs_block c : images_ok bias images c -> rip c=w64(o+1163) -> reg c RDI=pt ->
 (forall j,lane c 29 j=radix-1) -> (forall j,lane c 28 j=19) ->
 exists t,G.run perm pol 27 c=Some t /\ rip t=w64(bias+(d+1340)) /\ reg t R8=pt+320 /\
 (forall r,r<>R8 -> reg t r=reg c r) /\ (forall x,x<pt \/ pt+320<=x -> byte t x=byte c x) /\
 (forall z j,(22<=z)%nat -> lane t z j=lane c z j) /\ forall j,(j<8)%nat -> forall i,(i<5)%nat ->
 lane t i j=signed (fun i=>lane c i j) (Z.testbit (reg c R9) (Z.of_nat j)) i /\
 load 8 t (pt+64*Z.of_nat i+8*Z.of_nat j)=signed (fun i=>lane c i j) (Z.testbit (reg c R9) (Z.of_nat j)) i.
Proof.
 intros M PC DI Mask Nineteen;destruct (decoder c M) as [Map Fit].
 pose proof code_length as Len.
 symbolic Map Fit code_ro code_x (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 blocks)))))) using side.
 all: lazymatch goal with
 | |- rip _=_ => rewrite PC;f_equal;ring
 | |- forall j,(j<8)%nat -> _ => idtac
 | |- _ => intros;sym_eval;reflexivity
 end.
 intros j J i I;unfold signed,Scale.native_neg,finite,five.
 do 5 (destruct i as [|i];[cbn [Z.of_nat];split;sym_eval;unfold masked,enabled,selected;cbn [Nat.eqb orb];sym_eval;
   rewrite ?Mask,?Nineteen,?(lit c 2944 1 Map),?(lit c 2976 (2*(radix-19)) Map) by (try reflexivity;lia);nat_tests J;
   rewrite w64_if,?w64_vpsubq,?w64_lane;unfold parity_native;reflexivity|]);lia.
Qed.

Local Lemma code_apart : pt+1280<=o \/ o+2984<=pt.
Proof.
 destruct (Z_le_gt_dec (pt+1280) o) as [L|L];[now left|];destruct (Z_le_gt_dec (o+2984) pt) as [R|R];[now right|exfalso].
 assert (Len:Z.of_nat (length code)=2984) by (vm_compute;reflexivity).
 set (x:=Z.max pt o).
 assert (W:writable pol x=true) by (apply write_point;unfold x;lia).
 assert (K:(Z.to_nat (x-o)<length code)%nat) by (apply Nat2Z.inj_lt;rewrite Z2Nat.id,Len;unfold x;lia).
 pose proof (code_ro _ K) as F;rewrite Z2Nat.id in F by (unfold x;lia).
 replace (o+(x-o)) with x in F by ring;congruence.
Qed.

Local Lemma outputs_block c : images_ok bias images c -> rip c=w64(o+1345) -> reg c RDI=pt -> reg c RSP=top ->
 exists t,G.run perm pol 14 c=Some t /\ rip t=load 8 c top /\ reg t RSP=top+8 /\ reg t RAX=reg c R10 mod 2^32 /\
 (forall r,r<>RAX -> r<>RSP -> reg t r=reg c r) /\ (forall z j,(11<=z)%nat -> lane t z j=lane c z j) /\
 (forall j i,(j<8)%nat -> (i<5)%nat -> load 8 t (pt+960+64*Z.of_nat i+8*Z.of_nat j)=lane c i j /\
   load 8 t (pt+640+64*Z.of_nat i+8*Z.of_nat j)=Decode.one i) /\
 (forall x,x<pt+640 \/ pt+1280<=x -> byte t x=byte c x).
Proof.
 intros M PC DI SP;destruct (decoder c M) as [Map Fit].
 pose proof code_length as Len;pose proof code_apart as Apart.
 symbolic Map Fit code_ro code_x (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 blocks)))))) using side.
 all: lazymatch goal with
 | |- rip _=_ => sym_eval;reflexivity
 | |- forall j i,(j<8)%nat -> _ => intros j i J I;do 5 (destruct i as [|i];[cbn [Z.of_nat];split;sym_eval;
     rewrite ?(lit c 2944 1 Map) by (try reflexivity;lia);reflexivity|]);lia
 | |- _ => intros;sym_eval;reflexivity
 end.
Qed.

Local Lemma after c u n : images_ok bias images c -> G.run perm pol n c=Some u -> images_ok bias images u.
Proof. intros M Run;exact (images_after _ _ _ _ _ _ ro M (Permissions.run_erases _ _ _ _ _ Run)). Qed.
Local Lemma frame' : 0<=top-24 /\ top<2^64. Proof. lia. Qed.
Local Lemma read_slots x : top-24<=x<top -> G.readable perm x=true. Proof. intro;apply read_stack;lia. Qed.

(* The product kernel through 0xa57 for every lane. *)
Local Lemma product_at site rhs c : calls site 0xa57 -> images_ok bias images c -> rip c=w64(bias+(d+site)) ->
 reg c RSP=top -> reg c R8=rhs -> 0<=rhs /\ rhs+320<=2^64 -> rhs mod 64=0 -> rhs+320<=top-24 \/ top<=rhs ->
 (forall x,rhs<=x<rhs+320 -> G.readable perm x=true) ->
 (forall j k,(k<4)%nat -> lane c (28+k) j=FieldLiterals.constant k) ->
 exists t,G.run perm pol product_ticks c=Some t /\ rip t=w64(bias+(d+(site+5))) /\ reg t RSP=top /\
 KernelCalls.kept top 3 c t /\ (forall j k,(k<4)%nat -> lane t (28+k) j=FieldLiterals.constant k) /\
 forall j,(j<8)%nat -> forall i,(i<5)%nat ->
 lane t i j=Decode.mul kernel (fun i=>lane c i j) (fun i=>load 8 c (rhs+64*Z.of_nat i+8*Z.of_nat j)) i.
Proof.
 intros Route M PC SP R8 Fit Al Apart Rows Constants.
 destruct (DecoderCalls.enter bias top perm pol ro text frame' read_slots write_stack _ _ _ Route M PC SP)
   as (a & Run1 & PCa & SPa & Reta & Keepa & La).
 destruct (DecoderCalls.loads bias top perm pol ro text a rhs (after _ _ _ M Run1) PCa
   ltac:(destruct Keepa as [G _];rewrite G by discriminate;exact R8) Fit Al Rows)
   as (b & Run2 & PCb & Keepb & SPb & Bb & Lb).
 destruct (DecoderCalls.body bias top perm pol ro text frame' read_slots write_stack 0xa79 _ _ (d+(site+5)) b
   DecoderCalls.product_route (proj1 DecoderCalls.encoded) (after _ _ _ (after _ _ _ M Run1) Run2) PCb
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

Local Ltac regs_from K := let G:=fresh in destruct K as (G & _ & _ & _ & _);rewrite G by discriminate.
Local Lemma constant_mask : FieldLiterals.constant 1=radix-1. Proof. reflexivity. Qed.
Local Lemma constant_nineteen : FieldLiterals.constant 0=19. Proof. reflexivity. Qed.

Theorem finish c : images_ok bias images c -> rip c=w64(o+901) -> reg c RSP=top ->
 load 8 c top=w64(bias+(d+ret)) -> reg c RDI=pt -> reg c RSI=pw ->
 (forall j k,(k<4)%nat -> lane c (28+k) j=FieldLiterals.constant k) ->
 (forall j,(j<8)%nat -> let y:=slot c 1 j in split_field y /\ squared (power_row c j) /\
   forall i,(i<5)%nat -> slot c 0 j i=DecompressionRadix51.u_digits (Decode.yy kernel y) i /\ slot c 3 j i=Decode.uv kernel y i) ->
 exists n t,G.run perm pol n c=Some t /\ rip t=w64(bias+(d+ret)) /\ reg t RSP=top+8 /\
 (forall r,r<>RAX -> r<>R8 -> r<>R10 -> r<>RSP -> reg t r=reg c r) /\ 0<=reg t RAX<256 /\
 (forall j k,(k<4)%nat -> lane t (28+k) j=FieldLiterals.constant k) /\
 (forall j,(j<8)%nat -> let out:=Decode.finish kernel (slot c 1 j) (Z.testbit (reg c R9) (Z.of_nat j)) (power_row c j) in
   Z.testbit (reg t RAX) (Z.of_nat j)=Decode.valid out /\ forall i,(i<5)%nat ->
   slot t 0 j i=Decode.ox out i /\ slot t 1 j i=Decode.oy out i /\ slot t 2 j i=Decode.oz out i /\ slot t 3 j i=Decode.ot out i) /\
 (forall x,~(pt<=x<pt+1280) -> ~(top-24<=x<top) -> byte t x=byte c x).
Proof.
 intros M0 PC0 SP0 Ret DI0 SI0 C0 In.
 destruct sites as (S935 & S947 & S1079 & S1119 & S1340).
 assert (A960:(pt+960) mod 64=0) by (apply aligned_plus;[exact point_aligned|reflexivity]).
 assert (A320:(pt+320) mod 64=0) by (apply aligned_plus;[exact point_aligned|reflexivity]).
 (* 901: the power rows *)
 destruct (load_power c M0 PC0 SI0) as (s1 & X1 & PC1 & G1 & B1 & K1 & Z1 & F1 & Hi1 & L1).
 pose proof (after _ _ _ M0 X1) as M1.
 assert (C1:forall j k,(k<4)%nat -> lane s1 (28+k) j=FieldLiterals.constant k) by (intros;rewrite Hi1 by lia;auto).
 (* 935: square *)
 destruct (DecoderCalls.square bias top perm pol ro text frame' read_slots write_stack 935 s1 S935 M1 PC1
   ltac:(rewrite G1;exact SP0) C1) as (s2 & X2 & PC2 & SP2 & Keep2 & L2).
 pose proof (after _ _ _ M1 X2) as M2.
 assert (DI2:reg s2 RDI=pt) by (regs_from Keep2;rewrite G1;exact DI0).
 (* 940: R8 *)
 destruct (operand_lea s2 M2 ltac:(rewrite PC2;f_equal;lia) DI2) as (s3 & X3 & PC3 & R8_3 & G3 & B3 & K3 & Z3 & F3 & L3).
 pose proof (after _ _ _ M2 X3) as M3.
 (* 947: times uv *)
 destruct (product_at 947 (pt+960) s3 S947 M3 ltac:(rewrite PC3;f_equal;lia) ltac:(rewrite G3 by discriminate;exact SP2)
   R8_3 ltac:(lia) A960 ltac:(lia) ltac:(intros x X;apply read_high;lia)
   ltac:(intros j k K;rewrite L3;exact (proj2 (L2 j) k K))) as (s4 & X4 & PC4 & SP4 & Keep4 & C4 & L4).
 pose proof (after _ _ _ M3 X4) as M4.
 (* 952: tests *)
 destruct (test_masks s4 M4 ltac:(rewrite PC4;f_equal;lia)
   ltac:(regs_from Keep4;rewrite G3 by discriminate;exact DI2)
   ltac:(regs_from Keep4;rewrite G3 by discriminate;regs_from Keep2;rewrite G1;exact SI0)
   ltac:(intro j;rewrite <-constant_mask;exact (C4 j 1%nat ltac:(lia))))
   as (s5 & X5 & PC5 & R8_5 & G5 & B5 & R10_5 & Hi5 & L5).
 pose proof (after _ _ _ M4 X5) as M5.
 (* 1079: times the power *)
 destruct (product_at 1079 pw s5 S1079 M5 ltac:(rewrite PC5;f_equal;lia)
   ltac:(rewrite G5 by discriminate;exact SP4) R8_5 power power_aligned ltac:(lia) read_power
   ltac:(intros j k K;rewrite Hi5 by lia;exact (C4 j k K))) as (s6 & X6 & PC6 & SP6 & Keep6 & C6 & L6).
 pose proof (after _ _ _ M5 X6) as M6.
 assert (DI6:reg s6 RDI=pt) by (regs_from Keep6;rewrite G5 by discriminate;regs_from Keep4;rewrite G3 by discriminate;exact DI2).
 (* 1084: raw root *)
 destruct (raw_stores_block s6 M6 ltac:(rewrite PC6;f_equal;lia) DI6) as (s7 & X7 & PC7 & G7 & K7 & L7 & St7 & B7).
 pose proof (after _ _ _ M6 X7) as M7.
 (* 1119: times sqrt(-1) *)
 destruct (DecoderCalls.sqrt bias top perm pol ro text frame' read_slots write_stack 1119 s7 S1119 M7 PC7
   ltac:(rewrite G7;exact SP6) read_sqrt ltac:(intros j k K;rewrite L7;exact (C6 j k K)))
   as (s8 & X8 & PC8 & SP8 & Keep8 & L8).
 pose proof (after _ _ _ M7 X8) as M8.
 (* 1124: select *)
 destruct (select_block s8 M8 ltac:(rewrite PC8;f_equal;lia) ltac:(regs_from Keep8;rewrite G7;exact DI6))
   as (s9 & X9 & PC9 & G9 & B9 & Hi9 & L9).
 pose proof (after _ _ _ M8 X9) as M9.
 assert (C9:forall j k,(k<4)%nat -> lane s9 (28+k) j=FieldLiterals.constant k) by
   (intros j k K;rewrite Hi9 by lia;exact (proj2 (L8 j) k K)).
 (* 1163: sign *)
 destruct (signs_block s9 M9 ltac:(rewrite PC9;f_equal;lia) ltac:(rewrite G9;regs_from Keep8;rewrite G7;exact DI6)
   ltac:(intro j;rewrite <-constant_mask;exact (C9 j 1%nat ltac:(lia)))
   ltac:(intro j;rewrite <-constant_nineteen;exact (C9 j 0%nat ltac:(lia))))
   as (s10 & X10 & PC10 & R8_10 & G10 & B10 & Hi10 & L10).
 pose proof (after _ _ _ M9 X10) as M10.
 (* 1340: times y *)
 destruct (product_at 1340 (pt+320) s10 S1340 M10 ltac:(rewrite PC10;f_equal;lia)
   ltac:(rewrite G10,G9 by discriminate;exact SP8) R8_10 ltac:(lia) A320 ltac:(lia)
   ltac:(intros x X;apply read_low;lia) ltac:(intros j k K;rewrite Hi10 by lia;exact (C9 j k K)))
   as (s11 & X11 & PC11 & SP11 & Keep11 & C11 & L11).
 pose proof (after _ _ _ M10 X11) as M11.
 (* 1345: outputs and return *)
 destruct (outputs_block s11 M11 ltac:(rewrite PC11;f_equal;lia)
   ltac:(regs_from Keep11;rewrite G10,G9 by discriminate;regs_from Keep8;rewrite G7;exact DI6) SP11)
   as (t & X12 & PC12 & SP12 & RAX12 & G12 & Hi12 & St12 & B12).
 (* the run *)
 pose proof (Permissions.run_append _ _ _ _ _ _ _ X11 X12) as A11.
 pose proof (Permissions.run_append _ _ _ _ _ _ _ X10 A11) as A10.
 pose proof (Permissions.run_append _ _ _ _ _ _ _ X9 A10) as A9.
 pose proof (Permissions.run_append _ _ _ _ _ _ _ X8 A9) as A8.
 pose proof (Permissions.run_append _ _ _ _ _ _ _ X7 A8) as A7.
 pose proof (Permissions.run_append _ _ _ _ _ _ _ X6 A7) as A6.
 pose proof (Permissions.run_append _ _ _ _ _ _ _ X5 A6) as A5.
 pose proof (Permissions.run_append _ _ _ _ _ _ _ X4 A5) as A4.
 pose proof (Permissions.run_append _ _ _ _ _ _ _ X3 A4) as A3.
 pose proof (Permissions.run_append _ _ _ _ _ _ _ X2 A3) as A2.
 pose proof (Permissions.run_append _ _ _ _ _ _ _ X1 A2) as Run.
 (* frames *)
 destruct Keep2 as (G2 & _ & _ & K2 & B2);destruct Keep4 as (G4 & _ & _ & K4 & B4);destruct Keep6 as (G6 & _ & _ & K6 & B6).
 destruct Keep8 as (G8 & _ & _ & K8 & B8);destruct Keep11 as (G11 & _ & _ & K11 & B11).
 cbn [Z.of_nat Pos.of_succ_nat] in B2,B4,B6,B8,B11.
 assert (E6:forall x,~(top-24<=x<top) -> byte s6 x=byte c x).
 { intros x X;rewrite B6,B5,B4,B3,B2,B1 by lia;reflexivity. }
 assert (E8:forall x,~(top-24<=x<top) -> ~(pt+960<=x<pt+1280) -> byte s8 x=byte c x).
 { intros x X Y;rewrite B8,B7,E6 by lia;reflexivity. }
 assert (E11:forall x,~(top-24<=x<top) -> ~(pt+960<=x<pt+1280) -> ~(pt<=x<pt+320) -> byte s11 x=byte c x).
 { intros x X Y Z;rewrite B11,B10,B9,E8 by lia;reflexivity. }
 assert (Rbytes:forall a,(forall k,0<=k<8 -> ~(top-24<=a+k<top) /\ ~(pt+960<=a+k<pt+1280) /\ ~(pt<=a+k<pt+320)) ->
   load 8 s11 a=load 8 c a) by (intros a H;apply load_ext;intros k K;apply E11;apply H;lia).
 assert (R9same:reg s9 R9=reg c R9) by (rewrite G9;rewrite G8 by discriminate;rewrite G7,G6 by discriminate;
   rewrite G5,G4 by discriminate;rewrite G3,G2 by discriminate;apply G1).
 assert (R10same:reg s11 R10=reg s5 R10) by (rewrite G11,G10,G9 by discriminate;rewrite G8 by discriminate;
   rewrite G7,G6 by discriminate;reflexivity).
 exists (5+(square_ticks+(1+(product_ticks+(20+(product_ticks+(5+(sqrt_ticks+(6+(27+(product_ticks+14)))))))))))%nat,t.
 split;[exact Run|split].
 { rewrite PC12,<-Ret;apply load_ext;intros k K;apply E11;lia. }
 split;[exact SP12|split].
 { intros r AX R8' R10' SP';rewrite G12 by assumption;rewrite G11,G10,G9 by assumption;rewrite G8 by assumption.
   rewrite G7,G6 by assumption;rewrite G5,G4 by assumption;rewrite G3,G2 by assumption;apply G1. }
 split;[rewrite RAX12,R10same,Z.mod_small by lia;exact R10_5|].
 split;[intros j k K;rewrite Hi12 by lia;exact (C11 j k K)|].
 split.
 2:{ intros x X Y;rewrite B12 by lia;apply E11;lia. }
 intros j J;cbv zeta.
 destruct (In j J) as (Y & T & Fields);cbv zeta in Y,T,Fields.
 set (y:=slot c 1 j) in *;set (tt:=power_row c j) in *;set (sign:=Z.testbit (reg c R9) (Z.of_nat j)).
 set (uF:=DecompressionRadix51.u_digits (Decode.yy kernel y)).
 set (qF:=Decode.mul kernel (Decode.sq kernel tt) (Decode.uv kernel y)).
 set (rawF:=Decode.mul kernel uF tt).
 set (adjF:=if high_test qF (-1) then Decode.mul kernel rawF sqrt_limbs else rawF).
 destruct (Decode.setup_ok kernel y (proj1 NativeProduct.multiplication) Y) as (_ & _ & U & _).
 destruct (Decode.mul_ok _ _ _ (proj1 NativeProduct.multiplication) (bounded_split _ U) (squared_split _ T)) as [XB _].
 destruct (Decode.mul_ok _ _ _ (proj1 NativeProduct.multiplication) (bounded_split _ XB) sqrt_bound) as [IB _].
 assert (AB:bounded adjF) by (unfold adjF;destruct (high_test qF (-1));[exact IB|exact XB]).
 (* lanes *)
 assert (V2:forall i,(i<5)%nat -> lane s2 i j=Decode.sq kernel tt i).
 { intros i I;rewrite (proj1 (L2 j)) by exact I;apply sq_ext;intros k K;apply L1;assumption. }
 assert (V4:forall i,(i<5)%nat -> lane s4 i j=qF i).
 { intros i I;rewrite (L4 j J i I);apply mul_ext.
   - intros k K;rewrite L3;apply V2,K.
   - intros k K;rewrite <-(proj2 (Fields k K));unfold slot;apply load_ext;intros m M;rewrite B3,B2,B1 by lia.
     f_equal;lia. }
 assert (U5:forall i,(i<5)%nat -> vload s4 (pt+64*Z.of_nat i) j=uF i).
 { intros i I;transitivity (slot c 0 j i);[|exact (proj1 (Fields i I))];unfold vload,slot;cbn [Z.of_nat].
   rewrite Z.mul_0_r,Z.add_0_r;apply load_ext;intros m M;rewrite B4,B3,B2,B1 by lia;reflexivity. }
 destruct (L5 j J) as (V5 & Neg5 & Ok5).
 assert (Neg:kbit s5 4 j=high_test qF (-1)) by (rewrite Neg5;apply high_test_ext,V4).
 assert (Ok:Z.testbit (reg s5 R10) (Z.of_nat j)=(high_test qF 1 || high_test uF 0 || high_test qF (-1))%bool).
 { rewrite Ok5,(high_test_ext _ _ 1 V4),(high_test_ext _ _ (-1) V4),(high_test_ext _ _ 0 U5);reflexivity. }
 assert (V6:forall i,(i<5)%nat -> lane s6 i j=rawF i).
 { intros i I;rewrite (L6 j J i I);apply mul_ext.
   - intros k K;rewrite V5,U5 by exact K;reflexivity.
   - intros k K;apply load_ext;intros m M;rewrite B5,B4,B3,B2,B1 by lia;reflexivity. }
 assert (V8:forall i,(i<5)%nat -> lane s8 i j=Decode.mul kernel rawF sqrt_limbs i).
 { intros i I;rewrite (proj1 (L8 j)) by exact I;apply mul_ext;[intros k K;rewrite L7;apply V6,K|reflexivity]. }
 assert (V9:forall i,(i<5)%nat -> lane s9 i j=adjF i).
 { intros i I;rewrite L9 by assumption;rewrite K8,K7,K6,Neg.
   unfold adjF;destruct (high_test qF (-1));[apply V8,I|].
   transitivity (load 8 s7 (pt+960+64*Z.of_nat i+8*Z.of_nat j));[apply load_ext;intros m M;apply B8;lia|].
   rewrite St7 by assumption;apply V6,I. }
 set (xF:=if xorb (canonical_odd adjF) sign then finite (neg_digits adjF) else adjF).
 assert (V10:forall i,(i<5)%nat -> lane s10 i j=xF i /\ load 8 s10 (pt+64*Z.of_nat i+8*Z.of_nat j)=xF i).
 { intros i I;destruct (L10 j J i I) as [La Lo];rewrite R9same in La,Lo;fold sign in La,Lo.
   rewrite (signed_ext _ _ sign V9 i I),signed_spec in La,Lo by first [exact AB|exact I];exact (conj La Lo). }
 assert (V11:forall i,(i<5)%nat -> lane s11 i j=Decode.mul kernel xF y i).
 { intros i I;rewrite (L11 j J i I);apply mul_ext.
   - intros k K;apply V10,K.
   - intros k K;unfold y,slot;apply load_ext;intros m M;rewrite B10,B9,E8 by lia;f_equal;lia. }
 assert (Out:Decode.finish kernel y sign tt=Decode.Output (high_test qF 1 || high_test uF 0 || high_test qF (-1)) xF y
   Decode.one (Decode.mul kernel xF y)) by reflexivity.
 rewrite Out;cbn [Decode.valid Decode.ox Decode.oy Decode.oz Decode.ot].
 split;[rewrite RAX12,R10same,Z.mod_small by lia;exact Ok|].
 intros i I;split;[|split;[|split]].
 - unfold slot;replace (pt+320*Z.of_nat 0+64*Z.of_nat i+8*Z.of_nat j) with (pt+64*Z.of_nat i+8*Z.of_nat j) by lia.
   transitivity (load 8 s11 (pt+64*Z.of_nat i+8*Z.of_nat j));[apply load_ext;intros m M;apply B12;lia|].
   rewrite <-(proj2 (V10 i I));apply load_ext;intros m M;apply B11;lia.
 - unfold y,slot;apply load_ext;intros m M;rewrite B12 by lia;apply E11;lia.
 - unfold slot;replace (pt+320*Z.of_nat 2+64*Z.of_nat i+8*Z.of_nat j) with (pt+640+64*Z.of_nat i+8*Z.of_nat j) by lia.
   exact (proj2 (St12 j i J I)).
 - unfold slot;replace (pt+320*Z.of_nat 3+64*Z.of_nat i+8*Z.of_nat j) with (pt+960+64*Z.of_nat i+8*Z.of_nat j) by lia.
   rewrite (proj1 (St12 j i J I));apply V11,I.
Qed.
End Finish.
