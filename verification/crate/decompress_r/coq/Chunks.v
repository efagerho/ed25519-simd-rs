From Coq Require Import List ZArith Lia Bool.
From Machine Require Import sym.regions.ByteMemory.
From Machine.core Require Bits.
From Machine.core.theory Require BitWords.
From Curve25519 Require Import Radix51 Field.
From Curve25519.group Require Import PrimeField Affine Decompression.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.Pow2 Require Pow2Caller Linked Pow2Spec.
From Ed25519Simd.Decode Require Import Kernels Power.
From Curve25519 Require Import Radix51Digits.
From Ed25519Simd.Decode Require Import Unpack Decode Glue Caller.
Local Open Scope Z_scope.
Local Opaque Pow2Caller.execute8 Linked.chain.

Definition count (pair:bool) := if pair then 16%nat else 8%nat.
Definition base ptr (second:bool) := if second then ptr+256 else ptr.
Definition power_input k flat ptr second n :=
 slots(prepared k (unpack flat (base ptr second) (n mod 8)%nat) (sign flat (base ptr second) (n mod 8)%nat)) 3%nat (n/8)%nat.
Definition pair_powers k flat ptr :=
 Pow2Caller.execute8 Linked.square_code Linked.multiply_code Linked.chain
 (power_input k flat ptr false) (power_input k flat ptr true) (fun _ _ _=>0).
Definition lane_output k flat ptr pair j :=
 let second:=Nat.leb 8 j in let lane:=(j mod 8)%nat in
 let y:=unpack flat (base ptr second) lane in
 let t:=if pair:bool then fun i=>cell (pair_powers k flat ptr) ((if second then 5 else 0)+i)%nat lane
        else single k (slots(prepared k y (sign flat (base ptr second) lane)) 3%nat) in
 scheduled k y (sign flat (base ptr second) lane) t.
Definition returned k flat ptr pair :=
 Bits.bits_value (count pair) (fun j=>valid(lane_output k flat ptr pair j)).

Lemma power_input_cell k flat ptr second i j : verified k Multiply=true -> byte_memory flat -> (j<8)%nat ->
 cell (power_input k flat ptr second) i j=uv k (unpack flat (base ptr second) j) i.
Proof.
 intros M B J;unfold cell,power_input. replace ((i*8+j)/8)%nat with i by (apply Nat.div_unique with (r:=j);lia).
 replace ((i*8+j) mod 8)%nat with j by (apply Nat.mod_unique with (q:=i);lia). rewrite prepared_product;auto. exact (proj1(unpack_correct _ _ j B J)).
Qed.

Local Lemma paired_correct k flat ptr : verified k Multiply=true -> byte_memory flat ->
 forall second j, (j<8)%nat ->
 let y:=unpack flat (base ptr second) j in
 let t i:=cell (pair_powers k flat ptr) ((if second then 5 else 0)+i)%nat j in
 squared t /\ value t=power (value(uv k y)) exponent.
Proof.
 intros M Bytes second j J y t.
 assert (B:forall side i lane,(i<5)%nat -> (lane<8)%nat ->
    0<=cell (power_input k flat ptr side) i lane<split).
 { intros side i lane I L. rewrite power_input_cell by auto.
   destruct(unpack_correct flat (base ptr side) lane Bytes L) as [Y _].
   destruct(setup_ok _ _ M Y) as [_ [_ [_ [U _]]]]. specialize (U i I). lia. }
 destruct (Linked.linked_pow2_correct _ _ (fun _ _ _=>0)
   (fun i lane I L=>conj (B false i lane I L) (B true i lane I L)) second j J) as [Bounds Value].
 split.
 - intros i I. specialize(Bounds i I). change (0<=t i<=Pow2Spec.public_bound i) in Bounds.
   clear -Bounds I. destruct i as [|[|[|[|[|i]]]]];try lia;cbn in Bounds |- *;lia.
 - change (pack t mod prime = (field_at (if second then power_input k flat ptr true else power_input k flat ptr false) 0 j ^ Pow2Spec.exponent) mod prime) in Value.
   assert (F:field_at (if second then power_input k flat ptr true else power_input k flat ptr false) 0 j=pack (uv k y)).
   { destruct second;unfold field_at,pack,limbs,y;cbn [Nat.add]; now rewrite !power_input_cell by assumption. }
   rewrite F in Value. unfold value. rewrite <-pow_value by (vm_compute;discriminate).
   apply residue_eq;exact Value.
Qed.

Definition lane_claim k flat ptr pair j :=
 let o:=lane_output k flat ptr pair j in let z:=read_le 32 flat (ptr+32*Z.of_nat j) in
 let x:=value(ox o) in let y:=residue(z mod 2^255) in
 (* Strict consumers distinguish the 19 noncanonical encodings using Y. *)
 (field_bound (fun _=>radix-1) (oy o) /\ pack (oy o)=z mod 2^255) /\
 split_field(ox o) /\ split_field(oy o) /\ split_field(oz o) /\ split_field(ot o) /\
 value(oy o)=y /\ value(oz o)=1%fp /\ value(ot o)=(x*y)%fp /\
 if Z.testbit (returned k flat ptr pair) (Z.of_nat j)
 then on_curve x y /\ has_sign (Z.testbit z 255) x /\
      (forall a,on_curve a y -> has_sign (Z.testbit z 255) a -> a=x)
 else forall a, ~on_curve a y.

Theorem decode_chunks k : verified k Multiply=true -> verified k ChainMultiply=true -> verified k Square=true ->
 forall flat ptr pair, byte_memory flat ->
 0<=returned k flat ptr pair<2^Z.of_nat(count pair) /\
 forall j,(j<count pair)%nat -> lane_claim k flat ptr pair j.
Proof.
 intros M C S flat ptr pair B.
 destruct (BitWords.bits_value_spec (count pair) (fun j=>valid(lane_output k flat ptr pair j))) as [Range Bits].
 split;[exact Range|]. intros j J. set (second:=Nat.leb 8 j). set (lane:=(j mod 8)%nat).
 assert (L:(lane<8)%nat) by (unfold lane;apply Nat.mod_upper_bound;lia).
 set (ptr':=base ptr second). set (y:=unpack flat ptr' lane).
 destruct(unpack_correct flat ptr' lane B L) as [Y [Val Sign]]. fold y in Y,Val.
 assert (Addr: ptr'+32*Z.of_nat lane=ptr+32*Z.of_nat j).
 { unfold ptr',base,second,lane,count in *. destruct pair;cbn in J;destruct (Nat.leb_spec 8 j); assert (D:=Nat.div_mod j 8 ltac:(lia));assert (R:=Nat.mod_upper_bound j 8 ltac:(lia));lia. }
 unfold encoded in Val,Sign. rewrite Addr in Val,Sign.
 assert (F:output_spec y (sign flat ptr' lane) (lane_output k flat ptr pair j)).
 { unfold lane_output; fold second lane ptr' y. rewrite prepared_product by assumption.
   assert (TP:squared (if pair then fun i=>cell (pair_powers k flat ptr) ((if second then 5 else 0)+i)%nat lane else single k (uv k y))).
   { destruct pair;[exact (proj1(paired_correct _ _ _ M B second lane L))|].
     destruct(setup_ok _ _ M Y) as [_ [_ [_ [UV _]]]];exact(proj1(single_power _ _ C S UV)). }
   rewrite scheduled_finish by assumption. apply finish_correct; auto.
   all: destruct pair.
   - exact (proj2(paired_correct _ _ _ M B second lane L)).
   - destruct (setup_ok _ _ M Y) as [_ [_ [_ [UV _]]]]. destruct(single_power _ _ C S UV) as [_ E].
     apply congruent_value in E. unfold value. rewrite <-pow_value by (vm_compute;discriminate). exact E. }
 unfold output_spec in F. change (residue (pack y)) with (value y) in F.
 assert (Vy:value y=residue (read_le 32 flat (ptr+32*Z.of_nat j) mod 2^255)) by (unfold value;now rewrite Val).
 rewrite Vy,Sign in F. unfold lane_claim. fold (returned k flat ptr pair) in Bits.
 rewrite (Bits j J).
 assert (Raw: field_bound (fun _=>radix-1) y /\ pack y = read_le 32 flat (ptr+32*Z.of_nat j) mod 2^255).
 { split;[apply unpack_strict|exact Val]. }
 split;[exact Raw|]. destruct F as [X [Yb [Zb [Tb [Ey [Ez [Et Meaning]]]]]]].
 split;[exact X|]. split;[exact Yb|]. split;[exact Zb|]. split;[exact Tb|].
 split;[exact Ey|]. split;[exact Ez|]. split;[exact Et|].
 destruct (valid(lane_output k flat ptr pair j));[|exact Meaning].
 destruct Meaning as [Curve Sig]. split;[exact Curve|]. split;[exact Sig|].
 intros a A AS; eapply unique_signed_root;eassumption.
Qed.

Definition chunk_mask k flat ptr pair offset :=
 Bits.bits_value 8 (fun j=>valid(lane_output k flat ptr pair ((if Z.eqb offset 0 then 0 else 8)+j)%nat)).
Local Opaque lane_output.
Lemma returned_by_caller h p k flat ptr pair pad : Caller.caller_result h p pair pad ->
 Caller.return_value h p pair pad (chunk_mask k flat ptr pair)=returned k flat ptr pair.
Proof.
 intro C;rewrite Caller.return_value_ok by exact C. destruct pair;[|reflexivity].
 exact (BitWords.join_packed 8 8 (fun j=>valid(lane_output k flat ptr true j))).
Qed.
