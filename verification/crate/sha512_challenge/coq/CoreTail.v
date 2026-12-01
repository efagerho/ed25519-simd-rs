(* The two masks constructed for a partial message row select the original
   message prefix and the byte immediately following it. *)
From Coq Require Import ZArith List Bool Strings.Byte Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Octets Program Permissions.
Module Guard := Machine.core.Access.
From Ed25519Simd.Sha512Challenge Require RowFrame Image Loader.
Import ListNotations. Local Open Scope Z_scope.

Definition offset j := Image.offset (Image.Partial j) Image.listing.
Definition encoded z := flat_map encode (Image.partial_ops z).
Definition linked code := forall j,(j<8)%nat ->
 let chunk:=encoded (8+j)%nat in
 (offset j+length chunk<=length code)%nat /\ firstn (length chunk) (skipn (offset j) code)=chunk /\
 forallb valid (Image.partial_ops (8+j)%nat) = true.
Definition base s := w64(reg s R10+reg s R8).
Definition row_byte s r i :=
 if Z.of_nat i =? r then 128 else
 if Z.of_nat i <? r then State.byte s (base s+Z.of_nat i) else 0.

Lemma message_byte s msg off i : (off<=length msg<off+64)%nat ->
 (forall k,(k<length msg-off)%nat -> State.byte s (base s+Z.of_nat k) =
   Z.of_N (Byte.to_N (nth (off+k)%nat msg x00))) ->
 row_byte s (Z.of_nat (length msg-off)) i = Z.of_N (Byte.to_N (Loader.row_byte msg off i)).
Proof.
 intros Len Bytes. unfold Loader.row_byte,row_byte.
 rewrite (proj2 (Nat.ltb_ge (length msg) off) ltac:(lia)),(proj2 (Nat.leb_gt 64 (length msg-off)) ltac:(lia)),
   Loader.partial_correct by lia.
 destruct (Nat.eqb_spec i (length msg-off)),(Z.eqb_spec (Z.of_nat i) (Z.of_nat (length msg-off)));
   try lia;try reflexivity.
 destruct (Nat.ltb_spec i (length msg-off)),(Z.ltb_spec (Z.of_nat i) (Z.of_nat (length msg-off)));
   try lia;try reflexivity;apply Bytes;lia.
Qed.

Lemma one_mark r : 0<=r<64 ->
  trunc 64 (Z.shiftl (trunc 64 1) (r mod 64))=2^r /\ 0<2^r<2^64.
Proof.
 intros R. change (trunc 64 1) with 1. rewrite (Z.mod_small r) by lia.
 rewrite Z.shiftl_mul_pow2,Z.mul_1_l by lia. unfold trunc.
 pose proof (Z.pow_pos_nonneg 2 r ltac:(lia) ltac:(lia)).
 pose proof (Z.pow_lt_mono_r 2 r 64 ltac:(lia) ltac:(lia)).
 rewrite (Z.mod_small (2^r) (2^64)) by lia;split;lia.
Qed.

Lemma mask_bits r i : 0<=r -> (0<=i)%Z ->
 Z.testbit (2^r) i=(i=?r) /\ Z.testbit (2^r-1) i=(i<?r).
Proof.
 intros R I. rewrite Z.pow2_bits_eqb by lia. rewrite Z.eqb_sym. split;[reflexivity|].
 change (Z.testbit (Z.pred (2^r)) i=(i<?r)). rewrite <-Z.ones_equiv. destruct (Z.ltb_spec i r); [apply Z.ones_spec_low|apply Z.ones_spec_high];lia.
Qed.

Lemma partial_path pol addr z s r :
 rip s=w64 addr -> reg s RCX=r -> 0<=r<64 -> base s+r<=2^64 -> z<>24%nat ->
 (forall i,(i<64)%nat -> vbyte (lane s 24) i=128) ->
 exists t, checked_path (within (base s) r) pol addr (Image.partial_ops z) s t /\
 rip t=w64(addr+34) /\ (forall a,byte t a=byte s a) /\
 forall i,(i<64)%nat -> vbyte (lane t z) i=row_byte s r i.
Proof.
 intros At Count Range Fit Dist Marker.
 destruct (one_mark r Range) as [Bit Bound].
 unfold Image.partial_ops.
 eassert (Shift: forall v next,reg v RAX=1 -> reg v RCX=r ->
    exists u,exec pol (SHIFTcl true W64 RAX) next v=Some u /\ rip u=w64 next /\
    reg u RAX=2^r /\ reg u R8=reg v R8 /\ reg u R10=reg v R10 /\
    (forall q j,lane u q j=lane v q j) /\ forall a,byte u a=byte v a).
 { intros v next A C. cbn [exec width_bits];rewrite A,C. fold (trunc 64 1). rewrite Bit.
   destruct (r mod 64 =? 0); (eexists;split;[reflexivity|]);repeat split;
     change (w64 (2^r)=2^r);apply w64_small;lia. }
 set (v:=with_pc (set_reg s RAX 1) (addr+5)).
 destruct (Shift v (addr+5+3) eq_refl Count) as
   [u [One [PC [A [B [D [V M]]]]]]].
 assert (Low:forall k,(k<64)%nat ->
   (k<?64)%nat && Z.testbit (w64 (trunc 64 (reg u RAX-1))) (Z.of_nat k)=(Z.of_nat k<?r)).
 { intros k K;rewrite (proj2 (Nat.ltb_lt _ _) K),A.
   change (trunc 64 (2^r-1)) with (w64 (2^r-1)). rewrite w64_idem,w64_small by lia.
   apply mask_bits;lia. }
 eexists;split.
 - eapply next_instruction with (u:=v);[exact At|intros a n []|reflexivity|].
   eapply next_instruction;[reflexivity|intros a n []|exact One|].
   eapply next_instruction;[rewrite PC;reflexivity|intros a n []|reflexivity|].
   eapply next_instruction;[reflexivity|intros a n []|reflexivity|].
   eapply next_instruction;[reflexivity|intros a n []|reflexivity|].
   eapply next_instruction;[reflexivity| |reflexivity|].
   + apply masked_bytes_allowed;intros k K Active.
     change ((k<?64)%nat && Z.testbit (w64(trunc 64 (reg u RAX-1))) (Z.of_nat k)=true) in Active.
     rewrite (Low k K) in Active.
     apply Z.ltb_lt in Active. unfold Image.tail_source,ea; cbn [scale_factor disp_value].
     rewrite Z.mul_1_r,Z.add_0_r.
     change (Guard.span_ok (within (base s) r) (w64(reg u R10+reg u R8)+Z.of_nat k) 1=true).
     rewrite D,B. change (Guard.span_ok (within (base s) r) (base s+Z.of_nat k) 1=true).
     apply span_within;pose proof (w64_range (reg s R10+reg s R8));unfold base in *;lia.
   + eapply next_instruction;[reflexivity|intros a n []|reflexivity|constructor].
 - split.
   { rewrite rip_with_pc.
     repeat match goal with |- context [Z.of_nat (length (encode ?op))] =>
       let n:=eval lazy in (Z.of_nat (length (encode op))) in change (Z.of_nat (length (encode op))) with n end.
     f_equal;ring. }
   split;[exact M|].
   intros i I.
   match goal with |- vbyte (lane (with_pc ?t _) z) i = _ =>
     change (vbyte (lane t z) i=row_byte s r i) end.
   rewrite register_byte by (try exact I;intros;destruct (enabled _ _ _);apply vbyte_range).
   match goal with |- context [enabled ?t 2%nat _] => set (q:=t) end.
   match goal with |- context [enabled ?t 1%nat i] => set (l:=t) end.
   assert (K1 : enabled l 1 i=(Z.of_nat i=?r)).
   { change ((i<?64)%nat && Z.testbit (reg u RAX) (Z.of_nat i)=(Z.of_nat i=?r)).
     rewrite (proj2 (Nat.ltb_lt _ _) I),A;apply mask_bits;lia. }
   assert (K2 : forall k,(k<64)%nat -> enabled q 2 k=(Z.of_nat k<?r)).
   { exact Low. }
   unfold row_byte. rewrite K1.
   destruct (Z.of_nat i=?r).
   + unfold l,vbyte. rewrite lane_with_pc,lane_set_vec.
     rewrite (proj2 (Nat.eqb_neq 24 z) ltac:(congruence)).
     change (byte_of (lane u 24 (i/8)%nat) (Z.of_nat (i mod 8))=128).
     rewrite V;exact (Marker i I).
   + unfold l. match goal with |- vbyte (lane (with_pc ?t _) z) i = ?rhs =>
       change (vbyte (lane t z) i=rhs) end.
     rewrite register_byte.
     * rewrite K2 by exact I. destruct (Z.of_nat i<?r);[|reflexivity].
       unfold Image.tail_source,ea. cbn [tuple scale_factor disp_value]. rewrite Z.mul_1_r,Z.add_0_r.
       change (State.byte u (w64(reg u R10+reg u R8)+Z.of_nat i)=State.byte s (w64(reg s R10+reg s R8)+Z.of_nat i)).
       rewrite D,B,M;reflexivity.
     * intros k K;destruct (enabled q 2 k);[unfold State.byte;apply Z.mod_pos_bound|];lia.
     * exact I.
Qed.

Definition no_stores := Policy (fun _ => false).
Definition native code := forall origin j s r,
  (j<8)%nat -> loaded s origin code -> 0<=origin ->
  origin+Z.of_nat (length code)<=2^64 -> rip s=w64(origin+Z.of_nat(offset j)) ->
  reg s RCX=r -> 0<=r<64 -> base s+r<=2^64 ->
  (forall i,(i<64)%nat -> vbyte (lane s 24) i=128) ->
  exists t, Guard.run (Guard.Permissions (within origin (Z.of_nat(length code))) (within (base s) r))
    no_stores 7 s=Some t /\ rip t=w64(origin+Z.of_nat(offset j)+34) /\
    RowFrame.frame (8+j)%nat s t /\ forall i,(i<64)%nat -> vbyte (lane t (8+j)%nat) i=row_byte s r i.

Theorem checked code : linked code -> native code.
Proof.
 intros Link origin j s r J Map Lo Hi At Count Range Fit Marker.
 destruct (partial_path no_stores _ (8+j)%nat s r At Count Range Fit ltac:(lia) Marker)
   as [t [Path [PC [_ Out]]]].
 exists t;split.
 2: { split;[exact PC|]. split;[|exact Out].
      eapply path_frame;[apply RowFrame.same|apply RowFrame.compose| |exact Path].
      intros i In next u v;apply RowFrame.partial,In. }
 destruct (Link _ J) as [Room [Bytes Valid]].
 exact (path_in_image _ _ _ _ _ _ _ _ Path Valid Room Bytes Map Lo Hi ltac:(reflexivity)).
Qed.
