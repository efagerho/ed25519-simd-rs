(* The two comparisons choose finishing and continuing lanes independently.
   Only a finishing lane receives the two physical trailer words. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Program Permissions BlockWalk.
From Ed25519Simd.Sha512Challenge Require Image CoreInitial.
Import ListNotations. Local Open Scope Z_scope.
Module Guard:=Machine.core.Access.

Definition slot s d:=reg s RSP+d.
Definition field s d j:=vload s (slot s d) j.
Definition finished s j:=reg s RSI=?field s 640 j.
Definition continuing s j:=reg s RSI<?field s 640 j.
Definition padded s z j:=if (z=?14)%nat && finished s j then field s 512 j
 else if (z=?15)%nat && finished s j then field s 576 j else lane s z j.
Definition result s t:=(forall g,reg t g=reg s g) /\ (forall a,byte t a=byte s a) /\
 (forall j,kbit t 4 j=(j<?8)%nat && finished s j /\ kbit t 5 j=(j<?8)%nat && continuing s j) /\
 forall z j,z<>24%nat -> (j<8)%nat -> lane t z j=padded s z j.

Theorem insert a code s : encoded_at code 732 Image.padding_ops -> loaded s a code -> 0<=a ->
 a+Z.of_nat(length code)<=2^64 -> rip s=w64(a+732) -> reg s RSP mod 64=0 ->
 reg s RSP+704<=2^64 -> exists t,
 Guard.run (Guard.Permissions (within a (Z.of_nat(length code))) (within (slot s 512) 192)) CoreInitial.readonly 5 s=Some t /\
 rip t=w64(a+771) /\ result s t.
Proof.
 intros [Room [Bytes Valid]] Code Lo Hi Start Align End.
 assert (EA:forall u d pc,(forall g,reg u g=reg s g) -> 0<=d<=640 -> ea u 64 pc (Image.at_ 4 d)=slot s d).
 { intros u d pc G D;change (w64(reg u RSP+0+disp_value 64 (disp_for 64 RSP d))=slot s d).
   rewrite disp_value_for,Z.add_0_r,G by lia;apply w64_small;unfold slot;pose proof (reg_range s RSP);lia. }
 assert (Al:forall d,d mod 64=0 -> slot s d mod 64=0) by (intros d D;unfold slot;rewrite Z.add_mod,Align,D by lia;reflexivity).
 assert (Read:forall d n,512<=d -> d+Z.of_nat n<=704 -> Guard.span_ok (within (slot s 512) 192) (slot s d) n=true)
   by (intros;apply span_within;unfold slot;pose proof(reg_range s RSP);lia).
 assert (Part:forall d j,(j<8)%nat -> 512<=d<=640 -> Guard.span_ok (within (slot s 512) 192) (slot s d+8*Z.of_nat j) 8=true).
 { intros d j J D;apply span_within;unfold slot;pose proof (reg_range s RSP);lia. }
 set (u:=with_pc (set_vec s 24 (fun _=>reg s RSI)) (a+738)).
 set (v:=with_pc (set_mask u 4 (fun j=>(j<?8)%nat && enabled u 0 j && (lane u 24 j=?vload u (slot s 640) j))) (a+746)).
 set (m:=with_pc (set_mask v 5 (fun j=>(j<?8)%nat && enabled v 0 j && cmp_holds 1 (lane v 24 j) (vload v (slot s 640) j))) (a+755)).
 set (h:=with_pc (set_vec m 14 (masked m 4 false 14 (vload m (slot s 512)))) (a+763)).
 set (t:=with_pc (set_vec h 15 (masked h 4 false 15 (vload h (slot s 576)))) (a+771)).
 assert (Path:checked_path (within (slot s 512) 192) CoreInitial.readonly (a+732) Image.padding_ops s t).
 { eapply (next_at _ _ a 732 738 _ _ _ u);[reflexivity|exact Start|intros x n []|reflexivity|].
   eapply (next_at _ _ a 738 746 _ _ _ v);[reflexivity|reflexivity| | |].
   - refine (single_span _ (ea u 64 (a+746) (Image.at_ 4 640)) 64 _);rewrite EA by (reflexivity || lia);apply Read;lia.
   - cbn [exec Image.padding_operand vsrc_value tuple];rewrite EA by (reflexivity || lia);reflexivity.
   - eapply (next_at _ _ a 746 755 _ _ _ m);[reflexivity|reflexivity| | |].
     + refine (single_span _ (ea v 64 (a+755) (Image.at_ 4 640)) 64 _);rewrite EA by (reflexivity || lia);apply Read;lia.
     + cbn [exec Image.padding_operand vsrc_value tuple];rewrite EA by (reflexivity || lia);reflexivity.
     + eapply (next_at _ _ a 755 763 _ _ _ h);[reflexivity|reflexivity| | |].
       * apply masked_qwords_allowed;[discriminate|intros;rewrite EA by (reflexivity || lia);apply Part;lia].
       * cbn [exec Image.padding_operand tuple];rewrite EA,Al by (reflexivity || lia);reflexivity.
       * eapply (next_at _ _ a 763 771 _ _ _ t);[reflexivity|reflexivity| | |constructor].
         -- apply masked_qwords_allowed;[discriminate|intros;rewrite EA by (reflexivity || lia);apply Part;lia].
         -- cbn [exec Image.padding_operand tuple];rewrite EA,Al by (reflexivity || lia);reflexivity. }
 assert (Mask:forall j,kbit m 4 j=(j<?8)%nat && finished s j /\ kbit m 5 j=(j<?8)%nat && continuing s j).
 { intros j;unfold m;rewrite !kbit_with_pc,kbit_set_mask_other by discriminate;rewrite kbit_set_mask_same.
   unfold v;rewrite kbit_with_pc,kbit_set_mask_same;unfold u;unfold cmp_holds,enabled, Step.selected,finished,continuing,field;
   repeat first [rewrite lane_with_pc|rewrite lane_set_mask|rewrite lane_set_vec_same|rewrite w64_idem];
   change (w64 (reg s RSI)) with (w64(w64(gprs s RSI)));rewrite w64_idem;fold (reg s RSI).
   destruct (Nat.ltb_spec j 8) as [J|J];[rewrite (proj2 (Nat.ltb_lt j 64) ltac:(lia))|destruct (j<?64)%nat];split;reflexivity. }
 exists t;split;[eapply (path_in_image _ _ a code 732 Image.padding_ops _ _ Path Valid Room Bytes Code Lo Hi);intros;reflexivity|].
 split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Mask|]]]].
 intros z j NZ J;unfold t;rewrite lane_with_pc.
 destruct (Nat.eq_dec z 15) as [->|N15].
 - rewrite lane_set_vec_same;unfold masked,enabled, Step.selected;change (kbit h 4 j) with (kbit m 4 j).
   rewrite (proj1(Mask j)),(proj2(Nat.ltb_lt j 8) J);unfold padded;cbn [Nat.eqb andb orb].
   destruct (finished s j);[apply w64_small,load8_range|apply w64_idem].
 - rewrite lane_set_vec_other by exact N15;unfold h;rewrite lane_with_pc. destruct (Nat.eq_dec z 14) as [->|N14].
   + rewrite lane_set_vec_same;unfold masked,enabled, Step.selected;rewrite (proj1(Mask j)),(proj2(Nat.ltb_lt j 8) J).
     unfold padded;cbn [Nat.eqb andb orb];destruct (finished s j);[apply w64_small,load8_range|apply w64_idem].
   + rewrite lane_set_vec_other by exact N14;unfold m,v,u;repeat first [rewrite lane_with_pc|rewrite lane_set_mask|rewrite lane_set_vec_other by assumption].
     unfold padded;rewrite (proj2 (Nat.eqb_neq _ _) N14),(proj2 (Nat.eqb_neq _ _) N15);reflexivity.
Qed.
