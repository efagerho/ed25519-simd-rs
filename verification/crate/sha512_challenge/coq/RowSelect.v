(* The five-instruction vector test at the shared row-loader entry. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Program Permissions BitWords.
From Ed25519Simd.Sha512Challenge Require Import RowDispatch MixedRows.
From Ed25519Simd.Sha512Challenge Require Image RowFrame CoreTail RowReturn FastRows.
Import ListNotations. Local Open Scope Z_scope.

Definition limit := LEA RAX (Mem R8 None (Disp8 64)).
Definition broadcast := VPBROADCASTQr 24 RAX.
Definition compare := VPCMPUQ 1 0 24 (VMem (Mem R11 None NoDisp)) 6.
Definition displacement := Z.of_nat(pos Image.Tails)-Z.of_nat(FastRows.offset 0).
Definition ops := [limit;broadcast;compare;KORTESTW 1 1;JCC CondNE true displacement].
Definition linked code := RowReturn.linked_at code Image.Rows ops /\
 (pos Image.Rows+length(flat_map encode ops)=FastRows.offset 0)%nat.
Definition short s j := (j<?8)%nat && (row_length s j<?reg s R8+64).
Definition mask s := bits_value 16 (short s).

Lemma full_iff s : mask s=0 <-> forall j,(j<8)%nat -> FastRows.eligible s j.
Proof.
 unfold mask;rewrite bits_value_zero. split.
 - intros Zero j J. specialize (Zero j ltac:(lia)). unfold short in Zero.
   rewrite (proj2 (Nat.ltb_lt _ _) J) in Zero;now apply Z.ltb_ge.
 - intros All j J;unfold short;destruct (Nat.ltb_spec j 8) as [Live|Past];[apply Z.ltb_ge,All,Live|reflexivity].
Qed.

Definition route s := if mask s=?0 then FastRows.offset 0 else pos Image.Tails.
Local Opaque Image.offset Image.listing.
Lemma selected s :
 (route s=FastRows.offset 0 /\ forall j,(j<8)%nat -> FastRows.eligible s j) \/
 route s=pos Image.Tails.
Proof.
 unfold route;generalize (full_iff s);generalize (mask s);intros bits All.
 destruct (bits=?0) eqn:E;[left;split;[reflexivity|apply All,Z.eqb_eq,E]|now right].
Qed.

Theorem select code origin s :
 linked code -> loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(pos Image.Rows)) -> reg s R11+64<=2^64 -> reg s R8+64<2^64 ->
 exists t,Guard.run (permissions code origin (within (reg s R11) 64)) CoreTail.no_stores 5 s=Some t /\
 rip t=w64(origin+Z.of_nat(route s)) /\ RowFrame.frame 24 s t.
Proof.
 intros [[Room [Bytes Valid]] End] Map Lo Hi PC Lens Limit.
 set (a:=origin+Z.of_nat(pos Image.Rows)) in *.
 set (p1:=next a limit). set(p2:=next p1 broadcast). set(p3:=next p2 compare).
 set (p4:=next p3 (KORTESTW 1 1)). set(p5:=next p4 (JCC CondNE true displacement)).
 set (u:=with_pc (set_reg s RAX (w64(reg s R8+64))) p1).
 set (v:=with_pc (set_vec u 24 (fun _=>reg u RAX)) p2).
 set (b:=with_pc (set_mask v 1 (fun j=>(j<?8)%nat && enabled v 0 j &&
   cmp_holds 6 (lane v 24 j) (vload v (ea v 64 p3 (Mem R11 None NoDisp)) j))) p3).
 assert (Word:bits_value 16 (fun j=>kbit b 1 j || kbit b 1 j)=mask s).
 { apply bits_value_ext;intros j J;rewrite orb_diag. unfold b;rewrite kbit_with_pc,kbit_set_mask_same.
   rewrite (proj2 (Nat.ltb_lt j 64) ltac:(lia));unfold short,enabled, Step.selected,cmp_holds;cbn [Nat.eqb andb].
   destruct (Nat.ltb_spec j 8) as [Live|Past];[|reflexivity].
   unfold vload,row_length,address. change ((load 8 s (w64(reg s R11+0+0)+8*Z.of_nat j)<?lane v 24 j)=
     (load 8 s (w64(reg s R11+8*Z.of_nat j))<?reg s R8+64)).
   rewrite !Z.add_0_r,(w64_small _ (reg_range s R11)).
   rewrite (w64_small (reg s R11+8*Z.of_nat j)) by (pose proof (reg_range s R11);lia).
   unfold v,u;autorewrite with reads;rewrite ?lane_set_vec_same,?reg_set_reg_same,?w64_idem.
   rewrite w64_small by (pose proof (reg_range s R8);lia);reflexivity. }
 set (f:=with_pc (set_flags b (Some (mask s=?0)) (Some (mask s=?65535))) p4).
 set (t:=with_pc f (if negb(mask s=?0) then p5+displacement else p5)).
 assert (Path:checked_path (within (reg s R11) 64) CoreTail.no_stores a ops s t).
 { eapply next_instruction with (u:=u);[exact PC|intros x n []|unfold limit,u;cbn [exec ea tuple disp_value];rewrite Z.add_0_r;reflexivity|].
   eapply next_instruction with (u:=v);[reflexivity|intros x n []|reflexivity|].
   eapply next_instruction with (u:=b);[reflexivity| |reflexivity|].
   - intros x n [[= <- <-]|[]];change (Guard.span_ok (within (reg s R11) 64) (w64(reg s R11+0+0)) 64=true).
     rewrite !Z.add_0_r,(w64_small _ (reg_range s R11));apply span_within;[apply (proj1(reg_range _ _))|exact Lens|lia|lia].
   - eapply next_instruction with (u:=f);[reflexivity|intros x n []|cbn [exec];unfold f;now rewrite Word|].
     eapply next_instruction with (u:=t);[reflexivity|intros x n []|reflexivity|constructor]. }
 exists t;split;[eapply (path_in_image _ _ _ _ _ _ _ _ Path);eauto;reflexivity|].
 split.
 - unfold t;rewrite rip_with_pc.
   assert (Fall:p5=origin+Z.of_nat(FastRows.offset 0)).
   { rewrite <-End,Nat2Z.inj_add. unfold p5,p4,p3,p2,p1,next,len,a,ops.
     cbn [flat_map];rewrite !length_app,!Nat2Z.inj_add;cbn [length];ring. }
   unfold route,displacement;rewrite Fall;destruct (mask s=?0);cbn [negb];f_equal;ring.
 - unfold t,f,b,v,u;RowFrame.updates.
Qed.
