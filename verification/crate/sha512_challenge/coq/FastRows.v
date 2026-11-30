(* Each full-width row fetches one pointer followed by 64 message bytes.
   The eight loads share the prefix proof with the variable-length route. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Program Access.
From Ed25519Simd.Sha512Challenge Require Import RowDispatch MixedRows.
From Ed25519Simd.Sha512Challenge Require RowReturn RowFrame CoreRows CoreTail Image.
Import ListNotations. Local Open Scope Z_scope.
Definition offset j := if (j<?8)%nat then (pos(Image.Fast j)-length(encode(Image.get_pointer j)))%nat
 else pos Image.FullAdvance.
Definition linked code := forall j,(j<8)%nat ->
 let off:=offset j in let bs:=encode(Image.get_pointer j) in
 (off+length bs<=length code)%nat /\ firstn (length bs) (skipn off code)=bs /\ valid(Image.get_pointer j)=true /\
 (off+length bs=pos(Image.Fast j))%nat /\ (pos(Image.Fast j)+7=offset (S j))%nat.

Local Opaque Image.offset Image.listing.
Definition eligible s j := reg s R8+64<=row_length s j.
Lemma pointer code origin s j :
 linked code -> (j<8)%nat -> loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(offset j)) -> address s R9 j+8<=2^64 ->
 exists t,Guard.run (permissions code origin (within (address s R9 j) 8)) CoreTail.no_stores 1 s=Some t /\
 rip t=w64(origin+Z.of_nat(pos(Image.Fast j))) /\ reg t R10=row_pointer s j /\ RowFrame.frame (8+j)%nat s t.
Proof.
 intros Link J Map Lo Hi PC Fit;destruct (Link j J) as [Room [Bytes [Valid [Next _]]]].
 set (a:=origin+Z.of_nat(offset j)) in *.
 set (t:=with_pc (set_reg s R10 (row_pointer s j)) (a+Z.of_nat(length(encode(Image.get_pointer j))))).
 assert (Path:checked_path (within (address s R9 j) 8) CoreTail.no_stores a [Image.get_pointer j] s t).
 { eapply next_instruction with (u:=t);[exact PC| | |constructor].
   - intros x n [[= <- <-]|[]];change (Guard.span_ok (within (address s R9 j) 8)
       (ea s 1 (a+Z.of_nat(length(encode(Image.get_pointer j)))) (Image.descriptor_slot R9 j)) 8=true).
     rewrite slot_address;apply span_within;[apply (proj1 (w64_range _))|exact Fit|lia|lia].
   - unfold t,row_pointer;cbn [Image.get_pointer exec tuple];now rewrite slot_address. }
 exists t;split.
 - eapply (path_in_image _ _ _ _ _ _ _ _ Path);cbn [flat_map forallb];rewrite ?app_nil_r,?Valid;auto.
 - unfold t;split;[rewrite rip_with_pc,<-Next,Nat2Z.inj_add;unfold a;f_equal;ring|].
   split;[rewrite reg_with_pc,reg_set_reg_same;apply w64_small,load8_range|RowFrame.updates].
Qed.

Definition native code := forall origin s,
 loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(offset 0)) -> (forall j,(j<8)%nat -> fits s j /\ eligible s j) ->
 exists n t,Guard.run (permissions code origin (permitted_data s)) CoreTail.no_stores n s=Some t /\
 rip t=w64(origin+Z.of_nat(pos Image.FullAdvance)) /\ prefix s 8 t.

Theorem checked code : linked code -> CoreRows.native code -> native code.
Proof.
 intros Link Bodies origin s Map Lo Hi Entry Bounds.
 refine (sequence code origin s offset Entry _ Map 8%nat ltac:(lia)).
 intros j u J [Args Done Kept] MapU PC.
 destruct (Bounds _ J) as [Fit Full]. destruct (data_at _ _ Args j) as [_ [Fits _]].
 destruct (input_rows _ _ Args j) as [L [_ [_ [_ Off]]]].
 assert (Enough:reg u R8+64<=row_length u j) by (rewrite L,Off;exact Full).
 destruct (proj2 Fits Fit) as [_ Range];destruct (Range ltac:(lia)) as [Pointers Room].
 assert (Used:used u j=64) by (unfold used;lia).
 destruct (pointer _ _ _ _ Link J MapU Lo Hi PC Pointers) as [v [Ptr [At [Addr Frame]]]].
 pose proof (RowFrame.integer _ _ _ Frame R8 ltac:(repeat split;discriminate)) as O.
 assert (Base:CoreTail.base v=msg u j) by (unfold CoreTail.base,msg;now rewrite Addr,O).
 destruct (Bodies CoreRows.Fast origin j v J (loaded_after _ _ _ _ _ _ Ptr MapU) Lo Hi At
   ltac:(change (CoreTail.base v+64<=2^64);rewrite Base;now rewrite Used in Room))
   as [t [Load [End [Row Bytes]]]].
 exists 2%nat,t;split.
 - eapply (run_append _ _ 1 1);eapply run_weaken_reads;[|exact Ptr| |exact Load];
     intros x Read;unfold reads;rewrite (proj2 (Z.leb_le (reg u R8) (row_length u j)) ltac:(lia));apply orb_true_iff;right;
     apply orb_true_iff;[left;exact Read|right;now rewrite Used,<-Base].
 - rewrite <-(proj2 (proj2 (proj2 (proj2 (Link j J))))),Nat2Z.inj_add,Z.add_assoc.
   split;[exact End|]. split;[eapply RowFrame.compose;eassumption|].
   intros i I;rewrite Bytes by exact I;unfold row,CoreRows.output.
   rewrite (proj2 (Z.ltb_ge (row_length u j-reg u R8) 0) ltac:(lia)),
     (proj2 (Z.ltb_ge (row_length u j-reg u R8) 64) ltac:(lia)),Base.
   unfold byte;now rewrite (RowFrame.memory _ _ _ Frame).
Qed.
