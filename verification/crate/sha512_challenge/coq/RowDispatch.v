(* Execute the two unsigned comparisons that select a message row. Borrow
   skips even the pointer-array load. The second branch selects a full or
   byte-masked row from the actual remaining length. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Program Permissions.
Module Guard:=Machine.core.Access.
From Ed25519Simd.Sha512Challenge Require Image CoreTail CoreRows RowFrame.
Import ListNotations. Local Open Scope Z_scope.

Definition pos l := Image.offset l Image.listing.
Definition rel target next := Z.of_nat(pos target)-Z.of_nat(pos next).
Inductive test := Length | Pointer.
Definition start stage j := match stage with Length=>Image.TailRow j | Pointer=>Image.SelectRow j end.
Definition fall stage j := match stage with Length=>Image.SelectRow j | Pointer=>Image.Partial j end.
Definition target stage j := match stage with Length=>Image.Empty j | Pointer=>Image.Full j end.
Definition ops stage j := match stage with
 | Length=>[Image.get_length j;Image.remaining;JCC CondB true (rel (target Length j) (fall Length j))]
 | Pointer=>[Image.get_pointer j;Image.compare_size;JCC CondAE true (rel (target Pointer j) (fall Pointer j))]
 end.
Definition packed stage j := flat_map encode (ops stage j).
Definition linked code := forall stage j,(j<8)%nat ->
 let off:=pos (start stage j) in let bs:=packed stage j in
 (off+length bs<=length code)%nat /\ firstn (length bs) (skipn off code)=bs /\
 forallb valid (ops stage j)=true /\ (off+length bs=pos (fall stage j))%nat.
Definition address s b j := w64(reg s b+8*Z.of_nat j).
Definition row_length s j := load 8 s (address s R11 j).
Definition row_pointer s j := load 8 s (address s R9 j).
Definition after_test stage j s length offset :=
 match stage with
 | Length=>if length <? offset then target Length j else fall Length j
 | Pointer=>if reg s RCX <? 64 then fall Pointer j else target Pointer j
 end.
Definition read_base stage s j := address s (match stage with Length=>R11|Pointer=>R9 end) j.
Definition same_inputs s t := (forall a,byte t a=byte s a) /\ (forall z j,lane t z j=lane s z j) /\
 reg t R8=reg s R8 /\ reg t R9=reg s R9 /\ reg t R11=reg s R11.
Definition stored_count stage s j :=
 match stage with Length=>w64(row_length s j-reg s R8) | Pointer=>reg s RCX end.
Definition stored_pointer stage s j :=
 match stage with Length=>reg s R10 | Pointer=>row_pointer s j end.
Definition len i := Z.of_nat(length (encode i)).
Definition next a i := a+len i.

Lemma slot_address s b j pc0 : ea s 1 pc0 (Image.descriptor_slot b j)=address s b j.
Proof. unfold ea,Image.descriptor_slot,address;rewrite disp_value_for by lia;now rewrite Z.add_0_r. Qed.

Lemma after_address origin stage j k a n :
 a=origin+Z.of_nat(pos (start stage j)) ->
 (pos(start stage j)+length(packed stage j)=pos(fall stage j))%nat ->
 n=a+Z.of_nat(length(packed stage j)) ->
 (if k:bool then n+rel (target stage j) (fall stage j) else n)=
 origin+Z.of_nat(pos (if k then target stage j else fall stage j)).
Proof. unfold rel;intros -> Eq ->. apply (f_equal Z.of_nat) in Eq. rewrite Nat2Z.inj_add in Eq;destruct k;lia. Qed.

Lemma length_path origin j s :
 let a:=origin+Z.of_nat(pos(start Length j)) in
 rip s=w64 a -> address s R11 j+8<=2^64 ->
 (pos(start Length j)+length(packed Length j)=pos(fall Length j))%nat ->
 exists t,checked_path (within (address s R11 j) 8) CoreTail.no_stores a (ops Length j) s t /\
 rip t=w64(origin+Z.of_nat(pos(after_test Length j s (row_length s j) (reg s R8)))) /\
 same_inputs s t /\ reg t RCX=stored_count Length s j /\ reg t R10=stored_pointer Length s j.
Proof.
 intros a PC Fit End.
 set (p1:=next a (Image.get_length j)).
 set (p2:=next p1 Image.remaining).
 set (br:=JCC CondB true (rel (target Length j) (fall Length j))).
 set (p3:=next p2 br).
 set (l:=row_length s j). set (off:=reg s R8).
 pose proof (load8_range s (address s R11 j)) as L;fold l in L.
 pose proof (reg_range s R8) as O;fold off in O.
 set (u:=with_pc (set_reg s RCX l) p1).
 assert (Read:exec CoreTail.no_stores (Image.get_length j) p1 s=Some u).
 { unfold u,l,row_length;cbn [Image.get_length exec tuple];now rewrite slot_address. }
 set (delta:=w64(l-off)).
 set (v:=with_pc (set_flags (set_reg u RCX delta) (Some (delta=?0)) (Some (l<?off))) p2).
 assert (Sub:exec CoreTail.no_stores Image.remaining p2 u=Some v).
 { unfold v,Image.remaining;cbn [exec width_bits alu_result writes_result].
   assert (C:reg u RCX=l) by (unfold u;rewrite reg_with_pc,reg_set_reg_same;apply w64_small,L). rewrite C.
   change (reg u R8) with off. rewrite (Z.mod_small l) by exact L. rewrite (Z.mod_small off) by exact O.
   reflexivity. }
 set (t:=with_pc v (if l<?off then p3+rel (target Length j) (fall Length j) else p3)).
 exists t;split.
 - eapply next_instruction with (u:=u);[exact PC| |exact Read|].
   + intros x n [[= <- <-]|[]].
     change (Guard.span_ok (within (address s R11 j) 8) (ea s 1 p1 (Image.descriptor_slot R11 j)) 8=true).
     rewrite slot_address. apply span_within;
       [apply (proj1(w64_range _))|exact Fit|lia|lia].
   + eapply next_instruction with (u:=v);[reflexivity|intros x n []|exact Sub|].
     eapply next_instruction with (u:=t);[reflexivity|intros x n []|reflexivity|constructor].
 - split.
   + unfold t;rewrite rip_with_pc. f_equal. apply (after_address origin Length j _ a p3 eq_refl End).
     unfold p3,p2,p1,next,len,br,packed;cbn [ops flat_map].
     rewrite !length_app,!Nat2Z.inj_add;cbn [length];ring.
   + unfold t,v,u,same_inputs,stored_count,stored_pointer. repeat split;try reflexivity.
     rewrite !reg_with_pc,reg_set_flags,reg_set_reg_same. unfold delta;apply w64_idem.
Qed.

Lemma pointer_path origin j s :
 let a:=origin+Z.of_nat(pos(start Pointer j)) in
 rip s=w64 a -> address s R9 j+8<=2^64 ->
 (pos(start Pointer j)+length(packed Pointer j)=pos(fall Pointer j))%nat ->
 exists t,checked_path (within (address s R9 j) 8) CoreTail.no_stores a (ops Pointer j) s t /\
 rip t=w64(origin+Z.of_nat(pos(after_test Pointer j s (row_length s j) (reg s R8)))) /\
 same_inputs s t /\ reg t RCX=stored_count Pointer s j /\ reg t R10=stored_pointer Pointer s j.
Proof.
 intros a PC Fit End.
 set (p1:=next a (Image.get_pointer j)).
 set (p2:=next p1 Image.compare_size).
 set (br:=JCC CondAE true (rel (target Pointer j) (fall Pointer j))).
 set (p3:=next p2 br).
 set (ptr:=row_pointer s j). set (count:=reg s RCX).
 pose proof (reg_range s RCX) as Count;fold count in Count.
 set (u:=with_pc (set_reg s R10 ptr) p1).
 assert (Read:exec CoreTail.no_stores (Image.get_pointer j) p1 s=Some u).
 { unfold u,ptr,row_pointer;cbn [Image.get_pointer exec tuple];now rewrite slot_address. }
 set (v:=with_pc (set_flags u (Some (w64(count-64)=?0)) (Some (count<?64))) p2).
 assert (Cmp:exec CoreTail.no_stores Image.compare_size p2 u=Some v).
 { unfold v,Image.compare_size;cbn [exec width_bits alu_result writes_result].
   change (reg u RCX) with count. rewrite (Z.mod_small count) by exact Count. reflexivity. }
 set (t:=with_pc v (if negb (count<?64) then p3+rel (target Pointer j) (fall Pointer j) else p3)).
 exists t;split.
 - eapply next_instruction with (u:=u);[exact PC| |exact Read|].
   + intros x n [[= <- <-]|[]].
     change (Guard.span_ok (within (address s R9 j) 8) (ea s 1 p1 (Image.descriptor_slot R9 j)) 8=true).
     rewrite slot_address;apply span_within;[apply (proj1(w64_range _))|exact Fit|lia|lia].
   + eapply next_instruction with (u:=v);[reflexivity|intros x n []|exact Cmp|].
     eapply next_instruction with (u:=t);[reflexivity|intros x n []|reflexivity|constructor].
 - split.
   + unfold t;rewrite rip_with_pc. f_equal. transitivity (origin+Z.of_nat(pos
       (if negb(count<?64) then target Pointer j else fall Pointer j))).
     * apply (after_address origin Pointer j _ a p3 eq_refl End).
       unfold p3,p2,p1,next,len,br,packed;cbn [ops flat_map].
       rewrite !length_app,!Nat2Z.inj_add;cbn [length];ring.
     * cbn [after_test];fold count;now destruct (count<?64).
   + unfold t,v,u,same_inputs,stored_count,stored_pointer. repeat split;try reflexivity.
     change (w64 ptr=row_pointer s j). apply w64_small,load8_range.
Qed.

Definition permissions code origin read := Guard.Permissions (within origin (Z.of_nat(length (code:list Z)))) read.
Theorem tested code origin j s stage :
 linked code -> (j<8)%nat -> loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(pos(start stage j))) -> read_base stage s j+8<=2^64 ->
 exists t,Guard.run (permissions code origin (within (read_base stage s j) 8)) CoreTail.no_stores 3 s=Some t /\
 rip t=w64(origin+Z.of_nat(pos(after_test stage j s (row_length s j) (reg s R8)))) /\
 RowFrame.frame (8+j)%nat s t /\ same_inputs s t /\ reg t RCX=stored_count stage s j /\ reg t R10=stored_pointer stage s j.
Proof.
 intros Link J Map Lo Hi PC Fit. destruct (Link stage j J) as [Room [Bytes [Valid End]]].
 assert (Path:exists t,checked_path (within (read_base stage s j) 8) CoreTail.no_stores
   (origin+Z.of_nat(pos(start stage j))) (ops stage j) s t /\
   rip t=w64(origin+Z.of_nat(pos(after_test stage j s (row_length s j) (reg s R8)))) /\
   same_inputs s t /\ reg t RCX=stored_count stage s j /\ reg t R10=stored_pointer stage s j).
 { destruct stage;[apply length_path|apply pointer_path];assumption. }
 destruct Path as [t [Path [At Post]]];exists t;split.
 2: { split;[exact At|]. split;[|exact Post].
      eapply path_frame;[apply RowFrame.same|apply RowFrame.compose| |exact Path].
      intros i In next u v One;destruct stage;cbn [ops List.In] in In;
        destruct In as [<-|[<-|[<-|[]]]];
        cbn [Image.get_length Image.get_pointer Image.remaining Image.compare_size
             exec width_bits alu_result writes_result] in One;
        try match type of One with context [option_map _ ?f] => destruct f;cbn [option_map] in One end;
        try discriminate;injection One as <-;RowFrame.updates. }
 replace 3%nat with (length(ops stage j)) by (destruct stage;reflexivity).
 exact (path_in_image _ _ _ _ _ _ _ _ Path Valid Room Bytes Map Lo Hi ltac:(reflexivity)).
Qed.

Definition body_label partial j := if partial:bool then Image.Partial j else Image.Full j.
Definition exit_pos partial j := (pos(body_label partial j)+(if partial then 34 else 7))%nat.
Definition leave partial j := JMP true (Z.of_nat(pos(Image.Loaded j))-Z.of_nat(exit_pos partial j)-2).
Definition exits code := forall j,(j<8)%nat -> (pos(Image.Empty j)+6=pos(Image.Loaded j))%nat /\
 forall partial,let off:=exit_pos partial j in let bs:=encode (leave partial j) in
 (off+length bs<=length code)%nat /\ firstn (length bs) (skipn off code)=bs /\ valid(leave partial j)=true.

Lemma jump code origin read partial j s :
 exits code -> (j<8)%nat -> loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(exit_pos partial j)) ->
 exists t,Guard.run (permissions code origin read) CoreTail.no_stores 1 s=Some t /\
 rip t=w64(origin+Z.of_nat(pos(Image.Loaded j))) /\ RowFrame.frame (8+j)%nat s t /\ forall z i,vbyte (lane t z) i=vbyte (lane s z) i.
Proof.
 intros Ex J Map Lo Hi PC. destruct (proj2 (Ex j J) partial) as [Room [Bytes V]].
 set (a:=origin+Z.of_nat(exit_pos partial j)) in *. set (i:=leave partial j) in *.
 set(t:=with_pc s (a+2+(Z.of_nat(pos(Image.Loaded j))-Z.of_nat(exit_pos partial j)-2))).
 assert (P:checked_path read CoreTail.no_stores a [i] s t).
 { eapply next_instruction with (u:=t);[exact PC|intros x n []|reflexivity|constructor]. }
 exists t;split.
 - apply (path_in_image _ _ _ _ _ _ _ _ P);cbn [flat_map forallb];rewrite ?app_nil_r,?V;try assumption;reflexivity.
 - split;[unfold t;rewrite rip_with_pc;f_equal;unfold a;ring|split;[apply RowFrame.move_pc|reflexivity]].
Qed.

From Machine.core.theory Require Images.
Lemma loaded_after code origin read n s t : Guard.run (permissions code origin read) CoreTail.no_stores n s=Some t ->
 loaded s origin code -> loaded t origin code.
Proof. intros R Map;exact (Images.loaded_after _ _ _ _ origin code (run_erases _ _ _ _ _ R) Map ltac:(reflexivity)). Qed.

Definition msg s j := w64(row_pointer s j+reg s R8).
Definition used s j := Z.min 64 (row_length s j-reg s R8).
Definition reads s j x := within (address s R11 j) 8 x ||
 ((reg s R8<=?row_length s j) && (within (address s R9 j) 8 x || within (msg s j) (used s j) x)).
Definition row s j i :=
 let r:=row_length s j-reg s R8 in
 if r<?0 then 0 else if r<?64 then
   if Z.of_nat i=?r then 128 else if Z.of_nat i<?r then byte s (msg s j+Z.of_nat i) else 0
 else byte s (msg s j+Z.of_nat i).
Definition native code := forall origin j s,
 (j<8)%nat -> loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(pos(Image.TailRow j))) -> address s R11 j+8<=2^64 ->
 (reg s R8<=row_length s j -> address s R9 j+8<=2^64 /\ msg s j+used s j<=2^64) ->
 (forall i,(i<64)%nat -> vbyte (lane s 24) i=128) ->
 exists n t,Guard.run (permissions code origin (reads s j)) CoreTail.no_stores n s=Some t /\
 rip t=w64(origin+Z.of_nat(pos(Image.Loaded j))) /\
 RowFrame.frame (8+j)%nat s t /\ forall i,(i<64)%nat -> vbyte (lane t (8+j)%nat) i=row s j i.

Local Opaque Image.offset Image.listing.
Theorem checked code : linked code -> exits code -> CoreRows.native code -> CoreTail.native code -> native code.
Proof.
 intros Link Exit Bodies Tail origin j s J Map Lo Hi PC LengthFit Active Marker.
 set(r:=row_length s j-reg s R8).
 destruct (tested code origin j s Length Link J Map Lo Hi PC LengthFit)
   as [u [Head [At [Fu [[M [V [Off [Ptr Len]]]] [Count _]]]]]].
 assert (Prefix:Guard.run (permissions code origin (reads s j)) CoreTail.no_stores 3 s=Some u).
 { eapply run_weaken_reads;[intros x A;unfold reads;apply orb_true_iff;left;exact A|exact Head]. }
 pose proof (loaded_after _ _ _ _ _ _ Head Map) as MapU.
 unfold after_test in At;destruct (Z.ltb_spec (row_length s j) (reg s R8)) as [Past|Live].
 - destruct (Bodies CoreRows.Empty origin j u J MapU Lo Hi At ltac:(unfold CoreRows.size,CoreTail.base;
     pose proof (w64_range (reg u R10+reg u R8));lia)) as [v [Clear [Stop [Fclear Bytes]]]].
   exists (3+1)%nat,v;split.
   + eapply run_append;[exact Prefix|eapply run_weaken_reads;[|exact Clear]].
     intros x H;unfold within,CoreRows.size in H;apply andb_true_iff in H as [A B];apply Z.leb_le in A;apply Z.ltb_lt in B;lia.
   + split.
     * rewrite <- (proj1 (Exit j J)),Nat2Z.inj_add,Z.add_assoc. exact Stop.
     * split;[eapply RowFrame.compose;eassumption|]. intros i I;rewrite Bytes by exact I;unfold row;rewrite (proj2 (Z.ltb_lt (row_length s j-reg s R8) 0) ltac:(lia));reflexivity.
 - destruct (Active Live) as [PointerFit MessageFit].
   assert (Addr:address u R9 j=address s R9 j) by (unfold address;now rewrite Ptr).
   destruct (tested code origin j u Pointer Link J MapU Lo Hi At ltac:(unfold read_base;now rewrite Addr))
     as [v [Select [There [Fv [[Mv [Vv [Offset [_ _]]]] [CountV Source]]]]]].
   assert (ReadPointer:Guard.run (permissions code origin (reads s j)) CoreTail.no_stores 3 u=Some v).
   { eapply run_weaken_reads;[|exact Select]. intros x Read. unfold read_base in Read;rewrite Addr in Read.
     unfold reads;rewrite (proj2 (Z.leb_le _ _) Live),Read;now destruct (within (address s R11 j) 8 x). }
   pose proof (loaded_after _ _ _ _ _ _ Select MapU) as MapV.
   assert (Start:Guard.run (permissions code origin (reads s j)) CoreTail.no_stores (3+3) s=Some v)
     by (eapply run_append;eassumption).
   assert (B:CoreTail.base v=msg s j).
   { unfold CoreTail.base,msg. rewrite Source,Offset,Off. unfold stored_pointer,row_pointer.
     rewrite Addr,(load_ext 8 u s _ (fun _ _=>M _));reflexivity. }
   assert (Memory:forall a,byte v a=byte s a) by (intro;now rewrite Mv,M).
   assert (Zr:0<=r<2^64) by (pose proof (load8_range s (address s R11 j));pose proof (reg_range s R8);
     unfold r;unfold row_length in Live |- *;lia).
   change (reg u RCX=w64 r) in Count. rewrite w64_small in Count by exact Zr.
   change (reg v RCX=reg u RCX) in CountV. rewrite Count in CountV.
   cbn [after_test] in There;rewrite Count in There.
   assert (Reader:forall x,within (msg s j) (used s j) x=true -> reads s j x=true).
   { intros x H;unfold reads;rewrite (proj2 (Z.leb_le _ _) Live),H,orb_true_r,orb_true_r;reflexivity. }
   destruct (Z.ltb_spec r 64) as [Short|Long].
   + assert (Used:used s j=r) by (unfold used;fold r;lia).
     destruct (Tail origin j v r J MapV Lo Hi There CountV ltac:(lia) ltac:(rewrite B,<-Used;exact MessageFit)
       ltac:(intros i I;unfold vbyte;rewrite Vv,V;apply Marker,I)) as [out [Body [ExitPC [Fbody Bytes]]]].
     assert (Finish:Guard.run (permissions code origin (reads s j)) CoreTail.no_stores 7 v=Some out).
     { eapply run_weaken_reads;[|exact Body]. intros x H;apply Reader;now rewrite Used,<-B. }
     destruct (jump code origin (reads s j) true j out Exit J (loaded_after _ _ _ _ _ _ Finish MapV) Lo Hi
       ltac:(unfold exit_pos;cbn [body_label];rewrite Nat2Z.inj_add,Z.add_assoc;exact ExitPC)) as [t [Last [Stop [Fjump Copy]]]].
     exists ((3+3)+(7+1))%nat,t;split;[eapply run_append;[exact Start|eapply run_append;eassumption]|].
     split;[exact Stop|]. split;[eauto 5 using RowFrame.compose|]. intros i I;rewrite Copy,Bytes by exact I.
     unfold CoreTail.row_byte,row;fold r;rewrite (proj2 (Z.ltb_ge r 0) ltac:(lia)),(proj2 (Z.ltb_lt r 64) Short),B.
     now rewrite Memory.
   + assert (Used:used s j=64) by (unfold used;fold r;lia).
     assert (Fit:CoreTail.base v+64<=2^64) by (rewrite B;now rewrite Used in MessageFit).
     destruct (Bodies CoreRows.Full origin j v J MapV Lo Hi There Fit) as [out [Body [ExitPC [Fbody Bytes]]]].
     assert (Finish:Guard.run (permissions code origin (reads s j)) CoreTail.no_stores 1 v=Some out).
     { eapply run_weaken_reads;[|exact Body]. intros x H;apply Reader;now rewrite Used,<-B. }
     destruct (jump code origin (reads s j) false j out Exit J (loaded_after _ _ _ _ _ _ Finish MapV) Lo Hi
       ltac:(unfold exit_pos;cbn [body_label];rewrite Nat2Z.inj_add,Z.add_assoc;exact ExitPC)) as [t [Last [Stop [Fjump Copy]]]].
     exists ((3+3)+(1+1))%nat,t;split;[eapply run_append;[exact Start|eapply run_append;eassumption]|].
     split;[exact Stop|]. split;[eauto 5 using RowFrame.compose|]. intros i I;rewrite Copy,Bytes by exact I.
     unfold CoreRows.output,row;fold r;rewrite (proj2 (Z.ltb_ge r 0) ltac:(lia)),(proj2 (Z.ltb_ge r 64) Long),B.
     now rewrite Memory.
Qed.

From Coq Require Import Strings.Byte.
From Ed25519Simd.Sha512Challenge Require Loader.
Lemma message_byte s j (m:list Byte.byte) off i : reg s R8=Z.of_nat off ->
 row_length s j=Z.of_nat(length m) -> (i<64)%nat ->
 (forall k,(k<64)%nat -> (off+k<length m)%nat ->
   State.byte s (msg s j+Z.of_nat k)=Z.of_N (Byte.to_N (nth (off+k)%nat m x00))) ->
 row s j i=Z.of_N (Byte.to_N (Loader.row_byte m off i)).
Proof.
 intros O L I Data;rewrite Loader.row_byte_correct by exact I.
 unfold row,Loader.marked;rewrite O,L.
 destruct (Nat.ltb_spec (off+i) (length m)),(Nat.eqb_spec (off+i) (length m)),
   (Z.ltb_spec (Z.of_nat(length m)-Z.of_nat off) 0),
   (Z.ltb_spec (Z.of_nat(length m)-Z.of_nat off) 64);try lia;try reflexivity;try (apply Data;lia);
 destruct (Z.eqb_spec (Z.of_nat i) (Z.of_nat(length m)-Z.of_nat off)),
   (Z.ltb_spec (Z.of_nat i) (Z.of_nat(length m)-Z.of_nat off));try lia;try reflexivity;apply Data;lia.
Qed.
