(* Publish the completed SHA-512 lanes from ZMM16–23 into the caller’s digest buffer. *)
From Coq Require Import List ZArith Lia Bool.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Program Memory Octets Access Policy.
From Machine.core.theory Require Images BitWords MaskedStore MaskBranch.
From Ed25519Simd.Sha512Challenge Require Import Image.
From Ed25519Simd.Sha512Challenge Require Transpose CoreTranspose CoreFeed CoreTail RowDispatch LoopControl.
Import ListNotations. Local Open Scope Z_scope.
Module Guard:=Machine.core.Access.

Definition dest s := reg s RDI.
Definition policy s := Policy (within (dest s) 512).
Definition at_word s i := dest s+64*Z.of_nat i.
Definition shuf i := VBINB VPSHUFB 24 (16+i) 25.
Definition put i := VMOVstore false (Image.at_ 7 (64*Z.of_nat i)) 4 24.
Definition pair i:=[shuf i;put i].
Definition site i := (RowDispatch.pos (Image.StoreDigest i)-length(encode(shuf i)))%nat.
Definition after i := (site i+length(flat_map encode(pair i)))%nat.
Definition row_link code i := encoded_at code (site i) (pair i).

(* The shuffle reverses bytes within each qword, including across the
   boundaries of the independent 128-bit shuffle lanes. *)
Lemma route j b : (j<8)%nat -> (b<8)%nat ->
 (16*((8*j+b)/16)+Transpose.swap (8*j+b)=8*j+(7-b))%nat /\
 (Transpose.swap (8*j+b)<16)%nat.
Proof. do 8 (destruct j;[do 8 (destruct b;[vm_compute;intuition lia|]);lia|]);lia. Qed.

Lemma big_endian_word c i j b : (j<8)%nat -> (b<8)%nat ->
 (forall k,(k<64)%nat -> vbyte (lane c 25) k=Z.of_nat(Transpose.swap k)) ->
 let v:=vbinb_byte VPSHUFB (lane c (16+i)%nat) (lane c 25) in
 byte_of (lane (set_vec c 24 (from_bytes v)) 24 j) (Z.of_nat b)=
 byte_of (lane c (16+i)%nat j) (Z.of_nat(7-b)).
Proof.
 intros J B Mask v;rewrite <-vbyte_at by exact B.
 assert (Range:forall k,(k<64)%nat -> 0<=v k<256).
 { intros k K;unfold v;cbn [vbinb_byte];destruct (_<?128);[apply vbyte_range|lia]. }
 rewrite register_byte by (exact Range || lia).
 unfold v;cbn [vbinb_byte];rewrite Mask by lia.
 destruct (route _ _ J B) as [Index Size].
 rewrite (proj2 (Z.ltb_lt (Z.of_nat (Transpose.swap (8*j+b))) 128) ltac:(lia)),Z.mod_small by lia.
 rewrite Nat2Z.id,Index;apply vbyte_at;lia.
Qed.

Definition frame s u := gprs u=gprs s /\ kmasks u=kmasks s /\
 (forall q k,q<>24%nat -> lane u q k=lane s q k).
Definition placed s n u := forall i j b,(i<8)%nat -> (j<8)%nat -> (b<8)%nat ->
 byte u (at_word s i+8*Z.of_nat j+Z.of_nat b)=
 if ((i<?n)%nat && kbit s 4 j) then byte_of (lane s (16+i)%nat j) (Z.of_nat(7-b))
 else byte s (at_word s i+8*Z.of_nat j+Z.of_nat b).
Definition swapped s := forall k,(k<64)%nat ->vbyte (lane s 25) k=Z.of_nat (Transpose.swap k).

Lemma address i s next : ea s 64 next (Image.at_ 7 (64*Z.of_nat i))=w64(at_word s i).
Proof.
 unfold Image.at_,VectorMoves.core_mem,ea,at_word,dest.
 rewrite Z.add_0_r,disp_value_for by lia;reflexivity.
Qed.

Lemma two code origin i s u :
 row_link code i -> loaded u origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 (forall x,origin<=x<origin+Z.of_nat(length code) -> writable (policy s) x=false) ->
 (i<8)%nat -> dest s+512<=2^64 -> rip u=w64(origin+Z.of_nat(site i)) ->
 frame s u -> swapped s -> placed s i u ->
 exists t,Guard.run (RowDispatch.permissions code origin (fun _=>false)) (policy s) 2 u=Some t /\
 rip t=w64(origin+Z.of_nat(after i)) /\ frame s t /\ placed s (S i) t.
Proof.
 intros [Room [Image Valid]] Map Lo Hi Apart I Fit PC [G [K V]] Swap Prev.
 set (a:=origin+Z.of_nat(site i)) in *. set (p1:=a+Z.of_nat(length(encode(shuf i)))).
 set (p2:=p1+Z.of_nat(length(encode(put i)))).
 set (v:=with_pc (set_vec u 24 (from_bytes (vbinb_byte VPSHUFB (lane u (16+i)%nat) (lane u 25)))) p1).
 set (base:=at_word s i).
 assert (Low:0<=dest s) by apply (proj1 (reg_range s RDI)).
 assert (Base:ea v 64 p2 (Image.at_ 7 (64*Z.of_nat i))=base).
 { rewrite address. assert (D:dest v=dest s) by (unfold dest,v;autorewrite with reads;unfold reg;now rewrite G).
   unfold at_word,base;rewrite D;apply w64_small;unfold at_word;lia. }
 assert (Perm:forall j,(j<8)%nat -> enabled v 4 j=true -> State.permitted (policy s) (base+8*Z.of_nat j) 8=true).
 { intros j J On;unfold State.permitted;apply forallb_forall;intros b B;apply in_seq in B.
   unfold policy,within,base,at_word;cbn [writable];apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia. }
 pose proof (MaskedStore.qwords (policy s) v base (enabled v 4) (lane v 24) Perm) as [Store Bytes].
 set (out:=with_mem v (MaskedStore.write_lanes base (enabled v 4) (lane v 24) (mem v) 0 8)) in Store,Bytes.
 set (t:=with_pc out p2).
 assert (Path:checked_path (fun _=>false) (policy s) a (pair i) u t).
 { eapply next_instruction with (u:=v);[exact PC|intros x n []|reflexivity|].
   eapply next_instruction with (u:=t);[reflexivity|intros x n []| |constructor].
   change (option_map (fun z=>with_pc z p2)
     (store_lanes (policy s) v (ea v 64 p2 (Image.at_ 7 (64*Z.of_nat i))) (enabled v 4) (lane v 24) 0 8)=Some t).
   now rewrite Base,Store. }
 assert (End:p2=origin+Z.of_nat(after i)).
 { unfold p2,p1,a,after,pair;cbn [flat_map];rewrite app_nil_r,length_app,!Nat2Z.inj_add;ring. }
 exists t;split.
 - eapply (path_in_image _ _ _ _ _ _ _ _ Path);try eassumption.

 - split;[unfold t;now rewrite rip_with_pc,End|]. split.
   + split;[exact G|split;[exact K|]]. intros q z N;change (lane (set_vec u 24 (from_bytes (vbinb_byte VPSHUFB (lane u (16+i)%nat) (lane u 25)))) q z=lane s q z).
     rewrite lane_set_vec_other by exact N;apply V,N.
   + intros r j b R J B;unfold t;rewrite byte_with_pc. destruct (Nat.eq_dec i r) as [<-|Other].
     * rewrite (proj2 (Nat.ltb_lt i (S i)) ltac:(lia));cbn [andb];fold base.
       rewrite Bytes by lia.
       assert (Bit:enabled v 4 j=kbit s 4 j) by (change (kbit u 4 j=kbit s 4 j);unfold kbit;now rewrite K).
       rewrite Bit;destruct (kbit s 4 j).
       -- unfold v;rewrite lane_with_pc,big_endian_word by
            (try assumption;intros k N;unfold vbyte;rewrite V by discriminate;apply Swap,N).
          now rewrite V by lia.
       -- change (byte v (base+8*Z.of_nat j+Z.of_nat b)) with (byte u (at_word s i+8*Z.of_nat j+Z.of_nat b)).
          rewrite Prev by assumption;now rewrite Nat.ltb_irrefl.
     * change (byte out (at_word s r+8*Z.of_nat j+Z.of_nat b)) with (MaskedStore.write_lanes base (enabled v 4) (lane v 24) (mem u) 0 8 (at_word s r+8*Z.of_nat j+Z.of_nat b) mod 256).
       rewrite MaskedStore.outside by (unfold base,at_word;lia).
       fold (byte u (at_word s r+8*Z.of_nat j+Z.of_nat b)).
       rewrite Prev by assumption;destruct (Nat.ltb_spec r i),(Nat.ltb_spec r (S i));try lia;reflexivity.
Qed.

Definition location i := if (i<?8)%nat then site i else LoopControl.start.
Definition rows_link code := forall i,(i<8)%nat -> row_link code i /\ after i=location (S i).

Lemma remaining code origin s :
 rows_link code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 (forall x,origin<=x<origin+Z.of_nat(length code) -> writable (policy s) x=false) ->
 dest s+512<=2^64 -> swapped s -> forall n i u,(i+n=8)%nat -> loaded u origin code ->
 rip u=w64(origin+Z.of_nat(location i)) -> frame s u -> placed s i u ->
 exists t,Guard.run (RowDispatch.permissions code origin (fun _=>false)) (policy s) (2*n) u=Some t /\
 rip t=w64(origin+Z.of_nat LoopControl.start) /\ frame s t /\ placed s 8 t.
Proof.
 intros Link Lo Hi Apart Fit Swap n;induction n as [|n IH];intros i u Size Map PC Frame Prev.
 - replace i with 8%nat in * by lia. exists u;repeat split;try assumption;try apply Frame;reflexivity.
 - assert (I:(i<8)%nat) by lia. destruct (Link _ I) as [Code Next].
   unfold location in PC;rewrite (proj2 (Nat.ltb_lt _ _) I) in PC.
   destruct (two _ _ _ _ _ Code Map Lo Hi Apart I Fit PC Frame Swap Prev)
     as [v [Run [At [F P]]]]. rewrite Next in At.
   assert (Loaded:loaded v origin code).
   { eapply Images.loaded_after;[apply (run_erases _ _ _ _ _ Run)|exact Map|].
     intros x X;apply Apart;lia. }
   destruct (IH (S i) v ltac:(lia) Loaded At F P) as [w [Rest Finish]].
   exists w;split;[|exact Finish]. replace (2*S n)%nat with (2+2*n)%nat by lia.
   eapply run_append;eassumption.
Qed.
Lemma initial_frame s : frame s s.
Proof. repeat split;reflexivity. Qed.
Lemma initial_bytes s : placed s 0 s.
Proof. intros i j b I J B;now destruct i. Qed.

Definition start := Eval vm_compute in (CoreFeed.offset+length CoreFeed.bytes)%nat.
Definition fall := (start+6)%nat.
Definition first := Eval vm_compute in RowDispatch.pos Image.PublishMask.
Definition disp pc ro := ro-(pc+Z.of_nat first).
Definition mask_load pc ro := VMOV true 25 0 false (VMem (RipRel (disp pc ro))).
Definition linked pc code ro := encoded_at code start (MaskBranch.ops 4 start LoopControl.start) /\
 encoded_at code fall [mask_load pc ro] /\
 (fall+length(encode(mask_load pc ro))=first)%nat /\ first=site 0 /\ rows_link code.

Lemma read_mask pc code ro slide s :
 encoded_at code fall [mask_load pc ro] -> (fall+length(encode(mask_load pc ro))=first)%nat ->
 let base:=slide+pc in let table:=slide+ro in
 loaded s base code -> 0<=base -> base+Z.of_nat(length code)<=2^64 ->
 (forall x,base<=x<base+Z.of_nat(length code) -> writable (policy s) x=false) ->
 0<=table -> table+64<=2^64 -> table mod 64=0 -> CoreTranspose.swap_bytes s table ->
 rip s=w64(base+Z.of_nat fall) ->
 exists t,Guard.run (RowDispatch.permissions code base (within table 64)) (policy s) 1 s=Some t /\
 rip t=w64(base+Z.of_nat first) /\ swapped t /\
 gprs t=gprs s /\ kmasks t=kmasks s /\ mem t=mem s /\
 forall q k,q<>25%nat -> lane t q k=lane s q k.
Proof.
 intros [Room [Image Valid]] Width base table Map Lo Hi Apart Low High Align Swap PC.
 set (next:=base+Z.of_nat fall+Z.of_nat(length(encode(mask_load pc ro)))).
 assert (At:next=base+Z.of_nat first) by (unfold next;rewrite <-Width,Nat2Z.inj_add;ring).
 assert (Target:next+disp pc ro=table) by (rewrite At;unfold disp,base,table;ring).
 set (t:=with_pc (set_vec s 25 (vload s table)) next).
 assert (Path:checked_path (within table 64) (policy s) (base+Z.of_nat fall) [mask_load pc ro] s t).
 { eapply next_instruction with (u:=t);[exact PC| | |constructor].
   - intros addr n [[= <- <-]|[]].
     change (Guard.span_ok (within table 64) (w64(next+disp pc ro)) 64=true).
     rewrite Target,w64_small by lia;apply span_within;lia.
   - change (exec (policy s) (VMOV true 25 0 false (VMem (RipRel (disp pc ro)))) next s=Some t).
     cbn [exec ea];rewrite Target,w64_small by lia;rewrite Align;reflexivity. }
 exists t;split;[eapply (path_in_image _ _ _ _ _ _ _ _ Path);eauto|].
 split;[unfold t;now rewrite rip_with_pc,At|]. split.
 - intros i I;unfold t,vbyte;rewrite lane_with_pc,lane_set_vec_same,w64_small by apply load8_range.
   change (vbyte (vload s table) i=Z.of_nat(Transpose.swap i));rewrite vload_byte;apply Swap,I.
 - repeat split;intros q k N;unfold t;now rewrite lane_with_pc,lane_set_vec_other by exact N.
Qed.

(* Per active lane the digest is eight big-endian qwords. An inactive
   lane retains its 64 original bytes, even if another lane finishes. *)
Definition steps s := if MaskBranch.value s 4=?0 then 2%nat else 19%nat.
Definition native pc code ro literal := forall slide s,
 let base:=slide+pc in let table:=slide+ro in
 loaded s base code -> 0<=base -> base+Z.of_nat(length code)<=2^64 ->
 0<=table -> table+64<=2^64 -> table mod 64=0 -> loaded s table literal ->
 dest s+512<=2^64 ->
 (forall x,base<=x<base+Z.of_nat(length code) -> writable (policy s) x=false) ->
 rip s=w64(base+Z.of_nat start) ->
 exists t, Guard.run (RowDispatch.permissions code base (within table 64)) (policy s) (steps s) s=Some t /\
 rip t=w64(base+Z.of_nat LoopControl.start) /\ gprs t=gprs s /\ kmasks t=kmasks s /\
 (forall q k,q<>24%nat -> q<>25%nat -> lane t q k=lane s q k) /\ placed s 8 t.

Local Opaque Guard.run Image.offset Image.listing.

Theorem checked pc code ro literal : linked pc code ro ->
 (64<=length literal)%nat -> (forall i,(i<64)%nat -> nth i literal 0=Z.of_nat(Transpose.swap i)) ->
 native pc code ro literal.
Proof.
 intros [Branch [Load [Width [Begin Rows]]]] Size Literal slide s base table Map Lo Hi Low High Al Lit Fit Apart PC.
 destruct (MaskBranch.select code base start LoopControl.start 4 s (within table 64) (policy s)
   ltac:(lia) Branch Map Lo Hi Apart PC) as [u [Test [At [G [M [V K]]]]]].
 unfold steps;destruct (MaskBranch.value s 4=?0) eqn:Zero.
 - exists u;split;[exact Test|]. split;[exact At|]. split;[exact G|split;[exact K|split]].
   + intros;unfold lane;now rewrite V.
   + intros r j b R J B;apply Z.eqb_eq in Zero;unfold MaskBranch.value in Zero.
     rewrite (proj1 (BitWords.bits_value_zero _ _) Zero j ltac:(lia)),andb_false_r;unfold byte;now rewrite M.
 - assert (MapU:loaded u base code) by (intros i I;unfold byte;rewrite M;apply Map,I).
   assert (Swap:CoreTranspose.swap_bytes u table)
     by (intros i I;unfold byte;rewrite M;fold (byte s (table+Z.of_nat i));now rewrite Lit,Literal by lia).
   assert (DU:dest u=dest s) by (unfold dest,reg;now rewrite G).
   assert (PU:policy u=policy s) by (unfold policy;now rewrite DU).
   destruct (read_mask pc code ro slide u Load Width MapU Lo Hi ltac:(now rewrite PU) Low High Al Swap At)
     as [v [Mask [IP [Sw [GV [KV [MV L]]]]]]]. rewrite PU in Mask.
   assert (MapV:loaded v base code) by (intros i I;unfold byte;rewrite MV,M;apply Map,I).
   assert (DV:dest v=dest s) by (unfold dest,reg;now rewrite GV,G).
   assert (PV:policy v=policy s) by (unfold policy;now rewrite DV).
   assert (Start:rip v=w64(base+Z.of_nat(location 0))) by (rewrite IP,Begin;reflexivity).
   destruct (remaining code base v Rows Lo Hi ltac:(now rewrite PV) ltac:(now rewrite DV) Sw 8%nat 0%nat v
     eq_refl MapV Start (initial_frame _) (initial_bytes _)) as [t [Run [End [[GT [KT VT]] Out]]]].
   rewrite PV in Run. exists t;split.
   + eapply (run_append _ _ 2 17 _ u);[exact Test|]. eapply (run_append _ _ 1 16 _ v);[exact Mask|].
     eapply (run_weaken_reads _ (fun _=>false));[intros x F;discriminate F|exact Run].
   + split;[exact End|]. split;[now rewrite GT,GV,G|split;[now rewrite KT,KV,K|split]].
     * intros q k A B;rewrite VT,L by assumption;unfold lane;now rewrite V.
     * intros i j b I J B;specialize (Out i j b I J B).
       unfold at_word in *;rewrite DV in Out;rewrite Out;unfold kbit;rewrite KV,K,L by lia.
       unfold lane,byte;now rewrite V,MV,M.
Qed.
