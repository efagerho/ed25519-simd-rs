(* Interpret the transpose's byte origins on the architectural vector file. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Octets Program Permissions BlockWalk.
From Machine Require sym.packing.Packed.
From Ed25519Simd.Sha512Challenge Require VectorRows.
Import VectorRows (frame).
From Ed25519Simd.Sha512Challenge Require Import Transpose.
From Ed25519Simd.Sha512Challenge Require Image CoreTail CoreRounds.
Import ListNotations. Local Open Scope Z_scope.
Module Guard:=Machine.core.Access.

Definition instruction disp op := match op with
 | Unpack high d a b=>VBIN (if high then VPUNPCKHQDQ else VPUNPCKLQDQ) d 0 false a (VReg b)
 | Join d a b imm=>VSHUFI64X2 d a b (Z.of_nat imm)
 | Mask=>VMOV true 8 0 false (VMem (RipRel disp))
 | ShuffleBytes d a b=>VBINB VPSHUFB d a b end.
Definition known (s:state) o value := match o with
 | Input r i=>value=vbyte (lane s r) i | Literal n=>value=Z.of_nat n | Unknown=>True end.
Definition tracks s m t := frame s t /\ forall r i,(i<64)%nat ->
 known s (m r i) (vbyte (lane t r) i).

Lemma update s m t dest values origins next :
 tracks s m t ->
 (forall i,(i<64)%nat -> known s (origins i) (vbyte (lane (set_vec t dest values) dest) i)) ->
 tracks s (Packed.update m dest origins) (with_pc (set_vec t dest values) next).
Proof.
 intros [F T] New;split;[exact F|]. intros r i I;unfold Packed.update.
 destruct (Nat.eqb_spec r dest) as [->|N];[apply New,I|].
 unfold vbyte;rewrite lane_with_pc,lane_set_vec_other by exact N;apply T,I.
Qed.

Definition routed s (src:nat->nat*nat) j := let '(r,k):=src j in lane s r k.
Lemma route_bytes s m t z src values next : tracks s m t -> (forall j,(j<8)%nat -> (snd(src j)<8)%nat) ->
 (forall j,(j<8)%nat -> values j=routed t src j) ->
 tracks s (Packed.update m z (read_perm m src)) (with_pc (set_vec t z values) next).
Proof.
 intros T Bound Values;apply update;[exact T|]. intros i I.
 assert (J:(i/8<8)%nat) by (apply Nat.div_lt_upper_bound;lia). specialize (Bound _ J).
 unfold read_perm,permute,vbyte. rewrite lane_set_vec_same,Values by exact J;unfold routed.
 destruct (src (i/8)%nat) as [r k];cbn [snd] in Bound. rewrite w64_small by apply w64_range.
 pose proof (Nat.mod_upper_bound i 8 ltac:(lia)) as R.
 specialize (proj2 T r (8*k+i mod 8)%nat ltac:(lia)) as V.
 unfold vbyte in V. replace ((8*k+i mod 8)/8)%nat with k in V by
   (rewrite Nat.mul_comm,Nat.div_add_l,Nat.div_small by lia;lia).
 replace ((8*k+i mod 8) mod 8)%nat with (i mod 8)%nat in V by
   (rewrite Nat.add_comm,Nat.mul_comm,Nat.mod_add,Nat.mod_mod by lia;reflexivity). exact V.
Qed.

Definition fixed op := match op with Mask=>false|_=>true end.
Lemma permute_exec s m c op next :
 fixed op=true -> tracks s m c -> exists t,
 exec CoreTail.no_stores (instruction 0 op) next c=Some t /\ rip t=w64 next /\ tracks s (Transpose.step m op) t.
Proof.
 intros Fixed T;destruct op as [hi d a b|d a b imm| |d a b];try discriminate.
 - destruct hi;cbn [instruction exec];eexists;do 2 (split;[reflexivity|]);
     apply route_bytes;try exact T.
   all: try solve [intros j J;do 8 (destruct j;[apply Nat.ltb_lt;reflexivity|]);lia].
   all: intros j J;unfold routed;cbn [masked enabled Step.selected vbin_lane vsrc_value Nat.eqb orb Bits.unpack_source fst snd];
     destruct (Nat.even j);now rewrite ?Nat.add_0_r.
 - cbn [instruction exec];eexists;split;[reflexivity|split;[reflexivity|]].
   apply route_bytes;[exact T| |].
   + intros j J;unfold Packed.shuffle_source;cbn [snd];pose proof (Nat.mod_upper_bound (imm/4^(j/2)) 4 ltac:(lia));pose proof (Nat.mod_upper_bound j 2 ltac:(lia));lia.
   + intros j J;unfold routed,Packed.shuffle_source;now rewrite Nat2Z.id.
 - cbn [instruction exec]. eexists;split;[reflexivity|split;[reflexivity|]].
   cbn [Transpose.step];apply update;[exact T|]. intros i I.
   assert (Range:forall k,(k<64)%nat -> 0<=vbinb_byte VPSHUFB (lane c a) (lane c b) k<256).
   { intros k K;cbn [vbinb_byte];destruct (_<?128);[apply vbyte_range|lia]. }
   rewrite register_byte by assumption.
   pose proof (proj2 T b i I) as B;destruct (m b i) as [r k|n|];try exact Logic.I.
   cbn [known] in B. cbn [vbinb_byte];rewrite B.
   destruct (Nat.ltb_spec n 128) as [Small|Large].
   + rewrite (proj2(Z.ltb_lt (Z.of_nat n) 128) ltac:(lia)). replace (Z.of_nat n mod 16) with (Z.of_nat(n mod 16)) by apply Nat2Z.inj_mod. rewrite Nat2Z.id.
     apply T. assert (i/16<4)%nat by (apply Nat.div_lt_upper_bound;lia). pose proof (Nat.mod_upper_bound n 16 ltac:(lia));lia.
   + rewrite (proj2(Z.ltb_ge (Z.of_nat n) 128) ltac:(lia));reflexivity.
Qed.

Definition width disp op := Z.of_nat(length(Encode.encode (instruction disp op))).
Definition instructions disp ops := map (instruction disp) ops.
Definition bytes disp ops := flat_map Encode.encode (instructions disp ops).
Fixpoint masks_at pc ro disp ops := match ops with
 | []=>true | op::rest=>let next:=pc+width disp op in
   (match op with Mask=>next+disp=?ro | _=>true end) && masks_at next ro disp rest end.
Definition swap_bytes s ro := forall i,(i<64)%nat -> byte s (ro+Z.of_nat i)=Z.of_nat (swap i).

Lemma load_mask s m c next disp base :
 tracks s m c -> 0<=base -> base+64<=2^64 -> base mod 64=0 -> next+disp=base -> swap_bytes s base ->
 exists t,exec CoreTail.no_stores (instruction disp Mask) next c=Some t /\ rip t=w64 next /\
 tracks s (Transpose.step m Mask) t.
Proof.
 intros T Lo Hi Al At Swap;pose proof T as [[_ [Mem _]] _].
 cbn [instruction exec ea];rewrite At,(w64_small base) by lia;rewrite Al;cbn [Z.eqb andb negb].
 eexists;split;[reflexivity|split;[reflexivity|]]. apply update;[exact T|]. intros i I.
 unfold vbyte at 1;rewrite lane_set_vec_same.
 change (byte_of (w64(vload c base (i/8)%nat)) (Z.of_nat(i mod 8))=Z.of_nat(swap i)).
 rewrite w64_small by apply load8_range. change (vbyte (vload c base) i=Z.of_nat(swap i)).
 rewrite vload_byte,Mem;apply Swap,I.
Qed.

Lemma path ops s slide ro disp : forall pc m c,
 masks_at pc ro disp ops=true -> tracks s m c -> rip c=w64(slide+pc) ->
 0<=slide+ro -> slide+ro+64<=2^64 -> (slide+ro) mod 64=0 -> swap_bytes s (slide+ro) ->
 exists t,checked_path (within (slide+ro) 64) CoreTail.no_stores (slide+pc) (instructions disp ops) c t /\
 rip t=w64(slide+pc+Z.of_nat(length(bytes disp ops))) /\ tracks s (fold_left Transpose.step ops m) t.
Proof.
 induction ops as [|op rest IH];intros pc m c Check T At Lo Hi Al Swap.
 - exists c;split;[constructor|split;[now rewrite Z.add_0_r|exact T]].
 - cbn [masks_at] in Check;apply andb_true_iff in Check as [Hit Tail].
   set (next:=slide+pc+width disp op).
   assert (One:exists u,exec CoreTail.no_stores (instruction disp op) next c=Some u /\
      rip u=w64 next /\ tracks s (Transpose.step m op) u).
   { destruct op as [hi z a b|z a b imm| |z a b].
     - exact (permute_exec s m c (Unpack hi z a b) next eq_refl T).
     - exact (permute_exec s m c (Join z a b imm) next eq_refl T).
     - apply Z.eqb_eq in Hit. eapply load_mask with (base:=slide+ro);try assumption. unfold next;lia.
     - exact (permute_exec s m c (ShuffleBytes z a b) next eq_refl T). }
   destruct One as [u [One [PC U]]].
   destruct (IH (pc+width disp op) (Transpose.step m op) u Tail U
      ltac:(rewrite PC;unfold next;f_equal;ring) Lo Hi Al Swap) as [t [Rest [End Out]]].
   exists t;split.
   + eapply next_instruction with (u:=u);[exact At| |exact One|].
     * destruct op;try solve [intros addr count []]. intros addr count [[= <- <-]|[]].
       apply Z.eqb_eq in Hit. change (Guard.span_ok (within (slide+ro) 64) (w64(slide+pc+width disp Mask+disp)) 64=true).
       replace (slide+pc+width disp Mask+disp) with (slide+ro) by lia.
       rewrite w64_small by lia;apply span_within;lia.
     * change (checked_path (within (slide+ro) 64) CoreTail.no_stores next (instructions disp rest) u t);replace next with (slide+(pc+width disp op)) by (unfold next;ring);exact Rest.
   + split;[rewrite End;unfold bytes,instructions,width;cbn [map flat_map];rewrite length_app,Nat2Z.inj_add;f_equal;ring|exact Out].
Qed.

Definition start first := Image.offset (if (first=?0)%nat then Image.Block else Image.AfterUpper) Image.listing.
Definition disp pc ro first := ro-(pc+Z.of_nat(Image.offset (Image.SwapMask first) Image.listing)).
Definition linked pc code ro first :=
 let off:=start first in let d:=disp pc ro first in let ops:=transpose first in let bs:=bytes d ops in
 (off+length bs<=length code)%nat /\ firstn (length bs)(skipn off code)=bs /\
 forallb valid (instructions d ops)=true /\ masks_at (pc+Z.of_nat off) ro d ops=true.

Definition dest op := match op with Unpack _ d _ _ | Join d _ _ _ | ShuffleBytes d _ _=>d | Mask=>8%nat end.
Lemma unmodified ops r m : forallb (fun op=>negb(Nat.eqb r (dest op))) ops=true ->
 fold_left Transpose.step ops m r=m r.
Proof.
 revert m;induction ops as [|op ops IH];intros m H;[reflexivity|].
 cbn [forallb] in H;apply andb_true_iff in H as [Other Rest];cbn [fold_left];rewrite IH by exact Rest.
 destruct op;cbn [Transpose.step dest] in *;unfold Packed.update;
 apply negb_true_iff in Other;now rewrite Other.
Qed.
Definition kept first r := (16<=r<24)%nat \/ (first=8%nat /\ (r<8)%nat).
Lemma other_rows first r : first=0%nat \/ first=8%nat -> kept first r ->
 forallb (fun op=>negb(Nat.eqb r (dest op))) (transpose first)=true.
Proof.
 intros [->| ->] K;unfold kept in K;do 24 (destruct r;[first [reflexivity|lia]|]);lia.
Qed.

Definition native pc code ro literal := forall slide first s,
 (first=0%nat \/ first=8%nat) -> loaded s (slide+pc) code -> 0<=slide+pc -> slide+pc+Z.of_nat(length code)<=2^64 ->
 0<=slide+ro -> slide+ro+64<=2^64 -> (slide+ro) mod 64=0 -> loaded s (slide+ro) literal ->
 rip s=w64(slide+pc+Z.of_nat(start first)) ->
 exists t, Guard.run (Guard.Permissions (within (slide+pc) (Z.of_nat(length code))) (within (slide+ro) 64))
      CoreTail.no_stores (length(transpose first)) s=Some t /\
 rip t=w64(slide+pc+Z.of_nat(start first)+Z.of_nat(length(bytes (disp pc ro first)(transpose first)))) /\
 frame s t /\
 (forall r i,kept first r -> (i<64)%nat -> vbyte (lane t r) i=vbyte (lane s r) i) /\
 forall w j b,(w<8)%nat -> (j<8)%nat -> (b<8)%nat ->
 vbyte (lane t (first+w)%nat) (8*j+b)%nat=vbyte (lane s (8+j)%nat) (8*w+7-b)%nat.

Theorem checked pc code ro literal :
 (forall first,first=0%nat \/ first=8%nat -> linked pc code ro first) ->
 (64<=length literal)%nat -> (forall i,(i<64)%nat -> nth i literal 0=Z.of_nat(swap i)) ->
 native pc code ro literal.
Proof.
 intros Links Size Literals slide first s First Map Lo Hi Low High Al Lit PC.
 destruct (Links first First) as [Room [Code [Valid Masks]]].
 assert (Swap:swap_bytes s (slide+ro)) by (intros i I;rewrite Lit,Literals by lia;reflexivity).
 set (ops:=transpose first);set (d:=disp pc ro first);set (off:=start first);fold ops d off in Masks,Room,Code,Valid,PC |- *.
 destruct (path ops s slide ro d (pc+Z.of_nat off) Input s Masks
   ltac:(split;[repeat split;reflexivity|reflexivity]) ltac:(rewrite Z.add_assoc;exact PC) Low High Al Swap)
   as [t [Path [End [Frame Out]]]].
 exists t;split.
 - rewrite Z.add_assoc in Path. replace (length ops) with (length(instructions d ops)) by apply length_map.
   eapply (path_in_image _ _ _ _ _ _ _ _ Path);eauto;reflexivity.
 - rewrite Z.add_assoc in End. split;[exact End|split;[exact Frame|]]. split.
   + intros r i K I;specialize (Out r i I).
     rewrite unmodified in Out by (apply other_rows;assumption);exact Out.
   + intros w j b W J B. specialize (Out (first+w)%nat (8*j+b)%nat ltac:(lia)).
     change (known s (route first (first+w)%nat (8*j+b)%nat) (vbyte (lane t (first+w)%nat) (8*j+b)%nat)) in Out.
     rewrite transpose_bytes in Out by assumption;exact Out.
Qed.
