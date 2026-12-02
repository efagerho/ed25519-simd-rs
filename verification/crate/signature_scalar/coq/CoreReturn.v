(* The linked symbol on the core: one checked run from its entry through RET.
   The input block follows the eight pointers and transposes the scalars
   (symbolic execution), the comparison block is evaluated lane by lane
   ([SymbolicMasks]), the packing block stores the eight digit rows
   ([SymbolicRows]), and the last three instructions read the mask, clear
   upper lanes and return. Fetches stay in the symbol, loads in the pointer
   table, the scalars, the order and the return slot, and stores in the
   512-byte output. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions ByteRanges SysV BitWords SymbolicRows SymbolicMasks.
From Curve25519 Require Import Scalar SignedRadix16.
From ProofArithmetic Require Import Radix.
From Ed25519Simd.SignatureScalar Require Import Arithmetic Lanes Digits.
From Ed25519Simd.SignatureScalar Require Program Audit ObjectBytes OrderBytes.
Import ListNotations. Local Open Scope Z_scope.
Module R := SymbolicRows.
Module M := SymbolicMasks.
Module P := Ed25519Simd.SignatureScalar.Program.
Module GP := Machine.core.theory.Permissions.

Local Notation pc := ObjectBytes.address.
Local Notation ro := OrderBytes.address.
Definition code := ObjectBytes.symbol_bytes.
Definition order := OrderBytes.symbol_bytes.
Definition mid := Eval vm_compute in match M.assemble (P.block pc ro) with Some b=>b | None=>[] end.
Definition size := Eval vm_compute in Z.of_nat (length code).
Definition compare_at := Eval vm_compute in Z.of_nat (length P.load_bytes).
Definition pack_at := Eval vm_compute in compare_at+Z.of_nat (length mid).
Definition tail_at := Eval vm_compute in pack_at+Z.of_nat (length P.store_bytes).
Definition loads : list instruction := Eval vm_compute in
 match decode_block 24 [(0,code)] 0 with Some ops=>ops | None=>[] end.
Definition tail : list instruction := Eval vm_compute in
 match decode_block 3 [(0,code)] tail_at with Some ops=>ops | None=>[] end.

Lemma image_code : P.image pc ro=Some code.
Proof. vm_compute;reflexivity. Qed.
Lemma mid_ok : M.assemble (P.block pc ro)=Some mid.
Proof. vm_compute;reflexivity. Qed.
Lemma code_split : code=P.load_bytes++mid++P.store_bytes++P.tail_bytes.
Proof. vm_compute;reflexivity. Qed.
Lemma code_size : Z.of_nat (length code)=size /\ tail_at+8=size /\
 compare_at=Z.of_nat (length P.load_bytes) /\ pack_at=compare_at+Z.of_nat (length mid) /\
 tail_at=pack_at+Z.of_nat (length (R.code_bytes P.write_digits)) /\ P.compare_pc pc=pc+compare_at.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma loads_at : decode_block 24 [(0,code)] 0=Some loads.
Proof. vm_compute;reflexivity. Qed.
Lemma tail_dec : decode_block 3 [(0,code)] tail_at=Some tail.
Proof. vm_compute;reflexivity. Qed.
Lemma targets_ok : M.targets (P.compare_pc pc) (P.block pc ro)=[ro;ro+8;ro+8;ro+24;ro+24].
Proof. vm_compute;reflexivity. Qed.
Lemma rows_checked : forallb (R.checked false 8) P.write_digits=true.
Proof. vm_compute;reflexivity. Qed.
Lemma no_row_loads op : In op P.write_digits -> R.loaded_row op=None.
Proof. intro I;repeat (destruct I as [<-|I];[reflexivity|]);contradiction. Qed.
Lemma order_words : read_le 8 (fun i=>nth (Z.to_nat i) order 0) 0=l0 /\
 read_le 8 (fun i=>nth (Z.to_nat i) order 0) 8=l1 /\ read_le 8 (fun i=>nth (Z.to_nat i) order 0) 24=l3 /\
 length order=32%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.

Ltac perm_eval := repeat match goal with
 | |- context [shuffle_source ?a ?b ?imm ?j] =>
     let f:=eval vm_compute in (fst (shuffle_source true false imm j)) in
     let i:=eval vm_compute in (snd (shuffle_source true false imm j)) in
     change (shuffle_source a b imm j) with ((if f then a else b),i)
 | |- context [unpack_source ?h ?a ?b ?j] =>
     let f:=eval vm_compute in (fst (unpack_source h true false j)) in
     let i:=eval vm_compute in (snd (unpack_source h true false j)) in
     change (unpack_source h a b j) with ((if f then a else b),i)
 end;cbv beta iota.


(* The input block: eight pointer loads, eight 32-byte scalar loads and the
   transpose into one word per lane in ZMM8..11. It stores nothing. *)
Lemma inputs_block perm pol origin src c :
 loaded c origin code -> 0<=origin /\ origin+size<=2^64 ->
 (forall j,(j<length code)%nat -> writable pol (origin+Z.of_nat j)=false) ->
 (forall j,(j<length code)%nat -> G.executable perm (origin+Z.of_nat j)=true) ->
 rip c=w64(origin+0) -> reg c RSI=src -> 0<=src /\ src+64<=2^64 ->
 (forall x,src<=x<src+64 -> G.readable perm x=true) ->
 (forall j x,(j<8)%nat -> load 8 c (src+8*Z.of_nat j)<=x<load 8 c (src+8*Z.of_nat j)+32 -> G.readable perm x=true) ->
 (forall j,(j<8)%nat -> load 8 c (src+8*Z.of_nat j)+32<=2^64) ->
 exists t, G.run perm pol 24 c=Some t /\ rip t=w64(origin+compare_at) /\ (forall x,byte t x=byte c x) /\
 (forall g,g<>RAX -> g<>RCX -> reg t g=reg c g) /\
 forall i j,(i<4)%nat -> (j<8)%nat -> lane t (8+i) j=load 8 c (load 8 c (src+8*Z.of_nat j)+8*Z.of_nat i).
Proof.
 intros Map Fit RO X At Src SrcFit Table Scalars Fits.
 destruct code_size as [Size _].
 assert (Fit':0<=origin /\ origin+Z.of_nat(length code)<=2^64) by (rewrite Size;exact Fit).
 assert (S0:forall x,load 8 c src<=x<load 8 c src+32 -> G.readable perm x=true) by (intros x H;apply (Scalars 0%nat x ltac:(lia));rewrite Z.mul_0_r,Z.add_0_r;exact H).
 assert (F0:0<=load 8 c src /\ load 8 c src+32<=2^64) by (split;[apply load8_range|pose proof (Fits 0%nat ltac:(lia)) as H;rewrite Z.mul_0_r,Z.add_0_r in H;exact H]).
 assert (S1:forall x,load 8 c (src+8)<=x<load 8 c (src+8)+32 -> G.readable perm x=true) by (intros x;exact (Scalars 1%nat x ltac:(lia))).
 assert (F1:0<=load 8 c (src+8) /\ load 8 c (src+8)+32<=2^64) by (split;[apply load8_range|exact (Fits 1%nat ltac:(lia))]).
 assert (S2:forall x,load 8 c (src+16)<=x<load 8 c (src+16)+32 -> G.readable perm x=true) by (intros x;exact (Scalars 2%nat x ltac:(lia))).
 assert (F2:0<=load 8 c (src+16) /\ load 8 c (src+16)+32<=2^64) by (split;[apply load8_range|exact (Fits 2%nat ltac:(lia))]).
 assert (S3:forall x,load 8 c (src+24)<=x<load 8 c (src+24)+32 -> G.readable perm x=true) by (intros x;exact (Scalars 3%nat x ltac:(lia))).
 assert (F3:0<=load 8 c (src+24) /\ load 8 c (src+24)+32<=2^64) by (split;[apply load8_range|exact (Fits 3%nat ltac:(lia))]).
 assert (S4:forall x,load 8 c (src+32)<=x<load 8 c (src+32)+32 -> G.readable perm x=true) by (intros x;exact (Scalars 4%nat x ltac:(lia))).
 assert (F4:0<=load 8 c (src+32) /\ load 8 c (src+32)+32<=2^64) by (split;[apply load8_range|exact (Fits 4%nat ltac:(lia))]).
 assert (S5:forall x,load 8 c (src+40)<=x<load 8 c (src+40)+32 -> G.readable perm x=true) by (intros x;exact (Scalars 5%nat x ltac:(lia))).
 assert (F5:0<=load 8 c (src+40) /\ load 8 c (src+40)+32<=2^64) by (split;[apply load8_range|exact (Fits 5%nat ltac:(lia))]).
 assert (S6:forall x,load 8 c (src+48)<=x<load 8 c (src+48)+32 -> G.readable perm x=true) by (intros x;exact (Scalars 6%nat x ltac:(lia))).
 assert (F6:0<=load 8 c (src+48) /\ load 8 c (src+48)+32<=2^64) by (split;[apply load8_range|exact (Fits 6%nat ltac:(lia))]).
 assert (S7:forall x,load 8 c (src+56)<=x<load 8 c (src+56)+32 -> G.readable perm x=true) by (intros x;exact (Scalars 7%nat x ltac:(lia))).
 assert (F7:0<=load 8 c (src+56) /\ load 8 c (src+56)+32<=2^64) by (split;[apply load8_range|exact (Fits 7%nat ltac:(lia))]).
 symbolic Map Fit' RO X loads_at.
 - intros g A C;sym_eval;reflexivity.
 - intros i j I J.
   destruct i as [|[|[|[|i]]]];try lia;destruct j as [|[|[|[|[|[|[|[|j]]]]]]]];try lia.
   all: do 3 (sym_eval;perm_eval).
   all: cbv beta iota delta [Nat.leb Nat.ltb Bool.eqb Nat.modulo Nat.divmod Nat.sub fst snd].
   all: unfold vload;rewrite ?w64_load8;cbn [Z.of_nat Pos.of_succ_nat Pos.succ];rewrite ?Z.mul_0_r,?Z.add_0_r;
     repeat match goal with |- context [8*Zpos ?p] => let v:=eval compute in (8*Zpos p) in change (8*Zpos p) with v end;
     reflexivity.
Qed.

(* KMOVW EAX,K1, VZEROUPPER and RET. *)
Lemma tail_block perm pol origin sp w :
 loaded w origin code -> 0<=origin /\ origin+size<=2^64 ->
 (forall j,(j<length code)%nat -> writable pol (origin+Z.of_nat j)=false) ->
 (forall j,(j<length code)%nat -> G.executable perm (origin+Z.of_nat j)=true) ->
 rip w=w64(origin+tail_at) -> reg w RSP=sp -> 0<=sp -> sp+8<2^64 ->
 (forall x,sp<=x<sp+8 -> G.readable perm x=true) ->
 exists t, G.run perm pol 3 w=Some t /\ rip t=load 8 w sp /\ reg t RSP=sp+8 /\
 reg t RAX=bits_value 16 (kbit w 1) /\ (forall g,g<>RAX -> g<>RSP -> reg t g=reg w g) /\
 forall x,byte t x=byte w x.
Proof.
 intros Map Fit RO X At SP SpLo SpHi Ret.
 destruct code_size as [Size _].
 assert (Fit':0<=origin /\ origin+Z.of_nat(length code)<=2^64) by (rewrite Size;exact Fit).
 pose proof (BitWords.bits_value_spec 16 (kbit w 1)) as [Bits _].
 symbolic Map Fit' RO X tail_dec.
 intros g A S;sym_eval;reflexivity.
Qed.

Lemma loaded_part s a xs ys zs : loaded s a (xs++ys++zs) -> loaded s (a+Z.of_nat (length xs)) ys.
Proof.
 intro M;apply loaded_suffix in M;intros i I;rewrite (M i) by (rewrite length_app;lia);apply app_nth1,I.
Qed.
Lemma mapped_read s a bs n off : loaded s a bs -> 0<=off ->
 off+Z.of_nat n<=Z.of_nat(length bs) ->
 load n s (a+off)=read_le n (fun i=>nth (Z.to_nat i) bs 0) off.
Proof.
 intros M;revert off;induction n;intros off L U;[reflexivity|].
 change (load (S n) s (a+off)) with (byte s (a+off)+256*load n s (a+off+1)).
 cbn [read_le];replace (a+off+1) with (a+(off+1)) by ring.
 rewrite IHn by lia;rewrite <- (M (Z.to_nat off)) by lia;now rewrite Z2Nat.id by lia.
Qed.
Lemma load_words s a : load 32 s a=
 four_words (load 8 s a) (load 8 s (a+8)) (load 8 s (a+16)) (load 8 s (a+24)).
Proof.
 assert (Split:forall n m a, load (n+m) s a=load n s a+256^Z.of_nat n*load m s (a+Z.of_nat n)).
 { induction n as [|n IH];intros m b;[cbn [Nat.add Z.of_nat];change (load 0 s b) with 0;rewrite Z.add_0_r;ring|].
   change (load (S n+m) s b) with (byte s b+256*load (n+m) s (b+1)).
   change (load (S n) s b) with (byte s b+256*load n s (b+1)).
   rewrite IH,Nat2Z.inj_succ,Z.pow_succ_r by lia.
   replace (b+1+Z.of_nat n) with (b+Z.succ (Z.of_nat n)) by lia;ring. }
 unfold four_words.
 change 32%nat with (8+24)%nat;rewrite (Split 8%nat 24%nat).
 change 24%nat with (8+16)%nat;rewrite (Split 8%nat 16%nat).
 change 16%nat with (8+8)%nat;rewrite (Split 8%nat 8%nat).
 change (256^Z.of_nat 8) with Q.
 replace (a+Z.of_nat 8+Z.of_nat 8+Z.of_nat 8) with (a+24) by (cbn;ring).
 replace (a+Z.of_nat 8+Z.of_nat 8) with (a+16) by (cbn;ring).
 replace (a+Z.of_nat 8) with (a+8) by reflexivity.
 reflexivity.
Qed.

Section Entry.
Variables (slide:Z) (c:state).
Definition perm := Audit.access c (slide+pc) code (slide+ro).
Definition pol := Audit.output_policy c.
Definition pointer j := load 8 c (reg c RSI+8*Z.of_nat j).
Hypotheses (Place:Audit.placement c (slide+pc) (Z.of_nat(length code)) (slide+ro))
 (Mapped:Audit.mapped c (slide+ro) order) (Map:loaded c (slide+pc) code) (At:rip c=w64 (slide+pc)).

Local Notation sp:=(reg c RSP). Local Notation src:=(reg c RSI). Local Notation dst:=(reg c RDI).
Let apart a n := 0<=a /\ a+n<=2^64 /\ (dst+512<=a \/ a+n<=dst).
Lemma geometry : 0<=dst /\ dst+512<=2^64 /\ apart (slide+pc) size /\ apart (slide+ro) 32 /\
 apart src 64 /\ (forall j,(j<8)%nat -> apart (pointer j) 32) /\ apart sp 8 /\ sp+8<2^64.
Proof.
 destruct Place as [O C Lit T S Ret N].
 destruct code_size as [Size _]. rewrite Size in C.
 split;[exact (proj1 O)|split;[exact (proj2 O)|]].
 split;[exact (conj (proj1 (proj1 C)) (conj (proj2 (proj1 C)) (proj2 C)))|].
 split;[exact (conj (proj1 (proj1 Lit)) (conj (proj2 (proj1 Lit)) (proj2 Lit)))|].
 split;[exact (conj (proj1 (proj1 T)) (conj (proj2 (proj1 T)) (proj2 T)))|].
 split;[intros j J;specialize (S j J);exact (conj (proj1 (proj1 S)) (conj (proj2 (proj1 S)) (proj2 S)))|].
 split;[exact (conj (proj1 (proj1 Ret)) (conj (proj2 (proj1 Ret)) (proj2 Ret)))|exact N].
Qed.
Lemma readable_table x : src<=x<src+64 -> G.readable perm x=true.
Proof.
 intro X;unfold perm,Audit.access;cbn [G.readable];rewrite !orb_true_iff;left;left.
 unfold Audit.inputs_readable;rewrite orb_true_iff;left;apply GP.within_spec;exact X.
Qed.
Lemma readable_scalar j x : (j<8)%nat -> pointer j<=x<pointer j+32 -> G.readable perm x=true.
Proof.
 intros J X;unfold perm,Audit.access;cbn [G.readable];rewrite !orb_true_iff;left;left.
 unfold Audit.inputs_readable;rewrite orb_true_iff;right;apply existsb_exists;exists j.
 split;[apply in_seq;lia|apply GP.within_spec;exact X].
Qed.
Lemma readable_order x : slide+ro<=x<slide+ro+32 -> G.readable perm x=true.
Proof. intro X;unfold perm,Audit.access;cbn [G.readable];rewrite !orb_true_iff;left;right;apply GP.within_spec;exact X. Qed.
Lemma readable_ret x : sp<=x<sp+8 -> G.readable perm x=true.
Proof. intro X;unfold perm,Audit.access;cbn [G.readable];rewrite !orb_true_iff;right;apply GP.within_spec;exact X. Qed.
Lemma executable_code x : slide+pc<=x<slide+pc+size -> G.executable perm x=true.
Proof. intro X;unfold perm,Audit.access;cbn [G.executable];apply GP.within_spec;destruct code_size as [S _];rewrite S;exact X. Qed.
Lemma writable_output x : writable pol x=true <-> dst<=x<dst+512.
Proof. unfold pol,Audit.output_policy;cbn [writable];rewrite andb_true_iff,Z.leb_le,Z.ltb_lt;reflexivity. Qed.
Definition accepted j := load 32 c (pointer j) <? L.
Definition selected j := if accepted j then load 32 c (pointer j) else 0.

Theorem returns : exists n t, G.run perm pol n c=Some t /\
 rip t=load 8 c sp /\ reg t RSP=sp+8 /\
 (forall g,In g SysV.callee_saved -> reg t g=reg c g) /\
 (forall x,~(dst<=x<dst+512) -> byte t x=byte c x) /\
 0<=reg t RAX<256 /\
 forall j,(j<8)%nat -> let x:=load 32 c (pointer j) in
 let ds:=map (fun k=>signed_byte (byte t (dst+64*Z.of_nat j+Z.of_nat k))) (seq 0 64) in
 (Z.testbit (reg t RAX) (Z.of_nat j)=true <-> x<L) /\
 (if x <? L then Forall (fun d=> -8<=d<8) ds /\ number 16 ds=x else ds=repeat 0 64).
Proof.
 destruct geometry as (OutLo & OutHi & [CL [CH CA]] & [OL [OH OA]] & [TL [TH TA]] & Scal & [RL [RH RA]] & Next).
 destruct code_size as (Size & TailSize & Cmp & Pk & Tl & CPC).
 assert (RO:forall j,(j<length code)%nat -> writable pol (slide+pc+Z.of_nat j)=false).
 { intros j J;apply not_true_is_false;rewrite writable_output;lia. }
 assert (X:forall j,(j<length code)%nat -> G.executable perm (slide+pc+Z.of_nat j)=true).
 { intros j J;apply executable_code;lia. }
 (* Input loads and transpose. *)
 destruct (inputs_block perm pol (slide+pc) src c Map (conj CL CH) RO X ltac:(rewrite At;f_equal;ring) eq_refl (conj TL TH)
   readable_table (fun j x J=>readable_scalar j x J) (fun j J=>proj1 (proj2 (Scal j J))))
   as (u & RunA & AtU & BytesU & RegsU & LanesU).
 assert (MapU:loaded u (slide+pc) code) by (intros i I;rewrite BytesU;apply Map,I).
 (* Comparison and bias. *)
 assert (MidMap:loaded u (slide+P.compare_pc pc) mid).
 { rewrite CPC,Z.add_assoc,Cmp. pose proof MapU as M';rewrite code_split in M'. exact (loaded_part _ _ _ _ _ M'). }
 assert (Lits:M.literals_readable (G.readable perm) slide (P.compare_pc pc) (P.block pc ro)).
 { unfold M.literals_readable;rewrite targets_ok.
   repeat constructor;rewrite w64_small by lia;
   apply (span_range _ (slide+ro) (slide+ro+32) _ _ readable_order);lia. }
 assert (MidLen:Z.of_nat (length mid)=pack_at-compare_at) by lia.
 destruct (M.execute (G.readable perm) (G.executable perm) pol slide (P.compare_pc pc) (P.block pc ro) mid u
   mid_ok Lits MidMap ltac:(rewrite CPC;lia) ltac:(rewrite CPC,MidLen;lia)
   ltac:(intros j J;apply executable_code;rewrite CPC;lia) ltac:(rewrite AtU,CPC;f_equal;ring))
   as (v & RunB & [BytesV [_ [_ RegsV]]] & AtV & Lanes).
 set (rd:=fun t=>load 8 u (w64 (slide+t))) in Lanes.
 assert (LoadU:forall n a,load n u a=load n c a) by (intros n a;apply load_ext;intros;apply BytesU).
 destruct order_words as (W0 & W1 & W3 & OLen).
 assert (Rd:forall off,0<=off<=24 -> rd (ro+off)=read_le 8 (fun i=>nth (Z.to_nat i) order 0) off).
 { intros off O;unfold rd;rewrite w64_small by lia;rewrite LoadU,Z.add_assoc;apply mapped_read;[exact Mapped|lia|rewrite OLen;cbn;lia]. }
 assert (R0:rd ro=l0) by (rewrite <-W0,<-Rd by lia;now rewrite Z.add_0_r).
 assert (R1:rd (ro+8)=l1) by (rewrite <-W1;apply Rd;lia).
 assert (R3:rd (ro+24)=l3) by (rewrite <-W3;apply Rd;lia).
 assert (Run:forall j,M.lanes_after slide (load 8 u) (P.compare_pc pc) (P.block pc ro) (M.lanes_of u) j=
   fold_left (M.item_step_for_bit (j<?8)%nat (j<?16)%nat rd) (P.compare_order ro++P.bias_words) (M.lanes_of u j)).
 { intro j;unfold M.lanes_after,M.run,P.block;apply M.run_link,P.sources. }
 assert (Words:forall j,(j<8)%nat -> four_words (lane u 8 j) (lane u 9 j) (lane u 10 j) (lane u 11 j)=load 32 c (pointer j)).
 { intros j J;rewrite load_words.
   pose proof (LanesU 0%nat j ltac:(lia) J) as L0;pose proof (LanesU 1%nat j ltac:(lia) J) as L1;
   pose proof (LanesU 2%nat j ltac:(lia) J) as L2;pose proof (LanesU 3%nat j ltac:(lia) J) as L3.
   cbn [Nat.add] in L0,L1,L2,L3;rewrite L0,L1,L2,L3;unfold pointer.
   change (8*Z.of_nat 0) with 0;change (8*Z.of_nat 1) with 8;change (8*Z.of_nat 2) with 16;change (8*Z.of_nat 3) with 24.
   now rewrite Z.add_0_r. }
 assert (LaneV:forall j,(j<8)%nat -> kbit v 1 j=accepted j /\ forall i,(i<4)%nat -> lane v i j=qword_chunk (selected j+bias 64) i).
 { intros j J;destruct Lanes as [V K _].
   destruct (lane_result (fun r=>lane u r j) (fun k=>kbit u k j) (reg u RAX) rd ro j J
     ltac:(intros i I;apply w64_range) R0 R1 R3) as [Mk Zm].
   cbv zeta in Mk,Zm;rewrite Words in Mk,Zm by exact J.
   split.
   - rewrite K by lia;rewrite Run;exact Mk.
   - intros i I;rewrite V by exact J;rewrite Run;rewrite Zm by exact I;reflexivity. }
 assert (HighV:forall j,(8<=j)%nat -> kbit v 1 j=false).
 { intros j J;destruct (Nat.ltb_spec j 64) as [Lo|Hi].
   - destruct Lanes as [_ K _];rewrite K by exact Lo;rewrite Run;apply high_result,J.
   - unfold kbit;rewrite (proj2 (Nat.ltb_ge j 64) Hi);reflexivity. }
 (* Digit packing. *)
 assert (MapV:loaded v (slide+pc) code) by (intros i I;rewrite BytesV;apply MapU,I).
 assert (DstV:reg v RDI=dst) by (rewrite RegsV,RegsU by discriminate;reflexivity).
 assert (RowsMap:loaded v (slide+pc+pack_at) (R.code_bytes P.write_digits)).
 { assert (E:code=(P.load_bytes++mid)++P.store_bytes++P.tail_bytes) by (rewrite <-app_assoc;exact code_split).
   pose proof MapV as M';rewrite E in M';apply loaded_part in M'.
   rewrite length_app,Nat2Z.inj_add,<-Cmp,<-Pk in M';exact M'. }
 destruct (R.execute false 8 P.write_digits perm pol v (slide+pc+pack_at) rows_checked RowsMap ltac:(lia) ltac:(lia)
   ltac:(rewrite AtV,CPC;f_equal;lia)
   ltac:(intros i I;unfold R.base;rewrite DstV;split;[lia|apply executable_code;lia])
   ltac:(intros x op Op Rd';unfold R.reads_row in Rd';rewrite no_row_loads in Rd' by exact Op;discriminate)
   ltac:(discriminate) ltac:(unfold R.base;lia) ltac:(unfold R.base;lia)
   ltac:(unfold R.base;rewrite DstV;intros x X';apply writable_output;exact X'))
   as (w & RunC & [_ [_ KeptC]] & AtW & AgreeC).
 assert (Whole:G.run perm pol ((24+length (P.block pc ro))+length P.write_digits) c=Some w).
 { eapply GP.run_append;[eapply GP.run_append;[exact RunA|exact RunB]|exact RunC]. }
 pose proof (run_outside _ _ _ _ _ Whole) as OutW.
 assert (MapW:loaded w (slide+pc) code) by (intros i I;rewrite OutW by (apply RO,I);apply Map,I).
 assert (SpW:reg w RSP=sp) by (rewrite (R.other_ok _ _ _ _ AgreeC),RegsV,RegsU by discriminate;reflexivity).
 (* Mask, upper lanes and return. *)
 destruct (tail_block perm pol (slide+pc) sp w MapW (conj CL CH) RO X ltac:(rewrite AtW;f_equal;lia) SpW RL
   ltac:(lia) readable_ret) as (t & RunD & RipT & SpT & RaxT & RegsT & BytesT).
 exists (((24+length (P.block pc ro))+length P.write_digits)+3)%nat,t;split;[eapply GP.run_append;[exact Whole|exact RunD]|].
 assert (Outside:forall x,~(dst<=x<dst+512) -> byte t x=byte c x).
 { intros x X';rewrite BytesT;apply OutW,not_true_is_false;rewrite writable_output;exact X'. }
 assert (Mask:bits_value 16 (kbit w 1)=bits_value 16 (kbit v 1)) by (apply BitWords.bits_value_ext;intros;apply KeptC).
 split;[rewrite RipT;apply load_ext;intros i I;apply OutW,not_true_is_false;rewrite writable_output;lia|].
 split;[exact SpT|].
 split.
 { intros g In';assert (N:g<>RAX /\ g<>RSP /\ g<>RCX) by (cbn in In';intuition subst;discriminate).
   rewrite RegsT,(R.other_ok _ _ _ _ AgreeC),RegsV,RegsU by tauto;reflexivity. }
 split;[exact Outside|].
 rewrite RaxT,Mask.
 split.
 { change 16%nat with (8+8)%nat;rewrite BitWords.zero_extended by exact HighV.
   exact (proj1 (BitWords.bits_value_spec 8 (kbit v 1))). }
 intros j J x ds.
 destruct (LaneV j J) as [Kj Wj].
 split;[rewrite (proj2 (BitWords.bits_value_spec 16 (kbit v 1)) j ltac:(lia)),Kj;apply Z.ltb_lt|].
 assert (Ds:ds=map (digit (selected j)) (seq 0 64)).
 { unfold ds;apply map_ext_in;intros k K;apply in_seq in K.
   rewrite BytesT,<-DstV;apply (row_digit v w (selected j) j k AgreeC J ltac:(lia) Wj). }
 rewrite Ds;unfold selected,accepted;fold x;destruct (Z.ltb_spec x L).
 - split;[apply Forall_forall;intros d I;apply in_map_iff in I as [k [<- _]];apply digit_range|].
   apply reconstruct;unfold canonical_scalar;split;[apply load_range|assumption].
 - apply trans_eq with (map (fun _ : nat=>0) (seq 0 64));[apply map_ext_in;intros k K;apply zero_digit;apply in_seq in K;lia|reflexivity].
Qed.
End Entry.

Theorem functional : Audit.core_return_spec pc code ro order.
Proof. exact returns. Qed.
