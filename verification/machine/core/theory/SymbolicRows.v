(* A buffer of 64-byte rows addressed through RDI, and straight-line blocks
   of unmasked EVEX.512 integer operations on it, evaluated on delayed
   expressions over a fixed core state.

   An expression names RAX, a lane or a row qword of the reference state, a
   literal, or a qword or byte operation on expressions. [step] follows an
   immediate move into RAX, broadcasts from RAX, VPADDQ with a register or row
   source, qword shifts, VPANDQ, VPSUBB, the byte and qword unpacks,
   VSHUFI64X2, row stores and VZEROUPPER. A row loaded after a store in the
   same block reads the stored register. [execute] runs a block from the
   reference state under any permissions that cover its bytes and the rows it
   loads. The state reached holds the computed RAX, every lane and every byte
   of the row buffer; the other registers, the opmasks, the flags and the
   bytes outside the buffer are kept. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Step.
From Machine.core Require Instr Encode.
From Machine.core.theory Require Import Basics Reads Memory Octets Program StraightLine Symbolic.
From Machine.core.theory Require Permissions.
Module Guard := Machine.core.Access.
Import ListNotations. Local Open Scope Z_scope.

Inductive expr :=
| Lit (v:Z) | Acc | Initial (r lane:nat) | Load (row lane:nat)
| Add (a b:expr) | LeftQ (a:expr) (n:nat) | RightQ (a:expr) (n:nat)
| Octet (a:expr) (k:nat) | AndB (a b:expr) | SubB (a b:expr).
Scheme Equality for expr.

Definition base (e:state) := reg e RDI.
Fixpoint value (e:state) x := match x with
 | Lit v => w64 v | Acc => reg e RAX | Initial r j => lane e r j
 | Load row j => load 8 e (base e+8*Z.of_nat (8*row+j))
 | Add a b => vpaddq (value e a) (value e b)
 | LeftQ a n => vpsllq (value e a) n | RightQ a n => vpsrlq (value e a) n
 | Octet a k => byte_of (value e a) (Z.of_nat k)
 | AndB a b => Z.land (value e a) (value e b)
 | SubB a b => (value e a-value e b) mod 256 end.

Inductive vec := Words (f:nat->expr) | Bytes (f:nat->expr).
Definition octet v (i:nat) := match v with
 | Bytes f => f i | Words f => Octet (f (i/8)%nat) (i mod 8)%nat end.
Fixpoint join (f:nat->expr) (i n:nat) := match n with
 | O => Lit 0 | S k => Add (f i) (LeftQ (join f (S i) k) 8) end.
Definition qword v j := match v with Words f => f j | Bytes f => join f (8*j)%nat 8 end.

(* Each operation is one core instruction. Rows are addressed through RDI. *)
Definition row_addr row := let d := 64*Z.of_nat row in
  Instr.Mem RDI None (Encode.disp_for 64 RDI d).
Definition Imm (wide:bool) (n:Z) :=
  if wide then Instr.MOVri64 RAX n else Instr.MOVri32 RAX n.
Definition Broadcast (octets:bool) (d:nat) :=
  if octets then Instr.VPBROADCASTBr d RAX else Instr.VPBROADCASTQr d RAX.
Definition AddRow (d a row:nat) := Instr.VBIN Instr.VPADDQ d 0 false a (Instr.VMem (row_addr row)).
Definition AddQ (d a b:nat) := Instr.VBIN Instr.VPADDQ d 0 false a (Instr.VReg b).
Definition ShiftQ (left:bool) (d a n:nat) := Instr.VSHIFT left d a (Z.of_nat n).
Definition And (d a b:nat) := Instr.VBIN Instr.VPANDQ d 0 false a (Instr.VReg b).
Definition Sub (d a b:nat) := Instr.VBINB Instr.VPSUBB d a b.
Definition Unpack (high:bool) (d a b:nat) :=
  Instr.VBINB (if high then Instr.VPUNPCKHBW else Instr.VPUNPCKLBW) d a b.
Definition UnpackQ (high:bool) (d a b:nat) :=
  Instr.VBIN (if high then Instr.VPUNPCKHQDQ else Instr.VPUNPCKLQDQ) d 0 false a (Instr.VReg b).
Definition Shuffle (d a b imm:nat) := Instr.VSHUFI64X2 d a b (Z.of_nat imm).
Definition Store (row a:nat) := Instr.VMOVstore false (row_addr row) 0 a.
Definition StoreAligned (row a:nat) := Instr.VMOVstore true (row_addr row) 0 a.
Definition Upper := Instr.VZEROUPPER.

Definition row_of (m:Instr.addr) := match m with
 | Instr.Mem _ _ d => Z.to_nat (disp_value 64 d/64) | Instr.RipRel _ => 0%nat end.
Definition same_disp (a b:Instr.disp) := match a,b with
 | Instr.NoDisp,Instr.NoDisp => true
 | Instr.Disp8 x,Instr.Disp8 y | Instr.Disp32 x,Instr.Disp32 y => x =? y
 | _,_ => false end.
Definition is_row (m:Instr.addr) := match m with
 | Instr.Mem RDI None d => same_disp d (Encode.disp_for 64 RDI (64*Z.of_nat (row_of m)))
 | _ => false end.
Definition loaded_row (i:Instr.instr) := match i with
 | Instr.VBIN Instr.VPADDQ _ _ _ _ (Instr.VMem m) => Some (row_of m) | _ => None end.

(* Exactly the instructions built above are accepted. *)
Definition valid_with_alignment aligned rows (i:Instr.instr) :=
 let zmms d a b := forallb (fun r=>(r <?32)%nat) [d;a;b] in
 match i with
 | Instr.MOVri64 RAX n => fits_unsigned 64 n
 | Instr.MOVri32 RAX n => fits_unsigned 32 n
 | Instr.VPBROADCASTBr d RAX | Instr.VPBROADCASTQr d RAX => (d <? 32)%nat
 | Instr.VBIN Instr.VPADDQ d O false a (Instr.VMem m) => let row := row_of m in
     is_row m && (d <? 32)%nat && (a <? 32)%nat && (row <? rows)%nat && fits_signed 32 (64*Z.of_nat row)
 | Instr.VMOVstore al m O a => let row := row_of m in
     is_row m && (if al then aligned else true) && (a <? 32)%nat && (row <? rows)%nat &&
     fits_signed 32 (64*Z.of_nat row)
 | Instr.VSHIFT _ d a n => (0 <=? n) && (d <? 32)%nat && (a <? 32)%nat && (Z.to_nat n <? 256)%nat
 | Instr.VSHUFI64X2 d a b n => (0 <=? n) && zmms d a b && (Z.to_nat n <? 256)%nat
 | Instr.VBIN (Instr.VPADDQ | Instr.VPANDQ | Instr.VPUNPCKLQDQ | Instr.VPUNPCKHQDQ) d O false a (Instr.VReg b)
 | Instr.VBINB (Instr.VPSUBB | Instr.VPUNPCKLBW | Instr.VPUNPCKHBW) d a b => zmms d a b
 | Instr.VZEROUPPER => true
 | _ => false end.
Definition checked aligned rows op := valid_with_alignment aligned rows op && Instr.valid op.

Record symbolic := Symbolic { acc:expr; zmm:nat->vec; stores:nat->option vec }.
Definition initial := Symbolic Acc (fun r=>Words (Initial r)) (fun _=>None).
Definition update {A} (f:nat->A) i a j := if Nat.eqb j i then a else f j.
Definition putv s d v := Symbolic (acc s) (update (zmm s) d v) (stores s).
Definition step s (i:Instr.instr) :=
 let q r := qword (zmm s r) in let b r := octet (zmm s r) in
 let unpack (high:bool) d a c := putv s d (Bytes(fun i=>
     let src := (16*(i/16) + (if high then 8 else 0) + i mod 16 / 2)%nat in
     if Nat.even i then b a src else b c src)) in
 let unpackq high d a c := putv s d (Bytes(fun i=>
     let '(r,j):=unpack_source high a c (i/8)%nat in b r (8*j+i mod 8)%nat)) in
 match i with
 | Instr.MOVri64 _ n | Instr.MOVri32 _ n => Symbolic (Lit n) (zmm s) (stores s)
 | Instr.VPBROADCASTBr d _ => putv s d (Bytes(fun _=>Octet (acc s) 0))
 | Instr.VPBROADCASTQr d _ => putv s d (Words(fun _=>acc s))
 | Instr.VBIN Instr.VPADDQ d _ _ a (Instr.VMem m) => let row := row_of m in
     let src := match stores s row with Some v=>qword v | None=>Load row end in
     putv s d (Words(fun j=>Add (q a j) (src j)))
 | Instr.VBIN Instr.VPADDQ d _ _ a (Instr.VReg src) => putv s d (Words(fun j=>Add (q a j) (q src j)))
 | Instr.VSHIFT to_left d a n => let n := Z.to_nat n in
     putv s d (Words(fun j=>if to_left then LeftQ (q a j) n else RightQ (q a j) n))
 | Instr.VBIN Instr.VPANDQ d _ _ a (Instr.VReg c) => putv s d (Bytes(fun i=>AndB (b a i) (b c i)))
 | Instr.VBINB Instr.VPSUBB d a c => putv s d (Bytes(fun i=>SubB (b a i) (b c i)))
 | Instr.VBINB Instr.VPUNPCKLBW d a c => unpack false d a c
 | Instr.VBINB Instr.VPUNPCKHBW d a c => unpack true d a c
 | Instr.VBIN Instr.VPUNPCKLQDQ d _ _ a (Instr.VReg c) => unpackq false d a c
 | Instr.VBIN Instr.VPUNPCKHQDQ d _ _ a (Instr.VReg c) => unpackq true d a c
 | Instr.VSHUFI64X2 d a c imm => let imm := Z.to_nat imm in putv s d (Bytes(fun i=>
     let '(r,j):=shuffle_source a c imm (i/8)%nat in b r (8*j+i mod 8)%nat))
 | Instr.VMOVstore _ m _ a => Symbolic (acc s) (zmm s) (update (stores s) (row_of m) (Some (zmm s a)))
 | Instr.VZEROUPPER => Symbolic (acc s) (fun r=>if (r <? 16)%nat then
     Words(fun j=>if (j <? 2)%nat then q r j else Lit 0) else zmm s r) (stores s)
 | _ => s
 end.
Definition run code := fold_left step code initial.

(* The bytes of the buffer the description determines. *)
Definition overlay rows e st x :=
 let off:=x-base e in
 if (0<=?off) && (off<?64*Z.of_nat rows) then
   match stores st (Z.to_nat (off/64)) with
   | Some v=>value e (octet v (Z.to_nat (off mod 64))) | None=>byte e x end
 else byte e x.

Lemma row_of_addr row : row_of (row_addr row)=row.
Proof.
 unfold row_of,row_addr. rewrite disp_value_for by reflexivity.
 rewrite Z.mul_comm,Z.div_mul by discriminate. apply Nat2Z.id.
Qed.
Lemma same_disp_eq a b : same_disp a b=true <-> a=b.
Proof.
 split;[destruct a,b;try discriminate;try reflexivity;intro H;apply Z.eqb_eq in H;congruence|].
 intros <-;destruct a;try reflexivity;apply Z.eqb_refl.
Qed.
Lemma is_row_addr row : is_row (row_addr row)=true.
Proof.
 change (same_disp (Encode.disp_for 64 RDI (64*Z.of_nat row))
   (Encode.disp_for 64 RDI (64*Z.of_nat (row_of (row_addr row))))=true).
 rewrite row_of_addr. now apply same_disp_eq.
Qed.
Lemma is_row_eq m : is_row m=true -> m=row_addr (row_of m).
Proof.
 destruct m as [b [index|] d|];try discriminate;destruct b;try discriminate.
 intro H;apply same_disp_eq in H. unfold row_addr;f_equal;exact H.
Qed.

Lemma step_AddRow s d a row : step s (AddRow d a row)=
 let src := match stores s row with Some v=>qword v | None=>Load row end in
 putv s d (Words(fun j=>Add (qword (zmm s a) j) (src j))).
Proof. unfold AddRow,step. rewrite row_of_addr. reflexivity. Qed.
Lemma step_ShiftQ s left d a n : step s (ShiftQ left d a n)=
 putv s d (Words(fun j=>if left then LeftQ (qword (zmm s a) j) n else RightQ (qword (zmm s a) j) n)).
Proof. unfold ShiftQ,step. rewrite Nat2Z.id. reflexivity. Qed.
Lemma step_Unpack s high d a c : step s (Unpack high d a c)=putv s d (Bytes(fun i=>
 let src := (16*(i/16) + (if high then 8 else 0) + i mod 16 / 2)%nat in
 if Nat.even i then octet (zmm s a) src else octet (zmm s c) src)).
Proof. destruct high;reflexivity. Qed.
Lemma step_UnpackQ s high d a c : step s (UnpackQ high d a c)=putv s d (Bytes(fun i=>
 let '(r,j):=unpack_source high a c (i/8)%nat in octet (zmm s r) (8*j+i mod 8)%nat)).
Proof. destruct high;reflexivity. Qed.
Lemma step_Shuffle s d a c imm : step s (Shuffle d a c imm)=putv s d (Bytes(fun i=>
 let '(r,j):=shuffle_source a c imm (i/8)%nat in octet (zmm s r) (8*j+i mod 8)%nat)).
Proof. unfold Shuffle,step. rewrite Nat2Z.id. reflexivity. Qed.
Lemma step_Store s row a : step s (Store row a)=
 Symbolic (acc s) (zmm s) (update (stores s) row (Some (zmm s a))).
Proof. unfold Store,step. rewrite row_of_addr. reflexivity. Qed.
Lemma step_StoreAligned s row a : step s (StoreAligned row a)=
 Symbolic (acc s) (zmm s) (update (stores s) row (Some (zmm s a))).
Proof. exact (step_Store s row a). Qed.

Lemma valid_AddRow aligned rows d a row : valid_with_alignment aligned rows (AddRow d a row)=
 (d <? 32)%nat && (a <? 32)%nat && (row <? rows)%nat && fits_signed 32 (64*Z.of_nat row).
Proof. unfold AddRow,valid_with_alignment. rewrite is_row_addr,row_of_addr. reflexivity. Qed.
Lemma valid_Store aligned rows row a : valid_with_alignment aligned rows (Store row a)=
 (a <? 32)%nat && (row <? rows)%nat && fits_signed 32 (64*Z.of_nat row).
Proof. unfold Store,valid_with_alignment. rewrite is_row_addr,row_of_addr. reflexivity. Qed.
Lemma valid_StoreAligned aligned rows row a : valid_with_alignment aligned rows (StoreAligned row a)=
 aligned && (a <? 32)%nat && (row <? rows)%nat && fits_signed 32 (64*Z.of_nat row).
Proof. unfold StoreAligned,valid_with_alignment. rewrite is_row_addr,row_of_addr. reflexivity. Qed.

(* A valid instruction is one of the operations. *)
Inductive shape : Instr.instr -> Prop :=
| IsImm wide n : shape (Imm wide n) | IsBroadcast octets d : shape (Broadcast octets d)
| IsAddRow d a row : shape (AddRow d a row) | IsAddQ d a b : shape (AddQ d a b)
| IsShiftQ left d a n : shape (ShiftQ left d a n)
| IsAnd d a b : shape (And d a b) | IsSub d a b : shape (Sub d a b)
| IsUnpack high d a b : shape (Unpack high d a b) | IsUnpackQ high d a b : shape (UnpackQ high d a b)
| IsShuffle d a b imm : shape (Shuffle d a b imm)
| IsStore row a : shape (Store row a) | IsStoreAligned row a : shape (StoreAligned row a)
| IsUpper : shape Upper.
Lemma valid_shape aligned rows i : valid_with_alignment aligned rows i=true -> shape i.
Proof.
 intro V;destruct i;try discriminate V;cbn [valid_with_alignment] in V;
 repeat match type of V with context[match ?x with _=>_ end] => destruct x;try discriminate V end.
 all: first [exact (IsImm true _)|exact (IsImm false _)|exact (IsBroadcast true _)|exact (IsBroadcast false _)
  |exact (IsAddQ _ _ _)|exact (IsAnd _ _ _)|exact (IsSub _ _ _)|exact (IsUnpack true _ _ _)
  |exact (IsUnpack false _ _ _)|exact (IsUnpackQ true _ _ _)|exact (IsUnpackQ false _ _ _)|exact IsUpper|idtac].
 all: repeat rewrite andb_true_iff in V.
 all: match goal with
  | |- shape (Instr.VBIN _ _ _ _ _ (Instr.VMem ?m)) => rewrite (is_row_eq m) by tauto;apply IsAddRow
  | |- shape (Instr.VMOVstore true ?m _ _) => rewrite (is_row_eq m) by tauto;apply IsStoreAligned
  | |- shape (Instr.VMOVstore false ?m _ _) => rewrite (is_row_eq m) by tauto;apply IsStore
  | |- shape (Instr.VSHIFT _ _ _ ?n) => rewrite <-(Z2Nat.id n) by (apply Z.leb_le;tauto);apply IsShiftQ
  | |- shape (Instr.VSHUFI64X2 _ _ _ ?n) => rewrite <-(Z2Nat.id n) by (apply Z.leb_le;tauto);apply IsShuffle
  end.
Qed.

(* Every expression denotes a qword; byte-built vectors hold bytes. *)
Lemma value_range e x : 0<=value e x<2^64.
Proof.
 induction x;cbn [value];try apply w64_range;try apply reg_range.
 - apply load8_range.
 - unfold vpsrlq;rewrite Z.shiftr_div_pow2 by lia;split;[apply Z.div_pos;lia|].
   apply (Z.le_lt_trans _ (value e x));[apply Z.div_le_upper_bound;[lia|]|lia].
   pose proof (Z.pow_pos_nonneg 2 (Z.of_nat n) ltac:(lia) ltac:(lia));nia.
 - unfold byte_of;pose proof (Z.mod_pos_bound (value e x/2^(8*Z.of_nat k)) 256 ltac:(lia));lia.
 - assert (B:Z.land (value e x2) (Z.ones 64)=value e x2) by (rewrite Z.land_ones,Z.mod_small;lia).
   rewrite <-B,Z.land_assoc,Z.land_ones by lia;apply Z.mod_pos_bound;lia.
 - pose proof (Z.mod_pos_bound (value e x1-value e x2) 256 ltac:(lia));lia.
Qed.

Definition small x:=0<=x<256.
Definition bounded e v:=match v with
 | Words _=>True | Bytes f=>forall i,(i<64)%nat -> small (value e (f i)) end.
Lemma octet_small e v i : bounded e v -> (i<64)%nat -> small (value e (octet v i)).
Proof.
 destruct v as [f|f];intros B I;[|apply B,I].
 cbn [octet value];unfold small,byte_of;apply Z.mod_pos_bound;lia.
Qed.
Lemma and_small a b : small b -> small (Z.land a b).
Proof.
 intro B;assert (M:Z.land b (Z.ones 8)=b) by (rewrite Z.land_ones,Z.mod_small;unfold small in *;lia).
 rewrite <-M,Z.land_assoc,Z.land_ones by lia;apply Z.mod_pos_bound;lia.
Qed.
Record words e st:=WordsOK {
 registers:forall r,bounded e (zmm st r);
 memory_rows:forall row v,stores st row=Some v -> bounded e v
}.
Lemma unpack_range high j : (j<8 -> 2*(j/2)+(if high:bool then 1 else 0)<8)%nat.
Proof. intros J;assert (j/2<4)%nat by (apply Nat.div_lt_upper_bound;lia);destruct high;lia. Qed.
Lemma shuffle_range imm j : (2*(imm/4^(j/2) mod 4)+j mod 2<8)%nat.
Proof. pose proof(Nat.mod_upper_bound (imm/4^(j/2)) 4 ltac:(lia));pose proof(Nat.mod_upper_bound j 2 ltac:(lia));lia. Qed.
Lemma unpack_index (hi:bool) i : (i<64)%nat ->
 (16*(i/16)+(if hi then 8 else 0)+i mod 16/2<64)%nat.
Proof.
 intro I;assert ((i/16<4)%nat) by (apply Nat.div_lt_upper_bound;lia).
 assert ((i mod 16/2<8)%nat) by (apply Nat.div_lt_upper_bound;[lia|apply Nat.mod_upper_bound;lia]).
 destruct hi;lia.
Qed.
Lemma update_bounded e (old:nat->vec) r v : (forall i,bounded e (old i)) -> bounded e v ->
 forall i,bounded e (update old r v i).
Proof. intros H X i;unfold update;destruct (_=?_)%nat;auto. Qed.

Lemma step_words e st op : words e st -> words e (step st op).
Proof.
 intros OK;pose proof(registers _ _ OK) as V.
 assert (Put:forall d v,bounded e v -> words e (putv st d v)).
 { intros d v B;constructor;[apply update_bounded;auto|exact (memory_rows _ _ OK)]. }
 destruct op;try exact OK;cbn [step];
 repeat match goal with |- words _ (match ?x with _=>_ end) => destruct x;try exact OK end;
 try solve [constructor;[exact V|exact (memory_rows _ _ OK)]];
 try (apply Put;first [exact I|intros i I]).
 all: try solve [unfold small,byte_of;apply Z.mod_pos_bound;lia|apply and_small,octet_small;auto
  |unfold small;apply Z.mod_pos_bound;lia].
 1,2: unfold unpack_source;apply octet_small;try apply V;
   assert (J:(i/8<8)%nat) by (apply Nat.div_lt_upper_bound;lia);
   assert ((i/8/2<4)%nat) by (apply Nat.div_lt_upper_bound;lia);pose proof(Nat.mod_upper_bound i 8 ltac:(lia));lia.
 4,5: destruct (Nat.even i);apply octet_small;try apply V;
   pose proof(Nat.mod_upper_bound i 16 ltac:(lia));assert ((i/16<4)%nat) by (apply Nat.div_lt_upper_bound;lia);
   assert ((i mod 16/2<8)%nat) by (apply Nat.div_lt_upper_bound;lia);lia.
 - unfold shuffle_source;apply octet_small;try apply V.
   pose proof(shuffle_range (Z.to_nat imm) (i/8));pose proof(Nat.mod_upper_bound i 8 ltac:(lia));lia.
 - constructor;[exact V|];intros i v;unfold update;cbn [stores];destruct (_=?_)%nat;
     [intros E;injection E as <-;apply V|apply (memory_rows _ _ OK)].
 - constructor;[|exact (memory_rows _ _ OK)];intro r;cbn [zmm];destruct (r<?16)%nat;[exact I|apply V].
Qed.
Lemma initial_words e : words e initial.
Proof. constructor;[intros r;exact I|intros r v E;discriminate]. Qed.

(* The byte and qword views of one little-endian vector. *)
Lemma join_pack e f n i : (n<=8)%nat ->
 (forall k,(i<=k<i+n)%nat -> small (value e (f k))) ->
 value e (join f i n)=pack (fun k=>value e (f k)) i n.
Proof.
 revert i;induction n;intros i N B;[reflexivity|].
 cbn [join value]. unfold vpaddq,vpsllq.
 rewrite IHn by (try lia;intros;apply B;lia).
 rewrite Z.shiftl_mul_pow2 by lia.
 change (2^Z.of_nat 8) with 256.
 pose proof (pack_bound (fun k=>value e (f k)) (S i) n ltac:(intros;apply B;lia)) as Tail.
 pose proof (B i ltac:(lia)) as Head. unfold small in Head.
 assert (256^Z.of_nat n<=256^7) by (apply Z.pow_le_mono_r;lia).
 rewrite (w64_small (_*256)),w64_small by (change (2^64) with (256*256^7);lia).
 change (value e (f i)+pack (fun k=>value e (f k)) (S i) n*256 =
   value e (f i)+256*pack (fun k=>value e (f k)) (S i) n);ring.
Qed.
Lemma lane_index j k : (k<8)%nat -> ((8*j+k)/8=j /\ (8*j+k) mod 8=k)%nat.
Proof.
 intro K;replace (8*j+k)%nat with (k+j*8)%nat by lia.
 rewrite Nat.div_add,Nat.mod_add,Nat.div_small,Nat.mod_small by lia;lia.
Qed.
Lemma octet_at e v i : bounded e v -> (i<64)%nat ->
 vbyte (fun j=>value e (qword v j)) i=value e (octet v i).
Proof.
 intros B I;destruct v as [f|f];[reflexivity|]. unfold vbyte.
 cbn [qword octet]. assert (J:(i/8<8)%nat) by (apply Nat.div_lt_upper_bound;lia).
 rewrite join_pack by (try lia;intros;apply B;lia). rewrite pack_at,byte_index;try reflexivity.
 - intros;apply B;lia.
 - apply Nat.mod_upper_bound;lia.
Qed.
Lemma match_qword e v (f:nat->Z) j : bounded e v -> (j<8)%nat ->
 (forall i,(8*j<=i<8*j+8)%nat -> vbyte f i=value e (octet v i)) ->
 w64(f j)=value e (qword v j).
Proof.
 intros B J E. rewrite <-pack_word.
 transitivity (word_of_bytes (fun k=>byte_of (value e (qword v j)) (Z.of_nat k))).
 - change (pack (fun k=>byte_of (f j) (Z.of_nat k)) 0 8=pack (fun k=>byte_of (value e (qword v j)) (Z.of_nat k)) 0 8).
   apply pack_ext. intros k K.
   assert (K':(k<8)%nat) by lia. destruct (lane_index j k K') as [D M].
   specialize (E (8*j+k)%nat ltac:(lia)).
   rewrite <-octet_at in E by (try exact B;lia). unfold vbyte in E. now rewrite D,M in E.
 - rewrite pack_word,w64_small;[reflexivity|apply value_range].
Qed.

Section Rows.
Variables (rows:nat) (e:state).

(* The core state agrees with a description relative to the reference [e]. *)
Record agrees st c : Prop := {
  acc_ok : reg c RAX=value e (acc st);
  other_ok : forall g, g<>RAX -> reg c g=reg e g;
  vec_ok : forall r j,(j<8)%nat -> lane c r j=value e (qword (zmm st r) j);
  mem_ok : forall x, byte c x=overlay rows e st x
}.
Definition kept c u := zf u=zf c /\ cf u=cf c /\ forall k j,kbit u k j=kbit c k j.
Definition addr row := base e+64*Z.of_nat row.

Lemma row_byte st row k : (row<rows)%nat -> (k<64)%nat ->
 overlay rows e st (addr row+Z.of_nat k)=
 match stores st row with Some v=>value e (octet v k) | None=>byte e (addr row+Z.of_nat k) end.
Proof.
 intros R K;unfold overlay,addr.
 replace (base e+64*Z.of_nat row+Z.of_nat k-base e) with (Z.of_nat k+Z.of_nat row*64) by ring.
 set (off:=Z.of_nat k+Z.of_nat row*64).
 assert ((0<=?off) && (off<?64*Z.of_nat rows)=true)%bool as Fits by
   (apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];unfold off;lia).
 rewrite Fits;unfold off;rewrite Z.div_add,Z.mod_add,Z.div_small,Z.mod_small by lia.
 cbn [Z.add];now rewrite !Nat2Z.id.
Qed.
Lemma outside_rows st x : ~(base e<=x<base e+64*Z.of_nat rows) -> overlay rows e st x=byte e x.
Proof.
 intro O; unfold overlay;destruct (_ && _)%bool eqn:E;[|reflexivity].
 apply andb_true_iff in E as [L H];apply Z.leb_le in L;apply Z.ltb_lt in H;lia.
Qed.

Lemma octet_read st c r i : agrees st c -> words e st -> (i<64)%nat ->
 vbyte (lane c r) i=value e (octet (zmm st r) i).
Proof.
 intros A W I. rewrite <-octet_at by (try exact I;apply (registers _ _ W)).
 unfold vbyte;rewrite (vec_ok _ _ A) by (apply Nat.div_lt_upper_bound;lia);reflexivity.
Qed.

Lemma row_address st c next row : agrees st c -> (row<rows)%nat ->
 0<=base e -> base e+64*Z.of_nat rows<=2^64 -> ea c 64 next (row_addr row)=addr row.
Proof.
 intros A R Lo Hi. unfold row_addr,ea,addr. rewrite (other_ok _ _ A) by discriminate.
 rewrite Z.add_0_r,disp_value_for by lia. apply w64_small;unfold base in *;lia.
Qed.

Lemma load_row st c row j : agrees st c -> words e st -> (row<rows)%nat -> (j<8)%nat ->
 vload c (addr row) j=value e (match stores st row with Some v=>qword v j|None=>Load row j end).
Proof.
 intros A W R J;unfold vload. destruct (stores st row) as [v|] eqn:S.
 - assert (B:bounded e v) by exact (memory_rows _ _ W _ _ S).
   rewrite (load8_bytes _ _ (value e (qword v j)));[apply w64_small,value_range|].
   intros k K. replace (addr row+8*Z.of_nat j+Z.of_nat k) with (addr row+Z.of_nat (8*j+k)) by lia.
   rewrite (mem_ok _ _ A),row_byte,S by lia.
   rewrite <-octet_at by (try exact B;lia);unfold vbyte. destruct (lane_index j k K) as [D M];now rewrite D,M.
 - cbn [value]. replace (base e+8*Z.of_nat(8*row+j)) with (addr row+8*Z.of_nat j) by (unfold addr;lia).
   apply load_ext. intros k K. replace (addr row+8*Z.of_nat j+Z.of_nat k) with (addr row+Z.of_nat (8*j+k)) by lia.
   rewrite (mem_ok _ _ A),row_byte,S by lia;reflexivity.
Qed.

Lemma with_pc_agrees st c ip : agrees st c -> agrees st (with_pc c ip).
Proof. destruct 1;constructor;assumption. Qed.

Lemma vector st c d v f : agrees st c ->
 (forall j,(j<8)%nat -> w64(f j)=value e (qword v j)) ->
 agrees (putv st d v) (set_vec c d f).
Proof.
 intros [A G V B] New;constructor;[exact A|exact G| |exact B].
 intros r j J;rewrite lane_set_vec;cbn [putv zmm];unfold update.
 destruct (r=?d)%nat;[apply New|apply V];exact J.
Qed.

Lemma store_row st c pol row r : agrees st c -> words e st -> (row<rows)%nat ->
 (forall x,base e<=x<base e+64*Z.of_nat rows -> writable pol x=true) ->
 exists u, store pol c (addr row) 64 (vbytes (lane c r))=Some u /\
   kept c u /\ agrees (step st (Store row r)) u.
Proof.
 intros A W R Allow. assert (Perm:permitted pol (addr row) 64=true).
 { unfold permitted;apply forallb_forall;intros i I;apply in_seq in I;apply Allow;unfold addr;lia. }
 rewrite (store_stored _ _ _ _ _ Perm). eexists;split;[reflexivity|split;[repeat split;reflexivity|]].
 destruct A as [Ax G V B];constructor;[exact Ax|exact G|exact V|].
 intro x;rewrite step_Store.
 destruct (Z_lt_ge_dec x (base e)), (Z_lt_ge_dec x (base e+64*Z.of_nat rows));
   try (rewrite byte_stored_out by (unfold addr;lia);rewrite B,!outside_rows by lia;reflexivity).
 set (q:=Z.to_nat ((x-base e)/64));set (k:=Z.to_nat ((x-base e) mod 64)).
 pose proof(Z.mod_pos_bound (x-base e) 64 ltac:(lia)) as K.
 assert(Q:0<=(x-base e)/64<Z.of_nat rows) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
 assert(E:x=addr q+Z.of_nat k) by
   (unfold addr,q,k;rewrite !Z2Nat.id by lia;pose proof(Z.div_mod (x-base e) 64 ltac:(lia));lia).
 assert(Qn:(q<rows)%nat) by (unfold q;lia).
 assert(Kn:(k<64)%nat) by (unfold k;lia).
 rewrite E,row_byte by assumption;cbn [stores];unfold update.
 destruct (Nat.eqb_spec q row) as [->|N].
 - rewrite byte_stored_in by lia. replace (addr row+Z.of_nat k-addr row) with (Z.of_nat k) by ring.
   unfold vbytes. rewrite Z.mod_small by (unfold byte_of;apply Z.mod_pos_bound;lia).
   rewrite <-(octet_at e (zmm st r) k (registers _ _ W r) Kn). unfold vbyte.
   rewrite Z2Nat.inj_div,Nat2Z.inj_mod,Nat2Z.id by lia.
   rewrite V by (apply Nat.div_lt_upper_bound;lia). reflexivity.
 - rewrite byte_stored_out by (unfold addr;lia). rewrite B,row_byte by assumption;reflexivity.
Qed.

Lemma scalar st c n bits : agrees st c -> 0<=n<2^bits -> bits<=64 ->
 agrees (Symbolic (Lit n) (zmm st) (stores st)) (set_reg c RAX n).
Proof.
 intros [A G V M] N Max;constructor;[rewrite reg_set_reg_same;cbn [value];reflexivity| |exact V|exact M].
 intros r D;rewrite reg_set_reg_other by congruence;apply G,D.
Qed.

(* A permutation moves whole qwords. Its byte-level expression preserves the
   byte's position in the selected source qword. *)
Lemma permute st c (select:nat->nat*nat) j :
 agrees st c -> words e st -> (j<8)%nat ->
 (forall h,(h<8)%nat -> (snd(select h)<8)%nat) ->
 let get h:=let '(r,k):=select h in lane c r k in
 let routed i:=let '(r,k):=select (i/8)%nat in octet (zmm st r) (8*k+i mod 8)%nat in
 w64 (get j)=value e (qword (Bytes routed) j).
Proof.
 intros A W J Range get routed. apply (match_qword _ _ get j);[|exact J|].
 - intros i I. unfold routed. pose proof (Range (i/8)%nat ltac:(apply Nat.div_lt_upper_bound;lia)) as R.
   destruct (select (i/8)%nat) as [r k]. cbn [snd] in R. apply octet_small;[apply (registers _ _ W)|].
   pose proof(Nat.mod_upper_bound i 8 ltac:(lia));lia.
 - intros i I. unfold vbyte,get,octet,routed. pose proof (Range (i/8)%nat ltac:(apply Nat.div_lt_upper_bound;lia)) as R.
   destruct (select (i/8)%nat) as [r k];cbn [snd] in R.
   pose proof (Nat.mod_upper_bound i 8 ltac:(lia)) as M.
   rewrite <- (octet_read st c r (8*k+i mod 8)%nat A W ltac:(lia)). unfold vbyte.
   destruct (lane_index k _ M) as [D E];now rewrite D,E.
Qed.

Ltac register_step :=
  eexists;split;[reflexivity|split;[reflexivity|split;[repeat split;reflexivity|]]];apply with_pc_agrees.

Lemma from_bytes_small (f:nat->Z) : (forall i,(i<64)%nat -> small (f i)) -> forall k,(k<64)%nat -> 0<=f k<256.
Proof. intros H k K;exact (H k K). Qed.

Lemma operation aligned st c pol op next :
 (aligned=true -> base e mod 64=0) -> 0<=base e -> base e+64*Z.of_nat rows<=2^64 ->
 (forall x,base e<=x<base e+64*Z.of_nat rows -> writable pol x=true) ->
 valid_with_alignment aligned rows op=true -> agrees st c -> words e st ->
 exists t, exec pol op next c=Some t /\ rip t=w64 next /\
   kept c t /\ agrees (step st op) t.
Proof.
 intros Align Lo Hi Allow Valid A W. pose proof (vec_ok _ _ A) as V.
 assert (Bytes:forall r i,(i<64)%nat -> vbyte (lane c r) i=value e (octet (zmm st r) i))
   by (intros;eapply octet_read;eassumption).
 pose proof (registers _ _ W) as Regs.
 pose proof (valid_shape _ _ _ Valid) as S;revert Valid.
 destruct S as [wide n|oct d|d a row|d a b|left d a n|d a b|d a b|hi d a b|
   hi d a b|d a b imm|row r|row r|];intro Valid.
 - destruct wide;cbn [valid_with_alignment Imm] in Valid;unfold fits_unsigned in Valid;
     rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Valid;register_step.
   + replace (w64 n) with n by (symmetry;apply w64_small;exact Valid).
     apply (scalar _ _ n 64 A Valid ltac:(lia)).
   + unfold trunc;rewrite Z.mod_small by exact Valid. apply (scalar _ _ n 32 A Valid ltac:(lia)).
 - destruct oct;register_step;apply (vector _ _ _ _ _ A);intros j J.
   + apply match_qword;[intros k K;unfold small,byte_of;apply Z.mod_pos_bound;lia|exact J|]. intros i I.
     rewrite from_bytes_at by (intros;try lia;apply Z.mod_pos_bound;lia).
     cbn [octet value];rewrite (acc_ok _ _ A);unfold byte_of;change (8*Z.of_nat 0) with 0.
     rewrite Z.pow_0_r,Z.div_1_r;reflexivity.
   + cbn [qword]. rewrite w64_small by apply reg_range;exact (acc_ok _ _ A).
 - rewrite valid_AddRow in Valid;repeat rewrite andb_true_iff in Valid. destruct Valid as [[[_ _] R] _];apply Nat.ltb_lt in R.
   rewrite step_AddRow.
   register_step;apply (vector _ _ _ _ _ A);intros j J;unfold masked,enabled,selected;cbn [Nat.eqb orb].
   cbn [vbin_lane vsrc_value qword value AddRow Instr.tuple]. unfold vpaddq. rewrite w64_idem.
   rewrite (row_address _ _ _ _ A R Lo Hi),(load_row _ _ _ _ A W R J),V by exact J.
   unfold vpaddq;destruct (stores st row);reflexivity.
 - register_step;apply (vector _ _ _ _ _ A);intros j J;unfold masked,enabled,selected;cbn [Nat.eqb orb].
   cbn [vbin_lane vsrc_value qword value]. unfold vpaddq. rewrite w64_idem,!V by exact J.
   reflexivity.
 - rewrite step_ShiftQ.
   register_step;apply (vector _ _ _ _ _ A);intros j J;cbn [qword value].
   destruct left;cbn [value];rewrite V by exact J.
   + unfold vpsllq;now rewrite w64_idem.
   + unfold vpsrlq;apply w64_small.
     pose proof (value_range e (RightQ (qword (zmm st a) j) n)) as Rg;cbn [value] in Rg;exact Rg.
 - register_step;apply (vector _ _ _ _ _ A);intros j J;unfold masked,enabled,selected;cbn [Nat.eqb orb].
   cbn [vbin_lane vsrc_value];apply (match_qword _ _ (fun k=>Z.land (lane c a k) (lane c b k)) j);
     [intros k K;apply and_small,octet_small;auto|exact J|].
   intros i I;unfold vbyte at 1. rewrite byte_land by lia. cbn [octet value].
   rewrite <- (Bytes a i),<- (Bytes b i) by lia;reflexivity.
 - register_step;apply (vector _ _ _ _ _ A);intros j J;apply match_qword;
     [intros k K;unfold small;apply Z.mod_pos_bound;lia|exact J|]. intros i I.
   rewrite from_bytes_at by (intros;try lia;apply Z.mod_pos_bound;lia).
   cbn [vbinb_byte octet value];now rewrite !Bytes by lia.
 - rewrite step_Unpack.
   register_step;apply (vector _ _ _ _ _ A);intros j J;apply match_qword.
   + intros i I. cbn [value]. destruct (Nat.even i);apply octet_small;[apply Regs|apply unpack_index,I|apply Regs|apply unpack_index,I].
   + exact J.
   + intros i I. rewrite from_bytes_at.
     * destruct hi;cbn [vbinb_byte octet value];destruct (Nat.even i);
         rewrite ?Nat.add_0_r;apply Bytes;first [exact (unpack_index true i ltac:(lia))|pose proof (unpack_index false i ltac:(lia)) as K;rewrite Nat.add_0_r in K;exact K].
     * intros k K;destruct hi;cbn [vbinb_byte];destruct (Nat.even k);apply vbyte_range.
     * lia.
 - rewrite step_UnpackQ.
   register_step;apply (vector _ _ _ _ _ A);intros j J;unfold masked,enabled,selected;cbn [Nat.eqb orb].
   pose proof (permute st c (unpack_source hi a b) j A W J
      ltac:(intros;apply unpack_range;assumption)) as Routed.
   destruct hi;cbn [vbin_lane vsrc_value unpack_source] in Routed |- *;
     destruct (Nat.even j);exact Routed.
 - rewrite step_Shuffle.
   register_step;apply (vector _ _ _ _ _ A);intros j J.
   rewrite Nat2Z.id. apply (permute st c (shuffle_source a b imm) j A W J).
   intros h H;apply shuffle_range.
 - rewrite valid_Store in Valid;repeat rewrite andb_true_iff in Valid;destruct Valid as [[_ R] _];apply Nat.ltb_lt in R.
   unfold Store at 1;cbn [Instr.tuple exec]. rewrite (row_address _ _ _ _ A R Lo Hi).
   destruct (store_row _ _ _ row r A W R Allow) as [u [Store [Kept U]]].
   rewrite Store;exists (with_pc u next);split;[reflexivity|split;[reflexivity|split;[exact Kept|apply with_pc_agrees,U]]].
 - rewrite valid_StoreAligned in Valid;repeat rewrite andb_true_iff in Valid;destruct Valid as [[[Al _] R] _];apply Nat.ltb_lt in R.
   unfold StoreAligned at 1;cbn [Instr.tuple exec]. rewrite (row_address _ _ _ _ A R Lo Hi).
   assert ((addr row mod 64=?0)=true) by
     (apply Z.eqb_eq;unfold addr;rewrite Z.mul_comm,Z.mod_add by lia;apply Align,Al).
   rewrite H;cbn [negb andb]. destruct (store_row _ _ _ row r A W R Allow) as [u [Store [Kept U]]].
   rewrite Store;exists (with_pc u next);split;[reflexivity|split;[reflexivity|split;[exact Kept|apply with_pc_agrees,U]]].
 - register_step;destruct A as [Ax G Z Mem];constructor;[exact Ax|exact G| |exact Mem].
   intros r j J;cbn [step Upper zmm];unfold lane;cbn [vecs].
   destruct (r<?16)%nat;cbn [andb qword];[|apply Z,J].
   destruct (Nat.ltb_spec j 2); [rewrite (proj2(Nat.leb_gt 2 j) ltac:(lia));apply Z,J|
     rewrite (proj2(Nat.leb_le 2 j) ltac:(lia));reflexivity].
Qed.

Definition reads_row x op := match loaded_row op with
 | Some row=>Permissions.within (addr row) 64 x | None=>false end.

Lemma reads_rows aligned ops st c next op : In op ops ->
 valid_with_alignment aligned rows op=true -> agrees st c -> 0<=base e -> base e+64*Z.of_nat rows<=2^64 ->
 Permissions.data_allowed (fun x=>existsb (fun o=>reads_row x o) ops) c next op.
Proof.
 intros Member V A Lo Hi. pose proof (valid_shape _ _ _ V) as S;revert Member V.
 destruct S as [[]|[]|d a row| | | | |[]|[]| | | |];intros Member V;
 unfold Permissions.data_allowed;cbn [AddRow Guard.operand_reads In];try contradiction.
 rewrite valid_AddRow in V;apply andb_true_iff in V as [V _];
 apply andb_true_iff in V as [_ J];apply Nat.ltb_lt in J.
 apply Permissions.single_span;rewrite (row_address _ _ _ _ A J Lo Hi).
 apply (Permissions.span_weaken (Permissions.within (addr row) 64)).
 - intros x Allowed;apply existsb_exists;exists (AddRow d a row);split;[exact Member|].
   unfold reads_row,AddRow,loaded_row;rewrite row_of_addr;exact Allowed.
 - apply Permissions.span_within;unfold addr;lia.
Qed.
End Rows.

Definition code_bytes ops := flat_map Encode.encode ops.

(* A block run from the reference state, under permissions that allow its
   bytes and the rows it loads, and a policy that allows the row buffer. *)
Theorem execute aligned rows ops perm pol c a :
 forallb (checked aligned rows) ops=true -> loaded c a (code_bytes ops) ->
 0<=a -> a+Z.of_nat(length(code_bytes ops))<=2^64 -> rip c=w64 a ->
 (forall i,(i<length(code_bytes ops))%nat ->
   ~(base c<=a+Z.of_nat i<base c+64*Z.of_nat rows) /\ Guard.executable perm (a+Z.of_nat i)=true) ->
 (forall x op,In op ops -> reads_row c x op=true -> Guard.readable perm x=true) ->
 (aligned=true -> base c mod 64=0) -> 0<=base c -> base c+64*Z.of_nat rows<=2^64 ->
 (forall x,base c<=x<base c+64*Z.of_nat rows -> writable pol x=true) ->
 exists t,Guard.run perm pol (length ops) c=Some t /\ kept c t /\
   rip t=w64(a+Z.of_nat(length(code_bytes ops))) /\ agrees rows c (run ops) t.
Proof.
 intros Check Map Lo Hi At Code Reads Align Low High Allow.
 set (track:=fun m u=>words c m /\ agrees rows c m u).
 assert (Start:track initial c).
 { split;[apply initial_words|constructor].
   - reflexivity.
   - intros;reflexivity.
   - intros;reflexivity.
   - intro x;unfold overlay;cbn [stores];destruct (_ && _)%bool;reflexivity. }
 destruct (StraightLine.execute_checked (fun i=>i) step track kept (checked aligned rows) pol
   (fun x=>~(base c<=x<base c+64*Z.of_nat rows))
   ltac:(intro;repeat split;reflexivity)
   ltac:(intros x y z [Z [C K]] [Z' [C' K']];repeat split;congruence)
   ltac:(intros op H;apply andb_true_iff in H;exact (proj2 H))
   ltac:(intros op st u next Valid [Bounds A];apply andb_true_iff in Valid as [Good _];
     destruct (operation rows c aligned st u pol op next Align Low High Allow Good A Bounds)
       as [t [One [PC [F T]]]];
     exists t;split;[exact One|split;[exact PC|split]];
     [intros x X;rewrite (mem_ok _ _ _ _ T),(mem_ok _ _ _ _ A),!outside_rows by exact X;reflexivity|
      split;[exact F|split;[apply step_words,Bounds|exact T]]])
   perm ops
   ltac:(intros op st u next Member V [_ A];apply andb_true_iff in V as [V _];
     intros x n In;eapply Permissions.span_weaken;[|exact (reads_rows rows c _ _ _ _ _ _ Member V A Low High x n In)];
     intros y Y;apply existsb_exists in Y as [o [O R]];exact (Reads y o O R))
   initial c a Check Start Map Lo Hi At Code) as [t [Run [F [PC [_ End]]]]].
 exists t;split;[exact Run|split;[exact F|split;[exact PC|exact End]]].
Qed.

(* The bytes of the buffer and outside it after a block. *)
Lemma stored_byte rows e st c row v k : agrees rows e st c -> (row<rows)%nat -> (k<64)%nat ->
 stores st row=Some v -> byte c (addr e row+Z.of_nat k)=value e (octet v k).
Proof. intros A R K S;rewrite (mem_ok _ _ _ _ A),row_byte,S by assumption;reflexivity. Qed.
Lemma kept_byte rows e st c x : agrees rows e st c -> ~(base e<=x<base e+64*Z.of_nat rows) ->
 byte c x=byte e x.
Proof. intros A X;rewrite (mem_ok _ _ _ _ A);apply outside_rows,X. Qed.
