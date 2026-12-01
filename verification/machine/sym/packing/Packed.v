From Machine.core Require Bits.
From Coq Require Import List ZArith Bool.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.ByteMemory.
From Machine.core Require State Instr Encode Step.
Import ListNotations. Local Open Scope Z_scope.

(* Unmasked EVEX.512 integer operations on one RDI-relative row buffer.
   Expressions delay arithmetic while register moves and byte routing execute.
   Memory operands denote 64-byte rows. StoreAligned requires an aligned base. *)
Inductive expr :=
| Lit (v:Z) | Acc | Initial (r lane:nat) | Load (row lane:nat)
| Add (a b:expr) | LeftQ (a:expr) (n:nat) | RightQ (a:expr) (n:nat)
| Octet (a:expr) (k:nat) | AndB (a b:expr) | SubB (a b:expr).
Scheme Equality for expr.

Fixpoint value (s:cpu) e := match e with
| Lit v => v | Acc => regs s 0%nat | Initial r j => vectors s j r
| Load row j => buffer_words (mem s) (regs s 7%nat) (8*row+j)%nat
| Add a b => Bits.vpaddq (value s a) (value s b)
| LeftQ a n => Bits.vpsllq (value s a) n | RightQ a n => Bits.vpsrlq (value s a) n
| Octet a k => ByteRanges.word_byte (value s a) (Z.of_nat k)
| AndB a b => Z.land (value s a) (value s b)
| SubB a b => (value s a-value s b) mod 256 end.

Inductive vec := Words (f:nat->expr) | Bytes (f:nat->expr).
Definition byte v (i:nat) := match v with
| Bytes f => f i | Words f => Octet (f (i/8)%nat) (i mod 8)%nat end.
Fixpoint join (f:nat->expr) (i n:nat) := match n with
| O => Lit 0 | S k => Add (f i) (LeftQ (join f (S i) k) 8) end.
Definition qword v j := match v with Words f => f j | Bytes f => join f (8*j)%nat 8 end.

(* Each operation is one core instruction, built by the definitions below.
   Rows are addressed through RDI. *)
Definition row_addr row := let d := 64*Z.of_nat row in
  Instr.Mem State.RDI None (Encode.disp_for 64 State.RDI d).
Definition Imm (wide:bool) (n:Z) :=
  if wide then Instr.MOVri64 State.RAX n else Instr.MOVri32 State.RAX n.
Definition Broadcast (octets:bool) (d:nat) :=
  if octets then Instr.VPBROADCASTBr d State.RAX else Instr.VPBROADCASTQr d State.RAX.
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
Notation encode := Encode.encode (only parsing).

(* The row a memory operand names, whether the operand is that row's address
   as [row_addr] writes it, and the row an instruction loads. *)
Definition row_of (m:Instr.addr) := match m with
 | Instr.Mem _ _ d => Z.to_nat (Step.disp_value 64 d/64) | Instr.RipRel _ => 0%nat end.
Definition same_disp (a b:Instr.disp) := match a,b with
 | Instr.NoDisp,Instr.NoDisp => true
 | Instr.Disp8 x,Instr.Disp8 y | Instr.Disp32 x,Instr.Disp32 y => x =? y
 | _,_ => false end.
Definition is_row (m:Instr.addr) := match m with
 | Instr.Mem State.RDI None d =>
     same_disp d (Encode.disp_for 64 State.RDI (64*Z.of_nat (row_of m)))
 | _ => false end.
Definition loaded_row (i:Instr.instr) := match i with
 | Instr.VBIN Instr.VPADDQ _ _ _ _ (Instr.VMem m) => Some (row_of m) | _ => None end.

(* Exactly the instructions built above are accepted. *)
Definition valid_with_alignment aligned rows (i:Instr.instr) :=
 let zmms d a b := forallb (fun r=>(r <?32)%nat) [d;a;b] in
 match i with
 | Instr.MOVri64 State.RAX n => Bits.fits_unsigned 64 n
 | Instr.MOVri32 State.RAX n => Bits.fits_unsigned 32 n
 | Instr.VPBROADCASTBr d State.RAX | Instr.VPBROADCASTQr d State.RAX => (d <? 32)%nat
 | Instr.VBIN Instr.VPADDQ d O false a (Instr.VMem m) => let row := row_of m in
     is_row m && (d <? 32)%nat && (a <? 32)%nat && (row <? rows)%nat && Bits.fits_signed 32 (64*Z.of_nat row)
 | Instr.VMOVstore al m O a => let row := row_of m in
     is_row m && (if al then aligned else true) && (a <? 32)%nat && (row <? rows)%nat &&
     Bits.fits_signed 32 (64*Z.of_nat row)
 | Instr.VSHIFT _ d a n => (0 <=? n) && (d <? 32)%nat && (a <? 32)%nat && (Z.to_nat n <? 256)%nat
 | Instr.VSHUFI64X2 d a b n => (0 <=? n) && zmms d a b && (Z.to_nat n <? 256)%nat
 | Instr.VBIN (Instr.VPADDQ | Instr.VPANDQ | Instr.VPUNPCKLQDQ | Instr.VPUNPCKHQDQ) d O false a (Instr.VReg b)
 | Instr.VBINB (Instr.VPSUBB | Instr.VPUNPCKLBW | Instr.VPUNPCKHBW) d a b => zmms d a b
 | Instr.VZEROUPPER => true
 | _ => false end.

(* Use the stronger validator only with a proof of 64-byte RDI alignment. *)
Definition valid := valid_with_alignment false.

Record symbolic := State { acc:expr; zmm:nat->vec; stores:nat->option vec }.
Definition initial := State Acc (fun r=>Words (Initial r)) (fun _=>None).
Definition update {A} (f:nat->A) i a j := if Nat.eqb j i then a else f j.
Definition putv s d v := State (acc s) (update (zmm s) d v) (stores s).
(* Source register and qword for the two 128-bit-block permutations: the
   selections the core step makes. These operations preserve the byte
   position within each selected qword. *)
Notation unpack_source := Bits.unpack_source (only parsing).
Notation shuffle_source := Bits.shuffle_source (only parsing).
Definition step s (i:Instr.instr) :=
 let q r := qword (zmm s r) in let b r := byte (zmm s r) in
 let unpack (high:bool) d a c := putv s d (Bytes(fun i=>
     let src := (16*(i/16) + (if high then 8 else 0) + i mod 16 / 2)%nat in
     if Nat.even i then b a src else b c src)) in
 let unpackq high d a c := putv s d (Bytes(fun i=>
     let '(r,j):=unpack_source high a c (i/8)%nat in b r (8*j+i mod 8)%nat)) in
 match i with
 | Instr.MOVri64 _ n | Instr.MOVri32 _ n => State (Lit n) (zmm s) (stores s)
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
 | Instr.VMOVstore _ m _ a => State (acc s) (zmm s) (update (stores s) (row_of m) (Some (zmm s a)))
 | Instr.VZEROUPPER => State (acc s) (fun r=>if (r <? 16)%nat then
     Words(fun j=>if (j <? 2)%nat then q r j else Lit 0) else zmm s r) (stores s)
 | _ => s
 end.

(* Last store wins, including for reads following a store. Materialize the
   overlay in the same flat byte memory used by the SysV call model. *)
Definition finish rows state s :=
 let base:=regs s 7%nat in
 CPU (update (regs s) 0 (value s (acc state)))
     (fun j r=>value s (qword (zmm state r) j)) (flag s)
     (fun x=>let off:=x-base in
       if (0<=?off) && (off<?64*Z.of_nat rows) then
         match stores state (Z.to_nat (off/64)) with
         | Some v=>value s (byte v (Z.to_nat (off mod 64))) | None=>mem s x end
       else mem s x).
Definition execute rows code s := finish rows (fold_left step code initial) s.

Lemma row_of_addr row : row_of (row_addr row)=row.
Proof.
 unfold row_of,row_addr. rewrite Basics.disp_value_for by reflexivity.
 rewrite Z.mul_comm,Z.div_mul by discriminate. apply Nat2Z.id.
Qed.
Lemma same_disp_eq a b : same_disp a b=true <-> a=b.
Proof.
 split;[destruct a,b;try discriminate;try reflexivity;intro H;apply Z.eqb_eq in H;congruence|].
 intros <-;destruct a;try reflexivity;apply Z.eqb_refl.
Qed.
Lemma is_row_addr row : is_row (row_addr row)=true.
Proof.
 change (same_disp (Encode.disp_for 64 State.RDI (64*Z.of_nat row))
   (Encode.disp_for 64 State.RDI (64*Z.of_nat (row_of (row_addr row))))=true).
 rewrite row_of_addr. now apply same_disp_eq.
Qed.
Lemma is_row_eq m : is_row m=true -> m=row_addr (row_of m).
Proof.
 destruct m as [base [index|] d|];try discriminate;destruct base;try discriminate.
 intro H;apply same_disp_eq in H. unfold row_addr;f_equal;exact H.
Qed.

(* The evaluator on each operation. *)
Lemma step_Imm s wide n : step s (Imm wide n)=State (Lit n) (zmm s) (stores s).
Proof. destruct wide;reflexivity. Qed.
Lemma step_Broadcast s octets d : step s (Broadcast octets d)=
 putv s d (if octets then Bytes(fun _=>Octet (acc s) 0) else Words(fun _=>acc s)).
Proof. destruct octets;reflexivity. Qed.
Lemma step_AddRow s d a row : step s (AddRow d a row)=
 let src := match stores s row with Some v=>qword v | None=>Load row end in
 putv s d (Words(fun j=>Add (qword (zmm s a) j) (src j))).
Proof. unfold AddRow,step. rewrite row_of_addr. reflexivity. Qed.
Lemma step_ShiftQ s left d a n : step s (ShiftQ left d a n)=
 putv s d (Words(fun j=>if left then LeftQ (qword (zmm s a) j) n else RightQ (qword (zmm s a) j) n)).
Proof. unfold ShiftQ,step. rewrite Nat2Z.id. reflexivity. Qed.
Lemma step_Unpack s high d a c : step s (Unpack high d a c)=putv s d (Bytes(fun i=>
 let src := (16*(i/16) + (if high then 8 else 0) + i mod 16 / 2)%nat in
 if Nat.even i then byte (zmm s a) src else byte (zmm s c) src)).
Proof. destruct high;reflexivity. Qed.
Lemma step_UnpackQ s high d a c : step s (UnpackQ high d a c)=putv s d (Bytes(fun i=>
 let '(r,j):=unpack_source high a c (i/8)%nat in byte (zmm s r) (8*j+i mod 8)%nat)).
Proof. destruct high;reflexivity. Qed.
Lemma step_Shuffle s d a c imm : step s (Shuffle d a c imm)=putv s d (Bytes(fun i=>
 let '(r,j):=shuffle_source a c imm (i/8)%nat in byte (zmm s r) (8*j+i mod 8)%nat)).
Proof. unfold Shuffle,step. rewrite Nat2Z.id. reflexivity. Qed.
Lemma step_Store s row a : step s (Store row a)=
 State (acc s) (zmm s) (update (stores s) row (Some (zmm s a))).
Proof. unfold Store,step. rewrite row_of_addr. reflexivity. Qed.
Lemma step_StoreAligned s row a : step s (StoreAligned row a)=
 State (acc s) (zmm s) (update (stores s) row (Some (zmm s a))).
Proof. exact (step_Store s row a). Qed.

(* Validity of the operations whose operands are read back from the instruction. *)
Lemma valid_AddRow aligned rows d a row : valid_with_alignment aligned rows (AddRow d a row)=
 (d <? 32)%nat && (a <? 32)%nat && (row <? rows)%nat && Bits.fits_signed 32 (64*Z.of_nat row).
Proof. unfold AddRow,valid_with_alignment. rewrite is_row_addr,row_of_addr. reflexivity. Qed.
Lemma valid_Store aligned rows row a : valid_with_alignment aligned rows (Store row a)=
 (a <? 32)%nat && (row <? rows)%nat && Bits.fits_signed 32 (64*Z.of_nat row).
Proof. unfold Store,valid_with_alignment. rewrite is_row_addr,row_of_addr. reflexivity. Qed.
Lemma valid_StoreAligned aligned rows row a : valid_with_alignment aligned rows (StoreAligned row a)=
 aligned && (a <? 32)%nat && (row <? rows)%nat && Bits.fits_signed 32 (64*Z.of_nat row).
Proof. unfold StoreAligned,valid_with_alignment. rewrite is_row_addr,row_of_addr. reflexivity. Qed.
Lemma valid_ShiftQ aligned rows left d a n : valid_with_alignment aligned rows (ShiftQ left d a n)=
 (d <? 32)%nat && (a <? 32)%nat && (n <? 256)%nat.
Proof.
 unfold ShiftQ,valid_with_alignment.
 rewrite Nat2Z.id,(proj2 (Z.leb_le 0 _) (Nat2Z.is_nonneg n)). reflexivity.
Qed.
Lemma valid_Shuffle aligned rows d a c imm : valid_with_alignment aligned rows (Shuffle d a c imm)=
 forallb (fun r=>(r <?32)%nat) [d;a;c] && (imm <? 256)%nat.
Proof.
 unfold Shuffle,valid_with_alignment.
 rewrite Nat2Z.id,(proj2 (Z.leb_le 0 _) (Nat2Z.is_nonneg imm)). reflexivity.
Qed.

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
