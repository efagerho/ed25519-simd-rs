From Machine.core Require Bits.
From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.ProgramLayout
 sym.cursors.LinkedCalls sym.regions.ByteMemory.
From Machine.core Require State Instr Encode.
From Machine Require sym.assembly.IndexedLoad.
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

Inductive op :=
| Imm (wide:bool) (n:Z) | Broadcast (octets:bool) (d:nat)
| AddRow (d a row:nat) | AddQ (d a b:nat) | ShiftQ (left:bool) (d a n:nat)
| And (d a b:nat) | Sub (d a b:nat) | Unpack (high:bool) (d a b:nat)
| UnpackQ (high:bool) (d a b:nat)
| Shuffle (d a b imm:nat) | Store (row a:nat) | StoreAligned (row a:nat) | Upper.
(* Each operation is one core instruction; its bytes are the core encoder's.
   Rows are addressed through RDI. *)
Definition row_addr row := let d := 64*Z.of_nat row in
  Instr.Mem State.RDI None (Encode.disp_for 64 State.RDI d).
Definition core_of op : list Instr.instr := match op with
| Imm wide n => op_instrs (Program [] []) (if wide then MovAbsRax n else Mov32 0 n)
| Broadcast octets d => if octets then [Instr.VPBROADCASTBr d State.RAX]
                        else op_instrs (Program [] []) (BroadcastRax d)
| AddRow d a row => [Instr.VBIN Instr.VPADDQ d 0 false a (Instr.VMem (row_addr row))]
| AddQ d a b => [Instr.VBIN Instr.VPADDQ d 0 false a (Instr.VReg b)]
| ShiftQ to_left d a n => [Instr.VSHIFT to_left d a (Z.of_nat n)]
| And d a b => [Instr.VBIN Instr.VPANDQ d 0 false a (Instr.VReg b)]
| Sub d a b => [Instr.VBINB Instr.VPSUBB d a b]
| Unpack high d a b => [Instr.VBINB (if high then Instr.VPUNPCKHBW else Instr.VPUNPCKLBW) d a b]
| UnpackQ high d a b =>
    IndexedLoad.core_of (IndexedLoad.UnpackWords high d a b)
| Shuffle d a b imm => IndexedLoad.core_of (IndexedLoad.ShuffleWords d a b imm)
| Store row a => [Instr.VMOVstore false (row_addr row) 0 a]
| StoreAligned row a => [Instr.VMOVstore true (row_addr row) 0 a]
| Upper => [Instr.VZEROUPPER] end.
Definition encode op := flat_map Encode.encode (core_of op).

Definition valid_with_alignment aligned rows op := match op with
| Imm wide n => unsigned (if wide then 64 else 32) n
| Broadcast _ d => (d <? 32)%nat
| AddRow d a row => (d <? 32)%nat && (a <? 32)%nat && (row <? rows)%nat && signed 32 (64*Z.of_nat row)
| Store row a => (a <? 32)%nat && (row <? rows)%nat && signed 32 (64*Z.of_nat row)
| StoreAligned row a => aligned && (a <? 32)%nat && (row <? rows)%nat && signed 32 (64*Z.of_nat row)
| ShiftQ _ d a n => (d <? 32)%nat && (a <? 32)%nat && (n <? 256)%nat
| Shuffle d a b i => IndexedLoad.valid (IndexedLoad.ShuffleWords d a b i)
| And d a b | Sub d a b | Unpack _ d a b | AddQ d a b =>
    forallb (fun r=>(r <?32)%nat) [d;a;b]
| UnpackQ h d a b => IndexedLoad.valid (IndexedLoad.UnpackWords h d a b)
| Upper => true end.

(* Use the stronger validator only with a proof of 64-byte RDI alignment. *)
Definition valid := valid_with_alignment false.

Record symbolic := State { acc:expr; zmm:nat->vec; stores:nat->option vec }.
Definition initial := State Acc (fun r=>Words (Initial r)) (fun _=>None).
Definition update {A} (f:nat->A) i a j := if Nat.eqb j i then a else f j.
Definition putv s d v := State (acc s) (update (zmm s) d v) (stores s).
(* Source register and qword for the two 128-bit-block permutations.
   These operations preserve the byte position within each selected qword. *)
Definition unpack_source high (a b j:nat) :=
 (if Nat.even j then a else b, (2*(j/2)+(if high:bool then 1 else 0))%nat).
Definition shuffle_source (a b imm j:nat) :=
 let block := (j/2)%nat in
 (if (block <? 2)%nat then a else b, (2*(imm/4^block mod 4)+j mod 2)%nat).
Definition step s op :=
 let q r := qword (zmm s r) in let b r := byte (zmm s r) in
 match op with
 | Imm _ n => State (Lit n) (zmm s) (stores s)
 | Broadcast octets d => putv s d (if octets then Bytes(fun _=>Octet (acc s) 0)
                                   else Words(fun _=>acc s))
 | AddRow d a row => let src := match stores s row with Some v=>qword v | None=>Load row end in
                     putv s d (Words(fun j=>Add (q a j) (src j)))
 | AddQ d a src => putv s d (Words(fun j=>Add (q a j) (q src j)))
 | ShiftQ to_left d a n => putv s d (Words(fun j=>if to_left then LeftQ (q a j) n else RightQ (q a j) n))
 | And d a c => putv s d (Bytes(fun i=>AndB (b a i) (b c i)))
 | Sub d a c => putv s d (Bytes(fun i=>SubB (b a i) (b c i)))
 | Unpack high d a c => putv s d (Bytes(fun i=>
     let src := (16*(i/16) + (if high then 8 else 0) + i mod 16 / 2)%nat in
     if Nat.even i then b a src else b c src))
 | UnpackQ high d a c => putv s d (Bytes(fun i=>
     let '(r,j):=unpack_source high a c (i/8)%nat in b r (8*j+i mod 8)%nat))
 | Shuffle d a c imm => putv s d (Bytes(fun i=>
     let '(r,j):=shuffle_source a c imm (i/8)%nat in b r (8*j+i mod 8)%nat))
 | Store row a | StoreAligned row a => State (acc s) (zmm s) (update (stores s) row (Some (zmm s a)))
 | Upper => State (acc s) (fun r=>if (r <? 16)%nat then
     Words(fun j=>if (j <? 2)%nat then q r j else Lit 0) else zmm s r) (stores s)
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
