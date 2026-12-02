From Coq Require Import List ZArith Bool.
From Machine Require Import core.theory.ByteRanges core.theory.SysV sym.regions.MemoryGeometry.
From Machine.core Require State.
From Curve25519 Require Import Scalar SignedRadix16.
From ProofArithmetic Require Import Radix.
From Machine.core.theory Require SymbolicRows SymbolicMasks.
From Machine Require sym.assembly.IndexedLoad.
From Ed25519Simd.SignatureScalar Require Import Program.
Import ListNotations. Local Open Scope Z_scope.

(* The caller's arguments on its core state: RSI is the table of eight
   scalar pointers, RDI the 512-byte output. *)
Definition ptr s j := State.load 8 s (State.reg s State.RSI + 8*Z.of_nat j).
Definition scalar s j := read_le 32 (State.byte s) (ptr s j).
Definition output s x := State.reg s State.RDI <= x < State.reg s State.RDI+512.
Definition digits s dst j := map (fun k=>signed_byte (State.byte s (dst+64*Z.of_nat j+Z.of_nat k))) (seq 0 64).
Definition source s a n := fits64 a n /\ disjoint (State.reg s State.RDI) 512 a n.
Record placement s pc size ro : Prop := {
 out_fits : fits64 (State.reg s State.RDI) 512;
 code_fits : source s pc size;
 literals_fit : source s ro 32;
 table_fits : source s (State.reg s State.RSI) 64;
 scalar_fits : forall j,(j<8)%nat -> source s (ptr s j) 32;
 ret_fits : source s (State.reg s State.RSP) 8;
 next_sp_fits : State.reg s State.RSP+8 < 2^64
}.
Definition mapped s := State.bytes_at (State.byte s).
(* A constant load must fit wholly in the linked 32-byte object. The
   packing code only stores. *)
Definition literal_access ro a := (ro <=? a) && (a+8 <=? ro+32).
Definition no_row_load op := match SymbolicRows.loaded_row op with Some _=>false | None=>true end.

From Machine.core Require Bits.
From Machine.core.theory Require Program Permissions.
Module Guard := Machine.core.Access.
Module GuardFacts := Machine.core.theory.Permissions.

Definition output_policy s := State.Policy (fun x=>
 (State.reg s State.RDI<=?x) && (x<?State.reg s State.RDI+512)).

(* A call fetches only the symbol. Data loads can address the pointer table,
   its eight scalar slices, the 32-byte order or the saved return word. *)
Definition inputs_readable e x :=
 GuardFacts.within (State.reg e State.RSI) 64 x ||
 existsb (fun j=>GuardFacts.within (ptr e j) 32 x) (seq 0 8).
Definition access e origin (code:list Z) order :=
 Guard.Permissions (GuardFacts.within origin (Z.of_nat(length code)))
   (fun x=>inputs_readable e x || GuardFacts.within order 32 x || GuardFacts.within (State.reg e State.RSP) 8 x).

(* The return on the caller's core state [c]. The run is checked: it
   fetches only the symbol, reads only the regions [access] names and
   stores only into the 512-byte output. *)
Definition core_return_spec pc code ro literal := forall slide c,
 placement c (slide+pc) (Z.of_nat(length code)) (slide+ro) -> mapped c (slide+ro) literal ->
 Machine.core.theory.Program.loaded c (slide+pc) code -> State.rip c=Bits.w64 (slide+pc) ->
 exists n t, Guard.run (access c (slide+pc) code (slide+ro)) (output_policy c) n c=Some t /\
 State.rip t=State.load 8 c (State.reg c State.RSP) /\
 State.reg t State.RSP=State.reg c State.RSP+8 /\
 (forall g,In g callee_saved -> State.reg t g=State.reg c g) /\
 (forall x,~output c x -> State.byte t x=State.byte c x) /\
 0<=State.reg t State.RAX<256 /\
 forall j,(j<8)%nat -> let x:=scalar c j in
 let ds:=map (fun k=>signed_byte (State.byte t (State.reg c State.RDI+64*Z.of_nat j+Z.of_nat k))) (seq 0 64) in
 (Z.testbit (State.reg t State.RAX) (Z.of_nat j)=true <-> x<L) /\
 (if x <? L then Forall (fun d=> -8<=d<8) ds /\ number 16 ds=x else ds=repeat 0 64).

Record signature_scalar_contract pc code ro literal : Prop := {
 linked_code : image pc ro = Some code /\ forallb IndexedLoad.valid inputs=true /\
               forallb (SymbolicRows.checked false 8) write_digits=true;
 read_footprint : forallb (literal_access ro) (SymbolicMasks.targets (compare_pc pc) (block pc ro))=true /\
                  forallb no_row_load write_digits=true;
 linked_order : length literal=32%nat /\
     read_le 32 (fun a=>nth (Z.to_nat a) literal 0) 0=L;
 initializes_output : forall j,(j<8)%nat -> exists row,
     SymbolicRows.stores (SymbolicRows.run write_digits) j=Some row;
 core_return : core_return_spec pc code ro literal
}.
