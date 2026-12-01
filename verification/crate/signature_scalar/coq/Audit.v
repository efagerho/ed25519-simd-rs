From Coq Require Import List ZArith Bool.
From Machine Require Import sym.cursors.LinkedCalls sym.packing.IndexedLoads sym.cursors.WordSemantics
 sym.packing.PackedWrites core.theory.WriteTrace sym.regions.ByteMemory sym.regions.FlatMemory sym.regions.MemoryGeometry sym.regions.RegionResult.
From Machine.core Require State.
From Curve25519 Require Import Scalar SignedRadix16.
From ProofArithmetic Require Import Radix.
From Ed25519Simd.SignatureScalar Require Import Program.
Import ListNotations. Local Open Scope Z_scope.

Definition ptr s j := read_word (mem s) (regs s 6%nat + 8*Z.of_nat j).
Definition scalar s j := read_le 32 (mem s) (ptr s j).
Definition output s x := regs s 7%nat <= x < regs s 7%nat+512.
Definition digits s dst j := map (fun k=>signed_byte (mem s (dst+64*Z.of_nat j+Z.of_nat k))) (seq 0 64).
Definition source s a n := fits64 a n /\ disjoint (regs s 7%nat) 512 a n.
Record placement s pc size ro : Prop := {
 out_fits : fits64 (regs s 7%nat) 512;
 code_fits : source s pc size;
 literals_fit : source s ro 32;
 table_fits : source s (regs s 6%nat) 64;
 scalar_fits : forall j,(j<8)%nat -> source s (ptr s j) 32;
 ret_fits : source s (regs s 4%nat) 8;
 next_sp_fits : regs s 4%nat+8 < 2^64
}.
Definition mapped s := State.bytes_at (mem s).
Definition reads_inputs s := forall a n, In (a,n) (loads (summary inputs)) ->
 exists j,(j<8)%nat /\ ((n=8%nat /\ eval s a=regs s 6%nat+8*Z.of_nat j) \/
                          (n=32%nat /\ eval s a=ptr s j)).
(* Account for data reads outside the pointer-loading block. A constant load
   must fit wholly in the linked 32-byte object. The packing code only stores. *)
Definition literal_access ro a := (ro <=? a) && (a+8 <=? ro+32).
Definition no_row_load op := match Packed.loaded_row op with Some _=>false | None=>true end.

(* The digit stores are the only memory writes in the entry. Their PCs
   start immediately after the input loads and register comparison. *)
Definition digit_start pc size slide :=
 let suffix := flat_map Packed.encode Radix16Output.write_digits ++
   MaskTrace.encoding (MaskTrace.KmovEax result_mask) ++ Packed.encode Packed.Upper ++
   LinkedCalls.encoding 0 LinkedCalls.Return in
 slide+pc+size-Z.of_nat(length suffix).
Definition digit_writes pc size ro slide entry incoming :=
 PackedWrites.trace (digit_start pc size slide)
   (prepared pc ro slide entry incoming) Packed.initial Radix16Output.write_digits.

From Machine.core Require Bits Step.
From Machine.core.theory Require Program Permissions.
Module Guard := Machine.core.Access.
Module GuardFacts := Machine.core.theory.Permissions.
From Machine Require sym.cursors.Related sym.cursors.StateView.

Definition output_policy s := State.Policy (fun x=>
 (LinkedCalls.regs s 7%nat<=?x) && (x<?LinkedCalls.regs s 7%nat+512)).

(* A call fetches only the symbol. Data loads can address the pointer table,
   its eight scalar slices, the 32-byte order or the saved return word. *)
Definition inputs_readable e x :=
 GuardFacts.within (regs e 6%nat) 64 x ||
 existsb (fun j=>GuardFacts.within (ptr e j) 32 x) (seq 0 8).
Definition access e origin (code:list Z) order :=
 Guard.Permissions (GuardFacts.within origin (Z.of_nat(length code)))
   (fun x=>inputs_readable e x || GuardFacts.within order 32 x || GuardFacts.within (regs e 4%nat) 8 x).

(* The return for any symbolic CPU related to the core state. The proof
   establishes this form; the contract states the one below. *)
Definition related_return_spec pc code ro literal := forall slide e c carry ks,
 placement e (slide+pc) (Z.of_nat(length code)) (slide+ro) ->
 well_formed e -> mapped e (slide+ro) literal -> Related.related e carry ks c ->
 Machine.core.theory.Program.loaded c (slide+pc) code -> State.rip c=Bits.w64 (slide+pc) ->
 exists n t, Guard.run (access e (slide+pc) code (slide+ro)) (output_policy e) n c=Some t /\
 State.rip t=read_word (LinkedCalls.mem e) (LinkedCalls.regs e 4%nat) /\
 State.reg t State.RSP=State.reg c State.RSP+8 /\
 (forall g,In (Correspond.gn g) sysv_saved -> State.reg t g=State.reg c g) /\
 (forall x,~output e x -> State.byte t x=State.byte c x) /\
 0<=State.reg t State.RAX<256 /\
 forall j,(j<8)%nat -> let x:=scalar e j in
 let ds:=map (fun k=>signed_byte (State.byte t (State.reg c State.RDI+64*Z.of_nat j+Z.of_nat k))) (seq 0 64) in
 (Z.testbit (State.reg t State.RAX) (Z.of_nat j)=true <-> x<L) /\
 (if x <? L then Forall (fun d=> -8<=d<8) ds /\ number 16 ds=x else ds=repeat 0 64).


(* The return on the caller's core state [c]. [e] is the view of that state:
   its registers and memory are the canonical reads of [c]. *)
Definition core_return_spec pc code ro literal := forall slide c,
 let e := StateView.cpu c in
 placement e (slide+pc) (Z.of_nat(length code)) (slide+ro) -> mapped e (slide+ro) literal ->
 Machine.core.theory.Program.loaded c (slide+pc) code -> State.rip c=Bits.w64 (slide+pc) ->
 exists n t, Guard.run (access e (slide+pc) code (slide+ro)) (output_policy e) n c=Some t /\
 State.rip t=read_word (LinkedCalls.mem e) (LinkedCalls.regs e 4%nat) /\
 State.reg t State.RSP=State.reg c State.RSP+8 /\
 (forall g,In (Correspond.gn g) sysv_saved -> State.reg t g=State.reg c g) /\
 (forall x,~output e x -> State.byte t x=State.byte c x) /\
 0<=State.reg t State.RAX<256 /\
 forall j,(j<8)%nat -> let x:=scalar e j in
 let ds:=map (fun k=>signed_byte (State.byte t (State.reg c State.RDI+64*Z.of_nat j+Z.of_nat k))) (seq 0 64) in
 (Z.testbit (State.reg t State.RAX) (Z.of_nat j)=true <-> x<L) /\
 (if x <? L then Forall (fun d=> -8<=d<8) ds /\ number 16 ds=x else ds=repeat 0 64).

Record signature_scalar_contract pc code ro literal : Prop := {
 linked_code : image pc ro = Some code /\ forallb IndexedLoad.valid inputs=true /\
               forallb (Packed.valid 8) Radix16Output.write_digits=true;
 read_footprint : forallb (literal_access ro) (MaskedWords.targets (compare_pc pc) (block pc ro))=true /\
                  forallb no_row_load Radix16Output.write_digits=true;
 linked_order : length literal=32%nat /\
     read_le 32 (fun a=>nth (Z.to_nat a) literal 0) 0=L;
 initializes_output : forall j,(j<8)%nat -> exists row,
     Packed.stores Radix16Output.output_state j=Some row;
 write_footprint : forall slide entry incoming,
   let n:=Z.of_nat(length code) in let ws:=digit_writes pc n ro slide entry incoming in
   confined (output entry) ws /\ forall x,
   mem (snd (run pc n ro slide entry incoming)) x=WriteTrace.replay (mem entry) ws x;
 returns_correct : forall slide entry incoming,
   placement entry (slide+pc) (Z.of_nat(length code)) (slide+ro) ->
   well_formed entry -> mapped entry (slide+ro) literal ->
   reads_inputs entry /\
   let '(ip,out):=run pc (Z.of_nat(length code)) ro slide entry incoming in
   ip=read_word (mem entry) (regs entry 4%nat) /\
   regs out 4%nat=regs entry 4%nat+8 /\
   (forall r,In r sysv_saved -> regs out r=regs entry r) /\
   preserved (fun x=>~output entry x) (mem entry) (mem out) /\
   byte_memory (mem out) /\ 0<=regs out 0%nat<256 /\
   (forall j,(j<8)%nat ->
     let x:=scalar entry j in let ds:=digits out (regs entry 7%nat) j in
     (Z.testbit (regs out 0%nat) (Z.of_nat j)=true <-> x<L) /\
     (if x <? L then Forall (fun d=> -8<=d<8) ds /\ number 16 ds=x
      else ds=repeat 0 64));
 core_return : core_return_spec pc code ro literal
}.
