From Coq Require Import List ZArith.
From Machine Require sym.packing.PackedWrites core.theory.WriteTrace.
From Machine Require Import sym.regions.RegionResult sym.cursors.LinkedCalls sym.packing.Packed sym.regions.ByteMemory
  sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Curve25519 Require Import SignedRadix16.
From Machine.core Require State Step.
From Machine.core.theory Require Program Permissions.
Module Guard := Machine.core.Access.
Module GuardFacts := Machine.core.theory.Permissions.
From Machine Require sym.cursors.StateView sym.regions.RegionABI sym.packing.BlockPipeline.
From Ed25519Simd.StageRound Require Import Program.
Import ListNotations. Local Open Scope Z_scope.

(* The output holds the two projective key operands around the affine base operand. *)
Definition first_row k : nat := match k with Odd => 0 | Base => 20 | Even => 35 end.
Definition columns k : nat := match k with Base => 15 | _ => 20 end.
Definition destination s x := regs s 7%nat <= x < regs s 7%nat + 3520.
Definition key_table s lane := read_word (mem s) (regs s 6%nat + 8 * Z.of_nat lane).
Definition digit_addr s r lane parity :=
  regs s r + 64 * Z.of_nat lane + 2 * regs s 9%nat + parity.
Definition digit s r lane parity := signed_byte (mem s (digit_addr s r lane parity)).
Definition parity k : Z := match k with Odd => 1 | _ => 0 end.

(* Address of the first word of this lane’s signed table entry. *)
Definition selected s k lane :=
  match k with
  | Base => regs s 2%nat + 120 * (136 + digit s 1%nat lane 0 + 16 * digit s 1%nat lane 1)
  | _ => key_table s lane + 160 * (8 - digit s 8%nat lane (parity k))
  end.

Definition source s a n := fits64 a n /\ disjoint (regs s 7%nat) 3520 a n.
Record placement pc n s : Prop := {
  output_range : fits64 (regs s 7%nat) 3520;
  output_aligned : regs s 7%nat mod 64 = 0;
  code_range : source s pc n;
  return_range : source s (regs s 4%nat) 8;
  return_rsp : regs s 4%nat + 8 < 2^64;
  pointers_range : source s (regs s 6%nat) 64;
  key_range : forall lane, (lane < 8)%nat -> source s (key_table s lane) (17*160);
  affine_range : source s (regs s 2%nat) (273*120);
  digits_range : forall r, r = 1%nat \/ r = 8%nat -> source s (regs s r) 512;
  pair_range : 0 <= regs s 9%nat < 32;
  signed_digits : forall r lane p, (r = 1%nat \/ r = 8%nat) -> (lane < 8)%nat ->
    0 <= p <= 1 -> -8 <= digit s r lane p < 8
}.

Definition within a n b m := b <= a /\ a+n <= b+m.
Definition input_access s k a width := exists lane, (lane < 8)%nat /\
  match width with
  | 1%nat => k <> Base /\ a = digit_addr s 8%nat lane (parity k)
  | 2%nat => k = Base /\ a = digit_addr s 1%nat lane 0
  | 8%nat => k <> Base /\ a = regs s 6%nat + 8 * Z.of_nat lane
  | 32%nat | 64%nat =>
      within a (Z.of_nat width) (selected s k lane) (8 * Z.of_nat (columns k))
  | _ => False
  end.
Definition reads_safe s k st := forall a n,
  In (a,n) (IndexedLoads.loads (IndexedLoads.summary (load_block k))) ->
  input_access s k (IndexedLoads.eval st a) n.

Fixpoint phase_writes pc s ks := match ks with nil=>nil | cons k rest=>
 let loads:=load_block k in let loaded:=IndexedLoads.execute loads s in
 PackedWrites.trace (pc+Z.of_nat(length(flat_map IndexedLoad.encode loads)))
    loaded Packed.initial (route k) ++
 phase_writes (pc+Z.of_nat(length(encode_phase k))) (phase s k) rest end.
Definition writes pc s := phase_writes (pc+Z.of_nat(length(flat_map IndexedLoad.encode prefix)))
  (IndexedLoads.execute prefix s) operands.

(* Data regions named by the entry registers. Each lane supplies one key
   table through the pointer array. The destination is write-only. *)
Definition lane_sources e j : list (Z*Z) :=
 [(digit_addr e 1 j 0,2);(digit_addr e 8 j 0,2)] ++
 map (fun k=>(selected e k j,8*Z.of_nat(columns k))) operands.
Definition sources e : list (Z*Z) :=
 [(regs e 6%nat,64);(regs e 4%nat,8)] ++ flat_map (lane_sources e) (seq 0 8).
Definition access e origin (raw:list Z) :=
 Guard.Permissions (GuardFacts.within origin (Z.of_nat(length raw)))
   (fun x=>existsb (fun '(a,n)=>GuardFacts.within a n x) (sources e)).

(* A complete native call on the original core state. Each output qword
   comes from the column and signed table entry selected for its own lane. *)
Definition native (raw:list Z) := forall c,
 let e:=StateView.cpu c in let pc:=State.rip c in
 Machine.core.theory.Program.loaded c pc raw -> placement pc (Z.of_nat(length raw)) e ->
 exists n t,Guard.run (access e pc raw) (BlockPipeline.policy 55 e) n c=Some t /\ SysV.returns_to c t /\
 forall k col lane,(col<columns k)%nat -> (lane<8)%nat ->
 State.load 8 t (State.reg c State.RDI+64*Z.of_nat(first_row k+col)+8*Z.of_nat lane)=
 State.load 8 c (selected e k lane+8*Z.of_nat col).

Record circuit_facts (bs:list Z) : Prop := {
  write_footprint : forall pc s, placement pc (Z.of_nat(length bs)) s ->
    WriteTrace.confined (destination s) (writes pc s) /\ forall x,
    mem (snd (run pc s)) x=WriteTrace.replay (mem s) (writes pc s) x;
  returned_words : forall pc s,well_formed s -> well_formed(snd(run pc s));
  stage_correct : forall pc s, placement pc (Z.of_nat (length bs)) s ->
    well_formed s ->
    let entry := IndexedLoads.execute prefix s in
    reads_safe s Odd entry /\ reads_safe s Base (phase entry Odd) /\
    reads_safe s Even (phase (phase entry Odd) Base) /\
    let '(ip,out) := run pc s in
    ip = read_word (mem s) (regs s 4%nat) /\
    regs out 4%nat = regs s 4%nat + 8 /\
    (forall r, In r sysv_saved -> regs out r = regs s r) /\
    preserved (fun x => ~destination s x) (mem s) (mem out) /\
    byte_memory (mem out) /\
    (forall k col lane, (col < columns k)%nat -> (lane < 8)%nat ->
      read_word (mem out) (regs s 7%nat + 64 * Z.of_nat (first_row k+col) + 8 * Z.of_nat lane) =
      read_word (mem s) (selected s k lane + 8 * Z.of_nat col))
}.

Record stage_contract bs : Prop := {
  linked_code : image = bs /\ valid_code = true;
  initializes_output : forall k col, (col < columns k)%nat ->
    exists v, stores (fold_left Packed.step (route k) Packed.initial) (first_row k+col)%nat=Some v;
  core_return : native bs
}.
