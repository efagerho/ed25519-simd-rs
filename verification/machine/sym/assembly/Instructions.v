From Machine.core Require Bits.
From Coq Require Import ZArith List Bool.
From Machine.core Require State Instr Encode.
Import ListNotations.
Open Scope Z_scope.

(* Unmasked EVEX.512 forms that write a ZMM destination. Register numbers
   name architectural registers. Load takes a GPR base and byte displacement. *)
Inductive opcode :=
| Copy (src : nat) | Load (base : nat) (disp : Z)
| Xor (a b : nat) | Add (a b : nat) | Sub (a b : nat) | Mul (a b : nat)
| Shl (a n : nat) | Shr (a n : nat) | And (a b : nat)
| Madd (high : bool) (a b : nat)
| MaddMem (high : bool) (a base : nat) (disp : Z).
Definition instruction := (nat * opcode)%type.

Definition load_operands (code : list instruction) :=
 flat_map (fun i => match snd i with Load b d | MaddMem _ _ b d => [(b,d)] | _ => [] end) code.

Definition encodable (i : instruction) :=
  let '(dst, op) := i in
  let zmm n := Nat.ltb n 32 in
  zmm dst && match op with
  | Copy src => zmm src
  | MaddMem _ a base disp => zmm a && Nat.ltb base 16 && (-2^31 <=? disp) && (disp <? 2^31)
  | Load base disp => Nat.ltb base 16 && (-2^31 <=? disp) && (disp <? 2^31)
  | Shl a n | Shr a n => zmm a && Nat.ltb n 256
  | Xor a b | Add a b | Sub a b | Mul a b | And a b | Madd _ a b => zmm a && zmm b
  end.

(* At a fixed qword lane, read [base + disp] through the supplied memory view. *)
Definition bits (load : nat -> Z -> Z) (r : nat -> Z) dst op :=
  match op with
  | Copy src => r src
  | Load base disp => load base disp
  | Xor a b => Z.lxor (r a) (r b)
  | Add a b => Bits.vpaddq (r a) (r b)
  | Sub a b => Bits.vpsubq (r a) (r b)
  | Mul a b => Bits.vpmullq (r a) (r b)
  | Shl a n => Bits.vpsllq (r a) n
  | Shr a n => Bits.vpsrlq (r a) n
  | And a b => Z.land (r a) (r b)
  | Madd high a b => Bits.madd52 high (r dst) (r a) (r b)
  | MaddMem high a base disp => Bits.madd52 high (r dst) (r a) (load base disp)
  end.

Notation put := State.put (only parsing).
Fixpoint run (load : nat -> Z -> Z) (code : list instruction) (r : nat -> Z) :=
  match code with
  | [] => r
  | (dst, op) :: rest => run load rest (put r dst (bits load r dst op))
  end.

Lemma run_ext load1 load2 code r1 r2 :
 (forall b d, load1 b d = load2 b d) -> (forall r, r1 r = r2 r) ->
 forall r, run load1 code r1 r = run load2 code r2 r.
Proof.
 intro L; revert r1 r2; induction code as [|[dst op] tail IH];
 intros r1 r2 R; [exact R|].
 cbn [run]; apply IH; intro r; unfold put; destruct (Nat.eqb dst r); [|apply R].
 destruct op; cbn [bits]; now rewrite ?R, ?L.
Qed.
Lemma run_app load a b r : run load (a++b) r = run load b (run load a r).
Proof. revert r; induction a as [|[d op] a IH]; intro r; cbn [run app]; auto. Qed.

(* The core instruction each vector-kernel instruction is. Its bytes are the
   core encoder's. *)
Definition core_vreg (a b : nat) (op : Instr.vbin) (dst : nat) : Instr.instr :=
  Instr.VBIN op dst 0 false a (Instr.VReg b).
Definition core_mem (base : nat) (disp : Z) : option Instr.addr :=
  option_map (fun g => Instr.Mem g None (Encode.disp_for 64 g disp)) (State.gpr_of_num (Z.of_nat base)).
Definition to_core (i : instruction) : option Instr.instr :=
  let '(dst, op) := i in
  match op with
  | Copy src => Some (Instr.VMOV true dst 0 false (Instr.VReg src))
  | Load base disp => option_map (fun a => Instr.VMOV false dst 0 false (Instr.VMem a)) (core_mem base disp)
  | Xor a b => Some (core_vreg a b Instr.VPXORQ dst)
  | Add a b => Some (core_vreg a b Instr.VPADDQ dst)
  | Sub a b => Some (core_vreg a b Instr.VPSUBQ dst)
  | Mul a b => Some (core_vreg a b Instr.VPMULLQ dst)
  | And a b => Some (core_vreg a b Instr.VPANDQ dst)
  | Shl a n => Some (Instr.VSHIFT true dst a (Z.of_nat n))
  | Shr a n => Some (Instr.VSHIFT false dst a (Z.of_nat n))
  | Madd high a b => Some (core_vreg a b (if high then Instr.VPMADD52HUQ else Instr.VPMADD52LUQ) dst)
  | MaddMem high a base disp =>
      option_map (fun m => Instr.VBIN (if high then Instr.VPMADD52HUQ else Instr.VPMADD52LUQ) dst 0 false a (Instr.VMem m))
                 (core_mem base disp)
  end.
Definition encode (i : instruction) : list Z :=
  match to_core i with Some c => Encode.encode c | None => [] end.
