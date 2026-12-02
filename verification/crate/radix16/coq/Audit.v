From Coq Require Import List ZArith Bool.
From Curve25519 Require Import SignedRadix16.
From Machine.core Require Bits State Instr Encode.
From Machine.core.theory Require Program SysV.
From Machine.core.theory Require Import ByteRanges.
From Machine Require sym.regions.Blocks sym.regions.RegionCore sym.regions.RegionAccess.
From Machine Require Import sym.regions.MemoryGeometry.
From Ed25519Simd.Scalar Require Import ScalarSpec.
From Ed25519Simd.Scalar Require Program.
From Ed25519Simd.Radix16 Require Import Program.
Import ListNotations. Local Open Scope Z_scope.

(* PUSH RDI, a rel32 CALL of the reducer, POP RDI, the packed tail and RET. *)
Definition wrapper pc target code :=
  let rel := target-(pc+6) in
  if Bits.fits_signed 32 rel then
    Some (Encode.encode (Instr.PUSH State.RDI) ++ Encode.encode (Instr.CALL rel) ++
          Encode.encode (Instr.POP State.RDI) ++ flat_map Encode.encode code ++ Encode.encode Instr.RET)
  else None.
Definition image pc target := wrapper pc target tail.
Definition size (bs : list Z) := Z.of_nat (length bs).

(* RSP points to an eight-byte return address. The saved RDI and the nested
   return address occupy the sixteen bytes immediately below it. *)
Record placement sp dst src pc n helper m : Prop := {
  stack_range : fits64 (sp - 16) 25;
  stack_alignment : sp mod 16 = 8;
  dst_range : fits64 dst 512;
  src_range : fits64 src 512;
  buffers_apart : disjoint dst 512 src 512;
  dst_stack : disjoint dst 512 (sp - 16) 24;
  src_stack : disjoint src 512 (sp - 16) 24;
  code_ranges : forall a len, In (a, len) [(pc, n); (helper, m)] ->
    fits64 a len /\ disjoint dst 512 a len /\ disjoint src 512 a len /\
    disjoint (sp - 16) 24 a len
}.

Definition signed_digits m dst lane :=
  map (fun k => signed_byte (m (dst + 64 * Z.of_nat lane + Z.of_nat k)))
      (seq 0 64).
Definition writable sp dst x := dst <= x < dst + 512 \/ sp - 16 <= x < sp.

(* Stores may touch only the output rows and the sixteen private stack bytes. *)
Definition store_policy c := RegionCore.buffers_policy
  (State.reg c State.RDI) (State.reg c State.RDI+512) (State.reg c State.RSP-16) (State.reg c State.RSP).
Lemma store_policy_spec c x :
  State.writable (store_policy c) x = true <-> writable (State.reg c State.RSP) (State.reg c State.RDI) x.
Proof. unfold store_policy,RegionCore.buffers_policy,writable;cbn [State.writable];rewrite orb_true_iff,!RegionCore.between_spec;tauto. Qed.

Definition permissions c pc bs target child :=
 RegionAccess.G.Permissions (RegionAccess.in_regions [(pc,size bs);(target,size child)])
  (RegionAccess.in_regions [(State.reg c State.RSI,512);(State.reg c State.RDI,320);(State.reg c State.RSP-16,24)]).

(* Both loaded symbols share the entry registers, memory and store policy.
   Each returned digit row decodes to the corresponding 512-bit input mod L. *)
Definition native pc bs target callee_bytes := forall slide c,
 let dst:=State.reg c State.RDI in let src:=State.reg c State.RSI in
 Machine.core.theory.Program.loaded c (slide+pc) bs ->
 Machine.core.theory.Program.loaded c (slide+target) callee_bytes ->
 State.rip c=Bits.w64(slide+pc) ->
 placement (State.reg c State.RSP) dst src (slide+pc) (size bs) (slide+target) (size callee_bytes) ->
 exists n t,RegionAccess.G.run (permissions c (slide+pc) bs (slide+target) callee_bytes) (store_policy c) n c=Some t /\ SysV.returns_to c t /\
 forall j,(j<8)%nat -> let ds:=signed_digits (State.byte t) dst j in
 Forall (fun d=> -8<=d<8) ds /\ number 16 ds=lane_input (RegionCore.words c src) j mod L.

Record digest_contract pc bs target callee_bytes : Prop := {
  wrapper_binding : image pc target = Some bs;
  reducer_binding : Blocks.image Ed25519Simd.Scalar.Program.scalar_program = callee_bytes;
  separate_code : disjoint pc (size bs) target (size callee_bytes);
  core_return : native pc bs target callee_bytes
}.
