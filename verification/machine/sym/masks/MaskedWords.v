From Machine.core Require Bits.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.assembly.ProgramLayout sym.packing.Packed sym.masks.MaskTrace
  sym.cursors.LinkedCalls sym.regions.ByteMemory sym.cursors.WordSemantics.
From Machine.core Require State Instr Encode.
Import ListNotations. Local Open Scope Z_scope.

(* One lane of a register-only EVEX.512 qword block, with RIP-relative
   broadcast loads. Predicates above lane seven are cleared by comparisons.
   KMOVW later reads sixteen predicate bits, including those high bits. *)
Inductive operand := Reg (r:nat) | Rip (address:Z).
Inductive comparison := EqualQ | BelowU | AtLeastU.
Definition holds pred a b := match pred with
 | EqualQ=>a=?b | BelowU=>a<?b | AtLeastU=>b<=?a end.

Inductive op :=
 | Compare (pred:comparison) (dst gate a:nat) (b:operand)
 | Union (dst a b:nat) | Xor (dst a b:nat)
 | MoveImm (wide:bool) (x:Z) | Splat (dst:nat)
 | Add (dst gate a b:nat) | Blend (dst gate a b:nat).

(* Each operation is one core instruction; its bytes are the core encoder's.
   A RIP-relative operand is encoded as a displacement from the end of the
   instruction. *)
Definition cmp_instr pred dst gate a (src:Instr.vsrc) := match pred with
 | EqualQ=>Instr.VPCMPEQQ dst gate a src
 | BelowU=>Instr.VPCMPUQ dst gate a src 1 | AtLeastU=>Instr.VPCMPUQ dst gate a src 5 end.
Definition cmp_bytes pred dst gate a b disp :=
 Encode.encode (cmp_instr pred dst gate a
   (match b with Reg r=>Instr.VReg r | Rip _=>Instr.VBcst (Instr.RipRel disp) end)).
Definition relative pc target (emit:Z->list Z) := target-(pc+Z.of_nat(length(emit 0))).
Definition encode pc i := match i with
 | Compare pred dst gate a b =>
   let emit:=cmp_bytes pred dst gate a b in
   emit (match b with Reg _=>0 | Rip t=>relative pc t emit end)
 | Union d a b=>Encode.encode (Instr.KBIN Instr.KOR d a b)
 | Xor d a b=>Encode.encode (Instr.VBIN Instr.VPXORQ d 0 false a (Instr.VReg b))
 | MoveImm wide x=>Packed.encode (Imm wide x)
 | Splat d=>Packed.encode (Broadcast false d)
 | Add d k a b=>Encode.encode (Instr.VBIN Instr.VPADDQ d k false a (Instr.VReg b))
 | Blend d k a b=>Encode.encode (Instr.VPBLENDMQ d k a b)
 end.
Definition valid pc op :=
 let vr r:=(r<?32)%nat in let kr k:=(k<?8)%nat in match op with
 | Compare l d k a b=>kr d && kr k && vr a &&
   match b with Reg r=>vr r | Rip t=>signed 32 (relative pc t (cmp_bytes l d k a b)) end
 | Union d a b=>kr d && kr a && kr b
 | Xor d a b=>vr d && vr a && vr b
 | Add d k a b | Blend d k a b=>vr d && kr k && vr a && vr b
 | MoveImm w x=>Packed.valid 0 (Imm w x)
 | Splat d=>vr d end.
(* The absolute operand used by step is exactly the target obtained by
   sign-extending bytes 6..9 and adding the end of this linked instruction. *)
Definition assemble := Encode.assemble_at valid encode.

Record lane := Lane { zmm:nat->Z; mask:nat->bool; rax:Z }.
Definition step_for_bit (low word_bit:bool) (read:Z->Z) s i :=
 let v:=zmm s in let k:=mask s in let enabled n:=(Nat.eqb n 0 || k n)%bool in
 let setv r x:=Lane (Packed.update v r x) k (rax s) in
 let setk r x:=Lane v (Packed.update k r x) (rax s) in
 match i with
 | Compare pred d g a b =>
   let y:=match b with Reg r=>v r | Rip t=>read t end in
   setk d (low && enabled g && (holds pred (v a) y))%bool
 | Union d a b=>setk d (word_bit && (k a || k b))%bool
 | Xor d a b=>setv d (Z.lxor (v a) (v b))
 | MoveImm _ x=>Lane v k x
 | Splat d=>setv d (rax s)
 | Add d g a b=>setv d (if enabled g then Bits.vpaddq (v a) (v b) else v d)
 | Blend d g a b=>setv d (if enabled g then v b else v a)
 end.
(* Qword vector operations select eight lanes. KORW computes a 16-bit
   result and clears the rest of its 64-bit opmask destination. *)
Definition step (j:nat) := step_for_bit (j<?8)%nat (j<?16)%nat.

Definition execute ops slide (s:cpu) (incoming:nat->nat->bool) j :=
 fold_left (step j (fun t=>read_word (mem s) (word (slide+t)))) ops
           (Lane (vectors s j) (incoming j) (regs s 0%nat)).
