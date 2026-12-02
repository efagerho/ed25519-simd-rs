(* A straight-line program on the core machine, stepped with [stepping].
   The bytes come from the encoder and each instruction is recovered from
   them by the decoder; no offset, length or route is written by hand. *)
From Coq Require Import ZArith List Lia.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics RoundTrip Policy Program.
Import ListNotations.
Local Open Scope Z_scope.

Definition program : list instr :=
  [MOVri32 RAX 1; LEA RCX (Mem RAX (Some (RAX, S2)) (Disp8 4)); RET].
Definition text : list Z := flat_map encode program.

(* The decoder recovers the program, with its offsets and lengths. *)
Example disassembly :
  listing 3 0 text =
  [(0, 5, MOVri32 RAX 1); (5, 5, LEA RCX (Mem RAX (Some (RAX, S2)) (Disp8 4))); (10, 1, RET)]%nat.
Proof. vm_compute. reflexivity. Qed.

(* Three steps return to the address on the stack with RCX = 1 + 2*1 + 4,
   for any state that has the program loaded. *)
Theorem runs s a :
  loaded s a text -> rip s = a -> 0 <= a -> a + 11 <= 2^64 ->
  exists t, run open 3 s = Some t /\ reg t RCX = 7 /\ rip t = w64 (load 8 s (reg s RSP)).
Proof.
  intros L P Lo Hi.
  assert (P0 : rip s = a + Z.of_nat 0) by (rewrite P; cbn; lia).
  cbn [run]. stepping L P0. cbn [exec].
  set (s1 := with_pc (set_reg s RAX (trunc 32 1)) (rip s + Z.of_nat 5)).
  assert (L1 : loaded s1 a text) by exact L.
  assert (P1 : rip s1 = a + Z.of_nat 5).
  { unfold s1, rip at 1. cbn [pc with_pc]. rewrite P, w64_small by (cbn; lia). cbn. lia. }
  assert (A1 : reg s1 RAX = 1) by reflexivity.
  stepping L1 P1. cbn [exec tuple ea disp_value scale_factor]. rewrite A1.
  set (s2 := with_pc (set_reg s1 RCX (w64 (1 + 1 * 2 + 4 * 1))) (rip s1 + Z.of_nat 5)).
  assert (L2 : loaded s2 a text) by exact L.
  assert (P2 : rip s2 = a + Z.of_nat 10).
  { unfold s2, rip at 1. cbn [pc with_pc]. rewrite P1, w64_small by (cbn; lia). cbn. lia. }
  assert (C2 : reg s2 RCX = 7) by reflexivity.
  stepping L2 P2. cbn [exec].
  eexists. split; [reflexivity|]. split; [exact C2|reflexivity].
Qed.
