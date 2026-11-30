(* The ladder calls stage_round with the same buffers on all 32 rounds.
   Only the pair index changes. *)
From Coq Require Import ZArith List Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Ed25519Simd.FullLadder Require Import Audit Operands.
Import ListNotations. Local Open Scope Z_scope.

Lemma stage_inputs slide s : placement slide s -> well_formed s ->
 (forall a n,In (a,n) (external_ranges s) -> fits64 a n) ->
 (forall r j k,(r=1%nat \/ r=8%nat) -> (j<8)%nat -> (k<64)%nat -> -8<=digits s r j k<8) ->
 valid_inputs (slide+LinkedBytes.stage_pc) (pad_of s) s.
Proof.
 intros Place Words Fits Digits;split;[exact Words|intros pair P].
 set(b:=base_of s);set(sp:=regs s 4%nat).
 assert (Bounds:sp-5032<=b-8 /\ b+3520<=sp).
 { unfold b,base_of,Program.staging,pad_of,sp;pose proof(Z.mod_pos_bound (regs s 4%nat) 64 ltac:(lia));lia. }
 pose proof (frame_range _ _ Place) as Frame;fold sp in Frame.
 assert (Input:forall a n,In (a,n) (external_ranges s) ->
   SA.source (entry_for (pad_of s) s pair) a n).
 { intros a n R;split;[apply Fits,R|change (disjoint b 3520 a n)].
   destruct (source_regions _ _ Place _ _ R) as [_ Away];fold sp in Away;unfold disjoint in *;lia. }
 constructor.
 - change (fits64 b 3520);unfold fits64 in *;lia.
 - apply (LadderStep.Audit.cache_aligned _ _ _ _ _ (Native.ladder_placement _ _ _ (child_layout _ _ Place))).
 - change (fits64 (slide+LinkedBytes.stage_pc) (Z.of_nat(length StageRound.ObjectBytes.symbol_bytes)) /\ disjoint b 3520 (slide+LinkedBytes.stage_pc) (Z.of_nat(length StageRound.ObjectBytes.symbol_bytes))).
   destruct (loaded_images _ _ Place _ _ (or_intror (or_introl eq_refl))) as [Fit [_ Away]].
   split;[exact Fit|fold sp in Away;unfold disjoint in *;lia].
 - change (fits64 (b-8) 8 /\ disjoint b 3520 (b-8) 8);unfold fits64,disjoint in *;lia.
 - change (b-8+8<2^64);unfold fits64 in *;lia.
 - apply Input;left;reflexivity.
 - intros j J;apply Input;apply in_or_app;right.
   apply in_map_iff;exists j;split;[reflexivity|apply in_seq;lia].
 - apply Input;right;now left.
 - intros r [->| ->];apply Input;[do 2 right|do 3 right];now left.
 - change (0<=Z.of_nat pair<32);lia.
 - intros r j p R J Parity;replace p with (Z.of_nat (Z.to_nat p)) by lia.
   rewrite stage_digit by exact R;apply Digits;try assumption;lia.
Qed.
