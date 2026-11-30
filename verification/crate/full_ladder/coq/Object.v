From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.ByteMemory.
From Machine.core Require Bits State.
From Machine.core.theory Require Basics Memory.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.regions.RegionABI sym.cursors.StateView.
From Ed25519Simd Require Import PointResults Wide51.
From Ed25519Simd.FullLadder Require Import LinkedBytes Audit.
From Ed25519Simd.FullLadder Require Call LoopReady StageLayout.
Local Open Scope Z_scope.

Theorem assembled_full_ladder_correct : full_ladder_contract.
Proof.
 intros slide c full B A e PC Images P Mode Ranges Digits Tables.
 pose (p:=initial (slide+entry_pc) e (State.cf c)).
 destruct (Call.returned slide p P (StageLayout.stage_inputs _ _ P (StateView.words c) Ranges Digits) Images eq_refl B A full Tables Mode)
   as (q & Body & _ & Back & SP & Saved & WF & Bound & Value & T).
 destruct (Body (State.kmasks c) c PC (StateView.represents c)) as (n & t & Run & IP & End).
 exists n,t;split;[exact Run|split].
 - unfold SysV.returns_to;split.
   + rewrite IP,Back;change (Bits.w64(read_word (State.byte c) (State.reg c State.RSP))=State.load 8 c (State.reg c State.RSP)).
     rewrite RegionABI.reads_any;apply Basics.w64_small,Memory.load8_range.
   + split.
     * rewrite (rd_reg _ _ _ _ WF End);change (regs(machine q) 4%nat=Bits.w64(State.reg c State.RSP+8)).
       rewrite SP;apply eq_sym,Basics.w64_small;pose proof (frame_range _ _ P) as Fit.
       change (0<=State.reg c State.RSP+8<2^64);change (0<=State.reg c State.RSP-5032 /\ State.reg c State.RSP-5032+5041<=2^64) in Fit;lia.
     * intros g Member;change (In (ScalarBytes.gn g) SysV.sysv_saved) in Member;rewrite (rd_reg _ _ _ _ WF End),(Saved _ Member);apply RegionABI.reg_at.
 - assert (Words:agrees_words 160 (RegionABI.words t (State.reg c State.RDI)) (LoopReady.point e q)).
   { intros i I;unfold RegionABI.words,buffer_words,LoopReady.point;rewrite RegionABI.reads_any.
     apply (rd_word _ _ _ _ WF End). }
   split;[exact (LoopReady.strict_kept _ _ Words Bound)|split].
   + intros j J;rewrite (point_values_ext _ _ _ Words J);exact (Value j J).
   + intros O i j I J;unfold cell;rewrite Words by lia;exact (T O i j I J).
Qed.
