From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.ByteMemory.
From Machine.core.theory Require Import Basics Memory.
From Machine Require Import sym.cursors.Related sym.cursors.StateView sym.regions.RegionABI.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.LadderStep Require Import LinkedBytes Callees Audit.
From Ed25519Simd.LadderStep Require History.
Local Open Scope Z_scope.

Theorem assembled_ladder_step_correct : ladder_contract.
Proof.
 intros slide sc pad full s pt cache Place Code PC SP Flag Bound Odd Base Even.
 set (p:=initial (slide+wrapper_pc) (StateView.cpu s) (State.cf s)).
 assert (Images:LeafHistory.images slide (mem(machine p))).
 { split;[apply (Code _ _ (or_introl eq_refl))|split].
   - rewrite double_binding;apply (Code _ _ (or_intror(or_introl eq_refl))).
   - rewrite add_binding;apply (Code _ _ (or_intror(or_intror(or_introl eq_refl)))). }
 destruct (History.checked slide sc pad pt cache full p eq_refl Images Place (StateView.words s)
    SP eq_refl eq_refl Flag Bound Odd Base Even) as [q H].
 destruct (History.core_return _ _ _ _ _ _ _ H (State.kmasks s) s PC (StateView.represents s))
   as (n & t & Run & End & Match).
 pose proof (History.words _ _ _ _ _ _ _ H) as WF.
 pose proof (rd_mem _ _ _ _ WF Match) as Bytes.
 assert (Words:forall i,RegionABI.words t pt i=buffer_words(mem(machine q))pt i)
    by apply (RegionABI.words_eq _ _ Bytes).
 assert (Point:forall j,(j<8)%nat -> point_values (RegionABI.words t pt) j=point_values (buffer_words(mem(machine q))pt) j).
 { intros j J;apply point_values_ext;[intros;apply Words|exact J]. }
 exists n,t;split;[exact Run|split].
 - split.
   + rewrite End,(History.back _ _ _ _ _ _ _ H).
     change (Bits.w64(read_word (State.byte s) (State.reg s State.RSP))=State.load 8 s (State.reg s State.RSP)).
     rewrite <-(rd_word _ _ _ _ (StateView.words s) (StateView.represents s));apply w64_small,load8_range.
   + split.
     * rewrite (rd_reg _ _ _ _ WF Match);change (LinkedCalls.regs(machine q) 4%nat=Bits.w64(State.reg s State.RSP+8)).
       rewrite (History.stack _ _ _ _ _ _ _ H);apply eq_sym,w64_small.
       pose proof (stack_fits _ _ _ _ _ Place) as [Lo Limit];pose proof (reg_range s State.RSP);change (0<=State.reg s State.RSP+8<2^64);lia.
     * intros g Saved;change (In (ScalarBytes.gn g) SysV.sysv_saved) in Saved;rewrite (rd_reg _ _ _ _ WF Match g),(History.saved _ _ _ _ _ _ _ H _ Saved).
       apply RegionABI.reg_at.
 - split;[|split;[|split]].
   + intros c j C J i I;unfold cell;rewrite Words;exact (History.bound _ _ _ _ _ _ _ H c j C J i I).
   + intros j J;rewrite Point by exact J;exact (History.coordinates _ _ _ _ _ _ _ H j J).
   + intros F i j I J;unfold cell;rewrite Words;exact (History.omitted _ _ _ _ _ _ _ H F i j I J).
   + intros j P O B E J Input CO CB CE;change (Representation.represents_point full (point_values (RegionABI.words t pt) j) (Representation.ladder_sum P O B E)).
     rewrite Point by exact J;exact (History.value _ _ _ _ _ _ _ H j P O B E J Input CO CB CE).
Qed.
