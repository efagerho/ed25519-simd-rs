From Machine.core Require Bits.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.LinkedCalls sym.cursors.WordSemantics sym.regions.WordBounds
 sym.cursors.StoreInstructions sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.cursors.InstructionRoute
 sym.regions.ByteMemory sym.regions.FlatMemory core.theory.WriteTrace sym.regions.MemoryGeometry.
From Machine Require sym.assembly.VectorMoves sym.cursors.PreservedRegister.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.SignatureScalar Require ObjectBytes OrderBytes Program Audit Object.
From Machine Require sym.assembly.VectorMoves sym.assembly.IndexedLoad sym.assembly.QwordRegister.
Import ListNotations. Local Open Scope Z_scope.

Definition common := CommonBytes.address.
Definition scalar := SignatureScalar.ObjectBytes.address.
Definition saves : list line := ltac:(InstructionRoute.decoded_lines CommonBytes.symbol_bytes 0%nat 5%nat).
Definition assign : list line := ltac:(InstructionRoute.decoded_lines CommonBytes.symbol_bytes 9%nat 5%nat).
Definition pointers : list line := ltac:(InstructionRoute.decoded_lines CommonBytes.symbol_bytes 25%nat 4%nat).
Definition dispatch : list line :=
 ltac:(InstructionRoute.decoded_call constr:(CommonBytes.symbol_bytes) 50%nat 3%nat constr:(scalar-(common+65))).
Lemma saves_linked : linked CommonBytes.symbol_bytes saves.
Proof. InstructionRoute.certify_linked. Qed.
Lemma assign_linked : linked CommonBytes.symbol_bytes assign.
Proof. InstructionRoute.certify_linked. Qed.
Lemma pointers_linked : linked CommonBytes.symbol_bytes pointers.
Proof. InstructionRoute.certify_linked. Qed.
Lemma dispatch_linked : linked CommonBytes.symbol_bytes dispatch.
Proof. InstructionRoute.certify_linked. Qed.
Definition stack_range top below x := top-below<=x<top.
Definition at_pc ip := State (Running ip).
Definition words_fit top := 128<=top<2^64.

Local Ltac simplify_cpu :=
 cbn [at_pc loc cpu_state cf caller_stores step regs vectors mem with_zf set set_regs with_words Instructions.put
      push push_words apply_stack caller_step next_pc encoding stack_step result_regs result_mem
      target_ip store_word fst snd Nat.eqb effective qword_op vector_dest vector_load option_map].
Local Ltac normalize := repeat match goal with |-context[word ?x]=>rewrite (word_fits x ltac:(unfold word64, words_fit in *;lia)) end.


Definition common_post slide top s t :=
 loc t=Running (scalar-common) /\ regs (cpu_state t) 4%nat=top-112 /\
 regs (cpu_state t) 6%nat=top-104 /\ regs (cpu_state t) 7%nat=word(regs s 7%nat+512) /\
 read_word (mem (cpu_state t)) (top-112)=word(slide+common+65) /\
 regs(cpu_state t) 3%nat=regs s 7%nat /\ regs(cpu_state t) 15%nat=regs s 6%nat /\ regs(cpu_state t) 13%nat=regs s 1%nat /\ regs(cpu_state t) 12%nat=regs s 2%nat.

Definition common_fetch slide := ScalarBytes.fetch (slide+common) CommonBytes.symbol_bytes.

Definition spilled_output top (s:cpu) m :=
 read_word m (top-24)=word(regs s 13%nat) /\ read_word m (top-32)=word(regs s 14%nat) /\
 read_word m (top-16)=word(regs s 12%nat) /\ read_word m (top-40)=word(regs s 15%nat) /\ read_word m (top-8)=word(regs s 3%nat).

Lemma saved slide s carry top : regs s 4%nat=top -> words_fit top ->
 exists u ws, MappedFetch.run 5 (common_fetch slide) (at_pc 0 s carry)=Some(at_pc 9 u carry,ws) /\
 regs u 4%nat=top-40 /\ regs u 7%nat=regs s 7%nat /\ regs u 6%nat=regs s 6%nat /\
 confined (stack_range top 40) ws /\ spilled_output top s (mem u).
Proof.
 intros SP Fit;do 2 eexists;split;[apply (checked _ _ _ saves_linked);reflexivity|].
 simplify_cpu;rewrite SP;normalize.
 split;[lia|]. split;[reflexivity|]. split;[reflexivity|].
 split.
 - cbn [app]. repeat apply Forall_cons;try apply Forall_nil.
   all: intros x X;unfold stack_range,touches in *;cbn [qword address size] in X;lia.
 - unfold spilled_output;repeat split;apply read_word_encoded;intros k Bounds;unfold store_word;
     repeat rewrite write_outside by lia;
     match goal with |-write_bytes _ ?a _ _ (?b+k)=_=>replace (b+k) with (a+k) by ring end;
     rewrite write_at by lia;reflexivity.
Qed.

Lemma assigned slide s carry top : regs s 4%nat=top-40 -> words_fit top ->
 exists u c,MappedFetch.run 5 (common_fetch slide) (at_pc 9 s carry)=Some(at_pc 25 u c,[]) /\
 regs u 4%nat=top-104 /\ regs u 3%nat=regs s 7%nat /\ regs u 6%nat=regs s 6%nat /\ mem u=mem s /\ regs u 15%nat=regs s 6%nat /\ regs u 13%nat=regs s 1%nat /\ regs u 12%nat=regs s 2%nat.
Proof.
 intros SP Fit;do 2 eexists;split;[apply (checked _ _ _ assign_linked);reflexivity|].
 simplify_cpu;rewrite SP;normalize;repeat split;lia.
Qed.

Definition signed_pointer s j := word (32+read_word (mem s) (effective s (Address 6 None 64)+8*Z.of_nat j)).
Lemma stored slide s c top : regs s 4%nat=top-104 -> words_fit top ->
 exists u ws,MappedFetch.run 4 (common_fetch slide) (at_pc 25 s c)=Some(at_pc 50 u c,ws) /\
 regs u 4%nat=top-104 /\ regs u 3%nat=regs s 3%nat /\
 (forall j,(j<8)%nat -> read_word (mem u) (top-104+8*Z.of_nat j)=signed_pointer s j) /\
 confined (fun x=>top-104<=x<top-40) ws /\ regs u 15%nat=regs s 15%nat.
Proof.
 intros SP Fit;do 2 eexists;split;[apply (checked _ _ _ pointers_linked);reflexivity|].
 simplify_cpu;rewrite SP, Z.add_0_r;normalize.
 split;[reflexivity|]. split;[reflexivity|]. split.
 - intros j J. etransitivity;[apply write_read_vector;[exact J|unfold Bits.vpaddq;apply low64_word]|].
   unfold signed_pointer,effective,vector_load,Bits.vpaddq,Bits.low64,word;cbn [regs Instructions.put Nat.eqb].
   rewrite Z.land_ones,!Z.add_0_r by lia;reflexivity.
 - split;[|reflexivity]. constructor;[|constructor]. intros x X;change (top-104<=x<top-104+64) in X;unfold stack_range;lia.
Qed.

Lemma dispatched slide s c top : regs s 4%nat=top-104 -> words_fit top -> word64(slide+scalar) ->
 exists t ws,MappedFetch.run 3 (common_fetch slide) (at_pc 50 s c)=Some(t,ws) /\
 loc t=Running (scalar-common) /\ regs (cpu_state t) 4%nat=top-112 /\
 regs (cpu_state t) 6%nat=top-104 /\ regs (cpu_state t) 7%nat=word(regs s 3%nat+512) /\
 read_word (mem (cpu_state t)) (top-112)=word(slide+common+65) /\
 (forall j,read_word (mem (cpu_state t)) (top-104+8*Z.of_nat j)=read_word (mem s) (top-104+8*Z.of_nat j)) /\
 confined (fun x=>top-112<=x<top-104) ws /\ regs(cpu_state t) 3%nat=regs s 3%nat /\ regs(cpu_state t) 15%nat=regs s 15%nat.
Proof.
 intros SP Fit PC;do 2 eexists;split;[apply (checked _ _ _ dispatch_linked);reflexivity|].
 simplify_cpu;rewrite SP,!Z.add_0_r;normalize.
 split;[f_equal;replace (slide+common+(60+Z.of_nat 5+(scalar-(common+65)))) with (slide+scalar) by ring;
    rewrite ?(word_fits _ PC);ring|].
 replace (top-104-8) with (top-112) by ring.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split.
 - change (read_word (store_word (mem s) (top-112) (slide+common+65)) (top-112) = word(slide+common+65)).
   apply read_word_encoded;intros k K;apply write_at,K.
 - split;[intro j;apply read_other_word;unfold disjoint;lia|].
   split;[|split;reflexivity]. constructor;[|constructor];intros x X;change (top-112<=x<top-112+8) in X;unfold stack_range;lia.
Qed.

Definition ptr_row s j := regs s 6%nat+64+8*Z.of_nat j.
Lemma common_dispatch slide s carry top :
 regs s 4%nat=top -> words_fit top -> word64 (slide+scalar) ->
 fits64 (regs s 6%nat) 128 -> disjoint (top-40) 40 (regs s 6%nat+64) 64 ->
 exists t ws, MappedFetch.run 17 (common_fetch slide) (at_pc 0 s carry)=Some(t,ws) /\
 common_post slide top s t /\ confined (stack_range top 112) ws /\
 spilled_output top s (mem(cpu_state t)) /\ forall j,(j<8)%nat -> read_word (mem (cpu_state t)) (top-104+8*Z.of_nat j)=
 word(32+read_word (mem s) (ptr_row s j)).
Proof.
 intros SP Fit PC Table Separate.
 destruct (saved slide s carry top SP Fit) as [v [head [S [VSP [DI [SI [H Slots]]]]]]].
 destruct (assigned slide v carry top VSP Fit) as [a [ca [A [ASP [BX [RSI [Mem [Rows [Sel Id]]]]]]]]].
 destruct (stored slide a ca top ASP Fit) as [b [stores [B [BSP [RBX [Ptrs [W RowsB]]]]]]].
 destruct (dispatched slide b ca top BSP Fit PC) as [t [tail [T [IP [Top [R6 [R7 [Ret [Keep [Safe [Scratch RowsT]]]]]]]]]]].
 pose proof(run_append _ _ _ _ _ S _ _ _ A) as First.
 pose proof(run_append _ _ _ _ _ First _ _ _ B) as Second.
 pose proof(run_append _ _ _ _ _ Second _ _ _ T) as All.
 pose proof(PreservedRegister.run_keeps_at 1 _ CommonBytes.symbol_bytes ltac:(vm_compute;reflexivity) 5 0 _ _ _ _ ltac:(vm_compute;reflexivity) S) as FirstArg.
 pose proof(PreservedRegister.run_keeps_at 13 _ CommonBytes.symbol_bytes ltac:(vm_compute;reflexivity) 7 25 _ _ _ _ ltac:(vm_compute;reflexivity) (run_append _ _ _ _ _ B _ _ _ T)) as LastArg.
 change (regs v 1%nat=regs s 1%nat) in FirstArg;rewrite Sel,FirstArg in LastArg.
 pose proof(PreservedRegister.run_keeps_at 2 _ CommonBytes.symbol_bytes ltac:(vm_compute;reflexivity) 5 0 _ _ _ _ ltac:(vm_compute;reflexivity) S) as FirstId.
 pose proof(PreservedRegister.run_keeps_at 12 _ CommonBytes.symbol_bytes ltac:(vm_compute;reflexivity) 7 25 _ _ _ _ ltac:(vm_compute;reflexivity) (run_append _ _ _ _ _ B _ _ _ T)) as LastId.
 change (regs v 2%nat=regs s 2%nat) in FirstId;change (regs(cpu_state t) 12%nat=regs a 12%nat) in LastId;rewrite Id,FirstId in LastId.
 exists t,(((head++[])++stores)++tail);split;[exact All|].
 split;[unfold common_post;rewrite R7,Scratch,RBX,BX,DI,RowsT,RowsB,Rows,SI;repeat split;assumption || reflexivity|]. split.
 - rewrite app_nil_r;unfold confined;rewrite !Forall_app;repeat split.
   all: eapply Forall_impl;[|eassumption];intros w K x X;specialize (K x X);unfold stack_range in *;lia.
 - split.
   { destruct Slots as [Count [Output [Left [ScratchSlot BxSlot]]]]. pose proof (run_append _ _ _ _ _ B _ _ _ T) as Run.
     pose proof(steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ Run)) as M.
     cbn [at_pc cpu_state] in M.
     assert (Both:confined (fun x=>top-112<=x<top-40) (stores++tail)).
     { apply Forall_app;split;[eapply Forall_impl;[|exact W]|eapply Forall_impl;[|exact Safe]];
       intros w K x X;specialize(K x X);cbv beta in K|-*;lia. }
     repeat split;[rewrite <-Count|rewrite <-Output|rewrite <-Left|rewrite <-ScratchSlot|rewrite <-BxSlot];rewrite M;rewrite <-Mem.
     all: apply preserved_read with (outside:=fun x=>~(top-112<=x<top-40));
       [exact (WriteTrace.frame _ _ Both _)|intros k K;change (0<=k<8) in K;lia]. }
   intros j J;rewrite Keep,Ptrs by exact J.
   unfold signed_pointer,ptr_row;cbn [effective];rewrite Mem,RSI,SI,Z.add_0_r,(word_fits (regs s 6%nat+64)) by
     (destruct Table;unfold word64;lia).
   f_equal;f_equal.
   pose proof (steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ S)) as M.
   change (mem v=WriteTrace.replay (mem s) head) in M;rewrite M.
   apply preserved_read with (outside:=fun x=>~stack_range top 40 x).
   + exact (WriteTrace.frame _ _ H (mem s)).
   + intros k K;change (0<=k<8) in K;unfold stack_range,disjoint in *;lia.
Qed.
