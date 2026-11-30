From Coq Require Import List ZArith Bool Lia.
From Machine Require sym.cursors.CursorSegment.
From Machine Require Import sym.assembly.Instructions sym.cursors.LinkedCalls sym.cursors.WordSemantics
 sym.regions.WordBounds sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.cursors.InstructionRoute
 sym.regions.ByteMemory core.theory.WriteTrace.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require Import PrepareNative.
Import ListNotations. Local Open Scope Z_scope.

Definition common_reject : list line := ltac:(InstructionRoute.decoded_path CommonBytes.symbol_bytes ([(65,2);(260,7)]%nat)).
Definition decoded_reject : list line := ltac:(InstructionRoute.decoded_lines CommonBytes.symbol_bytes 258%nat 8%nat).

Lemma common_bytes : linked CommonBytes.symbol_bytes common_reject.
Proof. InstructionRoute.certify_linked. Qed.

Definition returned top (s:cpu) last :=
 loc last=Returned (word (read_word (mem s) top)) /\ regs (cpu_state last) 4%nat=top+8 /\
 regs (cpu_state last) 0%nat=regs s 0%nat /\ mem (cpu_state last)=mem s.

Local Ltac unwind image route sp zero :=
 lazymatch goal with |-exists t,_=>eexists end;split;
 [apply (checked _ _ _ image);cbn [at_pc route follow step loc cpu_state cf option_map eval_condition flag with_zf];
  rewrite zero;reflexivity|];
 unfold returned;cbn [at_pc route follow step loc cpu_state cf option_map eval_condition flag with_zf];
 rewrite ?zero;cbn [loc cpu_state step pop caller_step stack_step result_regs result_mem target_ip
             set set_regs with_words apply_stack regs with_zf flag mem advance_rsp stack_top put Nat.eqb];rewrite sp;
 unfold stack_top,advance_rsp,put;cbn [Nat.eqb];rewrite ?sp;
 repeat match goal with |-context[word ?a]=>rewrite (word_fits a ltac:(unfold word64 in *;lia)) end;
 repeat split;try reflexivity;try (repeat f_equal;ring);try lia.

Lemma common_returns slide s c top : 112<=top -> top+8<2^64 ->
 regs s 4%nat=top-104 -> regs s 0%nat mod 2^32=0 ->
 exists last,run 9 (ScalarBytes.fetch (slide+common) CommonBytes.symbol_bytes) (at_pc 65 s c)=Some(last,[]) /\
 returned top s last /\ regs (cpu_state last) 13%nat=read_word (mem s) (top-24) /\
 regs (cpu_state last) 14%nat=read_word (mem s) (top-32) /\
 regs (cpu_state last) 12%nat=read_word (mem s) (top-16) /\
 regs(cpu_state last) 15%nat=read_word(mem s)(top-40) /\ regs(cpu_state last) 3%nat=read_word(mem s)(top-8).
Proof. intros L H SP Zero. unwind common_bytes common_reject SP Zero;f_equal;ring. Qed.

Lemma decoded_returns slide s c top : 112<=top -> top+8<2^64 ->
 regs s 4%nat=top-104 ->
 exists last,run 8 (ScalarBytes.fetch (slide+common) CommonBytes.symbol_bytes) (at_pc 258 s c)=Some(last,[]) /\
 loc last=Returned(word(read_word (mem s) top)) /\ regs(cpu_state last) 4%nat=top+8 /\
 regs(cpu_state last) 0%nat=0 /\ mem(cpu_state last)=mem s /\
 regs(cpu_state last) 13%nat=read_word (mem s) (top-24) /\ regs(cpu_state last) 14%nat=read_word (mem s) (top-32) /\
 regs(cpu_state last) 12%nat=read_word (mem s) (top-16) /\
 regs(cpu_state last) 15%nat=read_word(mem s)(top-40) /\ regs(cpu_state last) 3%nat=read_word(mem s)(top-8).
Proof.
 intros L H SP;assert (Code:linked CommonBytes.symbol_bytes decoded_reject) by
    (repeat constructor;vm_compute;discriminate || reflexivity).
 eexists;split;[apply (checked _ _ _ Code);reflexivity|].
 cbn [decoded_reject common_reject skipn at_pc follow step loc cpu_state cf option_map
    with_zf set set_regs regs mem pop caller_step stack_step result_regs result_mem target_ip with_words apply_stack advance_rsp stack_top put Nat.eqb].
 unfold stack_top,advance_rsp,put;cbn [Nat.eqb];rewrite SP;
 repeat match goal with |-context[word ?a]=>rewrite (word_fits a ltac:(unfold word64 in *;lia)) end.
 repeat split;try reflexivity;try (repeat f_equal;ring);try lia.
 all: f_equal;ring.
Qed.


From Machine Require Import sym.cursors.LinkedRun sym.cursors.PreservedRegister sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Machine Require sym.cursors.ScalarRefinement.
From Ed25519Simd.VerifyBatch Require Import Policy Rows Image Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require UnwindAccess.
From Machine Require sym.cursors.CursorProgram.
From Machine.core.theory Require Access.

Definition unwind_length (decoded:bool):=if decoded then 8%nat else 9%nat.
Definition unwind_offset (decoded:bool):=if decoded then 258 else 65.
Definition return_value (decoded:bool) s:=if decoded then 0 else regs s 0%nat.
Definition unwind_at decoded bias :=
 segment (bias+PrepareNative.common) CommonBytes.symbol_bytes (unwind_length decoded).
From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition prepared_result entry e p q v := ip q=word(entry+offset Prepared) /\
 regs(machine q) 4%nat=Rows.frame e /\ regs(machine q) 0%nat=v /\
 mem(machine q)=mem(machine p) /\ log q=log p /\ Prologue.output_registers e (machine q) /\
 regs(machine q) 12%nat=BatchWindow.next_count e /\ regs(machine q) 5%nat=regs(machine p) 5%nat /\
 regs(machine q) 15%nat=Return.scratch e /\ BatchWindow.next_descriptor e (regs(machine q) 3%nat).

Definition guarded pol bias e p q := forall ks c,CursorProgram.at_cursor e (writable e) p ks c -> exists n u,
 Machine.core.Access.run (UnwindAccess.access pol bias e) (store_policy e) n c=Some u /\
 CursorProgram.at_cursor e (writable e) q ks u.

Theorem rejected_at decoded pol bias entry e p :
 LoadedImage.environment pol bias e -> ip p=bias+PrepareNative.common+unwind_offset decoded ->
 regs(machine p) 4%nat=common_top pol e-104 -> accounted e (writable e) p ->
 return_slots pol bias entry e (mem(machine p)) -> saved_outputs pol e (mem(machine p)) ->
 return_value decoded (machine p) mod 2^32=0 ->
 exists q,unwind_at decoded bias p=Some q /\ guarded pol bias e p q /\ prepared_result entry e p q (return_value decoded (machine p)).
Proof.
 intros Site IP SP Acc Root [Count [Out [Left [Scratch Future]]]] Zero;pose proof Site as [Place Image].
 destruct (stack_ok _ Place) as [[Low High] _].
 set (top:=common_top pol e) in *.
 assert (Limits:112<=top /\ top+8<2^64) by
   (unfold top,common_top,Rows.frame,sp in *;destruct pol;lia).
 assert (RunCase:exists last,run (unwind_length decoded) (ScalarBytes.fetch (bias+PrepareNative.common) CommonBytes.symbol_bytes)
   (at_pc (unwind_offset decoded) (machine p) (carry p))=Some(last,[]) /\
   loc last=Returned(word(read_word (mem(machine p)) top)) /\ regs(cpu_state last) 4%nat=top+8 /\
   regs(cpu_state last) 0%nat=return_value decoded (machine p) /\ mem(cpu_state last)=mem(machine p) /\
   regs(cpu_state last) 13%nat=read_word (mem(machine p)) (top-24) /\
   regs(cpu_state last) 14%nat=read_word (mem(machine p)) (top-32) /\ regs(cpu_state last) 12%nat=read_word (mem(machine p)) (top-16) /\
   regs(cpu_state last) 15%nat=read_word(mem(machine p))(top-40) /\ regs(cpu_state last) 3%nat=read_word(mem(machine p))(top-8)).
 { destruct decoded.
   - exact (decoded_returns _ _ _ _ (proj1 Limits) (proj2 Limits) SP).
   - destruct(common_returns bias (machine p) (carry p) top (proj1 Limits) (proj2 Limits) SP Zero)
       as [t [Run [[PC [Stack [AX M]]] Saved]]];exists t;exact (conj Run (conj PC (conj Stack (conj AX (conj M Saved))))). }
 destruct RunCase as [last [Run [Ret [Stack [Eax [Flat [C [O [R12 [R15 RBX]]]]]]]]]].
 destruct (CursorSegment.advance _ _ _ (LoadedImage.symbol_available Image (in_common _)) Acc IP Run (Forall_nil _)) as [Next Paid].
 set (q:=LinkedRun.finish (bias+PrepareNative.common) p (last,[])) in *.
 assert (PC:ip q=word (read_word (mem(machine p)) top)).
 { unfold q;cbn [LinkedRun.finish ip];unfold absolute;rewrite Ret;reflexivity. }
 assert (Log:log q=log p) by (unfold q;cbn [LinkedRun.finish log];apply app_nil_r).
 assert (Outputs:Prologue.output_registers e (machine q)) by
   (split;[exact (eq_trans C Count)|exact (eq_trans O Out)]).
 pose proof(PreservedRegister.run_keeps_at 5 _ CommonBytes.symbol_bytes ltac:(vm_compute;reflexivity) (unwind_length decoded) (unwind_offset decoded) _ _ _ _ ltac:(destruct decoded;vm_compute;reflexivity) Run) as BP.
 assert (ScratchReg:regs(machine q) 15%nat=Return.scratch e) by exact(eq_trans R15 Scratch).
 assert (Checked:forall ks c,CursorProgram.at_cursor e (writable e) p ks c -> exists u,
   Machine.core.Access.run (UnwindAccess.common_perm bias pol e) (store_policy e) (unwind_length decoded) c=Some u /\
   CursorProgram.at_cursor e (writable e) q ks u).
 { exact (CursorProgram.checked_counted _ _ _ _ _ _ _ _ _ _ _
     (UnwindAccess.common pol bias e Site decoded _ _ SP Zero)
     (LoadedImage.symbol_available Image (in_common pol)) IP Run (Forall_nil _)). }
 unfold unwind_at;rewrite Next;cbn [bind]. fold q. destruct pol.
 - exists q;split;[reflexivity|split].
   { intros ks c At;exists (unwind_length decoded);exact (Checked _ _ At). }
   unfold prepared_result;split;[|split].

   + unfold top,common_top in PC;rewrite Z.sub_0_r,Root,ScalarRefinement.word_idempotent in PC;exact PC.
   + change (regs(cpu_state last) 4%nat=Rows.frame e);rewrite Stack;unfold top,common_top;ring.
   + split;[exact Eax|split;[exact Flat|split;[exact Log|split;[exact Outputs|split;[exact(eq_trans R12 Left)|split;[exact BP|split;[exact ScratchReg|]]]]]]].
     change (BatchWindow.next_descriptor e (regs(cpu_state last) 3%nat));rewrite RBX;exact Future.
Qed.

End Iteration.
