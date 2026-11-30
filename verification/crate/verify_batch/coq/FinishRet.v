From Coq Require Import List ZArith Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds sym.cursors.LinkedCalls sym.cursors.LinkedRun
 sym.cursors.ScalarBytes sym.cursors.ScalarWords sym.cursors.MappedFetch sym.cursors.InstructionRoute sym.regions.ByteMemory sym.regions.MemoryGeometry.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar BatchDecode KeySquare.
From Ed25519Simd.Decode Require DecoderKernel.
From Ed25519Simd.VerifyBatch Require DecoderFinish DecoderProduct.
Import ListNotations. Local Open Scope Z_scope.

Definition path : list line := ltac:(InstructionRoute.decoded_lines text 1431%nat 2%nat).
Lemma code:linked text path. Proof. exact (proj1 (InstructionRoute.read_lines_linked text 2 1431 path eq_refl)). Qed.
Definition execute bias:=segment (base bias) text 2.
Theorem checked sig pol bias e p : LoadedImage.environment pol bias e ->
 ip p=base bias+1431 -> accounted e (writable e) p -> well_formed(machine p) -> regs(machine p) 4%nat=link_slot pol e ->
 read_word (mem(machine p)) (link_slot pol e)=base bias+DecoderFinish.return_offset sig ->
 exists q,execute bias p=Some q /\ ip q=base bias+DecoderFinish.return_offset sig /\ accounted e (writable e) q /\
 well_formed(machine q) /\ regs(machine q) 4%nat=link_slot pol e+8 /\ regs(machine q) 0%nat=regs(machine p) 10%nat mod 2^32 /\
 (forall r,r<>0%nat -> r<>4%nat -> regs(machine q) r=regs(machine p) r) /\
 mem(machine q)=mem(machine p) /\ vectors(machine q)=vectors(machine p) /\ log q=log p.
Proof.
 intros Site PC Acc W SP Link;pose proof Site as [P I];set (s:=machine p) in *;set (o:=base bias) in *;set (a:=link_slot pol e) in *.
 set (dest:=o+DecoderFinish.return_offset sig) in *;pose proof(depth pol e) as Depth;fold a in Depth;destruct(Return.stack_ok _ P) as [[L H] _].
 assert (Fit:word64 dest) by (unfold dest;apply (DecoderProduct.address_fits pol bias e I DecoderKernel.Carry);destruct sig;change (0<=222<2984) || change (0<=190<2984);lia).
 set (v:=set s 0 (regs s 10%nat mod 2^32));set (out:=LinkedCalls.returning v).
 assert (R:run 2 (ScalarBytes.fetch o text) (State (Running 1431) s (LinkedRun.carry p))=
  Some(State (Returned dest) out (LinkedRun.carry p),[])).
 { apply (InstructionRoute.checked _ _ _ code);cbn [path follow step loc cf cpu_state option_map app].
   change (Some(State (Returned (word(read_word (mem s) (word(regs s 4%nat))))) out (LinkedRun.carry p),@nil WriteTrace.store)=Some(State (Returned dest) out (LinkedRun.carry p),[])).
   rewrite SP,(word_fits a ltac:(unfold word64;lia)),Link,word_fits by exact Fit;reflexivity. }
 destruct (CursorSegment.advance o text 2 (LoadedImage.symbol_available I (decode_in pol)) Acc PC R (Forall_nil _)) as [Next Paid].
 eexists;split;[exact Next|split;[reflexivity|split;[exact Paid|split;[exact (segment_wf _ _ _ p _ W Next)|]]]].
 split;[change (word(regs s 4%nat+8)=a+8);rewrite SP;apply word_fits;unfold word64;lia|split;[reflexivity|split]].
 - intros r Z F;change (put (put (regs s) 0 (regs s 10%nat mod 2^32)) 4 (word(regs s 4%nat+8)) r=regs s r);unfold put.
   rewrite (proj2(Nat.eqb_neq 4 r) ltac:(lia)),(proj2(Nat.eqb_neq 0 r) ltac:(lia));reflexivity.
 - split;[reflexivity|split;[reflexivity|apply app_nil_r]].
Qed.
