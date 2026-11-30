From Coq Require Import List ZArith Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds sym.cursors.LinkedCalls
 sym.cursors.LinkedRun sym.cursors.ScalarBytes sym.cursors.ScalarWords sym.cursors.InstructionRoute sym.cursors.MappedFetch
 sym.regions.ByteMemory core.theory.WriteTrace.
From Ed25519Simd.KeyTable Require TableIdentity.
From Ed25519Simd.KeyTable Require Import CallLayout.
From Ed25519Simd.KeyTable Require NativeEntry.
Import ListNotations. Local Open Scope Z_scope.

Definition begin_digit : list line :=
 ltac:(InstructionRoute.decoded_lines constr:(CallLayout.text) 104%nat 1%nat).
Definition move : list line :=
 ltac:(InstructionRoute.decoded_lines constr:(CallLayout.text) 110%nat 2%nat).
Lemma image:linked CallLayout.text begin_digit /\ linked CallLayout.text move.
Proof. InstructionRoute.certify_linked. Qed.

Definition pos e d:=TableIdentity.first e+160*d.
Definition neg e d:=TableIdentity.first e-160*d.
Record pointers e digit s:Prop:=Pointers {
 stack:regs s 4%nat=KeyTable.Frame.staging(sp e);
 source:regs s 12%nat=CallLayout.point_ptr e;
 positive:regs s 13%nat=pos e digit;
 negative:regs s 14%nat=neg e digit;
 count:regs s 3%nat=8;
 multiple:regs s 15%nat=digit;
 frame_pointer:regs s 5%nat=(sp e)-8
}.

Definition start bias:=segment (CallLayout.base bias) CallLayout.text 3.
Definition advance bias:=segment (CallLayout.base bias) CallLayout.text 2.

Lemma shifted o s c a b : word64 a -> word64 b -> word64(a+160) -> word64(b-160) ->
 regs s 13%nat=a -> regs s 14%nat=b ->
 exists t f,run 2 (ScalarBytes.fetch o CallLayout.text) (State(Running 110) s c)=Some(State(Running 124) t f,[]) /\
 regs t=put (put (regs s) 13 (a+160)) 14 (b-160) /\ mem t=mem s /\ vectors t=vectors s.
Proof.
 intros A B AA BB P N;do 2 eexists;split;[apply (InstructionRoute.checked _ _ _ (proj2 image));reflexivity|].
 cbn [move follow loc cpu_state cf step option_map regs set with_zf set_regs put Nat.eqb];rewrite P,N.
 change (word 160) with 160;rewrite (word_fits _ A),(word_fits _ B),(word_fits _ AA),(word_fits _ BB);auto.
Qed.

Record positioned (root:cpu) bias e digit p q : Prop:=Positioned {
 address:ip q=CallLayout.base bias+124;
 writes:accounted root (writable e) q;
 words:well_formed(machine q);
 arguments:pointers e digit (machine q);
 flat:mem(machine q)=mem(machine p);
 vectors_after:vectors(machine q)=vectors(machine p);
 journal:log q=log p
}.
Theorem first (root:cpu) bias e entry callee p : CallLayout.environment root bias e ->
 NativeEntry.entered root (writable e) (CallLayout.base bias) (sp e) (point_ptr e) (table_ptr e) entry callee -> TableIdentity.filled root bias e callee p ->
 exists q,start bias p=Some q /\ positioned root bias e 1 p q.
Proof.
 intros [P I] Frame Identity;set (s:=machine p);set (o:=CallLayout.base bias).
 pose proof(NativeEntry.arguments _ _ _ _ _ _ _ _ Frame) as Args.
 pose proof(TableIdentity.registers _ _ _ _ _ Identity) as Static;fold s in Static.
 assert (R13:regs s 13%nat=TableIdentity.first e) by (rewrite Static by discriminate;exact (NativeEntry.positive _ _ _ _ Args)).
 assert (R14:regs s 14%nat=TableIdentity.first e) by (rewrite Static by discriminate;exact (NativeEntry.negative _ _ _ _ Args)).
 set (a:=TableIdentity.first e) in *;destruct(table_fit _ P) as [Lo Hi].
 assert (Bound:forall k,-160<=k<=160 -> word64(a+k)) by (unfold a,TableIdentity.first,word64;lia).
 assert (Fit:word64 a) by (specialize(Bound 0 ltac:(lia));now rewrite Z.add_0_r in Bound).
 set (b:=set s 15 1);assert (Begin:run 1 (ScalarBytes.fetch o CallLayout.text) (State(Running 104) s (LinkedRun.carry p))=
  Some(State(Running 110) b (LinkedRun.carry p),[])) by (apply (InstructionRoute.checked _ _ _ (proj1 image));reflexivity).
 destruct(shifted o b (LinkedRun.carry p) a a Fit Fit (Bound 160 ltac:(lia)) (Bound (-160) ltac:(lia)) R13 R14)
  as [t [c [Move [G [M V]]]]].
 pose proof(run_append _ _ _ _ _ Begin _ _ _ Move) as Run.
 pose proof(TableIdentity.writes _ _ _ _ _ Identity) as Acc.
 destruct (CursorSegment.checked (o:=o) (builder_available I) (fun _ H=>H)
   (conj Acc (TableIdentity.words _ _ _ _ _ Identity)) (TableIdentity.address _ _ _ _ _ Identity) Run (Forall_nil _)) as [Next [[Paid NextWords] _]].
 eexists;split;[exact Next|constructor].
 - reflexivity.
 - exact Paid.
 - exact NextWords.
 - change (pointers e 1 t);constructor;rewrite G;cbn [b set set_regs regs put Nat.eqb].
   + exact (TableIdentity.stack_base _ _ _ _ _ Identity).
   + rewrite Static by discriminate;exact (NativeEntry.source _ _ _ _ Args).
   + unfold pos;fold a;ring.
   + unfold neg;fold a;ring.
   + rewrite Static by discriminate;exact (NativeEntry.count _ _ _ _ Args).
   + reflexivity.
   + rewrite Static by discriminate;exact (NativeEntry.fp _ _ _ _ Args).
 - exact M.
 - exact V.
 - apply app_nil_r.
Qed.
