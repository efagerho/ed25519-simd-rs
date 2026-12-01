From Ed25519Simd.KeyTable Require BuilderBlocks.
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.ScalarBytes sym.cursors.ScalarWords sym.cursors.InstructionRoute sym.cursors.MappedFetch.
From Ed25519Simd.routes Require Import AlignedRows.
From Machine Require Import sym.regions.ByteMemory sym.regions.MemoryGeometry core.theory.WriteTrace.
From Ed25519Simd.KeyTable Require Frame Image.
From Ed25519Simd.KeyTable Require TableProduct.
From Ed25519Simd.KeyTable Require Import CallLayout.
Import ListNotations. Local Open Scope Z_scope.

Definition branch : list line :=
 ltac:(InstructionRoute.decoded_lines constr:(CallLayout.text) 622%nat 2%nat).
Definition select : list line :=
 ltac:(InstructionRoute.decoded_lines constr:(CallLayout.text) 747%nat 2%nat).
Lemma image:linked CallLayout.text branch /\ linked CallLayout.text (route true 628 16 4 0 10) /\
 linked CallLayout.text (route true 707 5 4 640 5) /\ linked CallLayout.text select.
Proof. InstructionRoute.certify_linked. Qed.
Definition buffer a x:=a<=x<a+960.
Definition initialized a (s t:cpu):=forall i j,(i<15)%nat -> (j<8)%nat ->
 read_word (mem t) (a+64*Z.of_nat i+8*Z.of_nat j)=vectors s j (Image.reg_for i).

Lemma store_rows o a s c : regs s 4%nat=a -> a mod 64=0 -> fits64 a 960 -> well_formed s ->
 exists t ws,run 15 (ScalarBytes.fetch o CallLayout.text) (State(Running 628) s c)=Some(State(Running 747) t c,ws) /\
 regs t=regs s /\ vectors t=vectors s /\ confined (buffer a) ws /\ initialized a s t.
Proof.
 intros SP Al Fit [_ [W _]].
 destruct(AlignedRows.stores o _ 10 628 16 4 0 a s c (proj1(proj2 image)) ltac:(lia) ltac:(lia) Al
   ltac:(unfold fits64 in *;change (Z.of_nat 10) with 10;lia) ltac:(intros;apply W;assumption)) as [b [ws [A [G [V [F [Head Rows]]]]]]].
 destruct(AlignedRows.stores o _ 5 707 5 4 640 (a+640) b c (proj1(proj2(proj2 image))) ltac:(lia) ltac:(now rewrite G,SP)
   ltac:(replace (a+640) with (a+10*64) by ring;now rewrite Z.mod_add by lia)
   ltac:(unfold fits64 in *;change (Z.of_nat 5) with 5;lia) ltac:(intros;rewrite V;apply W;assumption)) as [t [tail [B [GB [VB [_ [Tail Last]]]]]]].
 change (AlignedRows.after true 628 16 4 0 10) with 707 in A;change (AlignedRows.after true 707 5 4 640 5) with 747 in B.
 exists t,(ws++tail);split;[exact (run_append _ _ _ _ _ A _ _ _ B)|].
 split;[now rewrite GB,G|split;[now rewrite VB,V|split]].
 - apply Forall_app;split;[eapply Forall_impl;[|exact Head]|eapply Forall_impl;[|exact Tail]];
   intros w Q x X;specialize(Q x X);unfold range,buffer in *;lia.
 - intros i j N J;unfold Image.reg_for;destruct(Nat.ltb_spec i 10) as [First|Later].
   + rewrite <- (Rows i j First J);apply preserved_read with (outside:=fun x=>~range (a+640) 5 x).
     * pose proof(steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ B)) as M;change (mem t=WriteTrace.replay (mem b) tail) in M;
       intros x X;rewrite M;apply (WriteTrace.frame _ _ Tail),X.
     * intros k K;change (0<=k<8) in K;unfold range;lia.
   + rewrite (proj2(Nat.ltb_lt i 15) N).
     replace (a+64*Z.of_nat i+8*Z.of_nat j) with (a+640+64*Z.of_nat(i-10)+8*Z.of_nat j) by lia.
     rewrite (Last (i-10)%nat j ltac:(lia) J),V;f_equal;lia.
Qed.
Definition digit bias:=segment (CallLayout.base bias) CallLayout.text 2.
Definition store bias:=segment (CallLayout.base bias) CallLayout.text 15.
Definition select_bulk bias:=segment (CallLayout.base bias) CallLayout.text 2.
Definition execute bias p:=bind (digit bias p) (fun d=>
 bind (if regs(machine d) 15%nat=?1 then store bias d else Some d) (select_bulk bias)).
Record post (root:cpu) bias e digit p q : Prop:=Post {
 address:ip q=CallLayout.base bias+756;
 writes:accounted root (writable e) q;
 words:well_formed(machine q);
 registers:regs(machine q)=regs(machine p);
 bank:vectors(machine q)=vectors(machine p);
 positive:digit=1 -> initialized (CallLayout.stage e) (machine p) (machine q);
 later:digit<>1 -> mem(machine q)=mem(machine p);
 outside:preserved (fun x=>~buffer (CallLayout.stage e) x) (mem(machine p)) (mem(machine q));
 guarded:forall ks,BuilderBlocks.checked root bias e p ks q ks
}.

Theorem checked (root:cpu) bias e n p : CallLayout.environment root bias e -> 1<=n<=8 ->
 ip p=CallLayout.base bias+622 -> accounted root (writable e) p -> well_formed(machine p) ->
 regs(machine p) 15%nat=n -> regs(machine p) 3%nat=8 -> regs(machine p) 4%nat=CallLayout.stage e ->
 exists q,execute bias p=Some q /\ post root bias e n p q.
Proof.
 intros [P I] N PC Acc W Digit Count SP;set (s:=machine p) in *;set (o:=CallLayout.base bias) in *;
 set (a:=CallLayout.stage e) in *;set (z:=n=?1);set (v:=with_zf s z);set (cf0:=Some(n<?1)).
 assert (Branch:run 2 (ScalarBytes.fetch o CallLayout.text) (State(Running 622) s (LinkedRun.carry p))=
    Some(State(Running(if z then 628 else 747)) v cf0,[])).
 { apply (InstructionRoute.checked _ _ _ (proj1 image));cbn [branch follow loc cpu_state cf step option_map eval_condition flag with_zf];
   rewrite Digit,(Z.mod_small n (2^32)) by lia;change (1 mod 2^32) with 1;fold z;destruct z;reflexivity. }
 pose proof (builder_available I) as Image.
 destruct (CursorSegment.checked (o:=o) Image (fun _ H=>H) (conj Acc W) PC Branch (Forall_nil _))
   as [Reached [[Paid DW] _]].
 set (d:=LinkedRun.finish o p (State(Running(if z then 628 else 747)) v cf0,[])) in *.
 assert (Stage:exists h,(if z then store bias d else Some d)=Some h /\ ip h=o+747 /\ accounted root (writable e) h /\
   well_formed(machine h) /\ regs(machine h)=regs s /\ vectors(machine h)=vectors s /\
   (z=true -> initialized a s (machine h)) /\ (z=false -> mem(machine h)=mem s) /\
   preserved (fun x=>~buffer a x) (mem s) (mem(machine h))).
 { destruct z eqn:Z.
   - assert (Align:a mod 64=0).
     { unfold a,CallLayout.stage,KeyTable.Frame.staging,KeyTable.Frame.allocation;rewrite Zminus_mod,KeyTable.Frame.aligned;reflexivity. }
     pose proof (CallLayout.depth e P) as Bounds;change (CallLayout.stage e) with a in Bounds.
     destruct(stack_fit _ P) as [L H].
     destruct(store_rows o a v cf0 SP Align ltac:(unfold fits64;lia) DW) as [t [ws [R [G [V [Safe Rows]]]]]].
     assert (Ok:confined (writable e) ws) by (eapply Forall_impl;[|exact Safe];intros w F x X;
       specialize(F x X);apply (permits _ P);left;unfold span,buffer in *;lia).
     assert (At:ip d=o+628) by reflexivity.
     destruct (CursorSegment.checked (o:=o) Image (fun _ H=>H) (conj Paid DW) At R Ok)
       as [Run [[Done StoredWords] _]].
     eexists;split;[exact Run|split;[reflexivity|split;[exact Done|split;[exact StoredWords|]]]].
     split;[exact G|split;[exact V|split;[intros _;exact Rows|split;[discriminate|]]]].
     pose proof(steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ R)) as M;change (mem t=WriteTrace.replay (mem v) ws) in M.
     intros x X;change (mem t x=mem s x);rewrite M;exact (WriteTrace.frame _ _ Safe _ x X).
   - exists d;split;[reflexivity|split;[reflexivity|]].
     split;[exact Paid|split;[exact DW|split;[reflexivity|split;[reflexivity|split;[discriminate|split;[intros;reflexivity|intros x X;reflexivity]]]]]]. }
 destruct Stage as [h [Staged [At [Ok [HW [G [V [Row [Later Outside]]]]]]]]].
 set (out:=with_zf (machine h) false).
 assert (Select:run 2 (ScalarBytes.fetch o CallLayout.text) (State(Running 747) (machine h) (LinkedRun.carry h))=
   Some(State(Running 756) out (Some false),[])).
 { apply (InstructionRoute.checked _ _ _ (proj2(proj2(proj2 image))));cbn [select follow loc cpu_state cf step option_map eval_condition flag with_zf];rewrite G,Count;reflexivity. }
 destruct (CursorSegment.checked (o:=o) Image (fun _ H=>H) (conj Ok HW) At Select (Forall_nil _))
   as [Run [[End NextWords] _]].
 eexists;split.
 - unfold execute,digit;fold o;rewrite Reached;cbn [bind];change (regs(machine d) 15%nat) with (regs s 15%nat);rewrite Digit;fold z;rewrite Staged;exact Run.
 - constructor;[reflexivity|exact End|exact NextWords|exact G|exact V| | |exact Outside|].
   + intros One;apply Row;unfold z;now apply Z.eqb_eq.
   + intros Many;apply Later;unfold z;now apply Z.eqb_neq.
   + intro ks;set (site:=Environment _ _ _ P I).
     assert (First:BuilderBlocks.checked root bias e p ks d ks).
     { eapply (BuilderBlocks.no_reads _ _ _ site 622 2);[intro wr;BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor|exact PC|exact Reached]. }
     assert (Store:BuilderBlocks.checked root bias e d ks h ks).
     { destruct z eqn:Z.
       - eapply (BuilderBlocks.no_reads _ _ _ site 628 15);[intro wr;BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor|reflexivity|exact Staged].
       - injection Staged as <-;intros pol _ _;constructor;[exists [];now rewrite app_nil_r|].
         intros c AtC PaidC;exists O,c;auto. }
     intros pol Permit Readonly;eapply BuilderBlocks.compose;[apply First;assumption|].
     eapply BuilderBlocks.compose;[apply Store;assumption|].
     eapply (BuilderBlocks.no_reads _ _ _ site 747 2);[intro wr;BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor|exact At|exact Run|exact Permit|exact Readonly].
Qed.
