From Coq Require Import List ZArith Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds sym.cursors.LinkedCalls sym.cursors.LinkedRun
 sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.cursors.InstructionRoute sym.cursors.ScalarWords sym.regions.ByteMemory sym.regions.FlatMemory core.theory.WriteTrace sym.regions.RegionResult.
From Ed25519Simd.CachedAdd Require CachedAddBytes.
From Ed25519Simd.KeyTable Require TableAddLayout TablePackRows.
From Ed25519Simd.KeyTable Require Import CallLayout.
Import ListNotations. Local Open Scope Z_scope.
Definition delta:=TableAddLayout.origin-(CallLayout.origin+1974).
Definition code : list line :=
 ltac:(InstructionRoute.decoded_call constr:(CallLayout.text) 1947%nat 7%nat constr:(delta)).
Lemma image:linked CallLayout.text code.
Proof. InstructionRoute.certify_linked. Qed.
Definition enter bias:=segment (CallLayout.base bias) CallLayout.text 7.
Record entry (root:cpu) bias e p q:Prop:=Entry {
 address:ip q=bias+TableAddLayout.origin;
 writes:accounted root (writable e) q;
 words:well_formed(machine q);
 arguments:CachedAddBytes.concrete_entry true true (TableAddLayout.layout bias e) TableAddLayout.size TableAddLayout.pad
    (regs(machine q)) (vectors(machine q)) (mem(machine q));
 saved:forall r,In r sysv_saved -> regs(machine q) r=regs(machine p) r;
 pushed:mem(machine q)=store_word (mem(machine p)) (CallLayout.stage e-8) (TableAddLayout.back bias)
}.
Theorem checked (root:cpu) bias e digit p : CallLayout.environment root bias e -> 1<=digit<8 ->
 ip p=CallLayout.base bias+1947 -> accounted root (writable e) p -> well_formed(machine p) -> TableMultiple.pointers e digit (machine p) ->
 exists q,enter bias p=Some q /\ entry root bias e p q.
Proof.
 intros Site D PC Acc W Ptr;pose proof (site_placement Site) as P;pose proof (site_images Site) as I;set (o:=CallLayout.base bias) in *;set (s:=machine p) in *;set (a:=CallLayout.stage e).
 pose proof(TableMultiple.multiple _ _ _ Ptr) as Digit;pose proof(TableMultiple.source _ _ _ Ptr) as Pt;
 pose proof(TableMultiple.stack _ _ _ Ptr) as SP;change (regs s 4%nat=a) in SP.
 pose proof(CallLayout.depth e P) as Depth;fold a in Depth;destruct(stack_fit _ P) as [Low High].
 assert (Bound:word(regs s 4%nat-8)=a-8) by (rewrite SP;apply word_fits;unfold word64;lia).
 assert (Dest:word64(bias+TableAddLayout.origin)) by exact (mapped_word _ _ _ I _ _ TableAddLayout.image ltac:(vm_compute;reflexivity)).
 set (args:=set (set (set (set (with_zf s false) 7 (CallLayout.point_ptr e)) 6 a) 2 1) 1 1).
 set (callee:=push args (TableAddLayout.back bias));set (w:=qword (word(o+1969)) (a-8) (TableAddLayout.back bias)).
 assert (Run:run 7 (ScalarBytes.fetch o CallLayout.text) (State(Running 1947) s (LinkedRun.carry p))=
    Some(State(Running(TableAddLayout.origin-CallLayout.origin)) callee (Some true),[w])).
 { apply (InstructionRoute.checked _ _ _ image);cbn [code follow step loc cpu_state cf option_map app eval_condition with_zf flag set set_regs regs put Nat.eqb].
   rewrite Digit,(Z.mod_small digit (2^32)) by lia;change (8 mod 2^32) with 8.
   rewrite (proj2(Z.eqb_neq digit 8) ltac:(lia)),(proj2(Z.ltb_lt digit 8) ltac:(lia)).
   replace (o+(1969+Z.of_nat 5+delta)) with (bias+TableAddLayout.origin) by (unfold o,CallLayout.base,delta;ring).
   rewrite (word_fits _ Dest);replace (bias+TableAddLayout.origin-o) with (TableAddLayout.origin-CallLayout.origin) by (unfold o,CallLayout.base;ring).
   rewrite Bound,SP,Pt;reflexivity. }
 assert (Safe:confined (writable e) [w]) by (constructor;[intros x X;change (a-8<=x<a-8+8) in X;apply (permits _ P);left;unfold span;lia|constructor]).
 destruct (CursorSegment.checked (o:=o) (builder_available I) (fun _ H=>H)
   (conj Acc W) PC Run Safe) as [Next [[Paid WF] _]].
 set(q:=LinkedRun.finish o p (State(Running(TableAddLayout.origin-CallLayout.origin)) callee (Some true),[w])) in *.
 assert (G:regs callee=put (regs args) 4 (a-8)) by (unfold callee,args;cbn [push push_words with_words regs set set_regs with_zf put Nat.eqb];now rewrite Bound).
 assert (M:mem callee=store_word (mem s) (a-8) (TableAddLayout.back bias)) by
   (unfold callee,args;cbn [push push_words with_words regs set set_regs with_zf mem put Nat.eqb];now rewrite Bound).
 exists q;split;[exact Next|constructor];change (machine q) with callee.
 - change (o+(TableAddLayout.origin-CallLayout.origin)=bias+TableAddLayout.origin);unfold o,CallLayout.base;ring.
 - exact Paid.
 - exact WF.
 - constructor;[exact (TableAddLayout.valid root bias e Site)|exact (proj2(proj2 WF))|exact (proj1 WF)|exact (proj1(proj2 WF))| | | | | |].
   + rewrite G,TableAddLayout.entry_sp;reflexivity.
   + rewrite G;reflexivity.
   + rewrite G;reflexivity.
   + rewrite G;reflexivity.
   + rewrite G;reflexivity.
   + rewrite M,TableAddLayout.entry_sp;apply write_read_word,TableAddLayout.continuation with (root:=root) (e:=e);exact I.
 - intros r K;rewrite G;destruct K as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity.
 - exact M.
Qed.
