From Machine.core Require Bits Encode.
From Coq Require Import List ZArith Lia.
From Machine Require sym.cursors.CursorSegment.
From Machine Require Import sym.assembly.Instructions sym.assembly.QwordRegister sym.cursors.WordSemantics sym.regions.WordBounds
 sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.ScalarBytes sym.cursors.ScalarWords
 sym.cursors.MappedFetch sym.cursors.InstructionRoute core.theory.WriteTrace.
From Ed25519Simd.routes Require PermutationBlock.
From Ed25519Simd.routes Require VectorOutputs.
From Machine Require sym.masks.MaskTransfer sym.masks.MaskedResult.
Import ListNotations. Local Open Scope Z_scope.

(* One fetched path may mix scalar-decoder vector instructions with merge-masked
   instructions. Keep the mask bank live and attach each store to the instruction
   that supplied both its effective address and its payload. *)
Inductive op :=
 | Rearrange (v:PermutationBlock.permutation)
 | Move (dst src:nat)
 | Select (dst indices rhs:nat)
 | MaskSub (dst mask lhs rhs:nat)
 | Write (w:VectorOutputs.output).

Definition width v:=match v with
 | Rearrange p=>PermutationBlock.width p
 | Move d a=>length (Encode.encode(Instructions.Copy d a))
 | Select d i b=>length(Encode.encode(Permute2 d i b))
 | MaskSub d k a b=>length(Encode.encode (MaskedResult.Subtract d k a b))
 | Write w=>VectorOutputs.width w end.
Definition linked_at text off v:=
 let decoded i:=ScalarBytes.decode (skipn off text)=Some(width v,i) in match v with
 | Rearrange p=>decoded (PermutationBlock.instruction p)
 | Move d a=>decoded (Instructions.Copy d a)
 | Select d i b=>decoded (Permute2 d i b)
 | Write w=>VectorOutputs.sound w=true /\ decoded (VectorOutputs.native w)
 | MaskSub d k a b=>let cmd:=MaskedResult.Subtract d k a b in
    let bs:=Encode.encode cmd in
    MaskedResult.assemble [cmd]=Some bs /\
    firstn (width v) (skipn off text)=bs
 end.
Fixpoint image text off ops:=match ops with []=>True | v::tail=>
 linked_at text off v /\ image text (off+width v)%nat tail end.
Fixpoint stop off ops:=match ops with []=>off | v::tail=>stop (off+width v)%nat tail end.

Definition exec_one o text v p ks:=match v with
 | MaskSub d k a b=>MaskedResult.execute o [MaskedResult.Subtract d k a b] p ks
 | _=>option_map (fun q=>(q,ks)) (segment o text 1 p) end.
Fixpoint execute o text ops p ks:=match ops with []=>Some(p,ks) | v::tail=>
 bind (exec_one o text v p ks) (fun '(q,bank)=>execute o text tail q bank) end.

Definition stores o off s v:=match v with
 | Write w=>[VectorOutputs.event o (Z.of_nat off) s w] | _=>[] end.
Definition effect s ks v:=match v with
 | Rearrange p=>IndexedLoads.execute [PermutationBlock.instruction p] s
 | Move d a=>vector_dest s d (fun j=>vectors s j a)
 | Select d i b=>vector_dest s d (fun j=>let k:=vectors s j i mod 16 in vectors s (Z.to_nat(k mod 8)) (if k<?8 then d else b))
 | MaskSub d k a b=>MaskedResult.merge s ks d k (fun j=>Bits.vpsubq (vectors s j a) (vectors s j b))
 | Write _=>s end.
Definition apply_op o off s ks v := let t:=effect s ks v in with_words t (regs t) (replay (mem s) (stores o off s v)).
Lemma gprs s ks v : regs(effect s ks v)=regs s.
Proof. destruct v as [[[]|]| | | |];reflexivity. Qed.

Definition span o len := 0<=o /\ o+Z.of_nat len<=2^64.
Lemma next_bound off ops : (off<=stop off ops)%nat.
Proof. revert off;induction ops;intro off;cbn [stop];[lia|specialize (IHops (off+width a)%nat);lia]. Qed.

Lemma single o text off v p ks e allowed : linked_at text off v ->
 (off+width v<length text)%nat -> span o (length text) -> ip p=o+Z.of_nat off ->
 accounted e allowed p -> available e allowed o text ->
 well_formed(machine p) -> confined allowed (stores o off (machine p) v) ->
 exists q,exec_one o text v p ks=Some(q,ks) /\ ip q=o+Z.of_nat(off+width v) /\
 accounted e allowed q /\ well_formed(machine q) /\ machine q=apply_op o off (machine p) ks v /\
 log q=log p++stores o off (machine p) v.
Proof.
 intros Link Bound [L H] PC Acc Image W Safe.
 destruct v as [perm|d a|d i b|d k a b|w] eqn:V.
 4:{ pose proof (proj1 (CursorSegment.current Image Acc)) as Map.
     set (cmd:=MaskedResult.Subtract d k a b);destruct Link as [Asm Bytes].
     set (bs:=Encode.encode cmd) in *.
     assert (Mapped:mapped (mem(machine p)) (ip p) bs) by
       (rewrite PC;apply MaskTransfer.subimage with (text:=text);[exact Map|exact (Nat.lt_le_incl _ _ Bound)|exact Bytes]).
     set (t:=effect (machine p) ks (MaskSub d k a b)).
     assert (Eval:MaskedResult.evaluate o (Z.of_nat off) (machine p) ks [cmd]=Some(t,ks)) by reflexivity.
     pose proof(MaskedResult.mapped_block o (Z.of_nat off) [cmd] p ks bs t ks PC Asm Mapped Eval
       ltac:(rewrite PC;change (length bs) with (width (MaskSub d k a b));unfold MemoryGeometry.fits64;lia)) as Run.
     eexists;split;[exact Run|];cbn [ip machine log];split.
     - change (length bs) with (width (MaskSub d k a b));rewrite PC,Nat2Z.inj_add;rewrite word_fits;[ring|unfold word64;lia].
     - split;[exact Acc|split;[apply (proj2(proj2(proj2(MaskedResult.stable _ _ _ _ _ _ _ Eval)))),W|]].
       split;[reflexivity|symmetry;apply app_nil_r]. }
 all: assert (One:run 1 (ScalarBytes.fetch o text) (State(Running(Z.of_nat off)) (machine p) (LinkedRun.carry p))=
        Some(State(Running(Z.of_nat off+Z.of_nat(width v))) (apply_op o off (machine p) ks v) (LinkedRun.carry p),stores o off (machine p) v))
   by (subst v; cbn [run ScalarBytes.fetch loc cpu_state cf];
       rewrite (proj2(Z.ltb_ge _ _) (Nat2Z.is_nonneg off)),Nat2Z.id;unfold linked_at in Link;
       first [rewrite Link;first [reflexivity|destruct perm as [[] ? ? ?|? ? ? ?];reflexivity]|
         destruct Link as [Base Link];unfold VectorOutputs.sound in Base;apply Nat.ltb_lt in Base;rewrite Link;
         destruct w as [src reg disp [|[]]];cbn [VectorOutputs.base] in Base;unfold VectorOutputs.native;
         cbn [VectorOutputs.piece VectorOutputs.source VectorOutputs.base VectorOutputs.displacement];
         rewrite ?step_Output,?step_Extract by exact Base;reflexivity]).
 all: destruct(CursorSegment.checked Image (fun _ H=>H) (conj Acc W) PC One ltac:(subst v;exact Safe)) as [Step [[Paid WF] _]];
      subst v;eexists;split;[unfold exec_one;rewrite Step;reflexivity|];
      split;[cbn [ip finish absolute loc];rewrite Nat2Z.inj_add;ring|split;[exact Paid|split;[exact WF|split;reflexivity]]].
Qed.

Fixpoint simulate o off ops s ks : cpu*list store := match ops with
 | []=>(s,[]) | v::tail=>
    let '(t,ws):=simulate o (off+width v)%nat tail (apply_op o off s ks v) ks in
    (t,stores o off s v++ws) end.

(* The address check uses only the incoming GPRs. No instruction in this
   family changes one, even when its vector destination is also a source. *)
Definition safe allowed s v:=match v with
 | Write w=>forall x,VectorOutputs.address s w<=x<VectorOutputs.address s w+Z.of_nat(VectorOutputs.size w) -> allowed x
 | _=>True end.
Lemma same_safe allowed s t v : regs t=regs s -> safe allowed s v -> safe allowed t v.
Proof. destruct v;try tauto;intros G;unfold safe,VectorOutputs.address;now rewrite G. Qed.
Lemma store_safe o off s v allowed : safe allowed s v -> confined allowed (stores o off s v).
Proof. destruct v;intro S;cbn [stores];constructor;[exact S|constructor]. Qed.

Theorem checked o text ops : forall off p ks e allowed,
 image text off ops -> (stop off ops<length text)%nat -> span o (length text) -> ip p=o+Z.of_nat off ->
 accounted e allowed p -> available e allowed o text ->
 well_formed(machine p) -> Forall (safe allowed (machine p)) ops ->
 exists q,execute o text ops p ks=Some(q,ks) /\ ip q=o+Z.of_nat(stop off ops) /\
 accounted e allowed q /\ well_formed(machine q) /\ regs(machine q)=regs(machine p) /\
 let '(s,ws):=simulate o off ops (machine p) ks in machine q=s /\ log q=log p++ws.
Proof.
 induction ops as [|v tail IH];intros off p ks e allowed Code End Span PC Acc Image W Safe.
 - exists p;split;[reflexivity|split;[exact PC|split;[exact Acc|split;[exact W|]]]];cbn [simulate];rewrite app_nil_r;auto.
 - destruct Code as [First Rest];apply Forall_cons_iff in Safe as [S SS].
   pose proof(next_bound (off+width v)%nat tail) as Lower;cbn [stop] in End.
   destruct(single o text off v p ks e allowed First ltac:(lia) Span PC Acc Image W
     (store_safe _ _ _ _ _ S)) as [q [Run [Next [Paid [Q [Effect Log]]]]]].
   assert (G:regs(machine q)=regs(machine p)) by (rewrite Effect;apply gprs).
   destruct(IH _ q ks _ _ Rest End Span Next Paid Image Q
     ltac:(eapply Forall_impl;[intros a;apply same_safe,G|exact SS])) as [t [R [At [Fin [TW [TG M]]]]]].
   exists t;split;[cbn [execute];rewrite Run;exact R|split;[exact At|split;[exact Fin|split;[exact TW|split;[now rewrite TG,G|]]]]].
   cbn [simulate];rewrite <-Effect;destruct(simulate o _ tail (machine q) ks) as [last ws];destruct M as [T F].
   split;[exact T|now rewrite F,Log,app_assoc].
Qed.

Definition count_stores ops:=length(filter (fun v=>match v with Write _=>true | _=>false end) ops).
Lemma trace_effects o ops allowed : forall off s ks t ws,
 Forall (safe allowed s) ops -> simulate o off ops s ks=(t,ws) ->
 confined allowed ws /\ length ws=count_stores ops /\ mem t=replay (mem s) ws.
Proof.
 induction ops as [|v tail IH];intros off s ks t ws S E.
 - injection E as <- <-;repeat split;constructor.
 - apply Forall_cons_iff in S as [V Rest];cbn [simulate] in E.
   set (m:=apply_op o off s ks v) in *;destruct(simulate o _ tail m ks) as [u trace] eqn:T.
   injection E as <- <-;destruct(IH _ m _ _ _ ltac:(eapply Forall_impl;[intros a;apply same_safe,gprs|exact Rest]) T) as [F [N M]].
   split;[apply Forall_app;split;[apply store_safe,V|exact F]|split].
   + rewrite length_app,N;destruct v;reflexivity.
   + rewrite M,replay_app;reflexivity.
Qed.

Lemma apply_words o off s ks v : well_formed s -> well_formed (apply_op o off s ks v).
Proof.
 intro W;destruct v as [p|d a|d i b|d k a b|w].
 - destruct p;apply indexed_words,W.
 - exact (qword_wf 0 s (Instructions.Copy d a) _ W eq_refl).
 - exact (qword_wf 0 s (Permute2 d i b) _ W eq_refl).
 - exact ((proj2(proj2(proj2(MaskedResult.stable o [MaskedResult.Subtract d k a b] 0 s ks _ _ eq_refl)))) W).
 - apply commit_words;[exact W|intros;apply ByteRanges.word_byte_bound].
Qed.
From Machine Require sym.cursors.CursorProgram sym.cursors.CursorPath.
From Machine.core Require State.

(* A packed output program has one core execution across its scalar stores
   and masked vector subtractions, for any caller image and memory policy. *)
Lemma on_core e (allowed:Z->Prop) pol (image:Z->list Z->Prop)
 (permits:forall x,allowed x -> State.writable pol x=true)
 (placed:forall o bs,image o bs -> MemoryGeometry.fits64 o (Z.of_nat(length bs)) /\ available e allowed o bs) o text ops :
 image o text -> CursorProgram.certifies e allowed pol (execute o text ops).
Proof.
 intro I;induction ops as [|v ops IH];[apply CursorProgram.stay|].
 cbn [execute];apply CursorProgram.sequence;[|exact IH].
 destruct v;try (apply (CursorProgram.keep e allowed pol image permits placed);
   apply CursorPath.counts;exact I).
 intros p ks q out Run;eapply CursorProgram.masked;exact Run.
Qed.
