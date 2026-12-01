(* Bound the seed's aligned vector loads on the live x86 state. Its base
   registers stay fixed as vector results are carried or stored. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Permissions BlockAccess BlockWalk Images Reads Policy Basics.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.MemoryGeometry.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.FullLadder Require Import LinkedBytes Program Seed Native Audit LoopFrame LoopAccess.
Import ListNotations. Local Open Scope Z_scope.

(* A successful store changes only memory. *)
Local Lemma store_registers pol c a n f t : State.store pol c a n f=Some t ->
 forall g,State.reg t g=State.reg c g.
Proof. unfold State.store;destruct (State.permitted _ _ _);[intros E;injection E as <-;intros;apply Reads.reg_with_mem|discriminate]. Qed.

Local Definition bases s c:=State.reg c State.RBX=regs s 7%nat /\ State.reg c State.RSP=base_of s.
Local Definition row tuple a :=
 match a with Mem g None d =>
   let size:=match g with State.RBX=>1280 | State.RSP=>3520 | _=>0 end in
   let off:=disp_value tuple d in (0<=?off) && (off+64<=?size)
 | _=>false end.
Local Definition source tuple v:=match v with VReg _=>true | VMem a=>row tuple a | _=>false end.
(* A shape outside this straight-line fragment fails certification. *)
Local Definition accepted i:=match i with
 | MOVri64 RAX _ | MOVri32 RAX _ | VSHIFT _ _ _ _ | VPBROADCASTQr _ _=>true
 | VBIN _ _ _ _ _ v=>source (tuple i) v
 | VMOV _ _ O _ v=>source (tuple i) v
 | VMOVstore _ _ O _=>true
 | _=>false end.

Local Lemma load_row slide s c next tup a : placement slide s -> bases s c -> row tup a=true ->
 G.span_ok (G.readable (permissions slide s)) (ea c tup next a) 64=true.
Proof.
 intros P [Pt SP];destruct a as [g [idx|] d|z];try discriminate.
 unfold row;rewrite andb_true_iff,Z.leb_le,Z.leb_le;intros [Lo Hi].
 destruct g;try lia;unfold ea;rewrite ?Pt,?SP,Z.add_0_r.
 - pose proof(LA.point_fits _ _ _ _ _ (ladder_placement _ _ _ (child_layout _ _ P))) as Ext.
   unfold fits64 in Ext;rewrite Basics.w64_small by lia.
   eapply RegionAccess.span_region;[right;left;reflexivity| | | |];cbn [Z.of_nat];lia.
 - pose proof(frame_range _ _ P) as Fit;unfold base_of,staging,pad_of;unfold fits64 in Fit.
   pose proof(Z.mod_pos_bound (regs s 4%nat) 64 ltac:(lia)).
   rewrite Basics.w64_small by lia;apply (stack_span _ _ P);unfold top;cbn [Z.of_nat];lia.
Qed.

Local Lemma checked_op slide s i : placement slide s -> accepted i=true -> forall c next,
 bases s c -> Permissions.data_allowed (G.readable (permissions slide s)) c next i /\
 forall u,Step.exec (writes s) i next c=Some u -> bases s u.
Proof.
 intros P OK c next Base;destruct i;cbn [accepted source] in OK;try discriminate.
 all: repeat match type of OK with
 | source _ ?v=true => destruct v;cbn [source] in OK;try discriminate
 | (match ?g with _=>_ end)=_ => destruct g;try discriminate
 end.
 all: split.
 all: try solve [unfold Permissions.data_allowed;cbn [G.operand_reads];intros ? ? []].
 all: try solve [unfold Permissions.data_allowed;cbn [G.operand_reads];apply Permissions.single_span;apply load_row;assumption].
 all: intros u E;cbn [Step.exec] in E;
 repeat match type of E with
 | context[if ?b then _ else _] => destruct b eqn:?;try discriminate
 | context[option_map _ (State.store ?pol ?c ?a ?w ?f)]=>destruct (State.store pol c a w f) eqn:Store;cbn [option_map] in E;try discriminate
 end;
 injection E as <-;destruct Base as [Pt SP];unfold bases;
 autorewrite with reads;repeat rewrite Reads.reg_set_reg_other by discriminate;
 repeat rewrite (store_registers _ _ _ _ _ _ Store);auto.
Qed.

Local Lemma safe_block slide s ops : placement slide s -> forallb (fun line=>accepted(snd line)) ops=true ->
 forall off c,bases s c -> BlockAccess.reads (G.readable (permissions slide s)) (writes s) (slide+entry_pc) off ops c.
Proof.
 intros P;induction ops as [|[n op] ops IH];intros Check off c Base;[exact I|].
 apply andb_true_iff in Check as [OK Rest];destruct (checked_op slide s op P OK c (slide+entry_pc+off+Z.of_nat n) Base) as [Data Keep].
 split;[exact Data|intros u E;apply IH;[exact Rest|apply Keep,E]].
Qed.

Lemma seed slide s : placement slide s ->
 LoopAccess.guards slide s 54 (length Seed.code) (fun c=>State.reg c State.RBX=regs s 7%nat /\ State.reg c State.RSP=base_of s).
Proof.
 intro P;linked_block (length Seed.code) 54;intros c Base;apply safe_block;[exact P|vm_compute;reflexivity|exact Base].
Qed.

(* The wrapper prologue saves its input registers and pushes a call target.
   All eighteen instructions have empty data-read sets. *)
Lemma enter slide s pol c t :
 Images.readonly (slide+entry_pc) [(0,symbol_bytes)] pol ->
 Images.images_ok (slide+entry_pc) [(0,symbol_bytes)] c -> State.rip c=Bits.w64(slide+entry_pc) ->
 Step.run pol 18 c=Some t -> G.run (permissions slide s) pol 18 c=Some t.
Proof.
 intros RO Im PC Run;let d:=eval vm_compute in (BlockWalk.decode_block 18 [(0,symbol_bytes)] 0) in
 lazymatch d with Some ?ops=>change (G.run (permissions slide s) pol (length ops) c=Some t);
   assert (Dec:BlockWalk.decode_block 18 [(0,symbol_bytes)] 0=Some ops) by (vm_compute;reflexivity) end.
 eapply BlockAccess.run_checked;[exact RO|apply LoopAccess.executable|exact Im|now rewrite Z.add_0_r|
   exact Dec|apply BlockAccess.without_reads;repeat constructor|exact Run].
Qed.
