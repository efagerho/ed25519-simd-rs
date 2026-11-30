(* The effective addresses in an indexed block's symbolic load list account
   for every data byte read at execution. Addresses can depend on earlier loads. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Program.
From Machine.core.theory Require Access.
From Machine Require sym.packing.IndexedSim.
From Machine Require Import sym.regions.MemoryGeometry.
From Machine Require sym.packing.IndexedLoads sym.assembly.IndexedLoad.
Import ListNotations. Local Open Scope Z_scope.
Module I := IndexedLoad.
Module X := IndexedLoads.
Module Guard := Machine.core.Access.

Definition readable read e st := forall expr n, In (expr,n) (X.loads st) ->
 Guard.span_ok read (X.eval e expr) n=true.

Lemma prefix_loads ops st : incl (X.loads st) (X.loads (fold_left X.step ops st)).
Proof.
 revert st;induction ops as [|op ops IH];intros st;[apply incl_refl|].
 eapply incl_tran;[|apply (IH (X.step st op))].
 destruct op;intros x H;cbn [X.step X.loads];auto with datatypes.
Qed.

Lemma operand read e st c next op : I.valid op=true -> IndexedSim.agrees e st c ->
 readable read e (X.step st op) -> Access.data_allowed read c next (IndexedSim.instruction op).
Proof.
 intros Valid A Safe. destruct op as [d i|d addr|hi d a b|d a b imm|two addr| |n|d imm|imm| |imm|addr|d addr|d addr|d r addr hi];
 try destruct hi;try destruct two;
 unfold Access.data_allowed;cbn [IndexedSim.instruction I.core_of hd Guard.operand_reads In];try contradiction.
 all: cbn [I.valid] in Valid;repeat rewrite andb_true_iff in Valid;
   match goal with |- context[ea ?cpu ?scale ?nxt (I.core_addr ?w ?a)] =>
     change (ea cpu scale nxt (I.core_addr w a)) with (ea cpu w nxt (I.core_addr w a));
     rewrite (IndexedSim.address_value _ _ _ w nxt a A ltac:(tauto) ltac:(lia)) end;
   apply Access.single_span;apply Safe;now left.
Qed.

Lemma path read pol e ops : forall a st c, forallb IndexedSim.checked ops=true ->
 readable read e (fold_left X.step ops st) -> IndexedSim.agrees e st c -> rip c=w64 a ->
 exists t,Access.checked_path read pol a (map IndexedSim.instruction ops) c t.
Proof.
 induction ops as [|op ops IH];intros a st c Good Safe A PC;[exists c;constructor|].
 apply andb_true_iff in Good as [Head Rest];apply andb_true_iff in Head as [V _].
 set (next:=a+Z.of_nat(length(encode (IndexedSim.instruction op)))).
 destruct (IndexedSim.operation e st c next op pol A V) as (u & Exec & At & Mem & Tracks).
 destruct (IH next (X.step st op) u Rest Safe Tracks ltac:(unfold rip;now rewrite At)) as [t Tail].
 exists t;eapply Access.next_instruction;[exact PC| |exact Exec|exact Tail].
 eapply operand;[exact V|exact A|]. intros expr n In;apply Safe,(prefix_loads ops (X.step st op)),In.
Qed.

Theorem check_run read fetch pol ops a e st c t : forallb IndexedSim.checked ops=true ->
 readable read e (fold_left X.step ops st) -> IndexedSim.agrees e st c -> rip c=w64 a ->
 let text:=flat_map I.encode ops in loaded c a text -> fits64 a (Z.of_nat(length text)) ->
 (forall j,(j<length text)%nat -> fetch (a+Z.of_nat j)=true /\ writable pol (a+Z.of_nat j)=false) ->
 Step.run pol (length ops) c=Some t -> Guard.run (Guard.Permissions fetch read) pol (length ops) c=Some t.
Proof.
 intros Good Safe A PC text Image [Lo Hi] Protected Run.
 destruct (path read pol e ops a st c Good Safe A PC) as [u Walk].
 assert (V:forallb valid (map IndexedSim.instruction ops)=true).
 { apply forallb_forall;intros i Member;apply in_map_iff in Member as (op & <- & Member).
   apply forallb_forall with (x:=op) in Good;[apply andb_true_iff in Good as [_ H];exact H|exact Member]. }
 assert (Code:flat_map encode (map IndexedSim.instruction ops)=text).
 { unfold text;rewrite !flat_map_concat_map,map_map;apply f_equal,map_ext;intros;apply eq_sym,IndexedSim.encoding. }
 pose proof (Access.path_runs _ _ _ _ _ _ fetch Walk V) as Checked;cbv zeta in Checked.
 rewrite Code,length_map in Checked;specialize (Checked Image Lo Hi Protected).
 pose proof (Access.run_erases _ _ _ _ _ Checked) as Raw;rewrite Run in Raw;now injection Raw as <-.
Qed.
