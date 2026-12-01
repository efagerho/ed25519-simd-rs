(* The effective addresses in an indexed block's symbolic load list account
   for every data byte read at execution. Addresses can depend on earlier loads. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Program.
From Machine.core.theory Require Permissions.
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
 X.step_cases op;intros x H;cbn [X.read_operand X.loads];auto with datatypes.
Qed.

Lemma operand read e st c next op : I.valid op=true -> IndexedSim.agrees e st c ->
 readable read e (X.step st op) -> Permissions.data_allowed read c next op.
Proof.
 intros Valid A Safe. apply I.valid_shape in Valid.
 destruct Valid as [d i Valid|d addr Valid|hi d a b Valid|d a b imm Valid|two addr Valid| |n Valid|d imm Valid|imm Valid|
   |imm Valid|addr Valid|d addr Valid|d addr Valid|d r addr hi Valid];
 try destruct hi;try destruct two;
 unfold Permissions.data_allowed;cbn [I.LeaTwice I.LoadG I.UnpackWords I.ShuffleWords I.MovZX I.CopyEaxToR11d
   I.ShrR11d I.And32 I.XorEax I.OrEaxR11d I.ImulEax I.AddRax I.LoadY I.LoadZ I.InsertY Guard.operand_reads In];
 try contradiction.
 all: repeat rewrite andb_true_iff in Valid;assert (Addr:I.addr_ok addr=true) by tauto;
   rewrite ?X.step_LoadG,?X.step_MovZX,?X.step_AddRax,?X.step_LoadY,?X.step_LoadZ,?X.step_InsertY in Safe
     by first [exact (I.addr_base _ Addr)|apply Nat.ltb_lt;tauto];
   match goal with |- context[ea ?cpu ?scale ?nxt (I.core_addr ?w ?a)] =>
     change (ea cpu scale nxt (I.core_addr w a)) with (ea cpu w nxt (I.core_addr w a));
     rewrite (IndexedSim.address_value _ _ _ w nxt a A Addr ltac:(lia)) end;
   apply Permissions.single_span;apply Safe;now left.
Qed.

Lemma path read pol e ops : forall a st c, forallb IndexedSim.checked ops=true ->
 readable read e (fold_left X.step ops st) -> IndexedSim.agrees e st c -> rip c=w64 a ->
 exists t,Permissions.checked_path read pol a ops c t.
Proof.
 induction ops as [|op ops IH];intros a st c Good Safe A PC;[exists c;constructor|].
 apply andb_true_iff in Good as [Head Rest];apply andb_true_iff in Head as [V _].
 set (next:=a+Z.of_nat(length(encode op))).
 destruct (IndexedSim.operation e st c next op pol A V) as (u & Exec & At & Mem & Tracks).
 destruct (IH next (X.step st op) u Rest Safe Tracks ltac:(exact At)) as [t Tail].
 exists t;eapply Permissions.next_instruction;[exact PC| |exact Exec|exact Tail].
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
 assert (V:forallb valid ops=true).
 { apply forallb_forall;intros op Member.
   apply forallb_forall with (x:=op) in Good;[apply andb_true_iff in Good as [_ H];exact H|exact Member]. }
 pose proof (Permissions.path_runs _ _ _ _ _ _ fetch Walk V Image Lo Hi Protected) as Checked.
 pose proof (Permissions.run_erases _ _ _ _ _ Checked) as Raw;rewrite Run in Raw;now injection Raw as <-.
Qed.

(* The block's execution and its permission check in one statement. The
   run reads only the spans in [X.loads] and fetches only the block's bytes. *)
Theorem execute_checked read fetch pol ops a e carry ks c :
 forallb IndexedSim.checked ops=true -> readable read e (fold_left X.step ops X.initial) ->
 let text:=flat_map I.encode ops in loaded c a text -> fits64 a (Z.of_nat(length text)) -> rip c=w64 a ->
 (forall j,(j<length text)%nat -> fetch (a+Z.of_nat j)=true /\ writable pol (a+Z.of_nat j)=false) ->
 LinkedCalls.well_formed e -> Related.related e carry ks c ->
 exists t,Guard.run (Guard.Permissions fetch read) pol (length ops) c=Some t /\ IndexedSim.unchanged c t /\
   rip t=w64(a+Z.of_nat(length text)) /\
   Related.related (X.execute ops e) (IndexedSim.carry_after ops carry) ks t.
Proof.
 intros Good Safe text Image Fit PC Protected W R.
 destruct (IndexedSim.execute_sim ops e c carry ks pol a Good Image Fit PC W R) as (t & Run & Same & End & Rel).
 exists t;split;[|auto].
 eapply (check_run read fetch pol ops a e X.initial c t Good Safe);[|exact PC|exact Image|exact Fit|exact Protected|exact Run].
 constructor;[apply (Related.rd_reg _ _ _ _ W R)|apply (Related.rd_vec _ _ _ _ W R)|
   exact (Related.rel_zf _ _ _ _ R)|apply (Related.rd_mem _ _ _ _ W R)].
Qed.
