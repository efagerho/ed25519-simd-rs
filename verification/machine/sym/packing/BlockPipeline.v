(* Compose indexed-load and packed-vector blocks on one core state. Each
   block must preserve RDI, the base of the writable row buffer. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.MemoryGeometry sym.regions.WordBounds
 sym.packing.IndexedRegisterWords.
From Machine Require sym.assembly.IndexedLoad sym.packing.IndexedLoads sym.packing.Packed.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Program Policy BlockWalk.
From Machine Require Import sym.cursors.Related sym.cursors.Correspond.
From Machine Require sym.packing.IndexedSim sym.packing.IndexedAccess sym.packing.PackedSim sym.regions.RegionABI.
From Machine Require sym.cursors.StateView.
From Machine.core.theory Require Permissions.
Module Guard := Machine.core.Access.
Import ListNotations. Local Open Scope Z_scope.
Module C := Machine.core.theory.Program.
Module X := IndexedLoads.
Module P := Packed.

Inductive block := Index (ops:list instr) | Pack (ops:list instr).
Definition block_bytes b := match b with
 | Index ops=>flat_map IndexedLoad.encode ops | Pack ops=>flat_map P.encode ops end.
Definition apply_block rows b := match b with Index ops=>X.execute ops | Pack ops=>P.execute rows ops end.
Definition checked aligned rows b := match b with
 | Index ops=>forallb IndexedSim.checked ops | Pack ops=>forallb (PackedSim.checked aligned rows) ops end.
Definition preserves_output rows b := forall st, regs (apply_block rows b st) 7%nat=regs st 7%nat.
Definition destination (rows:nat) e x := regs e 7%nat<=x<regs e 7%nat+64*Z.of_nat rows.
Definition policy (rows:nat) e := State.Policy (RegionABI.between (regs e 7%nat) (regs e 7%nat+(64*Z.of_nat rows))).
Lemma allowed rows e x : State.writable (policy rows e) x=true <-> destination rows e x.
Proof. apply RegionABI.between_spec. Qed.

Section Code.
Variables (rows:nat) (e:cpu).
Record window a (code:list Z) c : Prop := {
 here : rip c=w64 a;
 mapped : C.loaded c a code;
 range : fits64 a (Z.of_nat(length code));
 apart : forall i,(i<length code)%nat -> ~destination rows e (a+Z.of_nat i)
}.
Lemma front a xs ys c : window a (xs++ys) c -> window a xs c.
Proof.
 intros [PC Map [Lo Hi] Apart];rewrite length_app,Nat2Z.inj_add in Hi.
 constructor;[exact PC| |split;lia|intros i I;apply Apart;rewrite length_app;lia].
 intros i I;rewrite Map by (rewrite length_app;lia);apply app_nth1,I.
Qed.
Lemma after a xs ys c n t : window a (xs++ys) c -> Step.run (policy rows e) n c=Some t ->
 rip t=w64(a+Z.of_nat(length xs)) -> window (a+Z.of_nat(length xs)) ys t.
Proof.
 intros [At Map [Lo Hi] Apart] Run End;rewrite length_app,Nat2Z.inj_add in Hi.
 assert (Rest:forall i,(i<length ys)%nat -> ~destination rows e (a+Z.of_nat(length xs)+Z.of_nat i)).
 { intros i I;rewrite <-Z.add_assoc,<-Nat2Z.inj_add;apply Apart;rewrite length_app;lia. }
 constructor;[exact End| |split;lia|exact Rest]. intros i I.
 rewrite (run_confined _ _ _ _ Run _)
   by (apply not_true_is_false;rewrite allowed;apply Rest,I).
 apply (C.loaded_suffix _ _ _ _ Map i I).
Qed.

Variable aligned:bool.
Hypotheses (Aligned:aligned=true -> regs e 7%nat mod 64=0) (Room:fits64 (regs e 7%nat) (64*Z.of_nat rows)).
Definition block_reads read st b := match b with
 | Index ops=>IndexedAccess.readable read st (X.summary ops)
 | Pack ops=>forall x,existsb (PackedSim.reads_row st x) ops=true -> read x=true end.
Fixpoint reads read st bs := match bs with
 | []=>True | b::tail=>block_reads read st b /\ reads read (apply_block rows b st) tail end.

Definition accesses a st bs n c t := forall perm,
 (forall i,(i<length(flat_map block_bytes bs))%nat -> Guard.executable perm (a+Z.of_nat i)=true) ->
 reads (Guard.readable perm) st bs -> Guard.run perm (policy rows e) n c=Some t.

Lemma execute_block b st c ks a : checked aligned rows b=true -> window a (block_bytes b) c ->
 regs st 7%nat=regs e 7%nat -> well_formed st -> related st None ks c ->
 exists n t,Step.run (policy rows e) n c=Some t /\ accesses a st [b] n c t /\ rip t=w64(a+Z.of_nat(length(block_bytes b))) /\
   well_formed (apply_block rows b st) /\ related (apply_block rows b st) None ks t.
Proof.
 destruct b as [ops|ops];intros Good [PC Map Fit Apart] D W R.
 - destruct (IndexedSim.execute_sim ops st c None ks (policy rows e) a Good Map Fit PC W R)
     as (t & Run & _ & End & Rel).
   exists (length ops),t;split;[exact Run|split;[|split;[exact End|split;[apply IndexedRegisterWords.execute_words,W|exact Rel]]]].
   intros [fetch read] Text [Safe _];cbn [flat_map] in Text;rewrite app_nil_r in Text.
   eapply (IndexedAccess.check_run _ _ _ ops _ st X.initial);[exact Good|exact Safe| |exact PC|exact Map|exact Fit| |exact Run].
   + constructor;[apply (rd_reg _ _ _ _ W R)|apply (rd_vec _ _ _ _ W R)|exact (rel_zf _ _ _ _ R)|apply (rd_mem _ _ _ _ W R)].
   + intros i I;split;[apply Text,I|apply not_true_is_false;rewrite allowed;exact (Apart _ I)].
 - assert (Base:PackedSim.base st=regs e 7%nat) by exact D.
   destruct (PackedSim.execute_checked aligned rows ops st c None ks (policy rows e) a Good Map Fit PC
    ltac:(intros i I;unfold PackedSim.outside;rewrite Base;apply Apart,I)
    ltac:(rewrite Base;exact Aligned) ltac:(now rewrite Base)
    ltac:(intros x;rewrite Base,allowed;trivial) W R) as (t & Run & _ & End & Rel).
   exists (length ops),t;split;[eapply Permissions.run_erases;exact Run|split;[|split;[exact End|split;[apply (PackedSim.execute_words aligned);assumption|exact Rel]]]].
   intros perm Text [Safe _];cbn [flat_map] in Text;rewrite app_nil_r in Text.
   eapply (Permissions.run_weaken_permissions (PackedSim.permissions st ops a) perm);[|exact Safe|exact Run].
   intros x Inside;apply andb_true_iff in Inside as [L H];apply Z.leb_le in L;apply Z.ltb_lt in H.
   replace x with (a+Z.of_nat (Z.to_nat(x-a))) by (rewrite Z2Nat.id;lia).
   apply Text;cbn [block_bytes];apply Nat2Z.inj_lt;rewrite Z2Nat.id;lia.
Qed.

Lemma sequence bs : Forall (fun b=>checked aligned rows b=true /\ preserves_output rows b) bs ->
 forall a rest st c ks,window a (flat_map block_bytes bs++rest) c ->
 regs st 7%nat=regs e 7%nat -> well_formed st -> related st None ks c ->
 exists n t,Step.run (policy rows e) n c=Some t /\ accesses a st bs n c t /\
 window (a+Z.of_nat(length(flat_map block_bytes bs))) rest t /\
 well_formed(fold_left (fun s b=>apply_block rows b s) bs st) /\
 related (fold_left (fun s b=>apply_block rows b s) bs st) None ks t.
Proof.
 induction 1 as [|b bs [Good Keep] _ IH];intros a rest st c ks Win D W R.
 - exists 0%nat,c;cbn [flat_map length fold_left];rewrite Z.add_0_r;split;[reflexivity|split;[intros ? ? ?;reflexivity|auto]].
 - cbn [flat_map] in Win |- *;rewrite <-app_assoc in Win.
   destruct (execute_block b st c ks a Good (front _ _ _ _ Win) D W R) as (n & mid & Run & Guarded & At & Words & Rel).
   destruct (IH _ rest _ _ _ (after _ _ _ _ _ _ Win Run At) (eq_trans (Keep _) D) Words Rel)
     as (k & t & End & GuardedTail & Next & Final & T).
   exists (n+k)%nat,t;split;[eapply Policy.run_append;eassumption|].
   split;[|rewrite length_app,Nat2Z.inj_add,Z.add_assoc;auto].
   intros perm Text [Head Rest];eapply Permissions.run_append.
   + apply Guarded;[|exact (conj Head I)]. intros i J;apply Text;cbn [flat_map] in *;rewrite app_nil_r in J;rewrite length_app;lia.
   + apply GuardedTail;[|exact Rest]. intros i J;rewrite <-Z.add_assoc,<-Nat2Z.inj_add;apply Text;cbn [flat_map];rewrite length_app;lia.
Qed.
End Code.

(* A block run from a core state whose own view is the evaluator's input:
   the record's range and representation facts hold by construction. *)
Corollary execute_view rows aligned b c a : let st:=StateView.cpu c in
 (aligned=true -> regs st 7%nat mod 64=0) -> fits64 (regs st 7%nat) (64*Z.of_nat rows) ->
 checked aligned rows b=true -> window rows st a (block_bytes b) c ->
 exists n t,Step.run (policy rows st) n c=Some t /\ accesses rows st a st [b] n c t /\
   rip t=w64(a+Z.of_nat(length(block_bytes b))) /\
   well_formed (apply_block rows b st) /\ related (apply_block rows b st) None (State.kmasks c) t.
Proof.
 intros st Al Room Good Win.
 exact (execute_block rows st aligned Al Room b st c _ a Good Win eq_refl (StateView.words c) (StateView.unknown_carry c)).
Qed.
