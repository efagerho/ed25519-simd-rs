(* Run this against the extracted ZIP entry whose first table-pointer spill
   was redirected to the caller's return slot. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.WordSemantics sym.cursors.LinkedCalls sym.cursors.ScalarBytes core.theory.WriteTrace sym.regions.FlatMemory.
From Machine Require sym.cursors.MappedFetch.
From Ed25519Simd.VerifyBatch Require Import Audit ZipBytes Return Prologue.
Import ListNotations. Local Open Scope Z_scope.

Definition origin := 4096.
Definition slot := 32768.
Definition loaded a := if (origin<=?a)&&(a<?origin+Z.of_nat(length symbol_bytes)) then
 nth (Z.to_nat (a-origin)) symbol_bytes 0 else 0.
Definition entry := CPU (fun r=>match r with 4%nat=>slot | 6%nat=>1 | _=>0 end)
 (fun _ _=>0) None loaded.
Definition start := State (Running 0) entry None.
Definition next := MappedFetch.fetch origin (length symbol_bytes).
Definition hit w := (WriteTrace.pc w=?origin+40) && (WriteTrace.address w=?slot) && (WriteTrace.size w=?8)%nat.

(* The store writes eight zero bytes on top of eight zero bytes. Both the
   before/after comparison and the actual out-of-bounds instruction matter. *)
Example counterexample :
 match MappedFetch.run 14 next start with
 | Some(t,ws)=>existsb hit ws && forallb (fun k=>
    mem (cpu_state t) (slot+Z.of_nat k)=?mem entry (slot+Z.of_nat k)) (seq 0 8)
 | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.

From Machine.core Require Bits State Instr Step.
From Machine.core.theory Require Basics Program Policy BlockWalk.
From Machine Require sym.cursors.FetchSim sym.cursors.Related sym.cursors.StateView.
From Ed25519Simd.VerifyBatch Require BatchScalar PrepareNative LoadedImage.

(* Check the real instruction and effective address on the same core state
   in both runs. The open policy completes the spill even when the bytes
   it writes are already present. The caller's store policy rejects it. *)
Lemma spill mid o e :
 Machine.core.theory.Program.loaded mid o symbol_bytes -> State.rip mid=o+40 ->
 State.reg mid State.RSP=Rows.frame e -> placement e ->
 (exists u,Step.step State.open mid=Some u) /\ Step.step (store_policy e) mid=None.
Proof.
 intros Map At SP P.
 set (operand:=Instr.Mem State.RSP None (Instr.Disp32 1000)).
 assert (Drive:forall pol, Step.step pol mid=Step.exec pol (Instr.MOVmr Instr.W64 operand State.R8)
     (State.rip mid+8) mid).
 { intro pol;apply (Machine.core.theory.Program.step_loaded _ _ _ _ 40 8 _ Map At);[vm_compute;reflexivity|lia]. }
 assert (Address: Step.ea mid 1 (State.rip mid+8) operand=sp e).
 { unfold operand,Step.ea;rewrite SP;cbn [Step.disp_value];unfold Rows.frame;fold (sp e).
   replace (sp e-1000+0+1000) with (sp e) by ring;apply Basics.w64_small,(initial_cpu _ P). }
 assert (Denied: State.writable (store_policy e) (sp e)=false).
 { destruct (State.writable _ _) eqn:V;[|reflexivity]. apply store_policy_spec in V.
   destruct V as [Stack|[Scratch|Out]];unfold span in *.
   - lia.
   - destruct (scratch_stack _ P);unfold disjoint in *;lia.
   - destruct (out_stack _ P);unfold disjoint in *;lia. }
 split;rewrite Drive;cbn [Step.exec Instr.tuple];rewrite Address.
 - eexists;reflexivity.
 - unfold State.store,State.permitted;cbn [seq forallb];rewrite Z.add_0_r,Denied;reflexivity.
Qed.

From Machine Require Import sym.cursors.InstructionRoute sym.regions.WordBounds sym.cursors.StoreInstructions.
Lemma prefix_stack o e cf n : placement e -> (0<Scatter.count e)%nat -> (n<=13)%nat ->
 exists t ws,MappedFetch.run n (ScalarBytes.fetch o symbol_bytes) (State (Running 0) e cf)=Some(t,ws) /\
   regs(cpu_state t) 4%nat<=sp e.
Proof.
 intros Place Live N.
 assert (NZ:(word (regs e 6%nat)=?0)=false).
 { rewrite word_fits by apply (initial_cpu _ Place);apply Z.eqb_neq;unfold Scatter.count in Live;intros Eq;rewrite Eq in Live;simpl in Live;lia. }
 assert (Route:InstructionRoute.linked symbol_bytes Prologue.saves_and_setup) by (repeat constructor;vm_compute;reflexivity || discriminate).
 pose proof (proj1(stack_ok _ Place)) as [Low High].
 assert (Part:InstructionRoute.linked symbol_bytes (firstn n Prologue.saves_and_setup)).
 { unfold InstructionRoute.linked in *;rewrite <-(firstn_skipn n Prologue.saves_and_setup) in Route;now apply Forall_app in Route as [OK _]. }
 assert (L:length (firstn n Prologue.saves_and_setup)=n) by (rewrite length_firstn;change (Nat.min n 13=n);lia).
 enough (H:exists t ws,InstructionRoute.follow o (firstn n Prologue.saves_and_setup) (State (Running 0) e cf)=Some(t,ws) /\ regs(cpu_state t) 4%nat<=sp e).
 { destruct H as (t & ws & F & B);exists t,ws;split;[rewrite <-L;exact (InstructionRoute.checked _ _ _ Part _ _ _ F)|exact B]. }
 clear Route Part L;do 14 (destruct n as [|n];[shelve|]);[lia|..]. Unshelve.
 all: cbn [Prologue.saves_and_setup firstn follow step loc cpu_state ScalarBytes.cf option_map];rewrite ?NZ;
   cbn [with_zf flag];rewrite ?NZ;cbn [follow loc cpu_state ScalarBytes.cf option_map];do 2 eexists;split;[reflexivity|].
 all: cbn [cpu_state with_zf set set_regs regs Instructions.put push push_words with_words caller_step apply_stack stack_step result_regs snd Nat.eqb];
   unfold sp,word64,MemoryGeometry.fits64 in *;change (sp e) with (regs e 4%nat) in *;repeat match goal with |- context[Bits.w64 ?x] => rewrite (Basics.w64_small x) by lia end;lia.
Qed.

Theorem rejects_master_on_live_call bias s :
 let e:=StateView.cpu s in let o:=bias+ZipBytes.address in
 State.rip s=Bits.w64 o -> caller_conditions Equations.Zip215 bias ZipBytes.address symbol_bytes e ->
 (0<Scatter.count e)%nat -> ~batch_contract Equations.Zip215 ZipBytes.address symbol_bytes.
Proof.
 intros e o IP C Live Master;pose proof (core_admissible _ _ _ _ _ C) as A.
 destruct (batch_inputs _ _ _ _ _ A Live) as [P [_ [[Fit Apart] _]]].
 set (p:=store_policy e). set (ks:=State.kmasks s).
 destruct (Prologue.before_spills o symbol_bytes e (State.cf s) ltac:(repeat constructor) P Live)
   as [[l body c] [ws [Plain [Safe [Loc [SP _]]]]]];cbn [loc cpu_state] in Loc,SP;subst l.
 apply Prologue.stack_writable in Safe.
 pose proof (entry_text _ _ _ _ _ A) as Map;fold o in Map.
 pose proof (MappedFetch.run_lift _ _ _ _ _ _ _ Plain Safe Map Apart) as First.
 assert (T:FetchSim.tied o (State (Running 0) e (State.cf s)) ks s).
 { split;[apply StateView.represents|]. change (State.rip s=Bits.w64(o+0));now rewrite Z.add_0_r. }
 destruct (FetchSim.run_sim_in_image p (writable e) (fun x H=>proj2(store_policy_spec e x) H)
    o symbol_bytes _ _ _ _ _ _ Fit Apart First Safe Map (StateView.words _) T)
    as [Inside [mid [Head [Rep Pc]]]].
 assert (At:State.rip mid=o+40).
 { change (State.rip mid=Bits.w64(o+40)) in Pc;rewrite Pc;apply Basics.w64_small.
   assert (40<Z.of_nat(length symbol_bytes)) by (vm_compute;reflexivity).
   unfold MemoryGeometry.fits64 in Fit;lia. }
 assert (Mapped:Machine.core.theory.Program.loaded mid o symbol_bytes).
 { intros i I;unfold State.byte. rewrite (Policy.run_confined _ _ _ _ Head).
   - exact (Map _ I).
   - destruct (State.writable p _) eqn:V;[|reflexivity]. exfalso;apply (Apart (o+Z.of_nat i));[lia|].
     apply store_policy_spec,V. }
 assert (Stack:State.reg mid State.RSP=Rows.frame e).
 { rewrite (Related.rel_reg _ _ _ _ Rep);change (Bits.w64(regs body 4%nat)=Rows.frame e).
   rewrite SP;apply Basics.w64_small;destruct(stack_ok _ P) as [[Lo Hi] _].
   unfold Rows.frame,sp in Lo,Hi|-*;fold e in Lo,Hi;lia. }
 destruct (spill mid o e Mapped At Stack P) as [[out Store] Blocked].
 destruct (verify _ _ _ Master bias s IP C) as (n & final & Run & _ & _ & Returned).
 destruct Returned as [_ [FinalSP _]].
 change (Step.run p n s=Some final) in Run.
 destruct (le_lt_dec n 13) as [Short|Long].
 - destruct (prefix_stack o e (State.cf s) n P Live Short) as (u & pre & Prefix & Bound).
   destruct (MappedFetch.run_prefix _ _ _ _ _ Plain n Short) as (z & head & tail & Seen & Hist).
   rewrite Prefix in Seen;injection Seen as <- <-;rewrite Hist in Safe;apply Forall_app in Safe as [Good _].
   destruct (FetchSim.run_sim p (writable e) (fun x B=>proj2(store_policy_spec e x) B) o symbol_bytes _ _ _ _ _ _
     Fit Apart (MappedFetch.run_lift _ _ _ _ _ _ _ Prefix Good Map Apart) Good Map (StateView.words _) T)
     as (v & Exec & U & _).
   rewrite Run in Exec;injection Exec as <-.
   pose proof (ScalarWords.mapped_run_wf _ _ _ (State (Running 0) e (State.cf s)) _ _ (StateView.words s)
     (MappedFetch.run_lift _ _ _ _ _ _ _ Prefix Good Map Apart)) as W.
   rewrite (Related.rd_reg _ _ _ _ W U State.RSP) in FinalSP;change (regs(cpu_state u) 4%nat=sp e+8) in FinalSP;lia.
 - replace n with (13+(n-13))%nat in Run by lia.
   destruct (Policy.run_prefix p (n-13)%nat 13 s final Run) as (u & Seen & End).
   rewrite Head in Seen;injection Seen as <-.
   destruct (n-13)%nat eqn:Extra;[lia|cbn [Step.run] in End;fold p in Blocked;rewrite Blocked in End;discriminate].
Qed.
