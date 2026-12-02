(* Run this against the extracted ZIP entry whose first table-pointer spill
   was redirected to the caller's return slot. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Bits State Instr Step Access.
From Machine.core.theory Require Basics ByteRanges Program Policy Permissions.
From Ed25519Simd.VerifyBatch Require Import Audit ZipBytes Return.
From Ed25519Simd.VerifyBatch Require Rows Scatter.
Import ListNotations. Local Open Scope Z_scope.

Definition origin := 4096.
Definition slot := 32768.
Definition memory a := if (origin<=?a)&&(a<?origin+Z.of_nat(length symbol_bytes)) then
 nth (Z.to_nat (a-origin)) symbol_bytes 0 else 0.
Definition entry := State.State origin
 (fun r=>match r with State.RSP=>slot | State.RSI=>1 | _=>0 end) (fun _ _=>0) (fun _ _=>true) None None memory.
Definition outside := State.Policy (fun x=>negb ((slot<=?x)&&(x<?slot+8))).

(* The store writes eight zero bytes on top of eight zero bytes. Both the
   before/after comparison and the actual out-of-bounds instruction matter. *)
Example counterexample :
 match Step.run outside 13 entry with
 | Some mid=>(State.rip mid=?origin+40) && match Step.step State.open mid,Step.step outside mid with
   | Some t,None=>forallb (fun k=>State.byte t (slot+Z.of_nat k)=?State.byte entry (slot+Z.of_nat k)) (seq 0 8)
   | _,_=>false end
 | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.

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
   replace (sp e-1000+0+1000) with (sp e) by ring;apply Basics.w64_small,Return.reg_range. }
 assert (Denied: State.writable (store_policy e) (sp e)=false).
 { destruct (State.writable _ _) eqn:V;[|reflexivity]. apply store_policy_spec in V.
   destruct V as [Stack|[Scratch|Out]];unfold span in *.
   - lia.
   - destruct (scratch_stack _ P);unfold ByteRanges.disjoint in *;lia.
   - destruct (out_stack _ P);unfold ByteRanges.disjoint in *;lia. }
 split;rewrite Drive;cbn [Step.exec Instr.tuple];rewrite Address.
 - eexists;reflexivity.
 - unfold State.store,State.permitted;cbn [seq forallb];rewrite Z.add_0_r,Denied;reflexivity.
Qed.

From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.

Definition full := G.Permissions (fun _=>true) (fun _=>true).
Definition block n off := match decode_block n [(0,symbol_bytes)] off with Some ops=>ops | None=>[] end.
Ltac decoded n off D := let c:=eval vm_compute in (block n off) in
 assert (D:decode_block n [(0,symbol_bytes)] off=Some c) by (vm_compute;reflexivity).

(* The guard and the first eleven instructions of the setup, up to the
   spill, under any store policy that keeps the symbol and grants the saves. *)
Section Head.
Variables (o sp:Z) (s:state) (pol:policy).
Hypotheses (Map:loaded s o symbol_bytes) (Fit:0<=o /\ o+Z.of_nat(length symbol_bytes)<=2^64)
 (RO:forall j,(j<length symbol_bytes)%nat -> writable pol (o+Z.of_nat j)=false)
 (X:forall j,(j<length symbol_bytes)%nat -> G.executable full (o+Z.of_nat j)=true)
 (At:rip s=w64(o+0)) (Live:reg s RSI mod 2^64<>0) (SP:reg s RSP=sp) (Bounds:1000<=sp /\ sp+8<2^64)
 (Saves:forall x,sp-40<=x<sp -> writable pol x=true).

Lemma head : exists t,G.run full pol 13 s=Some t /\ rip t=w64(o+40) /\ reg t RSP=sp-1000.
Proof.
 change 13%nat with (2+11)%nat;decoded 2%nat 0 Guard;symbolic_then Map Fit RO X Guard.
 intros Run1 Map1;decoded 11%nat 9 Setup;symbolic Map1 Fit RO X Setup.
Qed.

Lemma prefix k : (k<=12)%nat -> exists t,G.run full pol k s=Some t /\ reg t RSP<=sp.
Proof.
 intro K;destruct (le_lt_dec k 2) as [Short|Long].
 - destruct k as [|[|[|k]]];[exists s;split;[reflexivity|lia]| | |lia].
   + decoded 1%nat 0 D;symbolic Map Fit RO X D.
   + decoded 2%nat 0 D;symbolic Map Fit RO X D.
 - assert (E:exists j,k=(2+j)%nat /\ (j<=10)%nat) by (exists (k-2)%nat;lia).
   destruct E as [j [-> J]];clear K Long.
   decoded 2%nat 0 Guard;symbolic_then Map Fit RO X Guard;intros Run1 Map1.
   do 11 (destruct j as [|j];[match goal with |- exists t,G.run _ _ ?n _=Some t /\ _ =>
     let D:=fresh "D" in decoded n 9 D;symbolic Map1 Fit RO X D;try lia end|]);lia.
Qed.
End Head.

Theorem rejects_master_on_live_call bias s :
 let o:=bias+ZipBytes.address in
 State.rip s=Bits.w64 o -> caller_conditions Equations.Zip215 bias ZipBytes.address symbol_bytes s ->
 (0<Scatter.count s)%nat -> ~batch_contract Equations.Zip215 ZipBytes.address symbol_bytes.
Proof.
 intros o IP C Live Master.
 destruct (batch_inputs _ _ _ _ _ C Live) as [P [_ [[Fit Apart] _]]].
 set (p:=store_policy s).
 pose proof (proj1(stack_ok _ P)) as [Low High].
 assert (SP:State.reg s RSP=sp s) by reflexivity.
 assert (Map:loaded s o symbol_bytes) by exact (entry_text _ _ _ _ _ C).
 assert (RO:forall j,(j<length symbol_bytes)%nat -> State.writable p (o+Z.of_nat j)=false).
 { intros j J;destruct (State.writable p _) eqn:V;[|reflexivity].
   exfalso;apply (Apart (o+Z.of_nat j));[lia|apply store_policy_spec,V]. }
 assert (NZ:State.reg s RSI mod 2^64<>0).
 { rewrite Z.mod_small by apply w64_range;change (0<Z.to_nat (State.reg s RSI))%nat in Live;lia. }
 assert (Saves:forall x,sp s-40<=x<sp s -> State.writable p x=true).
 { intros x X;apply store_policy_spec;left;unfold span;lia. }
 assert (IP0:State.rip s=w64(o+0)) by (rewrite Z.add_0_r;exact IP).
 assert (Len:40<Z.of_nat(length symbol_bytes)) by (vm_compute;reflexivity).
 assert (X:forall j,(j<length symbol_bytes)%nat -> G.executable full (o+Z.of_nat j)=true) by reflexivity.
 destruct (head o (sp s) s p Map Fit RO X IP0 NZ SP ltac:(lia) Saves) as (mid & Head & At & Stack).
 apply Permissions.run_erases in Head.
 assert (At':State.rip mid=o+40) by (rewrite At;apply Basics.w64_small;destruct Fit;lia).
 assert (Mapped:Machine.core.theory.Program.loaded mid o symbol_bytes).
 { intros i I;rewrite (Policy.run_confined _ _ _ _ Head);[exact (Map _ I)|apply RO,I]. }
 assert (Frame:State.reg mid State.RSP=Rows.frame s) by (rewrite Stack;reflexivity).
 destruct (spill mid o s Mapped At' Frame P) as [[out Store] Blocked].
 destruct (verify _ _ _ Master bias s IP C) as (n & final & Run & _ & _ & Returned).
 destruct Returned as [_ [FinalSP _]].
 change (Step.run p n s=Some final) in Run.
 destruct (le_lt_dec n 12) as [Short|Long].
 - destruct (prefix o (sp s) s p Map Fit RO X IP0 NZ SP ltac:(lia) Saves n Short) as (u & Prefix & Bound).
   apply Permissions.run_erases in Prefix;rewrite Run in Prefix;injection Prefix as <-;lia.
 - replace n with (13+(n-13))%nat in Run by lia.
   destruct (Policy.run_prefix p (n-13)%nat 13 s final Run) as (u & Seen & End).
   rewrite Head in Seen;injection Seen as <-.
   destruct (n-13)%nat eqn:Extra;cbn [Step.run] in End.
   + injection End as <-;lia.
   + fold p in Blocked;rewrite Blocked in End;discriminate.
Qed.
