(* Core call evidence for callers that consume a mask in RAX. The caller
   observes the return PC and RSP as well as the mask. Volatile SIMD
   registers and the contents of private stack slots stay existential. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.WordSemantics
  sym.cursors.MappedFetch sym.regions.ByteMemory sym.regions.MemoryGeometry.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics BitWords Images.
From Machine.sym Require Walk WalkSound.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related.
Local Open Scope Z_scope.

Section Entry.
Variables (p:cursor) (bank:nat->nat->bool) (c:state).
Hypotheses (W:well_formed (machine p)) (R:related (machine p) (carry p) bank c).
Local Notation rr := (rd_reg _ _ _ _ W R).

Lemma buffer b k : load 8 c (reg c b+8*Z.of_nat k)=
  buffer_words (LinkedCalls.mem (machine p)) (regs (machine p) (gn b)) k.
Proof. rewrite rr. apply (rd_word _ _ _ _ W R). Qed.

Lemma outside depth x : ~(regs (machine p) 4%nat-depth<=x<regs (machine p) 4%nat) ->
  WalkSound.writable_window c depth x=false.
Proof.
 unfold WalkSound.writable_window,WalkSound.top. rewrite rr. change (gn RSP) with 4%nat.
 intro N; apply andb_false_iff. destruct (Z_lt_ge_dec x (regs (machine p) 4%nat-depth));
 [left;apply Z.leb_gt|right;apply Z.ltb_ge];lia.
Qed.

Lemma placed slide images rows pad depth start :
 (pad<4)%nat -> rip c=w64(ip p) -> ip p=slide+start ->
 regs (machine p) 4%nat mod 64=WalkSound.entry pad -> 0<=depth<=regs (machine p) 4%nat ->
 (forall a bs,In (a,bs) images ->
   fits64 (slide+a) (Z.of_nat(length bs)) /\ mapped (LinkedCalls.mem (machine p)) (slide+a) bs /\
   forall x,slide+a<=x<slide+a+Z.of_nat(length bs) ->
    ~(regs (machine p) 4%nat-depth<=x<regs (machine p) 4%nat)) ->
 (forall b,b=RSI \/ b=RDI -> let base:=regs (machine p) (gn b) in
   let size:=64*Z.of_nat(rows (Walk.gnum b)) in base+size<=2^64 /\
   forall x,base<=x<base+size -> ~(regs (machine p) 4%nat-depth<=x<regs (machine p) 4%nat)) ->
 WalkSound.placed c slide images rows pad depth start.
Proof.
 intros Pad PC At Stack Room Code Rows. constructor;[exact Pad|now rewrite PC,At| | | | |].
 - unfold WalkSound.top;now rewrite rr.
 - unfold WalkSound.top;now rewrite rr.
 - intros a bs In. destruct (Code _ _ In) as [Fit [Map _]]. split;[|exact Fit].
   exact (rd_image W R Map).
 - intros a bs In i I. apply outside,(proj2 (proj2 (Code _ _ In)));lia.
 - intros b B. rewrite rr. destruct (Rows b B) as [Fits Out].
   split;[exact Fits|intros;apply outside,Out;assumption].
Qed.

End Entry.

From Machine Require sym.cursors.CoreWrites sym.cursors.CursorProgram sym.cursors.StateView.
From Machine.core.theory Require Permissions.
From Machine.core.theory Require WriteTrace.

(* Only these observations of a mask-returning routine survive at its caller.
   Private spills, flags, SIMD registers and masks come from the returned CPU. *)
Record observations depth p q mask : Prop := Observations {
  back : ip q=read_word (LinkedCalls.mem(machine p)) (regs(machine p) 4%nat);
  stack : regs (machine q) 4%nat=w64(regs(machine p) 4%nat+8);
  value : regs (machine q) 0%nat=mask;
  saved : forall g,(g<16)%nat -> g<>0%nat -> g<>4%nat ->
    regs (machine q) g=regs (machine p) g;
  memory : preserved (fun x=>~(regs (machine p) 4%nat-depth<=x<regs (machine p) 4%nat))
    (LinkedCalls.mem (machine p)) (LinkedCalls.mem (machine q))
}.

Theorem handoff e allowed parent perms depth p bank s n t mask :
  CursorProgram.at_cursor e allowed p bank s ->
  Machine.core.Access.run perms (WalkSound.pol s depth) n s=Some t -> WalkSound.returned s depth t mask ->
  (forall x,regs (machine p) 4%nat-depth<=x<regs (machine p) 4%nat -> allowed x) ->
  (forall x,allowed x -> writable parent x=true) ->
  exists q,Machine.core.Access.run perms parent n s=Some t /\
    CursorProgram.at_cursor e allowed q (kmasks t) t /\ observations depth p q mask.
Proof.
 intros Cur Run [PC [SP [AX [Keep Bytes]]]] Loan Permit;pose proof Cur as [_ [W [_ R]]].
 pose proof (Permissions.run_erases _ _ _ _ _ Run) as Steps.
 assert (Lend:forall x,writable (WalkSound.pol s depth) x=true -> allowed x).
 { intros x X;apply Loan;change (WalkSound.writable_window s depth x=true) in X.
   unfold WalkSound.writable_window,WalkSound.top in X;rewrite (rd_reg _ _ _ _ W R) in X.
   now apply andb_true_iff in X as [X Y];apply Z.leb_le in X;apply Z.ltb_lt in Y. }
 destruct (CoreWrites.handoff _ _ _ _ _ _ _ _ Lend Cur Steps) as (ws & _ & At).
 exists (CoreWrites.resume p t ws);split.
 - eapply Permissions.run_weaken;[intros x B;apply Permit,Lend,B| | |exact Run];auto.
 - split;[exact At|constructor].
   + unfold WalkSound.top in PC;rewrite (rd_reg _ _ _ _ W R),(rd_word _ _ _ _ W R) in PC;exact PC.
   + unfold WalkSound.top in SP;now rewrite (rd_reg _ _ _ _ W R) in SP.
   + exact AX.
   + intros g G A B;change (reg t (ProgramLayout.gpr_nat g)=regs (machine p) g).
     pose proof (gn_gpr_nat g G) as Number.
     rewrite Keep;[|intro E;rewrite E in Number;apply A;exact (eq_sym Number)|
       intro E;rewrite E in Number;apply B;exact (eq_sym Number)].
     now rewrite (rd_reg _ _ _ _ W R),Number.
   + intros x X;change (byte t x=LinkedCalls.mem (machine p) x).
     rewrite Bytes;[apply (rd_mem _ _ _ _ W R)|exact (outside _ _ _ W R _ _ X)].
Qed.
