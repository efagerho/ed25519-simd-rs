(* The wrapper reads the eligibility and R-valid bits before reusing their
   slots for scorer arguments. Start with the physical state returned by SHA. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Basics Program.
From Machine Require Import sym.cursors.Related sym.cursors.Correspond.
From Machine Require sym.cursors.ScalarRun sym.cursors.StateView.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.WordBounds sym.cursors.ScalarWords
 sym.cursors.ScalarBytes sym.cursors.MappedFetch core.theory.WriteTrace sym.regions.MemoryGeometry sym.regions.ByteMemory.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require ScoreSetup ScoreInputs ScoreArgumentAccess.
Local Open Scope Z_scope.

Record entered pol bias pc e s t : Prop := Entered {
 target : State.rip t=bias+ScoreSetup.callee pol;
 arguments : let f:=Rows.frame e in
  State.reg t State.RSP=f-8 /\ State.reg t State.RDI=f+768 /\ State.reg t State.RSI=scratch e+2304 /\
  State.reg t State.RDX=State.byte s (f+840) /\ State.reg t State.RCX=f+856 /\
  State.reg t State.R8=State.reg s State.R14 /\ State.reg t State.R9=State.reg s State.R13;
 pointers : let f:=Rows.frame e in
  State.load 8 t (f-8)=bias+pc+539 /\ State.load 8 t (f+832)=State.load 8 s (f+944) /\
  State.load 8 t (f+840)=scratch e+512 /\ State.load 8 t (f+848)=f /\
  State.load 8 t (f+856)=State.load 8 s (f+832);
 preserved : forall x,~ScoreSetup.slots (Rows.frame e) x -> State.byte t x=State.byte s x
}.

Theorem checked pol bias pc text e s : ScoreSetup.bound pol pc text -> Return.placement e ->
 fits64 (bias+pc) (Z.of_nat(length text)) ->
 (forall x,bias+pc<=x<bias+pc+Z.of_nat(length text) -> ~Return.writable e x) ->
 Machine.core.theory.Program.loaded s (bias+pc) text -> State.rip s=bias+pc+458 ->
 State.reg s State.RSP=Rows.frame e -> State.reg s State.R15=scratch e -> word64(bias+ScoreSetup.callee pol) ->
 exists t,Machine.core.Access.run (ScoreArgumentAccess.permissions (bias+pc) text (Rows.frame e)) (Return.store_policy e) 15 s=Some t /\ entered pol bias pc e s t.
Proof.
 intros Bound Layout Fit Apart Text IP Top Ptr Dest;pose proof Bound as [Code [Extent _]].
 set (f:=Rows.frame e) in *;set (o:=bias+pc) in *;set (u:=StateView.cpu s).
 pose proof (StateView.words s) as W;fold u in W.
 destruct (stack_ok _ Layout) as [[Lo Hi] _];destruct (scratch_ok _ Layout) as [[SL SH] Sep].
 assert (Room:8<=f /\ f+960<2^64) by (unfold f,Rows.frame,Return.sp in *;lia).
 assert (SP:regs u 4%nat=f) by exact Top. assert (DS:regs u 15%nat=scratch e) by exact Ptr.
 destruct (ScoreSetup.raw pol bias pc text u (State.cf s) f (scratch e) Code SP DS (proj1 Room) (proj2 Room)
   SL ltac:(lia) Dest (proj2(proj2 W))) as (last & Raw & PC & Args & Saved).
 set (writes:=ScoreSetup.events o f (scratch e) (mem u)) in *.
 pose proof (ScoreSetup.footprint o f (scratch e) (mem u)) as Slots;fold writes in Slots.
 assert (Safe:confined (Return.writable e) writes).
 { eapply Forall_impl;[|exact Slots];intros w Inside x X;left;specialize (Inside x X).
   unfold ScoreSetup.slots,span,f,Rows.frame,Return.sp in *;lia. }
 assert (IP64:State.rip s=Bits.w64(o+458)) by (rewrite <-IP;apply eq_sym,Basics.w64_idem).
 destruct (ScalarRun.from_state _ _ o text 458 15 s last writes (fun x=>proj2(Return.store_policy_spec e x))
   Fit Apart Text IP64 Raw Safe) as (t & Run & [R At] & WF).
 pose proof (steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ Raw)) as Mem.
 change (mem (cpu_state last)=replay (mem u) writes) in Mem.
 destruct (ScoreSetup.readback o f (scratch e) (mem u) ltac:(unfold word64;destruct Fit;lia)
   ltac:(unfold word64;lia) ltac:(unfold word64;lia) (proj2(proj2 W))) as [Ret [Base [Digits [Hash Flags]]]].
 fold writes in Ret,Base,Digits,Hash,Flags. rewrite <-Mem in Ret,Base,Digits,Hash,Flags.
 exists t;split;[eapply (ScoreArgumentAccess.run _ _ _ _ _ _ _ Bound Layout Fit Apart Text IP64 Top Run)|constructor].
 - rewrite At,PC;change (Bits.w64(o+(ScoreSetup.callee pol-pc))=bias+ScoreSetup.callee pol).
   replace (o+(ScoreSetup.callee pol-pc)) with (bias+ScoreSetup.callee pol) by (unfold o;ring).
   apply Basics.w64_small,Dest.
 - cbv zeta;rewrite !(rd_reg _ _ _ _ WF R);exact Args.
 - cbv zeta;rewrite !(rd_word _ _ _ _ WF R),!(rd_word _ _ _ _ (StateView.words s) (StateView.represents s)).
   exact (conj Ret (conj Base (conj Digits (conj Hash Flags)))).
 - intros x Away;rewrite (rd_mem _ _ _ _ WF R),Mem;apply (WriteTrace.frame _ _ Slots),Away.
Qed.

Section Verdict.
Context {window:BatchWindow.t}.
(* The window's R-valid byte and eligibility qword have different meanings.
   At the call the former is in EDX and the latter is in caller memory. *)
Record staged first pol e child : Prop := Staged {
  eligible : forall j,(j<8)%nat ->
    let b:=State.byte child (Rows.frame e+856+Z.of_nat j) in
    (b=0 \/ b=1) /\ (b=1 <-> @HashLayout.eligible (BatchWindow.at_memory first (mem e)) pol e j);
  decoded : forall j,(j<8)%nat ->
    (Z.testbit (State.reg child State.RDX) (Z.of_nat j)=true <-> @RootDecision.decodes (BatchWindow.at_memory first (mem e)) true e j);
  buffers : @ScoreBuffers.data (BatchWindow.at_memory first (mem e)) e (StateView.cpu child)
}.

Lemma stage pol bias pc e s child : Return.placement e -> ScoreInputs.inputs pol e (StateView.cpu s) ->
 entered pol bias pc e s child -> staged (@BatchWindow.first window) pol e child.
Proof.
 intros Layout Input E;destruct (arguments _ _ _ _ _ _ E) as [_ [_ [_ [DX _]]]].
 destruct (pointers _ _ _ _ _ _ E) as [_ [_ [_ [_ Flags]]]].
 rewrite !(rd_word _ _ _ _ (StateView.words child) (StateView.represents child)),
   !(rd_word _ _ _ _ (StateView.words s) (StateView.represents s)) in Flags.
 constructor.
 - intros j J;cbv zeta;change (read_word (State.byte child) (Rows.frame e+856)=read_word (State.byte s) (Rows.frame e+832)) in Flags.
   rewrite <-(read_word_byte _ (Rows.frame e+856) (Z.of_nat j)
     (RegionABI.bytes_valid child) ltac:(lia)),Flags,read_word_byte by
     (apply RegionABI.bytes_valid || lia).
   exact (ScoreInputs.flags _ _ _ Input j J).
 - intros j J;rewrite DX;exact (ScoreInputs.r_valid _ _ _ Input j J).
 - eapply (ScoreBuffers.same_rows window (BatchWindow.at_memory (@BatchWindow.first window) (mem e)) e (StateView.cpu child) eq_refl),ScoreBuffers.keep;[|exact (ScoreInputs.buffers _ _ _ Input)].
   intros x X;apply (preserved _ _ _ _ _ _ E).
   destruct (Return.scratch_stack _ Layout);unfold ScoreBuffers.region,ScoreSetup.slots,
     ByteRanges.disjoint,Return.span,Rows.frame,Return.sp in *;lia.
Qed.
End Verdict.

Lemma hash_to_scorer pol bias pc text e s : ScoreSetup.bound pol pc text -> placement e ->
 fits64 (bias+pc) (Z.of_nat(length text)) ->
 (forall x,bias+pc<=x<bias+pc+Z.of_nat(length text) -> ~writable e x) ->
 Machine.core.theory.Program.loaded s (bias+pc) text -> State.rip s=bias+pc+458 ->
 State.reg s State.RSP=Rows.frame e -> State.reg s State.R15=scratch e -> word64(bias+ScoreSetup.callee pol) ->
 let f:=Rows.frame e in exists t,Machine.core.Access.run (ScoreArgumentAccess.permissions (bias+pc) text f) (store_policy e) 15 s=Some t /\
 State.rip t=bias+ScoreSetup.callee pol /\ State.reg t State.RDX=State.byte s (f+840) /\
 State.load 8 t (f+840)=scratch e+512 /\ State.load 8 t (f+856)=State.load 8 s (f+832).
Proof.
 intros Code Layout Fit Sep Image IP SP Ptr Dest f.
 destruct (checked _ _ _ _ _ _ Code Layout Fit Sep Image IP SP Ptr Dest) as (t & Run & H).
 destruct H as [PC [_ [_ [_ [Valid _]]]] [_ [_ [Digest [_ Flags]]]] _].
 exists t;exact (conj Run (conj PC (conj Valid (conj Digest Flags)))).
Qed.

(* Run both release CALL sites. Every byte of the eligibility and table
   pointer qwords and the R-valid byte is required. Stores need no read grant. *)
From Machine.core.theory Require ImageMemory.
From Ed25519Simd.VerifyBatch Require ZipBytes.
Import ListNotations.
Local Definition fixture pol:=match pol with Equations.Zip215=>ZipBytes.symbol_bytes end.
Local Definition code_at pol:=match pol with Equations.Zip215=>ZipBytes.address end.
Local Definition frame:=8192.
Local Definition try_call pol hole:=
 let text:=fixture pol in let o:=2^32+code_at pol in
 let s:=State.State (o+458) (fun g=>match g with State.RSP=>frame | _=>0 end)
  (fun _ _=>0) (fun _ _=>false) None None
  (ImageMemory.contents [(o+458,firstn 81 (skipn 458 text))] (fun _=>1)) in
 let perm:=ScoreArgumentAccess.permissions o text frame in
 let guard:=Machine.core.Access.Permissions (Machine.core.Access.executable perm)
   (fun x=>(Machine.core.Access.readable perm x && negb(x=?hole))%bool) in
 option_map State.rip (Machine.core.Access.run guard
   (State.Policy (fun x=>((frame-8<=?x)&&(x<?frame+864))%bool)) 15 s).

Example caller_slots pol :
 try_call pol (frame+856)=Some(2^32+ScoreSetup.callee pol) /\
 try_call pol (frame+839)=None /\ try_call pol (frame+840)=None /\ try_call pol (frame+951)=None.
Proof. destruct pol;vm_compute;repeat split;reflexivity. Qed.

From Ed25519Simd.VerifyBatch Require DispatchAccess.
Module G:=Machine.core.Access.
Local Definition hash_call pol fetch_hole read_hole:=
 let text:=fixture pol in let o:=2^32+code_at pol in
 let data x:=if ((x=?frame+832) || (x=?frame+839))%bool then 1 else
   if Access.within (frame+704) 64 x then Bits.byte_of (1+(x-(frame+704))/8) ((x-(frame+704)) mod 8) else 0 in
 let s:=State.State (o+385) (fun g=>match g with State.RSP=>frame | State.RAX=>1 | _=>0 end)
   (fun _ _=>0) (fun _ _=>false) None None (ImageMemory.contents [(o+385,firstn 73 (skipn 385 text))] data) in
 let p:=DispatchAccess.hash_permissions o text frame in
 let guard:=G.Permissions (fun x=>(G.executable p x && negb(x=?fetch_hole))%bool)
   (fun x=>(G.readable p x && negb(x=?read_hole))%bool) in
 option_map (fun t=>(State.rip t,State.load 8 t (frame-8),
   map (fun j=>State.load 8 t (frame+704+8*Z.of_nat j)) (seq 0 8)))
   (G.run guard (State.Policy (fun x=>(Access.within (frame-8) 8 x || Access.within (frame+704) 64 x)%bool)) 12 s).

Example hash_call_masked_lengths pol :
 hash_call pol (-1) (frame+719)=Some(2^32+HashEntry.callee,2^32+code_at pol+458,[1;0;0;0;0;0;0;8]) /\
 hash_call pol (-1) (frame+711)=None /\ hash_call pol (-1) (frame+767)=None /\
 hash_call pol (-1) (frame+839)=None /\ hash_call pol (2^32+code_at pol+457) (-1)=None.
Proof. destruct pol;vm_compute;repeat split;reflexivity. Qed.
