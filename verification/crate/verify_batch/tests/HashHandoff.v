(* The wrapper reads the eligibility and R-valid bits before reusing their
   slots for scorer arguments. Start with the physical state returned by SHA. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Bits State Step Access.
From Machine.core.theory Require Basics Program Permissions.
From Machine Require Import sym.regions.MemoryGeometry.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.VerifyBatch Require Import Policy Return.
From Ed25519Simd.VerifyBatch Require ScoreSetup ScoreArgsNative ScoreArgumentAccess.
Local Open Scope Z_scope.

(* The two stack slots the argument block rewrites. *)
Definition slots f x:=f-8<=x<f \/ f+832<=x<f+864.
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
 preserved : forall x,~slots (Rows.frame e) x -> State.byte t x=State.byte s x
}.

Theorem checked pol bias pc text e s : ScoreSetup.bound pol pc text -> Return.placement e ->
 fits64 (bias+pc) (Z.of_nat(length text)) ->
 (forall x,bias+pc<=x<bias+pc+Z.of_nat(length text) -> ~Return.writable e x) ->
 Machine.core.theory.Program.loaded s (bias+pc) text -> State.rip s=bias+pc+458 ->
 State.reg s State.RSP=Rows.frame e -> State.reg s State.R15=scratch e -> 0<=bias+ScoreSetup.callee pol<2^64 ->
 exists t,Access.run (ScoreArgumentAccess.permissions (bias+pc) text (Rows.frame e)) (Return.store_policy e) 15 s=Some t /\
 entered pol bias pc e s t.
Proof.
 intros [Code Size] Layout Fit Apart Text IP Top Ptr Dest;destruct pol.
 destruct (stack_ok _ Layout) as [[Lo Hi] _];destruct (scratch_ok _ Layout) as [[SL SH] _].
 set (f:=Rows.frame e) in *.
 assert (Room:8<=f /\ f+960<=2^64) by (unfold f,Rows.frame,Return.sp in *;lia).
 assert (Slot:forall x,(f-8<=x<f \/ f+832<=x<f+864) -> State.writable (Return.store_policy e) x=true)
   by (intros x X;apply store_policy_spec;left;unfold span,f,Rows.frame,sp in *;lia).
 destruct (ScoreArgsNative.called (ScoreArgumentAccess.permissions (bias+pc) text f) (Return.store_policy e) bias pc f text
   Code Fit Size
   ltac:(intros j J;apply Bool.not_true_is_false;intro Wr;apply store_policy_spec in Wr;
     exact (Apart (bias+pc+Z.of_nat j) ltac:(unfold fits64 in Fit;lia) Wr))
   ltac:(intros j J;apply Permissions.within_spec;lia) Room Dest
   ltac:(intros x X;eapply RegionAccess.byte_region;[left;reflexivity|lia])
   ltac:(eapply RegionAccess.byte_region;[right;left;reflexivity|lia])
   ltac:(intros x X;eapply RegionAccess.byte_region;[right;right;left;reflexivity|lia])
   ltac:(intros x X;apply Slot;lia) ltac:(intros x X;apply Slot;lia)
   s Text ltac:(rewrite IP;symmetry;apply Basics.w64_small;unfold fits64 in Fit;lia) Top)
   as (t & Run & PC & SP & Link & DI & SI & DX & CX & R8 & R9 & _ & L832 & L840 & L848 & L856 & Bytes).
 exists t;split;[exact Run|constructor].
 - exact PC.
 - cbv zeta;fold f;rewrite SI,Ptr,Basics.w64_small by lia;auto 10.
 - cbv zeta;fold f;rewrite L840,Ptr,Basics.w64_small by lia;auto 10.
 - intros x X;apply Bytes;unfold slots in X;lia.
Qed.

Lemma hash_to_scorer pol bias pc text e s : ScoreSetup.bound pol pc text -> placement e ->
 fits64 (bias+pc) (Z.of_nat(length text)) ->
 (forall x,bias+pc<=x<bias+pc+Z.of_nat(length text) -> ~writable e x) ->
 Machine.core.theory.Program.loaded s (bias+pc) text -> State.rip s=bias+pc+458 ->
 State.reg s State.RSP=Rows.frame e -> State.reg s State.R15=scratch e -> 0<=bias+ScoreSetup.callee pol<2^64 ->
 let f:=Rows.frame e in exists t,Access.run (ScoreArgumentAccess.permissions (bias+pc) text f) (store_policy e) 15 s=Some t /\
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
 try_call pol (frame+856)=Some(2^32+ScoreArgsNative.callee) /\
 try_call pol (frame+839)=None /\ try_call pol (frame+840)=None /\ try_call pol (frame+951)=None.
Proof. destruct pol;vm_compute;repeat split;reflexivity. Qed.

From Ed25519Simd.VerifyBatch Require DispatchAccess DispatchNative.
Module G:=Machine.core.Access.
Local Definition hash_call pol fetch_hole read_hole:=
 let text:=fixture pol in let o:=2^32+code_at pol in
 let data x:=if ((x=?frame+832) || (x=?frame+839))%bool then 1 else
   if Permissions.within (frame+704) 64 x then Bits.byte_of (1+(x-(frame+704))/8) ((x-(frame+704)) mod 8) else 0 in
 let s:=State.State (o+385) (fun g=>match g with State.RSP=>frame | State.RAX=>1 | _=>0 end)
   (fun _ _=>0) (fun _ _=>false) None None (ImageMemory.contents [(o+385,firstn 73 (skipn 385 text))] data) in
 let p:=DispatchAccess.hash_permissions o text frame in
 let guard:=G.Permissions (fun x=>(G.executable p x && negb(x=?fetch_hole))%bool)
   (fun x=>(G.readable p x && negb(x=?read_hole))%bool) in
 option_map (fun t=>(State.rip t,State.load 8 t (frame-8),
   map (fun j=>State.load 8 t (frame+704+8*Z.of_nat j)) (seq 0 8)))
   (G.run guard (State.Policy (fun x=>(Permissions.within (frame-8) 8 x || Permissions.within (frame+704) 64 x)%bool)) 12 s).

Example hash_call_masked_lengths pol :
 hash_call pol (-1) (frame+719)=Some(2^32+DispatchNative.callee,2^32+code_at pol+458,[1;0;0;0;0;0;0;8]) /\
 hash_call pol (-1) (frame+711)=None /\ hash_call pol (-1) (frame+767)=None /\
 hash_call pol (-1) (frame+839)=None /\ hash_call pol (2^32+code_at pol+457) (-1)=None.
Proof. destruct pol;vm_compute;repeat split;reflexivity. Qed.
