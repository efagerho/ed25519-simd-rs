(* The staging routine from its first instruction through RET: two LEAs
   advance the digit pointers to the round, then each operand is loaded and
   transposed into its rows, and the routine returns. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Policy ByteRanges.
From Machine.core.theory Require Import Symbolic SymbolicPacking.
From Machine.core.theory Require Permissions SysV.
From Machine Require Import sym.regions.MemoryGeometry.
From Ed25519Simd.StageRound Require ObjectBytes.
From Machine.core.theory Require Import SymbolicBlocks.
From Ed25519Simd.StageRound Require Import Audit Lanes Routes.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=ObjectBytes.symbol_bytes.

Definition prefix := Eval vm_compute in match decode_block 2 [(0,code)] 0 with Some ops=>ops | None=>[] end.
Definition epilogue := Eval vm_compute in match decode_block 2 [(0,code)] 2655 with Some ops=>ops | None=>[] end.
Lemma ends : decode_block 2 [(0,code)] 0=Some prefix /\ decode_block 2 [(0,code)] 2655=Some epilogue.
Proof. vm_compute;split;reflexivity. Qed.

Section Stage.
Variable c:state.
Hypothesis P:placement (rip c) (Z.of_nat(length code)) c.
Local Notation o:=(rip c).
Local Notation perm:=(access c o code).
Local Notation pol:=(policy c).
Definition row_range k x := reg c RDI+64*Z.of_nat (first_row k)<=x<reg c RDI+64*Z.of_nat (first_row k+columns k).

Theorem phase k u : loaded u o code -> rip u=w64(o+offset k 0) -> regs_kept c u ->
 exists t,G.run perm pol (8*steps k+route_steps k) u=Some t /\ rip t=w64(o+route_end k) /\ loaded t o code /\
 (forall g,g<>RAX -> g<>R11 -> reg t g=reg u g) /\ (forall x,~row_range k x -> byte t x=byte u x) /\
 forall col l,(col<columns k)%nat -> (l<8)%nat ->
  load 8 t (reg c RDI+64*Z.of_nat (first_row k+col)+8*Z.of_nat l)=entry_word c k l col.
Proof.
 intros Map PC K.
 destruct (phase_loads c P k 8 u ltac:(lia) Map PC K) as (v & Run & PCv & Mv & Gv & Bv & Lv).
 assert (Dv:reg v RDI=reg c RDI) by (rewrite Gv by discriminate;apply (k_rdi _ _ K)).
 assert (PCv':rip v=w64(o+route_start k)) by (rewrite PCv;destruct k;reflexivity).
 destruct (route_ok c P k v Mv PCv' Dv) as (t & Route & PCt & [Gt _] & Rows).
 assert (Inc:includes pol (row_policy c k)).
 { intros x X;cbn [row_policy policy writable] in *;rewrite GuardFacts.within_spec in *.
   pose proof (output_range _ _ _ P);destruct k;cbn [first_row columns Z.of_nat Pos.of_succ_nat Pos.succ Nat.add] in *;lia. }
 pose proof (Permissions.run_weaken perm perm (row_policy c k) pol _ Inc (fun x X=>X) (fun x X=>X) v t Route) as Route'.
 exists t;split;[exact (Permissions.run_append _ _ _ _ _ _ _ Run Route')|].
 split;[exact PCt|split;[exact (run_loaded _ _ _ _ _ _ _ Route' Mv (ro c P))|]].
 split;[intros g A B;rewrite Gt;apply Gv;assumption|split].
 - intros x X;rewrite (run_outside _ _ _ _ _ Route x),Bv;[reflexivity|].
   cbn [row_policy writable];apply Bool.not_true_iff_false;rewrite GuardFacts.within_spec;unfold row_range in X;
   rewrite Nat2Z.inj_add in X;lia.
 - intros col l Col L;destruct (Rows col l Col L) as (z & j & J & Src & E).
   replace (reg c RDI+64*Z.of_nat (first_row k+col)+8*Z.of_nat l) with (reg c RDI+8*(8*Z.of_nat (first_row k+col)+Z.of_nat l)) by lia.
   rewrite E,Lv by exact J;exact (source_loads c k u z j l col J Src).
Qed.
End Stage.

Lemma kept_phase c u t k : regs_kept c u -> (forall g,g<>RAX -> g<>R11 -> reg t g=reg u g) ->
 (forall x,~row_range c k x -> byte t x=byte u x) -> regs_kept c t.
Proof.
 intros [Kcx K8 Kdx Ksi Kdi Mem] G B;constructor;try (rewrite G by discriminate;assumption).
 intros x D;rewrite B;[apply Mem,D|];unfold row_range,destination in *;destruct k;cbn [first_row columns Z.of_nat Pos.of_succ_nat Pos.succ Nat.add] in *;lia.
Qed.

Lemma some_steps perm pol n s (post:state -> Prop) : (exists t,G.run perm pol n s=Some t /\ post t) ->
 exists k t,G.run perm pol k s=Some t /\ post t.
Proof. intros (t & R & H);exists n,t;exact (conj R H). Qed.
Ltac continue_with H := eapply (run_call _ _ _ _ _ _ _ (fun a A=>A) (fun x X=>X) (fun x X=>X) (some_steps _ _ _ _ _ H)).

Theorem native_return : native code.
Proof.
 intros c Map P.
 pose proof (fit c P) as Fit;pose proof (ro c P) as RO;pose proof (text c) as X.
 pose proof (digits_range _ _ _ P RCX (or_introl eq_refl)) as [[CL CH] _].
 pose proof (digits_range _ _ _ P R8 (or_intror eq_refl)) as [[RL RH] _].
 pose proof (pair_range _ _ _ P) as N9.
 assert (PC0:rip c=w64(rip c+0)) by (rewrite Z.add_0_r;symmetry;apply w64_rip).
 symbolic_on Map Fit RO X (proj1 ends).
 intros Run0 M0;match goal with |- exists k t,G.run _ _ k ?u=Some t /\ _ => rename u into s0 end.
 assert (K0:regs_kept c s0) by (constructor;[sym_eval;lia|sym_eval;lia|sym_eval;reflexivity..|intros x _;sym_eval;reflexivity]).
 assert (PC1:rip s0=w64(rip c+offset Odd 0)) by (sym_eval;reflexivity).
 assert (G0:forall g,g<>RCX -> g<>R8 -> reg s0 g=reg c g) by (intros g A B;sym_eval;reflexivity).
 assert (B0:forall x,byte s0 x=byte c x) by (intros x;sym_eval;reflexivity).
 clearbody s0;repeat match goal with S:=_:state |- _ => clear S end.
 continue_with (phase c P Odd s0 M0 PC1 K0);intros n1 t1 Run1 (PC2 & M1 & G1 & B1 & Rows1).
 continue_with (phase c P Base t1 M1 PC2 (kept_phase c s0 t1 Odd K0 G1 B1));intros n2 t2 Run2 (PC3 & M2 & G2 & B2 & Rows2).
 continue_with (phase c P Even t2 M2 PC3 (kept_phase c t1 t2 Base (kept_phase c s0 t1 Odd K0 G1 B1) G2 B2));
  intros n3 t3 Run3 (PC4 & M3 & G3 & B3 & Rows3).
 pose proof (return_range _ _ _ P) as [[SL SH] SD];pose proof (return_rsp _ _ _ P) as SR;unfold disjoint in SD.
 assert (SP3:reg t3 RSP=reg c RSP) by (rewrite G3,G2,G1,G0 by discriminate;reflexivity).
 assert (Ret:load 8 t3 (reg c RSP)=load 8 c (reg c RSP)).
 { apply load_ext;intros i I;rewrite B3,B2,B1,B0;[reflexivity|unfold row_range;cbn [first_row columns Z.of_nat Pos.of_succ_nat Pos.succ Nat.add];lia..]. }
 assert (Slot:forall x,reg c RSP<=x<reg c RSP+8 -> G.readable (access c (rip c) code) x=true)
   by (apply region;right;left;reflexivity).
 pose proof (output_range _ _ _ P) as [D0 D1].
 assert (Odd':forall col l,(col<columns Odd)%nat -> (l<8)%nat ->
   load 8 t3 (reg c RDI+64*Z.of_nat (first_row Odd+col)+8*Z.of_nat l)=entry_word c Odd l col).
 { intros col l Col L;rewrite <-(Rows1 col l Col L);apply load_ext;intros i I;rewrite B3,B2;[reflexivity|..];
   unfold row_range;cbn [first_row columns] in *;rewrite !Nat2Z.inj_add in *;cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;lia. }
 assert (Base':forall col l,(col<columns Base)%nat -> (l<8)%nat ->
   load 8 t3 (reg c RDI+64*Z.of_nat (first_row Base+col)+8*Z.of_nat l)=entry_word c Base l col).
 { intros col l Col L;rewrite <-(Rows2 col l Col L);apply load_ext;intros i I;rewrite B3;[reflexivity|];
   unfold row_range;cbn [first_row columns] in *;rewrite !Nat2Z.inj_add in *;cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;lia. }
 exists 2%nat.
 assert (PC5:rip t3=w64(rip c+2655)) by exact PC4.
 symbolic M3 Fit RO X (proj2 ends).
 - unfold SysV.returns_to;sym_eval;rewrite ?SP3;split;[first [reflexivity|exact Ret]|split;[first [reflexivity|f_equal;lia]|]].
   intros g Gs;apply SysV.saved_number in Gs;cbv [SysV.callee_saved In] in Gs;
   destruct Gs as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];sym_eval;rewrite G3,G2,G1,G0 by discriminate;reflexivity.
 - intros k col l Col L;sym_eval;destruct k;[apply Odd'|apply Base'|apply Rows3];assumption.
Qed.
