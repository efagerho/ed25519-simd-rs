(* Functional and memory contract of the native encoded-point screen. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Memory Program Images BranchTree.
From Machine.core.theory Require Permissions BlockAccess Octets.
From Curve25519.group Require PointWords.
From Ed25519Simd.VerifyBatch Require PointBytes Digest Policy.
From Ed25519 Require Simd0376.
From Curve25519.group Require Import PointAdmission.
Import ListNotations. Local Open Scope Z_scope.
Module G := Machine.core.Access.

Local Definition images := [(0,PointBytes.symbol_bytes)].
Local Definition code := Eval vm_compute in
 match build 40 images (fun _=>false) 0 with Some path=>path | None=>End end.

Definition qword s off := load 8 s (w64 (reg s RDI+off)).
Definition encoded s := PointWords.pack (qword s 0) (qword s 8) (qword s 16) (qword s 24).

Definition returned s t :=
 rip t=load 8 s (reg s RSP) /\ reg t RSP=w64(reg s RSP+8) /\
 (forall a,byte t a=byte s a) /\ (forall z j,lane t z j=lane s z j) /\ (forall k j,kbit t k j=kbit s k j) /\
 (forall r,r<>RAX -> r<>RDX -> r<>RSP -> reg t r=reg s r).

Local Lemma zero_cmp x y : 0<=x<2^64 -> 0<=y<2^64 ->
 ((x-y) mod 2^64 =? 0)=(x=?y).
Proof.
 intros X Y;destruct(Z.eqb_spec x y) as [->|N];[rewrite Z.sub_diag;reflexivity|].
 apply Z.eqb_neq;intro E;apply Z.mod_divide in E as [k E];[lia|discriminate].
Qed.

Local Lemma shift_sign x : trunc 64 (Z.shiftl x 1) = 2*(x mod 2^63).
Proof.
 unfold trunc;rewrite Z.shiftl_mul_pow2 by lia.
 change (2^64) with (2^63*2);rewrite Z.mul_mod_distr_r by lia;ring.
Qed.

Local Ltac core_reduce :=
 cbv beta iota zeta delta [exec alu_result writes_result holds option_map width_bits
   tuple ea disp_value reg rip set_reg set_flags with_pc gprs pc zf cf
   load byte mem vecs kmasks G.operand_reads].

Local Ltac regs_reduce :=
 repeat match goal with
 | |- context [gpr_eqb ?g ?h] =>
   is_constructor g;is_constructor h;
   let b:=eval vm_compute in (gpr_eqb g h) in change (gpr_eqb g h) with b;cbv beta iota
 end.

Local Ltac operand R SP :=
 unfold Permissions.data_allowed;core_reduce;regs_reduce;
 repeat rewrite Z.add_0_r;repeat rewrite Z.mul_1_r;
 solve [intros ? ? []|apply Permissions.single_span;
   first [exact SP|apply R;simpl;tauto|let E:=fresh in pose proof (R 0 (or_introl eq_refl)) as E;rewrite Z.add_0_r in E;exact E]].

Local Lemma choose_yes r w o after target cc yes no s Q :
 holds cc s=Some true -> pre r w o yes (with_pc s (o+target)) Q ->
 pre r w o (Branch after target cc yes no) s Q.
Proof. intros H;cbn [pre];now rewrite H. Qed.
Local Lemma choose_no r w o after target cc yes no s Q :
 holds cc s=Some false -> pre r w o no (with_pc s (o+after)) Q ->
 pre r w o (Branch after target cc yes no) s Q.
Proof. intros H;cbn [pre];now rewrite H. Qed.

Local Lemma trunc64 x : trunc 64 x = w64 x. Proof. reflexivity. Qed.
Local Lemma shift_doubled x : w64 (2*(x mod 2^63))=2*(x mod 2^63).
Proof. apply w64_small;pose proof (Z.mod_pos_bound x (2^63) ltac:(lia));lia. Qed.

Local Ltac numeral x := lazymatch x with Z0=>idtac|Zpos _=>idtac|Zneg _=>idtac end.
Local Ltac bounds := first [assumption|apply w64_range|
 lazymatch goal with |- 0 <= ?a < ?b => numeral a;split;vm_compute;congruence end].
Local Ltac fold_constants H :=
 match type of H with
 | context [gpr_eqb ?g ?r] =>
   is_constructor g;is_constructor r;let b:=eval vm_compute in (gpr_eqb g r) in
   change (gpr_eqb g r) with b in H;cbv beta iota in H
 | context [w64 ?x] => numeral x;let v:=eval vm_compute in (w64 x) in change (w64 x) with v in H
 | context [trunc ?b ?x] => numeral x;numeral b;let v:=eval vm_compute in (trunc b x) in change (trunc b x) with v in H
 | context [?x mod ?m] => numeral x;idtac;let v:=eval vm_compute in (x mod m) in change (x mod m) with v in H
 end.
Local Ltac condition H A B C D :=
 cbv beta iota zeta delta [holds reg rip set_reg set_flags with_pc gprs pc zf cf load byte mem option_map] in H;
 repeat first [progress fold_constants H|rewrite Z.add_0_r in H|rewrite Z.mul_1_r in H
 |rewrite A in H|rewrite B in H|rewrite C in H|rewrite D in H
 |rewrite Z.land_diag in H|rewrite Z.lxor_nilpotent in H|rewrite shift_sign in H
 |rewrite trunc64 in H|rewrite w64_idem in H|rewrite shift_doubled in H
 |rewrite w64_small in H by solve [bounds]|rewrite Z.mod_small in H by solve [bounds]
 |rewrite zero_cmp in H by solve [bounds] ];
 match type of H with Some ?x=Some ?y =>
 let E:=fresh in assert(E:x=y) by congruence;clear H;rename E into H end.
Local Ltac follow R SP A B C D :=
 lazymatch goal with
 | |- pre _ _ _ (Next ?o ?i _) _ _ =>
   split;[operand R SP|];core_reduce;change (1 mod 64 =? 0) with false; cbv beta iota;follow R SP A B C D
 | |- pre _ _ _ (Branch _ _ ?cc _ _) ?st _ =>
   let H:=fresh "flag" in let v:=fresh "taken" in
   assert (H:exists b,holds cc st=Some b) by (eexists;reflexivity);
   destruct H as [v H];destruct v;
   [eapply choose_yes;[exact H|]|eapply choose_no;[exact H|]];
   condition H A B C D; follow R SP A B C D
 | |- pre _ _ _ End _ _ => cbn [pre]
 end.

Local Lemma physical read writes origin s a b c d :
 (forall off, In off [0;8;16;24] -> G.span_ok read (w64(reg s RDI+off)) 8=true) ->
 G.span_ok read (reg s RSP) 8=true ->
 qword s 0=a -> qword s 8=b -> qword s 16=c -> qword s 24=d ->
 pre read writes origin code s (fun t=>returned s t /\
 (reg t RAX=1 <-> ~PointWords.bad a b c (d mod 2^63)) /\ (reg t RAX=0 \/ reg t RAX=1)).
Proof.
 destruct s as [ip regs vec masks zero carry ram].
 intros R SP A B C D.
 assert(Range:forall off,0<=qword (State ip regs vec masks zero carry ram) off<2^64)
   by (intros;apply load8_range).
 pose proof (Range 0) as Ra;rewrite A in Ra. pose proof (Range 8) as Rb;rewrite B in Rb.
 pose proof (Range 16) as Rc;rewrite C in Rc. pose proof (Range 24) as Rd;rewrite D in Rd. clear Range.
 cbv beta iota zeta delta [qword reg gprs load byte mem] in A,B,C,D.
 rewrite Z.add_0_r in A.
 unfold code.
 follow R SP A B C D.
 all: split.
 all: try (unfold returned;split;[apply w64_small,load8_range|split;[apply w64_idem|]];
   split;[intro;reflexivity|split;[intros ? ?;reflexivity|split;[intros ? ?;reflexivity|]]];
   intros g H1 H2 H3;destruct g;congruence || reflexivity).
 all: regs_reduce; repeat rewrite Z.lxor_nilpotent; change (trunc 32 0) with 0; change (trunc 32 1) with 1.
 all: match goal with |- (?x=1 <-> _) /\ _ => first [change x with 1|change x with 0] end.
 all: split;[|auto];clear R SP A B C D.
 all: repeat match goal with
 | H:negb _ = true |- _ => apply negb_true_iff in H
 | H:negb _ = false |- _ => apply negb_false_iff in H
 | H:(_ || _)%bool=false |- _ => apply orb_false_iff in H;destruct H
 | H:(_ || _)%bool=true |- _ => apply orb_true_iff in H;destruct H
 | H:(_ =? _)=true |- _ => apply Z.eqb_eq in H
 | H:(_ =? _)=false |- _ => apply Z.eqb_neq in H
 | H:(_ <? _)=true |- _ => apply Z.ltb_lt in H
 | H:(_ <? _)=false |- _ => apply Z.ltb_ge in H
 end.
 all: pose proof (Z.mod_pos_bound d (2^63) ltac:(lia)) as Rh;
   set (h:=d mod 2^63) in *.
 all: repeat match goal with H:context[(2*?x) mod 2^64] |- _ =>
   rewrite (Z.mod_small (2*x) (2^64) ltac:(lia)) in H end.
 all: unfold PointWords.bad;abstract (intuition lia).
Qed.

(* Classify exactly the 32 bytes supplied by the caller. The only additional
   data read is the return word. No instruction may store a byte. *)
Definition permissions origin ptr sp := G.Permissions
 (Permissions.within origin (Z.of_nat (length PointBytes.symbol_bytes)))
 (fun x=>Permissions.within ptr 32 x || Permissions.within sp 8 x).
Definition no_writes := State.Policy (fun _=>false).

Local Lemma encoded_input s : reg s RDI+32<=2^64 ->
 encoded s=Signature.little_endian (Policy.octets (byte s) (reg s RDI) 32).
Proof.
 intro P;rewrite Digest.read_octets by (intro;apply Z.mod_pos_bound;lia).
 unfold encoded,qword,PointWords.pack,load.
 set (a:=reg s RDI) in *;assert (A:0<=a) by apply (proj1 (w64_range _)).
 repeat rewrite w64_small by lia.
 rewrite (Octets.read_le_split 8 24), (Octets.read_le_split 8 16), (Octets.read_le_split 8 8).
 change (Z.of_nat 8) with 8;replace (a+8+8) with (a+16) by ring;
 replace (a+16+8) with (a+24) by ring;rewrite Z.add_0_r;ring.
Qed.

Theorem classify origin s :
 loaded s origin PointBytes.symbol_bytes ->
 0<=origin /\ origin+Z.of_nat(length PointBytes.symbol_bytes)<=2^64 ->
 rip s=w64 origin -> reg s RDI+32<=2^64 -> reg s RSP+8<=2^64 ->
 exists n t,G.run (permissions origin (reg s RDI) (reg s RSP)) no_writes n s=Some t /\
 returned s t /\ reg t RAX=Z.b2z (Simd0376.admittedb
   (Signature.little_endian (Policy.octets (byte s) (reg s RDI) 32))).
Proof.
 intros Map Fit PC Ptr Stack.
 set (p:=permissions origin (reg s RDI) (reg s RSP)).
 assert (DI:0<=reg s RDI) by apply (proj1 (w64_range _)).
 assert (SP:0<=reg s RSP) by apply (proj1 (w64_range _)).
 assert (Four:forall off,In off [0;8;16;24] ->
   G.span_ok (G.readable p) (w64(reg s RDI+off)) 8=true).
 { intros off I;assert (0<=off<=24) by (destruct I as [<-|[<-|[<-|[<-|[]]]]];lia).
   rewrite w64_small by lia. eapply Permissions.span_weaken with (small:=Permissions.within (reg s RDI) 32).
   - intros x X;apply orb_true_iff;now left.
   - apply Permissions.span_within;lia. }
 assert (Ret:G.span_ok (G.readable p) (reg s RSP) 8=true).
 { eapply Permissions.span_weaken with (small:=Permissions.within (reg s RSP) 8).
   - intros x X;apply orb_true_iff;now right.
   - apply Permissions.span_within;lia. }
 pose proof (physical _ no_writes origin _ _ _ _ _ Four Ret eq_refl eq_refl eq_refl eq_refl) as Check.
 assert (RO:readonly origin images no_writes) by (apply one_readonly;reflexivity).
 assert (X:BlockAccess.executable (G.executable p) origin images).
 { apply BlockAccess.one_executable;intros j J;apply Permissions.within_spec;lia. }
 destruct (BranchTree.sound p no_writes origin images (fun _=>false) RO X
   40 0 code s _ ltac:(vm_compute;reflexivity) (one_image _ _ Map Fit)
   ltac:(now rewrite Z.add_0_r) Check) as (n & t & Run & Frame & Verdict & Bit).
 exists n,t;split;[exact Run|split;[exact Frame|]].
 rewrite <-encoded_input by exact Ptr.
 pose proof (PointWords.word_screen (qword s 0) (qword s 8) (qword s 16) (qword s 24)
   (load8_range _ _) (load8_range _ _) (load8_range _ _) (load8_range _ _)) as Spec.
 fold (encoded s) in Spec. rewrite <-Spec,<-Simd0376.admittedb_spec in Verdict.
 destruct (Simd0376.admittedb (encoded s)),Bit;cbn [Z.b2z] in *;intuition congruence.
Qed.
