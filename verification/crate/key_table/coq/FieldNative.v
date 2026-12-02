(* The four field columns of a pass: 2dT, Y-X, Y+X and 2Z of the point at
   R12. Each column loads its operands and calls a decoder kernel; the
   kernel's lanes are the lane evaluator's, connected once per kernel. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Images.
From Machine.core.theory Require Import Symbolic.
From Machine.core.theory Require Permissions.
From Machine Require Import sym.assembly.Instructions.
From Machine Require sym.regions.Dependencies.
From Machine Require sym.assembly.KernelCalls.
From Ed25519Simd.Decode Require Kernels Power NativeProduct FieldLiterals DecoderBytes HelperBytes.
From Ed25519Simd.KeyTable Require ObjectBytes Fields.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=ObjectBytes.symbol_bytes.
Local Notation kernel:=NativeProduct.kernel.

Definition images:=[(ObjectBytes.address,code);(DecoderBytes.address,DecoderBytes.symbol_bytes);
 (HelperBytes.address,HelperBytes.symbol_bytes)].
Definition block off n : list BlockWalk.instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition product_setup := Eval vm_compute in block 124 14.
Lemma product_setup_at : decode_block 14 [(0,code)] 124=Some product_setup.
Proof. vm_compute;reflexivity. Qed.
Definition product_ticks:=(1+(length (Kernels.product kernel)+4)+1)%nat.
Lemma product_route : KernelCalls.traced product_ticks 3 images (ObjectBytes.address+254) []=
 Some(Kernels.product kernel,ObjectBytes.address+259,[]).
Proof. vm_compute;reflexivity. Qed.
Lemma product_encodable : forallb encodable (Kernels.product kernel)=true.
Proof. vm_compute;reflexivity. Qed.

Definition known i:=((i<?5) || ((28<=?i) && (i<?32)))%nat%bool.
Lemma carry_reads i : (i<5)%nat -> Dependencies.agreement (fun _ _=>false) (Kernels.carry kernel) known i=true.
Proof. intros N;destruct i as [|[|[|[|[|i]]]]];[vm_compute;reflexivity..|lia]. Qed.
Lemma known_spec i : known i=true <-> (i<5 \/ 28<=i<32)%nat.
Proof. unfold known;rewrite orb_true_iff,andb_true_iff,Nat.ltb_lt,Nat.leb_le,Nat.ltb_lt;lia. Qed.
Definition prefix f x y:=Instructions.run (fun _ _=>0) (Fields.prefix f) (Power.feed x y).
Lemma carried f x y load r : (forall i,known i=true -> r i=prefix f x y i) ->
 forall i,(i<5)%nat -> Instructions.run load (Kernels.carry kernel) r i=Fields.linear_result kernel f x y i.
Proof.
 intros R i N;unfold Fields.linear_result,Fields.linear_code;rewrite Instructions.run_app.
 apply (Dependencies.agreement_sound (fun _ _=>false) _ known);[discriminate|exact R|apply carry_reads,N].
Qed.
Lemma prefix_high f x y k : (k<4)%nat -> prefix f x y (28+k)=FieldLiterals.constant k.
Proof. intro K;do 4 (destruct k as [|k];[destruct f;reflexivity|]);lia. Qed.

Definition start f:=match f with Fields.Difference=>259 | Fields.Sum=>403 | Fields.Twice=>517 end.
Definition setup_length f:=match f with Fields.Difference=>20%nat | _=>15%nat end.
Definition site f:=match f with Fields.Difference=>398 | Fields.Sum=>512 | Fields.Twice=>617 end.
Definition saved_to f:=match f with Fields.Difference=>5 | Fields.Sum=>16 | Fields.Twice=>21 end%nat.
Definition source f:=match f with Fields.Twice=>640 | _=>320 end.
Definition difference_setup:=Eval vm_compute in block 259 20.
Definition sum_setup:=Eval vm_compute in block 403 15.
Definition twice_setup:=Eval vm_compute in block 517 15.
Definition linear_setup f:=match f with
 | Fields.Difference=>difference_setup | Fields.Sum=>sum_setup | Fields.Twice=>twice_setup end.
Lemma linear_setup_at f : decode_block (setup_length f) [(0,code)] (start f)=Some (linear_setup f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Definition carry_ticks:=(1+length (Kernels.carry kernel)+1)%nat.
Lemma carry_route f : KernelCalls.traced carry_ticks 3 images (ObjectBytes.address+site f) []=
 Some(Kernels.carry kernel,ObjectBytes.address+(site f+5),[]).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma carry_encodable : forallb encodable (Kernels.carry kernel)=true.
Proof. vm_compute;reflexivity. Qed.
(* Registers the carry leaves alone. *)
Definition reserved r:=((5<=?r) && (r<?10) || (16<=?r))%nat%bool.
Lemma reserved_spec r : reserved r=true <-> (5<=r<10 \/ 16<=r)%nat.
Proof. unfold reserved;rewrite orb_true_iff,andb_true_iff,Nat.leb_le,Nat.ltb_lt,Nat.leb_le;lia. Qed.
Lemma carry_keeps load r i : reserved i=true -> Instructions.run load (Kernels.carry kernel) r i=r i.
Proof.
 intro H;apply Dependencies.untouched;apply forallb_forall;intros op Member.
 assert (C:forallb (fun op=>negb(reserved(Instructions.destination op))) (Kernels.carry kernel)=true) by (vm_compute;reflexivity).
 apply (proj1(forallb_forall _ _) C) in Member;apply Bool.negb_true_iff,Nat.eqb_neq;intros Eq;rewrite Eq,H in Member;discriminate.
Qed.

(* A load from a linked image. *)
Lemma literal s base bs off : loaded s base bs -> 0<=off -> off+8<=Z.of_nat(length bs) ->
 load 8 s (base+off)=le_value (firstn 8 (skipn (Z.to_nat off) bs)).
Proof. intros Map L H;rewrite <-(load_loaded 8 s base (Z.to_nat off) bs Map) by lia;f_equal;lia. Qed.

Section Field.
Variables (bias pt stage:Z) (perm:G.permissions) (pol:policy).
Local Notation o:=(bias+ObjectBytes.address).
Local Notation h:=(bias+HelperBytes.address).
Hypotheses (ro:readonly bias images pol) (text:BlockAccess.executable (G.executable perm) bias images)
 (point:0<=pt /\ pt+1280<=2^64) (aligned:pt mod 64=0) (frame:0<=stage-24 /\ stage<2^64)
 (read_point:forall x,pt<=x<pt+1280 -> G.readable perm x=true)
 (read_constants:forall x,h+0xde0<=x<h+0xe00 -> G.readable perm x=true)
 (read_literals:forall x,o+2048<=x<o+2280 -> G.readable perm x=true)
 (read_slots:forall x,stage-24<=x<stage -> G.readable perm x=true)
 (write_slots:forall x,stage-24<=x<stage -> writable pol x=true).

Local Lemma builder c : images_ok bias images c ->
 loaded c o code /\ (0<=o /\ o+Z.of_nat(length code)<=2^64).
Proof. intro M;destruct (M _ _ (or_introl eq_refl)) as [Map Fit];exact (conj Map Fit). Qed.
Local Lemma helper c : images_ok bias images c ->
 loaded c h HelperBytes.symbol_bytes /\ (0<=h /\ h+Z.of_nat(length HelperBytes.symbol_bytes)<=2^64).
Proof. intro M;exact (M _ _ (or_intror (or_intror (or_introl eq_refl)))). Qed.
Local Lemma code_ro j : (j<length code)%nat -> writable pol (o+Z.of_nat j)=false.
Proof. apply (ro _ _ (or_introl eq_refl)). Qed.
Local Lemma code_x j : (j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true.
Proof. apply (text _ _ (or_introl eq_refl)). Qed.
Local Lemma slots a : stage-8*Z.of_nat 3<=a -> a+8<=stage -> G.span_ok (G.readable perm) a 8=true.
Proof. intros L H;apply (span_range _ (stage-24) stage);[exact read_slots|lia..]. Qed.

Definition coordinate c j i:=load 8 c (pt+960+64*Z.of_nat i+8*Z.of_nat j).

Lemma product_column c : images_ok bias images c -> rip c=w64(o+124) -> reg c R12=pt -> reg c RSP=stage ->
 exists k t,G.run perm pol k c=Some t /\ rip t=w64(o+259) /\ KernelCalls.kept stage 3 c t /\ reg t RSP=stage /\
 forall j,(forall i,(i<5)%nat -> lane t i j=Power.apply_kernel kernel Kernels.Multiply (coordinate c j) Fields.two_d i) /\
 (forall i,(i<4)%nat -> lane t (28+i) j=FieldLiterals.constant i).
Proof.
 intros M PC R12 SP;destruct (builder c M) as [Map Fit];destruct (helper c M) as [Help HFit].
 assert (Len:Z.of_nat(length code)=2280) by reflexivity.
 let delta:=eval vm_compute in (ObjectBytes.address-HelperBytes.address) in
 assert (Helper:HelperBytes.address=ObjectBytes.address-delta) by reflexivity.
 assert (HLen:Z.of_nat(length HelperBytes.symbol_bytes)=3656) by reflexivity.
 symbolic_on Map Fit code_ro code_x product_setup_at.
 intros Setup _.
 match goal with |- exists k t,G.run perm pol k ?u=Some t /\ _ => rename u into e end.
 assert (Me:images_ok bias images e) by exact (images_after _ _ _ _ _ _ ro M (Permissions.run_erases _ _ _ _ _ Setup)).
 assert (IPe:rip e=w64(bias+(ObjectBytes.address+254))) by (sym_eval;lia).
 destruct (KernelCalls.traced_run perm pol bias images stage 3 ro text ltac:(cbn;lia) slots
   ltac:(intros x X;apply write_slots;cbn in X;lia) _ _ _ _ _ _ e product_route product_encodable Me
   IPe ltac:(cbn;lia) ltac:(unfold KernelCalls.R.pointer;cbn;sym_eval;lia) I)
   as (t & Call & End & Top & _ & Keep & Lanes).
 exists product_ticks,t;split;[exact Call|split;[rewrite End,?w64_small by lia;ring|split]].
 { eapply KernelCalls.kept_trans;[|exact Keep];repeat split;intros;sym_eval;reflexivity. }
 split;[rewrite Top;unfold KernelCalls.R.pointer;cbn;lia|intro j].
 assert (Literal:forall k,(k<5)%nat -> lane e (5+k) j=Fields.two_d k).
 { intros k K;do 5 (destruct k as [|k];[cbn [Nat.add];sym_eval;rewrite (literal _ _ _ _ Map) by lia;vm_compute;reflexivity|]);lia. }
 assert (Constant:forall k,(k<4)%nat -> lane e (28+k) j=FieldLiterals.constant k).
 { intros k K;do 4 (destruct k as [|k];[cbn [Nat.add];sym_eval;
     match goal with |- load 8 c ?a=FieldLiterals.constant ?n =>
       replace a with (h+(0xde0+8*Z.of_nat n)) by (rewrite Helper;lia) end;
     rewrite (literal _ _ _ _ Help) by lia;vm_compute;reflexivity|]);lia. }
 split.
 - intros i I;rewrite (Lanes (fun _ _=>0));apply NativeProduct.lane_product;[|exact Constant|exact I].
   intros k K;split;[|exact (Literal k K)].
   do 5 (destruct k as [|k];[sym_eval;unfold vload,coordinate;f_equal;lia|]);lia.
 - intros i I;rewrite (Lanes (fun _ _=>0)).
   destruct ((proj2 NativeProduct.multiplication) (fun _ _=>0) (fun _ _=>0) (fun r=>lane e r j) (fun r=>lane e r j)
     (fun _ _=>eq_refl)) as [_ High].
   change (Kernels.product kernel) with (Kernels.body kernel Kernels.Multiply);rewrite High by lia;apply Constant,I.
Qed.

Definition row c j off i:=vload c (pt+off+64*Z.of_nat i) j.
(* Two lane expressions of the same reads. *)
Local Ltac meet c j Constants :=
 lazymatch goal with
 | |- vpsubq _ _=vpsubq _ _ => f_equal;meet c j Constants
 | |- vpaddq _ _=vpaddq _ _ => f_equal;meet c j Constants
 | |- vload _ _ _=vload _ _ _ => f_equal;lia
 | |- lane c ?r j=_ => let k:=eval vm_compute in (r-28)%nat in
     transitivity (lane c (28+k) j);[reflexivity|rewrite (Constants j k) by lia;vm_compute;reflexivity]
 | |- _ => reflexivity
 end.

Lemma linear_column f c : images_ok bias images c -> rip c=w64(o+start f) -> reg c R12=pt -> reg c RSP=stage ->
 (forall j k,(k<4)%nat -> lane c (28+k) j=FieldLiterals.constant k) ->
 exists k t,G.run perm pol k c=Some t /\ rip t=w64(o+(site f+5)) /\ KernelCalls.kept stage 3 c t /\ reg t RSP=stage /\
 forall j,(forall i,(i<5)%nat -> lane t i j=Fields.linear_result kernel f (row c j (source f)) (row c j 0) i) /\
 (forall i,(i<5)%nat -> lane t (saved_to f+i) j=lane c i j) /\
 (forall r,reserved r=true -> (r<saved_to f \/ saved_to f+5<=r)%nat -> lane t r j=lane c r j).
Proof.
 intros M PC R12 SP Constants;destruct (builder c M) as [Map Fit];destruct (helper c M) as [Help HFit].
 assert (Len:Z.of_nat(length code)=2280) by reflexivity.
 destruct f;cbn [start site saved_to source] in *;
 [symbolic_on Map Fit code_ro code_x (linear_setup_at Fields.Difference)
 |symbolic_on Map Fit code_ro code_x (linear_setup_at Fields.Sum)
 |symbolic_on Map Fit code_ro code_x (linear_setup_at Fields.Twice)].
 all: intros Setup _.
 all: match goal with |- exists k t,G.run perm pol k ?u=Some t /\ _ => rename u into e end.
 all: assert (Me:images_ok bias images e) by exact (images_after _ _ _ _ _ _ ro M (Permissions.run_erases _ _ _ _ _ Setup)).
 all: match goal with |- context [rip _=o+(?n+5)] =>
   assert (IPe:rip e=w64(bias+(ObjectBytes.address+n))) by (sym_eval;lia) end.
 1: pose proof (carry_route Fields.Difference) as Route.
 2: pose proof (carry_route Fields.Sum) as Route.
 3: pose proof (carry_route Fields.Twice) as Route.
 all: cbn [site] in Route.
 all: destruct (KernelCalls.traced_run perm pol bias images stage 3 ro text ltac:(cbn;lia) slots
   ltac:(intros x X;apply write_slots;cbn in X;lia) _ _ _ _ _ _ e Route carry_encodable Me
   IPe ltac:(cbn;lia) ltac:(unfold KernelCalls.R.pointer;cbn;sym_eval;lia) I)
   as (t & Call & End & Top & _ & Keep & Lanes).
 all: exists carry_ticks,t;split;[exact Call|split;[rewrite End,?w64_small by lia;ring|split;
   [eapply KernelCalls.kept_trans;[|exact Keep];repeat split;intros;sym_eval;reflexivity|]]].
 all: split;[rewrite Top;unfold KernelCalls.R.pointer;cbn;lia|intro j].
 all: match goal with |- context [Fields.linear_result kernel ?f ?x ?y] =>
   assert (Values:forall r,(r<5)%nat -> lane e r j=prefix f x y r) end;
   [intros r R;do 5 (destruct r as [|r];[cbn [Nat.add];sym_eval;unfold prefix;cbn [Fields.prefix flat_map seq app
     Instructions.run Instructions.put Nat.eqb Instructions.destination Instructions.bits Instructions.operand_bits
     Step.vbin_lane Instructions.Add Instructions.Sub Power.feed Kernels.constant Nat.ltb Nat.leb Nat.sub Nat.add source];
     unfold row;meet c j Constants|]);lia|].
 all: split;[intros i I;rewrite (Lanes (fun _ _=>0));apply carried;[|exact I];intros r R|split].
 all: first
  [apply known_spec in R;destruct R as [Low|R];[apply Values,Low|];replace r with (28+(r-28))%nat by lia;
   rewrite prefix_high by lia;transitivity (lane c (28+(r-28)) j);[sym_eval;reflexivity|apply Constants;lia]
  |intros i I;rewrite (Lanes (fun _ _=>0)),carry_keeps by (apply reserved_spec;lia);
   do 5 (destruct i as [|i];[cbn [Nat.add];sym_eval;reflexivity|]);lia
  |intros r R Away;apply reserved_spec in R;rewrite (Lanes (fun _ _=>0)),carry_keeps by (apply reserved_spec;lia);
   sym_eval;reflexivity].
Qed.

Hypothesis apart:pt+1280<=stage-24 \/ stage<=pt.
Local Lemma same_row c t : KernelCalls.kept stage 3 c t -> forall j off i,(j<8)%nat -> 0<=off -> off+64*Z.of_nat i+64<=1280 ->
 row t j off i=row c j off i.
Proof.
 intros (_ & _ & _ & _ & B) j off i J L H;unfold row,vload;apply load_ext;intros k K;apply B.
 cbn [Z.of_nat Pos.of_succ_nat] in *;destruct apart;lia.
Qed.
Local Lemma same_coordinate c t : KernelCalls.kept stage 3 c t -> forall j i,(j<8)%nat -> (i<5)%nat -> coordinate t j i=coordinate c j i.
Proof.
 intros (_ & _ & _ & _ & B) j i J I;unfold coordinate;apply load_ext;intros k K;apply B.
 cbn [Z.of_nat Pos.of_succ_nat] in *;destruct apart;lia.
Qed.

(* The four field columns of a pass: 2dT, Y-X, Y+X and 2Z of the point at R12. *)
Theorem fields c : images_ok bias images c -> rip c=w64(o+124) -> reg c R12=pt -> reg c RSP=stage ->
 exists k t,G.run perm pol k c=Some t /\ rip t=w64(o+622) /\ KernelCalls.kept stage 3 c t /\ reg t RSP=stage /\
 forall j i,(j<8)%nat -> (i<5)%nat ->
 lane t (5+i) j=Power.apply_kernel kernel Kernels.Multiply (coordinate c j) Fields.two_d i /\
 lane t (16+i) j=Fields.linear_result kernel Fields.Difference (row c j 320) (row c j 0) i /\
 lane t (21+i) j=Fields.linear_result kernel Fields.Sum (row c j 320) (row c j 0) i /\
 lane t i j=Fields.linear_result kernel Fields.Twice (row c j 640) (row c j 0) i.
Proof.
 intros M PC P SP.
 destruct (product_column c M PC P SP) as (k1 & t1 & Run1 & PC1 & Keep1 & SP1 & L1).
 assert (M1:images_ok bias images t1) by exact (images_after _ _ _ _ _ _ ro M (Permissions.run_erases _ _ _ _ _ Run1)).
 assert (G1:reg t1 R12=pt) by (destruct Keep1 as [G _];rewrite G by discriminate;exact P).
 destruct (linear_column Fields.Difference t1 M1 PC1 G1 SP1 (fun j=>proj2 (L1 j))) as (k2 & t2 & Run2 & PC2 & Keep2 & SP2 & L2).
 assert (M2:images_ok bias images t2) by exact (images_after _ _ _ _ _ _ ro M1 (Permissions.run_erases _ _ _ _ _ Run2)).
 assert (G2:reg t2 R12=pt) by (destruct Keep2 as [G _];rewrite G by discriminate;exact G1).
 assert (C2:forall j k,(k<4)%nat -> lane t2 (28+k) j=FieldLiterals.constant k).
 { intros j k K;destruct (L2 j) as (_ & _ & Other);rewrite Other by (try apply reserved_spec;cbn;lia);apply (L1 j),K. }
 destruct (linear_column Fields.Sum t2 M2 PC2 G2 SP2 C2) as (k3 & t3 & Run3 & PC3 & Keep3 & SP3 & L3).
 assert (M3:images_ok bias images t3) by exact (images_after _ _ _ _ _ _ ro M2 (Permissions.run_erases _ _ _ _ _ Run3)).
 assert (G3:reg t3 R12=pt) by (destruct Keep3 as [G _];rewrite G by discriminate;exact G2).
 assert (C3:forall j k,(k<4)%nat -> lane t3 (28+k) j=FieldLiterals.constant k).
 { intros j k K;destruct (L3 j) as (_ & _ & Other);rewrite Other by (try apply reserved_spec;cbn;lia);apply C2,K. }
 destruct (linear_column Fields.Twice t3 M3 PC3 G3 SP3 C3) as (k4 & t & Run4 & PC4 & Keep4 & SP4 & L4).
 exists (k1+(k2+(k3+k4)))%nat,t;split.
 { eapply Permissions.run_append;[exact Run1|];eapply Permissions.run_append;[exact Run2|].
   eapply Permissions.run_append;[exact Run3|exact Run4]. }
 split;[exact PC4|split;[eapply KernelCalls.kept_trans;[exact Keep1|];eapply KernelCalls.kept_trans;[exact Keep2|];
   eapply KernelCalls.kept_trans;[exact Keep3|exact Keep4]|split;[exact SP4|]]].
 assert (R2:forall j off i,(j<8)%nat -> 0<=off -> off+64*Z.of_nat i+64<=1280 -> row t2 j off i=row c j off i).
 { intros j off i J L H;rewrite (same_row _ _ Keep2 j off i J L H);exact (same_row _ _ Keep1 j off i J L H). }
 assert (R3:forall j off i,(j<8)%nat -> 0<=off -> off+64*Z.of_nat i+64<=1280 -> row t3 j off i=row c j off i).
 { intros j off i J L H;rewrite (same_row _ _ Keep3 j off i J L H);exact (R2 j off i J L H). }
 intros j i J I;destruct (L4 j) as (T4 & S4 & O4);destruct (L3 j) as (T3 & S3 & O3);
 destruct (L2 j) as (T2 & S2 & O2);destruct (L1 j) as [T1 _].
 split;[|split;[|split]].
 - rewrite O4,O3,S2,T1 by (try apply reserved_spec;cbn;lia);reflexivity.
 - rewrite O4,S3,T2 by (try apply reserved_spec;cbn;lia).
   unfold Fields.linear_result;apply Instructions.run_ext;[reflexivity|].
   intro r;unfold Power.feed;destruct (Kernels.constant r);[reflexivity|].
   destruct (Nat.ltb_spec r 5);[apply (same_row _ _ Keep1);lia|].
   destruct (Nat.ltb_spec r 10);[apply (same_row _ _ Keep1);lia|reflexivity].
 - rewrite S4,T3 by lia.
   unfold Fields.linear_result;apply Instructions.run_ext;[reflexivity|].
   intro r;unfold Power.feed;destruct (Kernels.constant r);[reflexivity|].
   destruct (Nat.ltb_spec r 5);[apply R2;lia|].
   destruct (Nat.ltb_spec r 10);[apply R2;lia|reflexivity].
 - rewrite T4 by exact I.
   unfold Fields.linear_result;apply Instructions.run_ext;[reflexivity|].
   intro r;unfold Power.feed;destruct (Kernels.constant r);[reflexivity|].
   destruct (Nat.ltb_spec r 5);[apply R3;lia|].
   destruct (Nat.ltb_spec r 10);[apply R3;lia|reflexivity].
Qed.
End Field.
