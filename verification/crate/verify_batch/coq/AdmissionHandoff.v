(* The strict wrapper executes from Rust's symbol to the cofactored symbol.
   The loop and stack accesses have separate store policies. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Images Memory.
From Machine.core.theory Require Permissions BlockAccess Policy.
From Ed25519Simd.VerifyBatch Require Import AdmissionLoop.
From Ed25519Simd.VerifyBatch Require AdmissionCall AdmissionFrame StrictBytes ZipBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Section Entry.
Variables (bias:Z) (s:state).
Let sp:=top s.
Let code:=StrictBytes.symbol_bytes.
Definition phases:=[BlockAccess.text_only (base bias) code;perms bias s;AdmissionFrame.exit_access (base bias) sp].
Definition permissions:=Permissions.union phases.
Definition policy:=State.Policy (fun x=>Permissions.within (sp-32) 32 x || Permissions.within (start s) (40*total s) x).
Lemma writable_region x : writable policy x=true <-> private_stack s x \/ array s x.
Proof. unfold private_stack,array,policy,sp;cbn [writable];rewrite orb_true_iff,!Permissions.within_spec;intuition lia. Qed.
Hypothesis L:layout bias s.
Hypothesis RO:readonly bias AdmissionCall.images policy.
Theorem execute :
 images_ok bias AdmissionCall.images s -> rip s=w64(base bias) -> 0<total s ->
 exists n t,G.run permissions policy n s=Some t /\ rip t=w64(bias+ZipBytes.address) /\
 (forall g,g<>RAX -> g<>R10 -> g<>R11 -> reg t g=reg s g) /\
 descriptor_words bias s (Z.to_nat(total s)) t.
Proof.
 intros Im PC Live;destruct (Im _ _ (or_introl eq_refl)) as [Map Fit].
 assert (St:Machine.core.theory.Policy.includes policy (AdmissionFrame.stack_policy sp)).
 { intros x X;apply writable_region;left;apply Permissions.within_spec in X;unfold private_stack;fold sp;lia. }
 assert (Loop:Machine.core.theory.Policy.includes policy (writes s)).
 { intros x X;apply writable_region;change (Permissions.within (sp-32) 8 x || Permissions.within (start s) (40*total s) x=true) in X.
   apply orb_true_iff in X as [X|X];apply Permissions.within_spec in X;[left;unfold private_stack;fold sp;lia|now right]. }
 assert (Code:forall j,(j<length code)%nat -> writable (AdmissionFrame.stack_policy sp) (base bias+Z.of_nat j)=false).
 { intros j J;apply Bool.not_true_is_false;intro X;apply St in X;
   change (writable policy (bias+StrictBytes.address+Z.of_nat j)=true) in X;
   rewrite (RO _ _ (or_introl eq_refl) j J) in X;discriminate. }
 destruct (AdmissionFrame.enter bias s Map Fit Code PC Live (stack_fit _ _ L))
   as (a & u & A & At & Stack & Row & Count & Kept & Memory).
 pose proof (Permissions.run_erases _ _ _ _ _ A) as Raw.
 pose proof (Policy.run_weaken _ _ St _ _ _ Raw) as Wide.
 assert (Outside:forall x,~private_stack s x -> byte u x=byte s x).
 { intros x H;rewrite (Policy.run_confined _ _ _ _ Raw x);[reflexivity|].
   apply Bool.not_true_is_false;intro W;apply Permissions.within_spec in W;apply H;unfold private_stack,top in *;lia. }
 assert (Words:descriptor_words bias s O u).
 { intros i f I F;change (word_at s u i f=word_at s s i f);apply load_ext;intros j J;apply Outside;intro Bad;
   apply (separate_array _ _ L _ Bad);unfold fields in F;unfold addr,array;
   destruct F as [<-|[<-|[<-|[<-|[<-|[]]]]]];lia. }
 assert (Bound:0<=total s<2^64) by apply w64_range.
 destruct (rows bias s L u (Z.to_nat(total s)) O u ltac:(lia) ltac:(lia)
   (images_after _ _ _ _ _ _ RO Im Wide) ltac:(intros x Q _;apply Outside,Q) Words At Stack
   ltac:(unfold addr;cbn [Z.of_nat];rewrite Z.mul_0_r,Z.add_0_r;exact Row)
   ltac:(rewrite Z2Nat.id by lia;exact Count) ltac:(intros g A1 B C D E;reflexivity))
   as (b & v & B & End & Top & Saved & All).
 pose proof (Permissions.run_erases _ _ _ _ _ B) as Body.
 pose proof (images_after _ _ _ _ _ _ RO (images_after _ _ _ _ _ _ RO Im Wide)
   (Policy.run_weaken _ _ Loop _ _ _ Body)) as ImV.
 destruct (ImV _ _ (or_introl eq_refl)) as [LastMap _].
 destruct (AdmissionFrame.leave bias sp v LastMap Fit End Top ltac:(pose proof(stack_fit _ _ L);unfold sp,top in *;pose proof(w64_range(gprs s RSP));fold (reg s RSP) in *;lia))
  as (c & t & C & PCt & LastSP & DI & DX & Others & Bytes).
 assert (Slots:forall a,sp-16<=a -> a+8<=sp -> load 8 v a=load 8 u a).
 { intros x Low High;eapply (Policy.load_after _ _ _ _ Body);intros y Y;apply Bool.not_true_is_false;intro W.
   change (Permissions.within (sp-32) 8 y || Permissions.within (start s) (40*total s) y=true) in W.
   apply orb_true_iff in W as [W|W];apply Permissions.within_spec in W;[lia|].
   apply (separate_array _ _ L y);[unfold private_stack;fold sp;lia|exact W]. }
 destruct (AdmissionFrame.slots _ _ Memory) as [DI0 DX0].
 exists (a+(b+c))%nat,t;split.
 - eapply Permissions.run_append;[|eapply Permissions.run_append].
   + apply (Permissions.run_member phases _ _ _ _ _ (or_introl eq_refl)).
     eapply (Permissions.run_weaken (BlockAccess.text_only (base bias) code) _ _ _ a St);[auto|auto|exact A].
   + apply (Permissions.run_member phases _ _ _ _ _ (or_intror (or_introl eq_refl))).
     eapply (Permissions.run_weaken (perms bias s) _ _ _ b Loop);[auto|auto|exact B].
   + apply (Permissions.run_member phases _ _ _ _ _ (or_intror (or_intror (or_introl eq_refl)))).
     eapply (Permissions.run_weaken (AdmissionFrame.exit_access (base bias) sp) _ (State.Policy (fun _=>false)) policy c);[intros x No;discriminate|auto|auto|exact C].
 - split;[exact PCt|split].
   + intros g AX N M;destruct g;try contradiction.
     all: first [exact LastSP|rewrite DI,Slots by lia;exact DI0|rewrite DX,Slots by lia;exact DX0|
       rewrite Others,Saved,Kept by discriminate;reflexivity].
   + intros i f I F;unfold word_at;rewrite (Reads.load_mem_eq _ t v _ Bytes);apply All;assumption.
Qed.
End Entry.
