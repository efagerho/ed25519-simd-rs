(* Both calls in the loop push their actual following address, run the
   classifier with the current point pointer, and resume with its verdict. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import State Instr Bits Step.
From Machine.core.theory Require Import Basics Program Images Calls.
From Machine.core.theory Require Permissions BlockAccess Memory Policy.
From Ed25519Simd.VerifyBatch Require StrictBytes PointBytes PointClassifier Policy.
From Ed25519 Require Simd0376.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Definition images:=[(StrictBytes.address,StrictBytes.symbol_bytes);(PointBytes.address,PointBytes.symbol_bytes)].
Definition site (second:bool):=StrictBytes.address+(if second then 33 else 20).
Definition access bias ptr sp:=G.Permissions (BlockAccess.image_byte bias images)
  (fun x=>Permissions.within ptr 32 x || Permissions.within (sp-8) 8 x).
Definition writes sp:=State.Policy (Permissions.within (sp-8) 8).

Theorem resumes bias s second :
 let sp:=reg s RSP in let ptr:=reg s RDI in let next:=bias+site second+5 in
 images_ok bias images s -> rip s=w64(bias+site second) -> 8<=sp -> ptr+32<=2^64 ->
 (forall x,sp-8<=x<sp -> ~(ptr<=x<ptr+32) /\
   ~(bias+PointBytes.address<=x<bias+PointBytes.address+Z.of_nat(length PointBytes.symbol_bytes))) ->
 exists n t,G.run (access bias ptr sp) (writes sp) n s=Some t /\
 rip t=w64 next /\ reg t RSP=sp /\
 reg t RAX=Z.b2z (Simd0376.admittedb (Signature.little_endian (Policy.octets (byte s) ptr 32))) /\
 (forall g,g<>RAX -> g<>RDX -> reg t g=reg s g) /\
 load 8 t (sp-8)=w64 next /\ (forall x,~(sp-8<=x<sp) -> byte t x=byte s x).
Proof.
 intros sp ptr next Im PC Stack Point Apart.
 set (p:=access bias ptr sp);set (pol:=writes sp).
 assert (SP:sp<2^64) by apply (proj2 (w64_range _)).
 assert (Slot:slot s=sp-8) by (unfold slot;fold sp;apply w64_small;lia).
 assert (Permit:State.permitted pol (slot s) 8=true).
 { rewrite Slot;unfold State.permitted;apply forallb_forall;intros j J;apply in_seq in J;apply Permissions.within_spec;lia. }
 set (rel:=PointBytes.address-(site second+5)).
 assert (Fetch:fetch images (site second)=Some(5%nat,CALL rel)) by (destruct second;vm_compute;reflexivity).
 set (child:=enter s next (bias+PointBytes.address)).
 assert (One:G.step p pol s=Some child).
 { rewrite (BlockAccess.fetched p pol bias images _ _ _ _ Im (BlockAccess.mapped_executable _ _) PC Fetch ltac:(intros ? ? [])).
   cbn [exec];unfold store;unfold slot in Permit;rewrite Permit;cbn [option_map];unfold child,enter,next,rel;f_equal;f_equal;ring. }
 assert (SpChild:reg child RSP=sp-8) by (unfold child;rewrite stack_pointer;exact Slot).
 assert (D:reg child RDI=ptr) by (unfold child,ptr;apply argument;discriminate).
 destruct (Im _ _ (or_intror (or_introl eq_refl))) as [Code Fit].
 assert (MC:loaded child (bias+PointBytes.address) PointBytes.symbol_bytes).
 { eapply (loaded_after pol 1 s child);[apply (Permissions.run_erases p);cbn [G.run];now rewrite One|exact Code|].
   intros j J;apply Bool.not_true_is_false;intro X;apply Permissions.within_spec in X.
   eapply (proj2 (Apart (bias+PointBytes.address+Z.of_nat j) ltac:(lia)));lia. }
 destruct (PointClassifier.classify _ _ MC Fit eq_refl ltac:(rewrite D;exact Point) ltac:(rewrite SpChild;lia))
   as (n & t & Body & [Back [Top [Mem [_ [_ Reg]]]]] & Val).
 assert (ChildRead:Policy.octets (byte child) ptr 32=Policy.octets (byte s) ptr 32).
 { apply Policy.octets_ext;intros d Bound;unfold child,enter,byte;cbn [with_pc set_reg with_mem mem];rewrite Slot.
   unfold write_mem;destruct (_ && _)%bool eqn:I;[|reflexivity].
   apply andb_true_iff in I as [L H];apply Z.leb_le in L;apply Z.ltb_lt in H.
   exfalso;apply (proj1 (Apart (ptr+d) ltac:(lia)));lia. }
 exists (S n),t;split.
 - cbn [G.run];rewrite One; eapply (Permissions.run_weaken _ p PointClassifier.no_writes pol n);[intros ? Bad;discriminate| | |exact Body].
   + intros x X;eapply BlockAccess.image_member;[right;left;reflexivity|apply Permissions.within_spec in X;exact X].
   + intros x X;cbn [PointClassifier.permissions G.readable] in X;unfold p,access;cbn [G.readable];
     now rewrite D,SpChild in X.
 - rewrite D,ChildRead in Val;rewrite Back;rewrite SpChild, <-Slot;unfold child at 1;rewrite stack_word.
   split;[reflexivity|]. rewrite SpChild in Top;replace (sp-8+8) with sp in Top by ring;
   rewrite (w64_small sp ltac:(unfold sp;apply w64_range)) in Top.
   split;[exact Top|split;[exact Val|split]].
   + intros g A B;destruct (gpr_eqb g RSP) eqn:E.
     * apply gpr_eqb_eq in E;subst;exact Top.
     * rewrite Reg;try assumption;[apply argument|];intro Eq;subst;discriminate E.
   + split.
     * rewrite <-(stack_word s next (bias+PointBytes.address));apply Memory.load_ext;intros;apply Mem.
     * intros x Out;rewrite Mem;unfold child,enter,byte;cbn [with_pc set_reg with_mem mem];rewrite Slot;unfold write_mem.
       destruct (_ && _)%bool eqn:E;[|reflexivity];apply andb_true_iff in E as [L H];
       apply Z.leb_le in L;apply Z.ltb_lt in H;exfalso;apply Out;lia.
Qed.
