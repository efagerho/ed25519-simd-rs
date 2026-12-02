(* Stack saves and restores around the nonempty descriptor loop. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Images BranchTree Program Memory.
From Machine.core.theory Require Permissions BlockAccess Symbolic.
From Ed25519Simd.VerifyBatch Require StrictBytes ZipBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation code:=StrictBytes.symbol_bytes.
Local Definition img:list image:=[(0,code)].
Local Definition entry_cut a:=(a=?17)||(a=?68).
Local Definition begin:=Eval vm_compute in match build 8 img entry_cut 0 with Some p=>p|None=>End end.
Local Definition exit_off:=ZipBytes.address-StrictBytes.address.
Local Definition finish:=Eval vm_compute in match build 4 img (Z.eqb exit_off) 62 with Some p=>p|None=>End end.
Definition stack_policy sp:=Policy (Permissions.within (sp-16) 16).
Definition saved s t:=reg t RSP=reg s RSP-24 /\ reg t R10=reg s RDI /\ reg t R11=reg s RSI /\
 (forall g,g<>RSP -> g<>R10 -> g<>R11 -> reg t g=reg s g) /\
 load 8 t (reg s RSP-8)=reg s RDI /\ load 8 t (reg s RSP-16)=reg s RDX /\
 (forall x,~(reg s RSP-16<=x<reg s RSP) -> byte t x=byte s x).
Local Definition stacked s:=Symbolic.stored (Symbolic.stored s (reg s RSP-8) 8 (byte_of (reg s RDI)))
 (reg s RSP-16) 8 (byte_of (reg s RDX)).
Local Lemma stacked_reads s t : (forall x,byte t x=byte (stacked s) x) ->
 load 8 t (reg s RSP-8)=reg s RDI /\ load 8 t (reg s RSP-16)=reg s RDX /\
 (forall x,~(reg s RSP-16<=x<reg s RSP) -> byte t x=byte s x).
Proof.
 intro B;unfold stacked in B;split;[|split].
 - transitivity (load 8 (Symbolic.stored s (reg s RSP-8) 8 (byte_of (reg s RDI))) (reg s RSP-8)).
   + apply load_ext;intros i I;apply (Symbolic.byte_as_stored _ _ _ _ _ _ B);lia.
   + rewrite Symbolic.load_stored_same;apply w64_idem.
 - rewrite (Symbolic.load_as_stored _ _ _ _ B);apply w64_idem.
 - intros x Out;rewrite (Symbolic.byte_as_stored _ _ _ _ _ x B) by lia;apply Symbolic.byte_stored_out;lia.
Qed.
Theorem enter bias s :
 let base:=bias+StrictBytes.address in let sp:=reg s RSP in
 loaded s base code -> (0<=base /\ base+Z.of_nat(length code)<=2^64) ->
 (forall j,(j<length code)%nat -> writable (stack_policy sp) (base+Z.of_nat j)=false) ->
 rip s=w64 base -> 0<reg s RSI -> 32<=sp ->
 exists n t,G.run (BlockAccess.text_only base code) (stack_policy sp) n s=Some t /\
 rip t=w64(base+17) /\ saved s t.
Proof.
 intros base sp Im Fit RO PC Live Room;pose proof(w64_range (gprs s RSP)) as S;fold (reg s RSP) in S;fold sp in S.
 assert (P:forall x,sp-16<=x -> x+8<=sp -> permitted (stack_policy sp) x 8=true).
 { intros x L H;apply forallb_forall;intros j J;apply in_seq in J;apply Permissions.within_spec;lia. }
 eapply (in_symbol _ _ base code 8 entry_cut 0 begin _ _ Im Fit RO (BlockAccess.text_executable _ _) ltac:(now rewrite Z.add_0_r) ltac:(vm_compute;reflexivity)).
 unfold begin;cbn [pre exec holds];rewrite Z.land_diag;change (trunc 64 (reg s RSI)) with (w64(reg s RSI)).
 change (trunc (width_bits W64) (reg s RSI)) with (w64(reg s RSI));rewrite (w64_small (reg s RSI) (w64_range _)), (proj2 (Z.eqb_neq (reg s RSI) 0) ltac:(lia)).
 cbv beta iota zeta delta [option_map]. cbn [pre exec holds width_bits writes_result alu_result].
 unfold store;repeat rewrite ?reg_with_pc,?reg_set_flags,?zf_with_pc,?zf_set_flags.
 fold sp;rewrite (w64_small (sp-8) ltac:(lia)),(P (sp-8) ltac:(lia) ltac:(lia)).
 cbv beta iota zeta delta [option_map];repeat rewrite ?reg_with_pc,?reg_with_mem,?reg_set_reg_same,?reg_set_flags.
 repeat rewrite reg_set_reg_other by discriminate. repeat rewrite ?reg_with_mem,?reg_with_pc,?reg_set_flags.
 rewrite (w64_small (sp-8) ltac:(lia));replace (sp-8-8) with (sp-16) by ring.
 rewrite (w64_small (sp-16) ltac:(lia)),(P (sp-16) ltac:(lia) ltac:(lia)).
 cbv beta iota zeta delta [option_map];repeat split;try solve [intros ? ? []|reflexivity].
 all: try solve [refine (proj1 (stacked_reads s _ _));intro;reflexivity
   |refine (proj1 (proj2 (stacked_reads s _ _)));intro;reflexivity
   |refine (proj2 (proj2 (stacked_reads s _ _)));intro;reflexivity].
 all: repeat first [rewrite reg_with_pc|rewrite reg_with_mem|rewrite reg_set_flags|rewrite reg_set_reg_same
   |rewrite reg_set_reg_other by discriminate|rewrite w64_idem|rewrite (w64_small (sp-16) ltac:(lia))].
 all: try reflexivity;try apply w64_idem.
 all: try (intros g A B C;destruct g;contradiction || reflexivity).
 change (8 mod 2^64) with 8;rewrite (Z.mod_small (sp-16)) by lia.
 rewrite Z.mod_small by lia;rewrite w64_small by lia;fold sp;ring.
Qed.

Definition exit_access base sp:=G.Permissions (Permissions.within base (Z.of_nat(length code))) (Permissions.within (sp-16) 16).
Definition restored sp s t:=reg t RSP=sp /\ reg t RDI=load 8 s (sp-8) /\
 reg t RDX=load 8 s (sp-16) /\
 (forall g,g<>RSP -> g<>RDI -> g<>RDX -> reg t g=reg s g) /\ (forall a,byte t a=byte s a).
Theorem leave bias sp s :
 let base:=bias+StrictBytes.address in
 loaded s base code -> (0<=base /\ base+Z.of_nat(length code)<=2^64) ->
 rip s=w64(base+62) -> reg s RSP=sp-24 -> 24<=sp<2^64 ->
 exists n t,G.run (exit_access base sp) (Policy (fun _=>false)) n s=Some t /\
 rip t=w64(bias+ZipBytes.address) /\ restored sp s t.
Proof.
 intros base Im Fit PC SP Bound.
 eapply (in_symbol (exit_access base sp) (Policy (fun _=>false)) base code 4 (Z.eqb exit_off) 62 finish _ _ Im Fit (fun _ _=>eq_refl)
   (fun j J=>proj2 (Permissions.within_spec base (Z.of_nat(length code)) (base+Z.of_nat j)) ltac:(lia)) PC ltac:(vm_compute;reflexivity)).
 unfold finish;cbn [pre exec holds width_bits writes_result alu_result option_map].
 assert (N:w64 (((reg s RSP) mod 2^64+8 mod 2^64) mod 2^64)=sp-16).
 { rewrite SP,(Z.mod_small (sp-24)) by lia;change (8 mod 2^64) with 8;
   rewrite Z.mod_small by lia;rewrite w64_small by lia;lia. }
 repeat split;try solve [intros ? ? []|reflexivity|intro;reflexivity].
 all: try (unfold Permissions.data_allowed;apply Permissions.single_span).
 all: repeat first [rewrite reg_with_pc|rewrite reg_set_flags|rewrite reg_set_reg_same|rewrite reg_set_reg_other by discriminate
  |rewrite load_with_pc|rewrite load_set_flags|rewrite load_set_reg|rewrite rip_with_pc|rewrite w64_idem|rewrite N
  |rewrite (w64_small (sp-16+8) ltac:(lia))|rewrite (w64_small (sp-16+8+8) ltac:(lia))].
 all: try solve [apply Permissions.span_within;lia|rewrite w64_small by apply load8_range;f_equal;lia
   |intros g A B C;destruct g;contradiction || reflexivity|lia].
 f_equal;unfold base,StrictBytes.address,ZipBytes.address;lia.
Qed.

