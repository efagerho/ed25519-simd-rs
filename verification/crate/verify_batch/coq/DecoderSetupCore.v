(* Check the remaining setup arithmetic using the intermediate cursors of
   the field proof, including each reached call and return. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.MemoryGeometry.
From Machine.core Require State Step.
From Machine.core.theory Require Permissions Basics BlockAccess Images Policy RegisterCalls.
From Machine Require sym.cursors.CursorProgram sym.cursors.Related.
From Ed25519Simd.routes Require VectorProcedure.
From Ed25519Simd.Decode Require ProductAccess DecoderKernel DecoderBytes HelperBytes.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require DecoderSquareCore DecoderSetupAccess SetupTail PairedSetup DecoderPower LinkedCore.
Import ListNotations. Local Open Scope Z_scope.
Module C:=CursorProgram.
Module G:=Machine.core.Access.

Section Setup.
Context {window:BatchWindow.t}.
Variables (pol:Ed25519.Equations.policy) (bias:Z) (e:cpu) (signature:bool).
Hypothesis site:LoadedImage.environment pol bias e.
Local Notation images:=ProductAccess.images.
Local Notation allowed:=(Return.writable e).
Local Notation policy:=(store_policy e).
Local Notation point:=(BatchDecode.point e signature).
Local Notation stack:=(KeySquare.link_slot pol e).
Local Notation perm:=(DecoderSetupAccess.permissions bias point stack).
Local Notation o:=(bias+DecoderBytes.address).
Local Notation text:=DecoderBytes.symbol_bytes.
Local Notation atc:=(C.at_cursor e allowed).
Local Notation fixed:= (C.fixed e allowed policy).
Local Notation imgs:=(LinkedCore.child_images pol bias).
Let permits x:=proj2(Return.store_policy_spec e x).
Let placed:=LinkedCore.children_placed _ _ _ site.
Local Lemma decoder : imgs o text.
Proof. eexists;split;[reflexivity|apply BatchDecode.decode_in]. Qed.

Local Lemma stack_room : 0<=stack-24 /\ stack+8<=2^64.
Proof. pose proof(KeySquare.depth pol e) as Depth;destruct(stack_ok _ (LoadedImage.site_placement site)) as [[L H] _];lia. Qed.
Local Lemma point_room : fits64 point 1280.
Proof. destruct(scratch_ok _ (LoadedImage.site_placement site)) as [[L H] _];unfold BatchDecode.point,BatchDecode.point_offset,fits64;destruct signature;lia. Qed.
Local Lemma loaded p ks s : atc p ks s -> Images.images_ok bias images s.
Proof. apply (LinkedCore.current_images _ _ _ site);exact (DecoderSquareCore.member pol). Qed.
Local Lemma readonly : Images.readonly bias images policy.
Proof. apply (LinkedCore.readonly_images _ _ _ site);exact (DecoderSquareCore.member pol). Qed.
Local Lemma exec : BlockAccess.executable (G.executable perm) bias images.
Proof. apply BlockAccess.mapped_executable. Qed.
Local Lemma checked off n pre p ks s t : BlockAccess.operands perm policy o text off n pre ->
 atc p ks s -> ip p=o+off -> pre s -> Step.run policy n s=Some t -> G.run perm policy n s=Some t.
Proof.
 intros Data At PC P Raw;eapply (LinkedCore.checked_block _ _ _ site _ _ _ off n pre _ _ _ _ (BatchDecode.decode_in pol));
 [exact (exec _ _ (or_introl eq_refl))|exact Data|exact At|exact PC|exact P|exact Raw].
Qed.

Local Lemma carry_count : C.counted_procedure e allowed policy DecoderSetupAccess.carry_ticks (SetupTail.carry_call bias).
Proof.
 unfold SetupTail.carry_call;apply (VectorProcedure.wrapped_count e allowed policy imgs permits placed);
 [exact decoder|exact decoder|].
 apply (C.segment_procedure e allowed policy imgs permits placed);exact decoder.
Qed.

Local Ltac segment R := eapply (C.fixed_segment e allowed policy imgs permits placed);[exact decoder|exact R].

Theorem from_square p q ks s : KeySquare.squared signature pol bias e p ->
 SetupTail.finish_setup bias p=Some q -> atc p ks s ->
 exists t,G.run perm policy DecoderSetupAccess.ticks s=Some t /\ atc q ks t.
Proof.
 intros Square Finish Start;pose proof (LoadedImage.site_image site) as I.
 destruct (SetupTail.trace_tail signature pol bias e (LoadedImage.site_placement site) I p Square)
   as (last & Path & Done & Trace);rewrite Finish in Path;injection Path as <-.
 destruct Trace as [a b c d f g h Scale A B F M Carry _ Save Load _ _ Ptr Arg _ _ Mul _ UV _].
 unfold SetupTail.finish_setup,VectorProcedure.then_run in Finish;rewrite Scale in Finish;cbn [bind] in Finish.
 rewrite Carry in Finish;cbn [bind] in Finish;rewrite Save in Finish;cbn [bind] in Finish;
 rewrite Load in Finish;cbn [bind] in Finish;rewrite Ptr in Finish;cbn [bind] in Finish;
 rewrite Mul in Finish;cbn [bind] in Finish;rewrite UV in Finish;cbn [bind] in Finish.
 destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (BatchDecode.decode_in pol) Start (SetupTail.paid _ _ _ _ _ _ A) Scale)
   as (s1 & Raw & At1).
 assert (Scaled:G.run perm policy 43 s=Some s1).
 { eapply checked with (pre:=fun _=>True);[apply DecoderSetupAccess.scale|exact Start|exact (proj1 Square)|exact Logic.I|exact Raw].
   - exact (proj1(LoadedImage.symbols _ _ _ _ I _ _ (BatchDecode.helper_in pol))).
   - exact (proj1(LoadedImage.symbols _ _ _ _ I _ _ (BatchDecode.decode_in pol))). }
 destruct (C.fixed_native _ _ _ _ _ _ _ _ (carry_count _ _ ks Carry) s1 At1 (proj1(SetupTail.paid _ _ _ _ _ _ B))) as (s2 & Exec & At2).
 assert (Carried:G.run perm policy DecoderSetupAccess.carry_ticks s1=Some s2).
 { assert (IP:State.rip s1=Bits.w64(bias+(DecoderBytes.address+779))) by
     (rewrite (proj1 At1),(SetupTail.position _ _ _ _ _ _ A),Z.add_assoc;reflexivity).
   assert (SP:State.reg s1 State.RSP=stack) by
     (rewrite (Related.rd_reg _ _ _ _ (proj1(proj2 At1)) (proj2(proj2(proj2 At1))) State.RSP);exact (SetupTail.stack _ _ _ _ _ _ A)).
   exact (proj1 (RegisterCalls.balanced perm policy bias images stack 1 readonly exec
     ltac:(pose proof stack_room;cbn [Z.of_nat];lia)
     ltac:(intros;apply DecoderSetupAccess.return_slot;[exact stack_room|lia|lia])
     _ _ _ s1 s2 DecoderSetupAccess.carry_route (loaded _ _ _ At1) IP SP Exec)). }
 assert (Factors:fixed 11 b ks f ks).
 { change 11%nat with (5+(5+1))%nat;eapply C.fixed_compose;[segment Save|eapply C.fixed_compose;[segment Load|segment Ptr]]. }
 destruct (C.fixed_native _ _ _ _ _ _ _ _ Factors s2 At2 (proj1(SetupTail.paid _ _ _ _ _ _ F))) as (s3 & Steps & At3).
 assert (Args:G.run perm policy 11 s2=Some s3).
 { eapply checked;[apply DecoderSetupAccess.factors,point_room|exact At2|exact (SetupTail.position _ _ _ _ _ _ B)| |exact Steps].
   change (State.reg s2 State.RDI=point);rewrite (Related.rd_reg _ _ _ _ (proj1(proj2 At2)) (proj2(proj2(proj2 At2))) State.RDI);exact (SetupTail.dest _ _ _ _ _ _ B). }
 destruct (C.fixed_native _ _ _ _ _ _ _ _ (DecoderSquareCore.multiply_count _ _ _ site _ _ ks Mul)
   s3 At3 (proj1(SetupTail.paid _ _ _ _ _ _ M))) as (s4 & Kernel & At4).
 assert (Product:G.run perm policy (1+ProductAccess.loaded_ticks) s3=Some s4).
 { eapply (ProductAccess.invoke bias (point+640) stack perm policy exec readonly);[| | | |exact DecoderSetupAccess.multiply_call|ring|
     exact (loaded _ _ _ At3)| | | |exact Kernel].
   - destruct point_room;unfold fits64;lia.
   - pose proof stack_room;lia.
   - intros;apply DecoderSetupAccess.rhs;[exact point_room|lia|lia].
   - intros;apply DecoderSetupAccess.return_slot;[exact stack_room|lia|lia].
   - rewrite (proj1 At3),(SetupTail.position _ _ _ _ _ _ F),Z.add_assoc;reflexivity.
   - rewrite (Related.rd_reg _ _ _ _ (proj1(proj2 At3)) (proj2(proj2(proj2 At3))) State.R8);exact Arg.
   - rewrite (Related.rd_reg _ _ _ _ (proj1(proj2 At3)) (proj2(proj2(proj2 At3))) State.RSP);exact (SetupTail.stack _ _ _ _ _ _ F). }
 assert (Return:fixed 6 g ks q ks) by (change 6%nat with (5+1)%nat;eapply C.fixed_compose;[segment UV|segment Finish]).
 destruct (C.fixed_native _ _ _ _ _ _ _ _ Return s4 At4 (proj1(proj1(proj2 Done)))) as (t & Back & At).
 exists t;split;[|exact At].
 eapply Permissions.run_append;[exact Scaled|];eapply Permissions.run_append;[exact Carried|].
 eapply Permissions.run_append;[exact Args|];eapply Permissions.run_append;[exact Product|].
 eapply checked;[apply DecoderSetupAccess.finish,stack_room|exact At4|exact (SetupTail.position _ _ _ _ _ _ M)| |exact Back].
 change (State.reg s4 State.RSP=stack);rewrite (Related.rd_reg _ _ _ _ (proj1(proj2 At4)) (proj2(proj2(proj2 At4))) State.RSP);exact (SetupTail.stack _ _ _ _ _ _ M).
Qed.
Local Lemma glue_block off n pre post s t : Images.images_ok bias images s ->
 BlockAccess.block_contract (DecoderSetupAccess.glue bias) policy o text off n pre post ->
 State.rip s=Bits.w64(o+off) -> pre s -> Step.run policy n s=Some t ->
 G.run (DecoderSetupAccess.glue bias) policy n s=Some t /\ post t.
Proof.
 intros Im;apply BlockAccess.run_symbol_post;assert (Sym:In (DecoderBytes.address,text) images) by now left.
 - exact (proj1(Im _ _ Sym)).
 - exact (proj2(Im _ _ Sym)).
 - exact (readonly _ _ Sym).
 - intros j J;apply Permissions.within_spec;lia.
Qed.
Local Ltac no_reads := BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor.

Lemma switch p q ks s : SetupTail.finished false pol bias e p ->
 PairedSetup.next_input bias p=Some q -> accounted e allowed q -> atc p ks s ->
 exists t,G.run (DecoderSetupAccess.glue bias) policy 6 s=Some t /\ atc q ks t.
Proof.
 intros [PC [_ [_ [_ [_ [Env _]]]]]] Switch Paid At.
 destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (BatchDecode.decode_in pol) At Paid Switch) as (t & Raw & End).
 exists t;split;[|exact End];pose proof (loaded _ _ _ At) as Im.
 change (Step.run policy (3+3) s=Some t) in Raw;destruct (Policy.run_prefix _ _ _ _ _ Raw) as (u & First & Last).
 assert (Count:State.reg s State.R12=2).
 { rewrite (Related.rd_reg _ _ _ _ (proj1(proj2 At)) (proj2(proj2(proj2 At))) State.R12);exact (BatchDecode.caller_count _ _ _ _ _ Env). }
 destruct (glue_block _ _ _ _ _ _ Im (DecoderSetupAccess.select_second _ _) (eq_trans (proj1 At) (f_equal Bits.w64 PC)) Count First)
   as [Check IP].
 pose proof (Images.images_after _ _ _ _ _ _ readonly Im First) as Map.
 eapply (Permissions.run_append _ _ 3 3);[exact Check|];apply (proj1 (glue_block 82 3 (fun _=>True) (fun _=>True) u t Map ltac:(no_reads) IP Logic.I Last)).
Qed.

Lemma power_call p q ks s : SetupTail.finished true pol bias e p -> DecoderPower.enter bias p=Some q ->
 accounted e allowed q -> atc p ks s ->
 exists t,G.run (DecoderSetupAccess.glue bias) policy 5 s=Some t /\ atc q ks t.
Proof.
 intros [PC _] Go Paid At;destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (BatchDecode.decode_in pol) At Paid Go)
   as (t & Raw & End).
 exists t;split;[|exact End];exact (proj1 (glue_block 101 5 (fun _=>True) (fun _=>True) s t (loaded _ _ _ At)
   ltac:(no_reads) (eq_trans (proj1 At) (f_equal Bits.w64 PC)) Logic.I Raw)).
Qed.
End Setup.
