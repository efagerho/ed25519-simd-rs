(* Permissions of the ZIP scorer, rooted in the batch ABI. The torsion
   helper also contains read-only qwords used by RIP-relative operands. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.ByteMemory.
From Machine.core Require Import Instr.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Permissions Basics BlockAccess BlockWalk ImageMemory Policy Reads.
From Machine Require sym.regions.RegionAccess sym.cursors.CursorProgram sym.cursors.Related.
From Machine.sym Require WalkSound.
From Ed25519Simd.routes Require FramePointer.
From Ed25519Simd.VerifyBatch Require Import Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require CandidateAccess ZipTorsion ScoreTailAccess.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation addr:=(ScoreSetup.callee Equations.Zip215).
Local Notation code:=(ScoreSetup.code Equations.Zip215).
Local Notation helper:=Decode.HelperBytes.address.
Local Notation literals:=Decode.HelperBytes.symbol_bytes.
Definition texts:=[(addr,code);(helper,literals)]++CandidateAccess.texts Equations.Zip215.
Definition permissions bias e:=G.Permissions (BlockAccess.image_byte bias texts)
 (fun x=>Permissions.within (bias+helper) (Z.of_nat(length literals)) x || RegionAccess.in_regions (CandidateAccess.data e) x).

Lemma candidate bias e : forall n s t,G.run (CandidateAccess.permissions Equations.Zip215 bias e)
 (store_policy e) n s=Some t -> G.run (permissions bias e) (store_policy e) n s=Some t.
Proof.
 intro n;apply Permissions.run_weaken_permissions.
 - intros x F;change (BlockAccess.image_byte bias texts x=true);unfold texts,BlockAccess.image_byte;rewrite existsb_app;apply orb_true_iff;right;exact F.
 - intros x H;apply orb_true_iff;right;exact H.
Qed.

Section Torsion.
Context {window:BatchWindow.t}.
Variables (bias parent:Z) (e:cpu) (caller p:cursor) (ks:nat->nat->bool) (s:State.state).
Hypothesis called:ZipTorsionCall.called bias parent e caller p.
Hypothesis cur:CursorProgram.at_cursor e (writable e) p ks s.
Local Lemma literal x: BlockAccess.image_byte (bias+helper) [(0,literals)] x=true ->
 Permissions.within (bias+helper) (Z.of_nat(length literals)) x=true.
Proof.
 intro R;apply existsb_exists in R as [[a bs] [[Eq|[]] R]];injection Eq as <- <-.
 apply Permissions.within_spec;apply ImageMemory.inside in R;lia.
Qed.
Lemma torsion n t: G.run (ZipTorsion.permissions bias s) (store_policy e) n s=Some t ->
 G.run (permissions bias e) (store_policy e) n s=Some t.
Proof.
 apply Permissions.run_weaken_permissions.
 - intros x H;eapply BlockAccess.image_member;[right;left;reflexivity|];now apply Permissions.within_spec,literal.
 - intros x Read;change (WalkSound.readable s (bias+helper) [(0,literals)] (fun _=>20%nat) 1032 x=true) in Read.
   unfold WalkSound.readable in Read;repeat rewrite orb_true_iff in Read;apply orb_true_iff.
   destruct Read as [[[Lit|Stack]|R]|P];[left;apply literal,Lit|right..].
   all: apply Permissions.within_spec in Stack || apply Permissions.within_spec in R || apply Permissions.within_spec in P.
   all: pose proof cur as [_ [W [_ Rel]]];unfold WalkSound.top in *;rewrite (Related.rd_reg _ _ _ _ W Rel) in *.
   + change (regs(machine p) 4%nat-1032<=x<regs(machine p) 4%nat-1032+(1032+8)) in Stack.
     rewrite (ZipTorsionCall.stack _ _ _ _ _ called) in Stack;apply RegionAccess.byte_region with (base:=sp e-16384) (size:=16384);
       [left;reflexivity|].
     unfold ScoreFrame.buffer,FramePointer.bottom;pose proof(Z.mod_pos_bound (ScoreFrame.top e-48) 64 ltac:(lia));
       unfold ScoreFrame.buffer,FramePointer.bottom,ScoreFrame.top,Rows.frame,sp in *;lia.
   + change (regs(machine p) 6%nat<=x<regs(machine p) 6%nat+1280) in R.
     rewrite (ZipTorsionCall.decoded _ _ _ _ _ called) in R.
     apply RegionAccess.byte_region with (base:=scratch e) (size:=25344);[right;left;reflexivity|].
     unfold BatchDecode.point,BatchDecode.point_offset in R;lia.
   + change (regs(machine p) 7%nat<=x<regs(machine p) 7%nat+1280) in P.
     rewrite (ZipTorsionCall.point _ _ _ _ _ called) in P;apply RegionAccess.byte_region with (base:=sp e-16384) (size:=16384);
       [left;reflexivity|]. pose proof(Z.mod_pos_bound (ScoreFrame.top e-48) 64 ltac:(lia));
       unfold ScoreFrame.buffer,FramePointer.bottom,ScoreFrame.top,Rows.frame,sp in *;lia.
Qed.
End Torsion.

Section Glue.
Variables (bias:Z) (e:cpu).
Local Notation perm:=(permissions bias e).
Local Notation writes:=(store_policy e).
Local Notation guards:=(BlockAccess.operands perm writes (bias+addr) code).
Lemma guard off n pre p ks c t : LoadedImage.environment Equations.Zip215 bias e ->
 guards off n pre -> CursorProgram.at_cursor e (writable e) p ks c ->
 ip p=bias+addr+off -> pre c -> Step.run writes n c=Some t -> G.run perm writes n c=Some t.
Proof.
 intro site;apply (LinkedCore.checked_block _ _ _ site);[apply ScoreSetup.image|].
 intros j J;eapply BlockAccess.image_member;[left;reflexivity|lia].
Qed.

Lemma send : guards 51 3 (fun _=>True).
Proof. BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor. Qed.
Lemma stack_span a n : placement e -> sp e-16384<=a -> a+Z.of_nat n<=sp e -> G.span_ok (G.readable perm) a n=true.
Proof.
 intros Place Lo Hi;eapply Permissions.span_weaken;[|exact (CandidateAccess.stack_span Equations.Zip215 bias e _ _ Place Lo Hi)].
 intros x H;apply orb_true_iff;right;exact H.
Qed.

Lemma finish : placement e -> guards 62 12 (fun c=>State.reg c State.RBP=ScoreFrame.top e-8).
Proof.
 intro Place;BlockAccess.decode_operands;intros c BP;destruct (stack_ok _ Place) as [[Lo Hi] _].
 set (top:=ScoreFrame.top e) in *.
 assert (Fit:sp e-16384<=top-48 /\ top<=sp e) by (unfold top,ScoreFrame.top,Rows.frame,sp;lia).
 do 4 (eapply BlockAccess.follow_register with (src:=State.RBP) (dst:=State.RBP);[exact BP|intros ? ? []|
   let u:=fresh in intros u E;apply Policy.some_inj in E;subst u;reflexivity|clear BP;intros ? BP]).
 eapply ScoreTailAccess.restore_reads;[exact BP|lia|].
 intros a Start End;apply (stack_span _ _ Place);cbn [Z.of_nat];lia.
Qed.
End Glue.

(* Reach the candidate call without reading data operands. *)
Definition entry_permissions pol bias:=G.Permissions
 (BlockAccess.image_byte bias [(ScoreSetup.callee pol,ScoreSetup.code pol)]) (fun _=>false).
Definition entry_steps pol:=(9+length (ScoreStart.path pol))%nat.

Lemma prologue pol bias e p k c t : LoadedImage.environment pol bias e ->
 CursorProgram.at_cursor e (writable e) p k c -> ip p=bias+ScoreSetup.callee pol ->
 Step.run (store_policy e) (entry_steps pol) c=Some t ->
 G.run (entry_permissions pol bias) (store_policy e) (entry_steps pol) c=Some t.
Proof.
 intros site Cur PC Run.
 eapply (LinkedCore.checked_block _ _ _ site _ _ _ 0 _ (fun _=>True) _ _ _ _ (ScoreSetup.image pol));
   [| |exact Cur|rewrite PC;ring|exact I|exact Run].
 - intros j J;eapply BlockAccess.image_member;[left;reflexivity|lia].
 - destruct pol;BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor.
Qed.
Lemma zip_entry bias e n s t : G.run (entry_permissions Equations.Zip215 bias) (store_policy e) n s=Some t ->
 G.run (permissions bias e) (store_policy e) n s=Some t.
Proof.
 apply Permissions.run_weaken_permissions;[|discriminate].
 intros x H;apply existsb_exists in H as [[a bs] [[Eq|[]] X]];injection Eq as <- <-.
 apply ImageMemory.inside in X;eapply BlockAccess.image_member;[left;reflexivity|cbn [ScoreSetup.callee ScoreSetup.code];lia].
Qed.
