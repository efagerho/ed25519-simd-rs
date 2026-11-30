From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.ByteMemory sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Ed25519Simd.FullLadder Require Import Operands.
From Ed25519Simd.VerifyBatch Require Import Policy Return.
From Ed25519Simd.VerifyBatch Require LadderTables.
From Ed25519Simd.FullLadder Require StageLayout.
From Ed25519Simd.routes Require FramePointer.
Import ListNotations. Local Open Scope Z_scope.
Module F := Ed25519Simd.FullLadder.Audit.

Lemma image pol pc bs : In (pc,bs) F.texts -> In (pc,bs) (LoadedImage.children pol).
Proof.
 intro Member;apply in_or_app;left;do 11 right.
 destruct Member as [E|[E|[E|[E|[E|[]]]]]];injection E as <- <-;repeat first [left;reflexivity|right].
Qed.

(* The linked callee cannot contain the bytes to which its CALL returns. *)
Local Lemma direct_site kind : kind=Program.DoubleFour \/ (exists f a row,kind=Program.Cached f a row) ->
 0<=Program.return_offset kind<Z.of_nat(length FullLadder.LinkedBytes.symbol_bytes) /\
 ~(Native.child_image kind<=Native.continuation kind<Native.child_image kind+
   match kind with Program.DoubleFour=>LadderStep.Callees.dsize|_=>LadderStep.Callees.asize end).
Proof.
 intros [->|(f & a & row & ->)];[|destruct a];vm_compute;intuition discriminate.
Qed.

From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Lemma signature_digits pol bias e p t j : LadderEntry.entry pol bias e p t -> (j<8)%nat ->
 let ds:=digit_list (machine t) 1 j in let s:=little_endian(s_bytes(HashLayout.row e j)) in
 Forall (fun d=> -8<=d<8) ds /\ (s<Curve25519.Scalar.L -> Radix.number 16 ds=s).
Proof.
 intros E J ds s;destruct(LadderEntry.arguments _ _ _ _ _ E) as [_ [_ [_ [_ [CX _]]]]].
 pose proof (PreparedInputs.scalar_digits _ _ (ScoreBuffers.operands _ _ (LadderEntry.operands _ _ _ _ _ E)) j J) as S.
 assert (D:ds=SignatureScalar.Audit.digits (machine t) (scratch e+512) j).
 { unfold ds,digit_list,digits,SignatureScalar.Audit.digits;now rewrite CX. }
 cbv zeta in S;change (ScalarReject.original_scalar e (BatchWindow.row e j)) with s in S;rewrite <-D in S.
 destruct(Z.ltb_spec s Curve25519.Scalar.L);[tauto|rewrite S;split;[apply Forall_forall;intros v V;apply repeat_spec in V;lia|lia]].
Qed.

Definition valid bias t :=
 F.placement bias (machine t) /\ valid_inputs (bias+FullLadder.LinkedBytes.stage_pc) (F.pad_of (machine t)) (machine t).

Theorem checked pol bias e p t : LoadedImage.environment pol bias e -> Tables.mapped e bias ->
 LadderEntry.entry pol bias e p t -> valid bias t.
Proof.
 intros [Place Im] [BaseTable IdTable] Entry.
 destruct (LadderEntry.arguments _ _ _ _ _ Entry) as [SP [Pt [Ptr [Fixed [Sig [K _]]]]]].
 set(s:=machine t) in *;set(pt:=ScoreFrame.buffer e) in *.
 change (regs s 4%nat=pt-8-16-520-8) in SP;change (regs s 8%nat=pt-8-16-520) in K.
 assert (FrameRange:sp e-2400<=pt /\ pt+1280<=Rows.frame e-8).
 { unfold pt,ScoreFrame.buffer,FramePointer.bottom;pose proof(Z.mod_pos_bound (ScoreFrame.top e-48) 64 ltac:(lia));
   unfold ScoreFrame.top,Rows.frame,sp in *;lia. }
 assert (Aligned:exists k,pt=64*k).
 { exists ((ScoreFrame.top e-48)/64-20);unfold pt,ScoreFrame.buffer,FramePointer.bottom.
   pose proof (Z.div_mod (ScoreFrame.top e-48) 64 ltac:(lia));lia. }
 assert (Pad:F.pad_of s=24).
 { destruct Aligned as [k ->];unfold F.pad_of;rewrite SP.
   replace (64*k-8-16-520-8) with (24+(k-9)*64) by ring;now rewrite Z.mod_add by lia. }
 assert (Base:F.base_of s=pt-4160).
 { unfold F.base_of;rewrite Pad,SP;unfold Program.staging;ring. }
 pose proof(proj1(stack_ok _ Place)) as Stack.
 pose proof(proj1(scratch_ok _ Place)) as Scratch.
 pose proof(scratch_stack _ Place) as Apart.
 assert (Protected:forall a n,0<n -> (forall x,a<=x<a+n -> ~writable e x) ->
   disjoint a n (sp e-16384) 16384).
 { intros a n Pos Away;eapply disjoint_of_exclusion;[lia|lia|intros x St R;apply (Away _ R);now left]. }
 assert (Code:forall a n,In (a,n) F.images -> fits64 (bias+a) n /\ disjoint (bias+a) n (sp e-16384) 16384).
 { intros a n I. change (In (a,n) (map (fun b:Z*list Z=>(fst b,Z.of_nat(length(snd b)))) F.texts)) in I.
   apply in_map_iff in I as [[b bs] [E H]];injection E as <- <-.
   pose proof (image pol _ _ H) as Sym. split;[exact (proj1 (LoadedImage.symbols _ _ _ _ Im _ _ Sym))|].
   apply Protected;[destruct H as [H|[H|[H|[H|[H|[]]]]]];injection H as <- <-;vm_compute;reflexivity|
     exact (proj2(LoadedImage.symbol_available Im Sym))]. }
 assert (Static:forall addr n,In (addr,n) LoadedImage.static_tables -> 0<n ->
   fits64 (bias+addr) n /\ disjoint (bias+addr) n (sp e-16384) 16384).
 { intros addr n I Pos;split;[exact (LoadedImage.tables_fit _ _ _ _ Im _ _ I)|].
   apply Protected;[exact Pos|intros x R;apply (LoadedImage.immutable _ _ _ _ Im x);right;exists addr,n;auto]. }
 pose proof (Static BaseTable.address (273*120) (or_introl eq_refl) ltac:(lia)) as BTab.
 pose proof (Static IdentityTable.address (17*160) (or_intror (or_introl eq_refl)) ltac:(lia)) as ITab.
 rewrite <-(proj1 BaseTable) in BTab;rewrite <-(proj1 IdTable) in ITab.
 assert (Inputs:forall a n,In (a,n) (F.external_ranges s) ->
   fits64 a n /\ disjoint a n pt 1280 /\ disjoint a n (regs s 4%nat-5032) 5040).
 { intros a n [E|[E|[E|[E|Keys]]]];try (injection E as <- <-).
   all: try solve [rewrite ?Ptr,?SP,?Fixed,?Sig,?K;unfold fits64,disjoint,Rows.frame,sp in *;lia].
   apply in_map_iff in Keys as [j [E J]];injection E as <- <-;apply in_seq in J.
   destruct (LadderTables.key_pointer _ _ _ _ _ j Entry ltac:(lia)) as [Id|Table];[fold s in Id|fold s in Table];
     rewrite ?Id,?Table,SP;unfold PrepareChunk.Caller.table_offset,PrepareChunk.Caller.table_stride,
     PrepareChunk.Caller.tables_offset,fits64,disjoint,Rows.frame,sp in *;lia. }
 assert (Arena:F.placement bias s).
 { constructor.
   - rewrite Pad;now right;left.
   - rewrite SP;unfold fits64,Rows.frame,sp in *;lia.
   - rewrite SP,Pt;unfold disjoint;lia.
   - rewrite Pt,Base;constructor.
     + constructor.
       * cbv [PointFrame.permitted_padding In];tauto.
       * destruct Aligned as [k ->];replace (64*k-4160-1344) with (0+(k-86)*64) by ring;now rewrite Z.mod_add by lia.
       * destruct Aligned as [k ->];rewrite Z.mul_comm;apply Z.mod_mul;lia.
       * destruct Aligned as [k ->];replace (64*k-4160) with (0+(k-65)*64) by ring;now rewrite Z.mod_add by lia.
       * unfold fits64,Rows.frame,sp in *;lia.
       * unfold fits64,Rows.frame,sp in *;lia.
       * unfold fits64,Rows.frame,sp in *;lia.
       * unfold disjoint;lia.
       * unfold disjoint;lia.
       * unfold disjoint;lia.
       * intros a n I;destruct (Code a n (or_intror (or_intror I))) as [Fit Sep];split;[exact Fit|].
         unfold disjoint,Rows.frame,sp in *;lia.
     + intros kind Kind;destruct (direct_site _ Kind) as [Site Away].
       destruct (Code _ _ (or_introl eq_refl)) as [[Lo Hi] _].
       unfold Native.continuation,BitWords.word64 in *;split;lia.
   - intros a n I;rewrite Pt;exact (proj2(Inputs a n I)).
   - intros a n I;destruct (Code _ _ I) as [Fit Sep];rewrite Pt,SP.
     split;[exact Fit|unfold disjoint,Rows.frame,sp in *;lia]. }
 split;[exact Arena|apply StageLayout.stage_inputs;[exact Arena|exact (LadderEntry.words _ _ _ _ _ Entry)|
   intros a n I;exact (proj1(Inputs a n I))|]].
 intros r j k Which J Lim;assert (Range:Forall (fun d=> -8<=d<8) (digit_list s r j)).
 { destruct Which as [->| ->];[exact (proj1(signature_digits _ _ _ _ _ _ Entry J))|
   exact (proj1(LadderEntry.challenge _ _ _ _ _ Entry j J))]. }
 apply (proj1(Forall_forall _ _) Range);apply in_map_iff;exists k;split;[reflexivity|apply in_seq;lia].
Qed.
End Iteration.
