(* The full ladder's core contract at the candidate's call site: the
   placement from the window's frame and tables, the run under the scorer's
   permissions and the caller's store policy. *)
From Coq Require Import List ZArith Bool Lia.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage Audit.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Reads Memory Program.
From Machine.core.theory Require Permissions ByteRanges SysV Symbolic BlockAccess.
From Curve25519 Require Import Scalar SignedRadix16.
From Curve25519.group Require Import Affine Representation SignedMultiple DoubleScalar.
From ProofArithmetic Require Import Radix.
From Ed25519Simd Require Import Wide51.
From Machine Require sym.regions.RegionAccess sym.regions.MemoryGeometry.
From Ed25519Simd.FullLadder Require Audit Operands Object LinkedBytes.
From Ed25519Simd.Radix16 Require Audit.
From Ed25519Simd.VerifyBatch Require ScoreAccess CandidateAccess LadderTables Tables ScorerNative CandidateNative ScoreNative.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Module D:=Ed25519Simd.Radix16.Audit.
Module FA:=Ed25519Simd.FullLadder.Audit.
Module FO:=Ed25519Simd.FullLadder.Operands.

(* The three direct CALLs of the ladder return inside its own code. *)
Lemma sites_inside off target size : In (off,target,size) FA.sites ->
 ((0<=?off) && (off<?Z.of_nat(length FullLadder.LinkedBytes.symbol_bytes)))%bool=true /\
 ((target+size<=?FullLadder.LinkedBytes.entry_pc+off) || (FullLadder.LinkedBytes.entry_pc+off<?target))%bool=true.
Proof. intros [E|[E|[E|[]]]];injection E as <- <- <-;split;vm_compute;reflexivity. Qed.

Section Ladder.
Context {window:BatchWindow.t}.
Variables (bias pc:Z) (text:list Z) (e:State.state).
Hypotheses (adm:caller_conditions Equations.Zip215 bias pc text e) (remaining:(0<BatchWindow.remaining e)%nat).
Local Notation f:=(Rows.frame e).
Local Notation buf:=(ScorerNative.buffer (Rows.frame e-8)).
Local Notation policy:=(store_policy e).
Let live : (0<Scatter.count e)%nat.
Proof. pose proof (BatchWindow.total e remaining);lia. Qed.

Lemma texts_ro a bs : In (a,bs) FA.texts -> forall x,bias+a<=x<bias+a+Z.of_nat(length bs) -> ~Return.writable e x.
Proof.
 intros M x X;apply (immutable _ _ _ _ (callee_image _ _ _ _ _ adm live));left;exists a,bs;split;[exact (ScoreNative.ladder_texts _ _ M)|exact X].
Qed.

Theorem call c : rip c=w64(bias+FullLadder.LinkedBytes.entry_pc) ->
 (forall a bs,In (a,bs) FA.texts -> loaded c (bias+a) bs) -> reg c RSP=buf-552 -> reg c RDI=buf ->
 reg c RSI=f+768 -> reg c RDX=reg e R9 -> reg c RCX=scratch e+512 -> reg c R8=buf-544 -> reg c R9=1 ->
 (forall j k,(j<8)%nat -> (k<64)%nat -> -8<=signed_byte (byte c (scratch e+512+64*Z.of_nat j+Z.of_nat k))<8 /\
    -8<=signed_byte (byte c (buf-544+64*Z.of_nat j+Z.of_nat k))<8) ->
 CandidateNative.ladder_tables c (f+768) (reg e R9) Equations.generator (LadderTables.key e) /\ ScoreNative.key_pointers e c ->
 exists n t,G.run (ScoreAccess.permissions bias e) policy n c=Some t /\
 rip t=load 8 c (buf-552) /\ reg t RSP=buf-544 /\ (forall g,In g SysV.callee_saved -> reg t g=reg c g) /\
 (forall x,~(buf<=x<buf+1280) -> ~(buf-552-5032<=x<buf-552) -> byte t x=byte c x) /\
 strict (ByteRanges.buffer_words (byte t) buf) /\
 forall j,(j<8)%nat -> represents_point true (point_values (ByteRanges.buffer_words (byte t) buf) j)
   (combination (number 16 (D.signed_digits (byte c) (scratch e+512) j)) (number 16 (D.signed_digits (byte c) (buf-544) j))
     Equations.generator (LadderTables.key e j)).
Proof.
 intros PC Texts SP DI SI DX CX R8' R9' Digits [Tabs Ptrs].
 destruct (batch_inputs _ _ _ _ _ adm live) as [Place [_ [_ [[BaseTable IdTable] _]]]].
 pose proof (callee_image _ _ _ _ _ adm live) as Im.
 destruct (stack_ok _ Place) as [[SL SH] SA];destruct (scratch_ok _ Place) as [[DL DH] DA].
 pose proof (scratch_stack _ Place) as Apart.
 assert (FrameRange:sp e-2400<=buf /\ buf+1280<=f-8).
 { unfold ScorerNative.buffer;pose proof(Z.mod_pos_bound (f-8-48) 64 ltac:(lia));unfold Rows.frame,sp in *;lia. }
 assert (Aligned:exists k,buf=64*k).
 { exists ((f-8-48)/64-20);unfold ScorerNative.buffer;pose proof (Z.div_mod (f-8-48) 64 ltac:(lia));lia. }
 destruct Aligned as [k Ek].
 assert (Pad:FA.pad_of c=24).
 { unfold FA.pad_of;rewrite SP,Ek;replace (64*k-552) with (24+(k-9)*64) by ring;now rewrite Z.mod_add by lia. }
 assert (Base:FA.base_of c=buf-4160) by (unfold FA.base_of;rewrite Pad,SP;unfold FA.staging;ring).
 assert (Protected:forall a n,0<n -> (forall x,a<=x<a+n -> ~Return.writable e x) -> ByteRanges.disjoint a n (sp e-16384) 16384).
 { intros a n Pos Away;apply ByteRanges.disjoint_of_exclusion;[lia|lia|intros x St R;apply (Away _ R);left;unfold span;lia]. }
 assert (Code:forall a n,In (a,n) FA.images -> MemoryGeometry.fits64 (bias+a) n /\ ByteRanges.disjoint (bias+a) n (sp e-16384) 16384).
 { intros a n I. change (In (a,n) (map (fun b:Z*list Z=>(fst b,Z.of_nat(length(snd b)))) FA.texts)) in I.
   apply in_map_iff in I as [[b bs] [E H]];injection E as <- <-.
   split;[exact (proj1 (LoadedImage.symbols _ _ _ _ Im _ _ (ScoreNative.ladder_texts _ _ H)))|].
   apply Protected;[destruct H as [H|[H|[H|[H|[H|[]]]]]];injection H as <- <-;vm_compute;reflexivity|exact (texts_ro _ _ H)]. }
 assert (Static:forall addr n,In (addr,n) LoadedImage.static_tables -> 0<n ->
   MemoryGeometry.fits64 (bias+addr) n /\ ByteRanges.disjoint (bias+addr) n (sp e-16384) 16384).
 { intros addr n I Pos;split;[exact (LoadedImage.tables_fit _ _ _ _ Im _ _ I)|].
   apply Protected;[exact Pos|intros x R;apply (LoadedImage.immutable _ _ _ _ Im x);right;exists addr,n;auto]. }
 pose proof (Static BaseTable.address (273*120) (or_introl eq_refl) ltac:(lia)) as BTab.
 pose proof (Static IdentityTable.address (17*160) (or_intror (or_introl eq_refl)) ltac:(lia)) as ITab.
 rewrite <-(proj1 BaseTable) in BTab;rewrite <-(proj1 IdTable) in ITab.
 (* Each range the ladder reads besides its frame: in the window's data, apart from the frame. *)
 assert (Inputs:forall a n,In (a,n) (FO.external_ranges c) ->
   MemoryGeometry.fits64 a n /\ ByteRanges.disjoint a n buf 1280 /\ ByteRanges.disjoint a n (reg c RSP-5032) 5040 /\
   forall x,a<=x<a+n -> RegionAccess.in_regions (CandidateAccess.data e) x=true).
 { intros a n [E|[E|[E|[E|Keys]]]];try (injection E as <- <-).
   all: try (apply in_map_iff in Keys as [j [E J]];injection E as <- <-;apply in_seq in J;
     unfold FO.key_table;rewrite SI;destruct (Ptrs j ltac:(lia)) as [Id|Table];[cbv zeta in Id;rewrite Id|cbv zeta in Table;rewrite Table]).
   all: rewrite ?SP,?SI,?DX,?CX,?R8'.
   all: split;[unfold MemoryGeometry.fits64,PrepareChunk.Caller.table_offset,PrepareChunk.Caller.table_stride,
     PrepareChunk.Caller.tables_offset,Rows.frame,sp in *;lia|].
   all: split;[unfold ByteRanges.disjoint,PrepareChunk.Caller.table_offset,PrepareChunk.Caller.table_stride,
     PrepareChunk.Caller.tables_offset,Rows.frame,sp in *;lia|].
   all: split;[unfold ByteRanges.disjoint,PrepareChunk.Caller.table_offset,PrepareChunk.Caller.table_stride,
     PrepareChunk.Caller.tables_offset,Rows.frame,sp in *;lia|].
   all: intros x X;unfold CandidateAccess.data.
   all: first [eapply RegionAccess.byte_region;[left;reflexivity|unfold Rows.frame,sp in *;lia]
              |eapply RegionAccess.byte_region;[right;left;reflexivity|unfold PrepareChunk.Caller.table_offset,
                 PrepareChunk.Caller.table_stride,PrepareChunk.Caller.tables_offset in *;lia]
              |eapply RegionAccess.byte_region;[do 2 right;left;reflexivity|lia]
              |eapply RegionAccess.byte_region;[do 3 right;left;reflexivity|lia]]. }
 assert (Place':FA.placement bias c).
 { constructor.
   - rewrite Pad;now right;left.
   - rewrite SP;unfold MemoryGeometry.fits64,Rows.frame,sp in *;lia.
   - rewrite SP,DI;unfold ByteRanges.disjoint;lia.
   - rewrite DI,Base;constructor.
     + constructor.
       * cbv [PointFrame.permitted_padding In];tauto.
       * rewrite Ek;replace (64*k-4160-1344) with (0+(k-86)*64) by ring;now rewrite Z.mod_add by lia.
       * unfold MemoryGeometry.fits64,Rows.frame,sp in *;lia.
       * unfold MemoryGeometry.fits64,Rows.frame,sp in *;lia.
       * unfold MemoryGeometry.fits64,Rows.frame,sp in *;lia.
       * unfold ByteRanges.disjoint;lia.
       * unfold ByteRanges.disjoint;lia.
       * unfold ByteRanges.disjoint;lia.
       * intros a n I;destruct (Code a n (or_intror (or_intror I))) as [Fit Sep];split;[exact Fit|].
         unfold ByteRanges.disjoint,Rows.frame,sp in *;lia.
     + rewrite Ek,Z.mul_comm;apply Z.mod_mul;lia.
     + rewrite Ek;replace (64*k-4160) with (0+(k-65)*64) by ring;now rewrite Z.mod_add by lia.
     + intros off target size Site;destruct (Code _ _ (or_introl eq_refl)) as [[Lo Hi] _].
       destruct (sites_inside _ _ _ Site) as [O A];apply andb_true_iff in O as [O1 O2];
       apply orb_true_iff in A;rewrite Z.leb_le in O1;rewrite Z.ltb_lt in O2;rewrite Z.leb_le,Z.ltb_lt in A;lia.
   - intros a n I;rewrite DI;destruct (Inputs a n I) as (_ & A & B & _);exact (conj A B).
   - intros a n I;destruct (Code _ _ I) as [Fit Sep];rewrite DI,SP.
     split;[exact Fit|unfold ByteRanges.disjoint,Rows.frame,sp in *;lia]. }
 destruct (FullLadder.Object.assembled_full_ladder_correct bias c true Equations.generator (LadderTables.key e) PC Texts Place'
   ltac:(rewrite R9';reflexivity) ltac:(intros a n I;exact (proj1 (Inputs a n I)))
   ltac:(intros r j l [-> | ->] J L;unfold FO.digit;[rewrite CX|rewrite R8'];apply Digits;assumption)
   ltac:(intros j aff d J Dd;destruct (Tabs j aff d J Dd) as [Bd Rp];cbv zeta in Bd,Rp|-*;
     assert (E:forall i,FO.table_row c j aff d i=CandidateNative.table_row c (f+768) (reg e R9) j aff d i)
       by (intros i;unfold FO.table_row,FO.table_address,FO.key_table,CandidateNative.table_row;rewrite SI,DX;reflexivity);
     split;[intros i I;rewrite E;apply Bd,I|erewrite Wide51.scalar_cache_ext;[exact Rp|intros i _;apply E]]))
   as (n & t & Run & Ret & Bound & Value & _).
 exists n,t;split.
 { refine (Permissions.run_weaken _ _ _ _ _ _ _ _ _ _ Run).
   - intros x X;apply store_policy_spec;left;cbn [FA.store_policy State.writable] in X.
     rewrite orb_true_iff,!andb_true_iff,!Z.leb_le,!Z.ltb_lt,DI,SP in X;unfold span,Rows.frame,sp in *;lia.
   - intros x X;cbn [FA.permissions ScoreAccess.permissions G.executable] in X|-*.
     unfold ScoreAccess.texts,CandidateAccess.texts,BlockAccess.image_byte in *;rewrite !existsb_app.
     apply orb_true_iff;right;apply orb_true_iff;right;exact X.
   - intros x X;cbn [FA.permissions ScoreAccess.permissions G.readable] in X|-*;apply orb_true_iff;right.
     unfold FA.read_ranges,RegionAccess.in_regions in X;apply existsb_exists in X as [[a m] [M W]].
     apply Permissions.within_spec in W;destruct M as [E|[E|M]];[injection E as <- <-|injection E as <- <-|exact (proj2(proj2(proj2(Inputs a m M))) x W)].
     all: rewrite ?SP,?DI in W;eapply RegionAccess.byte_region;[left;reflexivity|unfold Rows.frame,sp in *;lia]. }
 destruct Ret as (Back & Stack & Saved).
 split;[rewrite Back,SP;reflexivity|].
 split;[rewrite Stack,SP,w64_small by (unfold Rows.frame,sp in *;lia);ring|].
 split;[intros g G;apply Saved,SysV.saved_number,G|].
 split.
 { intros x X Y;apply (Symbolic.run_outside _ _ _ _ _ Run);apply not_true_is_false;intro Wr.
   cbn [FA.store_policy State.writable] in Wr;rewrite orb_true_iff,!andb_true_iff,!Z.leb_le,!Z.ltb_lt,DI,SP in Wr;lia. }
 cbv zeta in Bound,Value;rewrite DI in Bound,Value.
 split;[exact Bound|].
 intros j J;specialize (Value j J).
 assert (DLs:forall r v,reg c r=v -> FO.digit_list c r j=D.signed_digits (byte c) v j)
   by (intros r v E;unfold FO.digit_list,FO.digit,D.signed_digits;rewrite E;reflexivity).
 rewrite (DLs RCX _ CX),(DLs R8 _ R8') in Value;exact Value.
Qed.
End Ladder.
