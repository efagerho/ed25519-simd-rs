(* The deferred wrapper's five calls enter the private doubling, the public
   cached addition and the private affine addition at their linked
   addresses. Each entry's core contract runs under the wrapper's
   permissions and store policy: its code is one of the two point images,
   its reads lie in the point, the staged caches or the private stack, and
   its stores in the point or the private stack below the wrapper's slots.
   Compiled as LadderStep.CallSites. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Program Policy ByteRanges.
From Machine.core.theory Require Symbolic Permissions SysV BlockAccess.
From Machine Require Import sym.regions.FlatMemory sym.regions.MemoryGeometry sym.regions.RegionCore.
From Machine Require sym.regions.RegionAccess sym.regions.Blocks.
From Ed25519Simd Require Import PointFrame PointCore PointResults.
From Ed25519Simd.CachedAdd Require Import CachedAddABI CachedAddMemory.
From Ed25519Simd.Point Require DoubleBytes AddBytes DoublePath AddPath Frame Concrete.
From Ed25519Simd.Point Require Audit.
From Ed25519Simd.LadderStep Require Import LinkedBytes Callees Audit.
Import ListNotations. Local Open Scope Z_scope.
Module G := Machine.core.Access.
Module PF := Ed25519Simd.Point.Frame.
Module PA := Ed25519Simd.Point.AddPath.
Module PC := Ed25519Simd.Point.Concrete.
Module P := Ed25519Simd.Point.Audit.

Definition target k := match k with PF.Doubling _ => double4_pc | PF.Addition _ => cached_pc end.
Definition bytes_of k := match k with PF.Doubling _ => doubling_bytes | PF.Addition _ => addition_bytes end.
Lemma image_bytes k : Blocks.image (PF.body k)=bytes_of k.
Proof. destruct k;[exact (proj1 DoublePath.double_image)|exact (proj1 AddPath.add_image)]. Qed.
Lemma target_text k : In (target k,bytes_of k) texts.
Proof. destruct k;[right;left|right;right;left];reflexivity. Qed.
Lemma target_size k : In (target k,PF.size k) [(wrapper_pc,wrapper_size);(double4_pc,dsize);(cached_pc,asize)].
Proof. destruct k;[right;left|right;right;left];reflexivity. Qed.
Lemma offsets k : 0<=P.entry_offset k<PF.size k /\ target k=PC.base_pc k.
Proof. destruct k as [[]|[[] []|]];split;vm_compute;try reflexivity;split;congruence. Qed.
Lemma images_apart : disjoint wrapper_pc wrapper_size double4_pc dsize /\
 disjoint wrapper_pc wrapper_size cached_pc asize /\ disjoint double4_pc dsize cached_pc asize.
Proof. vm_compute;intuition discriminate. Qed.

Section Calls.
Variables (slide sc pad pt cache:Z).
Hypothesis Place:placement_ok slide sc pad pt cache.
Local Notation perm:=(permissions slide sc pad pt cache).
Local Notation pol:=(store_policy sc pad pt).

Lemma pad_cases : pad=0 \/ pad=16 \/ pad=32 \/ pad=48.
Proof. destruct (padding_ok _ _ _ _ _ Place) as [<-|[<-|[<-|[<-|[]]]]];auto. Qed.

(* The return address lies in the wrapper, which neither image overlaps. *)
Lemma callee_entry k e ret :
 rip e=w64(slide+target k+P.entry_offset k) -> reg e RSP=sc+1288+pad -> reg e RDI=pt ->
 load 8 e (reg e RSP)=ret -> slide+wrapper_pc<=ret<slide+wrapper_pc+wrapper_size ->
 PointCore.pad e=pad /\ code_base (P.located k e)=slide+target k /\
 point_placement (P.located k e) (PF.size k) (PointCore.pad e).
Proof.
 intros PC SP Pt Ret Inside.
 pose proof (stack_fits _ _ _ _ _ Place) as Stack;pose proof (point_fits _ _ _ _ _ Place) as PF0.
 pose proof (scratch_aligned _ _ _ _ _ Place) as Al;pose proof (point_stack _ _ _ _ _ Place) as PS.
 pose proof pad_cases as Pads;pose proof (offsets k) as [Off _].
 destruct (code_regions _ _ _ _ _ Place _ _ (target_size k)) as [Fit [CP [CC CS]]].
 destruct (code_regions _ _ _ _ _ Place _ _ (or_introl eq_refl)) as [WFit _].
 assert (Apart:disjoint (slide+wrapper_pc) wrapper_size (slide+target k) (PF.size k)).
 { destruct images_apart as [A1 [A2 _]];destruct k;cbn [target];unfold disjoint in *;
   [change (PF.size _) with dsize|change (PF.size _) with asize];lia. }
 assert (Pad:PointCore.pad e=pad).
 { unfold PointCore.pad;rewrite SP;replace (sc+1288+pad-8) with (pad+(sc/64+20)*64) by (pose proof (Z.div_mod sc 64 ltac:(lia));lia).
   rewrite Z.mod_add,Z.mod_small by lia;reflexivity. }
 assert (Base:code_base (P.located k e)=slide+target k).
 { unfold P.located;cbn [code_base];rewrite PC,w64_small by (unfold fits64 in Fit;lia);ring. }
 split;[exact Pad|split;[exact Base|]].
 assert (Lp:origin (P.located k e) point=pt) by exact Pt.
 assert (Ls:origin (P.located k e) scratch=sc) by (cbv [P.located origin scratch];rewrite SP,Pad;ring).
 assert (Lr:caller_pc (P.located k e)=ret) by exact Ret.
 unfold point_placement;rewrite Pad,Base,Lp,Ls,Lr.
 unfold fits64,disjoint in *;repeat split;try lia;try apply (padding_ok _ _ _ _ _ Place).
Qed.

Lemma callee_policy loc gap : origin loc point=pt -> origin loc scratch=sc -> gap=pad ->
 includes pol (PointCore.policy loc gap).
Proof.
 intros P S ->;intros x X;unfold PointCore.policy,store_policy,buffers_policy in *;cbn [State.writable] in *.
 rewrite orb_true_iff,!between_spec in *;unfold entry_rsp in X;rewrite P,S in X;lia.
Qed.

Lemma callee_fetch loc gap base raw extra : In (base,raw) texts -> code_base loc=slide+base ->
 forall x,G.executable (PointCore.permissions loc gap raw extra) x=true -> G.executable perm x=true.
Proof.
 intros Member Base x X;apply Permissions.within_spec in X;rewrite Base in X.
 exact (BlockAccess.image_member _ _ _ _ _ Member X).
Qed.

Lemma callee_read loc gap raw extra : origin loc point=pt -> origin loc scratch=sc -> gap=pad ->
 (forall a size,In (a,size) extra -> cache<=a /\ a+size<=cache+3520) ->
 forall x,G.readable (PointCore.permissions loc gap raw extra) x=true -> G.readable perm x=true.
Proof.
 intros P S -> Cache x Read;apply existsb_exists in Read as [[a width] [Region InRange]];apply Permissions.within_spec in InRange.
 unfold read_regions in Region;cbn [app] in Region;destruct Region as [Eq|[Eq|Other]].
 - apply pair_equal_spec in Eq as [<- <-];rewrite P in InRange;eapply RegionAccess.byte_region;[now left|exact InRange].
 - apply pair_equal_spec in Eq as [<- <-];rewrite S in InRange;eapply RegionAccess.byte_region with (base:=sc-16) (size:=1344+pad);
   [now right;right;left|lia].
 - specialize (Cache _ _ Other);eapply RegionAccess.byte_region with (base:=cache) (size:=3520);[now right;left|lia].
Qed.

(* What the wrapper keeps from a call: the return, the frame below its saved
   slots, and the routine's specification. *)
Definition returned e u := rip u=load 8 e (reg e RSP) /\ reg u RSP=w64(reg e RSP+8) /\
 (forall g,In (Z.to_nat (gpr_num g)) SysV.sysv_saved -> reg u g=reg e g) /\
 forall x,~(pt<=x<pt+1280) -> ~(sc-16<=x<sc+1288+pad) -> byte u x=byte e x.

(* One call of entry [k]; an addition reads its cache [d] bytes into the
   wrapper's caches. *)
Definition operand_at k e d := match k with PF.Doubling _ => True
 | PF.Addition m => reg e RSI=cache+d /\ 0<=d /\ d+cache_length (PA.affine m)<=3520 end.
Theorem point_at k e ret d : loaded e (slide+target k) (bytes_of k) ->
 rip e=w64(slide+target k+P.entry_offset k) -> reg e RSP=sc+1288+pad -> reg e RDI=pt ->
 P.mode_registers k e -> operand_at k e d ->
 load 8 e (reg e RSP)=ret -> slide+wrapper_pc<=ret<slide+wrapper_pc+wrapper_size ->
 exists n u,G.run perm pol n e=Some u /\ returned e u /\
 PC.buffers_spec k (words e pt) (words e (cache+d)) (words u pt).
Proof.
 intros Map PC SP Pt Mode D Ret Inside.
 destruct (callee_entry k e ret PC SP Pt Ret Inside) as [Pad [Base Placed]].
 assert (Code:loaded e (code_base (P.located k e)) (Blocks.image (PF.body k))) by (rewrite Base,image_bytes;exact Map).
 assert (Pt':origin (P.located k e) point=pt) by exact Pt.
 assert (Sc:origin (P.located k e) scratch=sc) by (cbv [P.located origin scratch];rewrite SP,Pad;ring).
 assert (Valid:PF.placement_ok k (P.located k e) (PointCore.pad e)).
 { destruct k as [b|m];[exact Placed|destruct D as [Rs [D0 D1]]].
   pose proof (cache_fits _ _ _ _ _ Place) as CF;pose proof (cache_point _ _ _ _ _ Place) as CP.
   pose proof (cache_stack _ _ _ _ _ Place) as CS;pose proof pad_cases as Pads.
   destruct (code_regions _ _ _ _ _ Place _ _ (target_size (PF.Addition m))) as [_ [_ [CC _]]].
   split;[exact Placed|].
   assert (Lc:origin (P.located (PF.Addition m) e) cached=cache+d) by exact Rs.
   rewrite Lc,Pt',Sc,Base,Pad;assert (0<cache_length (PA.affine m)<=1280) by (destruct (PA.affine m);cbv;split;congruence).
   unfold fits64,disjoint in *;repeat split;lia. }
 destruct (Ed25519Simd.LadderStep.Callees.point_contract k e Code Valid Mode) as (n & u & Run & Back & Spec).
 rewrite (image_bytes k) in Run.
 exists n,u;split.
 - refine (Permissions.run_weaken _ _ _ _ n (callee_policy _ _ Pt' Sc Pad)
     (callee_fetch _ (PointCore.pad e) _ _ _ (target_text k) Base)
     (callee_read _ _ _ (P.operands k (P.located k e)) Pt' Sc Pad _) e u Run).
   intros b size;destruct k as [|m];cbn [P.operands];[intros []|intros [Eq|[]]];injection Eq as <- <-.
   destruct D as [Rs [D0 D1]].
   change (cache<=reg e RSI /\ reg e RSI+cache_length (PA.affine m)<=cache+3520);lia.
 - destruct Back as (Link & Top & Saved);split.
   + split;[exact Link|split;[exact Top|split;[exact Saved|]]].
     intros x X Y;apply (Symbolic.run_outside _ _ _ _ _ Run).
     unfold PointCore.policy,buffers_policy;cbn [State.writable];unfold entry_rsp;rewrite Pt',Sc,Pad.
     apply orb_false_iff;rewrite <-!Bool.not_true_iff_false,!between_spec;lia.
   + destruct k as [b|m];rewrite Pt in Spec;[exact Spec|].
     destruct D as [Rs _];rewrite Rs in Spec;exact Spec.
Qed.
End Calls.
