(* The wrapper's five calls enter double4 and cached-add at their linked
   addresses. Each callee's own contract is run under the wrapper's
   permissions and store policy: its code is one of the three texts, its
   reads lie in the point, the staged caches or the private stack, and its
   stores in the point or the private stack below the wrapper's saved slots. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Program Policy ByteRanges.
From Machine.core.theory Require Symbolic Permissions SysV BlockAccess.
From Machine Require Import sym.regions.FlatMemory sym.regions.MemoryGeometry sym.regions.RegionCore.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd Require Import PointFrame PointCore.
From Ed25519Simd.Double4 Require Double4Spec Audit.
From Ed25519Simd.CachedAdd Require Import CachedAddABI CachedAddMemory CachedAddSpec.
From Ed25519Simd.CachedAdd Require Audit.
From Ed25519Simd.LadderStep Require Import LinkedBytes Callees Audit.
Import ListNotations. Local Open Scope Z_scope.
Module G := Machine.core.Access.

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

(* The return address lies in the wrapper, which neither callee overlaps. *)
Lemma callee_entry e base raw (ret:Z) cache_arg :
 In (base,raw) texts -> base<>wrapper_pc -> reg e RSP=sc+1288+pad -> reg e RDI=pt ->
 rip e=w64(slide+base) -> load 8 e (reg e RSP)=ret -> slide+wrapper_pc<=ret<slide+wrapper_pc+wrapper_size ->
 PointCore.pad e=pad /\ code_base (location e cache_arg)=slide+base /\ point_placement (location e cache_arg) (Z.of_nat(length raw)) (PointCore.pad e).
Proof.
 intros Member Other SP Pt PC Ret Inside.
 pose proof (stack_fits _ _ _ _ _ Place) as Stack;pose proof (point_fits _ _ _ _ _ Place) as PF.
 pose proof (scratch_aligned _ _ _ _ _ Place) as Al;pose proof (point_stack _ _ _ _ _ Place) as PS.
 pose proof pad_cases as Pads.
 assert (Text:In(base,Z.of_nat(length raw)) [(wrapper_pc,wrapper_size);(double4_pc,dsize);(cached_pc,asize)])
  by (destruct Member as [Eq|[Eq|[Eq|[]]]];injection Eq as <- <-;repeat first [left;reflexivity|right]).
 destruct (code_regions _ _ _ _ _ Place _ _ Text) as [Fit [CP [CC CS]]].
 destruct (code_regions _ _ _ _ _ Place _ _ (or_introl eq_refl)) as [WFit _].
 assert (Apart:disjoint (slide+wrapper_pc) wrapper_size (slide+base) (Z.of_nat(length raw))).
 { destruct images_apart as [A1 [A2 _]];destruct Member as [Eq|[Eq|[Eq|[]]]];injection Eq as <- <-;
   [contradiction|unfold disjoint in *;unfold doubling_bytes,dsize in *;lia|unfold disjoint in *;unfold addition_bytes,asize in *;lia]. }
 assert (Pad:PointCore.pad e=pad).
 { unfold PointCore.pad;rewrite SP;replace (sc+1288+pad-8) with (pad+(sc/64+20)*64) by (pose proof (Z.div_mod sc 64 ltac:(lia));lia).
   rewrite Z.mod_add,Z.mod_small by lia;reflexivity. }
 assert (Base:code_base (location e cache_arg)=slide+base) by (unfold location;cbn [code_base];rewrite PC;apply w64_small;unfold fits64 in Fit;
   assert (0<Z.of_nat(length raw)) by (destruct Member as [Eq|[Eq|[Eq|[]]]];injection Eq as <- <-;vm_compute;reflexivity);lia).
 split;[exact Pad|split;[exact Base|]].
 assert (Lp:origin (location e cache_arg) point=pt) by exact Pt.
 assert (Ls:origin (location e cache_arg) scratch=sc) by (cbv [location origin scratch];rewrite SP,Pad;ring).
 assert (Lr:caller_pc (location e cache_arg)=ret) by exact Ret.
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

Theorem double_at e ret : loaded e (slide+double4_pc) doubling_bytes -> rip e=w64(slide+double4_pc) ->
 reg e RSP=sc+1288+pad -> reg e RDI=pt -> load 8 e (reg e RSP)=ret -> slide+wrapper_pc<=ret<slide+wrapper_pc+wrapper_size ->
 exists n u,G.run perm pol n e=Some u /\ returned e u /\
 Double4Spec.double4_spec (words e pt) (words u pt).
Proof.
 intros Map PC SP Pt Ret Inside.
 assert (Member:In (double4_pc,doubling_bytes) texts) by (right;left;reflexivity).
 destruct (callee_entry e double4_pc doubling_bytes ret 0 Member ltac:(vm_compute;discriminate) SP Pt PC Ret Inside)
   as [Pad [Base Placed]].
 assert (Code:loaded e (rip e) doubling_bytes).
 { change (loaded e (code_base (location e 0)) doubling_bytes);rewrite Base;exact Map. }
 destruct (double_contract e Code Placed) as (n & u & Run & Back & Spec).
 assert (Pt':origin (location e 0) point=pt) by exact Pt.
 assert (Sc:origin (location e 0) scratch=sc) by (cbv [location origin scratch];rewrite SP,Pad;ring).
 exists n,u;split.
 - exact (Permissions.run_weaken _ _ _ _ n (callee_policy _ _ Pt' Sc Pad) (callee_fetch _ (PointCore.pad e) _ _ nil Member Base)
     (callee_read _ _ doubling_bytes nil Pt' Sc Pad (fun a size (H:In (a,size) nil)=>match H with end)) e u Run).
 - destruct Back as (Link & Top & Saved);split;[|rewrite Pt in Spec;exact Spec].
   split;[exact Link|split;[exact Top|split;[exact Saved|]]].
   intros x X Y;apply (Symbolic.run_outside _ _ _ _ _ Run).
   unfold PointCore.policy,buffers_policy;cbn [State.writable];unfold entry_rsp;rewrite Pt',Sc,Pad.
   apply orb_false_iff;rewrite <-!Bool.not_true_iff_false,!between_spec;lia.
Qed.

Theorem add_at e ret f a d : loaded e (slide+cached_pc) addition_bytes -> rip e=w64(slide+cached_pc) ->
 reg e RSP=sc+1288+pad -> reg e RDI=pt -> reg e RSI=cache+d -> reg e RDX=flag_word f -> reg e RCX=flag_word a ->
 0<=d -> d+cache_length a<=3520 ->
 load 8 e (reg e RSP)=ret -> slide+wrapper_pc<=ret<slide+wrapper_pc+wrapper_size ->
 exists n u,G.run perm pol n e=Some u /\ returned e u /\
 cached_add_spec f a (words e pt) (words e (cache+d)) (words u pt).
Proof.
 intros Map PC SP Pt Rs F A D0 D1 Ret Inside.
 assert (Member:In (cached_pc,addition_bytes) texts) by (right;right;left;reflexivity).
 destruct (callee_entry e cached_pc addition_bytes ret (reg e RSI) Member ltac:(vm_compute;discriminate) SP Pt PC Ret Inside)
   as [Pad [Base Placed]].
 assert (Code:loaded e (rip e) addition_bytes) by (change (loaded e (code_base (location e (reg e RSI))) addition_bytes);rewrite Base;exact Map).
 pose proof (cache_fits _ _ _ _ _ Place) as CF;pose proof (cache_point _ _ _ _ _ Place) as CP.
 pose proof (cache_stack _ _ _ _ _ Place) as CS;pose proof pad_cases as Pads.
 assert (Member':In(cached_pc,Z.of_nat(length addition_bytes)) [(wrapper_pc,wrapper_size);(double4_pc,dsize);(cached_pc,asize)])
  by (right;right;left;reflexivity).
 destruct (code_regions _ _ _ _ _ Place _ _ Member') as [_ [_ [CC _]]].
 assert (Valid:valid_placement a (location e (reg e RSI)) (Z.of_nat(length addition_bytes)) (PointCore.pad e)).
 { split;[exact Placed|].
   assert (Lc:origin (location e (reg e RSI)) cached=cache+d) by exact Rs.
   assert (Lp:origin (location e (reg e RSI)) PointFrame.point=pt) by exact Pt.
   assert (Ls:origin (location e (reg e RSI)) scratch=sc) by (cbv [location origin scratch];rewrite SP,Pad;ring).
   rewrite Lc,Lp,Ls,Base,Pad;assert (0<cache_length a<=1280) by (destruct a;cbv;split;congruence).
   unfold fits64,disjoint in *;repeat split;lia. }
 destruct (add_contract f a e Code Valid F A) as (n & u & Run & Back & Spec).
 assert (Pt':origin (location e (reg e RSI)) point=pt) by exact Pt.
 assert (Sc:origin (location e (reg e RSI)) scratch=sc) by (cbv [location origin scratch];rewrite SP,Pad;ring).
 exists n,u;split.
 - refine (Permissions.run_weaken _ _ _ _ n (callee_policy _ _ Pt' Sc Pad) (callee_fetch _ (PointCore.pad e) _ _ _ Member Base)
     (callee_read _ _ addition_bytes (Ed25519Simd.CachedAdd.Audit.operand (location e (reg e RSI)) a) Pt' Sc Pad _) e u Run).
   intros b size [Eq|[]];injection Eq as <- <-;change (cache<=reg e RSI /\ reg e RSI+cache_length a<=cache+3520);lia.
 - destruct Back as (Link & Top & Saved);split;[|rewrite Pt,Rs in Spec;exact Spec].
   split;[exact Link|split;[exact Top|split;[exact Saved|]]].
   intros x X Y;apply (Symbolic.run_outside _ _ _ _ _ Run).
   unfold PointCore.policy,buffers_policy;cbn [State.writable];unfold entry_rsp;rewrite Pt',Sc,Pad.
   apply orb_false_iff;rewrite <-!Bool.not_true_iff_false,!between_spec;lia.
Qed.
End Calls.
