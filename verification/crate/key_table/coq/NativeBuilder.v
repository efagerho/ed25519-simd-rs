(* The production table builder, called on the core machine. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Memory Images BlockAccess ByteRanges.
From Machine.core.theory Require Permissions SysV.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.CachedAdd Require Audit Object.
From Ed25519Simd.Decode Require DecoderBytes HelperBytes.
From Ed25519Simd.KeyTable Require ObjectBytes CachedBytes Frame NativeTable IdentityAccess ReturnNative.
From Ed25519Simd.KeyTable Require FieldNative PassNative BuilderNative PackingNative.
Import ListNotations. Local Open Scope Z_scope.

Definition footprint sp pt dst x:=sp-2424<=x<sp \/ pt<=x<pt+1280 \/ dst<=x<dst+21760.
Definition store_policy sp pt dst:=State.Policy (fun x=>Permissions.within (sp-2424) 2424 x ||
 Permissions.within pt 1280 x || Permissions.within dst 21760 x).
Lemma stores_spec sp pt dst x : State.writable (store_policy sp pt dst) x=true <-> footprint sp pt dst x.
Proof. unfold store_policy,footprint;cbn [State.writable];rewrite !orb_true_iff,!Permissions.within_spec;intuition lia. Qed.

(* Fetch and read permissions of the eight passes, the cached additions and
   the epilogue: the field operands, the two return slots of the field
   kernels, the cached addition's frame and cache, and the saved registers. *)
Definition field_permissions bias sp pt:=G.Permissions (BlockAccess.image_byte bias FieldNative.images)
 (RegionAccess.in_regions [(pt,1280);(Frame.staging sp-24,24);(bias+HelperBytes.address+0xde0,32);
   (bias+ObjectBytes.address+2048,232)]).
Definition cached_permissions bias sp pt:=
 G.Permissions (Permissions.within (bias+CachedBytes.address) (Z.of_nat(length CachedBytes.symbol_bytes)))
 (RegionAccess.in_regions [(pt,1280);(Frame.staging sp-1344-16,1312+48);(Frame.staging sp,960)]).
Definition permissions bias sp pt (dst:Z):=Permissions.join
 (Permissions.join (field_permissions bias sp pt) (cached_permissions bias sp pt)) (ReturnNative.permissions bias sp).

Section Call.
Variables (bias:Z) (s:state) (pol:policy).
Local Notation sp:=(reg s RSP).
Local Notation pt:=(reg s RDI).
Local Notation dst:=(reg s RSI).
Local Notation perm:=(permissions bias sp pt dst).
Local Notation o:=(bias+ObjectBytes.address).
Hypotheses (entry:rip s=w64(bias+ObjectBytes.address)) (eight:reg s RDX=8)
 (place:Frame.placement [] 8 sp pt dst) (aligned:(bias+DecoderBytes.address) mod 64=0)
 (map:images_ok bias BuilderNative.images s) (ro:readonly bias BuilderNative.images pol)
 (writes:forall x,footprint sp pt dst x -> writable pol x=true).

Local Lemma reads lo hi : (forall x,lo<=x<hi -> G.readable (field_permissions bias sp pt) x=true \/
 G.readable (cached_permissions bias sp pt) x=true \/ G.readable (ReturnNative.permissions bias sp) x=true) ->
 forall x,lo<=x<hi -> G.readable perm x=true.
Proof. intros R x X;cbn [permissions Permissions.join G.readable];rewrite !orb_true_iff;destruct (R x X) as [A|[A|A]];auto. Qed.
Local Ltac member:=solve [repeat (first [left;reflexivity|right])].
Local Ltac region b n:=first [left;apply (RegionAccess.byte_region _ b n);[member|lia]
 |right;left;apply (RegionAccess.byte_region _ b n);[member|lia]].

Theorem call : exists initialized,G.run (IdentityAccess.permissions bias) pol IdentityAccess.ticks s=Some initialized /\
 NativeTable.center dst (byte initialized) /\
 exists n t,G.run perm pol n initialized=Some t /\ rip t=load 8 s sp /\ reg t RSP=w64(sp+8) /\
 (forall g,In g SysV.callee_saved -> reg t g=reg s g) /\
 (forall x,Frame.keep sp pt dst x -> ~(sp-48<=x<sp) -> byte t x=byte s x) /\
 (load 8 t (sp-8)=reg s RBP /\ load 8 t (sp-16)=reg s RBX /\ load 8 t (sp-24)=reg s R12 /\
  load 8 t (sp-32)=reg s R13 /\ load 8 t (sp-40)=reg s R14 /\ load 8 t (sp-48)=reg s R15) /\
 NativeTable.contents dst (buffer_words (byte s) pt) (byte t).
Proof.
 assert (Fits:forall a bs,In (a,bs) BuilderNative.images -> 0<=bias+a /\ bias+a+Z.of_nat(length bs)<=2^64)
   by (intros a bs M;exact (proj2 (map a bs M))).
 destruct (Fits _ _ (or_introl eq_refl)) as [OL OH];destruct (Fits _ _ (or_intror (or_introl eq_refl))) as [DL DH].
 assert (Gap:ObjectBytes.address=DecoderBytes.address-2304) by reflexivity.
 eapply BuilderNative.built;try eassumption.
 - intros a bs M j J;cbn [permissions Permissions.join G.executable];rewrite !orb_true_iff.
   destruct M as [E|[E|[E|[E|[]]]]];injection E as <- <-.
   + do 2 left;apply (BlockAccess.image_member _ _ ObjectBytes.address ObjectBytes.symbol_bytes);[now left|lia].
   + do 2 left;apply (BlockAccess.image_member _ _ DecoderBytes.address DecoderBytes.symbol_bytes);[now right;left|lia].
   + do 2 left;apply (BlockAccess.image_member _ _ HelperBytes.address HelperBytes.symbol_bytes);[now right;right;left|lia].
   + left;right;apply Permissions.within_spec;lia.
 - exact (CachedAdd.Audit.core_return _ CachedAdd.Object.assembled_cached_add_correct).
 - intros d D c;apply PackingNative.packed;
     first [exact (proj2 (map _ _ (or_introl eq_refl)))|exact (ro _ _ (or_introl eq_refl))|lia|idtac].
   + intros j J;cbn [permissions Permissions.join G.executable];rewrite !orb_true_iff;do 2 left.
     apply BlockAccess.image_member with (a:=ObjectBytes.address) (bs:=ObjectBytes.symbol_bytes);[now left|lia].
   + apply reads;intros x X;region (bias+ObjectBytes.address+2048) 232.
   + destruct place as (_ & _ & _ & _ & _ & T & _);unfold MemoryGeometry.fits64 in T;cbn in T;lia.
   + intros x X;apply writes;right;right;pose proof (BuilderNative.rows_cells _ d x ltac:(lia) X);lia.
   + rewrite Gap,Z.add_sub_assoc,Zminus_mod,aligned;reflexivity.
 - apply reads;intros x X;region (reg s RDI) 1280.
 - apply reads;intros x X;region (bias+HelperBytes.address+0xde0) 32.
 - apply reads;intros x X;region (bias+ObjectBytes.address+2048) 232.
 - apply reads;intros x X;destruct (Z_lt_ge_dec x (Frame.staging sp)).
   + region (Frame.staging sp-1344-16) (1312+48).
   + region (Frame.staging sp) 960.
 - apply reads;intros x X;do 2 right;apply Permissions.within_spec;lia.
 - rewrite entry;f_equal;ring.
 - reflexivity.
 - reflexivity.
 - reflexivity.
Qed.
End Call.
