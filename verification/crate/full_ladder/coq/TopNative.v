(* The top digit pair after the seed: the doubling and the two cached
   additions called directly on the accumulator at RBX, with the staged
   affine and even operands at RSP+1280 and RSP+2240. Each call is the
   callee's own contract, composed under the caller's permissions. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Policy.
From Machine.core.theory Require Import Symbolic.
From Machine.core.theory Require Permissions SysV ByteRanges.
From Machine Require Import sym.regions.FlatMemory sym.regions.RegionCore.
From Ed25519Simd Require Import PointFrame PointCore.
From Ed25519Simd.Double4 Require Import Double4Spec.
From Ed25519Simd.Double4 Require Audit.
From Ed25519Simd.CachedAdd Require Import CachedAddABI CachedAddMemory CachedAddSpec.
From Ed25519Simd.CachedAdd Require Audit.
From Ed25519Simd.FullLadder Require LinkedBytes.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=LinkedBytes.symbol_bytes.

Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition four := Eval vm_compute in block 768 2.
Definition affine := Eval vm_compute in block 776 5.
Definition even := Eval vm_compute in block 802 5.
Lemma blocks : decode_block 2 [(0,code)] 768=Some four /\ decode_block 5 [(0,code)] 776=Some affine /\
 decode_block 5 [(0,code)] 802=Some even.
Proof. vm_compute;repeat split. Qed.

Lemma words_load s b k : words s b k=load 8 s (b+8*Z.of_nat k).
Proof. reflexivity. Qed.

Section Top.
Variables (o d a pt base:Z) (dbytes abytes:list Z) (perm:G.permissions) (pol:State.policy).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (text:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (dfit:0<=d /\ d+Z.of_nat(length dbytes)<=2^64)
 (dro:forall j,(j<length dbytes)%nat -> writable pol (d+Z.of_nat j)=false)
 (dtext:forall x,d<=x<d+Z.of_nat(length dbytes) -> G.executable perm x=true)
 (afit:0<=a /\ a+Z.of_nat(length abytes)<=2^64)
 (aro:forall j,(j<length abytes)%nat -> writable pol (a+Z.of_nat j)=false)
 (atext:forall x,a<=x<a+Z.of_nat(length abytes) -> G.executable perm x=true)
 (dcall:Double4.Audit.call dbytes) (acall:CachedAdd.Audit.call abytes)
 (dtarget:d=o+776-20040) (atarget:a=o+802-15714)
 (aligned:base mod 64=0) (frame:0<=base-1360 /\ base+3520<=2^64) (point:0<=pt /\ pt+1280<=2^64)
 (point_frame:pt+1280<=base-1360 \/ base+3520<=pt)
 (dpoint:d+Z.of_nat(length dbytes)<=pt \/ pt+1280<=d)
 (dframe:d+Z.of_nat(length dbytes)<=base-1360 \/ base+3520<=d)
 (apoint:a+Z.of_nat(length abytes)<=pt \/ pt+1280<=a)
 (aframe:a+Z.of_nat(length abytes)<=base-1360 \/ base+3520<=a)
 (dback:~(d<=o+776<d+Z.of_nat(length dbytes)))
 (aback:forall off,off=802 \/ off=822 -> ~(a<=o+off<a+Z.of_nat(length abytes)))
 (read_point:forall x,pt<=x<pt+1280 -> G.readable perm x=true)
 (read_frame:forall x,base-1360<=x<base+3520 -> G.readable perm x=true)
 (write_point:forall x,pt<=x<pt+1280 -> writable pol x=true)
 (write_frame:forall x,base-1360<=x<base -> writable pol x=true).

Local Ltac fin := rewrite ?w64_small by lia;first [reflexivity|lia].

Definition post c t:=reg t RSP=base /\ (forall g,In g SysV.callee_saved -> reg t g=reg c g) /\
 forall x,~(pt<=x<pt+1280) -> ~(base-1360<=x<base) -> byte t x=byte c x.

Local Lemma pad48 e : reg e RSP=base-8 -> pad e=48.
Proof. intro SP;unfold pad;rewrite SP;replace (base-8-8) with (48+(base/64-1)*64) by (pose proof (Z.div_mod base 64);lia).
 rewrite Z.mod_add by lia;reflexivity. Qed.

Local Lemma frame_policy e cache x : reg e RSP=base-8 -> reg e RDI=pt ->
 writable (policy (location e cache) (pad e)) x=true -> writable pol x=true.
Proof.
 intros SP DI X;cbv [PointCore.policy buffers_policy writable] in X;rewrite orb_true_iff,!between_spec in X.
 unfold entry_rsp in X;change PointFrame.point with 1%nat in X;change scratch with 0%nat in X.
 unfold location in X;cbn [origin] in X;rewrite (pad48 e SP),SP,DI in X.
 destruct X as [X|X];[apply write_point|apply write_frame];lia.
Qed.

Local Lemma kept_bytes e cache x : reg e RSP=base-8 -> reg e RDI=pt -> ~(pt<=x<pt+1280) -> ~(base-1360<=x<base) ->
 writable (policy (location e cache) (pad e)) x=false.
Proof.
 intros SP DI X Y;cbv [PointCore.policy buffers_policy writable];unfold entry_rsp.
 change PointFrame.point with 1%nat;change scratch with 0%nat;unfold location;cbn [origin].
 rewrite (pad48 e SP),SP,DI;apply orb_false_iff;rewrite <-!Bool.not_true_iff_false,!between_spec;lia.
Qed.

Theorem double c : loaded c o code -> loaded c d dbytes -> rip c=w64(o+768) -> reg c RBX=pt -> reg c RSP=base ->
 exists k t,G.run perm pol k c=Some t /\ rip t=w64(o+776) /\ post c t /\
 double4_spec (buffer_words (byte c) pt) (buffer_words (byte t) pt).
Proof using All.
 intros Map Map' PC BX SP;assert (Len:Z.of_nat(length code)=895) by reflexivity.
 symbolic_on Map fit ro text (proj1 blocks).
 intros First M1.
 match goal with |- exists k t,G.run perm pol k ?u=Some t /\ _ => rename u into e end.
 assert (ESP:reg e RSP=base-8) by (sym_eval;lia).
 assert (EDI:reg e RDI=pt) by (sym_eval;reflexivity).
 assert (Pad:pad e=48) by exact (pad48 e ESP).
 assert (IP:rip e=d) by (sym_eval;rewrite dtarget;rewrite ?w64_small by lia;lia).
 assert (Back:load 8 e (reg e RSP)=o+776) by (rewrite ESP;sym_eval;first [reflexivity|apply w64_small;lia]).
 assert (Code:loaded e (rip e) dbytes) by (rewrite IP;exact (run_loaded _ _ _ _ _ _ _ First Map' dro)).
 assert (Valid:point_placement (location e 0) (Z.of_nat(length dbytes)) (pad e)).
 { rewrite Pad;unfold point_placement,PointFrame.scratch,PointFrame.point,location;cbn [origin code_base caller_pc].
   rewrite Back,ESP,EDI,IP,Pad;unfold MemoryGeometry.fits64,ByteRanges.disjoint,permitted_padding;cbn [In].
   repeat split;try lia.
   replace (base-8-1288-48) with (base+(-21)*64) by ring;rewrite Z.mod_add by lia;exact aligned. }
 destruct (dcall e Code Valid) as (n & t1 & Body & Ret & Spec).
 pose proof (run_outside _ _ _ _ _ Body) as Kept.
 eapply (run_call perm pol _ _ e (fun u=>u=t1));[| | |exists n,t1;split;[exact Body|reflexivity]|].
 - intros x X;exact (frame_policy e 0 x ESP EDI X).
 - intros x X;apply Permissions.within_spec in X;cbn [location code_base] in X;rewrite IP in X;apply dtext,X.
 - intros x X;cbv [PointCore.permissions RegionAccess.permissions G.readable RegionAccess.in_regions read_regions] in X.
   change PointFrame.point with 1%nat in X;change scratch with 0%nat in X;unfold location in X;cbn [origin app existsb] in X.
   rewrite Pad,ESP,EDI in X;rewrite !orb_true_iff,!Permissions.within_spec in X.
   destruct X as [X|[X|X]];[apply read_point;lia|apply read_frame;lia|discriminate].
 - intros m u Here ->;exists 0%nat,t1;split;[reflexivity|].
   destruct Ret as (Link & Top & Saved).
   split;[rewrite Link,ESP;sym_eval;fin|split;[split;[|split]|]].
   + rewrite Top,ESP;fin.
   + intros g G;rewrite Saved by (apply SysV.saved_number,G);cbn [SysV.callee_saved In] in G.
     repeat destruct G as [<-|G];try contradiction;sym_eval;reflexivity.
   + intros x X Y;rewrite Kept by exact (kept_bytes e 0 x ESP EDI X Y);sym_eval;reflexivity.
   + eapply Double4Spec.spec_ext;[|intros k K;reflexivity|rewrite EDI in Spec;exact Spec].
     intros k K;rewrite !words_load;sym_eval;reflexivity.
Qed.
Local Lemma add_policy e x : reg e RSP=base-8 -> reg e RDI=pt ->
 writable (policy (location e (reg e RSI)) (pad e)) x=true -> writable pol x=true.
Proof. apply frame_policy. Qed.

Theorem add (f:bool) c : loaded c o code -> loaded c a abytes ->
 rip c=w64(o+if f then 776 else 802) -> reg c RBX=pt -> reg c RSP=base ->
 exists k t,G.run perm pol k c=Some t /\ rip t=w64(o+if f then 802 else 822) /\ post c t /\
 cached_add_spec f f (buffer_words (byte c) pt) (buffer_words (byte c) (base+if f then 1280 else 2240))
   (buffer_words (byte t) pt).
Proof using All.
 intros Map Map' PC BX SP;assert (Len:Z.of_nat(length code)=895) by reflexivity.
 assert (Back':~(a<=o+(if f then 802 else 822)<a+Z.of_nat(length abytes))) by (apply aback;destruct f;auto).
 destruct f;[symbolic_on Map fit ro text (proj1 (proj2 blocks))|symbolic_on Map fit ro text (proj2 (proj2 blocks))].
 all: intros First M1.
 all: match goal with |- exists k t,G.run perm pol k ?u=Some t /\ _ => rename u into e end.
 all: assert (ESP:reg e RSP=base-8) by (sym_eval;lia).
 all: assert (EDI:reg e RDI=pt) by (sym_eval;reflexivity).
 all: assert (Pad:pad e=48) by exact (pad48 e ESP).
 all: assert (IP:rip e=a) by (sym_eval;rewrite atarget;rewrite ?w64_small by lia;lia).
 all: assert (Code:loaded e (rip e) abytes) by (rewrite IP;exact (run_loaded _ _ _ _ _ _ _ First Map' aro)).
 1: assert (ESI:reg e RSI=base+1280) by (sym_eval;fin).
 2: assert (ESI:reg e RSI=base+2240) by (sym_eval;fin).
 1: assert (Back:load 8 e (reg e RSP)=o+802) by (rewrite ESP;sym_eval;fin).
 2: assert (Back:load 8 e (reg e RSP)=o+822) by (rewrite ESP;sym_eval;fin).
 1: assert (Flags:reg e RDX=flag_word true /\ reg e RCX=flag_word true) by (split;sym_eval;reflexivity).
 2: assert (Flags:reg e RDX=flag_word false /\ reg e RCX=flag_word false) by (split;sym_eval;reflexivity).
 1: assert (Valid:valid_placement true (location e (reg e RSI)) (Z.of_nat(length abytes)) (pad e)).
 3: assert (Valid:valid_placement false (location e (reg e RSI)) (Z.of_nat(length abytes)) (pad e)).
 1,3: rewrite Pad;unfold valid_placement,point_placement,PointFrame.scratch,PointFrame.point,cached,cache_length,location;
   cbn [origin code_base caller_pc];rewrite Back,ESP,EDI,ESI,IP,Pad;
   unfold MemoryGeometry.fits64,ByteRanges.disjoint,permitted_padding;cbn [In];repeat split;try lia;
   replace (base-8-1288-48) with (base+(-21)*64) by ring;rewrite Z.mod_add by lia;exact aligned.
 all: destruct Flags as [DX CX].
 all: match type of Valid with valid_placement ?af _ _ _ =>
   destruct (acall af af e Code Valid DX CX) as (n & t1 & Body & Ret & Spec) end.
 all: pose proof (run_outside _ _ _ _ _ Body) as Kept.
 all: eapply (run_call perm pol _ _ e (fun u=>u=t1));[| | |exists n,t1;split;[exact Body|reflexivity]|].
 1,5: intros x X;exact (frame_policy e _ x ESP EDI X).
 1,4: intros x X;apply Permissions.within_spec in X;cbn [location code_base] in X;rewrite IP in X;apply atext,X.
 1,3: intros x X;cbv [PointCore.permissions RegionAccess.permissions G.readable RegionAccess.in_regions read_regions
        CachedAdd.Audit.operand] in X;
   change PointFrame.point with 1%nat in X;change scratch with 0%nat in X;change cached with 2%nat in X;
   unfold location in X;cbn [origin app existsb cache_length] in X;
   rewrite Pad,ESP,EDI,ESI in X;rewrite !orb_true_iff,!Permissions.within_spec in X;
   destruct X as [X|[X|[X|X]]];first [apply read_point;lia|apply read_frame;lia|discriminate].
 all: intros m u Here ->;exists 0%nat,t1;split;[reflexivity|].
 all: destruct Ret as (Link & Top & Saved).
 all: split;[rewrite Link,ESP;sym_eval;fin|split;[split;[|split]|]].
 1,5: rewrite Top,ESP;fin.
 1,4: intros g G;rewrite Saved by (apply SysV.saved_number,G);cbn [SysV.callee_saved In] in G;
   repeat destruct G as [<-|G];try contradiction;sym_eval;reflexivity.
 1,3: intros x X Y;rewrite Kept by exact (kept_bytes e _ x ESP EDI X Y);sym_eval;reflexivity.
 all: rewrite EDI,ESI in Spec;eapply CachedAddSpec.spec_ext;[| |intros k K;reflexivity|exact Spec].
 all: intros k K;rewrite !words_load;sym_eval;reflexivity.
Qed.
End Top.
