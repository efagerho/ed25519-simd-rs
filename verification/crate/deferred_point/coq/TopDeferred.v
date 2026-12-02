(* The top digit pair of the deferred ladder after the seed: the private
   doubling, the private affine addition and the public cached addition,
   called directly on the accumulator at RBX with the staged affine and even
   operands at RSP+1280 and RSP+2240. Each call is the entry's own core
   contract, composed under the caller's permissions. Compiled as
   FullLadder.TopNative. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Policy.
From Machine.core.theory Require Import Symbolic.
From Machine.core.theory Require Permissions SysV ByteRanges.
From Machine Require Import sym.regions.FlatMemory sym.regions.RegionCore.
From Machine Require sym.regions.Blocks.
From Ed25519Simd Require Import PointFrame PointCore PointResults.
From Ed25519Simd.CachedAdd Require Import CachedAddABI CachedAddMemory.
From Ed25519Simd.Point Require Double Add AddPath Frame Concrete Arithmetic Audit.
From Ed25519Simd.Point Require DoublePath.
From Ed25519Simd.LadderStep Require Callees.
From Ed25519Simd.FullLadder Require LinkedBytes.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=LinkedBytes.symbol_bytes.
Module PF := Ed25519Simd.Point.Frame.
Module PA := Ed25519Simd.Point.AddPath.
Module PC := Ed25519Simd.Point.Concrete.
Module P := Ed25519Simd.Point.Audit.

Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition four := Eval vm_compute in block 768 2.
Definition affine := Eval vm_compute in block 776 3.
Definition even := Eval vm_compute in block 792 5.
Lemma blocks : decode_block 2 [(0,code)] 768=Some four /\ decode_block 3 [(0,code)] 776=Some affine /\
 decode_block 5 [(0,code)] 792=Some even.
Proof. vm_compute;repeat split. Qed.
Lemma public_offset : P.entry_offset (PF.Addition (PA.Public false false))=15 /\
 P.entry_offset (PF.Addition PA.PrivateAffine)=0 /\ P.entry_offset (PF.Doubling true)=0.
Proof. vm_compute;repeat split. Qed.

Lemma words_load s b k : words s b k=load 8 s (b+8*Z.of_nat k).
Proof. reflexivity. Qed.

Section Top.
Variables (o d a pt base:Z) (perm:G.permissions) (pol:State.policy).
Local Notation dbytes:=Ed25519Simd.LadderStep.Callees.doubling_bytes.
Local Notation abytes:=Ed25519Simd.LadderStep.Callees.addition_bytes.
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (text:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (dfit:0<=d /\ d+Z.of_nat(length dbytes)<=2^64)
 (dro:forall j,(j<length dbytes)%nat -> writable pol (d+Z.of_nat j)=false)
 (dtext:forall x,d<=x<d+Z.of_nat(length dbytes) -> G.executable perm x=true)
 (afit:0<=a /\ a+Z.of_nat(length abytes)<=2^64)
 (aro:forall j,(j<length abytes)%nat -> writable pol (a+Z.of_nat j)=false)
 (atext:forall x,a<=x<a+Z.of_nat(length abytes) -> G.executable perm x=true)
 (dcall:P.call (PF.Doubling true)) (acall:forall m,P.call (PF.Addition m))
 (dtarget:d=o+776-12616) (atarget:a=o+792-8248) (etarget:a+15=o+812-8253)
 (aligned:base mod 64=0) (frame:0<=base-1360 /\ base+3520<=2^64) (point:0<=pt /\ pt+1280<=2^64)
 (point_frame:pt+1280<=base-1360 \/ base+3520<=pt)
 (dpoint:d+Z.of_nat(length dbytes)<=pt \/ pt+1280<=d)
 (dframe:d+Z.of_nat(length dbytes)<=base-1360 \/ base+3520<=d)
 (apoint:a+Z.of_nat(length abytes)<=pt \/ pt+1280<=a)
 (aframe:a+Z.of_nat(length abytes)<=base-1360 \/ base+3520<=a)
 (dback:~(d<=o+776<d+Z.of_nat(length dbytes)))
 (aback:forall off,off=792 \/ off=812 -> ~(a<=o+off<a+Z.of_nat(length abytes)))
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

Local Lemma frame_policy k e x : reg e RSP=base-8 -> reg e RDI=pt ->
 writable (policy (P.located k e) (pad e)) x=true -> writable pol x=true.
Proof.
 intros SP DI X;cbv [PointCore.policy buffers_policy writable] in X;rewrite orb_true_iff,!between_spec in X.
 unfold entry_rsp in X;change PointFrame.point with 1%nat in X;change scratch with 0%nat in X.
 unfold P.located in X;cbn [origin] in X;rewrite (pad48 e SP),SP,DI in X.
 destruct X as [X|X];[apply write_point|apply write_frame];lia.
Qed.

Local Lemma kept_bytes k e x : reg e RSP=base-8 -> reg e RDI=pt -> ~(pt<=x<pt+1280) -> ~(base-1360<=x<base) ->
 writable (policy (P.located k e) (pad e)) x=false.
Proof.
 intros SP DI X Y;cbv [PointCore.policy buffers_policy writable];unfold entry_rsp.
 change PointFrame.point with 1%nat;change scratch with 0%nat;unfold P.located;cbn [origin].
 rewrite (pad48 e SP),SP,DI;apply orb_false_iff;rewrite <-!Bool.not_true_iff_false,!between_spec;lia.
Qed.

Theorem double c : loaded c o code -> loaded c d dbytes -> rip c=w64(o+768) -> reg c RBX=pt -> reg c RSP=base ->
 exists k t,G.run perm pol k c=Some t /\ rip t=w64(o+776) /\ post c t /\
 double_spec true (buffer_words (byte c) pt) (buffer_words (byte t) pt).
Proof using All.
 intros Map Map' PC BX SP;assert (Len:Z.of_nat(length code)=885) by reflexivity.
 destruct public_offset as (_ & _ & D0).
 symbolic_on Map fit ro text (proj1 blocks).
 intros First M1.
 match goal with |- exists k t,G.run perm pol k ?u=Some t /\ _ => rename u into e end.
 assert (ESP:reg e RSP=base-8) by (sym_eval;lia).
 assert (EDI:reg e RDI=pt) by (sym_eval;reflexivity).
 assert (Pad:pad e=48) by exact (pad48 e ESP).
 assert (IP:rip e=d) by (sym_eval;rewrite dtarget;rewrite ?w64_small by lia;lia).
 assert (Back:load 8 e (reg e RSP)=o+776) by (rewrite ESP;sym_eval;first [reflexivity|apply w64_small;lia]).
 assert (Base:code_base (P.located (PF.Doubling true) e)=d) by (unfold P.located;cbn [code_base];rewrite IP,D0;ring).
 pose proof (proj1 DoublePath.double_image) as DI;unfold Ed25519Simd.LadderStep.Callees.doubling_bytes in *.
 assert (Code:loaded e (code_base (P.located (PF.Doubling true) e)) (Blocks.image (PF.body (PF.Doubling true))))
   by (cbn [PF.body];rewrite DI,Base;exact (run_loaded _ _ _ _ _ _ _ First Map' dro)).
 assert (Valid:point_placement (P.located (PF.Doubling true) e) (PF.size (PF.Doubling true)) (pad e)).
 { rewrite Pad;unfold point_placement,PointFrame.scratch,PointFrame.point,PF.size;cbn [PF.body];rewrite DI.
   rewrite Base;unfold P.located;cbn [origin caller_pc].
   rewrite Back,ESP,EDI,Pad;unfold MemoryGeometry.fits64,ByteRanges.disjoint,permitted_padding;cbn [In].
   repeat split;try lia.
   replace (base-8-1288-48) with (base+(-21)*64) by ring;rewrite Z.mod_add by lia;exact aligned. }
 destruct (dcall e Code Valid I) as (n & t1 & Body & Ret & Spec).
 unfold PC.buffers_spec in Spec.
 pose proof (run_outside _ _ _ _ _ Body) as Kept.
 eapply (run_call perm pol _ _ e (fun u=>u=t1));[| | |exists n,t1;split;[exact Body|reflexivity]|].
 - intros x X;exact (frame_policy _ e x ESP EDI X).
 - intros x X;apply Permissions.within_spec in X;rewrite Base in X;cbn [PF.body] in X;rewrite DI in X;apply dtext,X.
 - intros x X;cbv [PointCore.permissions RegionAccess.permissions G.readable RegionAccess.in_regions read_regions P.operands] in X.
   change PointFrame.point with 1%nat in X;change scratch with 0%nat in X;unfold P.located in X;cbn [origin app existsb] in X.
   rewrite Pad,ESP,EDI in X;rewrite !orb_true_iff,!Permissions.within_spec in X.
   destruct X as [X|[X|X]];[apply read_point;lia|apply read_frame;lia|discriminate].
 - intros m u Here ->;exists 0%nat,t1;split;[reflexivity|].
   destruct Ret as (Link & Top & Saved).
   split;[rewrite Link,ESP;sym_eval;fin|split;[split;[|split]|]].
   + rewrite Top,ESP;fin.
   + intros g G;rewrite Saved by (apply SysV.saved_number,G);cbn [SysV.callee_saved In] in G.
     repeat destruct G as [<-|G];try contradiction;sym_eval;reflexivity.
   + intros x X Y;rewrite Kept by exact (kept_bytes _ e x ESP EDI X Y);sym_eval;reflexivity.
   + eapply double_spec_ext;[|intros k K;reflexivity|rewrite EDI in Spec;exact Spec].
     intros k K;rewrite !words_load;sym_eval;reflexivity.
Qed.

(* The private affine entry at [a] and the public entry fifteen bytes
   later; the flag registers are cleared only for the public one. *)
Definition add_mode (affine_call:bool) := if affine_call then PA.PrivateAffine else PA.Public false false.
Theorem add (f:bool) c : loaded c o code -> loaded c a abytes ->
 rip c=w64(o+if f then 776 else 792) -> reg c RBX=pt -> reg c RSP=base ->
 exists k t,G.run perm pol k c=Some t /\ rip t=w64(o+if f then 792 else 812) /\ post c t /\
 addition_spec f f f (buffer_words (byte c) pt) (buffer_words (byte c) (base+if f then 1280 else 2240))
   (buffer_words (byte t) pt).
Proof using All.
 intros Map Map' PC BX SP;assert (Len:Z.of_nat(length code)=885) by reflexivity.
 destruct public_offset as (E15 & E0 & _).
 assert (Back':~(a<=o+(if f then 792 else 812)<a+Z.of_nat(length abytes))) by (apply aback;destruct f;auto).
 pose proof (proj1 AddPath.add_image) as AI;unfold Ed25519Simd.LadderStep.Callees.addition_bytes in *.
 destruct f;[symbolic_on Map fit ro text (proj1 (proj2 blocks))|symbolic_on Map fit ro text (proj2 (proj2 blocks))].
 all: intros First M1.
 all: match goal with |- exists k t,G.run perm pol k ?u=Some t /\ _ => rename u into e end.
 all: assert (ESP:reg e RSP=base-8) by (sym_eval;lia).
 all: assert (EDI:reg e RDI=pt) by (sym_eval;reflexivity).
 all: assert (Pad:pad e=48) by exact (pad48 e ESP).
 1: assert (IP:rip e=a) by (sym_eval;rewrite atarget;rewrite ?w64_small by lia;lia).
 2: assert (IP:rip e=a+15) by (sym_eval;rewrite etarget;rewrite ?w64_small by lia;lia).
 1: assert (Base:code_base (P.located (PF.Addition (add_mode true)) e)=a) by (unfold P.located,add_mode;cbn [code_base];rewrite IP,E0;ring).
 2: assert (Base:code_base (P.located (PF.Addition (add_mode false)) e)=a) by (unfold P.located,add_mode;cbn [code_base];rewrite IP,E15;ring).
 1: assert (Code:loaded e (code_base (P.located (PF.Addition (add_mode true)) e)) (Blocks.image (PF.body (PF.Addition (add_mode true)))))
   by (cbn [PF.body];rewrite AI,Base;exact (run_loaded _ _ _ _ _ _ _ First Map' aro)).
 2: assert (Code:loaded e (code_base (P.located (PF.Addition (add_mode false)) e)) (Blocks.image (PF.body (PF.Addition (add_mode false)))))
   by (cbn [PF.body];rewrite AI,Base;exact (run_loaded _ _ _ _ _ _ _ First Map' aro)).
 1: assert (ESI:reg e RSI=base+1280) by (sym_eval;fin).
 2: assert (ESI:reg e RSI=base+2240) by (sym_eval;fin).
 1: assert (Back:load 8 e (reg e RSP)=o+792) by (rewrite ESP;sym_eval;fin).
 2: assert (Back:load 8 e (reg e RSP)=o+812) by (rewrite ESP;sym_eval;fin).
 1: assert (Mode:P.mode_registers (PF.Addition (add_mode true)) e) by exact I.
 2: assert (Mode:P.mode_registers (PF.Addition (add_mode false)) e) by (split;sym_eval;reflexivity).
 1: assert (Valid:PF.placement_ok (PF.Addition (add_mode true)) (P.located (PF.Addition (add_mode true)) e) (pad e)).
 3: assert (Valid:PF.placement_ok (PF.Addition (add_mode false)) (P.located (PF.Addition (add_mode false)) e) (pad e)).
 1,3: rewrite Pad;unfold PF.placement_ok,valid_placement,point_placement,PointFrame.scratch,PointFrame.point,cached,cache_length;
   unfold PF.size;cbn [PF.body];rewrite AI,Base;unfold P.located;
   cbn [origin caller_pc add_mode PA.affine];rewrite Back,ESP,EDI,ESI,Pad;
   unfold MemoryGeometry.fits64,ByteRanges.disjoint,permitted_padding;cbn [In];repeat split;try lia;
   replace (base-8-1288-48) with (base+(-21)*64) by ring;rewrite Z.mod_add by lia;exact aligned.
 all: destruct (acall _ e Code Valid Mode) as (n & t1 & Body & Ret & Spec).
 all: unfold PC.buffers_spec,Ed25519Simd.Point.Arithmetic.add_spec in Spec;cbn [add_mode PA.deferred PA.full PA.affine] in Spec.
 all: pose proof (run_outside _ _ _ _ _ Body) as Kept.
 all: eapply (run_call perm pol _ _ e (fun u=>u=t1));[| | |exists n,t1;split;[exact Body|reflexivity]|].
 1,5: intros x X;exact (frame_policy _ e x ESP EDI X).
 1,4: intros x X;apply Permissions.within_spec in X;rewrite Base in X;cbn [PF.body] in X;rewrite AI in X;apply atext,X.
 1,3: intros x X;cbv [PointCore.permissions RegionAccess.permissions G.readable RegionAccess.in_regions read_regions
        P.operands add_mode PA.affine] in X;
   change PointFrame.point with 1%nat in X;change scratch with 0%nat in X;change cached with 2%nat in X;
   unfold P.located in X;cbn [origin app existsb cache_length] in X;
   rewrite Pad,ESP,EDI,ESI in X;rewrite !orb_true_iff,!Permissions.within_spec in X;
   destruct X as [X|[X|[X|X]]];first [apply read_point;lia|apply read_frame;lia|discriminate].
 all: intros m u Here ->;exists 0%nat,t1;split;[reflexivity|].
 all: destruct Ret as (Link & Top & Saved).
 all: split;[rewrite Link,ESP;sym_eval;fin|split;[split;[|split]|]].
 1,5: rewrite Top,ESP;fin.
 1,4: intros g G;rewrite Saved by (apply SysV.saved_number,G);cbn [SysV.callee_saved In] in G;
   repeat destruct G as [<-|G];try contradiction;sym_eval;reflexivity.
 1,3: intros x X Y;rewrite Kept by exact (kept_bytes _ e x ESP EDI X Y);sym_eval;reflexivity.
 all: rewrite EDI,ESI in Spec;eapply addition_spec_ext;[| |intros k K;reflexivity|exact Spec].
 all: intros k K;rewrite !words_load;sym_eval;reflexivity.
Qed.
End Top.
