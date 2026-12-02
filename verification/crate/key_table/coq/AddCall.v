(* Between passes the builder calls the cached addition on the point at R12
   and the staged cache at RSP, then advances its digit and row pointers.
   The callee's own contract is composed under the caller's permissions. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Policy.
From Machine.core.theory Require Import Symbolic.
From Machine.core.theory Require Permissions SysV.
From Machine Require Import sym.regions.FlatMemory sym.regions.RegionCore.
From Ed25519Simd Require Import PointFrame PointCore.
From Ed25519Simd.CachedAdd Require Import CachedAddABI CachedAddMemory CachedAddSpec.
From Ed25519Simd.CachedAdd Require Audit.
From Ed25519Simd.KeyTable Require ObjectBytes CachedBytes Frame.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=ObjectBytes.symbol_bytes.
Local Notation added:=CachedBytes.symbol_bytes.

Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition test := Eval vm_compute in block 1947 2.
Definition setup := Eval vm_compute in block 1953 5.
Definition count := Eval vm_compute in block 1974 2.
Definition advance := Eval vm_compute in block 110 2.
Lemma blocks : decode_block 2 [(0,code)] 1947=Some test /\ decode_block 5 [(0,code)] 1953=Some setup /\
 decode_block 2 [(0,code)] 1974=Some count /\ decode_block 2 [(0,code)] 110=Some advance.
Proof. vm_compute;repeat split. Qed.

(* The cached addition sees its scratch frame 1344 bytes below the staging
   buffer, the point at RDI and the staged cache at RSI. *)
Definition layout bias pt stage := Placement (fun r=>match r with 0%nat=>stage-1344 | 1%nat=>pt | _=>stage end)
 (bias+CachedBytes.address) (bias+ObjectBytes.address+1974).

Lemma words_load s b k : words s b k=load 8 s (b+8*Z.of_nat k).
Proof. reflexivity. Qed.

Section Round.
Variables (bias pt stage dst:Z) (d:Z) (perm:G.permissions) (pol:State.policy).
Local Notation o:=(bias+ObjectBytes.address).
Local Notation a:=(bias+CachedBytes.address).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (text:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (fit':0<=a /\ a+Z.of_nat(length added)<=2^64)
 (ro':forall j,(j<length added)%nat -> writable pol (a+Z.of_nat j)=false)
 (text':forall x,a<=x<a+Z.of_nat(length added) -> G.executable perm x=true)
 (callee:Audit.call added)
 (digit:1<=d<8) (aligned:stage mod 64=0)
 (frame:0<=stage-1360 /\ stage+960<=2^64) (point:0<=pt /\ pt+1280<=2^64)
 (cells:0<=dst /\ dst+21760<=2^64)
 (point_frame:pt+1280<=stage-1360 \/ stage+960<=pt)
 (code_frame:a+Z.of_nat(length added)<=stage-1360 \/ stage+960<=a)
 (code_point:a+Z.of_nat(length added)<=pt \/ pt+1280<=a)
 (caller:o+1974<a \/ a+Z.of_nat(length added)<=o+1974)
 (read_point:forall x,pt<=x<pt+1280 -> G.readable perm x=true)
 (read_frame:forall x,stage-1360<=x<stage+960 -> G.readable perm x=true)
 (write_point:forall x,pt<=x<pt+1280 -> writable pol x=true)
 (write_frame:forall x,stage-1360<=x<stage -> writable pol x=true).

Theorem round c : loaded c o code -> loaded c a added -> rip c=w64(o+1947) ->
 reg c R15=d -> reg c RSP=stage -> reg c R12=pt -> reg c R13=dst+1280+160*d -> reg c R14=dst+1280-160*d ->
 exists k t,G.run perm pol k c=Some t /\ rip t=w64(o+124) /\
 reg t R15=d+1 /\ reg t R13=dst+1280+160*(d+1) /\ reg t R14=dst+1280-160*(d+1) /\
 reg t RSP=stage /\ reg t R12=pt /\ reg t RBX=reg c RBX /\ reg t RBP=reg c RBP /\
 cached_add_spec true true (words c pt) (words c stage) (words t pt) /\
 forall x,~(pt<=x<pt+1280) -> ~(stage-1360<=x<stage) -> byte t x=byte c x.
Proof.
 intros Map Map' PC D SP P B13 B14.
 assert (Len:Z.of_nat(length code)=2280) by reflexivity.
 symbolic_on Map fit ro text (proj1 blocks).
 intros First M1.
 symbolic_on M1 fit ro text (proj1 (proj2 blocks)).
 intros Setup M2.
 match goal with |- exists k t,G.run perm pol k ?u=Some t /\ _ => rename u into e end.
 assert (Pad:pad e=48) by (unfold pad;sym_eval;rewrite <-Zminus_mod_idemp_l,aligned;reflexivity).
 assert (Loc:forall r,(r<3)%nat -> origin (location e (reg e RSI)) r=origin (layout bias pt stage) r).
 { intros r R;unfold location,layout;rewrite Pad;destruct r as [|[|[|r]]];cbn [origin];[sym_eval;lia|sym_eval;reflexivity|sym_eval;reflexivity|lia]. }
 assert (Base:code_base (location e (reg e RSI))=a) by (unfold location;cbn [code_base];sym_eval;
   unfold ObjectBytes.address,CachedBytes.address in *;rewrite w64_small;lia).
 assert (Back:caller_pc (location e (reg e RSI))=o+1974) by (unfold location;cbn [caller_pc];sym_eval;reflexivity).
 assert (Valid:valid_placement true (location e (reg e RSI)) (Z.of_nat(length added)) (pad e)).
 { rewrite Pad;unfold valid_placement,point_placement,PointFrame.scratch,PointFrame.point,cached,cache_length.
   rewrite (Loc 0%nat),(Loc 1%nat),(Loc 2%nat),Base,Back by lia;unfold layout;cbn [origin].
   unfold MemoryGeometry.fits64,ByteRanges.disjoint,permitted_padding.
   unfold ObjectBytes.address,CachedBytes.address in *;cbn [In];repeat split;try lia.
   replace (stage-1344) with (stage+(-21)*64) by ring;rewrite Z.mod_add by lia;exact aligned. }
 assert (IP:rip e=a) by (sym_eval;unfold ObjectBytes.address,CachedBytes.address in *;rewrite w64_small;lia).
 assert (Code:loaded e (rip e) added) by (rewrite IP;exact (run_loaded _ _ _ _ _ _ _ Setup (run_loaded _ _ _ _ _ _ _ First Map' ro') ro')).
 destruct (callee true true e Code Valid ltac:(sym_eval;reflexivity) ltac:(sym_eval;reflexivity)) as (n & t1 & Body & Ret & Spec).
 pose proof (run_outside _ _ _ _ _ Body) as Kept.
 eapply (run_call perm pol _ _ e (fun u=>u=t1));[| | |exists n,t1;split;[exact Body|reflexivity]|].
 - intros x X;cbv [PointCore.policy buffers_policy writable] in X;rewrite orb_true_iff,!between_spec in X.
   unfold entry_rsp in X;change PointFrame.point with 1%nat in X;change scratch with 0%nat in X.
   rewrite Pad,(Loc 0%nat),(Loc 1%nat) in X by lia;unfold layout in X;cbn [origin] in X.
   destruct X as [X|X];[apply write_point|apply write_frame];lia.
 - intros x X;apply Permissions.within_spec in X;rewrite Base in X;apply text',X.
 - intros x X;cbv [PointCore.permissions RegionAccess.permissions G.readable RegionAccess.in_regions read_regions Audit.operand] in X.
   change PointFrame.point with 1%nat in X;change scratch with 0%nat in X;change cached with 2%nat in X.
   rewrite Pad,(Loc 0%nat),(Loc 1%nat),(Loc 2%nat) in X by lia;unfold layout in X;cbn [origin app existsb cache_length] in X.
   rewrite !orb_true_iff,!Permissions.within_spec in X.
   destruct X as [X|[X|[X|X]]];[apply read_point;lia|apply read_frame;lia|apply read_frame;lia|discriminate].
 - intros m u Here ->.
   destruct Ret as (Link & Top & Saved).
   assert (Kept':forall g,In g SysV.callee_saved -> reg t1 g=reg e g) by (intros g G;apply Saved,SysV.saved_number,G).
   assert (T15:reg t1 R15=d) by (rewrite Kept' by (cbn;tauto);sym_eval;reflexivity).
   assert (T13:reg t1 R13=dst+1280+160*d) by (rewrite Kept' by (cbn;tauto);sym_eval;reflexivity).
   assert (T14:reg t1 R14=dst+1280-160*d) by (rewrite Kept' by (cbn;tauto);sym_eval;reflexivity).
   assert (T12:reg t1 R12=pt) by (rewrite Kept' by (cbn;tauto);sym_eval;reflexivity).
   assert (TB:reg t1 RBX=reg c RBX) by (rewrite Kept' by (cbn;tauto);sym_eval;reflexivity).
   assert (TP:reg t1 RBP=reg c RBP) by (rewrite Kept' by (cbn;tauto);sym_eval;reflexivity).
   assert (TS:reg t1 RSP=stage) by (rewrite Top;sym_eval;lia).
   assert (IP1:rip t1=w64(o+1974)) by (rewrite Link;sym_eval;reflexivity).
   assert (Out:forall x,~(pt<=x<pt+1280) -> ~(stage-1360<=x<stage) -> byte t1 x=byte c x).
   { intros x X Y;rewrite Kept;[sym_eval;reflexivity|].
     cbv [PointCore.policy buffers_policy writable];unfold entry_rsp.
     change PointFrame.point with 1%nat;change scratch with 0%nat.
     rewrite Pad,(Loc 0%nat),(Loc 1%nat) by lia;unfold layout;cbn [origin].
     apply orb_false_iff;rewrite <-!Bool.not_true_iff_false,!between_spec;lia. }
   assert (Before:forall k,(k<160)%nat -> words c pt k=words e (reg e RDI) k).
   { intros k K;rewrite !words_load;sym_eval;reflexivity. }
   assert (Cache:forall k,(k<120)%nat -> words c stage k=words e (reg e RSI) k).
   { intros k K;rewrite !words_load;sym_eval;reflexivity. }
   symbolic_on (run_loaded _ _ _ _ _ _ _ Here M2 ro) fit ro text (proj1 (proj2 (proj2 blocks))).
   intros _ M3;exists 2%nat.
   symbolic M3 fit ro text (proj2 (proj2 (proj2 blocks))).
   eapply spec_ext;[exact Before|exact Cache| |exact Spec].
   intros k K;rewrite !words_load;sym_eval;reflexivity.
Qed.
End Round.
