(* The ZIP-215 candidate wrapper on the core machine: it reduces the eight
   challenges to signed radix-16 digits, calls the double-scalar ladder on
   the signature scalars and those digits, and returns the product row. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions SysV.
From Ed25519Simd.Zip215 Require CandidateBytes.
From Ed25519Simd.Radix16 Require LinkedBytes.
From Ed25519Simd.FullLadder Require LinkedBytes.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=Zip215.CandidateBytes.symbol_bytes.
Local Notation origin:=Zip215.CandidateBytes.address.

Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition send := Eval vm_compute in block 0 8.
Definition setup := Eval vm_compute in block 29 7.
Definition unwind := Eval vm_compute in block 59 4.
Lemma blocks : decode_block 8 [(0,code)] 0=Some send /\ decode_block 7 [(0,code)] 29=Some setup /\
 decode_block 4 [(0,code)] 59=Some unwind.
Proof. vm_compute;repeat split. Qed.
Lemma digest_target : origin+29+(Radix16.LinkedBytes.wrapper_pc-(origin+29))=Radix16.LinkedBytes.wrapper_pc.
Proof. ring. Qed.

Section Blocks.
Variables (perm:G.permissions) (pol:policy) (bias buf r:Z).
Local Notation o:=(bias+origin).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (frame:600<=buf /\ buf+8<2^64)
 (stack_read:forall x,buf-560<=x<buf -> G.readable perm x=true)
 (stack_write:forall x,buf-560<=x<buf -> writable pol x=true)
 (record_read:forall x,r+64<=x<r+88 -> G.readable perm x=true)
 (targets:0<=bias+Radix16.LinkedBytes.wrapper_pc<2^64 /\ 0<=bias+FullLadder.LinkedBytes.entry_pc<2^64).

Lemma sent c : loaded c o code -> rip c=w64 o -> reg c RSP=buf-8 -> reg c RDI=buf -> reg c RSI=r -> buf<=r /\ r+88<=2^64 ->
 exists t,G.run perm pol 8 c=Some t /\ rip t=bias+Radix16.LinkedBytes.wrapper_pc /\ reg t RSP=buf-552 /\
 load 8 t (buf-552)=o+29 /\ reg t RDI=buf-544 /\ reg t RSI=load 8 c (r+80) /\ reg t RBX=buf /\ reg t R12=r /\
 load 8 t (buf-16)=reg c RBX /\ load 8 t (buf-24)=reg c R12 /\
 (forall g,g<>RSP -> g<>RDI -> g<>RSI -> g<>RBX -> g<>R12 -> reg t g=reg c g) /\
 (forall x,x<buf-552 \/ buf-544<=x<buf-24 \/ buf-8<=x -> byte t x=byte c x).
Proof using All.
 intros Map PC SP DI SI R;assert (Len:Z.of_nat(length code)=70) by reflexivity.
 assert (PC0:rip c=w64(o+0)) by (rewrite Z.add_0_r;exact PC).
 assert (W:origin-28720=Radix16.LinkedBytes.wrapper_pc) by reflexivity.
 symbolic Map fit ro fetch (proj1 blocks).
 all: try solve [replace (o + -28720) with (bias+Radix16.LinkedBytes.wrapper_pc) by (rewrite <-W;ring);rewrite w64_small by lia;reflexivity].
 all: try solve [intros g A B C D E;sym_eval;reflexivity].
 all: try solve [intros x X;sym_eval;reflexivity].
 all: try solve [sym_eval;reflexivity].
Qed.

Lemma prepared c : loaded c o code -> rip c=w64(o+29) -> reg c RSP=buf-544 -> reg c RBX=buf -> reg c R12=r -> buf<=r /\ r+88<=2^64 ->
 exists t,G.run perm pol 7 c=Some t /\ rip t=bias+FullLadder.LinkedBytes.entry_pc /\ reg t RSP=buf-552 /\
 load 8 t (buf-552)=o+59 /\ reg t RDI=buf /\ reg t RSI=r /\ reg t RDX=load 8 c (r+64) /\ reg t RCX=load 8 c (r+72) /\
 reg t R8=buf-544 /\ reg t R9=1 /\
 (forall g,g<>RSP -> g<>RDI -> g<>RSI -> g<>RDX -> g<>RCX -> g<>R8 -> g<>R9 -> reg t g=reg c g) /\
 (forall x,x<buf-552 \/ buf-544<=x -> byte t x=byte c x).
Proof using All.
 intros Map PC SP BX R12' R;assert (Len:Z.of_nat(length code)=70) by reflexivity.
 assert (W:origin+59-8283=FullLadder.LinkedBytes.entry_pc) by reflexivity.
 symbolic Map fit ro fetch (proj1(proj2 blocks)).
 all: try solve [replace (o+59+ -8283) with (bias+FullLadder.LinkedBytes.entry_pc) by (rewrite <-W;ring);rewrite w64_small by lia;reflexivity].
 all: try solve [replace (o + -8224) with (bias+FullLadder.LinkedBytes.entry_pc) by (rewrite <-W;ring);rewrite w64_small by lia;reflexivity].
 all: try solve [intros g A B C D E F G;sym_eval;reflexivity].
 all: try solve [intros x X;sym_eval;reflexivity].
 all: try solve [sym_eval;reflexivity].
Qed.

Lemma returned c : loaded c o code -> rip c=w64(o+59) -> reg c RSP=buf-544 ->
 exists t,G.run perm pol 4 c=Some t /\ rip t=load 8 c (buf-8) /\ reg t RSP=buf /\
 reg t R12=load 8 c (buf-24) /\ reg t RBX=load 8 c (buf-16) /\
 (forall g,g<>RSP -> g<>RBX -> g<>R12 -> reg t g=reg c g) /\ (forall x,byte t x=byte c x).
Proof using All.
 intros Map PC SP;assert (Len:Z.of_nat(length code)=70) by reflexivity.
 symbolic Map fit ro fetch (proj2(proj2 blocks)).
 all: try solve [intros g A B C;sym_eval;reflexivity].
 all: try solve [intros x;sym_eval;reflexivity].
Qed.
End Blocks.

(* The whole wrapper, with the ladder's core contract as a hypothesis. *)
From Curve25519 Require Import Scalar SignedRadix16.
From Curve25519.group Require Import Affine Representation SignedMultiple DoubleScalar.
From ProofArithmetic Require Import Radix.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.Radix16 Require Audit Object.
From Ed25519Simd.Scalar Require ObjectBytes ScalarSpec.
From Ed25519Simd.FullLadder Require Audit Operands.
From Machine.core.theory Require ByteRanges.
From Machine Require sym.regions.RegionCore sym.regions.RegionAccess.
Module D:=Ed25519Simd.Radix16.Audit.

(* Table rows the ladder reads: base row [d] of the static table, key row
   [d] of lane [j] through the pointer row. *)
Definition table_row c r base j (affine:bool) d (i:nat) :=
 load 8 c ((if affine then base+120*(136+d) else load 8 c (r+8*Z.of_nat j)+160*(8+d))+8*Z.of_nat i).
Definition ladder_tables c r base B (A:nat->point) := forall j aff d,(j<8)%nat -> FullLadder.Operands.legal_index aff d ->
 let a:=table_row c r base j aff d in (forall i,(i<(if aff then 15 else 20))%nat -> 0<=a i<2^52) /\
 represents_cache (scalar_cache aff a) (scale d (if aff then B else A j)).

Section Candidate.
Variables (perm:G.permissions) (pol:policy) (bias buf r sdig base src:Z) (B:point) (A:nat->point) (tables:state->Prop).
Local Notation o:=(bias+origin).
Local Notation d:=(buf-544).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (frame:6000<=buf /\ buf+8<2^64) (aligned:buf mod 64=0) (above:buf<=r /\ r+88<=2^64)
 (stack_read:forall x,buf-560<=x<buf -> G.readable perm x=true)
 (stack_write:forall x,buf-560<=x<buf -> writable pol x=true)
 (record_read:forall x,r+64<=x<r+88 -> G.readable perm x=true)
 (targets:0<=bias+Radix16.LinkedBytes.wrapper_pc<2^64 /\ 0<=bias+FullLadder.LinkedBytes.entry_pc<2^64)
 (digest_code:forall s x,G.executable (D.permissions s (bias+Radix16.LinkedBytes.wrapper_pc) Radix16.LinkedBytes.symbol_bytes
    (bias+Radix16.LinkedBytes.reducer_pc) Scalar.ObjectBytes.symbol_bytes) x=true -> G.executable perm x=true)
 (digest_reads:forall s x,reg s RSP=d-8 -> reg s RDI=d -> reg s RSI=src -> G.readable (D.permissions s (bias+Radix16.LinkedBytes.wrapper_pc)
    Radix16.LinkedBytes.symbol_bytes (bias+Radix16.LinkedBytes.reducer_pc) Scalar.ObjectBytes.symbol_bytes) x=true ->
    G.readable perm x=true)
 (digest_writes:forall x,d-24<=x<d+512 -> writable pol x=true)
 (digest_place:D.placement (d-8) d src (bias+Radix16.LinkedBytes.wrapper_pc) (D.size Radix16.LinkedBytes.symbol_bytes)
      (bias+Radix16.LinkedBytes.reducer_pc) (D.size Scalar.ObjectBytes.symbol_bytes))
 (digest_ro:forall j,(j<length Radix16.LinkedBytes.symbol_bytes)%nat -> writable pol (bias+Radix16.LinkedBytes.wrapper_pc+Z.of_nat j)=false)
 (reducer_ro:forall j,(j<length Scalar.ObjectBytes.symbol_bytes)%nat -> writable pol (bias+Radix16.LinkedBytes.reducer_pc+Z.of_nat j)=false)
 (ladder_ro:forall a bs,In (a,bs) FullLadder.Audit.texts -> forall j,(j<length bs)%nat -> writable pol (bias+a+Z.of_nat j)=false)
 (ladder:forall c,rip c=w64(bias+FullLadder.LinkedBytes.entry_pc) ->
    (forall a bs,In (a,bs) FullLadder.Audit.texts -> loaded c (bias+a) bs) -> reg c RSP=buf-552 -> reg c RDI=buf -> reg c RSI=r ->
    reg c RDX=base -> reg c RCX=sdig -> reg c R8=d -> reg c R9=1 ->
    (forall j k,(j<8)%nat -> (k<64)%nat -> -8<=signed_byte (byte c (sdig+64*Z.of_nat j+Z.of_nat k))<8 /\
       -8<=signed_byte (byte c (d+64*Z.of_nat j+Z.of_nat k))<8) ->
    tables c -> exists n t,G.run perm pol n c=Some t /\
    rip t=load 8 c (buf-552) /\ reg t RSP=d /\ (forall g,In g SysV.callee_saved -> reg t g=reg c g) /\
    (forall x,~(buf<=x<buf+1280) -> ~(buf-552-5032<=x<buf-552) -> byte t x=byte c x) /\
    strict (ByteRanges.buffer_words (byte t) buf) /\
    forall j,(j<8)%nat -> represents_point true (point_values (ByteRanges.buffer_words (byte t) buf) j)
      (combination (number 16 (D.signed_digits (byte c) sdig j)) (number 16 (D.signed_digits (byte c) d j)) B (A j))).

Theorem candidate c : loaded c o code -> rip c=w64 o -> reg c RSP=buf-8 -> reg c RDI=buf -> reg c RSI=r ->
 loaded c (bias+Radix16.LinkedBytes.wrapper_pc) Radix16.LinkedBytes.symbol_bytes ->
 loaded c (bias+Radix16.LinkedBytes.reducer_pc) Scalar.ObjectBytes.symbol_bytes ->
 (forall a bs,In (a,bs) FullLadder.Audit.texts -> loaded c (bias+a) bs) ->
 load 8 c (r+64)=base -> load 8 c (r+72)=sdig -> load 8 c (r+80)=src -> 0<=src /\ src+512<=2^64 /\ (src+512<=buf-552 \/ buf<=src) ->
 (forall j k,(j<8)%nat -> (k<64)%nat -> -8<=signed_byte (byte c (sdig+64*Z.of_nat j+Z.of_nat k))<8) ->
 (sdig+512<=buf-5600 \/ buf<=sdig) ->
 (forall s,(forall x,~(buf-5600<=x<buf) -> byte s x=byte c x) -> tables s) ->
 exists n t,G.run perm pol n c=Some t /\ rip t=load 8 c (buf-8) /\ reg t RSP=buf /\
 (forall g,In g SysV.callee_saved -> reg t g=reg c g) /\
 (forall x,~(buf-5600<=x<buf+1280) -> byte t x=byte c x) /\
 strict (ByteRanges.buffer_words (byte t) buf) /\
 forall j,(j<8)%nat -> represents_point true (point_values (ByteRanges.buffer_words (byte t) buf) j)
   (combination (number 16 (D.signed_digits (byte c) sdig j))
     (ScalarSpec.lane_input (ByteRanges.buffer_words (byte c) src) j mod L) B (A j)).
Proof using All.
 intros Map PC SP DI SI Wrap Red Texts Base Sdig Ptr Src Sbound Apart Tables;assert (Len:Z.of_nat(length code)=70) by reflexivity.
 destruct (sent perm pol bias buf r fit ro fetch ltac:(lia) stack_read stack_write record_read targets c Map PC SP DI SI above)
   as (t1 & Run1 & IP1 & SP1 & Link1 & DI1 & SI1 & BX1 & R121 & Slot16 & Slot24 & Regs1 & Bytes1).
 assert (Same1:forall x,~(buf-552<=x<buf) -> byte t1 x=byte c x) by (intros x X;apply Bytes1;lia).
 destruct (D.core_return _ _ _ _ Radix16.Object.assembled_digest_to_radix16_correct bias t1) as (n2 & t2 & Run2 & Ret2 & Digits).
 1: exact (run_loaded _ _ _ _ _ _ _ Run1 Wrap digest_ro).
 1: exact (run_loaded _ _ _ _ _ _ _ Run1 Red reducer_ro).
 1: rewrite IP1;symmetry;apply w64_small;lia.
 1: rewrite SP1,DI1,SI1,Ptr;replace (buf-552) with (d-8) by ring;exact digest_place.
 rewrite DI1,SI1,Ptr in Digits.
 assert (Wide2:G.run perm pol n2 t1=Some t2).
 { eapply Permissions.run_weaken;[| | |exact Run2].
   - intros x X;cbv [D.store_policy RegionCore.buffers_policy writable] in X;apply orb_true_iff in X.
     rewrite DI1,SP1,!RegionCore.between_spec in X;apply digest_writes;lia.
   - apply digest_code.
   - intros x X;exact (digest_reads t1 x ltac:(rewrite SP1;ring) DI1 ltac:(rewrite SI1;exact Ptr) X). }
 destruct Ret2 as (IP2 & SP2 & Saved2).
 assert (Keep2:forall x,~(d-24<=x<d+512) -> byte t2 x=byte t1 x).
 { intros x X;rewrite (run_outside _ _ _ _ _ Run2);[reflexivity|].
   cbv [D.store_policy RegionCore.buffers_policy writable];apply orb_false_iff;rewrite DI1,SP1.
   split;apply Bool.not_true_iff_false;rewrite RegionCore.between_spec;lia. }
 assert (Regs2:forall g,In g SysV.callee_saved -> reg t2 g=reg t1 g) by (intros g G;apply Saved2,SysV.saved_number,G).
 assert (IP2':rip t2=w64(o+29)).
 { rewrite IP2,SP1;replace (buf-552) with (buf-552) by ring;rewrite Link1;symmetry;apply w64_small;lia. }
 assert (SP2':reg t2 RSP=buf-544) by (rewrite SP2,SP1,w64_small by lia;ring).
 pose proof (run_loaded _ _ _ _ _ _ _ Wide2 (run_loaded _ _ _ _ _ _ _ Run1 Map ro) ro) as Map2.
 destruct (prepared perm pol bias buf r fit ro fetch ltac:(lia) stack_read stack_write record_read targets t2 Map2 IP2' SP2'
   ltac:(rewrite Regs2,BX1 by (cbn;tauto);reflexivity) ltac:(rewrite Regs2,R121 by (cbn;tauto);reflexivity) above)
   as (t3 & Run3 & IP3 & SP3 & Link3 & DI3 & SI3 & DX3 & CX3 & R83 & R93 & Regs3 & Bytes3).
 assert (C3:forall x,~(buf-5600<=x<buf) -> byte t3 x=byte c x).
 { intros x X;rewrite Bytes3 by lia;rewrite Keep2 by lia;apply Same1;lia. }
 assert (R64:load 8 t2 (r+64)=base) by (rewrite <-Base;apply load_ext;intros i I;cbn in I;rewrite Keep2,Same1 by lia;reflexivity).
 assert (R72:load 8 t2 (r+72)=sdig) by (rewrite <-Sdig;apply load_ext;intros i I;cbn in I;rewrite Keep2,Same1 by lia;reflexivity).
 assert (KDig:forall j,(j<8)%nat -> D.signed_digits (byte t3) d j=D.signed_digits (byte t2) d j).
 { intros j J;unfold D.signed_digits;apply map_ext_in;intros k K;apply in_seq in K;rewrite Bytes3 by lia;reflexivity. }
 assert (SDig:forall j,(j<8)%nat -> D.signed_digits (byte t3) sdig j=D.signed_digits (byte c) sdig j).
 { intros j J;unfold D.signed_digits;apply map_ext_in;intros k K;apply in_seq in K;rewrite C3 by lia;reflexivity. }
 assert (Texts3:forall a bs,In (a,bs) FullLadder.Audit.texts -> loaded t3 (bias+a) bs).
 { intros a bs M;pose proof (ladder_ro a bs M) as RO;
   exact (run_loaded _ _ _ _ _ _ _ Run3 (run_loaded _ _ _ _ _ _ _ Wide2 (run_loaded _ _ _ _ _ _ _ Run1 (Texts a bs M) RO) RO) RO). }
 destruct (ladder t3 ltac:(rewrite IP3;symmetry;apply w64_small;lia) Texts3 SP3 DI3 SI3 ltac:(rewrite DX3;exact R64)
   ltac:(rewrite CX3;exact R72) R83 R93) as (n4 & t4 & Run4 & IP4 & SP4 & Saved4 & Bytes4 & Strict & Value).
 { intros j k J K;split.
   - rewrite C3 by lia;apply Sbound;assumption.
   - rewrite Bytes3 by lia;destruct (Digits j J) as [Bounds _];rewrite Forall_forall in Bounds;apply Bounds.
     unfold D.signed_digits;apply in_map_iff;exists k;split;[reflexivity|apply in_seq;lia]. }
 { apply Tables,C3. }
 assert (IP4':rip t4=w64(o+59)) by (rewrite IP4,Link3;symmetry;apply w64_small;lia).
 pose proof (run_loaded _ _ _ _ _ _ _ Run4 (run_loaded _ _ _ _ _ _ _ Run3 Map2 ro) ro) as Map4.
 destruct (returned perm pol bias buf r fit ro fetch ltac:(lia) stack_read stack_write record_read targets t4 Map4 IP4' SP4)
   as (t5 & Run5 & IP5 & SP5 & R125 & BX5 & Regs5 & Bytes5).
 assert (C4:forall x,~(buf-5600<=x<buf+1280) -> byte t4 x=byte c x).
 { intros x X;rewrite Bytes4 by lia;apply C3;lia. }
 assert (Back:forall a,buf-24<=a -> a+8<=buf -> load 8 t4 a=load 8 t3 a).
 { intros a A1 A2;apply load_ext;intros i I;cbn in I;rewrite Bytes4 by lia;reflexivity. }
 exists (8+(n2+(7+(n4+4))))%nat,t5;split.
 { eapply Permissions.run_append;[exact Run1|eapply Permissions.run_append;[exact Wide2|]].
   eapply Permissions.run_append;[exact Run3|eapply Permissions.run_append;[exact Run4|exact Run5]]. }
 split;[rewrite IP5,Back by lia;apply load_ext;intros i I;cbn in I;rewrite Bytes3,Keep2,Bytes1 by lia;reflexivity|].
 split;[exact SP5|split].
 { assert (Mid:forall a,buf-32<=a -> a+8<=buf -> load 8 t3 a=load 8 t1 a)
     by (intros a A1 A2;apply load_ext;intros i I;cbn in I;rewrite Bytes3,Keep2 by lia;reflexivity).
   intros g G;destruct G as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
   all: try solve [rewrite BX5,Back,Mid by lia;exact Slot16].
   all: try solve [rewrite R125,Back,Mid by lia;exact Slot24].
   all: rewrite Regs5 by discriminate;rewrite Saved4 by (cbn;tauto);rewrite Regs3 by discriminate;
     rewrite Regs2 by (cbn;tauto);apply Regs1;discriminate. }
 split;[intros x X;rewrite Bytes5;apply C4,X|].
 assert (W5:forall k,ByteRanges.buffer_words (byte t5) buf k=ByteRanges.buffer_words (byte t4) buf k).
 { intro k;unfold ByteRanges.buffer_words,ByteRanges.read_word;apply Basics.read_le_ext;intros;apply Bytes5. }
 split.
 { intros col j Col J;unfold Radix51.reduced,Radix51.field_bound,cell in *;intros i I;rewrite W5;apply (Strict col j Col J i I). }
 intros j J;rewrite (point_values_ext _ _ j (fun k _=>W5 k) J).
 pose proof (Value j J) as V;rewrite (SDig j J),(KDig j J),(proj2 (Digits j J)) in V.
 replace (ScalarSpec.lane_input (ByteRanges.buffer_words (byte c) src) j) with (ScalarSpec.lane_input (RegionCore.words t1 src) j);[exact V|].
 unfold ScalarSpec.lane_input;f_equal;apply map_ext_in;intros i I;apply in_seq in I.
 unfold RegionCore.words,ByteRanges.buffer_words,ByteRanges.read_word;apply Basics.read_le_ext;intros k K.
 apply Same1;lia.
Qed.
End Candidate.
