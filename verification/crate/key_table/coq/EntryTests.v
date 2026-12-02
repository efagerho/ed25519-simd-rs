(* A physical entry with all four ELF symbols, distinct point, table and
   stack regions, and nonzero initial table bytes. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import State Step.
From Machine.core.theory Require Images ImageMemory.
From Machine Require sym.regions.RegionCore.
From Ed25519Simd.KeyTable Require Import Object Audit Frame ObjectBytes CachedBytes.
From Ed25519Simd.Decode Require DecoderBytes HelperBytes.
From Ed25519Simd Require Import Wide51.
From Curve25519.group Require Import PrimeField Affine Representation SignedMultiple.
Import ListNotations. Local Open Scope Z_scope.

Local Definition code := [(ObjectBytes.address,ObjectBytes.symbol_bytes);
 (DecoderBytes.address,DecoderBytes.symbol_bytes);(HelperBytes.address,HelperBytes.symbol_bytes);
 (CachedBytes.address,CachedBytes.symbol_bytes)].
Local Definition point:=2^40.
Local Definition tables:=point+4096.
Local Definition stack:=point+65544.
Local Definition ram x := if (tables<=?x)&&(x<?tables+21760) then 165 else
 if ((point+320<=?x)&&(x<?point+384) || (point+640<=?x)&&(x<?point+704)) && ((x-point) mod 8 =? 0)
 then 1 else 0.
Local Definition entry := State ObjectBytes.address
 (fun g=>match g with RDI=>point | RSI=>tables | RDX=>8 | RSP=>stack | _=>0 end)
 (fun _ _=>0) (fun _ _=>false) None None (ImageMemory.contents code ram).

Local Lemma image_bounds a bs : In (a,bs) code -> 0<=a /\ a+Z.of_nat(length bs)<=point.
Proof. intros [E|[E|[E|[E|[]]]]];injection E as <- <-;vm_compute;split;discriminate || reflexivity. Qed.

Example eight_tables_return : exists u,Machine.core.Access.run (IdentityAccess.permissions 0) (stores entry) IdentityAccess.ticks entry=Some u /\
 NativeTable.center tables (State.byte u) /\ exists n t,Machine.core.Access.run (NativeBuilder.permissions 0 stack point tables) (stores entry) n u=Some t /\
 NativeTable.center tables (State.byte t) /\
 represents_cache (scalar_cache false (fun i=>ByteRanges.read_word (State.byte t) (slot tables 7 (-8) i)))
   (scale (-8) identity).
Proof.
 assert (Map:Images.images_ok 0 code entry).
 { intros a bs I;destruct (image_bounds _ _ I) as [Low High];split.
   - apply (ImageMemory.mapped code 0 ram);[vm_compute;reflexivity|intro x;now rewrite Z.add_0_l|exact I].
   - unfold point in High;lia. }
 assert (Apart:Images.readonly 0 code (stores entry)).
 { intros a bs I j J;destruct (image_bounds _ _ I) as [_ High].
   apply Bool.not_true_is_false;unfold stores,NativeBuilder.store_policy;cbn [State.writable];rewrite !orb_true_iff,!Permissions.within_spec.
   change (~((stack-2424<=0+a+Z.of_nat j<stack-2424+2424 \/ point<=0+a+Z.of_nat j<point+1280) \/
            tables<=0+a+Z.of_nat j<tables+21760));unfold stack,tables;lia. }
 assert (Place:Frame.placement [] 8 stack point tables).
 { unfold Frame.placement,Frame.stack_depth,MemoryGeometry.fits64,ByteRanges.disjoint.
   repeat split;try (vm_compute;discriminate || reflexivity).
   all: first [left;vm_compute;discriminate | right;vm_compute;discriminate | intros r c _ []]. }
 set (w:=ByteRanges.buffer_words (State.byte entry) point).
 assert (Check:forallb (fun k=>w k <? 2^52) (seq 0 160)=true) by (vm_compute;reflexivity).
 assert (Bounds:cache_bounds false w).
 { intros i j I J;change (i<20)%nat in I;unfold cell;split.
   - unfold w,ByteRanges.buffer_words;rewrite RegionCore.reads_any;apply Memory.load8_range.
   - apply Z.ltb_lt;apply forallb_forall with (x:=(i*8+j)%nat) in Check;[exact Check|apply in_seq;lia]. }
 destruct (native_eight _ _ _ _ _ _ _ _ assembled_key_table_correct 0 entry
   eq_refl eq_refl Place eq_refl Map Apart) as (u & Prefix & Identity & n & t & R & _ & _ & _ & Center & Rows).
 assert (Point:point_values w 7=Edwards.Coordinates 0 1 1 0) by (vm_compute;reflexivity).
 assert (Seed:NativeTable.seed w 7 identity).
 { split.
   - change (represents_point true (point_values w 7) identity).
     refine (eq_ind_r (fun q=>represents_point true q identity) _ Point).
     split.
     + split;[discriminate|split;apply GZnZ.zirr;vm_compute;reflexivity].
     + intros _;apply GZnZ.zirr;vm_compute;reflexivity.
   - apply GZnZ.zirr;vm_compute;reflexivity. }
 exists u;split;[exact Prefix|split;[exact Identity|]]. exists n,t;split;[exact R|split;[exact Center|]].
 apply (proj2 (Rows 7%nat (-8) Bounds ltac:(lia) ltac:(lia)) identity Seed).
Qed.

(* Reverse the first vector store into a load, keeping its length, operands
   and fall-through. Only the read-checked step rejects the changed bytes. *)
Local Definition row_start :=
 State.with_pc (State.set_reg entry RAX (tables+1280)) (ObjectBytes.address+50).
Local Definition load_instead := State.with_mem row_start (fun x=>
 if x=?ObjectBytes.address+54 then 111 else State.mem row_start x).
Local Definition next_rip := @option_map State.state Z State.rip.
Local Definition checked_row s := next_rip
 (Machine.core.Access.step (IdentityAccess.permissions 0) (stores entry) s).

Example store_direction_matters :
 checked_row row_start=Some (ObjectBytes.address+56) /\
 next_rip (Step.step (stores entry) load_instead)=Some (ObjectBytes.address+56) /\
 checked_row load_instead=None.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example last_byte_of_store_required :
 next_rip (Machine.core.Access.step (IdentityAccess.permissions 0)
   (State.Policy (fun x=>State.writable (stores entry) x && negb (x=?tables+1280+63))) row_start)=None.
Proof. vm_compute;reflexivity. Qed.
