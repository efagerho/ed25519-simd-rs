(* The last instruction of the linked wrapper reads all eight caller bytes.
   All three saved-register pops and this RET share the same stack plan. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import State.
From Machine.core.theory Require Import Permissions.
From Machine.core.theory Require ImageMemory.
From Machine Require Import sym.regions.ByteMemory.
From Machine Require sym.regions.RegionCore.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.LadderStep Require EntryTests CallSites.
From Ed25519Simd.CachedAdd Require CachedAddABI.
From Ed25519Simd.LadderStep Require Import LinkedBytes Audit Object.
Import ListNotations. Local Open Scope Z_scope.

Local Definition sp:=32768.
Local Definition last:=Z.of_nat(length symbol_bytes)-1.
Local Definition cpu:=State last (fun r=>if gpr_eqb r RSP then sp else 0)
 (fun _ _=>0) (fun _ _=>false) None None (fun x=>nth (Z.to_nat x) symbol_bytes 0).
Local Definition read size:=within (sp-24) size.
Local Definition ret size := match Machine.core.Access.run
 (Machine.core.Access.Permissions (within 0 (Z.of_nat(length symbol_bytes))) (read size))
 (store_policy 0 0 0) 1 cpu with Some t=>Some (rip t,reg t RSP)|None=>None end.
Example return_slot_width : (ret 32,ret 31)=(Some (0,sp+8),None).
Proof. vm_compute;reflexivity. Qed.

Example readable_edges :
 let p:=permissions 0 16384 0 32768 65536 in
 map (Machine.core.Access.readable p)
  [16367;16368;16384+1327;16384+1328;32767;32768;32768+1279;32768+1280;65536+3519;65536+3520]=
 [false;true;true;false;false;true;true;false;true;false].
Proof. vm_compute;reflexivity. Qed.

(* Instantiate the native theorem on one flat memory with all three code
   images present and zero limbs in the separate accumulator and caches. *)
Module E:=EntryTests.
Local Definition initial pad full:=State (E.slide+wrapper_pc)
 (fun r=>match r with RSP=>E.scratch+1320+pad | RDI=>E.point | RSI=>E.cache
 | RDX=>CachedAddABI.flag_word full | _=>0 end)
 (fun _ _=>0) (fun _ _=>true) None None (fun x=>ImageMemory.contents texts (fun _=>0) (x-E.slide)).

Example all_native_entries_return pad full : PointFrame.permitted_padding pad ->
 let s:=initial pad full in exists n t,
 Machine.core.Access.run (permissions E.slide E.scratch pad E.point E.cache)
   (store_policy E.scratch pad E.point) n s=Some t /\ SysV.returns_to s t.
Proof.
 intros Padding s.
 assert (Plan:placement_ok E.slide E.scratch pad E.point E.cache) by (apply E.placed,Padding).
 assert (Map:forall a bs,In (a,bs) texts -> Program.loaded s (E.slide+a) bs).
 { apply (ImageMemory.mapped texts E.slide (fun _=>0));[vm_compute;reflexivity|].
   intro x;change (ImageMemory.contents texts (fun _=>0) (E.slide+x-E.slide)=ImageMemory.contents texts (fun _=>0) x).
   now replace (E.slide+x-E.slide) with x by ring. }
 assert (Below:forall a bs,In (a,bs) texts -> E.slide+a+Z.of_nat(length bs)<=E.scratch).
 { intros a bs [Eq|[Eq|[Eq|[]]]];injection Eq as <- <-;vm_compute;discriminate || reflexivity. }
 assert (Byte:forall x,E.scratch<=x -> State.byte s x=0).
 { intros x X;change (ImageMemory.contents texts (fun _=>0) (x-E.slide) mod 256=0).
   rewrite ImageMemory.outside;[reflexivity|intros a bs In;right;specialize (Below _ _ In);lia]. }
 assert (Zero:forall n x,E.scratch<=x -> read_le n (State.byte s) x=0).
 { induction n;intros x X;[reflexivity|cbn [read_le];rewrite Byte,IHn by lia;reflexivity]. }
 assert (Word:forall x i,E.scratch<=x -> RegionCore.words s x i=0).
 { intros;apply Zero;lia. }
 assert (Bound:loose_xyz (RegionCore.words s E.point)).
 { intros c j C J;apply Radix51.ready_loose;intros i I;unfold cell;rewrite Word by (vm_compute;discriminate).
   change (0<=0<=2^51+2^20);lia. }
 assert (Caches:forall a x,E.scratch<=x -> cache_bounds a (RegionCore.words s x)).
 { intros a x X i j I J;unfold cell;rewrite Word by exact X;change (0<=0<2^52);lia. }
 assert (SP:State.reg s RSP=E.scratch+1320+pad).
 { pose proof (CallSites.pad_cases _ _ _ _ _ Plan);change (Bits.w64(E.scratch+1320+pad)=E.scratch+1320+pad);
   apply Basics.w64_small;unfold E.scratch;lia. }
 assert (Flag:State.reg s RDX=CachedAddABI.flag_word full) by (destruct full;reflexivity).
 assert (Odd:cache_bounds false (RegionCore.words s E.cache)) by (apply Caches;vm_compute;discriminate).
 assert (Base:cache_bounds true (RegionCore.words s (E.cache+1280))) by (apply Caches;vm_compute;discriminate).
 assert (Even:cache_bounds false (RegionCore.words s (E.cache+2240))) by (apply Caches;vm_compute;discriminate).
 destruct (assembled_ladder_step_correct E.slide E.scratch pad full s Plan Map eq_refl SP Flag
   Bound Odd Base Even) as (n & t & Run & Return & _).
 exists n,t;exact (conj Run Return).
Qed.
