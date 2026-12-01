(* Check permissions at byte granularity on actual decoded instructions. *)
From Coq Require Import ZArith List Bool.
From Machine.core Require Import State Instr Encode.
From Machine.core Require Access.
From Machine.core.theory Require Permissions BlockAccess.
Import ListNotations. Local Open Scope Z_scope.
Module Guard := Machine.core.Access.
Module Facts := Machine.core.theory.Permissions.

Definition initial (code:list Z) :=
 State 100 (fun r=>if gpr_eqb r RSP then 200 else 300)
   (fun _ j=>if Nat.eqb j 0 then 200 else 300)
   (fun _ j=>Nat.eqb j 0) None None
   (fun x=>if x <? 100 then 0 else nth (Z.to_nat (x-100)) code 0).
Definition allowed (code:list Z) data :=
 Guard.Permissions (Facts.within 100 (Z.of_nat (length code))) data.
Definition check (op:instr) p :=
 match Guard.step p open (initial (encode op)) with Some _=>true|None=>false end.

Example ret_last_executable_byte : check RET (allowed (encode RET) (Facts.within 200 8))=true.
Proof. vm_compute;reflexivity. Qed.
Example ret_missing_last_data_byte : check RET (allowed (encode RET) (Facts.within 200 7))=false.
Proof. vm_compute;reflexivity. Qed.
Example partial_instruction :
 check (MOVri32 RAX 1) (Guard.Permissions (Facts.within 100 4) (fun _=>true))=false.
Proof. vm_compute;reflexivity. Qed.
Example lea_without_read : let i:=LEA RAX (Mem RSP None NoDisp) in
 check i (allowed (encode i) (fun _=>false))=true.
Proof. vm_compute;reflexivity. Qed.
Example memory_rmw_needs_read : let i:=ALUmi Add W64 (Mem RSP None NoDisp) 1 Imm8 in
 check i (allowed (encode i) (fun _=>false))=false.
Proof. vm_compute;reflexivity. Qed.
Example memory_rmw_with_read : let i:=ALUmi Add W64 (Mem RSP None NoDisp) 1 Imm8 in
 check i (allowed (encode i) (Facts.within 200 8))=true.
Proof. vm_compute;reflexivity. Qed.
Example qword_load_needs_only_the_enabled_qword : let i:=VMOV false 2 1 true (VMem (Mem RSI None NoDisp)) in
 check i (allowed (encode i) (Facts.within 300 8))=true.
Proof. vm_compute;reflexivity. Qed.
Example qword_load_needs_all_eight_enabled_bytes : let i:=VMOV false 2 1 true (VMem (Mem RSI None NoDisp)) in
 check i (allowed (encode i) (Facts.within 300 7))=false.
Proof. vm_compute;reflexivity. Qed.

(* At address 300, an aligned move with only bit 8 set touches no lane.
   Activating lane zero at the same address must raise an alignment fault. *)
Definition aligned_move op mask :=
 let text:=encode op in let s:=set_mask (initial text) 1 mask in
 match Guard.step (allowed text (fun _=>true)) open s with Some _=>true|None=>false end.
Example alignment_uses_only_active_qwords :
 let a:=Mem RSI None NoDisp in
 let ops:=[VMOV true 2 1 true (VMem a);VMOVstore true a 1 2] in
 map (fun op=>(aligned_move op (Nat.eqb 8),aligned_move op (Nat.eqb 0))) ops =
 [(true,false);(true,false)].
Proof. vm_compute;reflexivity. Qed.

Example gather_only_active_lane : let i:=VPGATHERQQ 0 1 2 0 in
 check i (allowed (encode i) (Facts.within 200 8))=true.
Proof. vm_compute;reflexivity. Qed.
Example gather_missing_active_byte : let i:=VPGATHERQQ 0 1 2 0 in
 check i (allowed (encode i) (Facts.within 200 7))=false.
Proof. vm_compute;reflexivity. Qed.

Example masked_byte_reads_only_active_byte :
 let i:=VMOVDQU8 8 1 true (VMem (Mem RSP None NoDisp)) in
 check i (allowed (encode i) (Facts.within 200 1))=true.
Proof. vm_compute;reflexivity. Qed.
Example masked_byte_requires_active_byte :
 let i:=VMOVDQU8 8 1 true (VMem (Mem RSP None NoDisp)) in
 check i (allowed (encode i) (Facts.within 201 63))=false.
Proof. vm_compute;reflexivity. Qed.

(* BTS preserves ZF and copies the old selected bit into CF. *)
Example bts_flags :
 let s:=set_flags (set_reg (initial []) RAX (2^63)) (Some true) None in
 match Step.exec open (BTSri W64 RAX 63) 0 s with
 | Some t=>(zf t,cf t,reg t RAX) | None=>(None,None,0) end =
 (Some true,Some true,2^63).
Proof. vm_compute;reflexivity. Qed.

Example ifma_memory_source_requires_the_whole_vector :
 let op := fun kind=>VBIN kind 4 0 false 3 (VMem (Mem RSI None NoDisp)) in
 map (fun kind=>let i:=op kind in
   (check i (allowed (encode i) (Facts.within 300 64)),
    check i (allowed (encode i) (Facts.within 300 63))))
   [VPMADD52LUQ;VPMADD52HUQ]=[(true,false);(true,false)].
Proof. vm_compute;reflexivity. Qed.

(* A RIP-relative qword may lie in a different relocated symbol. Both the
   final literal byte and the gap between the images matter to the guard. *)
Example broadcast_from_another_image :
 let i:=VPBROADCASTQm 2 (RipRel 23) in
 let code:=encode i in
 let probe:=fun size=>let images:=[(0,code);(33,repeat 0 size)] in
   let inside:=BlockAccess.image_byte 100 images in
   check i (Guard.Permissions inside inside) in
 (probe 8%nat,probe 7%nat)=(true,false).
Proof. vm_compute;reflexivity. Qed.

From Machine.core.theory Require ReadDependence.

(* RET occupies one byte. A caller can replace every other byte of memory
   except its eight-byte return slot, including the rest of the fetch window. *)
Example ret_hidden_memory (elsewhere : Z -> Z) :
 let s := initial (encode RET) in
 let p := allowed (encode RET) (Facts.within 200 8) in
 let visible := fun x => Guard.executable p x || Guard.readable p x in
 let other := with_mem s (fun x => if visible x then mem s x else elsewhere x) in
 exists t, Guard.run p open 1 other = Some t /\ rip t = 0 /\ reg t RSP = 208.
Proof.
 intros s p visible other.
 assert (H : ReadDependence.agree (fun x => visible x = true) s other).
 { constructor; try reflexivity. intros x X; unfold other,byte; cbn [with_mem mem].
   now rewrite X. }
 set (stop := with_pc (set_reg s RSP 208) 0).
 assert (Run : Guard.run p open 1 s = Some stop) by (vm_compute;reflexivity).
 destruct (ReadDependence.checked_run _ _ _ _ _ _ _ H
   (fun x => proj2 (orb_true_iff _ _) ) Run) as [t [Steps Agrees]].
 exists t; split; [exact Steps|]. split; symmetry;
   [exact (ReadDependence.pc_eq Agrees)|exact (ReadDependence.reg_eq Agrees RSP)].
Qed.
