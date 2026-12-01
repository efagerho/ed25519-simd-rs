(* Save the eight incoming chaining words and form the two round-table
   pointers. The compression theorem reads back these exact stack rows. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Program Permissions BlockWalk.
From Machine.core.theory Require Images.
From Ed25519Simd.Sha512Challenge Require VectorSpill.
From Ed25519Simd.Sha512Challenge Require CoreFeed CoreRounds.
Import ListNotations. Local Open Scope Z_scope.
Definition spills:=VectorSpill.code RSP 0 16 0 8.
Definition pointers pc ro:=[LEA R10 (RipRel (ro+192-(pc+841)));LEA RDX (RipRel (ro+704-(pc+848)))].
Definition linked pc code ro:=encoded_at code 771 spills /\ encoded_at code 834 (pointers pc ro) /\
 (771+length(flat_map encode spills)=834)%nat /\ CoreRounds.round_off true 0=848%nat.
Definition ready table s t:=reg t R10=table+192 /\ reg t RDX=table+704 /\
 (forall g,g<>R10 -> g<>RDX -> reg t g=reg s g) /\
 (forall z j,lane t z j=lane s z j) /\ (forall k j,kbit t k j=kbit s k j) /\
 (forall i j,(i<8)%nat -> (j<8)%nat -> CoreFeed.saved t i j=lane s (16+i)%nat j) /\
 forall x,x<reg s RSP \/ reg s RSP+512<=x -> byte t x=byte s x.

Theorem enter pc code ro slide pol s : linked pc code ro ->
 let a:=slide+pc in let table:=slide+ro in loaded s a code -> 0<=a -> a+Z.of_nat(length code)<=2^64 ->
 0<=table -> table+832<=2^64 ->
 (forall x,a<=x<a+Z.of_nat(length code) -> writable pol x=false) ->
 reg s RSP mod 64=0 -> reg s RSP+512<=2^64 -> (forall x,reg s RSP<=x<reg s RSP+512 -> writable pol x=true) ->
 rip s=w64(a+771) -> exists t,CoreRounds.G.run (CoreRounds.G.Permissions (within a (Z.of_nat(length code))) (fun _=>false)) pol 10 s=Some t /\ rip t=w64(a+Z.of_nat(CoreRounds.round_off true 0)) /\ ready table s t.
Proof.
 intros [Spill [Ptrs [Width End]]] a table Map Lo Hi Low High Protect Al Room Allow IP.
 assert (Base:VectorSpill.address RSP 0 s 0=reg s RSP) by (unfold VectorSpill.address,VectorSpill.disp;cbn;ring).
 destruct (VectorSpill.run_rows RSP 0 16 code a 771 8 pol s Spill Map Lo Hi Protect ltac:(now rewrite Base)
   ltac:(rewrite Base;apply reg_range) ltac:(rewrite Base;exact Room) ltac:(rewrite Base;exact Allow) IP)
   as (u & Save & At & [G [V [K Flags]]] & Mem).
 pose proof (run_erases _ _ _ _ _ Save) as Eight.
 assert (Code:loaded u a code) by (eapply Images.loaded_after;[exact Eight|exact Map|intros i I;apply Protect;lia]).
 assert (Pc:rip u=w64(a+834)).
 { change (rip u=w64(a+771+Z.of_nat(length(flat_map encode spills)))) in At;rewrite At;f_equal;lia. }
 set (v:=with_pc (set_reg u R10 (w64(table+192))) (a+841)).
 set (t:=with_pc (set_reg v RDX (w64(table+704))) (a+848)).
 assert (Addr:forall d n,w64(a+n+(ro+d-(pc+n)))=w64(table+d))
   by (intros;unfold a,table;f_equal;ring).
 assert (Path:checked_path (fun _=>false) pol (a+834) (pointers pc ro) u t).
 { eapply (next_at _ _ a 834 841 _ _ _ v);[reflexivity|exact Pc|intros x n []| |].
   - cbn [exec ea];rewrite Addr;reflexivity.
   - eapply (next_at _ _ a 841 848 _ _ _ t);[reflexivity|reflexivity|intros x n []| |constructor].
     cbn [exec ea];rewrite Addr;reflexivity. }
 destruct Ptrs as [Fit [Bytes Valid]];pose proof (path_in_image _ _ a code 834 _ _ _ Path Valid Fit Bytes Code Lo Hi Protect) as Two.
 exists t;split;[eapply (run_append _ pol 8 2);[exact Save|exact Two]|]. split;[rewrite End;reflexivity|].
 assert (Regs:forall g,g<>R10 -> g<>RDX -> reg t g=reg s g).
 { intros g A B;unfold t,v;repeat first [rewrite reg_with_pc|rewrite reg_set_reg_other by congruence];apply G. }
 split;[change (w64(w64(table+192))=table+192);rewrite w64_idem;apply w64_small;lia|].
 split;[change (w64(w64(table+704))=table+704);rewrite w64_idem;apply w64_small;lia|].
 split;[exact Regs|split;[exact V|split;[exact K|split]]].
 - intros i j I J;unfold CoreFeed.saved,CoreFeed.row;rewrite Regs by discriminate.
   rewrite w64_small by (pose proof(reg_range s RSP);lia).
   exact (VectorSpill.read_row RSP 0 16 s t 8 0 (byte s) i j Mem ltac:(lia) J).
 - intros x Outside;change (byte u x=byte s x);rewrite Mem,VectorSpill.written_out;[reflexivity|rewrite Base;exact Outside].
Qed.
