(* Form the two SHA-512 trailer words and the finishing block number from
   the eight lengths loaded through R11 and the two RIP-relative constants. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Program Permissions.
From Machine.core.theory Require BitWords.
From Ed25519Simd.Sha512Challenge Require Frame Image.
Import ListNotations. Local Open Scope Z_scope.
Module Guard:=Machine.core.Access.

Definition add_length dst disp:=VBIN VPADDQ dst 0 false 24 (VBcst (RipRel disp)).
Definition ops pc ro:=[VMOV false 24 0 false (VMem (Image.at_ 11 0));
 add_length 25 (ro+64-(pc+37));add_length 26 (ro+72-(pc+47));
 VSHIFT false 24 25 61;VSHIFT true 25 25 3;VSHIFT false 26 26 7].
Definition linked pc code ro:=encoded_at code 21 (ops pc ro).
Definition reads s table x:=within (reg s R11) 64 x || within (table+64) 16 x.
Definition length_at s:=vload s (reg s R11).
Definition calculated s t:=(forall g,reg t g=reg s g) /\ (forall a,byte t a=byte s a) /\
 (forall k j,kbit t k j=kbit s k j) /\
 (forall r j,(r<24 \/ 26<r)%nat -> lane t r j=lane s r j) /\
 forall row j,(row<3)%nat -> lane t (24+row)%nat j=Frame.length_word (length_at s j) row.

Definition put s z f next:=with_pc (set_vec s z f) next.
Definition no_stores:=Policy (fun _=>false).

Lemma add_operand s dst table next d value :
 w64(next+d)=table -> load 8 s table=value ->
 exec no_stores (add_length dst d) next s=
 Some(put s dst (fun j=>w64(lane s 24 j+value)) next).
Proof. intros Addr Word;unfold add_length;cbn [exec tuple vsrc_value ea masked enabled Step.selected vbin_lane];now rewrite Addr,Word. Qed.

Definition native pc code ro:=forall slide s,let a:=slide+pc in let table:=slide+ro in
 loaded s a code -> 0<=a -> a+Z.of_nat(length code)<=2^64 ->
 0<=table -> table+80<=2^64 -> reg s R11+64<=2^64 ->
 rip s=w64(a+21) -> load 8 s (table+64)=64 -> load 8 s (table+72)=80 ->
 exists t,Guard.run (Guard.Permissions (within a (Z.of_nat(length code))) (reads s table))
    no_stores 6 s=Some t /\ rip t=w64(a+68) /\ calculated s t.

Theorem checked pc code ro : linked pc code ro -> native pc code ro.
Proof.
 intros [Room [Bytes Valid]] slide s a table Map Lo Hi TL TH Lengths At P64 P80.
 set (l:=length_at s).
 set (loaded:=put s 24 l (a+27)).
 assert (Array:ea s 64 (a+27) (Image.at_ 11 0)=reg s R11).
 { change (w64(reg s R11+0+0)=reg s R11);rewrite !Z.add_0_r;apply w64_small,w64_range. }
 assert (Read:Guard.span_ok (reads s table) (reg s R11) 64=true).
 { apply span_checked;pose proof(w64_range(gprs s R11));fold (reg s R11) in H;split;[lia|split;[exact Lengths|]].
   intros i I;apply Bool.orb_true_iff;left;apply Bool.andb_true_iff;split;apply Z.leb_le || apply Z.ltb_lt;lia. }
 assert (Literal:forall k,64<=k<=72 -> Guard.span_ok (reads s table) (table+k) 8=true).
 { intros k K;apply span_checked;split;[lia|split;[change (table+k+8<=2^64);lia|]].
   intros i I;apply Bool.orb_true_iff;right;apply Bool.andb_true_iff;split;apply Z.leb_le || apply Z.ltb_lt;lia. }
 assert (Disp:forall k endpc,64<=k<=72 -> w64(a+endpc+(ro+k-(pc+endpc)))=table+k)
   by (intros;unfold a,table;replace (slide+pc+endpc+(ro+k-(pc+endpc))) with (slide+ro+k) by ring;
       apply w64_small;unfold table in *;lia).
 assert (U:forall j,lane loaded 24 j=l j).
 { intro j;change (w64(l j)=l j);apply w64_small,load8_range. }
 set (prefixed:=put loaded 25 (fun j=>w64(lane loaded 24 j+64)) (a+37)).
 set (biased:=put prefixed 26 (fun j=>w64(lane prefixed 24 j+80)) (a+47)).
 set (high:=put biased 24 (fun j=>Z.shiftr (lane biased 25 j) 61) (a+54)).
 set (low:=put high 25 (fun j=>w64(Z.shiftl (lane high 25 j) 3)) (a+61)).
 set (result:=put low 26 (fun j=>Z.shiftr (lane low 26 j) 7) (a+68)).
 assert (Path:checked_path (reads s table) no_stores (a+21) (ops pc ro) s result).
 { eapply (next_at _ _ a 21 27 _ _ _ loaded);[reflexivity|exact At| | |].
   - intros b k [Eq|[]];injection Eq as <- <-;change (Guard.span_ok (reads s table) (ea s 64 (a+27) (Image.at_ 11 0)) 64=true).
     now rewrite Array.
   - change (Some(put s 24 (vload s (ea s 64 (a+27) (Image.at_ 11 0))) (a+27))=Some loaded);now rewrite Array.
   - eapply (next_at _ _ a 27 37 _ _ _ prefixed);[reflexivity|reflexivity| | |].
     + intros b k [Eq|[]];injection Eq as <- <-;change (Guard.span_ok (reads s table) (w64(a+37+(ro+64-(pc+37)))) 8=true).
       rewrite Disp by lia;apply Literal;lia.
     + apply (add_operand _ _ (table+64));[apply Disp;lia|exact P64].
     + eapply (next_at _ _ a 37 47 _ _ _ biased);[reflexivity|reflexivity| | |].
       * intros b k [Eq|[]];injection Eq as <- <-;change (Guard.span_ok (reads s table) (w64(a+47+(ro+72-(pc+47)))) 8=true).
         rewrite Disp by lia;apply Literal;lia.
       * apply (add_operand _ _ (table+72));[apply Disp;lia|exact P80].
       * eapply (next_at _ _ a 47 54 _ _ _ high);[reflexivity|reflexivity|intros b k []|reflexivity|].
         eapply (next_at _ _ a 54 61 _ _ _ low);[reflexivity|reflexivity|intros b k []|reflexivity|].
         eapply (next_at _ _ a 61 68 _ _ _ result);[reflexivity|reflexivity|intros b k []|reflexivity|constructor]. }
 exists result;split;[exact (path_in_image _ _ a code 21 (ops pc ro) _ _ Path Valid Room Bytes Map Lo Hi (fun _ _=>eq_refl))|].
 split;[reflexivity|]. unfold calculated;do 3 (split;[reflexivity|]);split.
 - intros r j R;unfold result,low,high,biased,prefixed,loaded,put;repeat first [rewrite lane_with_pc|rewrite lane_set_vec_other by lia];reflexivity.
 - intros [|[|[|r]]] j R;[| | |lia];unfold result,low,high,biased,prefixed,put;cbn [Nat.add Frame.length_word];
   repeat first [rewrite lane_with_pc|rewrite lane_set_vec_other by discriminate|rewrite lane_set_vec_same|rewrite w64_idem|rewrite U];
   try reflexivity.
   all: apply w64_small;apply BitWords.shr_range;[apply w64_range|lia].
Qed.
