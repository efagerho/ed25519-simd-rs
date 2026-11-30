(* KORTESTW followed by a short JZ on the same 16-bit mask. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads BitWords Program Access.
Import ListNotations. Local Open Scope Z_scope.

Definition ops k off target :=
 [KORTESTW k k;JCC CondE true (Z.of_nat target-(Z.of_nat off+6))].
Definition value s k := bits_value 16 (kbit s k).

Lemma select code origin off target k s read pol :
 (k<8)%nat -> encoded_at code off (ops k off target) ->
 loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 (forall x,origin<=x<origin+Z.of_nat(length code) -> writable pol x=false) ->
 rip s=w64(origin+Z.of_nat off) ->
 exists t,Machine.core.Access.run (Machine.core.Access.Permissions (within origin (Z.of_nat(length code))) read)
  pol 2 s=Some t /\
 rip t=w64(origin+Z.of_nat(if value s k=?0 then target else (off+6)%nat)) /\
 gprs t=gprs s /\ mem t=mem s /\ vecs t=vecs s /\ kmasks t=kmasks s.
Proof.
 intros K [Room [Image Valid]] Map Lo Hi Apart PC.
 set (a:=origin+Z.of_nat off) in *. set (m:=value s k).
 assert (Mask:bits_value 16 (fun j=>kbit s k j || kbit s k j)=m)
   by (apply bits_value_ext;intros;apply orb_diag).
 assert (Width:length (encode (KORTESTW k k))=4%nat)
   by (do 8 (destruct k;[reflexivity|]);lia).
 set (delta:=Z.of_nat target-(Z.of_nat off+6)).
 set (u:=with_pc (set_flags s (Some(m=?0)) (Some(m=?65535))) (a+4)).
 set (t:=with_pc u (if m=?0 then a+4+2+delta else a+4+2)).
 assert (Path:checked_path read pol a (ops k off target) s t).
 { eapply next_instruction with (u:=u);[exact PC|intros x n []| |].
   - rewrite Width;cbn [exec];unfold u;now rewrite Mask.
   - rewrite Width;eapply next_instruction with (u:=t);[reflexivity|intros x n []|reflexivity|constructor]. }
 exists t;split;[eapply (path_in_image _ _ _ _ _ _ _ _ Path);eauto;reflexivity|].
 split;[|repeat split;reflexivity]. unfold t;rewrite rip_with_pc;fold m.
 unfold delta,a;destruct (m=?0);f_equal;try rewrite Nat2Z.inj_add;change (Z.of_nat 6) with 6 in *;ring.
Qed.
