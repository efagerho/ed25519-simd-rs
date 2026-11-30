(* Nine rows span a back edge. Eight have noncanonical S. The last row has
   canonical S=0 and an undecodable key with y=2. Its message is unreadable. *)
From Coq Require Import List ZArith Bool Lia Field.
From Machine.core Require Bits Access.
From Machine Require Import sym.cursors.LinkedCalls.
From Curve25519.group Require Import PrimeField Affine PointEncoding.
From Ed25519Simd.VerifyBatch Require Import Policy Screened.
Import ListNotations. Local Open Scope Z_scope.
Local Definition rows:=16384.
Local Definition keys:=32768.
Local Definition sigs:=65536.
Local Definition msg:=131072.
Local Definition memory x:=
 if (rows<=?x)&&(x<?rows+9*40) then let j:=(x-rows)/40 in
 Bits.byte_of (nth (Z.to_nat((x-rows) mod 40/8)) [keys+64*j;sigs+128*j;msg;3;j] 0) ((x-rows) mod 8)
 else if (sigs<=?x)&&(x<?sigs+8*128)&&((x-sigs) mod 128>=?32)&&((x-sigs) mod 128<?64) then 255
 else if x=?keys+8*64 then 2 else 0.
Local Definition caller:=CPU (fun r=>match r with 4%nat=>8192 | 6%nat=>9 | 7%nat=>rows | 1%nat=>262144 | _=>0 end)
 (fun _ _=>0) None memory.

Local Lemma no_key_two P : ~PointEncoding.decodes 2 P.
Proof.
 intros [Y _];pose proof (on_edwards P) as Eq;rewrite Y in Eq.
 set (y:=residue 2) in *;change (on_curve (x P) y) in Eq.
 set (factor:=(1+d*y*y)%fp).
 assert (Nonzero:factor<>0%fp) by (vm_compute;discriminate).
 assert (Bad:forall z:fp,(z*z)%fp<>((y*y-1)/factor)%fp) by
  (apply nonsquare_by_euler;vm_compute;discriminate).
 apply (Bad (x P));assert (Numerator:(y*y-1)%fp=(factor*(x P*x P))%fp).
 { unfold factor,on_curve in *;transitivity ((y*y-x P*x P)+(x P*x P-1))%fp;[ring|rewrite Eq;ring]. }
 rewrite Numerator;field;exact Nonzero.
Qed.

Example mixed_screen : Screened.all_ineligible caller /\ ~ScalarReject.all_noncanonical caller.
Proof.
 split.
 - intros i I [Canon [_ [P Key]]];change (i<9)%nat in I.
   destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]];try lia;
     first [exfalso;exact (no_key_two P Key)|vm_compute in Canon;discriminate].
 - intro Bad;specialize (Bad 8%nat ltac:(change (8<9)%nat;lia));vm_compute in Bad;exact (Bad eq_refl).
Qed.

Example mixed_footprint pol :
 let p:=Screened.permissions pol (2^30) 0 [195] caller in
 map (Access.readable p) [keys+8*64+31;keys+8*64+32;sigs+8*128+63;sigs+8*128+64;
   msg;8192-4096;8192-4097;8192+7;8192+8;262144+3583;262144+3584]=
 [true;false;true;false;false;true;false;true;false;true;false].
Proof. destruct pol;vm_compute;reflexivity. Qed.
