(* Changing k4 to k5 on the first store suppresses lane zero's digest.
   The rest of the publication loop still runs to its ordinary exit. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Program Permissions.
From Ed25519Simd.Sha512Challenge Require Import Audit.
From Ed25519Simd.Sha512Challenge Require CorePublish RowDispatch.
From Mutations Require Import ShaImage.
Module Guard:=Machine.core.Access.
Local Open Scope Z_scope.

Definition output:=pc+Z.of_nat(length code).
Definition initial:=State (pc+Z.of_nat CorePublish.start) (fun _=>output)
 (fun _ _=>0x8080808080808080) (fun r j=>(r=?4)%nat && (j=?0)%nat) None None image.
Definition observed base text table s :=
 option_map (fun t=>byte t (CorePublish.dest s))
 (Guard.run (RowDispatch.permissions text base (within table 64)) (CorePublish.policy s)
   (CorePublish.steps s) s).
Example missing_digest : observed pc code ro initial=Some 0.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Guard.run.

Lemma byte_verdict base text table data s :
 loaded s base text -> 0<=base -> base+Z.of_nat(length text)<=2^64 ->
 0<=table -> table+64<=2^64 -> table mod 64=0 -> loaded s table data ->
 CorePublish.dest s+512<=2^64 ->
 (forall x,base<=x<base+Z.of_nat(length text) -> writable (CorePublish.policy s) x=false) ->
 rip s=w64(base+Z.of_nat CorePublish.start) -> kbit s 4 0=true ->
 byte_of (lane s 16%nat 0%nat) 7=128 -> observed base text table s=Some 0 ->
 ~component_facts base text table data.
Proof.
 intros M Lo Hi Low High Align L Fit Apart PC Enabled Value Wrong C.
 pose proof (publication _ _ _ _ C 0 s) as Pub;rewrite !Z.add_0_l in Pub.
 destruct (Pub M Lo Hi Low High Align L Fit Apart PC) as [t [Run [_ [_ [_ [_ Out]]]]]].
 unfold observed in Wrong;rewrite Run in Wrong;injection Wrong as Wrong.
 specialize (Out 0%nat 0%nat 0%nat ltac:(lia) ltac:(lia) ltac:(lia)).
 change (byte t (CorePublish.dest s+0+0+0)=
   if kbit s 4 0 then byte_of (lane s 16%nat 0%nat) 7 else byte s (CorePublish.dest s+0+0+0)) in Out.
 rewrite !Z.add_0_r,Enabled,Value,Wrong in Out;discriminate.
Qed.

Theorem rejected_by_missing_digest : ~component_facts pc code ro literal.
Proof.
 destruct (mapped initial octet) as [M L]. eapply (byte_verdict _ _ _ _ initial);try eassumption.
 - vm_compute;discriminate.
 - vm_compute;discriminate.
 - vm_compute;discriminate.
 - vm_compute;discriminate.
 - vm_compute;reflexivity.
 - vm_compute;discriminate.
 - intros x [_ H];change (within output 512 x=false).
   unfold within;apply andb_false_iff;left;apply Z.leb_gt;unfold output;exact H.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact missing_digest.
Qed.
