(* Rust's zero-count path tail-jumps to the inner empty return before loading
   any descriptor. Both images are decoded at their linked addresses. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits Instr State Step.
From Machine.core.theory Require Import Program Images BranchTree Basics Memory.
From Machine.core.theory Require Permissions BlockAccess Reads.
From Ed25519Simd.VerifyBatch Require StrictBytes ZipBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Definition outer:=StrictBytes.address.
Local Definition inner:=ZipBytes.address.
Definition images:= [(outer,StrictBytes.symbol_bytes);(inner,ZipBytes.symbol_bytes)].
Local Definition cut x:=(x=?outer+5)||(x=?inner+9).
Local Definition route:=Eval vm_compute in
 match build 7 images cut outer with Some path=>path|None=>End end.

Definition permissions bias sp:=G.Permissions (BlockAccess.image_byte bias images) (Permissions.within sp 8).
Theorem returns bias s : images_ok bias images s -> rip s=w64(bias+outer) ->
 reg s RSI=0 -> reg s RSP+8<=2^64 ->
 exists n t,G.run (permissions bias (reg s RSP)) (Policy (fun _=>false)) n s=Some t /\
 rip t=load 8 s (reg s RSP) /\ reg t RSP=w64(reg s RSP+8) /\ reg t RAX=1 /\
 (forall g,g<>RAX -> g<>RSP -> reg t g=reg s g) /\ (forall a,byte t a=byte s a).
Proof.
 intros Im PC Empty Room.
 assert (RO:readonly bias images (Policy (fun _=>false))) by (intros a bs In j J;reflexivity).
 eapply (sound (permissions bias (reg s RSP)) _ bias images cut RO (BlockAccess.mapped_executable _ _)
   7 outer route s _ ltac:(vm_compute;reflexivity) Im PC).
 unfold route; cbn [pre exec holds width_bits option_map].
 rewrite Empty. change (trunc 64 (Z.land 0 0)=?0) with true.
 repeat rewrite ?Reads.zf_with_pc,?Reads.zf_set_flags,?Reads.reg_with_pc,?Reads.reg_set_flags,?Empty.
 change (trunc 64 (Z.land 0 0)=?0) with true.
 cbv beta iota.
 repeat split;try solve [intros ? ? []].
 all: try solve [unfold Permissions.data_allowed;apply Permissions.single_span;change
   (G.span_ok (Permissions.within (reg s RSP) 8) (reg s RSP) 8=true);
   apply Permissions.span_within;pose proof (w64_range (gprs s RSP));fold (reg s RSP) in *;lia].
 all: try solve [intro;reflexivity].
 all: try apply w64_small,load8_range;try apply w64_idem.
 all: try (intros g A B;destruct g;reflexivity || contradiction).
Qed.
