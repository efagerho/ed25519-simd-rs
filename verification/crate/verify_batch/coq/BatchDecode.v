(* Where the decoder segment works: the staged sources, both decoded points,
   the copy loop's permissions and the original encodings. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require State.
From Machine Require Import sym.regions.MemoryGeometry.
From Curve25519 Require Radix51.
From Ed25519Simd.Decode Require DecoderBytes HelperBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Rows Return LoadedImage ScalarInputs.
From Ed25519Simd.VerifyBatch Require BatchWindow EncodingAccess.
Local Open Scope Z_scope.

Section Iteration.
Context `{iteration:BatchWindow.t}.

Definition readable e := forall j sig,(j<8)%nat ->
 let p:=encoding_ptr e j sig in fits64 p 32 /\ forall x,p<=x<p+32 -> ~writable e x.
Definition copy_permissions bias e:=EncodingAccess.permissions bias (Rows.frame e+512) (encoding_ptr e).
Lemma decode_in pol : In (DecoderBytes.address,DecoderBytes.symbol_bytes) (children pol).
Proof. apply in_or_app;left;do 5 right;left;reflexivity. Qed.

Definition source_offset (signature:bool) : Z := if signature then 256 else 0.
Definition point_offset (signature:bool) : Z := if signature then 2304 else 1024.
Definition source e signature := scratch e+source_offset signature.
Definition point e signature := scratch e+point_offset signature.
Lemma point_aligned e signature : scratch e mod 64=0 -> point e signature mod 64=0.
Proof. intro A;unfold point,point_offset;destruct signature;[replace 2304 with (36*64) by reflexivity|replace 1024 with (16*64) by reflexivity];now rewrite Z.mod_add by lia. Qed.
Definition original_encoding (signature:bool) e j := let input:=read_input (State.byte e) (State.reg e State.RDI) (BatchWindow.row e j) in
 little_endian (if signature then r_bytes input else key_bytes input).
Lemma helper_in pol : In (Decode.HelperBytes.address,Decode.HelperBytes.symbol_bytes) (children pol).
Proof. apply in_or_app;left;do 7 right;left;reflexivity. Qed.
Definition radix_digits := Radix51.field_bound (fun _=>Radix51.radix-1).
Lemma digits_split y : radix_digits y -> Radix51.split_field y.
Proof. intros B i I;specialize(B i I);unfold Radix51.radix,Radix51.split in *;lia. Qed.
End Iteration.
