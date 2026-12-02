(* The core state at the decoder's CALL of the key's coordinate finish
   (decoder offset 185), reached from the scalar return [c]: both encodings
   staged, unpacked and set up, both powers computed, the caller saved. *)
From Coq Require Import List ZArith.
From Machine.core Require Bits State.
From Machine.core.theory Require Permissions Images.
From Curve25519 Require Radix51 DecompressionRadix51.
From Curve25519.group Require Decompression.
From Ed25519Simd.Decode Require Decode NativeProduct FieldLiterals DecoderBytes ProductAccess.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require BatchWindow BatchScalar ScalarInputs PrepareCopies BatchDecode DecoderFrame
 PowerReturn DecoderSetupAccess KeySquare.
Local Open Scope Z_scope.

Section Iteration.
Context `{iteration:BatchWindow.t}.
(* The caller's return slot, and the decoder's 64-byte aligned frame holding
   the key's power rows at +0 and the signature's at +320. *)
Definition saved pol e:=BatchScalar.common_top pol e-112.
Definition frame pol e:=DecoderFrame.top (saved pol e).
(* Bytes the segment may write: the staged copies, both decoded points and
   the private stack. *)
Definition written pol e x:=scratch e<=x<scratch e+512 \/ scratch e+1024<=x<scratch e+3584 \/
 Return.sp e-16384<=x<BatchScalar.common_top pol e-104.
Definition row (s:State.state) a j : nat->Z:=fun i=>State.load 8 s (a+64*Z.of_nat i+8*Z.of_nat j).
Definition setup_permissions pol bias e:=Permissions.union (BatchDecode.copy_permissions bias e::PowerReturn.permissions pol bias e::
 DecoderSetupAccess.pair_phases bias (BatchDecode.source e false) (BatchDecode.source e true)
 (BatchDecode.point e false) (BatchDecode.point e true) (KeySquare.link_slot pol e)).
Record entry pol bias e (c s:State.state) : Prop := Entry {
 mapped : Images.images_ok bias ProductAccess.images s;
 at_call : State.rip s=Bits.w64(bias+DecoderBytes.address+185);
 stack : State.reg s State.RSP=frame pol e;
 key_point : State.reg s State.RBX=BatchDecode.point e false /\ State.reg s State.RDI=BatchDecode.point e false;
 key_powers : State.reg s State.RSI=frame pol e;
 pair : State.reg s State.R12=2;
 base : State.reg s State.RBP=saved pol e-8;
 key_sign : State.reg s State.R9=State.reg s State.R13;
 signs : forall (sig:bool) j,(j<8)%nat -> Z.testbit (State.reg s (if sig then State.R14 else State.R13)) (Z.of_nat j)=
   Z.testbit (BatchDecode.original_encoding sig e j) 255;
 constants : forall j k,(k<4)%nat -> State.lane s (28+k) j=FieldLiterals.constant k;
 inputs : forall (sig:bool) j,(j<8)%nat -> let pt:=BatchDecode.point e sig in let y:=row s (pt+320) j in
   let t:=row s (frame pol e+if sig then 320 else 0) j in
   BatchDecode.radix_digits y /\ Radix51.limbs y=BatchDecode.original_encoding sig e j mod 2^255 /\
   Radix51.squared t /\
   Decode.value t=Decompression.power (Decode.value (Decode.uv NativeProduct.kernel y)) Decompression.exponent /\
   forall i,(i<5)%nat -> row s pt j i=DecompressionRadix51.u_digits (Decode.yy NativeProduct.kernel y) i /\
     row s (pt+960) j i=Decode.uv NativeProduct.kernel y i;
 return_slot : State.load 8 s (saved pol e)=Bits.w64(bias+PrepareChunk.CommonBytes.address+142);
 saved_registers : State.load 8 s (saved pol e-8)=State.reg c State.RBP /\
   State.load 8 s (saved pol e-16)=State.reg c State.RBX /\ State.load 8 s (saved pol e-24)=State.reg c State.R12 /\
   State.load 8 s (saved pol e-32)=State.reg c State.R13 /\ State.load 8 s (saved pol e-40)=State.reg c State.RAX;
 staged : PrepareCopies.staged (State.byte e) (State.byte s) (scratch e) (ScalarInputs.encoding_ptr e) 8;
 kept : forall x,~written pol e x -> State.byte s x=State.byte c x
}.
End Iteration.
