(* What the decoder segment leaves at the caller's branch on the eligible
   lanes (common+142 .. next), on the core state: the three masks, the
   decoded points, the staged encodings and the caller's untouched bytes. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Bits State.
From Machine.core.theory Require ByteRanges.
From Curve25519 Require Scalar.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require BatchWindow BatchScalar ScalarInputs ScalarReject PrepareCopies BatchDecode Rows
 PrepareNative RootDecision DecodedRows.
Local Open Scope Z_scope.

Lemma masked_byte a b : 0<=b<256 -> 0<=Z.land a b<256.
Proof. intro B;rewrite <-(Z.mod_small b (2^8) B),<-Z.land_ones,Z.land_assoc,Z.land_ones by lia;apply Z.mod_pos_bound;lia. Qed.
Definition next mask:=if mask=?0 then 258 else 161.

Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition candidate e j:=ScalarReject.original_scalar e (BatchWindow.row e j)<Scalar.L /\
 RootDecision.decodes false e j /\ RootDecision.decodes true e j.
(* The staged copies, both decoded points, the private stack and the eligibility byte. *)
Definition touched pol e x:=scratch e<=x<scratch e+512 \/ scratch e+1024<=x<scratch e+3584 \/
 sp e-16384<=x<BatchScalar.common_top pol e-104 \/ x=Rows.frame e+840.
Record post pol bias e (c u:State.state) : Prop := Post {
 destination : State.rip u=Bits.w64(bias+PrepareNative.common+next (State.reg u State.R14));
 mask_byte : 0<=State.reg u State.R14<256;
 bit : forall j,(j<8)%nat -> (Z.testbit (State.reg u State.R14) (Z.of_nat j)=true <-> candidate e j);
 live_branch : State.reg u State.R14<>0 <-> exists j,(j<8)%nat /\ candidate e j;
 sig_byte : State.byte u (Rows.frame e+840)=State.reg u State.RAX;
 sig_bits : forall j,(j<8)%nat -> (Z.testbit (State.byte u (Rows.frame e+840)) (Z.of_nat j)=true <-> RootDecision.decodes true e j);
 key_bits : forall j,(j<8)%nat -> (Z.testbit (State.reg u State.R15) (Z.of_nat j)=true <-> RootDecision.decodes false e j);
 kept_rbp : State.reg u State.RBP=State.reg c State.RBP;
 scratch_base : State.reg u State.RBX=scratch e;
 identity_address : State.reg u State.R12=State.reg e State.R8;
 prepared_address : State.reg u State.R13=Rows.frame e+768;
 stack : State.reg u State.RSP=BatchScalar.common_top pol e-104;
 staged : PrepareCopies.staged (State.byte e) (State.byte u) (scratch e) (ScalarInputs.encoding_ptr e) 8;
 key_rows : DecodedRows.geometry false e (ByteRanges.buffer_words (State.byte u) (BatchDecode.point e false));
 sig_rows : DecodedRows.geometry true e (ByteRanges.buffer_words (State.byte u) (BatchDecode.point e true));
 kept : forall x,~touched pol e x -> State.byte u x=State.byte c x
}.
End Iteration.
