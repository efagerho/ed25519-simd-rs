From Coq Require Import List ZArith.
From Machine.core.theory Require Import BitWords.
From Ed25519Simd.Sha512Challenge Require Import Image.
From Ed25519Simd.Sha512Challenge Require Output Frame Lanes Full CorePublish CoreFeed CoreTranspose RowDispatch RowLoader LoopControl.
Local Open Scope Z_scope.

Record sha512_contract pc code ro literal : Prop := {
  linked_text : image pc ro = code;
  linked_literals : literals = literal;
  core_return : Full.native pc code ro literal
}.

(* The core block contracts the release theorem composes, kept separately so
   that a mutation can be refuted at the block it changes. *)
Record component_facts pc code ro literal : Prop := {
  relative_operands_fit : displacements pc ro 0 listing = true;
  message_offsets_fit : forall s t, Frame.bounded_lengths s ->
    (t<=Lanes.maximum (Output.challenge_input s))%nat -> word64 (128*Z.of_nat t+128);
  message_rows : RowDispatch.native code;
  row_loader_return : RowLoader.native code;
  block_control : LoopControl.completed code /\ LoopControl.continuing code;
  transpose_rows : CoreTranspose.native pc code ro literal;
  publication : CorePublish.native pc code ro literal;
  compression : CoreFeed.native pc code ro literal
}.
