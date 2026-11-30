From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch sym.regions.RegionResult
 sym.regions.MemoryGeometry sym.regions.ByteMemory sym.regions.FlatMemory core.theory.WriteTrace.
From Ed25519Simd.Sha512Challenge Require Execution Output Frame Audit Object ObjectBytes LiteralBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require HashLayout Digest.
Import ListNotations. Local Open Scope Z_scope.

Definition code:=Sha512Challenge.ObjectBytes.symbol_bytes.
Definition literal:=Sha512Challenge.LiteralBytes.address.
Definition execute bias q:=Sha512Challenge.Execution.run HashEntry.callee
 (snapshot (mem(machine q)) (ip q) (length code)) bias literal (machine q).
Lemma literal_image pol : In (literal,Sha512Challenge.LiteralBytes.symbol_bytes) (children pol).
Proof. apply in_or_app;left;do 4 right;left;reflexivity. Qed.
From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition row:=HashLayout.row.
Definition field e j:=descriptor (mem e) (regs e 7%nat) (BatchWindow.row e j).
Definition messages_immutable e:=forall j k,(j<8)%nat -> 0<=k<field e j 24 -> ~writable e (field e j 16+k).

Lemma challenge_bytes bias pc e p q : placement e -> messages_immutable e -> PreparedInputs.encodings e (machine p) ->
 HashEntry.entry bias pc e p q -> forall j,(j<8)%nat ->
 Sha512Challenge.Output.challenge_input (machine q) j=
 r_bytes(row e j)++key_bytes(row e j)++(if HashLengths.enabled e (machine p) j then message(row e j) else []).
Proof.
 intros P Borrow Enc Q j J;destruct(HashEntry.args _ _ _ _ _ Q) as [_ [_ [SI [DX _]]]].
 assert (Data:PreparedInputs.encodings e (machine q)).
 { eapply PreparedInputs.keep_encodings;[|exact Enc];intros x X;apply (HashEntry.other_bytes _ _ _ _ _ Q).
   pose proof(scratch_stack _ P);unfold PreparedInputs.prefix,disjoint,span,Rows.frame,sp in *;lia. }
 assert (Bytes:forall (sig:bool),octets (mem(machine q)) ((if sig then scratch e+256 else scratch e)+32*Z.of_nat j) 32=
    octets (mem e) (ScalarInputs.encoding_ptr e j sig) 32).
 { intros sig;apply Policy.octets_ext;intros k K;specialize(Data j sig k J K);unfold PrepareCopies.dest in Data;destruct sig.
   - replace (scratch e+256+32*Z.of_nat j+k) with (scratch e+32*Z.of_nat j+256+k) by ring;exact Data.
   - rewrite Z.add_0_r in Data;exact Data. }
 unfold Sha512Challenge.Output.challenge_input;rewrite SI,DX,(HashEntry.messages _ _ _ _ _ Q j J),(HashEntry.lengths _ _ _ _ _ Q j J).
 change (octets (mem(machine q)) (scratch e+256+32*Z.of_nat j) 32++octets (mem(machine q)) (scratch e+32*Z.of_nat j) 32++
    octets (mem(machine q)) (field e j 16) (Z.to_nat(HashLengths.length e (machine p) j))=
    r_bytes(row e j)++key_bytes(row e j)++(if HashLengths.enabled e (machine p) j then message(row e j) else [])).
 rewrite (Bytes true),(Bytes false);f_equal;f_equal;unfold HashLengths.length;destruct(HashLengths.enabled e (machine p) j);[|reflexivity].
 apply Policy.octets_ext;intros k K.
 pose proof(read_word_bound (mem e) (regs e 7%nat+40*Z.of_nat(BatchWindow.row e j)+24) (proj2(proj2(initial_cpu _ P)))) as Word.
 change (BitWords.word64 (field e j 24)) in Word;change (0<=k<Z.of_nat(Z.to_nat(field e j 24))) in K;
 unfold BitWords.word64 in Word;rewrite Z2Nat.id in K by lia.
 destruct(HashEntry.writes _ _ _ _ _ Q) as [W M];rewrite M;apply (WriteTrace.frame _ _ W),(Borrow j k J K).
Qed.

End Iteration.
