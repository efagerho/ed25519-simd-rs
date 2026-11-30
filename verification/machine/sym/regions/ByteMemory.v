From Machine.core.theory Require Export ByteRanges.
From Machine.core Require State.
From Coq Require Import ZArith List Lia.
From Machine Require Import sym.regions.Blocks sym.regions.MemoryTrace sym.regions.FlatMemory sym.regions.WordBounds.
Import ListNotations.
Open Scope Z_scope.

Lemma vector_byte_lane v j k : 0 <= k < 8 ->
 vector_byte v (8*Z.of_nat j+k) = word_byte (v j) k.
Proof.
 intro K. unfold vector_byte.
 replace (8*Z.of_nat j+k) with (k+Z.of_nat j*8) by ring.
 rewrite Z.div_add,Z.mod_add by lia. rewrite Z.div_small,Z.mod_small by lia.
 cbn [Z.add]. now rewrite Nat2Z.id.
Qed.

Theorem agrees_read_vector loc tracked d slots flat a j :
 agrees loc tracked d slots flat -> tracked (VectorCell a) ->
 data_words d -> (j < 8)%nat ->
 read_word flat (address_of loc a + 8*Z.of_nat j) = memory d a j.
Proof.
 intros A T [_ W] J. apply read_word_exact; [now apply W|].
 intros k K. replace (address_of loc a+8*Z.of_nat j+k) with
   (cell_address loc (VectorCell a)+(8*Z.of_nat j+k)) by (unfold cell_address; ring).
 apply (A (VectorCell a) (8*Z.of_nat j+k)); auto; [cbn [width]; lia|].
 cbn [cell_byte]; now rewrite vector_byte_lane.
Qed.

Definition data_from_bytes loc regs flat := Data regs
 (fun a j => read_word flat (address_of loc a+8*Z.of_nat j)).
Lemma data_from_bytes_words loc regs flat :
 byte_memory flat -> (forall j r, (j<8)%nat -> word64 (regs j r)) ->
 data_words (data_from_bytes loc regs flat).
Proof. intros B R; split; [exact R|intros; now apply read_word_bound]. Qed.
Lemma data_from_bytes_agrees loc tracked regs slots flat :
 byte_memory flat ->
 (forall a t, tracked (ReturnSlot a) -> slots a = Some t ->
   word64 (pc_word loc t) /\ read_word flat (address_of loc a) = pc_word loc t) ->
 agrees loc tracked (data_from_bytes loc regs flat) slots flat.
Proof.
 intros B S [a|a] k b T K V.
 - cbn [cell_byte vector_byte data_from_bytes memory] in V. inversion V; subst b.
   change (flat (address_of loc a+k) =
     word_byte (read_word flat (address_of loc a+8*Z.of_nat (Z.to_nat (k/8)))) (k mod 8)).
   rewrite Z2Nat.id by (apply Z.div_pos; cbn [width] in K; lia).
   rewrite read_word_byte by (auto; apply Z.mod_pos_bound; lia).
   pose proof (Z.div_mod k 8 ltac:(lia)); f_equal; lia.
 - cbn [cell_byte] in V. destruct (slots a) as [t|] eqn:E; [|discriminate].
   inversion V; subst b. destruct (S _ _ T E) as [_ R].
   rewrite <-R. symmetry; now apply read_word_byte.
Qed.

Lemma write_event_well_formed loc e d flat :
 byte_memory flat -> byte_memory (write_event loc e d flat).
Proof.
 intro B; destruct e as [op|a t|a t]; [destruct op| |]; try exact B;
 apply write_bytes_well_formed; auto; intros; apply word_byte_bound.
Qed.
Theorem replay_well_formed p loc es d flat :
 byte_memory flat -> byte_memory (replay p loc es d flat).
Proof.
 revert d flat; induction es; intros d flat B; [exact B|].
 cbn [replay]; apply IHes,write_event_well_formed,B.
Qed.

Theorem write_read_vector flat a v j : (j<8)%nat -> word64 (v j) ->
 read_word (write_bytes flat a 64 (vector_byte v)) (a+8*Z.of_nat j) = v j.
Proof.
 intros J W; apply read_word_exact; [exact W|]. intros k K.
 replace (a+8*Z.of_nat j+k) with (a+(8*Z.of_nat j+k)) by ring.
 rewrite write_at by lia. now apply vector_byte_lane.
Qed.

(* A buffer's qword index is its vector index followed by its lane index. *)
Lemma vector_word_address loc region k :
 address_of loc(region,64*Z.of_nat(k/8))+8*Z.of_nat(k mod 8)=
 origin loc region+8*Z.of_nat k.
Proof.
 unfold address_of;cbn [fst snd].
 pose proof(Nat.div_mod k 8 ltac:(lia))as D;apply(f_equal Z.of_nat)in D.
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul in D;lia.
Qed.
Lemma decoded_buffer loc vectors flat region k :
 memory(data_from_bytes loc vectors flat)(region,64*Z.of_nat(k/8))(k mod 8)%nat=
 buffer_words flat(origin loc region)k.
Proof. unfold data_from_bytes,buffer_words;cbn [memory];now rewrite vector_word_address. Qed.
