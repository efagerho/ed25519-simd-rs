From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds sym.cursors.LinkedCalls
 sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.cursors.LinkedRun sym.cursors.StoreInstructions
 sym.regions.FlatMemory sym.regions.ByteMemory core.theory.WriteTrace.
From Machine Require sym.packing.IndexedRegisterWords sym.assembly.IndexedLoad sym.packing.Packed sym.packing.IndexedLoads.
Import ListNotations. Local Open Scope Z_scope.

(* Defined words in the scalar decoder, including the indexed vector loads
   that manipulate the batch's descriptor and pointer rows. *)
Lemma indexed_words i s : well_formed s -> well_formed (IndexedLoads.execute [i] s).
Proof. apply IndexedRegisterWords.execute_words. Qed.

Lemma low8_words s r v : well_formed s -> well_formed (low_byte s r v).
Proof.
 intro W;apply set_wf;[exact W|]. pose proof (proj1 W r) as R.
 pose proof (Z.div_mod (regs s r) 256 ltac:(lia)).
 pose proof (Z.mod_pos_bound (regs s r) 256 ltac:(lia)).
 pose proof (Z.mod_pos_bound v 256 ltac:(lia)).
 assert (Quotient:regs s r / 256<2^56) by
   (apply Z.div_lt_upper_bound;unfold word64 in *;lia).
 unfold word64 in *;lia.
Qed.
Lemma pop_words s r : well_formed s -> well_formed (pop s r).
Proof.
 intros [G [V B]];split;[|split;assumption]. intros j;apply put_words.
 - exact (put_words (regs s) 4 (word(regs s 4%nat+8)) G (mod64_word _)).
 - apply read_word_bound,B.
Qed.

Lemma commit_words s w : well_formed s ->
 (forall k,0<=k<Z.of_nat(size w) -> 0<=payload w k<256) ->
 well_formed (with_words s (regs s) (commit (mem s) w)).
Proof. intros [G [V B]] W;split;[exact G|split;[exact V|apply write_bytes_well_formed;assumption]]. Qed.
Lemma set_vector_words s r vec : well_formed s -> (forall j,(j<8)%nat -> word64(vec j)) ->
 well_formed (CPU (regs s) (fun j=>put (vectors s j) r (vec j)) (flag s) (mem s)).
Proof. intros [G [V B]] W;split;[exact G|split;[intros j k J;apply put_words;auto|exact B]]. Qed.

Lemma qword_wf next s i v : well_formed s -> qword_op next s i=Some v -> well_formed v.
Proof.
 intros W.
 assert (A:forall i,well_formed (vector_dest s (Instructions.destination i) (fun j=>bits (vector_load s j) (vectors s j) i))).
 { intro k;apply set_vector_words;[exact W|intros j J].
   apply bits_words;[intros;apply read_word_bound,W|intros;apply W,J]. }
 assert (K:forall x,well_formed x -> Some x=Some v -> well_formed v) by (intros x H E;injection E as <-;exact H).
 rewrite qword_op_at;qword_forms i;try destruct (_=?0);try discriminate;apply K;
 try match goal with |-well_formed (vector_dest _ (Instructions.destination ?k) _)=>exact (A k) end;
 apply set_vector_words;try exact W;intros j J;
 first [apply mod64_word|apply read_word_bound,W|apply w64_word|
   apply W;pose proof(Z.mod_pos_bound (vectors s j a mod 16) 8 ltac:(lia));lia].
Qed.

Lemma effective_word s b ix d : word64 (effective s b ix d).
Proof. destruct ix as [[]|];apply mod64_word. Qed.

Lemma step_wf origin off n op s c t ws : well_formed s ->
 step origin off n op s c=Some(t,ws) -> well_formed(cpu_state t).
Proof.
 intros W;rewrite step_interpret;forms op;try discriminate;
 try match goal with
 | |-context[option_map _ (qword_op ?a ?b ?i)]=>destruct (qword_op a b i) eqn:QV
 | |-context[option_map _ ?x]=>destruct x as [[]|]
 | |-context[if ?b then _ else _]=>destruct b end;
 cbn [option_map];intro S;try discriminate;injection S as <- <-;cbn [cpu_state];
 first [exact W | exact (qword_wf _ _ _ _ W QV) | apply indexed_words,W | apply low8_words,W |
   apply wf_copy,W | apply pop_words,W | apply push_wf,W |
   apply commit_words;[exact W|intros;first [apply word_byte_bound|apply Z.mod_pos_bound;lia]] |
   apply set_vector_words;[exact W|intros;first [apply W|apply read_word_bound,W|
     destruct (_<?_)%nat;[apply read_word_bound,W|unfold word64;lia]]] |
   apply set_wf;[exact W|first [apply read_word_bound,W|apply mod64_word|apply mod32_word|
     apply effective_word|unfold word64;lia|
     match goal with |-word64 (?x mod 256)=>pose proof (Z.mod_pos_bound x 256 ltac:(lia));unfold word64;lia end]] |
   idtac].
 - apply set_wf;[exact W|]. pose proof(read_le_bound 4 (mem s) (effective s (gn base) (scaled_index gn index) (disp_x1 d)) (proj2(proj2 W))) as H.
   exact (conj (proj1 H) (Z.lt_trans _ 4294967296 (2^64) (proj2 H) ltac:(vm_compute;reflexivity))).
 - apply set_wf;[exact W|]. pose proof (Z.mod_pos_bound (regs s 0%nat) (2^32) ltac:(lia)).
   change (word64 ((regs s 0%nat mod 2^32)/2));unfold word64;split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia.
 - destruct W as [G [V M]];split;[exact G|split;[|exact M]];intros j r J;cbn [vectors].
   match goal with |- context[if ?b then _ else _]=>destruct b end;[unfold word64;lia|apply V,J].
Qed.

Lemma fetched_wf o text s t ws : well_formed(cpu_state s) -> ScalarBytes.fetch o text s=Some(t,ws) ->
 well_formed(cpu_state t).
Proof.
 intros W;unfold ScalarBytes.fetch;destruct (loc s);try discriminate;
   destruct (_<?_);try discriminate;destruct (decode _) as [[n op]|];try discriminate.
 exact (step_wf _ _ _ _ _ _ _ _ W).
Qed.
Lemma mapped_run_wf o len n : forall s t ws,well_formed(cpu_state s) ->
 run n (MappedFetch.fetch o len) s=Some(t,ws) -> well_formed(cpu_state t).
Proof.
 induction n as [|n IH];intros s t ws W R;[injection R as <- <-;exact W|].
 cbn [run] in R;destruct (MappedFetch.fetch _ _ s) as [[u own]|] eqn:F;[|discriminate].
 destruct (run n _ u) as [[v tail]|] eqn:T;[|discriminate].
 injection R as <- _;exact (IH _ _ _ (fetched_wf _ _ _ _ _ W F) T).
Qed.
Lemma segment_wf origin text n p q : well_formed(machine p) -> segment origin text n p=Some q ->
 well_formed(machine q).
Proof.
 intros W;unfold segment;destruct(run _ _ _) as [[s ws]|] eqn:Steps;[|discriminate].
 intro F;injection F as <-;exact (mapped_run_wf _ _ _ (State (Running (ip p-origin)) (machine p) (carry p)) _ _ W Steps).
Qed.

Lemma returning_wf origin size fuel p q : well_formed(machine p) -> returning origin size fuel p=Some q ->
 well_formed(machine q).
Proof.
 intros W;unfold returning;destruct(until_return _ _ _) as [[s ws]|] eqn:R;[|discriminate].
 intro Out;injection Out as <-;destruct(returned_run _ _ _ _ _ _ R) as [n [back [_ [Run _]]]].
 exact(mapped_run_wf _ _ _ (State(Running(ip p-origin)) (machine p) (carry p)) s ws W Run).
Qed.
