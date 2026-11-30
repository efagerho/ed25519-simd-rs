(* The relation between a state of the byte-level interpreter and a core
   state, and how reads and writes on the two sides correspond. A legacy
   state stores unbounded integers and relies on [well_formed]; the core
   reduces on every read. Writes therefore preserve the relation without
   any range condition, and [well_formed] is used only to read. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds
  sym.cursors.LinkedCalls sym.regions.FlatMemory sym.regions.ByteMemory.
From Machine Require sym.cursors.ScalarBytes.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics.
From Machine Require Import sym.cursors.Correspond.
Import ListNotations.
Local Open Scope Z_scope.

Definition flag_le (l c : option bool) : Prop :=
  match l with Some b => c = Some b | None => True end.

Record related (s : cpu) (carry : option bool) (ks : nat -> nat -> bool) (c : state) : Prop :=
  Related {
    rel_reg : forall g, reg c g = w64 (regs s (gn g));
    rel_vec : forall z j, (j < 8)%nat -> lane c z j = w64 (vectors s j z);
    rel_zf : flag_le (flag s) (zf c);
    rel_cf : flag_le carry (cf c);
    rel_mem : forall a, byte c a = LinkedCalls.mem s a mod 256;
    rel_k : forall k j, kbit c k j = (j <? 64)%nat && ks k j
  }.

Lemma gn_eqb a b : Nat.eqb (gn a) (gn b) = gpr_eqb b a.
Proof. destruct a, b; reflexivity. Qed.

Lemma rd_k s carry ks c k j : related s carry ks c -> (j < 64)%nat -> kbit c k j = ks k j.
Proof.
  intros R J. rewrite (rel_k _ _ _ _ R).
  now replace (j <? 64)%nat with true by (symmetry; apply Nat.ltb_lt; exact J).
Qed.

Section Reads.
Variables (s : cpu) (carry : option bool) (ks : nat -> nat -> bool) (c : state).
Hypotheses (W : well_formed s) (R : related s carry ks c).

Lemma rd_reg g : reg c g = regs s (gn g).
Proof. rewrite (rel_reg _ _ _ _ R). apply w64_small, (proj1 W). Qed.
Lemma rd_vec z j : (j < 8)%nat -> lane c z j = vectors s j z.
Proof. intro J. rewrite (rel_vec _ _ _ _ R) by exact J. apply w64_small, (proj1 (proj2 W)), J. Qed.
Lemma rd_mem a : byte c a = LinkedCalls.mem s a.
Proof. rewrite (rel_mem _ _ _ _ R). apply Z.mod_small, (proj2 (proj2 W)). Qed.
Lemma rd_image a raw : bytes_at (LinkedCalls.mem s) a raw -> bytes_at (byte c) a raw.
Proof. intros Map j J;rewrite rd_mem;apply Map,J. Qed.
Lemma rd_load n : forall a, load n c a = read_le n (LinkedCalls.mem s) a.
Proof. intro a; apply Basics.read_le_ext; intros; apply rd_mem. Qed.
Lemma rd_word a : load 8 c a = read_word (LinkedCalls.mem s) a.
Proof. apply rd_load. Qed.
Lemma rd_ea n next a x : laddr n a = Some x -> ea c n next a = ScalarBytes.effective s x.
Proof.
  destruct a as [b index d|rel]; [|discriminate]. cbn [laddr]. intro H; injection H as <-.
  cbn [ea ScalarBytes.effective]. rewrite rd_reg. destruct index as [[i sc]|]; [rewrite rd_reg|]; reflexivity.
Qed.
Lemma rd_zf b : flag s = Some b -> zf c = Some b.
Proof. intro H. pose proof (rel_zf _ _ _ _ R) as F. now rewrite H in F. Qed.
Lemma rd_cf b : carry = Some b -> cf c = Some b.
Proof. intro H. pose proof (rel_cf _ _ _ _ R) as F. now rewrite H in F. Qed.
End Reads.
Arguments rd_image {s carry ks c} W R {a raw} _.

(* Writes. None of these needs the written value to be in range. *)
Lemma wr_pc s carry ks c v : related s carry ks c -> related s carry ks (with_pc c v).
Proof. intros [A B C D E F]; constructor; assumption. Qed.

Lemma wr_reg s carry ks c g v v' : w64 v = w64 v' ->
  related s carry ks c -> related (set s (gn g) v') carry ks (set_reg c g v).
Proof.
  intros V [A B C D E F]; constructor; try assumption.
  intro x. rewrite reg_set_reg. unfold set, set_regs; cbn [regs]. unfold put.
  rewrite gn_eqb. destruct (gpr_eqb x g); [exact V|apply A].
Qed.

Lemma wr_vec s carry ks c z v v' : (forall j, (j < 8)%nat -> w64 (v j) = w64 (v' j)) ->
  related s carry ks c ->
  related (CPU (regs s) (fun j => put (vectors s j) z (v' j)) (flag s) (LinkedCalls.mem s))
          carry ks (set_vec c z v).
Proof.
  intros V [A B C D E F]; constructor; try assumption.
  intros x j J. rewrite lane_set_vec. cbn [vectors]. unfold put.
  rewrite (Nat.eqb_sym x z). destruct (Nat.eqb z x); [apply V, J|apply B, J].
Qed.

Lemma wr_flags s carry ks c z k z' k' : flag_le z' z -> flag_le k' k ->
  related s carry ks c ->
  related (CPU (regs s) (vectors s) z' (LinkedCalls.mem s)) k' ks (set_flags c z k).
Proof. intros Z K [A B C D E F]; constructor; assumption. Qed.

Lemma wr_mem s carry ks c a n p p' :
  (forall i, 0 <= i < n -> p i mod 256 = p' i mod 256) ->
  related s carry ks c ->
  related (with_words s (regs s) (write_bytes (LinkedCalls.mem s) a n p')) carry ks
          (with_mem c (write_mem (mem c) a n p)).
Proof.
  intros P [A B C D E F]; constructor; try assumption.
  intro x. unfold byte, with_mem, with_words, write_mem, write_bytes; cbn [mem LinkedCalls.mem].
  destruct ((a <=? x) && (x <? a + n)) eqn:In; [|apply E].
  apply andb_true_iff in In as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi. apply P; lia.
Qed.

