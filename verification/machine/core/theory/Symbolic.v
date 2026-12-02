(* Symbolic execution of a decoded block on the core machine.

   A proof states the bytes of a symbol once ([loaded]) and what it knows
   about the canonical reads of the entry state. [symbolic] then decodes the
   block, runs [Step.exec] on every instruction, and returns

     exists t, Access.run perm pol n s = Some t /\ post t

   with the reads of [t] in [post] pushed back to reads of [s]. It leaves the
   facts of [post] that are not immediate, and the operand-read and store
   permissions it could not discharge from the region facts in the context.

   The tactic names the state after each instruction as a local definition:
   the previous state under that instruction's updates, with every value
   already expressed through reads of [s]. Reads of such a state are
   evaluated with the [reads] equations, so a proof script names none of
   them. The interface is described at the end of this file: [symbolic]
   for one block, [symbolic_then] and [symbolic_on] for a block followed by
   more of the run, [run_seq] to insert a run that is already proved and
   [run_call] to insert a callee's contract.

   Limits. A masked vector store stops the tactic, which leaves the [walk]
   goal that starts at that instruction. Under an opmask other than k0 a
   vector result keeps the form [masked s k ...], and the operands of a
   masked load or a gather are left as a [spans] goal over the mask bits. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Instr Decode Step.
From Machine.core.theory Require Import Basics Reads Memory Program Policy Images BlockWalk BlockAccess.
From Machine.core.theory Require Octets.
From Machine.core.theory Require Permissions Alignment.
Import ListNotations. Local Open Scope Z_scope.

(* Each declared operand of an instruction is readable. The list computes
   for a decoded instruction, so the checks appear as separate goals. *)
Fixpoint spans (read : Z -> bool) (ops : list (Z * nat)) : Prop :=
  match ops with
  | [] => True
  | (a, n) :: rest => G.span_ok read a n = true /\ spans read rest
  end.

Lemma spans_spec read ops :
  spans read ops <-> forall a n, In (a, n) ops -> G.span_ok read a n = true.
Proof.
  induction ops as [|[a n] rest IH]; cbn [spans In]; [split; [intros _ ? ? []|auto]|].
  rewrite IH. split.
  - intros [Head Tail] x k [E|Member]; [injection E as <- <-; exact Head|now apply Tail].
  - intro All. split; [apply All; now left|intros x k Member; apply All; now right].
Qed.

Definition after (o : option state) (K : state -> Prop) : Prop :=
  match o with Some u => K u | None => False end.

(* Every instruction of the block executes and its operands are readable;
   the state after the last one satisfies [post]. *)
Fixpoint walk read pol slide off (code : list instruction) (post : state -> Prop) (s : state) : Prop :=
  match code with
  | [] => post s
  | (n, i) :: rest =>
      spans read (G.operand_reads s i (slide + (off + Z.of_nat n))) /\
      after (exec pol i (slide + (off + Z.of_nat n)) s)
            (walk read pol slide (off + Z.of_nat n) rest post)
  end.

Theorem walk_run perm pol slide images budget post :
  readonly slide images pol -> executable (G.executable perm) slide images ->
  forall off code s, images_ok slide images s -> rip s = w64 (slide + off) ->
  decode_block budget images off = Some code ->
  walk (G.readable perm) pol slide off code post s ->
  exists t, G.run perm pol (length code) s = Some t /\ post t.
Proof.
  intros RO Text. induction budget as [|k IH]; intros off code s Im PC D W.
  - injection D as <-. exists s. split; [reflexivity|exact W].
  - cbn [decode_block] in D. destruct (fetch images off) as [[n i]|] eqn:F; [|discriminate].
    assert (Head : forall rest, walk (G.readable perm) pol slide off ((n, i) :: rest) post s ->
      exists u, G.step perm pol s = Some u /\ Step.step pol s = Some u /\
        exec pol i (slide + off + Z.of_nat n) s = Some u /\
        walk (G.readable perm) pol slide (off + Z.of_nat n) rest post u).
    { intros rest [Data Next]. rewrite Z.add_assoc in Data, Next.
      destruct (exec pol i (slide + off + Z.of_nat n) s) as [u|] eqn:E; [|contradiction].
      exists u. rewrite (fetched _ _ _ _ _ _ _ _ Im Text PC F (proj1 (spans_spec _ _) Data)).
      rewrite (fetch_step _ _ _ _ _ _ _ Im PC F). auto. }
    destruct (transfer i) eqn:Branch.
    + injection D as <-. destruct (Head _ W) as (u & One & _ & _ & Rest).
      exists u. cbn [length G.run]. rewrite One. split; [reflexivity|exact Rest].
    + destruct (decode_block k images (off + Z.of_nat n)) as [tail|] eqn:Tail; [|discriminate].
      injection D as <-. destruct (Head _ W) as (u & One & Raw & E & Rest).
      destruct (IH (off + Z.of_nat n) tail u) as (t & Run & P).
      * eapply (images_after _ _ _ 1 s u RO Im). cbn [Step.run]. now rewrite Raw.
      * rewrite Z.add_assoc. exact (fallthrough _ _ _ _ _ Branch E).
      * exact Tail.
      * exact Rest.
      * exists t. cbn [length G.run]. rewrite One. auto.
Qed.

(* One symbol at [origin], entered at offset [off]. *)
Corollary walk_symbol perm pol origin bs off n code post s :
  loaded s origin bs -> 0 <= origin /\ origin + Z.of_nat (length bs) <= 2^64 ->
  (forall j, (j < length bs)%nat -> writable pol (origin + Z.of_nat j) = false) ->
  (forall j, (j < length bs)%nat -> G.executable perm (origin + Z.of_nat j) = true) ->
  decode_block n [(0, bs)] off = Some code -> length code = n ->
  rip s = w64 (origin + off) ->
  walk (G.readable perm) pol origin off code post s ->
  exists t, G.run perm pol n s = Some t /\ post t.
Proof.
  intros Map Fit RO X D <- PC W.
  exact (walk_run perm pol origin [(0, bs)] _ post (one_readonly RO) (one_executable X)
           off code s (one_image _ _ Map Fit) PC D W).
Qed.

(* A block followed by more of the same run. The continuation starts at
   the state the block reaches. It may use the block's run, and that the
   symbol is still loaded. *)
Corollary walk_symbol_then perm pol origin bs off n m code post s :
  loaded s origin bs -> 0 <= origin /\ origin + Z.of_nat (length bs) <= 2^64 ->
  (forall j, (j < length bs)%nat -> writable pol (origin + Z.of_nat j) = false) ->
  (forall j, (j < length bs)%nat -> G.executable perm (origin + Z.of_nat j) = true) ->
  decode_block n [(0, bs)] off = Some code -> length code = n ->
  rip s = w64 (origin + off) ->
  walk (G.readable perm) pol origin off code
    (fun u => G.run perm pol n s = Some u -> loaded u origin bs ->
              exists t, G.run perm pol m u = Some t /\ post t) s ->
  exists t, G.run perm pol (n + m) s = Some t /\ post t.
Proof.
  intros Map Fit RO X D N PC W.
  destruct (walk_symbol _ _ _ _ _ _ _ _ _ Map Fit RO X D N PC W) as (u & First & Rest).
  destruct (Rest First (loaded_after pol n s u origin bs (Permissions.run_erases _ _ _ _ _ First) Map RO))
    as (t & Second & P).
  exists t. split; [exact (Permissions.run_append _ _ _ _ _ _ _ First Second)|exact P].
Qed.

(* The same when the rest of the run has a length only its proof knows,
   as after a call. *)
Corollary walk_symbol_on perm pol origin bs off n code post s :
  loaded s origin bs -> 0 <= origin /\ origin + Z.of_nat (length bs) <= 2^64 ->
  (forall j, (j < length bs)%nat -> writable pol (origin + Z.of_nat j) = false) ->
  (forall j, (j < length bs)%nat -> G.executable perm (origin + Z.of_nat j) = true) ->
  decode_block n [(0, bs)] off = Some code -> length code = n ->
  rip s = w64 (origin + off) ->
  walk (G.readable perm) pol origin off code
    (fun u => G.run perm pol n s = Some u -> loaded u origin bs ->
              exists k t, G.run perm pol k u = Some t /\ post t) s ->
  exists k t, G.run perm pol k s = Some t /\ post t.
Proof.
  intros Map Fit RO X D N PC W.
  destruct (walk_symbol _ _ _ _ _ _ _ _ _ Map Fit RO X D N PC W) as (u & First & Rest).
  destruct (Rest First (loaded_after pol n s u origin bs (Permissions.run_erases _ _ _ _ _ First) Map RO))
    as (k & t & Second & P).
  exists (n + k)%nat, t. split; [exact (Permissions.run_append _ _ _ _ _ _ _ First Second)|exact P].
Qed.

(* A proved run followed by more of the same run. *)
Lemma run_seq perm pol n m s (mid post : state -> Prop) :
  (exists u, G.run perm pol n s = Some u /\ mid u) ->
  (forall u, G.run perm pol n s = Some u -> mid u ->
     exists t, G.run perm pol m u = Some t /\ post t) ->
  exists t, G.run perm pol (n + m) s = Some t /\ post t.
Proof.
  intros (u & First & M) Rest. destruct (Rest u First M) as (t & Second & P).
  exists t. split; [exact (Permissions.run_append _ _ _ _ _ _ _ First Second)|exact P].
Qed.

(* The call rule. The state [s] is the callee's entry, reached by a block
   that ends in CALL. The callee's contract is a run under its own
   permissions and store policy, which the caller's include. The caller
   continues from the state the callee returns with what the contract says
   about it. *)
Lemma run_call perm pol sub subpol s (mid post : state -> Prop) :
  includes pol subpol ->
  (forall x, G.executable sub x = true -> G.executable perm x = true) ->
  (forall x, G.readable sub x = true -> G.readable perm x = true) ->
  (exists n u, G.run sub subpol n s = Some u /\ mid u) ->
  (forall n u, G.run perm pol n s = Some u -> mid u ->
     exists k t, G.run perm pol k u = Some t /\ post t) ->
  exists k t, G.run perm pol k s = Some t /\ post t.
Proof.
  intros Stores Fetch Read (n & u & Callee & M) Rest.
  pose proof (Permissions.run_weaken sub perm subpol pol n Stores Fetch Read s u Callee) as Here.
  destruct (Rest n u Here M) as (k & t & After & P).
  exists (n + k)%nat, t. split; [exact (Permissions.run_append _ _ _ _ _ _ _ Here After)|exact P].
Qed.

(* A block that decodes starts inside its symbol. *)
Lemma decode_block_within n bs off code :
  decode_block (S n) [(0, bs)] off = Some code -> 0 <= off < Z.of_nat (length bs).
Proof.
  cbn [decode_block]. unfold fetch. cbn [find].
  destruct (within off (0, bs)) eqn:In; [|discriminate].
  intros _. unfold within in In. cbn [fst snd] in In.
  apply andb_true_iff in In as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi. lia.
Qed.

Lemma walk_cons read pol slide off n i rest post s off' :
  off' = off + Z.of_nat n ->
  spans read (G.operand_reads s i (slide + off')) ->
  after (exec pol i (slide + off') s) (walk read pol slide off' rest post) ->
  walk read pol slide off ((n, i) :: rest) post s.
Proof. intros ->. split; assumption. Qed.

Lemma after_guard (b : bool) o K : b = false -> after o K -> after (if b then None else o) K.
Proof. now intros ->. Qed.

(* A checked run changes only bytes its store policy allows, so it keeps
   every image the policy excludes. *)
Lemma run_outside perm pol n s t : G.run perm pol n s = Some t ->
  forall x, writable pol x = false -> byte t x = byte s x.
Proof. intro Run. exact (run_confined pol n s t (Permissions.run_erases _ _ _ _ _ Run)). Qed.

Lemma run_loaded perm pol n s t a bs : G.run perm pol n s = Some t -> loaded s a bs ->
  (forall i, (i < length bs)%nat -> writable pol (a + Z.of_nat i) = false) -> loaded t a bs.
Proof. intro Run. exact (loaded_after pol n s t a bs (Permissions.run_erases _ _ _ _ _ Run)). Qed.

(* A permitted store. Keeping it as one update lets a later read name the
   bytes it wrote without exposing the memory field. *)
Definition stored (s : state) (a : Z) (n : nat) (payload : Z -> Z) : state :=
  with_mem s (write_mem (mem s) a (Z.of_nat n) payload).

Lemma store_stored pol s a n p : permitted pol a n = true -> store pol s a n p = Some (stored s a n p).
Proof. unfold store. now intros ->. Qed.

Section Stored.
Variables (s : state) (a : Z) (n : nat) (p : Z -> Z).
Lemma rip_stored : rip (stored s a n p) = rip s. Proof. reflexivity. Qed.
Lemma reg_stored r : reg (stored s a n p) r = reg s r. Proof. reflexivity. Qed.
Lemma lane_stored z j : lane (stored s a n p) z j = lane s z j. Proof. reflexivity. Qed.
Lemma kbit_stored k j : kbit (stored s a n p) k j = kbit s k j. Proof. reflexivity. Qed.
Lemma zf_stored : zf (stored s a n p) = zf s. Proof. reflexivity. Qed.
Lemma cf_stored : cf (stored s a n p) = cf s. Proof. reflexivity. Qed.
Lemma byte_stored_in x : a <= x < a + Z.of_nat n -> byte (stored s a n p) x = p (x - a) mod 256.
Proof. intro In. unfold stored. now rewrite byte_with_mem, write_mem_in. Qed.
Lemma byte_stored_out x : x < a \/ a + Z.of_nat n <= x -> byte (stored s a n p) x = byte s x.
Proof. intro Out. unfold stored. now rewrite byte_with_mem, write_mem_out. Qed.
Lemma load_stored_out k x : x + Z.of_nat k <= a \/ a + Z.of_nat n <= x ->
  load k (stored s a n p) x = load k s x.
Proof. intro Out. apply load_ext. intros i I. apply byte_stored_out. lia. Qed.
End Stored.

Lemma load1_byte s a : load 1 s a = byte s a.
Proof. unfold load. cbn [read_le]. ring. Qed.

Lemma load_stored_same s a v : load 8 (stored s a 8 (byte_of v)) a = w64 v.
Proof.
  apply load8_bytes. intros i I. rewrite byte_stored_in by lia.
  replace (a + Z.of_nat i - a) with (Z.of_nat i) by ring. unfold byte_of. apply Z.mod_mod. lia.
Qed.

(* A state whose every byte reads as after a store. *)
Lemma load_as_stored t s a v : (forall x, byte t x = byte (stored s a 8 (byte_of v)) x) ->
  load 8 t a = w64 v.
Proof. intro B. rewrite <- (load_stored_same s a v). apply load_ext. intros i _. apply B. Qed.
Lemma byte_as_stored t s a n p x : (forall y, byte t y = byte (stored s a n p) y) ->
  x < a \/ a + Z.of_nat n <= x -> byte t x = byte s x.
Proof. intros B Out. rewrite B. now apply byte_stored_out. Qed.

(* Lane [j] of a stored vector. *)
Lemma load_stored_lane s a (v : nat -> Z) j : (j < 8)%nat ->
  load 8 (stored s a 64 (vbytes v)) (a + 8 * Z.of_nat j) = w64 (v j).
Proof.
  intro J. apply load8_bytes. intros i I.
  replace (a + 8 * Z.of_nat j + Z.of_nat i) with (a + (8 * Z.of_nat j + Z.of_nat i)) by ring.
  rewrite byte_stored_in by lia.
  replace (a + (8 * Z.of_nat j + Z.of_nat i) - a) with (8 * Z.of_nat j + Z.of_nat i) by ring.
  unfold vbytes.
  assert (Q : (8 * Z.of_nat j + Z.of_nat i) / 8 = Z.of_nat j)
    by (rewrite Z.mul_comm, Z.div_add_l by lia; rewrite Z.div_small by lia; lia).
  assert (R : (8 * Z.of_nat j + Z.of_nat i) mod 8 = Z.of_nat i)
    by (rewrite Z.mul_comm, Z.add_comm, Z.mod_add by lia; apply Z.mod_small; lia).
  rewrite Q, R, Nat2Z.id. unfold byte_of. apply Z.mod_mod. lia.
Qed.

(* Whole registers and whole memories pass through the updates that do not
   concern them. An instruction that copies a vector or loads one leaves
   such a function in the state. *)
Section Whole.
Variables (s : state) (v : Z) (g : gpr) (z y : nat) (f : nat -> Z) (b : nat -> bool) (k : nat)
          (zo co : option bool) (a : Z) (n : nat) (p : Z -> Z).
Lemma lanes_with_pc : lane (with_pc s v) y = lane s y. Proof. reflexivity. Qed.
Lemma lanes_set_reg : lane (set_reg s g v) y = lane s y. Proof. reflexivity. Qed.
Lemma lanes_set_low_byte : lane (set_low_byte s g v) y = lane s y. Proof. reflexivity. Qed.
Lemma lanes_set_mask : lane (set_mask s k b) y = lane s y. Proof. reflexivity. Qed.
Lemma lanes_set_flags : lane (set_flags s zo co) y = lane s y. Proof. reflexivity. Qed.
Lemma lanes_stored : lane (stored s a n p) y = lane s y. Proof. reflexivity. Qed.
Lemma lanes_set_vec_same : lane (set_vec s z f) z = fun j => w64 (f j).
Proof. unfold lane, set_vec; cbn [vecs]. now rewrite Nat.eqb_refl. Qed.
Lemma lanes_set_vec_other : y <> z -> lane (set_vec s z f) y = lane s y.
Proof. intro N. unfold lane, set_vec; cbn [vecs]. now rewrite (proj2 (Nat.eqb_neq y z) N). Qed.
Lemma vload_with_pc : vload (with_pc s v) = vload s. Proof. reflexivity. Qed.
Lemma vload_set_reg : vload (set_reg s g v) = vload s. Proof. reflexivity. Qed.
Lemma vload_set_low_byte : vload (set_low_byte s g v) = vload s. Proof. reflexivity. Qed.
Lemma vload_set_vec : vload (set_vec s z f) = vload s. Proof. reflexivity. Qed.
Lemma vload_set_mask : vload (set_mask s k b) = vload s. Proof. reflexivity. Qed.
Lemma vload_set_flags : vload (set_flags s zo co) = vload s. Proof. reflexivity. Qed.
(* Opmask zero selects every lane. *)
Lemma masked_all (zero : bool) : masked s 0 zero z f = f. Proof. reflexivity. Qed.
End Whole.

(* A state rebuilt field by field, as VZEROUPPER leaves it, reads its
   registers, opmasks and bytes from the fields it copies. *)
Section Rebuilt.
Variables (s : state) (p : Z) (g : gpr -> Z) (v : nat -> nat -> Z) (km : nat -> nat -> bool) (zo co : option bool)
          (m : Z -> Z).
Lemma rip_rebuilt : rip (State p g v km zo co m) = w64 p. Proof. reflexivity. Qed.
Lemma reg_rebuilt r : reg (State p (gprs s) v km zo co m) r = reg s r. Proof. reflexivity. Qed.
Lemma kbit_rebuilt k j : kbit (State p g v (kmasks s) zo co m) k j = kbit s k j. Proof. reflexivity. Qed.
Lemma byte_rebuilt x : byte (State p g v km zo co (mem s)) x = byte s x. Proof. reflexivity. Qed.
Lemma load_rebuilt n x : load n (State p g v km zo co (mem s)) x = load n s x. Proof. reflexivity. Qed.
End Rebuilt.

(* A value read from a state is already in range. *)
Lemma w64_reg s r : w64 (reg s r) = reg s r. Proof. apply w64_idem. Qed.
Lemma w64_lane s z j : w64 (lane s z j) = lane s z j. Proof. apply w64_idem. Qed.
Lemma w64_rip s : w64 (rip s) = rip s. Proof. apply w64_idem. Qed.
Lemma w64_load8 s a : w64 (load 8 s a) = load 8 s a.
Proof. apply w64_small, load8_range. Qed.
Lemma w64_vload s a j : w64 (vload s a j) = vload s a j.
Proof. apply w64_load8. Qed.
Lemma w64_vpaddq a b : w64 (vpaddq a b) = vpaddq a b. Proof. apply w64_idem. Qed.
Lemma w64_vpsubq a b : w64 (vpsubq a b) = vpsubq a b. Proof. apply w64_idem. Qed.

(* Bytes of a stored payload in terms of the memory the payload was loaded
   from: a qword, and a vector whose first lanes were loaded together. *)
Lemma byte_byte s x : byte s x mod 256 = byte s x.
Proof. unfold byte. apply Z.mod_mod. lia. Qed.
Lemma byte_of_byte v i : byte_of v i mod 256 = byte_of v i.
Proof. unfold byte_of. apply Z.mod_mod. lia. Qed.
Lemma vbytes_byte v i : vbytes v i mod 256 = vbytes v i.
Proof. apply byte_of_byte. Qed.
Lemma byte_of_load8 s a i : 0 <= i < 8 -> byte_of (load 8 s a) i = byte s (a + i).
Proof.
  intro I. replace i with (Z.of_nat (Z.to_nat i)) by lia.
  rewrite <- (Z.add_0_r a) at 1. change 0 with (Z.of_nat 0) at 1.
  rewrite Octets.load_as_pack, Octets.pack_at; [reflexivity| |lia].
  intros. unfold byte. apply Z.mod_pos_bound. lia.
Qed.
Lemma vbytes_loaded s a (v : nat -> Z) width i :
  (forall j, (j < width)%nat -> v j = vload s a j) -> 0 <= i < 8 * Z.of_nat width ->
  vbytes v i = byte s (a + i).
Proof.
  intros Lanes I. unfold vbytes.
  assert (Q : 0 <= i / 8 < Z.of_nat width)
    by (split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia).
  rewrite Lanes by lia. unfold vload. rewrite Z2Nat.id by lia.
  rewrite byte_of_load8 by (apply Z.mod_pos_bound; lia).
  f_equal. pose proof (Z.div_mod i 8 ltac:(lia)). lia.
Qed.
(* The register a VEX.256 load leaves, as [lanes_set_vec_same] reads it. *)
Lemma ymm_bytes s a i : 0 <= i < 32 ->
  vbytes (fun j => w64 (if (j <? 4)%nat then vload s a j else 0)) i = byte s (a + i).
Proof.
  intro I. apply (vbytes_loaded s a _ 4); [|lia]. intros j J.
  rewrite (proj2 (Nat.ltb_lt j 4) J). apply w64_load8.
Qed.

(* Region facts in the form [lia] finishes. *)
Lemma span_range read lo hi a n : (forall x, lo <= x < hi -> read x = true) ->
  0 <= a -> lo <= a -> a + Z.of_nat n <= hi -> hi <= 2^64 -> G.span_ok read a n = true.
Proof.
  intros Region A Lo Hi Top. apply Permissions.span_checked.
  split; [exact A|split; [lia|]]. intros k K. apply Region. lia.
Qed.
Lemma permitted_range pol lo hi a n : (forall x, lo <= x < hi -> writable pol x = true) ->
  lo <= a -> a + Z.of_nat n <= hi -> permitted pol a n = true.
Proof.
  intros Region Lo Hi. unfold permitted. apply forallb_forall. intros i I.
  apply in_seq in I. apply Region. lia.
Qed.

(* CMOV as one update whose value depends on the flag. *)
Lemma exec_cmov pol c w dst src next s :
  exec pol (CMOV c w dst src) next s =
  option_map (fun b : bool =>
    with_pc (set_reg s dst (if b then trunc (width_bits w) (reg s src)
                            else trunc (width_bits w) (reg s dst))) next) (holds c s).
Proof. unfold exec. destruct (holds c s) as [[|]|]; reflexivity. Qed.

(* [symreads] extends [reads] to stores and whole registers; it serves a
   state written with an update the walker below has no case for.
   [sympayload] reads a stored payload back. [symclean] tidies values. *)
Global Hint Rewrite rip_rebuilt reg_rebuilt kbit_rebuilt byte_rebuilt load_rebuilt : symreads.
Global Hint Rewrite rip_stored reg_stored lane_stored kbit_stored zf_stored cf_stored
  load_stored_same lanes_with_pc lanes_set_reg lanes_set_low_byte lanes_set_mask lanes_set_flags
  lanes_stored lanes_set_vec_same vload_with_pc vload_set_reg vload_set_low_byte vload_set_vec
  vload_set_mask vload_set_flags : symreads.
Global Hint Rewrite lanes_set_vec_other using solve [lia | discriminate | congruence] : symreads.
Global Hint Rewrite byte_stored_in byte_stored_out load_stored_out using lia : symreads.
Global Hint Rewrite byte_byte byte_of_byte vbytes_byte : sympayload.
Global Hint Rewrite byte_of_load8 ymm_bytes using lia : sympayload.
Global Hint Rewrite Z.add_0_r Z.mul_1_r Z.lxor_nilpotent Z.land_diag w64_reg w64_lane w64_rip w64_load8
  w64_vload w64_vpaddq w64_vpsubq w64_idem masked_all Alignment.and_rsp_64 : symclean.

(* One spelling for a 64-bit truncation. [trunc 64 x], [x mod 2^64] and
   [w64 x] are convertible, and [rewrite] matches up to conversion, so an
   equation between two of them can select the wrong one and do nothing.
   [change] replaces the exact term. *)
Ltac sym_literal x := lazymatch x with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Ltac sym_fold :=
  cbn [vbin_lane];
  repeat match goal with
  | |- context [trunc 64 ?x] => change (trunc 64 x) with (w64 x)
  | |- context [trunc 32 ?x] => change (trunc 32 x) with (x mod 2 ^ 32)
  | |- context [?x mod 2 ^ 64] => change (x mod 2 ^ 64) with (w64 x)
  | |- context [?x * ?y] =>
      sym_literal x; sym_literal y;
      let v := eval vm_compute in (x * y) in change (x * y) with v
  | |- context [?x mod ?y] =>
      sym_literal x; sym_literal y;
      let v := eval vm_compute in (x mod y) in change (x mod y) with v
  | |- context [?x + ?a + ?b] =>
      sym_literal a; sym_literal b;
      let v := eval vm_compute in (a + b) in
      rewrite <- (Z.add_assoc x a b); change (a + b) with v
  | |- context [?x - ?a - ?b] =>
      sym_literal a; sym_literal b;
      let v := eval vm_compute in (a + b) in
      rewrite <- (Z.sub_add_distr x a b); change (a + b) with v
  end.

(* Reads of the entry state that the context gives a value. *)
Ltac sym_hyps :=
  repeat match goal with
  | H : reg ?s ?r = ?v |- context [reg ?s ?r] =>
      lazymatch v with context [reg s r] => fail | _ => rewrite H end
  | H : zf ?s = _ |- context [zf ?s] => rewrite H
  | H : cf ?s = _ |- context [cf ?s] => rewrite H
  | H : load ?n ?s ?a = ?v |- context [load ?n ?s ?a] =>
      lazymatch v with context [load n s a] => fail | _ => rewrite H end
  end.

(* Linear arithmetic, then with the bounds of the remainders in the goal,
   then with the full division equations. The last can take very long to
   fail when the context bounds several unrelated 64-bit values. *)
Ltac sym_bounds :=
  repeat match goal with
  | |- context [?x mod ?m] =>
      lazymatch goal with
      | _ : 0 <= x mod m < m |- _ => fail
      | _ => pose proof (Z.mod_pos_bound x m ltac:(lia))
      end
  end.
Ltac sym_range := solve [lia | sym_bounds; lia].
Ltac sym_arith := solve [sym_range | Z.to_euclidean_division_equations; lia].

(* Drop a truncation of a value that is in range, innermost first: the
   bounds of an outer value can depend on an inner truncation. The range
   is proved without the division equations, which can take very long to
   fail on a value whose bounds the context does not give. *)
Ltac sym_small :=
  repeat match goal with
  | |- context [w64 ?x] =>
      lazymatch x with context [w64 _] => fail | _ => rewrite (w64_small x) by sym_range end
  | |- context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) by sym_range
  | |- context [?x mod 256] => rewrite (Z.mod_small x 256) by sym_range
  end.

(* Decide a comparison the context determines. Both outcomes are tried
   with linear arithmetic before either is tried with the division
   equations, which can take very long to fail on the false one. *)
Ltac sym_decide_by tac :=
  repeat match goal with
  | |- context [?a =? ?b] =>
      first [rewrite (proj2 (Z.eqb_eq a b)) by tac
            |rewrite (proj2 (Z.eqb_neq a b)) by tac]
  | |- context [?a <? ?b] =>
      first [rewrite (proj2 (Z.ltb_lt a b)) by tac
            |rewrite (proj2 (Z.ltb_ge a b)) by tac]
  | |- context [?a <=? ?b] =>
      first [rewrite (proj2 (Z.leb_le a b)) by tac
            |rewrite (proj2 (Z.leb_gt a b)) by tac]
  end.
Ltac sym_decide := sym_decide_by sym_range; sym_decide_by sym_arith; cbn [negb andb orb].

(* The state after each instruction is a local definition: the previous
   state under that instruction's updates. A read walks down that chain one
   update at a time. An update that does not concern the read is skipped;
   the update that does gives the value. *)
Ltac sym_body x := eval unfold x in x.
Ltac sym_differ := solve [lia | discriminate | congruence].

(* Skip the outermost update of [S] with the equation for its kind, or open
   [S] if it is a name. Every equation is used where its left side is known
   to be the head of the goal: a [rewrite] whose pattern fails there goes on
   to match every subterm up to conversion, and a [change] between a state
   and the state under it compares the two states before it unfolds the
   read. Both are slow on the functions that vector instructions leave.
   A caller that treats one kind of update itself passes any equation in
   that position. *)
Ltac sym_skip S open at_pc at_reg at_low at_vec at_mask at_flags at_stored :=
  lazymatch S with
  | with_pc _ _ => rewrite at_pc
  | set_reg _ _ _ => rewrite at_reg
  | set_low_byte _ _ _ => rewrite at_low
  | set_vec _ _ _ => rewrite at_vec
  | set_mask _ _ _ => rewrite at_mask
  | set_flags _ _ _ => rewrite at_flags
  | set_zf ?s ?zo => rewrite (set_zf_flags s zo)
  | stored _ _ _ _ => rewrite at_stored
  | _ => open
  end.

Ltac sym_walk :=
  lazymatch goal with
  | |- rip ?S = _ =>
      sym_skip S ltac:(idtac; let b := sym_body S in change (rip S) with (rip b))
        rip_with_pc rip_set_reg rip_set_low_byte rip_set_vec rip_set_mask rip_set_flags rip_stored
  | |- reg ?S ?h = _ =>
      lazymatch S with
      | set_reg ?s ?g ?v =>
          first [constr_eq g h; rewrite (reg_set_reg_same s v g)
                |rewrite (reg_set_reg_other s v g h) by sym_differ]
      | set_low_byte ?s ?g ?v =>
          first [constr_eq g h; rewrite (reg_set_low_byte_same s g v)
                |rewrite (reg_set_low_byte_other s g v h) by sym_differ]
      | _ =>
          sym_skip S ltac:(idtac; let b := sym_body S in change (reg S h) with (reg b h))
            reg_with_pc reg_with_pc reg_with_pc reg_set_vec reg_set_mask reg_set_flags reg_stored
      end
  | |- zf ?S = _ =>
      sym_skip S ltac:(idtac; let b := sym_body S in change (zf S) with (zf b))
        zf_with_pc zf_set_reg zf_set_low_byte zf_set_vec zf_set_mask zf_set_flags zf_stored
  | |- cf ?S = _ =>
      sym_skip S ltac:(idtac; let b := sym_body S in change (cf S) with (cf b))
        cf_with_pc cf_set_reg cf_set_low_byte cf_set_vec cf_set_mask cf_set_flags cf_stored
  | |- lane ?S ?y ?j = _ =>
      lazymatch S with
      | set_vec ?s ?z ?f =>
          first [constr_eq y z; rewrite (lane_set_vec_same s z f j)
                |rewrite (lane_set_vec_other s z y f j) by sym_differ]
      | _ =>
          sym_skip S ltac:(idtac; let b := sym_body S in change (lane S y j) with (lane b y j))
            lane_with_pc lane_set_reg lane_set_low_byte lane_with_pc lane_set_mask lane_set_flags
            lane_stored
      end
  | |- lane ?S ?y = _ =>
      lazymatch S with
      | set_vec ?s ?z ?f =>
          first [constr_eq y z; rewrite (lanes_set_vec_same s z f)
                |rewrite (lanes_set_vec_other s z y f) by sym_differ]
      | _ =>
          sym_skip S ltac:(idtac; let b := sym_body S in change (lane S y) with (lane b y))
            lanes_with_pc lanes_set_reg lanes_set_low_byte lanes_with_pc lanes_set_mask
            lanes_set_flags lanes_stored
      end
  | |- kbit ?S ?m ?j = _ =>
      lazymatch S with
      | set_mask ?s ?k ?b =>
          first [constr_eq m k; rewrite (kbit_set_mask_same s b k j)
                |rewrite (kbit_set_mask_other s b k m j) by sym_differ]
      | _ =>
          sym_skip S ltac:(idtac; let b := sym_body S in change (kbit S m j) with (kbit b m j))
            kbit_with_pc kbit_set_reg kbit_set_low_byte kbit_set_vec kbit_with_pc kbit_set_flags
            kbit_stored
      end
  | |- byte ?S ?x = _ =>
      lazymatch S with
      | stored ?s ?a ?n ?p =>
          first [rewrite (byte_stored_in s a n p x) by lia; cbv beta;
                 autorewrite with sympayload
                |rewrite (byte_stored_out s a n p x) by lia]
      | _ =>
          sym_skip S ltac:(idtac; let b := sym_body S in change (byte S x) with (byte b x))
            byte_with_pc byte_set_reg byte_set_low_byte byte_set_vec byte_set_mask byte_set_flags
            byte_with_pc
      end
  | |- load 1 ?S ?x = _ => rewrite (load1_byte S x)
  | |- load ?k ?S ?x = _ =>
      lazymatch S with
      | stored ?s ?a ?n ?p =>
          first [constr_eq x a; rewrite load_stored_same
                |lazymatch x with a + 8 * Z.of_nat ?j =>
                   lazymatch p with vbytes ?v => rewrite (load_stored_lane s a v j) by lia end end
                |rewrite (load_stored_out s a n p k x) by lia]
      | _ =>
          sym_skip S ltac:(idtac; let b := sym_body S in change (load k S x) with (load k b x))
            load_with_pc load_set_reg load_set_low_byte load_set_vec load_set_mask load_set_flags
            load_with_pc
      end
  | |- vload ?S = _ =>
      lazymatch S with
      | stored _ _ _ _ => fail
      | _ =>
          sym_skip S ltac:(idtac; let b := sym_body S in change (vload S) with (vload b))
            vload_with_pc vload_set_reg vload_set_low_byte vload_set_vec vload_set_mask
            vload_set_flags vload_with_pc
      end
  end.

(* A read the walker cannot move and that is not of a variable. *)
Ltac sym_other :=
  lazymatch goal with
  | |- rip ?S = _ => tryif is_var S then fail else idtac
  | |- reg ?S _ = _ => tryif is_var S then fail else idtac
  | |- zf ?S = _ => tryif is_var S then fail else idtac
  | |- cf ?S = _ => tryif is_var S then fail else idtac
  | |- lane ?S _ _ = _ => tryif is_var S then fail else idtac
  | |- lane ?S _ = _ => tryif is_var S then fail else idtac
  | |- kbit ?S _ _ = _ => tryif is_var S then fail else idtac
  | |- byte ?S _ = _ => tryif is_var S then fail else idtac
  | |- load _ ?S _ = _ => tryif is_var S then fail else idtac
  | |- vload ?S = _ => tryif is_var S then fail else idtac
  end;
  progress autorewrite with reads symreads sympayload.

Ltac sym_push :=
  repeat first [sym_walk | sym_other];
  sym_hyps; sym_fold; autorewrite with symclean.
Ltac sym_clean := sym_fold; autorewrite with symclean; sym_small; autorewrite with symclean.

(* Replace one read by its value: through the updates to the entry state,
   then to what the context says. Only the read is rewritten, so the cost
   does not depend on the rest of the goal. *)
Ltac sym_value t :=
  let E := fresh "E" in
  eassert (E : t = _) by (sym_push; reflexivity);
  progress (rewrite E); clear E.

Ltac sym_registers s :=
  repeat match goal with
  | |- context [reg s ?r] => sym_value (reg s r)
  | |- context [zf s] => sym_value (zf s)
  | |- context [cf s] => sym_value (cf s)
  | |- context [rip s] => sym_value (rip s)
  end.

Ltac sym_memory s :=
  repeat match goal with
  | |- context [load ?n s ?a] => sym_value (load n s a)
  | |- context [byte s ?a] => sym_value (byte s a)
  | |- context [vload s] => sym_value (vload s)
  | |- context [lane s ?z] => sym_value (lane s z)
  | |- context [kbit s ?k ?j] => sym_value (kbit s k j)
  end.

(* A state the tactic defined, or one written as updates. *)
Ltac sym_symbolic S := tryif is_var S then (let body := sym_body S in idtac) else idtac.

(* Evaluate the reads of symbolic states in a goal. A proof calls this
   after introducing the variables of a fact about every address or lane. *)
Ltac sym_eval_registers :=
  repeat match goal with
  | |- context [rip ?S] => sym_symbolic S; sym_value (rip S)
  | |- context [reg ?S ?r] => sym_symbolic S; sym_value (reg S r)
  | |- context [zf ?S] => sym_symbolic S; sym_value (zf S)
  | |- context [cf ?S] => sym_symbolic S; sym_value (cf S)
  end.
Ltac sym_eval_memory :=
  repeat match goal with
  | |- context [vload ?S ?a ?j] =>
      sym_symbolic S; change (vload S a j) with (load 8 S (a + 8 * Z.of_nat j))
  | |- context [lane ?S ?z ?j] => sym_symbolic S; sym_value (lane S z j)
  | |- context [kbit ?S ?k ?j] => sym_symbolic S; sym_value (kbit S k j)
  | |- context [byte ?S ?a] => sym_symbolic S; sym_value (byte S a)
  | |- context [load ?n ?S ?a] => sym_symbolic S; sym_value (load n S a)
  end.
(* Registers first: an address must be a plain expression before a read of
   memory at it can pass the stores. A value read from memory can in turn
   be an address, so the two passes repeat. *)
Ltac sym_eval :=
  repeat (progress (sym_eval_registers; sym_hyps; sym_clean; sym_eval_memory; sym_hyps; sym_clean));
  sym_decide.

(* The flags an instruction leaves are kept as it computed them and are
   simplified only by an instruction that reads them. *)
Ltac sym_keep_flags tac :=
  lazymatch goal with
  | |- context [set_flags _ (Some ?z) (Some ?c)] =>
      let zv := fresh "zv" in let cv := fresh "cv" in
      set (zv := z); set (cv := c); tac; subst zv cv
  | |- context [set_zf _ (Some ?z)] =>
      let zv := fresh "zv" in set (zv := z); tac; subst zv
  | _ => tac
  end.

(* Region facts of the forms [span_range] and [permitted_range] take. *)
Ltac sym_side :=
  idtac;
  lazymatch goal with
  | |- G.span_ok ?read ?a ?n = true =>
      match goal with
      | H : forall x, ?lo <= x < ?hi -> read x = true |- _ =>
          solve [apply (span_range read lo hi a n H); lia]
      end
  | |- permitted ?pol ?a ?n = true =>
      match goal with
      | H : forall x, ?lo <= x < ?hi -> writable pol x = true |- _ =>
          solve [apply (permitted_range pol lo hi a n H); lia]
      end
  end.

Ltac sym_cbn :=
  cbn [exec tuple width_bits alu_result writes_result ea disp_value scale_factor holds
       vsrc_value option_map andb orb negb Nat.eqb].

(* The operands of the instruction at the current state. *)
Ltac sym_operands side :=
  lazymatch goal with
  | |- spans ?read (G.operand_reads ?s ?i ?next) =>
      cbn [spans G.operand_reads ea tuple disp_value scale_factor Nat.eqb];
      sym_registers s; sym_clean;
      repeat lazymatch goal with |- _ /\ _ => split | |- True => exact I end;
      try solve [side]
  end.

(* The instruction itself. A store asks for its permission first. The new
   state gets a name; its values are in terms of the entry state. *)
Ltac sym_instruction side :=
  lazymatch goal with
  | |- after (exec ?pol ?i ?next ?s) ?K =>
      let k := fresh "k" in
      set (k := K);
      lazymatch i with CMOV _ _ _ _ => rewrite exec_cmov | _ => idtac end;
      sym_cbn; sym_registers s; cbn [option_map];
      sym_keep_flags ltac:(sym_clean; sym_memory s; sym_clean; sym_decide);
      repeat lazymatch goal with
      | |- context [store ?p ?u ?a ?n ?v] =>
          let Allowed := fresh "Allowed" in
          assert (Allowed : permitted p a n = true);
          [clear k; try solve [side]
          |rewrite (store_stored p u a n v Allowed); clear Allowed; cbn [option_map]]
      | |- after (if ?b then None else ?o) _ =>
          apply (after_guard b o); [clear k; try solve [reflexivity | side]|]
      end;
      lazymatch goal with
      | |- after (Some ?T) _ => let u := fresh "s" in set (u := T); change (k u); subst k
      | |- ?G => fail "the instruction does not reduce to a state:" G
      end
  end.

Ltac sym_step side :=
  lazymatch goal with
  | |- walk ?read ?pol ?slide ?off ?code ?post ?s =>
      let code := eval hnf in code in
      lazymatch code with
      | (?n, ?i) :: ?rest =>
          let off' := eval vm_compute in (off + Z.of_nat n) in
          refine (walk_cons read pol slide off n i rest post s off' eq_refl _ _);
          [sym_operands side|sym_instruction side]
      end
  end.

(* The end of the block: the caller's postcondition on the final state.
   Its conjuncts become goals. Reads without bound variables are evaluated,
   and what [lia] or the context settles is closed. *)
Ltac sym_finish :=
  lazymatch goal with
  | |- walk _ _ _ _ ?code ?post ?t =>
      let code := eval hnf in code in
      lazymatch code with
      | [] =>
          change (post t); cbv beta;
          repeat lazymatch goal with |- _ /\ _ => split end;
          sym_registers t; sym_memory t; sym_clean; sym_decide;
          try solve [reflexivity | assumption | lia | f_equal; lia]
      end
  end.

Ltac sym_run side := repeat (sym_step side); try sym_finish.

(* [symbolic Map Fit RO X Dec]: the goal is

     exists t, Access.run perm pol n s = Some t /\ post t

   with [s] a variable. [Map : loaded s origin bs], [Fit] bounds the symbol
   in the address space, [RO] excludes it from the store policy, [X] makes
   it executable, and [Dec : decode_block n [(0, bs)] off = Some code] names
   the block. For several symbols, apply [walk_run] and then [sym_run].

   The context supplies what is known: equations [reg s r = v] for the entry
   state, bounds [lia] can use, and region facts of the forms
   [forall x, lo <= x < hi -> Access.readable perm x = true] and
   [forall x, lo <= x < hi -> writable pol x = true]. An optional
   [using tac] discharges permissions those facts do not.

   Goals left, in program order: [rip s = w64 (origin + off)] if it is not
   an assumption, each permission that was not discharged, and the
   conjuncts of [post] that are not immediate. The context then defines the
   state after each instruction. A fact under a quantifier still mentions
   the last of them; [sym_eval] evaluates it after [intros]. A comparison
   the context does not decide stays in a value as [if c then _ else _]. *)
Ltac sym_entry := first [eassumption | solve [sym_eval; first [reflexivity | f_equal; lia]] | idtac].
Tactic Notation "symbolic" constr(Map) constr(Fit) constr(RO) constr(X) constr(Dec) "using" tactic3(side) :=
  eapply (walk_symbol _ _ _ _ _ _ _ _ _ Map Fit RO X Dec);
  [reflexivity|sym_entry|sym_run ltac:(idtac; first [sym_side|side])].
Tactic Notation "symbolic" constr(Map) constr(Fit) constr(RO) constr(X) constr(Dec) :=
  symbolic Map Fit RO X Dec using fail.

(* [symbolic_then]: the goal's run has [n + m] steps and the block is its
   first [n]. The goal left for the rest is

     Access.run perm pol n s = Some u -> loaded u origin bs ->
     exists t, Access.run perm pol m u = Some t /\ post t

   where [u] names the state the block reaches. A later block continues from
   [u] with the same tactic, and its reads still evaluate to the entry state. *)
Tactic Notation "symbolic_then" constr(Map) constr(Fit) constr(RO) constr(X) constr(Dec) "using" tactic3(side) :=
  eapply (walk_symbol_then _ _ _ _ _ _ _ _ _ _ Map Fit RO X Dec);
  [reflexivity|sym_entry|sym_run ltac:(idtac; first [sym_side|side])].
Tactic Notation "symbolic_then" constr(Map) constr(Fit) constr(RO) constr(X) constr(Dec) :=
  symbolic_then Map Fit RO X Dec using fail.

(* [symbolic_on]: the goal is [exists k t, Access.run perm pol k s = Some t
   /\ post t], as when a call follows the block. The goal left for the rest
   has the same form at the state the block reaches. *)
Tactic Notation "symbolic_on" constr(Map) constr(Fit) constr(RO) constr(X) constr(Dec) "using" tactic3(side) :=
  eapply (walk_symbol_on _ _ _ _ _ _ _ _ _ Map Fit RO X Dec);
  [reflexivity|sym_entry|sym_run ltac:(idtac; first [sym_side|side])].
Tactic Notation "symbolic_on" constr(Map) constr(Fit) constr(RO) constr(X) constr(Dec) :=
  symbolic_on Map Fit RO X Dec using fail.

(* Without [Dec] the block is computed. [bs] must be a closed list and the
   entry offset is the one the assumption about [rip s] names. *)
Tactic Notation "symbolic" constr(Map) constr(Fit) constr(RO) constr(X) "using" tactic3(side) :=
  eapply (walk_symbol _ _ _ _ _ _ _ _ _ Map Fit RO X); [ | |eassumption| ];
  [vm_compute; reflexivity|reflexivity|sym_run ltac:(idtac; first [sym_side|side])].
Tactic Notation "symbolic" constr(Map) constr(Fit) constr(RO) constr(X) :=
  symbolic Map Fit RO X using fail.
