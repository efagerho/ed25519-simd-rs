(* Blocks of qword permutations and vector stores, evaluated on symbolic
   qwords.

   A symbolic qword names a lane of a fixed reference state, a literal, or
   a literal minus a symbolic qword. A symbolic register file and a list of
   stored qword blocks describe a state: every known lane and every known
   stored qword has the value its symbol denotes in the reference state.
   [interpret] computes, for a decoded block of unpacks, 128-bit shuffles,
   register copies, two-table permutes, masked subtractions, 512-bit stores
   and 256-bit extracting stores, the description of the state the block
   reaches, or fails. It computes with [vm_compute], so a long block costs a
   single evaluation.

   [interpret_walk] turns a successful interpretation into the [walk] goal
   of [Symbolic]: every instruction executes, the general registers, the
   opmasks and the flags are kept, and the state reached agrees with the
   computed description. Stores are addressed through general registers
   that the caller places at fixed offsets from a common origin [dst]; each
   store must fall on a qword boundary of that origin and on offsets that
   [allow] admits, which the caller relates to the store policy. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
Import ListNotations. Local Open Scope Z_scope.

Inductive qword := Entry (z j : nat) | Lit (v : Z) | Minus (v : Z) (q : qword) | Unknown.

Fixpoint known q := match q with Unknown => false | Minus _ q => known q | _ => true end.
Fixpoint value (c : state) q := match q with
 | Entry z j => lane c z j | Lit v => v | Minus v q => vpsubq v (value c q) | Unknown => 0 end.
Fixpoint qword_eqb p q := match p, q with
 | Entry z j, Entry y i => Nat.eqb z y && Nat.eqb j i
 | Lit v, Lit w => Z.eqb v w
 | Minus v p, Minus w q => Z.eqb v w && qword_eqb p q
 | Unknown, Unknown => true
 | _, _ => false end.
Lemma qword_eqb_eq p q : qword_eqb p q = true -> p = q.
Proof.
 revert q;induction p as [z j|v|v p IH|];intros [y i|w|w q|];cbn [qword_eqb];try discriminate;auto.
 - rewrite andb_true_iff,!Nat.eqb_eq;intros [-> ->];reflexivity.
 - rewrite Z.eqb_eq;intros ->;reflexivity.
 - rewrite andb_true_iff,Z.eqb_eq;intros [-> E];now rewrite (IH _ E).
Qed.

(* Thirty-two registers of eight lanes, and stored blocks of qwords: a
   block [(x, vs)] holds [vs] at the qword indexes from [x], newest first. *)
Definition file := list (list qword).
Definition cells := list (Z * list qword).
Definition get (R : file) z j := nth j (nth z R []) Unknown.
Definition put (R : file) d (v : list qword) : file :=
 map (fun z => if Nat.eqb z d then v else nth z R []) (seq 0 32).
Fixpoint find (M : cells) x := match M with
 | [] => Unknown
 | (b, vs) :: rest => if (b <=? x) && (x <? b + Z.of_nat (length vs)) then nth (Z.to_nat (x - b)) vs Unknown
                      else find rest x end.
Definition lanes (f : nat -> qword) n := map f (seq 0 n).
Definition identity : file := map (fun z => lanes (Entry z) 8) (seq 0 32).

Lemma nth_map_seq {A} (f : nat -> A) n k d : (k < n)%nat -> nth k (map f (seq 0 n)) d = f k.
Proof.
 intro K;rewrite nth_indep with (d':=f 0%nat) by (rewrite length_map,length_seq;lia).
 rewrite map_nth,seq_nth by lia;reflexivity.
Qed.
Lemma nth_lanes f n j d : (j < n)%nat -> nth j (lanes f n) d = f j.
Proof. apply nth_map_seq. Qed.
Lemma get_put_eq R d v z j :
 get (put R d v) z j = if Nat.ltb z 32 then (if Nat.eqb z d then nth j v Unknown else get R z j) else Unknown.
Proof.
 unfold get,put;destruct (Nat.ltb_spec z 32) as [Z|Z].
 - rewrite nth_map_seq by exact Z;destruct (Nat.eqb z d);reflexivity.
 - rewrite (@nth_overflow _ (map _ (seq 0 32)) z []) by (rewrite length_map,length_seq;lia);destruct j;reflexivity.
Qed.
Lemma get_identity z j : known (get identity z j) = true -> (j < 8)%nat -> get identity z j = Entry z j.
Proof.
 unfold get,identity;destruct (Nat.ltb_spec z 32) as [Z|Z];intros K J.
 - rewrite nth_map_seq in * by exact Z;now rewrite nth_lanes.
 - rewrite (@nth_overflow _ (map _ (seq 0 32)) z []) in K by (rewrite length_map,length_seq;lia);destruct j;discriminate.
Qed.

Section Abstract.
Variables (base : gpr -> option Z) (allow : Z -> bool) (limit : Z) (kb : nat -> nat -> option bool).

Definition lane_of op (old a b : nat -> qword) j : qword :=
 match op with
 | VPUNPCKLQDQ => let '(src, i) := unpack_source false a b j in src i
 | VPUNPCKHQDQ => let '(src, i) := unpack_source true a b j in src i
 | VPERMT2Q => match a j with Lit v => let k := v mod 16 in (if k <? 8 then old else b) (Z.to_nat (k mod 8))
               | _ => Unknown end
 | VPSUBQ => match a j with Lit v => Minus v (b j) | _ => Unknown end
 | _ => Unknown end.

(* A store of [n] bytes at offset [q] from the origin. *)
Definition fits q n := (q mod 8 =? 0) && (0 <=? q) && (q + Z.of_nat n <=? limit) &&
 forallb (fun i => allow (q + Z.of_nat i)) (seq 0 n).

Definition abstract (i : instr) (R : file) (M : cells) : option (file * cells) :=
 match i with
 | VBIN op d k zero a (VReg b) =>
     Some (put R d (lanes (fun j => match (if Nat.eqb k 0 then Some true else kb k j) with
                                    | Some true => lane_of op (get R d) (get R a) (get R b) j
                                    | Some false => if zero then Lit 0 else get R d j
                                    | None => Unknown end) 8), M)
 | VSHUFI64X2 d a b imm =>
     Some (put R d (lanes (fun j => let '(src, i) := shuffle_source a b (Z.to_nat imm) j in get R src i) 8), M)
 | VMOV _ d _ _ (VReg z) => Some (put R d (lanes (get R z) 8), M)
 | VMOVstore false (Mem g None disp) O src =>
     match base g with
     | Some b => let q := b + disp_value 64 disp in
                 if fits q 64 then Some (R, (q / 8, lanes (get R src) 8) :: M) else None
     | None => None end
 | VEXTRACTI64X4 (Mem g None disp) src imm =>
     match base g with
     | Some b => let q := b + disp_value 32 disp in
                 if fits q 32 then Some (R, (q / 8, lanes (fun j => get R src (if imm =? 1 then (4 + j)%nat else j)) 4) :: M)
                 else None
     | None => None end
 | _ => None end.

Fixpoint interpret (code : list instruction) (R : file) (M : cells) : option (file * cells) :=
 match code with
 | [] => Some (R, M)
 | (_, i) :: rest => match abstract i R M with Some (R', M') => interpret rest R' M' | None => None end end.
End Abstract.

(* What a block of these instructions keeps. *)
Definition vector_only s t := (forall g, reg t g = reg s g) /\ (forall k j, kbit t k j = kbit s k j) /\
 zf t = zf s /\ cf t = cf s.
Lemma vector_only_refl s : vector_only s s.
Proof. repeat split;reflexivity. Qed.
Lemma vector_only_trans s u t : vector_only s u -> vector_only u t -> vector_only s t.
Proof. intros (G1 & K1 & Z1 & C1) (G2 & K2 & Z2 & C2);repeat split;congruence. Qed.

(* A lane of a stored register reads back from memory. *)
Lemma load_stored_qword s a n (v : nat -> Z) j : (8 * j + 8 <= n)%nat ->
 load 8 (stored s a n (vbytes v)) (a + 8 * Z.of_nat j) = w64 (v j).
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

Section Sound.
Variables (read : Z -> bool) (pol : policy) (slide : Z) (c : state) (dst limit : Z)
 (base : gpr -> option Z) (allow : Z -> bool) (kb : nat -> nat -> option bool).
Hypotheses (room : 0 <= dst /\ dst + limit <= 2^64)
 (allowed : forall k, allow k = true -> writable pol (dst + k) = true).

Definition fixed s := (forall g b, base g = Some b -> reg s g = dst + b) /\
 (forall k j b, (j < 8)%nat -> kb k j = Some b -> kbit s k j = b).
Definition lanes_agree R s := forall z j, (j < 8)%nat -> known (get R z j) = true -> lane s z j = value c (get R z j).
Definition agree (R : file) (M : cells) s :=
 lanes_agree R s /\ (forall x, known (find M x) = true -> load 8 s (dst + 8 * x) = value c (find M x)).

Lemma fixed_after s t : fixed s -> vector_only s t -> fixed t.
Proof. intros [G K] (G' & K' & _);split;intros;[rewrite G';auto|rewrite K';eauto]. Qed.

Lemma agree_vector R M s d (F : nat -> Z) (v : list qword) next :
 agree R M s -> (forall j, (j < 8)%nat -> known (nth j v Unknown) = true -> w64 (F j) = value c (nth j v Unknown)) ->
 agree (put R d v) M (with_pc (set_vec s d F) next).
Proof.
 intros [L Mem] V;split.
 - intros z j J;rewrite lane_with_pc,lane_set_vec,get_put_eq.
   destruct (Nat.ltb z 32);[|discriminate].
   destruct (Nat.eqb z d);intro K;[apply V|apply L];assumption.
 - intros x K;rewrite load_with_pc,load_set_vec;apply Mem,K.
Qed.

Lemma agree_store R M s q n (F : nat -> Z) (v : list qword) next :
 agree R M s -> 0 <= q -> q mod 8 = 0 -> length v = n ->
 (forall j, (j < n)%nat -> known (nth j v Unknown) = true -> w64 (F j) = value c (nth j v Unknown)) ->
 agree R ((q / 8, v) :: M) (with_pc (stored s (dst + q) (8 * n) (vbytes F)) next).
Proof.
 intros [L Mem] Q A Len V;split;[intros z j J K;rewrite lane_with_pc,lane_stored;apply L;assumption|].
 intros x;cbn [find];rewrite Len.
 assert (E:q=8*(q/8)) by (pose proof (Z.div_mod q 8);lia).
 destruct ((q / 8 <=? x) && (x <? q / 8 + Z.of_nat n)) eqn:In.
 - apply andb_true_iff in In as [Lo Hi];apply Z.leb_le in Lo;apply Z.ltb_lt in Hi;intro K.
   rewrite load_with_pc.
   replace (dst + 8 * x) with (dst + q + 8 * Z.of_nat (Z.to_nat (x - q / 8))) by lia.
   rewrite load_stored_qword by lia;apply V;[lia|exact K].
 - apply andb_false_iff in In;intro K;rewrite load_with_pc,load_stored_out;[apply Mem,K|].
   destruct In as [Lo|Hi];[apply Z.leb_gt in Lo|apply Z.ltb_ge in Hi];lia.
Qed.

Lemma fits_spec q n : fits allow limit q n = true ->
 q mod 8 = 0 /\ 0 <= q /\ q + Z.of_nat n <= limit /\ permitted pol (dst + q) n = true.
Proof.
 unfold fits;rewrite !andb_true_iff,Z.eqb_eq,Z.leb_le,Z.leb_le;intros [[[M L] H] A].
 split;[exact M|split;[exact L|split;[exact H|]]].
 unfold permitted;apply forallb_forall;intros i I;rewrite forallb_forall in A.
 rewrite <-Z.add_assoc;apply allowed,A,I.
Qed.

Lemma vbin_sound R s op d a b j : (j < 8)%nat -> lanes_agree R s ->
 known (lane_of op (get R d) (get R a) (get R b) j) = true ->
 w64 (vbin_lane op (lane s d) (lane s a) (lane s b) j) = value c (lane_of op (get R d) (get R a) (get R b) j).
Proof.
 intros J L;destruct op;cbn [lane_of vbin_lane];try discriminate.
 - destruct (get R a j) as [| v | |] eqn:A;try discriminate;cbn [known value];intro K.
   rewrite (L a j J) by (rewrite A;reflexivity);rewrite A,(L b j J K);apply w64_idem.
 - unfold unpack_source;assert (H:(2*(j/2)+0<8)%nat) by (pose proof (Nat.div_mod j 2 ltac:(lia));
     pose proof (Nat.mod_upper_bound j 2 ltac:(lia));lia).
   destruct (Nat.even j);intro K;rewrite w64_lane;apply L;assumption.
 - unfold unpack_source;assert (H:(2*(j/2)+1<8)%nat) by (pose proof (Nat.div_mod j 2 ltac:(lia));
     pose proof (Nat.mod_upper_bound j 2 ltac:(lia));lia).
   destruct (Nat.even j);intro K;rewrite w64_lane;apply L;assumption.
 - destruct (get R a j) as [| v | |] eqn:A;try discriminate;cbn [known value].
   rewrite (L a j J) by (rewrite A;reflexivity);rewrite A;cbn [value].
   assert (H:(Z.to_nat (v mod 16 mod 8)<8)%nat) by (pose proof (Z.mod_pos_bound (v mod 16) 8 ltac:(lia));lia).
   destruct (v mod 16 <? 8);intro K;rewrite w64_lane;apply L;assumption.
Qed.

Lemma shuffle_sound R s a b imm j : (j < 8)%nat -> lanes_agree R s ->
 known (let '(src, i) := shuffle_source a b imm j in get R src i) = true ->
 w64 (let '(src, i) := shuffle_source a b imm j in lane s src i) =
 value c (let '(src, i) := shuffle_source a b imm j in get R src i).
Proof.
 intros J L;unfold shuffle_source.
 assert (H:(2*(imm/4^(j/2) mod 4)+j mod 2<8)%nat) by (pose proof (Nat.mod_upper_bound (imm/4^(j/2)) 4 ltac:(lia));
   pose proof (Nat.mod_upper_bound j 2 ltac:(lia));lia).
 destruct (j/2 <? 2)%nat;intro K;rewrite w64_lane;apply L;assumption.
Qed.

Lemma ea_fixed s g b disp n next : fixed s -> base g = Some b ->
 0 <= b + disp_value n disp -> b + disp_value n disp < limit ->
 ea s n next (Mem g None disp) = dst + (b + disp_value n disp).
Proof.
 intros [G _] B L H;cbn [ea];rewrite (G g b B),w64_small by lia;ring.
Qed.

Lemma abstract_step i R M R' M' s next : fixed s -> agree R M s ->
 abstract base allow limit kb i R M = Some (R', M') ->
 spans read (G.operand_reads s i next) /\
 exists t, exec pol i next s = Some t /\ rip t = w64 next /\ vector_only s t /\ agree R' M' t.
Proof.
 intros F A Step;pose proof F as [G K];pose proof A as [L Mem].
 destruct i;cbn [abstract] in Step;try discriminate Step.
 - destruct b as [b| |];try discriminate Step;injection Step as <- <-.
   split;[exact I|eexists;split;[reflexivity|split;[reflexivity|split;[repeat split;intros;reflexivity|]]]].
   apply agree_vector;[exact A|intros j J;rewrite nth_lanes by exact J].
   unfold masked,enabled,selected;cbn [vsrc_value];destruct (Nat.eqb k 0);cbn [orb].
   + exact (vbin_sound R s op _ a b j J L).
   + destruct (kb k j) as [[|]|] eqn:B;try discriminate;rewrite (K k j _ J B).
     * exact (vbin_sound R s op _ a b j J L).
     * destruct zero;[reflexivity|intro Kn;rewrite w64_lane;apply L;assumption].
 - injection Step as <- <-.
   split;[exact I|eexists;split;[reflexivity|split;[reflexivity|split;[repeat split;intros;reflexivity|]]]].
   apply agree_vector;[exact A|intros j J Kn;rewrite nth_lanes in * by exact J].
   exact (shuffle_sound R s a b (Z.to_nat imm) j J L Kn).
 - destruct a as [g [ix|] disp|rel];try discriminate Step.
   destruct (base g) as [b|] eqn:B;[|discriminate Step].
   destruct (fits allow limit (b + disp_value 32 disp) 32) eqn:Fit;[|discriminate Step].
   injection Step as <- <-;apply fits_spec in Fit as (Q8 & Q0 & QH & P).
   split;[exact I|].
   exists (with_pc (stored s (dst + (b + disp_value 32 disp)) (8 * 4)
     (vbytes (fun j => lane s src (if imm =? 1 then (4 + j)%nat else j)))) next).
   split;[|split;[reflexivity|split;[repeat split;intros;reflexivity|]]].
   + change (option_map (fun t => with_pc t next)
       (store pol s (ea s 32 next (Instr.Mem g None disp)) 32
         (vbytes (fun j => lane s src (if imm =? 1 then (4 + j)%nat else j)))) = Some
       (with_pc (stored s (dst + (b + disp_value 32 disp)) 32
         (vbytes (fun j => lane s src (if imm =? 1 then (4 + j)%nat else j)))) next)).
     rewrite (ea_fixed s g b disp 32 next F B) by lia;rewrite store_stored by exact P;reflexivity.
   + apply agree_store;[exact A|lia|exact Q8|reflexivity|intros j J Kn;rewrite nth_lanes in * by exact J].
     rewrite w64_lane;apply L;[destruct (imm =? 1);lia|exact Kn].
 - destruct src as [z| |];try discriminate Step;injection Step as <- <-.
   split;[exact I|eexists;split;[reflexivity|split;[reflexivity|split;[repeat split;intros;reflexivity|]]]].
   apply agree_vector;[exact A|intros j J Kn;rewrite nth_lanes in * by exact J].
   rewrite w64_lane;apply L;assumption.
 - destruct aligned;[discriminate Step|].
   destruct a as [g [ix|] disp|rel];try discriminate Step;destruct k;try discriminate Step.
   destruct (base g) as [b|] eqn:B;[|discriminate Step].
   destruct (fits allow limit (b + disp_value 64 disp) 64) eqn:Fit;[|discriminate Step].
   injection Step as <- <-;apply fits_spec in Fit as (Q8 & Q0 & QH & P).
   split;[exact I|].
   exists (with_pc (stored s (dst + (b + disp_value 64 disp)) (8 * 8) (vbytes (lane s src))) next).
   split;[|split;[reflexivity|split;[repeat split;intros;reflexivity|]]].
   + change (option_map (fun t => with_pc t next)
       (store pol s (ea s 64 next (Instr.Mem g None disp)) 64 (vbytes (lane s src))) = Some
       (with_pc (stored s (dst + (b + disp_value 64 disp)) 64 (vbytes (lane s src))) next)).
     rewrite (ea_fixed s g b disp 64 next F B) by lia;rewrite store_stored by exact P;reflexivity.
   + apply agree_store;[exact A|lia|exact Q8|reflexivity|intros j J Kn;rewrite nth_lanes in * by exact J].
     rewrite w64_lane;apply L;assumption.
Qed.

Theorem interpret_walk : forall code off R M R' M' s post,
 rip s = w64 (slide + off) -> fixed s -> agree R M s ->
 interpret base allow limit kb code R M = Some (R', M') ->
 (forall t, vector_only s t -> agree R' M' t -> rip t = w64 (slide + (off + bytes code)) -> post t) ->
 walk read pol slide off code post s.
Proof.
 induction code as [|[n i] rest IH];intros off R M R' M' s post PC F A Run Post.
 - injection Run as <- <-;apply Post;[apply vector_only_refl|exact A|rewrite PC;f_equal;cbn;ring].
 - cbn [interpret] in Run;destruct (abstract base allow limit kb i R M) as [[R1 M1]|] eqn:S;[|discriminate].
   destruct (abstract_step i R M R1 M1 s (slide+(off+Z.of_nat n)) F A S) as [Reads (t & E & PCt & V & At)].
   cbn [walk];split;[exact Reads|rewrite E;cbn [after]].
   apply (IH (off+Z.of_nat n) R1 M1 R' M' t post PCt (fixed_after _ _ F V) At Run).
   intros u Vu Au PCu;apply Post;[exact (vector_only_trans _ _ _ V Vu)|exact Au|].
   rewrite PCu;f_equal;unfold bytes;cbn [fold_right fst];ring.
Qed.

Lemma agree_empty R s : lanes_agree R s -> agree R [] s.
Proof. intro L;split;[exact L|intros x K;discriminate K]. Qed.

(* A step that changes only the instruction pointer and the flags. *)
Definition flags_only s t := (forall g, reg t g = reg s g) /\ (forall z j, lane t z j = lane s z j) /\
 (forall k j, kbit t k j = kbit s k j) /\ (forall x, byte t x = byte s x).
Lemma agree_flags_only R M s t : agree R M s -> flags_only s t -> agree R M t.
Proof.
 intros [L Mem] (_ & V & _ & B);split;[intros z j J K;rewrite V;auto|].
 intros x K;rewrite <-(Mem x K);apply load_ext;intros;apply B.
Qed.
Lemma fixed_flags_only s t : fixed s -> flags_only s t -> fixed t.
Proof. intros [G K] (G' & _ & K' & _);split;intros;[rewrite G';auto|rewrite K';eauto]. Qed.
End Sound.

(* One decoded block of a symbol, interpreted. *)
Corollary interpret_run perm pol origin bs off n code c dst limit base allow kb R M R' M' s :
 loaded s origin bs -> 0 <= origin /\ origin + Z.of_nat (length bs) <= 2^64 ->
 (forall j, (j < length bs)%nat -> writable pol (origin + Z.of_nat j) = false) ->
 (forall j, (j < length bs)%nat -> G.executable perm (origin + Z.of_nat j) = true) ->
 decode_block n [(0, bs)] off = Some code -> length code = n ->
 0 <= dst /\ dst + limit <= 2^64 -> (forall k, allow k = true -> writable pol (dst + k) = true) ->
 rip s = w64 (origin + off) -> fixed dst base kb s -> agree c dst R M s ->
 interpret base allow limit kb code R M = Some (R', M') ->
 exists t, G.run perm pol n s = Some t /\ rip t = w64 (origin + (off + bytes code)) /\ vector_only s t /\
   agree c dst R' M' t.
Proof.
 intros Map Fit RO X D N Room Allowed PC F A Run.
 apply (walk_symbol perm pol origin bs off n code _ s Map Fit RO X D N PC).
 apply (interpret_walk _ pol origin c dst limit base allow kb Room Allowed code off R M R' M' s _ PC F A Run).
 intros t V At PCt;exact (conj PCt (conj V At)).
Qed.
