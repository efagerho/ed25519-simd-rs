(* Solana SIMD-0376, stated on the original signature and public-key bytes. *)
From Coq Require Import ZArith Bool List Strings.Byte Lia.
From Curve25519 Require Import Scalar.
From Curve25519.group Require Import Affine PointEncoding PointAdmission.
From Ed25519 Require Import Signature.
Local Open Scope Z_scope.

Definition accepts i :=
 let s := little_endian (s_bytes i) in
 s < L /\ exists A R,
 little_endian (key_bytes i) = compression A /\ multiple 8 A <> identity /\
 little_endian (r_bytes i) = compression R /\ multiple 8 R <> identity /\
 group_equation Zip215 s (challenge i) A R.

Theorem screened_equation i :
 accepts i <-> signature_accepts Zip215 i /\
 admitted (little_endian (key_bytes i)) /\ admitted (little_endian (r_bytes i)).
Proof.
 pose proof (little_endian_32 _ (key_length i)) as KA.
 pose proof (little_endian_32 _ (r_length i)) as RA.
 unfold accepts,signature_accepts;cbv zeta;split.
 - intros [S [A [R [K [AK [E [AR Eq]]]]]]].
   assert (DK : decodes (little_endian (key_bytes i)) A) by (rewrite K;apply decodes_compression).
   assert (DR : decodes (little_endian (r_bytes i)) R) by (rewrite E;apply decodes_compression).
   split;[exact (conj S (ex_intro _ A (conj DK (ex_intro _ R (conj Eq DR)))))|].
   split;[exact (proj2 (admitted_decoded _ _ KA DK) (conj K AK))|
          exact (proj2 (admitted_decoded _ _ RA DR) (conj E AR))].
 - intros [[S [A [DK [R [Eq DR]]]]] [KA' RA']].
   apply (admitted_decoded _ _ KA DK) in KA'. apply (admitted_decoded _ _ RA DR) in RA'.
   destruct KA' as [K AK];destruct RA' as [E AR].
   exact (conj S (ex_intro _ A (ex_intro _ R (conj K (conj AK (conj E (conj AR Eq))))))).
Qed.

(* Preparation redirects an inadmissible descriptor to 64 bytes of FF.
   On every admitted descriptor the hash therefore sees the original bytes. *)
Definition admittedb w :=
 let v := w mod 2^255 in
 (1 <? v) && (v <? Field.prime-1) &&
 negb (v =? order8_y) && negb (v =? Field.prime-order8_y).

Lemma admittedb_spec w : admittedb w=true <-> admitted w.
Proof. unfold admittedb,admitted;rewrite !Bool.andb_true_iff,!Bool.negb_true_iff,
 !Z.eqb_neq,!Z.ltb_lt;tauto. Qed.

Definition sentinel := repeat xff 32.
Definition prepared i :=
 if admittedb (little_endian (key_bytes i)) && admittedb (little_endian (r_bytes i))
 then i else Input (key_bytes i) sentinel sentinel (message i)
   (key_length i) (repeat_length _ _) (repeat_length _ _).

Theorem prepared_accepts i : signature_accepts Zip215 (prepared i) <-> accepts i.
Proof.
 rewrite screened_equation;unfold prepared.
 destruct (admittedb (little_endian (key_bytes i)) &&
           admittedb (little_endian (r_bytes i)))%bool eqn:E.
 - apply Bool.andb_true_iff in E as [A R];apply admittedb_spec in A,R.
   split;[intro H;exact (conj H (conj A R))|intros [H _];exact H].
 - assert (Fail:~(admitted (little_endian (key_bytes i)) /\ admitted (little_endian (r_bytes i)))).
   { rewrite <-!admittedb_spec,<-Bool.andb_true_iff,E;discriminate. }
   split.
   + intros [S _];exfalso;change (little_endian sentinel < L) in S.
     assert (L <= little_endian sentinel) by (vm_compute;discriminate). lia.
   + intros [_ H];contradiction.
Qed.
