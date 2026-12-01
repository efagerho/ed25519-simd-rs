(* Decode the final descriptor words into signature inputs. Only the
   nonaliasing of Rust's borrowed slices and mutable buffers is required. *)
From Coq Require Import ZArith List Bool Strings.Byte Lia.
From Ed25519 Require Simd0376.
From Machine.core Require Import State Bits.
From Machine.core.theory Require Import Basics Program Images.
From Machine.core.theory Require Permissions Policy.
From Ed25519Simd.VerifyBatch Require Import Policy AdmissionLoop.
From Ed25519Simd.VerifyBatch Require AdmissionCall AdmissionHandoff AdmissionImage StrictBytes.
Import ListNotations. Local Open Scope Z_scope.

Section Rows.
Variables (bias:Z) (s t:state).
Let w:=AdmissionHandoff.policy s.
Let num:=Z.to_nat(total s).
Hypotheses (Words:descriptor_words bias s num t)
 (Agrees:forall x,writable w x=false -> byte t x=byte s x).
Definition source i:=read_input (byte s) (start s) i.
Definition borrowed i x:=(point s i false<=x<point s i false+32) \/
 (point s i true<=x<point s i true+64) \/
 (word_at s s i 16<=x<word_at s s i 16+word_at s s i 24).
Hypothesis payload:forall i,(i<num)%nat -> forall x,borrowed i x -> writable w x=false.
Hypothesis Im:loaded t (base bias) StrictBytes.symbol_bytes.

Lemma field i f : (i<num)%nat -> In f fields ->
 descriptor (byte t) (start s) i f=if (f=?8) && negb(accepted s i) then sentinel bias else descriptor (byte s) (start s) i f.
Proof.
 intros I F;specialize (Words i f ltac:(unfold num in I;lia) F).
 rewrite (proj2 (Nat.ltb_lt _ _) I) in Words;exact Words.
Qed.

Local Lemma ff off : 0<=off -> off+32<=64 ->
 octets (byte t) (sentinel bias+off) 32=Simd0376.sentinel.
Proof.
 intros L H;unfold octets;change Simd0376.sentinel with (map (fun _:nat=>xff) (seq 0 32)).
 apply map_ext_in;intros i I;apply in_seq in I.
 specialize (Im (Z.to_nat(73+off)+i)%nat ltac:(change (Z.to_nat(73+off)+i<137)%nat;lia)).
 replace (sentinel bias+off+Z.of_nat i) with (base bias+Z.of_nat (Z.to_nat (73+off)+i)) by (unfold sentinel;lia).
 rewrite Im. replace StrictBytes.symbol_bytes with (firstn 73 StrictBytes.symbol_bytes++repeat 255 64) by (vm_compute;reflexivity).
 rewrite app_nth2 by (change (73<=Z.to_nat(73+off)+i)%nat;lia).
 rewrite nth_repeat_lt by (change (Z.to_nat (73+off)+i-73<64)%nat;lia);reflexivity.
Qed.

Theorem prepared i : (i<num)%nat -> read_input (byte t) (start s) i=Simd0376.prepared (source i).
Proof.
 intro I;assert (F:forall f,In f fields -> descriptor (byte t) (start s) i f=
   if (f=?8) && negb(accepted s i) then sentinel bias else descriptor (byte s) (start s) i f) by (intros;apply field;assumption).
 assert (Keep:forall a k,(forall j,0<=j<Z.of_nat k -> borrowed i (a+j)) -> octets (byte t) a k=octets (byte s) a k).
 { intros a k B;apply octets_ext;intros j J;apply Agrees,payload with (i:=i);auto. }
 assert (Key:octets (byte t) (point s i false) 32=octets (byte s) (point s i false) 32)
   by (apply Keep;intros;left;lia).
 assert (R:octets (byte t) (point s i true) 32=octets (byte s) (point s i true) 32)
   by (apply Keep;intros;right;left;lia).
 assert (S:octets (byte t) (point s i true+32) 32=octets (byte s) (point s i true+32) 32)
   by (apply Keep;intros;right;left;lia).
 assert (Msg:octets (byte t) (word_at s s i 16) (Z.to_nat (word_at s s i 24))=
   octets (byte s) (word_at s s i 16) (Z.to_nat (word_at s s i 24))).
 { apply Keep;intros j J;right;right;pose proof (Memory.load8_range s (addr s i+24));fold (word_at s s i 24) in H;lia. }
 unfold Simd0376.prepared;fold (accepted s i).
 change (Simd0376.admittedb (little_endian (key_bytes (source i))) &&
         Simd0376.admittedb (little_endian (r_bytes (source i)))) with (accepted s i).
 destruct (accepted s i) eqn:A;apply input_ext;cbn [source read_input key_bytes r_bytes s_bytes message];
   rewrite ?(F 0),?(F 8),?(F 16),?(F 24) by (simpl;tauto);rewrite ?A;cbn [Z.eqb negb andb].
 all: try exact Key;try exact Msg;try exact R;try exact S.
 - rewrite <-(Z.add_0_r (sentinel bias));apply ff;lia.
 - apply ff;lia.
Qed.
End Rows.
