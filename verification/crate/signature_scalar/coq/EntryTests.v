From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import State.
From Machine.core.theory Require Import ByteRanges.
From Curve25519 Require Import Scalar.
From Ed25519Simd.SignatureScalar Require Import Audit ObjectBytes OrderBytes.
Import ListNotations. Local Open Scope Z_scope.

(* Every 256-bit S can reach the contract. All eight pointer slots alias
   one unaligned scalar, and the writable output is also unaligned. *)
Local Definition ro := 2^32.
Local Definition slide := ro-OrderBytes.address.
Local Definition key := 0x0101010101010101.
Local Definition entry x := State.State 0
 (fun g=>match g with RSP=>0x10008 | RDI=>0x20001 | RSI=>0x30000 | _=>0 end)
 (fun _ _=>0) (fun _ _=>false) None None
 (fun a=>if (ro<=?a)&&(a<?ro+32) then word_byte L (a-ro)
         else if (key<=?a)&&(a<?key+32) then word_byte x (a-key) else 1).
Local Lemma repeated_pointer x j : (j<8)%nat -> ptr (entry x) j=key.
Proof. intro J;do 8 (destruct j as [|j];[reflexivity|]);lia. Qed.

Example admitted_entries x : 0<=x<2^256 ->
 let e:=entry x in mapped e (slide+OrderBytes.address) OrderBytes.symbol_bytes /\
 placement e (slide+ObjectBytes.address) (Z.of_nat(length ObjectBytes.symbol_bytes)) (slide+OrderBytes.address) /\
 forall j,(j<8)%nat -> scalar e j=x.
Proof.
 intros X e;split.
 - intros i I;change (i<32)%nat in I;
     do 32 (destruct i as [|i];[reflexivity|]);lia.
 - split.
   + constructor;[ | | | | intros j J;unfold e;rewrite repeated_pointer by assumption | | ];
       vm_compute;intuition discriminate.
   + intros j J;unfold e,scalar;rewrite repeated_pointer by assumption.
     rewrite (read_le_encoded 32 x).
     * apply Z.mod_small,X.
     * intros k K;change (0<=k<32) in K;change (State.byte (entry x) (key+k)=word_byte x k);unfold State.byte,entry;cbn [State.mem].
       destruct (_ && _)%bool eqn:R.
       -- apply Bool.andb_true_iff in R as [_ H];apply Z.ltb_lt in H;unfold key,ro in H;lia.
       -- rewrite (proj2 (Bool.andb_true_iff _ _)) by
            (split;[apply Z.leb_le|apply Z.ltb_lt];lia).
          replace (key+k-key) with k by ring;apply Z.mod_small,word_byte_bound.
Qed.

(* The end of an unaligned scalar lies immediately before an unreadable
   byte. A shifted 32-byte load would touch it. *)
Example scalar_read_boundary :
 let permitted:=Guard.readable (access (entry 0) (slide+ObjectBytes.address) ObjectBytes.symbol_bytes ro) in
 Guard.span_ok permitted key 32=true /\ Guard.span_ok permitted (key+1) 32=false /\
 Guard.span_ok permitted 0x20001 1=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
