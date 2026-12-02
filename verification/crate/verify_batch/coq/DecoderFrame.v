(* The decoder's symbol, its field helper and its 64-byte aligned frame. *)
From Coq Require Import ZArith.
From Ed25519Simd.Decode Require DecoderBytes HelperBytes.
Local Open Scope Z_scope.

Definition code := DecoderBytes.symbol_bytes.
Definition origin := DecoderBytes.address.
Definition helper := HelperBytes.address.
Definition top sp := sp-40-(sp-40) mod 64-640.
Definition slot sp x := sp-40<=x<sp.
Definition at_literal (i:nat) := helper+0xde0+8*Z.of_nat i.
