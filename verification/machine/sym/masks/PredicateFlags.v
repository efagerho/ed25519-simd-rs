From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.ScalarBytes sym.cursors.WordSemantics
 sym.masks.MaskTrace sym.masks.MaskTransfer sym.cursors.MappedFetch sym.regions.MemoryGeometry.
Import ListNotations. Local Open Scope Z_scope.

(* KORTESTW k,k reads sixteen bits. ZF means all bits clear and CF
   means all bits set. The instruction leaves the predicate bank intact. *)
Definition tested p v:=Cursor (word(ip p+4)) (with_zf (machine p) (v=?0)) (Some(v=?65535)) (log p).
Definition test k p (ks:bank):=let bs:=MaskTrace.encoding (TestMask k) in
 if (k<?8)%nat then
 if fetches p bs
 then Some(tested p (mask16(ks k))) else None else None.
Lemma mapped_test p ks k : (k<8)%nat -> mapped (mem(machine p)) (ip p) (MaskTrace.encoding (TestMask k)) ->
 fits64 (ip p) (Z.of_nat(length (MaskTrace.encoding (TestMask k)))) ->
 test k p ks=Some(tested p (mask16(ks k))).
Proof. intros K M F;unfold test;rewrite (proj2(Nat.ltb_lt _ _) K),(proj2(fetches_spec _ _) (conj F M));reflexivity. Qed.
