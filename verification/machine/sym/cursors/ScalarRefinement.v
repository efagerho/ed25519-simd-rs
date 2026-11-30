From Coq Require Import ZArith List Bool Lia Ring Znumtheory.
From Machine Require Import sym.assembly.Instructions sym.regions.Blocks sym.regions.FlatMemory sym.regions.ByteMemory core.theory.Alignment sym.regions.WordBounds sym.regions.MemoryGeometry.
Import ListNotations.
Open Scope Z_scope.

From Machine Require Export sym.cursors.WordSemantics.
Lemma signed_value_id half n : 0<half -> -half<=n<half -> signed_value half n=n.
Proof.
 intros Positive Bounds;unfold signed_value;destruct(Z_le_dec 0 n).
 - rewrite Z.mod_small by lia;destruct(n<?half)eqn:E;[reflexivity|apply Z.ltb_ge in E;lia].
 - assert(E:n mod (2*half)=n+2*half).
   { symmetry;apply Z.mod_unique with(q:= -1);[left;lia|ring]. }
   rewrite E;destruct(n+2*half<?half)eqn:F;[apply Z.ltb_lt in F;lia|lia].
Qed.

Lemma signed32_id n : signed 32 n=true -> signed_value (2^31) n=n.
Proof. unfold signed;rewrite andb_true_iff,Z.leb_le,Z.ltb_lt;apply signed_value_id;reflexivity. Qed.
Lemma word_idempotent n : word(word n)=word n.
Proof. unfold word;apply Z.mod_mod;lia. Qed.
Lemma word_add n d : word(word n+d)=word(n+d).
Proof. unfold word;apply Z.add_mod_idemp_l;lia. Qed.

Example signed_immediate_boundary : signed_value(2^31)(2^31)= -(2^31).
Proof. reflexivity. Qed.
