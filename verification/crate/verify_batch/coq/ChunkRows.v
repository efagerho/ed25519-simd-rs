From Machine.core.theory Require Basics.
From Machine.core Require State.
From Coq Require Import Bool List ZArith Lia.
From Machine Require Import sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Ed25519Simd.VerifyBatch Require Import Policy Rows Return.
From Ed25519Simd.VerifyBatch Require IndexStores.
Import ListNotations.
Local Open Scope Z_scope.

Definition base e first:=State.reg e State.RDI+40*Z.of_nat first.
Definition lane first n j:=(first+Nat.min j (n-1))%nat.
Definition active n:=Z.of_nat(Nat.min n 8).
Definition length n:=if (n<?8)%nat then 90%nat else 4%nat.
Definition readable e:=fits64 (State.reg e State.RDI) (40*Z.of_nat(Scatter.count e)) /\
 forall x,State.reg e State.RDI<=x<State.reg e State.RDI+40*Z.of_nat(Scatter.count e) -> ~writable e x.
(* [e] is the batch entry state that the frame, the caller's buffers and the
   descriptor array are stated on. *)
Definition words e first n (t:State.state):=forall j k,(j<8)%nat -> 0<=k<40 ->
 State.byte t (State.reg t State.RBX+40*Z.of_nat j+k)=State.byte e (base e (lane first n j)+k).
Definition allowed e first n := fits64 (base e first) (40*Z.of_nat n) /\
 disjoint (Rows.frame e) 960 (base e first) (40*Z.of_nat n).
Lemma bounds e first n:readable e -> (0<n)%nat -> (first+n<=Scatter.count e)%nat -> allowed e first n.
Proof.
 intros [[L H] Sep] Live N;unfold allowed,base;split;[unfold fits64 in *;lia|unfold disjoint].
 destruct (Z_le_dec (Rows.frame e+960) (State.reg e State.RDI+40*Z.of_nat first));[auto|right].
 destruct (Z_le_dec (State.reg e State.RDI+40*Z.of_nat first+40*Z.of_nat n) (Rows.frame e));[auto|].
 exfalso;set(x:=Z.max (Rows.frame e) (State.reg e State.RDI+40*Z.of_nat first));apply (Sep x ltac:(unfold x;lia));left;unfold x,Rows.frame,sp,span in *;lia.
Qed.

Record selected e first n (s t:State.state):Prop:=Selected {
 stack:State.reg t State.RSP=Rows.frame e /\ State.reg t State.R15=scratch e /\
   State.reg t State.R13=State.reg e State.RSI /\ State.reg t State.R14=output e;
 left:State.reg t State.R12=Z.of_nat(n-8);
 row_area:fits64 (State.reg t State.RBX) 320 /\ IndexStores.allowed_inputs (Rows.frame e) (State.reg t State.RBX);
 count_slot:State.load 8 t (Rows.frame e+928)=active n;
 above:forall x,Rows.frame e+936<=x -> State.byte t x=State.byte s x;
 bytes:words e first n t;
 next_base:(8<=n)%nat -> State.reg t State.RBX=base e first;
 padded_base:(n<8)%nat -> State.reg t State.RBX=Rows.frame e
}.

Lemma selected_word e first n s t : selected e first n s t ->
 forall j off,(j<8)%nat -> 0<=off<=32 ->
 State.load 8 t (State.reg t State.RBX+40*Z.of_nat j+off)=
 State.load 8 e (base e (lane first n j)+off).
Proof.
 intros Selected j off J K;apply Basics.read_le_ext;intros k B.
 rewrite <-(Z.add_assoc (State.reg t State.RBX+40*Z.of_nat j) off k),<-(Z.add_assoc (base e (lane first n j)) off k).
 apply (bytes _ _ _ _ _ Selected j);[exact J|change (0<=k<8) in B;lia].
Qed.
