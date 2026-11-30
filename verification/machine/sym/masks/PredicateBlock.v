From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch sym.regions.ByteMemory.
From Machine Require sym.masks.MaskTransfer sym.masks.MaskedWords.
Import ListNotations. Local Open Scope Z_scope.

(* These instructions only update opmasks. The register/memory source,
   write mask, predicate bit and RIP displacement use MaskedWords' ISA.
   Bits above the architectural destination width are cleared. *)
Definition destination op:=match op with
 | MaskedWords.Compare _ d _ _ _ | MaskedWords.Union d _ _=>Some d | _=>None end.
Definition update origin s (bank:MaskTransfer.bank) d op:=put bank d (fun j=>
 MaskedWords.mask
   (MaskedWords.step j (fun t=>read_word (mem s) (word(origin+t)))
     (MaskedWords.Lane (vectors s j) (fun r=>bank r j) (regs s 0%nat)) op) d).
Fixpoint evaluate origin s (bank:MaskTransfer.bank) ops:=match ops with
 | []=>Some bank | op::rest=>match destination op with None=>None | Some d=>evaluate origin s (update origin s bank d op) rest end end.

Definition execute origin ops p (bank:MaskTransfer.bank):=
 checked_block p (MaskedWords.assemble (ip p-origin) ops)
   (option_map (pair (machine p)) (evaluate origin (machine p) bank ops)).

Lemma mapped_block origin off ops p bank code ks : ip p=origin+off ->
 MaskedWords.assemble off ops=Some code -> mapped (mem(machine p)) (ip p) code ->
 evaluate origin (machine p) bank ops=Some ks ->
 MemoryGeometry.fits64 (ip p) (Z.of_nat(length code)) ->
 execute origin ops p bank=Some(Cursor (word(ip p+Z.of_nat(length code))) (machine p) (carry p) (log p),ks).
Proof. intros PC Enc Map Eval Fit;unfold execute;replace (ip p-origin) with off by lia;rewrite Enc,Eval;now apply checked_mapped. Qed.

Definition operand origin s j v:=match v with MaskedWords.Reg r=>vectors s j r
 | MaskedWords.Rip target=>read_word (mem s) (word(origin+target)) end.
Lemma compare origin s ks pred d gate src rhs j :
 update origin s ks d (MaskedWords.Compare pred d gate src rhs) d j=
 ((j<?8)%nat && ((gate=?0)%nat || ks gate j) &&
   MaskedWords.holds pred (vectors s j src) (operand origin s j rhs))%bool.
Proof.
 unfold update,put;rewrite Nat.eqb_refl;cbn [MaskedWords.step MaskedWords.step_for_bit MaskedWords.zmm MaskedWords.mask MaskedWords.rax].
 unfold Packed.update;rewrite Nat.eqb_refl;destruct(Nat.ltb_spec j 16);[destruct rhs;reflexivity|].
 rewrite (proj2 (Nat.ltb_ge j 8) ltac:(lia));reflexivity.
Qed.
Lemma union origin s ks d a b j :
 update origin s ks d (MaskedWords.Union d a b) d j=((j<?16)%nat && (ks a j || ks b j))%bool.
Proof. unfold update,put;rewrite Nat.eqb_refl;cbn [MaskedWords.step MaskedWords.step_for_bit MaskedWords.mask];unfold Packed.update;now rewrite Nat.eqb_refl. Qed.
Lemma other origin s ks d op r : r<>d -> update origin s ks d op r=ks r.
Proof. intro N;unfold update,put;now rewrite (proj2(Nat.eqb_neq d r) ltac:(lia)). Qed.

Lemma unchanged origin ops p bank q out :
 execute origin ops p bank=Some(q,out) -> machine q=machine p.
Proof.
 unfold execute;destruct (MaskedWords.assemble _ _) as [code|];[|discriminate].
 intro X;apply checked_inv in X as [v [Ev [_ ->]]].
 destruct (evaluate _ _ _ _);[injection Ev as <- <-;reflexivity|discriminate].
Qed.

(* A predicate block is the compare/union subset of MaskedWords. Project
   its scalar, vector and mask results lane by lane, including high mask bits. *)
Module W:=MaskedWords.
Section Projection.
Variables (origin:Z) (s:cpu) (j:nat).
Local Notation step:= (W.step j (fun t=>read_word (mem s) (word(origin+t)))).
Definition projects (k:MaskTransfer.bank) (l:W.lane) :=
 W.zmm l=vectors s j /\ W.rax l=regs s 0%nat /\ forall r,W.mask l r=k r j.

Local Lemma step_projects op k l d :
 destination op=Some d -> projects k l -> projects (update origin s k d op) (step l op).
Proof.
 destruct op as [pred dst gate a rhs|dst a b| | | | |];try discriminate;
 intros [= <-] [V [A K]];unfold projects;cbn [W.step W.step_for_bit W.zmm W.mask W.rax].
 all: split;[exact V|split;[exact A|intro r]].
 all: unfold update,put,Packed.update;destruct (Nat.eqb_spec r dst) as [->|N];
   [rewrite Nat.eqb_refl|rewrite (proj2(Nat.eqb_neq dst r) ltac:(congruence));apply K].
 all: cbn [W.step W.step_for_bit W.zmm W.mask];unfold Packed.update;rewrite Nat.eqb_refl,?V,?K;try destruct rhs;reflexivity.
Qed.

Lemma projection ops : forall k out l,evaluate origin s k ops=Some out -> projects k l ->
 projects out (fold_left step ops l).
Proof.
 induction ops as [|op rest IH];cbn [evaluate fold_left];intros k out l Ev Before.
 - now injection Ev as <-.
 - destruct (destination op) as [d|] eqn:D;[|discriminate].
   eapply IH;[exact Ev|eapply step_projects;eassumption].
Qed.
End Projection.

Lemma lanes origin s k ops out j : evaluate origin s k ops=Some out ->
 projects s j out (W.execute ops origin s (fun l r=>k r l) j).
Proof. intro Ev;eapply projection;[exact Ev|repeat split;reflexivity]. Qed.
