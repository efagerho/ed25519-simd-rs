From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch sym.regions.ByteMemory.
From Machine Require sym.masks.MaskTransfer sym.masks.MaskedWords.
From Machine.core Require Instr.
Import ListNotations. Local Open Scope Z_scope.

(* These instructions only update opmasks. The register/memory source,
   write mask, predicate bit and RIP displacement use MaskedWords' ISA.
   Bits above the architectural destination width are cleared. *)
Definition destination i:=match i with
 | Instr.VPCMPEQQ d _ _ _ | Instr.VPCMPUQ d _ _ _ _ | Instr.KBIN Instr.KOR d _ _=>Some d | _=>None end.
Definition update_at origin s (bank:MaskTransfer.bank) d next i:=put bank d (fun j=>
 MaskedWords.mask
   (MaskedWords.step j (fun t=>read_word (mem s) (word(origin+t))) next
     (MaskedWords.Lane (vectors s j) (fun r=>bank r j) (regs s 0%nat)) i) d).
Fixpoint evaluate_at origin s (bank:MaskTransfer.bank) pc ops:=match ops with
 | []=>Some bank
 | i::rest=>let next:=pc+MaskedWords.size i in
   match destination i with None=>None | Some d=>evaluate_at origin s (update_at origin s bank d next i) next rest end end.

(* The block is linked where the cursor stands. *)
Definition execute origin items p (bank:MaskTransfer.bank):=
 let pc:=ip p-origin in let ops:=MaskedWords.link pc items in
 checked_block p (MaskedWords.assemble ops)
   (option_map (pair (machine p)) (evaluate_at origin (machine p) bank pc ops)).

(* The same evaluation on the items, which do not depend on the address.
   The two results are functions that agree at every register and lane. *)
Definition update origin s (bank:MaskTransfer.bank) d (f:MaskedWords.item):=update_at origin s bank d 0 (f 0).
Fixpoint evaluate origin s (bank:MaskTransfer.bank) items:=match items with
 | []=>Some bank | f::rest=>match destination (f 0) with None=>None | Some d=>evaluate origin s (update origin s bank d f) rest end end.
Local Lemma update_link origin s f d next (linked bank:MaskTransfer.bank) : MaskedWords.source f ->
 destination (f 0)=Some d -> (forall r j,linked r j=bank r j) ->
 forall r j,update_at origin s linked d next (f next) r j=update origin s bank d f r j.
Proof.
 intros F D E r j;unfold update,update_at,put;destruct (d=?r)%nat;[|apply E].
 unfold MaskedWords.step;rewrite (MaskedWords.source_step f _ _ _ _ _ F);unfold MaskedWords.item_step_for_bit.
 destruct F as [[] ? ? ? []| | |[]| | |];try discriminate;injection D as ->;
 cbn [MaskedWords.Compare MaskedWords.cmp_instr MaskedWords.Union MaskedWords.step_for_bit MaskedWords.zmm MaskedWords.mask MaskedWords.rax];
 unfold Packed.update;now rewrite Nat.eqb_refl,!E.
Qed.
Lemma evaluate_link origin s items : Forall MaskedWords.source items -> forall pc linked bank out,
 (forall r j,linked r j=bank r j) -> evaluate origin s bank items=Some out ->
 exists ks,evaluate_at origin s linked pc (MaskedWords.link pc items)=Some ks /\ forall r j,ks r j=out r j.
Proof.
 induction 1 as [|f rest F _ IH];intros pc linked bank out E Ev.
 - injection Ev as <-;exists linked;split;[reflexivity|exact E].
 - set (next:=pc+MaskedWords.size (f 0)).
   cbn [MaskedWords.link evaluate_at];cbn [evaluate] in Ev;fold next;rewrite (MaskedWords.source_size f next F);fold next.
   replace (destination (f next)) with (destination (f 0)) by (destruct F as [[] ? ? ? []| | |[]| | |];reflexivity).
   destruct (destination (f 0)) as [d|] eqn:D;[|discriminate].
   eapply IH;[|exact Ev];intros;apply update_link;assumption.
Qed.

Lemma mapped_block origin off items p bank code out : ip p=origin+off ->
 Forall MaskedWords.source items ->
 MaskedWords.assemble (MaskedWords.link off items)=Some code -> mapped (mem(machine p)) (ip p) code ->
 evaluate origin (machine p) bank items=Some out ->
 MemoryGeometry.fits64 (ip p) (Z.of_nat(length code)) ->
 exists ks,execute origin items p bank=Some(Cursor (word(ip p+Z.of_nat(length code))) (machine p) (carry p) (log p),ks) /\
   forall r j,ks r j=out r j.
Proof.
 intros PC Src Enc Map Eval Fit;unfold execute;replace (ip p-origin) with off by lia.
 destruct (evaluate_link _ _ _ Src off bank bank out ltac:(reflexivity) Eval) as (ks & Linked & Same).
 exists ks;split;[rewrite Enc,Linked;now apply checked_mapped|exact Same].
Qed.

Definition operand origin s j v:=match v with MaskedWords.Reg r=>vectors s j r
 | MaskedWords.Rip target=>read_word (mem s) (word(origin+target)) end.
Lemma compare origin s ks pred d gate src rhs j :
 update origin s ks d (MaskedWords.Compare pred d gate src rhs) d j=
 ((j<?8)%nat && ((gate=?0)%nat || ks gate j) &&
   MaskedWords.holds pred (vectors s j src) (operand origin s j rhs))%bool.
Proof.
 unfold update,update_at,put;rewrite Nat.eqb_refl;destruct pred;
 cbn [MaskedWords.Compare MaskedWords.cmp_instr MaskedWords.step MaskedWords.step_for_bit MaskedWords.zmm MaskedWords.mask MaskedWords.rax];
 unfold Packed.update;rewrite Nat.eqb_refl;(destruct(Nat.ltb_spec j 16);[destruct rhs;reflexivity|]);
 rewrite (proj2 (Nat.ltb_ge j 8) ltac:(lia));reflexivity.
Qed.
Lemma union origin s ks d a b j :
 update origin s ks d (MaskedWords.Union d a b) d j=((j<?16)%nat && (ks a j || ks b j))%bool.
Proof. unfold update,update_at,put;rewrite Nat.eqb_refl;cbn [MaskedWords.Union MaskedWords.step MaskedWords.step_for_bit MaskedWords.mask];unfold Packed.update;now rewrite Nat.eqb_refl. Qed.
Lemma other origin s ks d f r : r<>d -> update origin s ks d f r=ks r.
Proof. intro N;unfold update,update_at,put;now rewrite (proj2(Nat.eqb_neq d r) ltac:(lia)). Qed.

Lemma unchanged origin items p bank q out :
 execute origin items p bank=Some(q,out) -> machine q=machine p.
Proof.
 unfold execute;destruct (MaskedWords.assemble _) as [code|];[|discriminate].
 intro X;apply checked_inv in X as [v [Ev [_ ->]]].
 destruct (evaluate_at _ _ _ _ _);[injection Ev as <- <-;reflexivity|discriminate].
Qed.

(* A predicate block is the compare/union subset of MaskedWords. Project
   its scalar, vector and mask results lane by lane, including high mask bits. *)
Module W:=MaskedWords.
Section Projection.
Variables (origin:Z) (s:cpu) (j:nat).
Local Notation read:= (fun t=>read_word (mem s) (word(origin+t))).
Definition projects (k:MaskTransfer.bank) (l:W.lane) :=
 W.zmm l=vectors s j /\ W.rax l=regs s 0%nat /\ forall r,W.mask l r=k r j.

Local Lemma step_projects next i k l d :
 destination i=Some d -> projects k l -> projects (update_at origin s k d next i) (W.step j read next l i).
Proof.
 intros D [V [A K]];destruct i;try discriminate;[| |destruct op;try discriminate];injection D as ->.
 all: split;[exact V|split;[exact A|intro r]].
 all: unfold update_at,put,W.step;cbn [W.step_for_bit W.zmm W.mask W.rax];unfold Packed.update;
   destruct (Nat.eqb_spec r d) as [->|N];
   [rewrite Nat.eqb_refl,?V,?K;reflexivity|rewrite (proj2(Nat.eqb_neq d r) ltac:(congruence));apply K].
Qed.

Lemma projection ops : forall pc k out l,evaluate_at origin s k pc ops=Some out -> projects k l ->
 projects out (W.run j read pc ops l).
Proof.
 induction ops as [|i rest IH];cbn [evaluate_at];intros pc k out l Ev Before.
 - now injection Ev as <-.
 - destruct (destination i) as [d|] eqn:D;[|discriminate].
   eapply IH;[exact Ev|eapply step_projects;eassumption].
Qed.
End Projection.

Lemma lanes origin s k pc ops out j : evaluate_at origin s k pc ops=Some out ->
 projects s j out (W.execute pc ops origin s (fun l r=>k r l) j).
Proof. intro Ev;eapply projection;[exact Ev|repeat split;reflexivity]. Qed.
