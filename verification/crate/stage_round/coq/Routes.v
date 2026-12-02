(* The transposes of the staging routine: after the loads of one operand,
   unpacks and 128-bit shuffles move each loaded word to its row and lane
   and aligned stores write the rows. The block is interpreted on symbolic
   lanes of the state the loads reach. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Policy ByteRanges.
From Machine.core.theory Require Import Symbolic SymbolicPacking.
From Machine.core.theory Require Permissions.
From Machine Require Import sym.regions.MemoryGeometry.
From Ed25519Simd.StageRound Require ObjectBytes.
From Machine.core.theory Require Import SymbolicBlocks.
From Ed25519Simd.StageRound Require Import Audit Lanes.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=ObjectBytes.symbol_bytes.

(* Where a loaded lane comes from: the lane of the output and the column. *)
Definition source k (z j:nat) : option (nat*nat) :=
 if (24 <=? z)%nat then None else if (16 <=? z)%nat then Some (z-16,full_col k+j)%nat
 else match List.find (fun '(r,_)=>(r =? z-z mod 4)%nat) (halves k) with
  | Some (_,col)=>if (z <? 12)%nat then Some (z mod 4 mod 2+4*(z mod 4/2)+(if (4 <=? j)%nat then 2 else 0),col+j mod 4)%nat else None
  | None=>None end.

Definition route_start k : Z := match k with Odd=>465 | Base=>1381 | Even=>2199 end.
Definition route_steps k : nat := match k with Base=>54 | _=>68 end.
Definition route_end k : Z := match k with Odd=>920 | Base=>1743 | Even=>2655 end.
Definition route k := match decode_block (route_steps k) [(0,code)] (route_start k) with Some ops=>ops | None=>[] end.
Definition rdi_base (g:gpr) := if gpr_eqb g RDI then Some 0 else None.
Definition rows k q := ((64*Z.of_nat (first_row k) <=? q) && (q <? 64*Z.of_nat (first_row k+columns k)))%bool.
Definition no_masks (_ _:nat) : option bool := None.
Definition routed k := interpret_aligned rdi_base (rows k) 3520 no_masks (route k) identity [].
Definition stored_from k (M:cells) := forallb (fun col=>forallb (fun l=>
 match find M (8*Z.of_nat (first_row k+col)+Z.of_nat l) with
 | Entry z j=>(j <? 8)%nat && match source k z j with Some (l',col')=>(l' =? l)%nat && (col' =? col)%nat | None=>false end
 | _=>false end) (seq 0 8)) (seq 0 (columns k)).
Definition route_check k := match decode_block (route_steps k) [(0,code)] (route_start k),routed k with
 | Some ops,Some (_,M)=>stored_from k M && (length ops =? route_steps k)%nat && (route_start k+BlockWalk.bytes ops =? route_end k)
 | _,_=>false end.
Lemma route_checks k : route_check k=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma routes_checked k : exists R M,routed k=Some (R,M) /\ stored_from k M=true /\
 decode_block (route_steps k) [(0,code)] (route_start k)=Some (route k) /\ length (route k)=route_steps k /\
 route_start k+BlockWalk.bytes (route k)=route_end k.
Proof.
 pose proof (route_checks k) as C;unfold route_check,route in *.
 destruct (decode_block _ _ _) as [ops|];[|discriminate C].
 destruct (routed k) as [[R M]|];[|discriminate C].
 rewrite !andb_true_iff,Nat.eqb_eq,Z.eqb_eq in C;destruct C as [[S L] E].
 exists R,M;repeat split;assumption.
Qed.

Section Routes.
Variable c:state.
Hypothesis P:placement (rip c) (Z.of_nat(length code)) c.
Local Notation o:=(rip c).
Local Notation perm:=(access c o code).
Definition row_policy k := Policy (GuardFacts.within (reg c RDI+64*Z.of_nat (first_row k)) (64*Z.of_nat (columns k))).

Lemma source_loads k u z j l col : (j<8)%nat -> source k z j=Some (l,col) -> loads c k 8 (lane u) z j=entry_word c k l col.
Proof.
 intros J S;destruct k;do 24 (destruct z as [|z];[do 8 (destruct j as [|j];[cbn in S;try discriminate S;injection S as <- <-;reflexivity|]);lia|]);
  cbn in S;discriminate S.
Qed.

Theorem route_ok k u : loaded u o code -> rip u=w64(o+route_start k) -> reg u RDI=reg c RDI ->
 exists t,G.run perm (row_policy k) (route_steps k) u=Some t /\ rip t=w64(o+route_end k) /\ vector_only u t /\
 forall col l,(col<columns k)%nat -> (l<8)%nat -> exists z j,(j<8)%nat /\ source k z j=Some (l,col) /\
  load 8 t (reg c RDI+8*(8*Z.of_nat (first_row k+col)+Z.of_nat l))=lane u z j.
Proof.
 intros Map PC Rdi.
 destruct (routes_checked k) as (R & M & Run & Stored & Dec & Len & End).
 pose proof (output_range _ _ _ P) as [D0 D1];pose proof (output_aligned _ _ _ P) as Al.
 destruct (code_range _ _ _ P) as [Fit Apart];unfold disjoint in Apart.
 assert (RO:forall j,(j<length code)%nat -> writable (row_policy k) (o+Z.of_nat j)=false).
 { intros j J;cbn [row_policy writable];apply Bool.not_true_iff_false;rewrite GuardFacts.within_spec.
   destruct k;cbn [first_row columns Z.of_nat Pos.of_succ_nat Pos.succ Nat.add] in *;lia. }
 assert (Allowed:forall q,rows k q=true -> writable (row_policy k) (reg c RDI+q)=true).
 { intros q Q;unfold rows in Q;rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Q.
   cbn [row_policy writable];apply GuardFacts.within_spec;rewrite Nat2Z.inj_add in Q;lia. }
 eapply (walk_symbol perm (row_policy k) o code (route_start k) (route_steps k) (route k) _ u Map Fit RO (text c) Dec Len PC).
 refine (interpret_aligned_walk (G.readable perm) (row_policy k) o u (reg c RDI) 3520 rdi_base (rows k) no_masks
   (conj D0 D1) Allowed Al (route k) (route_start k) identity [] R M u _ PC _ _ Run _).
 - split;[intros g b B;unfold rdi_base in B;destruct (gpr_eqb g RDI) eqn:E;[|discriminate B];
     apply gpr_eqb_eq in E;subst g;injection B as <-;rewrite Z.add_0_r;exact Rdi|intros ? ? ? _ B;discriminate B].
 - apply agree_empty;intros z j J K;rewrite (get_identity z j K J);reflexivity.
 - intros t V [_ A] PCt;split;[rewrite PCt,End;reflexivity|split;[exact V|]].
   intros col l Col L.
   unfold stored_from in Stored;rewrite forallb_forall in Stored;specialize (Stored col ltac:(apply in_seq;lia)).
   rewrite forallb_forall in Stored;specialize (Stored l ltac:(apply in_seq;lia)).
   destruct (find M _) as [z j| | |] eqn:F;try discriminate Stored.
   rewrite !andb_true_iff in Stored;destruct Stored as [J S].
   destruct (source k z j) as [[l' col']|] eqn:Src;[|discriminate S].
   rewrite andb_true_iff,!Nat.eqb_eq in S;destruct S as [-> ->].
   exists z,j;split;[apply Nat.ltb_lt,J|split;[exact Src|]].
   rewrite (A _ ltac:(rewrite F;reflexivity)),F;reflexivity.
Qed.
End Routes.
