From Coq Require Import ZArith List Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.WordSemantics sym.regions.WordBounds
 sym.cursors.ScalarWords sym.cursors.MappedFetch sym.regions.ByteMemory sym.regions.MemoryGeometry.
From Machine.sym Require WalkSound.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.Torsion Require Import Program Audit.
Local Open Scope Z_scope.

Definition point p b:=buffer_words (mem(machine p)) (regs(machine p) b).
Definition stack p x:=regs(machine p) 4%nat-1032<=x<regs(machine p) 4%nat.
Definition operand p b x:=regs(machine p) b<=x<regs(machine p) b+1280.
Definition bases b:=b=7%nat \/ b=6%nat.
Definition reads pc (text:list Z) p x:=pc<=x<pc+Z.of_nat(length text) \/ exists b,bases b /\ operand p b x.
Record placement pc text pad p : Prop := Place {
 entry:ip p=pc; aligned:regs(machine p) 4%nat mod 64=WalkSound.entry pad;
 stack_fits:fits64 (regs(machine p) 4%nat-1032) 1040;
 operands_fit:forall b,bases b -> fits64 (regs(machine p) b) 1280;
 image:mapped (mem(machine p)) pc text; separate:forall x,reads pc text p x -> ~stack p x
}.

From Curve25519 Require Import Torsion.
From Machine.core Require State.
From Machine Require sym.masks.MaskCall.
Import List.ListNotations.

(* A caller may resume with the cursor's PC, RSP and mask after an actual
   core execution of the symbol from the state that reached its entry. *)
Theorem core_call pc text pad p bank s :
 torsion_contract text -> (pad<4)%nat -> fits64 pc (Z.of_nat(length text)) ->
 placement pc text pad p -> well_formed(machine p) -> input_bounds (point p 7%nat) (point p 6%nat) ->
 Related.related (machine p) (carry p) bank s -> State.rip s=Bits.w64(ip p) ->
 exists n out mask,WalkSound.Guard.run (WalkSound.permissions s pc [(0,text)] (fun _=>20%nat) 1032)
   (WalkSound.pol s 1032) n s=Some out /\ WalkSound.returned s 1032 out mask /\ 0<=mask<256 /\
   forall j,(j<8)%nat -> lane_result mask j (point_values (point p 7%nat) j) (point_values (point p 6%nat) j).
Proof.
 intros C Pad Fit Pl W Bound R PC.
 assert (Placed:WalkSound.placed s pc [(0,text)] (fun _=>20%nat) pad 1032 0).
 { eapply (MaskCall.placed p bank s W R);try eassumption.
   - rewrite Z.add_0_r;exact (entry _ _ _ _ Pl).
   - exact (aligned _ _ _ _ Pl).
   - destruct (stack_fits _ _ _ _ Pl);lia.
   - intros a bs [Eq|[]];injection Eq as <- <-;rewrite Z.add_0_r.
     split;[exact Fit|split;[exact (image _ _ _ _ Pl)|]].
     intros x X;apply (separate _ _ _ _ Pl x);left;exact X.
   - intros b [->| ->];
       cbv beta;split.
     + exact (proj2 (operands_fit _ _ _ _ Pl 6%nat (or_intror eq_refl))).
     + intros x X;apply (separate _ _ _ _ Pl x);right;exists 6%nat;split;[right;reflexivity|exact X].
     + exact (proj2 (operands_fit _ _ _ _ Pl 7%nat (or_introl eq_refl))).
     + intros x X;apply (separate _ _ _ _ Pl x);right;exists 7%nat;split;[left;reflexivity|exact X]. }
 assert (Same:forall b k,core_rows s b k=point p (Correspond.gn b) k)
   by (intros;apply (MaskCall.buffer _ _ _ W R)).
 assert (B:input_bounds (core_rows s State.RDI) (core_rows s State.RSI)).
 { intros i j I J;unfold cell;rewrite !Same;apply Bound;assumption. }
 destruct (core_return _ C s pc pad Placed B) as [n [out [m [Run [Back [Range Lanes]]]]]].
 exists n,out,m;split;[exact Run|split;[exact Back|split;[exact Range|]]].
 intros j J;specialize (Lanes j J).
 erewrite (point_values_ext (core_rows s State.RDI) (point p 7%nat)),
   (point_values_ext (core_rows s State.RSI) (point p 6%nat)) in Lanes;
   try exact J;try (intros;apply Same);exact Lanes.
Qed.
