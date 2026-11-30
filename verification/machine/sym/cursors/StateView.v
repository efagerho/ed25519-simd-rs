(* Physical call arguments as seen by contracts that use the older CPU
   record. Every field is read from the same core state. *)
From Coq Require Import ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.WordBounds.
From Machine.core Require Bits State.
From Machine.core.theory Require Basics.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related.
From Machine Require sym.regions.RegionABI.
Local Open Scope Z_scope.

Definition cpu (s:State.state) :=
 CPU (RegionABI.regs s) (RegionABI.vectors s) (State.zf s) (State.byte s).

Lemma represents s : related (cpu s) (State.cf s) (State.kmasks s) s.
Proof.
 constructor.
 - intro g;change (State.reg s g=Bits.w64 (RegionABI.regs s (gn g))).
   rewrite RegionABI.reg_at;apply eq_sym,Basics.w64_idem.
 - intros z j _;apply eq_sym,Basics.w64_idem.
 - change (flag_le (State.zf s) (State.zf s));destruct (State.zf s);simpl;auto.
 - destruct (State.cf s);simpl;auto.
 - intros x;unfold cpu,State.byte;cbn [mem];now rewrite Z.mod_mod by discriminate.
 - reflexivity.
Qed.

Lemma words s : well_formed (cpu s).
Proof. repeat split;intros;try apply Basics.w64_range;apply Z.mod_pos_bound;lia. Qed.

Lemma unknown_carry s : related (cpu s) None (State.kmasks s) s.
Proof. destruct (represents s);constructor;auto;exact I. Qed.

Definition embed pc (s:LinkedCalls.cpu) carry bank:=State.State pc
 (fun g=>regs s (gn g)) (fun z j=>vectors s j z) bank (flag s) carry (mem s).
Lemma embedded pc s carry bank : related s carry bank (embed pc s carry bank).
Proof. constructor;try reflexivity;cbn [embed State.cf State.zf];destruct (flag s),carry;simpl;auto. Qed.
