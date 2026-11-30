(* Relate every indexed operand to one of the caller-owned readable regions. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.MemoryGeometry sym.regions.FlatMemory.
From Machine Require sym.packing.IndexedAccess.
From Ed25519Simd.StageRound Require Import Program Audit Selection.
Import ListNotations. Local Open Scope Z_scope.

Section Sources.
Context {e origin} {code:list Z} (P:placement origin (Z.of_nat(length code)) e).
Local Notation read := (Guard.readable (access e origin code)).
Lemma region addr width base size : In (base,size) (sources e) -> source e base size ->
 within addr (Z.of_nat width) base size -> Guard.span_ok read addr width=true.
Proof.
 intros Member [[Lo Hi] _] [L H];apply (GuardFacts.span_weaken (GuardFacts.within base size)).
 - intros x OK;apply existsb_exists;exists (base,size);auto.
 - apply GuardFacts.span_within;lia.
Qed.

Local Lemma lane_region j r : (j<8)%nat -> In r (lane_sources e j) -> In r (sources e).
Proof. intros J R;apply in_or_app;right;apply in_flat_map;exists j;split;[apply in_seq;lia|exact R]. Qed.

Lemma table k j addr width : (j<8)%nat -> within addr (Z.of_nat width) (selected e k j) (8*Z.of_nat(columns k)) ->
 Guard.span_ok read addr width=true.
Proof.
 intros Lane Inside;eapply region;[|exact (entry_source P k j Lane)|exact Inside].
 apply (lane_region j _ Lane),in_or_app;right;apply in_map_iff;exists k;split;[reflexivity|destruct k;cbv [operands In];tauto].
Qed.

Local Lemma digit_read r j p width : (r=1%nat \/ r=8%nat) -> (j<8)%nat ->
 0<=p -> 1<=Z.of_nat width -> p+Z.of_nat width<=2 ->
 Guard.span_ok read (digit_addr e r j p) width=true.
Proof.
 intros R J Pos Size End;apply (region _ _ (digit_addr e r j 0) 2).
 - apply (lane_region j _ J);destruct R as [->| ->];cbn [lane_sources app In];tauto.
 - pose proof (digit_window P r j 0 2 R J ltac:(lia) ltac:(lia) ltac:(lia)).
   pose proof (digits_range _ _ _ P r R);unfold within,source,fits64,disjoint in *;intuition lia.
 - unfold within,digit_addr;lia.
Qed.

Lemma indexed k st : reads_safe e k st -> IndexedAccess.readable read st (IndexedLoads.summary (load_block k)).
Proof.
 intros Sources expr n Member;destruct (Sources _ _ Member) as [j [J Addr]].
 set (a:=IndexedLoads.eval st expr) in *.
 assert (Widths:forallb (fun p=>existsb (Nat.eqb (snd p)) [1;2;8;32;64]%nat)
   (IndexedLoads.loads (IndexedLoads.summary (load_block k)))=true) by (destruct k;reflexivity).
 apply forallb_forall with (x:=(expr,n)) in Widths;[|exact Member].
 apply existsb_exists in Widths as [w [Legal Equal]];apply Nat.eqb_eq in Equal;cbn in Equal;subst w.
 destruct Legal as [<-|[<-|[<-|[<-|[<-|[]]]]]].
 - destruct Addr as [Key ->];apply digit_read;[auto|exact J|destruct k;cbn;lia|lia|destruct k;cbn;lia].
 - destruct Addr as [-> ->];apply digit_read;auto;lia.
 - destruct Addr as [Key ->]. eapply region with (base:=regs e 6%nat) (size:=64).
   + cbn [sources In app];tauto.
   + apply (pointers_range _ _ _ P).
   + unfold within;lia.
 - exact (table k j a 32 J Addr).
 - exact (table k j a 64 J Addr).
Qed.
End Sources.
