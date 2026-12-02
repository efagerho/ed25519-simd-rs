From Coq Require Import List ZArith Bool Lia.
From ProofArithmetic Require Import Interval.
From Machine Require Import sym.assembly.Instructions sym.regions.WordBounds.
From Curve25519 Require Import Field Radix51 FieldPolynomial.
From Ed25519Simd Require Import FieldSymbolic.
Import ListNotations. Local Open Scope Z_scope.

Definition regvar i := V (2*i).
Definition memvar i := V (2*i+1).
Definition packE (s:nat->expr) i :=
 let d j:=s (i+j)%nat in
 Plus (d 0%nat) (Times (C radix) (Plus (d 1%nat) (Times (C radix)
 (Plus (d 2%nat) (Times (C radix) (Plus (d 3%nat) (Times (C radix) (d 4%nat)))))))).
Definition pack r i := limbs (fun j=>r (i+j)%nat).
Lemma pack_ok env s i : val env (packE s i)=pack (fun j=>val env (s j)) i.
Proof. reflexivity. Qed.
Definition get (r:nat->Z) start := fun i=>(r (start+i)%nat).
Definition env (r m:nat->Z) i := if Nat.eqb (i mod 2) 0 then r (i/2)%nat else m (i/2)%nat.
Lemma env_reg r m i : val (env r m) (regvar i)=r i.
Proof.
 unfold regvar,val,env. replace (2*i)%nat with (i*2)%nat by lia.
 rewrite Nat.Div0.mod_mul,Nat.div_mul by lia;reflexivity.
Qed.
Lemma env_mem r m i : val (env r m) (memvar i)=m i.
Proof.
 unfold memvar,val,env.
 assert (D:((2*i+1)/2=i)%nat) by (symmetry;apply Nat.div_unique with (r:=1%nat);lia).
 assert (M:((2*i+1) mod 2=1)%nat) by (symmetry;apply Nat.mod_unique with (q:=i);lia).
 now rewrite D,M.
Qed.
Lemma pack_env_reg r m start : val (env r m) (packE regvar start)=pack r start.
Proof. change (limbs(fun i=>val (env r m) (regvar (start+i)))=pack r start).
 unfold limbs,pack;rewrite !env_reg;reflexivity. Qed.
Lemma pack_env_mem r m start : val (env r m) (packE memvar start)=pack m start.
Proof. change (limbs(fun i=>val (env r m) (memvar (start+i)))=pack m start).
 unfold limbs,pack;rewrite !env_mem;reflexivity. Qed.

(* Register constants and optional subtraction biases used by both point kernels. *)
Definition input_register bound biased (bias:nat->Z) i :=
 if Nat.eqb i 28 then I (C 19) 19 19 else
 if Nat.eqb i 29 then I (C (radix-1)) (radix-1) (radix-1) else
 if biased && Nat.leb 30 i && Nat.ltb i 32 then I (C (bias (i-30)%nat)) (bias (i-30)%nat) (bias (i-30)%nat)
 else I (regvar i) 0 (bound i).

Lemma input_register_models bound biased bias r m :
 (forall i,0<=r i<=bound i) -> r 28%nat=19 -> r 29%nat=radix-1 ->
 (biased=true -> r 30%nat=bias 0%nat /\ r 31%nat=bias 1%nat) ->
 forall i,models (env r m) (input_register bound biased bias i) (r i).
Proof.
 intros Bounds C19 Mask Bias i;unfold input_register.
 destruct (Nat.eqb_spec i 28) as [->|Other].
 - rewrite C19;split;[reflexivity|cbn;lia].
 - destruct (Nat.eqb_spec i 29) as [->|Other'].
   + rewrite Mask;split;[reflexivity|cbn;lia].
   + destruct (biased && Nat.leb 30 i && Nat.ltb i 32) eqn:B.
     * apply andb_true_iff in B as [B Hi];apply andb_true_iff in B as [On Lo].
       apply Nat.leb_le in Lo;apply Nat.ltb_lt in Hi;destruct (Bias On) as [X Y].
       assert (i=30%nat \/ i=31%nat) as Two by lia;destruct Two as [E|E];subst i;
         [rewrite X|rewrite Y];split;[reflexivity|cbn;lia|reflexivity|cbn;lia].
     * split;[apply env_reg|apply Bounds].
Qed.

Definition bounded_rows (count:nat) (limit:Z) (read:nat->Z) :=
 forall i,(i<count)%nat -> 0<=read i<=limit.
Definition aligned_values (limit:Z) (_:nat) (disp:Z) := I (memvar (Z.to_nat (disp/64))) 0 limit.

Definition aligned_loads code base count :=
 forallb (fun bd => Nat.eqb (fst bd) base && (0<=?snd bd) && (snd bd mod 64 =? 0) &&
   Nat.ltb (Z.to_nat (snd bd/64)) count) (loads_of code).

Lemma aligned_loads_model code base count bound r m load :
 aligned_loads code base count=true ->
 (forall i, (i<count)%nat -> 0<=m i<=bound) ->
 (forall i, (i<count)%nat -> load base (64*Z.of_nat i)=m i) ->
 forall b d, In (b,d) (loads_of code) ->
 models (env r m) (I (memvar (Z.to_nat (d/64))) 0 bound) (load b d).
Proof.
 unfold aligned_loads;intros L R Mem b d Member.
 rewrite forallb_forall in L;specialize (L (b,d) Member);cbn [fst snd] in L.
 repeat rewrite andb_true_iff in L;destruct L as [[[Base D] Align] I].
 apply Nat.eqb_eq in Base;subst b. apply Z.leb_le in D;apply Z.eqb_eq in Align;apply Nat.ltb_lt in I.
 assert (Disp:d=64*Z.of_nat(Z.to_nat(d/64))).
 { rewrite Z2Nat.id by (apply Z.div_pos;lia). pose proof (Z.div_mod d 64 ltac:(lia));lia. }
 unfold models;cbn [term lower upper ProofArithmetic.Interval.I enclosure lower_bound upper_bound];rewrite env_mem.
 pose proof (Mem (Z.to_nat(d/64)) I) as E; rewrite <-Disp in E.
 rewrite E. split;[reflexivity|apply R;exact I].
Qed.

Definition minus a b := Plus a (Times (C (-1)) b).
(* The routine supplies its decoded block, symbolic inputs, valid hints,
   output register groups, limb bounds and target field expressions. *)
Section Check.
Variables (code : list instruction) (initial : nat -> interval)
          (hints : list interval) (loads : nat -> Z -> interval)
          (output_starts : list nat) (bound : nat -> Z) (target : nat -> expr).
Let result := arun hints loads code initial.
Definition check_kernel :=
 forallb legal_instruction code &&
 forallb (fun start=>
  forallb (fun i=> (0<=?lower(result (start+i)%nat)) &&
    (upper(result (start+i)%nat) <=? bound (start+i)%nat)) (seq 0 5) &&
  congruent (packE (fun i=>term (result i)) start) (target start)) output_starts.
Theorem kernel_correct : check_kernel =true ->
 forall env load r, r 29%nat=radix-1 ->
 Forall (valid_hint env) hints ->
 (forall b d, In (b,d) (loads_of code) -> models env (loads b d) (load b d)) ->
 (forall i, models env (initial i) (r i)) ->
 forall start, In start output_starts ->
 (forall i, (i<5)%nat -> 0<=run load code r (start+i)%nat<=bound (start+i)%nat) /\
 represents (pack (run load code r) start) (val env (target start)).
Proof.
 unfold check_kernel;rewrite andb_true_iff;intros [Legal Check] env load r Mask H M R start S.
 pose proof (run_ok env hints loads load code initial r H M Mask R Legal) as Run.
 change (forall i, models env (result i) (run load code r i)) in Run.
 rewrite forallb_forall in Check;specialize (Check start S).
 apply andb_true_iff in Check as [Bounds Congruence];split.
 - intros i I;rewrite forallb_forall in Bounds;specialize (Bounds i ltac:(apply in_seq;lia)).
   apply andb_true_iff in Bounds as [L U];apply Z.leb_le in L;apply Z.leb_le in U.
   destruct (Run (start+i)%nat) as [_ B];lia.
 - apply (congruent_ok env) in Congruence;rewrite pack_ok in Congruence.
   unfold pack,limbs in *;repeat setoid_rewrite (fun i=>proj1 (Run i)) in Congruence.
   exact Congruence.
Qed.
End Check.

(* Instantiate this theorem once per kernel. At each use the caller supplies
   its register words, operand bounds, memory rows and desired output. *)
Theorem run_aligned {code initial hints starts bound target base count limit} {operands:(nat->Z)->Prop} :
 check_kernel code initial hints (aligned_values limit) starts bound target=true ->
 aligned_loads code base count=true -> term (initial 29%nat)=C (radix-1) ->
 (forall r m,(forall i,word64(r i)) -> operands r -> Forall (valid_hint (env r m)) hints) ->
 (forall r m,(forall i,word64(r i)) -> operands r -> forall i,models (env r m) (initial i) (r i)) ->
 forall r load m start,(forall i,word64(r i)) -> operands r -> bounded_rows count limit m ->
 (forall i,(i<count)%nat -> load base (64*Z.of_nat i)=m i) -> In start starts ->
 (forall i,(i<5)%nat -> 0<=run load code r (start+i)%nat<=bound (start+i)%nat) /\
 represents (pack (run load code r) start) (val (env r m) (target start)).
Proof.
 intros Check Rows Mask Hints Registers r load m start W Op Bounds Values At.
 pose proof (Registers r m W Op) as Regs.
 eapply (kernel_correct _ _ _ _ _ _ _ Check);try eassumption.
 - specialize (Regs 29%nat) as [M _];rewrite Mask in M;exact (eq_sym M).
 - exact (Hints r m W Op).
 - eapply aligned_loads_model;eassumption.
Qed.
