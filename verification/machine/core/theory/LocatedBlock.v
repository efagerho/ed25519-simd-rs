(* Some operands are RIP-relative. Their encoding depends on the address
   already reached. Lift a partial symbolic evaluator to one fetched run,
   allowing each successful operation to supply its own core instruction. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Program Basics RoundTrip.
Import ListNotations. Local Open Scope Z_scope.

(* Concatenate a checked sequence, passing the actual offset to each encoder. *)
Section Assembly.
Context {op:Type}.
Variable good : Z -> op -> bool.
Variable emit : Z -> op -> list Z.
Fixpoint assemble_at base ops := match ops with
 | [] => Some []
 | x::xs => if good base x then let head:=emit base x in
     option_map (app head) (assemble_at (base+Z.of_nat(length head)) xs) else None end.
End Assembly.

Section Execution.
Context {op model:Type}.
Variable good : Z -> op -> bool.
Variable emit : Z -> op -> list Z.
Variable eval : list op -> model -> model -> Prop.
Variable update : op -> model -> model -> Prop.
Variable tracks : model -> state -> Prop.
Variable pol : policy.
Variable slide : Z.
Hypothesis empty : forall m out,eval [] m out -> m=out.
Hypothesis head : forall op ops m out,eval (op::ops) m out ->
  exists mid,update op m mid /\ eval ops mid out.
Hypothesis local : forall base op m mid c, good base op=true -> update op m mid -> tracks m c ->
 let next:=slide+(base+Z.of_nat(length (emit base op))) in
 exists i u, valid i=true /\ encode i=emit base op /\ exec pol i next c=Some u /\
 rip u=w64 next /\ (forall a,byte u a=byte c a) /\ tracks mid u.

Theorem run_block ops : forall base code m out c,
 assemble_at good emit base ops=Some code -> eval ops m out -> tracks m c ->
 loaded c (slide+base) code -> 0<=slide+base -> slide+base+Z.of_nat(length code)<=2^64 ->
 rip c=w64(slide+base) ->
 exists t,run pol (length ops) c=Some t /\ tracks out t /\ rip t=w64(slide+base+Z.of_nat(length code)).
Proof.
 induction ops as [|x ops IH];intros base code m out c Bytes Ev Track Map Lo Hi IP.
 - injection Bytes as <-. apply empty in Ev;subst out. exists c;split;[reflexivity|split;[exact Track|]].
   cbn [length Z.of_nat];now rewrite Z.add_0_r.
 - cbn [assemble_at] in Bytes. destruct (good base x) eqn:V;[|discriminate].
   set (bs:=emit base x) in *. destruct (assemble_at good emit (base+Z.of_nat(length bs)) ops) as [tail|] eqn:B;[|discriminate].
   injection Bytes as <-. destruct (head _ _ _ _ Ev) as [mid [Op Rest]].
   destruct (local _ _ _ _ _ V Op Track) as [i [u [Valid [Enc [Exec [Next [Mem U]]]]]]]. fold bs in Enc,Exec,Next.
   pose proof (encode_length _ Valid) as [Len _];rewrite Enc in Len;rewrite length_app,Nat2Z.inj_add in Hi.
   assert (One:step pol c=Some u).
   { rewrite <-Enc in Map. rewrite (step_encoded pol c _ i tail Valid Map ltac:(rewrite IP;apply w64_small;lia)),Enc.
     rewrite <-Z.add_assoc;exact Exec. }
   assert (Map':loaded u (slide+(base+Z.of_nat(length bs))) tail).
   { intros j J;rewrite Mem,Z.add_assoc;exact (loaded_suffix _ _ _ _ Map j J). }
   destruct (IH _ _ _ _ _ B Rest U Map' ltac:(lia) ltac:(lia) ltac:(exact Next))
     as [t [Run [T At]]]. exists t;split;[cbn [run length];now rewrite One|split;[exact T|]].
   rewrite At,length_app,Nat2Z.inj_add;f_equal;ring.
Qed.
End Execution.
