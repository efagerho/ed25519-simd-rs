From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.LinkedCalls sym.cursors.WordSemantics sym.cursors.ScalarBytes sym.cursors.MappedFetch
 core.theory.WriteTrace.
From Machine.core Require Instr.
Import ListNotations. Local Open Scope Z_scope.

(* A route is a certificate for the instruction fetches on one control-flow
   path. The CPU chooses the next PC, including branch, CALL and RET targets.
   A successful route may be lifted to fetch from mutable memory by run_lift. *)
Definition line := (Z*nat*Instr.instr)%type.
Definition linked (text:list Z) (path:list line) :=
 Forall (fun '(off,n,i)=>0<=off /\ decode (skipn (Z.to_nat off) text)=Some(n,i)) path.

Fixpoint follow origin (path:list line) (s:state) : option (state*list store) :=
 match path with
 | []=>Some(s,[])
 | (off,n,i)::rest=>
    match loc s with
    | Returned _=>None
    | Running actual=>
      if off=?actual then
        match step origin off n i (cpu_state s) (cf s) with
        | Some(mid,ws)=>option_map (fun '(t,tail)=>(t,ws++tail)) (follow origin rest mid)
        | None=>None end
      else None end end.

Lemma checked origin text path : linked text path -> forall s t ws,
 follow origin path s=Some(t,ws) -> run (length path) (ScalarBytes.fetch origin text) s=Some(t,ws).
Proof.
 induction 1 as [|[[a n] i] ops [Pos Bytes] L IH];intros s t ws H;[exact H|].
 destruct s as [[off|ret] s c];cbn [follow loc cpu_state cf] in H;try discriminate.
 destruct (a=?off) eqn:E;try discriminate. apply Z.eqb_eq in E;subst off.
 destruct (step origin a n i s c) as [[u own]|] eqn:Step;try discriminate.
 destruct (follow origin ops u) as [[v tail]|] eqn:R;try discriminate.
 injection H as <- <-;cbn [length run]. unfold ScalarBytes.fetch at 1;cbn [loc cpu_state cf].
 now rewrite (proj2 (Z.ltb_ge _ _) Pos),Bytes,Step,(IH _ _ _ R).
Qed.

(* Both continuations of TEST r32,r32 followed by JZ use the flag and
   instruction widths from the linked pair. *)
Lemma test_zero_branch o text off width skip short rel r s cf : (r<16)%nat ->
 linked text [(off,width,Instr.TESTrr Instr.W32 (gpr_nat r) (gpr_nat r));
              (off+Z.of_nat width,skip,Instr.JCC Equal short rel)] ->
 let zero:=regs s r mod 2^32=?0 in let next:=off+Z.of_nat width+Z.of_nat skip in
 run 2 (ScalarBytes.fetch o text) (State (Running off) s cf)=
 Some(State (Running (if zero then next+rel else next)) (with_zf s zero) (Some false),[]).
Proof.
 intros R Code zero next;apply (checked _ _ _ Code).
 cbn [follow loc cpu_state ScalarBytes.cf];rewrite !Z.eqb_refl,step_interpret;unfold interpret;cbn [interpret_at].
 rewrite same_reg_refl;unfold gn;rewrite (Instructions.num_gpr_nat _ R).
 cbn [option_map eval_condition with_zf flag loc cpu_state ScalarBytes.cf follow].
 rewrite !Z.eqb_refl;unfold next;fold zero;destruct zero;reflexivity.
Qed.

Lemma test_zero_taken o text off width skip short rel r s cf : (r<16)%nat ->
 linked text [(off,width,Instr.TESTrr Instr.W32 (gpr_nat r) (gpr_nat r));
              (off+Z.of_nat width,skip,Instr.JCC Equal short rel)] ->
 regs s r mod 2^32=0 ->
 run 2 (ScalarBytes.fetch o text) (State (Running off) s cf)=
 Some(State (Running (off+Z.of_nat width+Z.of_nat skip+rel)) (with_zf s true) (Some false),[]).
Proof. intros R Code Zero;pose proof(test_zero_branch o text off width skip short rel r s cf R Code) as B;now rewrite Zero in B. Qed.

(* Decode a contiguous sequence at its linked offsets. The instruction count
   is exact: encountering an unsupported encoding rejects the entire route. *)
Fixpoint read_lines text off count : option (list line) :=
  match count with
  | O => Some []
  | S k =>
    match decode (skipn off text) with
    | Some (n, i) => option_map (cons (Z.of_nat off, n, i)) (read_lines text (off+n)%nat k)
    | None => None end
  end.

Lemma read_lines_linked text count : forall off path,
  read_lines text off count = Some path -> linked text path /\ length path = count.
Proof.
  induction count as [|k IH]; intros off path R; cbn [read_lines] in R.
  - injection R as <-. split; constructor.
  - destruct (decode (skipn off text)) as [[n i]|] eqn:D; [|discriminate].
    destruct (read_lines text (off+n)%nat k) as [tail|] eqn:T; [|discriminate].
    injection R as <-. destruct (IH _ _ T) as [L Len]. split.
    + constructor; [split; [lia|now rewrite Nat2Z.id]|exact L].
    + cbn. now rewrite Len.
Qed.

Ltac decoded_lines text off count :=
  let result := eval vm_compute in (read_lines text off count) in
  lazymatch result with Some ?path => exact path
  | None => fail "incomplete instruction route" end.

(* Keep the callee's linked relocation symbolic in proofs about the return
   address. Unification checks that the decoded CALL has this displacement. *)
Ltac name_call path displacement :=
  lazymatch path with
  | context route [Instr.CALL ?actual] =>
      unify actual displacement;
      let named := context route [Instr.CALL displacement] in exact named
  end.

Ltac decoded_call text off count displacement :=
  let path := constr:(ltac:(decoded_lines text off count) : list line) in
  name_call path displacement.

Ltac certify_linked := solve [repeat constructor; vm_compute; discriminate || reflexivity].

(* A path can jump over an instruction range. The certificate gives only
   block starts and counts. follow still checks each actual next PC. *)
Fixpoint read_path text (blocks:list (nat*nat)) : option (list line) :=
 match blocks with
 | []=>Some []
 | (off,n)::rest=>match read_lines text off n,read_path text rest with
   | Some head,Some tail=>Some(head++tail)|_,_=>None end
 end.
Ltac decoded_path text blocks :=
 let result := eval vm_compute in (read_path text blocks) in
 lazymatch result with Some ?path => exact path
 | None => fail "incomplete instruction path" end.
