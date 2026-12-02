(* Decode a bounded control-flow tree once. The node preconditions use the
   core operand permissions and instruction effects on the live state. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Images BlockWalk Program.
From Machine.core.theory Require Permissions BlockAccess.
Module G := Machine.core.Access.
Local Open Scope Z_scope.

Inductive tree :=
| End
| Next (after:Z) (op:instr) (rest:tree)
| Branch (after target:Z) (cc:cond) (yes no:tree).

Fixpoint build fuel images (cut:Z->bool) off : option tree :=
 if cut off then Some End else
 match fuel with
 | O=>None
 | S n=>match fetch images off with
   | None=>None
   | Some (size,op)=>let after:=off+Z.of_nat size in
     match op with
     | RET=>Some (Next after RET End)
     | CALL _=>None
     | JMP _ rel=>option_map (Next after op) (build n images cut (after+rel))
     | JCC cc _ rel=>
       match build n images cut (after+rel),build n images cut after with
       | Some yes,Some no=>Some (Branch after (after+rel) cc yes no) | _,_=>None end
     | _=>option_map (Next after op) (build n images cut after)
     end
   end
 end.

Fixpoint pre (read:Z->bool) writes origin path s (post:state->Prop) : Prop :=
 match path with
 | End=>post s
 | Next after op rest=>let pc:=origin+after in
   Permissions.data_allowed read s pc op /\
   match exec writes op pc s with Some t=>pre read writes origin rest t post | None=>False end
 | Branch after target cc yes no=>
   match holds cc s with
   | Some true=>pre read writes origin yes (with_pc s (origin+target)) post
   | Some false=>pre read writes origin no (with_pc s (origin+after)) post
   | None=>False end
 end.

Theorem sound p writes origin images cut :
 readonly origin images writes -> BlockAccess.executable (G.executable p) origin images ->
 forall fuel off path s post,build fuel images cut off=Some path ->
 images_ok origin images s -> rip s=w64(origin+off) ->
 pre (G.readable p) writes origin path s post ->
 exists n t,G.run p writes n s=Some t /\ post t.
Proof.
 intros RO X;induction fuel as [|k IH];intros off path s post B Im PC P;
   cbn [build] in B;destruct (cut off);try discriminate;
   try (injection B as <-;exists O,s;exact (conj eq_refl P)).
 destruct (fetch images off) as [[n i]|] eqn:F;[|discriminate].
 set (a:=off+Z.of_nat n) in *.
 assert (Fetch:Permissions.data_allowed (G.readable p) s (origin+a) i ->
   G.step p writes s=exec writes i (origin+a) s).
 { intros D;unfold a;rewrite Z.add_assoc;apply BlockAccess.fetched with (images:=images);auto.
   now rewrite <-Z.add_assoc. }
 assert (Continue:forall u, G.step p writes s=Some u ->
   (exists n t,G.run p writes n u=Some t /\ post t) ->
   exists n t,G.run p writes n s=Some t /\ post t).
 { intros u One (m & t & Run & Out);exists (S m),t;split;[cbn [G.run];now rewrite One|exact Out]. }
 assert (Map:forall u,G.step p writes s=Some u -> images_ok origin images u).
 { intros u One;eapply (images_after _ _ writes 1 s u RO Im).
   apply (Permissions.run_erases p);cbn [G.run];now rewrite One. }
 assert (NextStep:forall target,
   (forall t,exec writes i (origin+a) s=Some t -> rip t=w64(origin+target)) ->
   option_map (Next a i) (build k images cut target)=Some path ->
   exists n t,G.run p writes n s=Some t /\ post t).
 { intros dest At Eq;destruct (build k images cut dest) as [rest|] eqn:Tree;[|discriminate].
   injection Eq as <-;destruct P as [D P].
   destruct (exec writes i (origin+a) s) as [u|] eqn:E;[|contradiction].
   assert (One:G.step p writes s=Some u) by (now rewrite Fetch).
   apply (Continue _ One);apply (IH _ _ _ _ Tree (Map _ One) (At _ eq_refl) P). }
 destruct (transfer i) eqn:T.
 2:{ apply (NextStep a (fun t=>fallthrough _ _ _ _ t T)).
     destruct i;exact B || discriminate. }
 destruct i;try discriminate T;try discriminate B.
 - injection B as <-;destruct P as [D P].
   destruct (exec writes RET (origin+a) s) as [u|] eqn:E;[|contradiction].
   apply (Continue u);[now rewrite Fetch|exists O,u;auto].
 - apply (NextStep (a+rel));[|exact B]. intros t E;injection E as <-;unfold rip,with_pc;cbn [pc];now rewrite Z.add_assoc.
 - destruct (build k images cut (a+rel)) as [yes|] eqn:Y;[|discriminate].
   destruct (build k images cut a) as [no|] eqn:N;[|discriminate]. injection B as <-.
   cbn [pre] in P;destruct (holds c s) as [[|]|] eqn:C;try contradiction.
   all: assert (One:=Fetch ltac:(intros q m []));cbn [exec] in One;rewrite C in One;cbn [option_map] in One.
   + rewrite <-Z.add_assoc in One;apply (Continue _ One);eapply IH;[exact Y|now apply Map|reflexivity|exact P].
   + apply (Continue _ One);eapply IH;[exact N|now apply Map|reflexivity|exact P].
Qed.

(* One immutable symbol, possibly resumed at an interior cutpoint. *)
Corollary in_symbol p writes origin raw fuel cut off path s post :
 loaded s origin raw -> (0<=origin /\ origin+Z.of_nat(length raw)<=2^64) ->
 (forall j,(j<length raw)%nat -> writable writes (origin+Z.of_nat j)=false) ->
 (forall j,(j<length raw)%nat -> G.executable p (origin+Z.of_nat j)=true) ->
 rip s=w64(origin+off) -> build fuel ((0,raw)::nil) cut off=Some path ->
 pre (G.readable p) writes origin path s post ->
 exists n t,G.run p writes n s=Some t /\ post t.
Proof.
 intros Map Fit RO X PC Tree P.
 exact (sound p writes origin ((0,raw)::nil) cut (one_readonly RO) (BlockAccess.one_executable X)
   fuel off path s post Tree (one_image _ _ Map Fit) PC P).
Qed.
