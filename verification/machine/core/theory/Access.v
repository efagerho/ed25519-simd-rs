From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Decode Step Access.
From Machine.core.theory Require Import Basics Program RoundTrip.
From Machine.core.theory Require Policy.
Import ListNotations. Local Open Scope Z_scope.

Lemma span_checked allow a n : span_ok allow a n=true <->
 0<=a /\ a+Z.of_nat n<=2^64 /\ forall k,(k<n)%nat -> allow (a+Z.of_nat k)=true.
Proof.
 unfold span_ok;rewrite !andb_true_iff,Z.leb_le,Z.leb_le,forallb_forall.
 split;[intros [[Lo Hi] F];repeat split;try assumption;intros;apply F,in_seq;lia|
 intros [Lo [Hi F]];repeat split;try assumption;intros i I;apply F;apply in_seq in I;lia].
Qed.

Lemma step_allowed p pol s t : Access.step p pol s=Some t ->
 exists n i,decode(window s)=Some(n,i) /\ permitted p s n i=true /\ Step.step pol s=Some t.
Proof.
 unfold Access.step,Step.step;destruct (decode _) as [[n i]|] eqn:D;[|discriminate].
 destruct (permitted _ _ _ _) eqn:A;[intros;exists n,i;auto|discriminate].
Qed.

Theorem run_erases p pol n : forall s t,Access.run p pol n s=Some t -> Step.run pol n s=Some t.
Proof.
 induction n;intros s t R;[exact R|];cbn [Access.run] in R;destruct (Access.step _ _ s) as [u|] eqn:One;[|discriminate].
 destruct (step_allowed _ _ _ _ One) as [w [i [_ [_ Step]]]];cbn [Step.run];rewrite Step;now apply IHn.
Qed.

(* Starting with any successful checked prefix, the following instruction's
   entire encoding is executable and each declared data operand is readable. *)
Theorem step_reads p pol u t : Access.step p pol u=Some t ->
 exists width i, decode(window u)=Some(width,i) /\
 (forall k,(k<width)%nat -> executable p (rip u+Z.of_nat k)=true) /\
 forall a size,In (a,size) (operand_reads u i (rip u+Z.of_nat width)) ->
 forall k,(k<size)%nat -> readable p (a+Z.of_nat k)=true.
Proof.
 intros One;destruct (step_allowed _ _ _ _ One) as [w [i [D [OK _]]]].
 unfold permitted in OK;apply andb_true_iff in OK as [Text Data].
 exists w,i;split;[exact D|split;[apply (proj2 (proj2 (proj1 (span_checked _ _ _) Text)))|]].
 intros a n I;apply forallb_forall with (x:=(a,n)) in Data;[|exact I].
 exact (proj2 (proj2 (proj1 (span_checked _ _ _) Data))).
Qed.

Lemma checked_encoded p pol s a i rest : valid i=true -> loaded s a (encode i++rest) -> rip s=a ->
 permitted p s (length(encode i)) i=true ->
 Access.step p pol s=exec pol i (a+Z.of_nat(length(encode i))) s.
Proof.
 intros V Map PC Perm. unfold Access.step.
 assert (D:decode (window s)=Some(length(encode i),i)).
 { eapply (decode_loaded s a (encode i++rest) 0);[exact Map|now rewrite Z.add_0_r| |].
   - apply decode_encode,V.
   - apply (proj2 (encode_length _ V)). }
 rewrite D,Perm,PC;reflexivity.
Qed.


Theorem run_prefix p writes n : forall m s t, Access.run p writes (n+S m) s=Some t ->
 exists u v,Access.run p writes n s=Some u /\ Access.step p writes u=Some v /\ Access.run p writes m v=Some t.
Proof.
 induction n;intros m s t Run.
 - cbn [Nat.add Access.run] in Run;destruct (Access.step p writes s) as [u|] eqn:One;[|discriminate].
   exists s,u;auto.
 - cbn [Nat.add Access.run] in Run;destruct (Access.step p writes s) as [u|] eqn:One;[|discriminate].
   destruct (IHn m u t Run) as [v [w [Prefix Tail]]];exists v,w;split;[cbn [Access.run];now rewrite One|exact Tail].
Qed.

Definition within base size x := (base <=? x) && (x <? base+size).

Lemma within_spec a n x : within a n x=true <-> a<=x<a+n.
Proof. unfold within;now rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. Qed.

Lemma within_included a n b m : b<=a -> a+n<=b+m -> forall x,
 within a n x=true -> within b m x=true.
Proof. intros L H x;rewrite !within_spec;lia. Qed.

Lemma span_within base size a n :
  0<=base -> base+size<=2^64 -> base<=a -> a+Z.of_nat n<=base+size ->
  span_ok (within base size) a n=true.
Proof.
 intros. apply span_checked. split;[lia|split;[lia|]].
 intros k K. unfold within. apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia.
Qed.

(* When the executable region is the mapped symbol, successful decoding
   supplies the instruction extent. Only the data reads need a separate proof. *)
Lemma in_image read writes s a text off n i :
  0<=a -> a+Z.of_nat(length text)<=2^64 -> loaded s a text ->
  rip s=a+Z.of_nat off -> decode(skipn off text)=Some(n,i) -> (0<n<=15)%nat ->
  forallb (fun '(p,width)=>span_ok read p width) (operand_reads s i (rip s+Z.of_nat n))=true ->
  Access.step (Permissions (within a (Z.of_nat(length text))) read) writes s=
    exec writes i (rip s+Z.of_nat n) s.
Proof.
 intros Lo Hi Map PC D [Pos Short] Data; unfold Access.step.
 rewrite (decode_loaded _ _ _ _ _ _ Map PC D Short). unfold permitted. cbn [readable executable];rewrite Data,andb_true_r.
 destruct (decode_sound _ _ _ D) as [_ [Size Enc]].
 assert (Fits:(n<=length(skipn off text))%nat).
 { apply (f_equal (@length Z)) in Enc. rewrite length_firstn in Enc;lia. }
 rewrite length_skipn in Fits. cbn [executable].
 rewrite (span_within a _ (rip s) n Lo Hi ltac:(lia) ltac:(lia));reflexivity.
Qed.

(* A straight-line proof supplies the live data operands at each step.
   Its one static premise is that the bytes of the block are loaded and
   executable. The store policy protects those bytes throughout the run. *)
Definition data_allowed read s next i :=
 forall a n,In (a,n) (operand_reads s i next) -> span_ok read a n=true.

Inductive checked_path read writes : Z -> list instr -> state -> state -> Prop :=
| end_path a s : checked_path read writes a [] s s
| next_instruction a i ops s u t :
  let next:=a+Z.of_nat(length(encode i)) in
  rip s=w64 a -> data_allowed read s next i -> exec writes i next s=Some u ->
  checked_path read writes next ops u t -> checked_path read writes a (i::ops) s t.

(* Keep offsets relative to the image while composing steps. A change to
   the encoded instruction length invalidates the supplied fallthrough. *)
Lemma next_at read writes base off after i ops s u t :
 off+Z.of_nat(length(encode i))=after -> rip s=w64(base+off) ->
 data_allowed read s (base+after) i -> exec writes i (base+after) s=Some u ->
 checked_path read writes (base+after) ops u t ->
 checked_path read writes (base+off) (i::ops) s t.
Proof. intros <- PC Data One Tail;eapply next_instruction;rewrite ?Z.add_assoc in *;eassumption. Qed.

(* Lift an architectural invariant along the same checked instructions used
   for byte fetch, without re-executing the symbolic block. *)
Lemma path_frame (R:state -> state -> Prop) read writes a ops s t :
 (forall u,R u u) -> (forall u v w,R u v -> R v w -> R u w) ->
 (forall i,In i ops -> forall next u v,exec writes i next u=Some v -> R u v) ->
 checked_path read writes a ops s t -> R s t.
Proof.
 intros Refl Trans Local Path;revert Local.
 induction Path as [a s|a i ops s u t next PC Data One Tail IH];intro Covers.
 - apply Refl.
 - eapply Trans;[eapply Covers;[now left|exact One]|].
   apply IH;intros op Present;apply Covers;now right.
Qed.

From Machine.core.theory Require Policy.
Theorem path_runs read writes a ops s t exec_ok :
 checked_path read writes a ops s t -> forallb valid ops=true ->
 let text:=flat_map encode ops in
 loaded s a text -> 0<=a -> a+Z.of_nat(length text)<=2^64 ->
 (forall j,(j<length text)%nat -> exec_ok (a+Z.of_nat j)=true /\ writable writes (a+Z.of_nat j)=false) ->
 Access.run (Permissions exec_ok read) writes (length ops) s=Some t.
Proof.
 induction 1 as [a s|a i ops s u t next PC Data One Path IH];intros Good text Map Lo Hi Perm.
 - reflexivity.
 - cbn [forallb] in Good;apply andb_true_iff in Good as [V Tail].
   unfold text in Map,Hi,Perm;cbn [flat_map] in Map,Hi,Perm. rewrite length_app,Nat2Z.inj_add in Hi.
   pose proof (encode_length _ V) as [Pos _]. rewrite w64_small in PC by lia.
   assert (OK:permitted (Permissions exec_ok read) s (length(encode i)) i=true).
   { unfold permitted;rewrite andb_true_iff,PC;split.
     - apply span_checked;split;[exact Lo|split;[lia|]]. intros j J;apply Perm;rewrite length_app;lia.
     - apply forallb_forall. intros [base width] I;exact (Data _ _ I). }
   cbn [length Access.run]. rewrite (checked_encoded _ _ _ _ _ _ V Map PC OK);fold next;rewrite One.
   apply IH;[exact Tail| |unfold next;lia|unfold next;lia|].
   + pose proof (loaded_suffix _ _ _ _ Map) as Suf. intros j J;unfold next,byte.
     rewrite (Policy.exec_confined _ _ _ _ _ One).
     * exact (Suf j J).
     * rewrite <-Z.add_assoc,<-Nat2Z.inj_add. apply Perm. rewrite length_app;lia.
   + intros j J;unfold next;rewrite <-Z.add_assoc,<-Nat2Z.inj_add. apply Perm;rewrite length_app;lia.
Qed.

Lemma single_span read a len : span_ok read a len=true ->
 forall x n, In (x,n) [(a,len)] -> span_ok read x n=true.
Proof. intros Ok x n [E|[]];injection E as <- <-;exact Ok. Qed.

Lemma masked_qwords_allowed read s next aligned z k zero address : k<>0%nat ->
 (forall j,(j<8)%nat -> kbit s k j=true -> span_ok read (ea s 64 next address+8*Z.of_nat j) 8=true) ->
 data_allowed read s next (VMOV aligned z k zero (VMem address)).
Proof.
 intros K Read x n;cbn [operand_reads];rewrite (proj2 (Nat.eqb_neq k 0) K).
 intros In;apply in_flat_map in In as [j [J In]];apply in_seq in J;destruct (kbit s k j) eqn:On;[|contradiction].
 refine (single_span _ _ _ (Read j ltac:(lia) On) x n In).
Qed.

Lemma masked_bytes_allowed read s next dst k zero a :
 (forall j,(j<64)%nat -> enabled s k j=true -> span_ok read (ea s 64 next a+Z.of_nat j) 1=true) ->
 data_allowed read s next (VMOVDQU8 dst k zero (VMem a)).
Proof.
 intros On addr n I;apply in_flat_map in I as [j [J I]]. apply in_seq in J.
 destruct (enabled s k j) eqn:K;[|contradiction]. destruct I as [I|[]].
 injection I as <- <-;apply On;lia || assumption.
Qed.

Definition encoded_at (text:list Z) off ops :=
 let bs:=flat_map encode ops in
 (off+length bs<=length text)%nat /\ firstn (length bs) (skipn off text)=bs /\
 forallb valid ops=true.

Corollary path_in_image read pol a text off ops s t :
 checked_path read pol (a+Z.of_nat off) ops s t -> forallb valid ops=true ->
 let bs:=flat_map encode ops in
 (off+length bs<=length text)%nat -> firstn (length bs) (skipn off text)=bs ->
 loaded s a text -> 0<=a -> a+Z.of_nat(length text)<=2^64 ->
 (forall x,a<=x<a+Z.of_nat(length text) -> writable pol x=false) ->
 Access.run (Permissions (within a (Z.of_nat(length text))) read) pol (length ops) s=Some t.
Proof.
 intros Path Valid bs Room Bytes Map Lo Hi Outside.
 eapply (path_runs _ _ _ _ _ _ _ Path Valid).
 - exact (loaded_slice _ _ _ _ _ Map Room Bytes).
 - lia.
 - change (a+Z.of_nat off+Z.of_nat(length bs)<=2^64);lia.
 - intros j J;fold bs in J. split;[unfold within;apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt]|apply Outside];lia.
Qed.

Lemma span_weaken small large a n : (forall x,small x=true -> large x=true) ->
 span_ok small a n=true -> span_ok large a n=true.
Proof.
 intros Include S. apply span_checked in S as [L [H All]].
 apply span_checked;split;[exact L|split;[exact H|intros;apply Include,All;assumption]].
Qed.

Lemma run_weaken small large inner outer n :
 Policy.includes outer inner ->
 (forall x,executable small x=true -> executable large x=true) ->
 (forall x,readable small x=true -> readable large x=true) -> forall s t,
 Access.run small inner n s=Some t -> Access.run large outer n s=Some t.
Proof.
 intros Writes Fetch Read;induction n;intros s t Run;[exact Run|].
 cbn [Access.run] in *. unfold Access.step in *.
 destruct (decode (window s)) as [[width i]|];[|discriminate].
 destruct (Access.permitted small s width i) eqn:Permit;[|discriminate].
 assert (OK:Access.permitted large s width i=true).
 { unfold Access.permitted in *. apply andb_true_iff in Permit as [Text Data].
   apply andb_true_iff;split;[eapply span_weaken;eassumption|].
   apply forallb_forall;intros [a w] In;apply (span_weaken _ _ _ _ Read).
   exact (proj1 (forallb_forall _ _) Data (a,w) In). }
 rewrite OK. destruct (exec inner i (rip s+Z.of_nat width) s) eqn:One;[|discriminate].
 rewrite (Policy.exec_weaken _ _ Writes _ _ _ _ One);now apply IHn.
Qed.

Corollary run_weaken_permissions small large writes n :
 (forall x,executable small x=true -> executable large x=true) ->
 (forall x,readable small x=true -> readable large x=true) -> forall s t,
 Access.run small writes n s=Some t -> Access.run large writes n s=Some t.
Proof. apply run_weaken;now intros x. Qed.

Corollary run_weaken_reads exec_ok small large writes n :
 (forall x,small x=true -> large x=true) -> forall s t,
 Access.run (Permissions exec_ok small) writes n s=Some t ->
 Access.run (Permissions exec_ok large) writes n s=Some t.
Proof. intros Sub;apply run_weaken_permissions;auto. Qed.

Lemma run_add p writes n : forall m s,Access.run p writes (n+m) s=
 match Access.run p writes n s with Some u=>Access.run p writes m u | None=>None end.
Proof.
 induction n;intros m s;[reflexivity|]. cbn [Nat.add Access.run].
 destruct (Access.step p writes s);[apply IHn|reflexivity].
Qed.

Lemma run_append p writes n m s u t : Access.run p writes n s=Some u ->
 Access.run p writes m u=Some t -> Access.run p writes (n+m) s=Some t.
Proof. intros Prefix Tail;now rewrite run_add,Prefix. Qed.

(* Compose procedures that were checked against different code and data
   regions. Both runs keep their original instruction counts and shared CPU. *)
Definition join p q:=Permissions
 (fun x=>executable p x || executable q x) (fun x=>readable p x || readable q x).

Lemma run_join p q writes n m s t u :
 Access.run p writes n s=Some t -> Access.run q writes m t=Some u ->
 Access.run (join p q) writes (n+m) s=Some u.
Proof.
 intros First Last;eapply run_append.
 - eapply run_weaken_permissions;[| |exact First];intros x H;apply orb_true_iff;now left.
 - eapply run_weaken_permissions;[| |exact Last];intros x H;apply orb_true_iff;now right.
Qed.

(* Compose any number of checked phases while retaining each phase's
   instruction count, initial state and final state. *)
Fixpoint union (phases:list permissions) : permissions :=
 match phases with
 | []=>Permissions (fun _=>false) (fun _=>false)
 | p::tail=>join p (union tail)
 end.

Lemma run_member phases p writes n s t : In p phases ->
 Access.run p writes n s=Some t -> Access.run (union phases) writes n s=Some t.
Proof.
 induction phases as [|q phases IH];intros In Run;[contradiction|].
 destruct In as [<-|In];cbn [union];[eapply (run_weaken_permissions q)|eapply (run_weaken_permissions (union phases))].
 - intros x H;apply orb_true_iff;now left.
 - intros x H;apply orb_true_iff;now left.
 - exact Run.
 - intros x H;apply orb_true_iff;now right.
 - intros x H;apply orb_true_iff;now right.
 - exact (IH In Run).
Qed.
