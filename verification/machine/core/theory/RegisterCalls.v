(* A bounded decoder walk for arithmetic procedures whose data stays in
   registers across direct calls. The static stack contains return offsets
   in the image. Every RET must read the corresponding word on the real CPU. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits Instr State Step.
From Machine.core.theory Require Import Basics Reads Memory Images.
From Machine.core.theory Require BlockWalk BlockAccess Calls Permissions.
Import ListNotations. Local Open Scope Z_scope.
Module G := Machine.core.Access.

(* A procedure can use any of these register forms. The frame and read
   properties of this classification are proved below against Step.exec. *)
Definition register_op i :=
 match i with
 | VBIN _ _ _ _ _ (VReg _) | VSHIFT _ _ _ _ | VMOV _ _ _ _ (VReg _)
 | VPBLENDMQ _ _ _ _ | VSHUFI64X2 _ _ _ _ | VPANDNx _ _ _ | VBINB _ _ _ _
 | VPBROADCASTQr _ _ | VPBROADCASTBr _ _ | VPRORQ _ _ _ | VPTERNLOGQ _ _ _ _ => true
 | _ => false end.

Inductive action := Arithmetic | Call (rel:Z) | Return | Unsupported.
Definition classify i := match i with CALL rel=>Call rel | RET=>Return
 | _=>if register_op i then Arithmetic else Unsupported end.
Local Lemma classification i : match classify i with
 | Arithmetic=>register_op i=true | Call rel=>i=CALL rel | Return=>i=RET | Unsupported=>True end.
Proof. destruct i;cbn [classify];try (destruct (register_op _) eqn:E);auto. Qed.

(* Trace exactly [n] instructions with at most [depth] nested calls.
   The result gives the next offset and the outstanding return offsets. *)
Fixpoint route n depth images off (stack:list Z) : option (Z * list Z) :=
 match n with O=>Some(off,stack) | S k=>
 match fetch images off with None=>None | Some(width,i)=>
 let next:=off+Z.of_nat width in
 match classify i with
 | Call rel=>if (length stack <? depth)%nat then route k depth images (next+rel) (next::stack) else None
 | Return=>match stack with []=>None | ret::tail=>route k depth images ret tail end
 | Arithmetic=>route k depth images next stack | Unsupported=>None end end end.

Local Lemma registers_read i c next : register_op i=true -> G.operand_reads c i next=[].
Proof. destruct i;try (destruct b);try (destruct src);simpl;congruence. Qed.

Local Lemma registers_frame i pol next s t : register_op i=true ->
 exec pol i next s=Some t -> rip t=w64 next /\ (forall g,reg t g=reg s g) /\ (forall a,byte t a=byte s a).
Proof.
 destruct i;try (destruct b);try (destruct src);cbn [register_op];try discriminate.
 all: intros _ E;injection E as <-;repeat split;reflexivity.
Qed.

(* Direct CALL and RET change RSP. All other scalar register arguments
   survive the arithmetic and can be used by the next caller block. *)
Definition arguments s t:=forall r,r<>RSP -> reg t r=reg s r.
Local Lemma argument_step i pol next s t : classify i<>Unsupported ->
 exec pol i next s=Some t -> arguments s t.
Proof.
 intros Supported E;pose proof (classification i) as Kind;destruct (classify i);try contradiction.
 - destruct (registers_frame _ _ _ _ _ Kind E) as [_ [G _]];intros r _;apply G.
 - subst i;BlockAccess.successful E;intros r N;rewrite reg_with_pc,reg_set_reg_other by congruence;reflexivity.
 - subst i;injection E as <-;intros r N;rewrite reg_with_pc,reg_set_reg_other by congruence;reflexivity.
Qed.

Definition pointer base (stack:list Z):=base-8*Z.of_nat(length stack).
Fixpoint saved slide base (stack:list Z) s :=
 match stack with []=>True | ret::tail=>
 load 8 s (pointer base stack)=w64(slide+ret) /\ saved slide base tail s end.

Local Lemma saved_above slide base stack s t : saved slide base stack s ->
 (forall x,pointer base stack<=x -> byte t x=byte s x) -> saved slide base stack t.
Proof.
 induction stack as [|ret tail IH];[auto|]. intros [Word Rest] Same;split.
 - rewrite <-Word;apply load_ext;intros;apply Same;lia.
 - apply IH;[exact Rest|]. intros;apply Same;unfold pointer in *;cbn [length];lia.
Qed.

Section Execution.
Variables (perm:G.permissions) (pol:policy) (slide:Z) (images:list image) (base:Z) (depth:nat).
Hypotheses (immutable:readonly slide images pol)
 (code:BlockAccess.executable (G.executable perm) slide images)
 (space:0<=base-8*Z.of_nat depth /\ base<2^64)
 (read_stack:forall a,base-8*Z.of_nat depth<=a -> a+8<=base -> G.span_ok (G.readable perm) a 8=true).

Local Lemma push_frame off stack rel s t : (length stack<depth)%nat ->
 reg s RSP=pointer base stack -> saved slide base stack s ->
 exec pol (CALL rel) (slide+off) s=Some t ->
 rip t=w64(slide+(off+rel)) /\ reg t RSP=pointer base (off::stack) /\ saved slide base (off::stack) t.
Proof.
 intros Size SP Stack E.
 set (dst:=pointer base (off::stack)).
 assert (Below:dst=pointer base stack-8) by (unfold dst,pointer;cbn [length];lia).
 assert (Fit:0<=dst<2^64) by (unfold dst,pointer;cbn [length];lia).
 assert (Slot:Calls.slot s=dst) by (unfold Calls.slot;rewrite SP,<-Below;apply w64_small,Fit).
 change (option_map (fun u=>with_pc u (slide+off+rel))
   (option_map (fun u=>set_reg u RSP (Calls.slot s)) (store pol s (Calls.slot s) 8 (byte_of (slide+off))))=Some t) in E.
 rewrite Slot in E;destruct (store pol s dst 8 (byte_of (slide+off))) as [u|] eqn:Store;[|discriminate].
 injection E as <-;split;[unfold rip;cbn [pc with_pc];f_equal;ring|split].
 - rewrite reg_with_pc,reg_set_reg_same;apply w64_small,Fit.
 - cbn [saved];fold dst;rewrite load_with_pc,load_set_reg;split;[exact (load_store8 _ _ _ _ _ Store)|].
   eapply saved_above;[exact Stack|]. intros x X;change (byte u x=byte s x);eapply byte_store_out;[exact Store|right;change (dst+8<=x);lia].
Qed.

Local Lemma pop_frame ret tail next s t : (length (ret::tail)<=depth)%nat ->
 reg s RSP=pointer base (ret::tail) -> saved slide base (ret::tail) s ->
 exec pol RET next s=Some t ->
 rip t=w64(slide+ret) /\ reg t RSP=pointer base tail /\ saved slide base tail t.
Proof.
 intros Size SP [Word Stack] E;injection E as <-;rewrite SP,Word.
 split;[apply w64_idem|split].
 - rewrite reg_with_pc,reg_set_reg_same,w64_idem;unfold pointer;cbn [length] in *.
   rewrite w64_small;lia.
 - eapply saved_above;[exact Stack|reflexivity].
Qed.

Theorem checked_route n : forall off stack finish remaining s t,
 route n depth images off stack=Some(finish,remaining) ->
 images_ok slide images s -> rip s=w64(slide+off) -> (length stack<=depth)%nat ->
 reg s RSP=pointer base stack -> saved slide base stack s ->
 run pol n s=Some t ->
 G.run perm pol n s=Some t /\ rip t=w64(slide+finish) /\
 reg t RSP=pointer base remaining /\ saved slide base remaining t /\ arguments s t.
Proof.
 induction n as [|n IH];intros off stack finish remaining s t Route M PC Size SP Stack Run.
 - injection Route as <- <-;injection Run as <-;repeat split;auto;intros;reflexivity.
 - cbn [route] in Route;destruct (fetch images off) as [[w i]|] eqn:F;[|discriminate].
   set (next:=off+Z.of_nat w) in *.
   assert (Fetch:=fetch_step _ _ pol _ _ _ _ M PC F).
   cbn [run] in Run;destruct (step pol s) as [u|] eqn:One;[|discriminate].
   assert (E:exec pol i (slide+next) s=Some u) by (unfold next;rewrite Z.add_assoc;exact (eq_sym Fetch)).
   assert (Im:images_ok slide images u) by (eapply (images_after _ _ pol 1 s u immutable M);cbn [run];now rewrite One).
   assert (Guard:Permissions.data_allowed (G.readable perm) s (slide+next) i -> G.step perm pol s=Some u).
   { intros D;rewrite (BlockAccess.fetched _ _ _ _ _ _ _ _ M code PC F);unfold next in *;now rewrite <-Z.add_assoc. }
   assert (Keep:arguments s u) by (eapply argument_step;[intro Bad;rewrite Bad in Route;discriminate|exact E]).
   assert (Continue:G.step perm pol s=Some u ->
     (G.run perm pol n u=Some t /\ rip t=w64(slide+finish) /\ reg t RSP=pointer base remaining /\
      saved slide base remaining t /\ arguments u t) ->
     G.run perm pol (S n) s=Some t /\ rip t=w64(slide+finish) /\ reg t RSP=pointer base remaining /\
     saved slide base remaining t /\ arguments s t).
   { intros Step [Run' [End [SP' [Saved Args]]]];cbn [G.run];rewrite Step;repeat split;try assumption.
     intros r N;rewrite Args,Keep by exact N;reflexivity. }
   pose proof (classification i) as Kind;destruct (classify i);try discriminate.
   + destruct (registers_frame _ _ _ _ _ Kind E) as [IP [SP' Mem]].
     apply Continue;[apply Guard;intros a m;rewrite (registers_read _ _ _ Kind);intros []|].
     eapply (IH _ _ _ _ _ _ Route Im IP Size);[unfold reg in *;now rewrite SP'| |exact Run].
     eapply saved_above;[exact Stack|intros;apply Mem].
   + subst i;destruct (Nat.ltb_spec (length stack) depth) as [Fits|];[|discriminate].
     destruct (push_frame _ _ _ _ _ Fits SP Stack E) as [IP [SP' Saved]].
     apply Continue;[apply Guard;intros a m;cbn [G.operand_reads];intros []|].
     eapply IH;[exact Route|exact Im|exact IP|cbn [length];lia|exact SP'|exact Saved|exact Run].
   + subst i;destruct stack as [|ret tail];[discriminate|].
     destruct (pop_frame _ _ _ _ _ Size SP Stack E) as [IP [SP' Saved]].
     apply Continue.
     * apply Guard;unfold Permissions.data_allowed;cbn [G.operand_reads];apply Permissions.single_span;rewrite SP.
       apply read_stack;unfold pointer;cbn [length] in *;lia.
     * eapply IH;[exact Route|exact Im|exact IP|cbn [length] in Size;lia|exact SP'|exact Saved|exact Run].
Qed.

(* Starting and ending in the caller, the only data ever required by the
   whole call tree are the eight-byte return slots in [base-8*depth,base). *)
Corollary balanced n off finish s t :
 route n depth images off []=Some(finish,[]) -> images_ok slide images s ->
 rip s=w64(slide+off) -> reg s RSP=base -> run pol n s=Some t ->
 G.run perm pol n s=Some t /\ rip t=w64(slide+finish) /\ reg t RSP=base.
Proof.
 intros R M PC SP Run. assert (Ptr:pointer base []=base) by (unfold pointer;cbn;ring).
 destruct (checked_route n _ _ _ _ _ _ R M PC ltac:(cbn;lia) ltac:(now rewrite Ptr) I Run) as [Exec [End [Rest _]]].
 rewrite Ptr in Rest;auto.
Qed.
End Execution.

(* A caller may check a memory-operand prelude before entering the
   register-only route. Keep the actual pushed link and scalar arguments. *)
Lemma direct_call perm writes bias images off width rel top s t :
 BlockAccess.executable (G.executable perm) bias images -> images_ok bias images s ->
 fetch images off=Some(width,CALL rel) -> rip s=w64(bias+off) -> reg s RSP=top -> 8<=top<2^64 ->
 run writes 1 s=Some t -> G.run perm writes 1 s=Some t /\
 rip t=w64(bias+(off+Z.of_nat width+rel)) /\ reg t RSP=top-8 /\
 load 8 t (top-8)=w64(bias+(off+Z.of_nat width)) /\ arguments s t.
Proof.
 intros Code Im F PC SP Room Raw.
 assert (One:step writes s=Some t) by (cbn [run] in Raw;destruct (step writes s);exact Raw).
 pose proof (fetch_step _ _ writes _ _ _ _ Im PC F) as Eq;rewrite One in Eq;symmetry in Eq.
 assert (At:Calls.slot s=top-8) by (unfold Calls.slot;rewrite SP,w64_small by lia;reflexivity).
 set (next:=bias+off+Z.of_nat width) in *.
 assert (Child:t=Calls.enter s next (next+rel)).
 { unfold exec,store in Eq;destruct (permitted writes _ _) eqn:Store;[|discriminate];injection Eq as <-;reflexivity. }
 split.
 - cbn [G.run];rewrite (BlockAccess.fetched _ _ _ _ _ _ _ _ Im Code PC F ltac:(intros ? ? []));fold next;now rewrite Eq.
 - rewrite Child;split;[unfold Calls.enter;rewrite rip_with_pc;f_equal;unfold next;ring|].
   split;[now rewrite Calls.stack_pointer|split].
   + rewrite <-At,Calls.stack_word;f_equal;unfold next;ring.
   + intros r H;apply Calls.argument,H.
Qed.
