(* Project a routine's region permissions onto the actual operand of each
   decoded instruction, including the memory source of an IFMA fragment. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.regions.Blocks sym.regions.ExecutionProperties sym.regions.FlatMemory sym.regions.MemoryTrace sym.regions.MemoryGeometry.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Images BlockWalk.
From Machine.core.theory Require Permissions BlockAccess.
From Machine Require Import sym.regions.Buffers sym.regions.Operations sym.regions.Transfers.
From Machine.sym.assembly Require Kernel.
Import ListNotations. Local Open Scope Z_scope.
Module G := Machine.core.Access.
Definition vectors loc l read := forall a,vector_ok l a false=true -> G.span_ok read (address_of loc a) 64=true.
Definition slots loc l (live:pointer->Prop) read := forall a,return_ok l a=true -> live a -> G.span_ok read (address_of loc a) 8=true.

Lemma fragment_operand read s next i :
 encodable i=true -> (forall b d, In (b,d) (load_operands [i]) ->
 G.span_ok read (w64(reg s (ProgramLayout.gpr_nat b)+d)) 64=true) -> Permissions.data_allowed read s next i.
Proof.
 intros E Safe;destruct (encodable_shape i E);try destruct high;unfold Permissions.data_allowed;
 cbn [Instructions.madd G.operand_reads];try contradiction.
 all: apply Permissions.single_span;unfold ea;cbn [tuple];rewrite Z.add_0_r;
   specialize (Safe _ _ (or_introl eq_refl));now rewrite gpr_nat_num in Safe.
Qed.

Lemma fragment_reads read pol slide ops : forall s off,
 forallb encodable ops=true ->
 (forall b d,In (b,d) (load_operands ops) -> G.span_ok read (w64(reg s (ProgramLayout.gpr_nat b)+d)) 64=true) ->
 BlockAccess.reads read pol slide off (map line ops) s.
Proof.
 induction ops as [|i tail IH];intros s off Good Safe;[exact I|].
 apply andb_true_iff in Good as [V T];cbn [map];unfold line at 1;split.
 - apply (fragment_operand _ _ _ _ V);intros b d Member;apply Safe.
   cbn [load_operands flat_map] in *;rewrite app_nil_r in Member;apply in_or_app;now left.
 - intros u E;destruct (Kernel.step_kernel pol (slide+off+Z.of_nat(length(encode i))) s i V) as (v & One & [Regs _] & _).
   rewrite E in One;injection One as <-;apply IH;[exact T|].
   intros b d Member;rewrite Regs;apply Safe.
   cbn [load_operands flat_map];apply in_or_app;now right.
Qed.

Lemma body_reads p l loc c mid es op s off read pol :
 valid_op p op=true -> registers loc (Blocks.gpr c) s ->
 addresses loc l -> vectors loc l read -> exec_op p l c op=Some(mid,es) ->
 BlockAccess.reads read pol (code_base loc) off (code p op) s.
Proof.
 intros V Reg Addrs Vector E;destruct op as [i|fragment];cbn [valid_op exec_op] in V,E.
 - destruct (valid_scalar_shape i V) as [dst imm|imm|dst|[|] imm|dst base disp|dst|dst base disp|src base disp| |dst src| |imm|r mask|r imm];
   try solve [split;[intros a n []|intros;exact I]].
   cbn [exec_instr] in E;destruct (pointer_at c _ _) as [a|] eqn:Ptr;[|discriminate].
   destruct (vector_ok l a false) eqn:Ok;[|discriminate]. split;[|intros;exact I].
   unfold Permissions.data_allowed;apply Permissions.single_span.
   cbn [tuple];rewrite (effective_address _ _ _ _ _ _ _ Reg Ptr (Addrs _ _ Ok));apply Vector,Ok.
 - destruct (lookup_fragment p fragment) as [ops|] eqn:Find;[|discriminate].
   destruct (forallb _ (load_operands ops)) eqn:Refs;[|discriminate].
   assert (Ops:fragment_code p fragment=ops) by (unfold fragment_code;now rewrite Find).
   unfold code;cbn [op_instrs];rewrite Ops;apply fragment_reads;[exact V|].
   intros b d Member.
   apply forallb_forall with (x:=(b,d)) in Refs;[|exact Member];cbn [fst snd] in Refs.
   destruct (pointer_at c b d) as [a|] eqn:Ptr;[|discriminate].
   rewrite (base_value _ _ _ _ _ _ Reg (load_base_bound _ _ _ Member) Ptr),(Addrs _ _ Refs).
   apply Vector,Refs.
Qed.

Lemma exit_data loc l c next e last es live read s i :
 registers loc (Blocks.gpr c) s -> slots loc l live read -> (forall a t,In (Pop a t) es -> live a) ->
 transfer_recorded l c next e=Some(last,es) -> In i (exit_instrs e) ->
 forall nxt,Permissions.data_allowed read s nxt i.
Proof.
 intros Reg Slots Pops E Member nxt;pose proof (transfer_exit_shape _ _ _ _ _ E) as S;
 destruct S;cbn [exit_instrs] in Member;
 try contradiction;destruct Member as [<-|[]];try solve [intros a n []].
 all: cbn [transfer_recorded] in E;destruct (pointer_at c 4 0) as [a|] eqn:Ptr;[|discriminate];
   destruct (return_ok l a) eqn:Ok;[|discriminate];
   destruct (return_memory c a) as [word|] eqn:Stack;try discriminate;
   try match type of E with context [match word with _ => _ end] => destruct word;try discriminate end;
   injection E as _ <-;pose proof (Pops _ _ (or_introl eq_refl)) as Live;
   pose proof (Slots _ Ok Live) as S;pose proof (pointer_value _ _ _ RSP _ _ Reg Ptr) as R;
   rewrite Z.add_0_r,w64_small in R by apply w64_range;
   apply Permissions.span_checked in S as [Lo [Hi Bytes]];
   rewrite w64_small in R by (change (address_of loc a+8<=2^64) in Hi;lia);
   unfold Permissions.data_allowed;apply Permissions.single_span;rewrite R;apply Slots;assumption.
Qed.

Lemma exit_checked loc images p writes l s c next e last es live t :
 images_ok (code_base loc) images s -> BlockAccess.executable (G.executable p) (code_base loc) images ->
 rip s=w64(code_base loc+exit_offset next e) -> decoded images next e ->
 registers loc (Blocks.gpr c) s -> slots loc l live (G.readable p) -> (forall a tgt,In (Pop a tgt) es -> live a) ->
 transfer_recorded l c next e=Some(last,es) -> Step.run writes (length(exit_instrs e)) s=Some t ->
 G.run p writes (length(exit_instrs e)) s=Some t.
Proof.
 intros Im Text PC D Reg Slots Pops E Run.
 destruct e as [i|];[|exact Run].
 assert (Data:forall nxt,Permissions.data_allowed (G.readable p) s nxt i)
   by (eapply exit_data;[exact Reg|exact Slots|exact Pops|exact E|now left]).
 unfold decoded in D;cbn [exit_line option_map] in D.
 cbn [exit_instrs length G.run];rewrite (BlockAccess.fetched _ _ _ _ _ _ _ _ Im Text PC D (Data _)).
 cbn [exit_instrs length Step.run] in Run;rewrite (fetch_step _ _ _ _ _ _ _ Im PC D) in Run;exact Run.
Qed.

(* Attach read and fetch guarantees to the same run count and return state
   that arithmetic callers already consume. *)
(* A read from a return slot has a source: an incoming return word or an
   earlier push. Permission for a neighboring unused slot is unnecessary. *)
Lemma pop_source es : forall m a t,stack_reads m es -> In (Pop a t) es ->
 (exists v,m a=Some v) \/ exists v,In (Push a v) es.
Proof.
 induction es as [|event es IH];intros m a t Read Member;[contradiction|destruct Member as [Member|Member]].
 - subst event;left;exists t;exact (proj1 Read).
 - destruct (IH _ _ _ (proj2 Read) Member) as [[v Source]|[v Pushed]];[|right;exists v;now right].
   destruct event as [op|ptr word|ptr word];try (left;now exists v).
   cbn [update_slots] in Source;destruct (ptr_eq a ptr) eqn:E;[|left;now exists v].
   apply ptr_eq_true in E;subst ptr;right;exists word;now left.
Qed.

Definition pop_region loc c (written:Z->Prop) a :=
 (exists v,return_memory c a=Some v) \/ forall x,inside loc (ReturnSlot a) x -> written x.

Section Segment.
Variables (loc:placement) (l:layout) (raw:list Z) (writes:policy) (live:pointer->Prop).
Definition covers (p:G.permissions) :=
 BlockAccess.executable (G.executable p) (code_base loc) [(0,raw)] /\
 vectors loc l (G.readable p) /\ slots loc l live (G.readable p).
Record segment n s t : Prop := Segment {
 plain : Step.run writes n s=Some t;
 checked : forall p,covers p -> G.run p writes n s=Some t
}.
Lemma empty s : segment 0 s s.
Proof. constructor;reflexivity. Qed.
Lemma append n m s u t : segment n s u -> segment m u t -> segment (n+m) s t.
Proof.
 intros [A GuardA] [B GuardB];constructor;[eapply Policy.run_append;eassumption|].
 intros p C;eapply Permissions.run_append;[apply GuardA|apply GuardB];exact C.
Qed.
End Segment.

Arguments plain {loc l raw writes live n s t} _.
Arguments checked {loc l raw writes live n s t} _ _ _.

Definition in_regions (ranges:list(Z*Z)) x :=
 existsb (fun '(a,n)=>Permissions.within a n x) ranges.
Definition permissions loc (raw:list Z) ranges :=
 G.Permissions (Permissions.within (code_base loc) (Z.of_nat(length raw))) (in_regions ranges).

Lemma byte_region ranges base size x : In (base,size) ranges -> base<=x<base+size ->
 in_regions ranges x=true.
Proof.
 intros Member [Lo Hi];apply existsb_exists;exists (base,size);split;[exact Member|].
 unfold Permissions.within;cbn;apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];assumption.
Qed.
Lemma span_region ranges base size addr n : In (base,size) ranges -> 0<=base -> base+size<=2^64 ->
 base<=addr -> addr+Z.of_nat n<=base+size -> G.span_ok (in_regions ranges) addr n=true.
Proof.
 intros;apply Permissions.span_checked;split;[lia|split;[lia|intros j J;eapply byte_region;eassumption || lia]].
Qed.

Lemma covers_initial loc l raw c written ranges :
 vectors loc l (in_regions ranges) ->
 (forall a v,return_memory c a=Some v -> G.span_ok (in_regions ranges) (address_of loc a) 8=true) ->
 (forall x,written x -> 0<=x<2^64 /\ in_regions ranges x=true) ->
 covers loc l raw (pop_region loc c written) (permissions loc raw ranges).
Proof.
 intros V Incoming W;split.
 - intros a bs [E|[]] j J;injection E as <- <-;unfold G.executable,permissions,Permissions.within.
   rewrite Z.add_0_r,andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia.
 - split;[exact V|]. intros a _ [[v From]|All];[eapply Incoming;exact From|].
   assert (B:forall j,0<=j<8 -> 0<=address_of loc a+j<2^64 /\ in_regions ranges (address_of loc a+j)=true).
   { intros j J;apply W,All;change (address_of loc a<=address_of loc a+j<address_of loc a+8);lia. }
   pose proof (B 0 ltac:(lia)) as [Lo _];pose proof (B 7 ltac:(lia)) as [Hi _].
   apply Permissions.span_checked;split;[lia|split;[change (address_of loc a+8<=2^64);lia|]].
   intros j J;apply B;lia.
Qed.

Lemma vector_region ranges loc r n a : In (origin loc r,n) ranges -> fits64 (origin loc r) n ->
 vector_in r n a -> G.span_ok (in_regions ranges) (address_of loc a) 64=true.
Proof.
 destruct a as [region d];intros M [Lo Hi] [R [L [H _]]];unfold address_of;cbn [fst snd] in *;subst region.
 eapply span_region;[exact M|exact Lo|exact Hi|lia|change (origin loc r+d+64<=origin loc r+n);lia].
Qed.

Lemma single_return loc ranges (caller:pointer) :
 G.span_ok (in_regions ranges) (address_of loc caller) 8=true ->
 forall a v,(if ptr_eq a caller then Some Caller else None)=Some v ->
 G.span_ok (in_regions ranges) (address_of loc a) 8=true.
Proof.
 intros R a v;destruct (ptr_eq a caller) eqn:S;[|discriminate].
 apply ptr_eq_true in S;now subst a.
Qed.
