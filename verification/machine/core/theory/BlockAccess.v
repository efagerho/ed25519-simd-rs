(* Each operand is checked on the live state at its instruction. The same
   decoded block can run under any permission that covers its image bytes
   and those operands, including at a branch, CALL, POP or RET. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Decode Step.
From Machine.core.theory Require Import Basics Reads Program Images BlockWalk.
From Machine.core.theory Require Permissions.
Import ListNotations. Local Open Scope Z_scope.
Module G := Machine.core.Access.

Definition executable fetch_ok slide (images:list image) := forall base bs,
 In (base,bs) images -> forall k,(k<length bs)%nat -> fetch_ok (slide+base+Z.of_nat k)=true.

Lemma one_executable {allow origin raw} :
 (forall j,(j<length raw)%nat -> allow (origin+Z.of_nat j)=true) ->
 executable allow origin [(0,raw)].
Proof. intros X a bs [Eq|[]];injection Eq as <- <-;now rewrite Z.add_0_r. Qed.

Lemma fetched p writes slide images off n i s :
 images_ok slide images s -> executable (G.executable p) slide images ->
 rip s=w64(slide+off) -> fetch images off=Some(n,i) ->
 Permissions.data_allowed (G.readable p) s (slide+off+Z.of_nat n) i ->
 G.step p writes s=exec writes i (slide+off+Z.of_nat n) s.
Proof.
 intros Im Text PC F Data. unfold fetch in F.
 destruct (find (within off) images) as [[a bs]|] eqn:Fd;[|discriminate].
 destruct (find_in _ _ _ Fd) as [Member Inside].
 unfold within in Inside;cbn [fst snd] in Inside;apply andb_true_iff in Inside as [Lo Hi].
 apply Z.leb_le in Lo;apply Z.ltb_lt in Hi.
 destruct (Im a bs Member) as [Map [Start End]].
 set (k:=Z.to_nat(off-a)) in F.
 assert (K:Z.of_nat k=off-a) by (unfold k;lia).
 assert (At:rip s=slide+off) by (rewrite PC;apply w64_small;lia).
 assert (D:decode(skipn k bs)=Some(n,i)).
 { replace (skipn k bs) with (firstn 15 (skipn k bs)++skipn 15 (skipn k bs)) by apply firstn_skipn.
   now rewrite (decode_app _ _ _ F). }
 destruct (decode_sound _ _ _ F) as [Good [N Bytes]].
 pose proof (RoundTrip.encode_length i Good) as [Pos Short].
 assert (Fits:(k+n<=length bs)%nat).
 { apply (f_equal (@length Z)) in Bytes;rewrite !length_firstn,length_skipn in Bytes;lia. }
 assert (Live:decode(window s)=Some(n,i)).
 { eapply (decode_loaded s (slide+a) bs k);[exact Map|lia|exact D|lia]. }
 unfold G.step;rewrite Live. assert (OK:G.permitted p s n i=true).
 { unfold G.permitted;rewrite At,andb_true_iff;split.
   - apply Permissions.span_checked;split;[lia|split;[lia|]];intros j J.
     replace (slide+off+Z.of_nat j) with (slide+a+Z.of_nat(k+j)) by (rewrite Nat2Z.inj_add;lia).
     apply Text with (bs:=bs);[exact Member|lia].
   - apply forallb_forall;intros [addr width] Member';apply Data,Member'. }
 now rewrite OK,At.
Qed.

(* The caller chooses what must hold at the end of the decoded block. *)
Fixpoint checks read writes slide off (code:list BlockWalk.instruction) s (post:state->Prop) : Prop :=
 match code with []=>post s | (n,i)::tail=>
 let next:=slide+off+Z.of_nat n in Permissions.data_allowed read s next i /\
 forall u,exec writes i next s=Some u -> checks read writes slide (off+Z.of_nat n) tail u post end.

Definition reads read writes slide off code s := checks read writes slide off code s (fun _=>True).

(* Transport a register or memory invariant across one successful instruction.
   The remaining instructions need only the chosen postcondition. *)
Lemma follow read pol o off width instr rest (pre post:state->Prop) s :
 pre s -> (forall c,pre c -> Permissions.data_allowed read c (o+off+Z.of_nat width) instr) ->
 (forall c t,pre c -> Step.exec pol instr (o+off+Z.of_nat width) c=Some t -> post t) ->
 (forall t,post t -> reads read pol o (off+Z.of_nat width) rest t) ->
 reads read pol o off ((width,instr)::rest) s.
Proof. intros P Data Update Tail;split;[now apply Data|intros t E;apply Tail,(Update s t P E)]. Qed.

(* Carry only the pointer needed by the next load across a successful
   instruction. The saved words, vectors and flags stay in the live CPU. *)
Lemma follow_register read pol origin off n i ops c src dst value :
 State.reg c src=value -> Permissions.data_allowed read c (origin+off+Z.of_nat n) i ->
 (forall u,Step.exec pol i (origin+off+Z.of_nat n) c=Some u -> State.reg u dst=State.reg c src) ->
 (forall u,State.reg u dst=value -> reads read pol origin (off+Z.of_nat n) ops u) ->
 reads read pol origin off ((n,i)::ops) c.
Proof. intros Ptr Data Keep Rest;split;[exact Data|intros u E;apply Rest;now rewrite (Keep _ E)]. Qed.

Lemma add_rsp_reads read pol origin off width imm form ops c sp :
 State.reg c State.RSP=sp -> 0<=sp+imm<2^64 ->
 (forall u,State.reg u State.RSP=sp+imm -> reads read pol origin (off+Z.of_nat width) ops u) ->
 reads read pol origin off ((width,ALUri Add W64 RSP imm form)::ops) c.
Proof.
 intros Ptr Range Tail;split;[intros ? ? []|intros u E;apply Policy.some_inj in E;subst u;apply Tail].
 rewrite Reads.reg_with_pc,Reads.reg_set_flags;cbn [Step.writes_result];rewrite Reads.reg_set_reg_same.
 change (w64((reg c RSP mod 2^64+imm mod 2^64) mod 2^64)=sp+imm).
 rewrite <-Z.add_mod by lia;unfold w64;rewrite Z.mod_mod by lia;now rewrite Ptr,Z.mod_small by exact Range.
Qed.

(* Retain only the architectural stack pointer at each POP. Keeping the
   loaded values would duplicate the entire preceding state at every pop. *)
Lemma pop_reads read pol slide off width dst ops c sp :
 dst<>State.RSP -> State.reg c State.RSP=sp -> 0<=sp+8<2^64 ->
 G.span_ok read sp 8=true ->
 (forall u, State.reg u State.RSP=sp+8 -> reads read pol slide (off+Z.of_nat width) ops u) ->
 reads read pol slide off ((width,Instr.POP dst)::ops) c.
Proof.
 intros D SP Fit Slot Tail;split.
 - unfold Permissions.data_allowed;cbn [G.operand_reads];apply Permissions.single_span;now rewrite SP.
 - intros u E;apply Policy.some_inj in E;subst u;apply Tail.
   rewrite Reads.reg_with_pc,Reads.reg_set_reg_other by congruence.
   now rewrite Reads.reg_set_reg_same,Basics.w64_idem,SP,Basics.w64_small by exact Fit.
Qed.

(* Check each instruction against one architectural invariant. This keeps
   a buffer pointer in scope without expanding preceding vector or stack
   updates into the proof of every subsequent read. *)
Lemma invariant_cons read writes origin off width i ops (P post:state->Prop) :
 (forall s,P s -> Permissions.data_allowed read s (origin+off+Z.of_nat width) i) ->
 (forall s t,P s -> exec writes i (origin+off+Z.of_nat width) s=Some t -> P t) ->
 (forall t,P t -> checks read writes origin (off+Z.of_nat width) ops t post) ->
 forall s,P s -> checks read writes origin off ((width,i)::ops) s post.
Proof. intros Data Keep Rest s H;split;[now apply Data|intros t E;apply Rest,(Keep _ _ H E)]. Qed.

(* Invert a successful update after discharging its alignment or store check. *)
Ltac successful E :=
 cbn [Step.exec State.store Nat.eqb] in E;
 repeat lazymatch type of E with
 | (if ?b then _ else _)=Some _=>destruct b;[try discriminate|try discriminate]
 | context [State.store _ _ _ _ _]=>unfold State.store in E
 | context [option_map _ (if ?b then _ else _)]=>destruct b;cbn [option_map] in E;try discriminate
 end;
 injection E as <-.

Ltac invariant_operands data keep :=
 repeat (apply invariant_cons;[solve [data]|solve [keep]|]);intros;exact I.

Lemma without_reads code : Forall (fun ni=>forall s next,G.operand_reads s (snd ni) next=[]) code ->
 forall read writes slide off s, reads read writes slide off code s.
Proof.
 induction 1 as [|[n i] tail NoneReads Rest IH]; intros; [exact I|].
 split; [intros a size; rewrite (NoneReads s); contradiction|intros; apply IH].
Qed.

Theorem execute_post p writes slide images budget post : readonly slide images writes ->
 executable (G.executable p) slide images -> forall off code s t,
 images_ok slide images s -> decode_block budget images off=Some code ->
 checks (G.readable p) writes slide off code s post ->
 execute writes slide off code s=Some t -> G.run p writes (length code) s=Some t /\ post t.
Proof.
 intros RO Text;induction budget as [|k IH];intros off code s t Im D Read Exec.
 - injection D as <-;injection Exec as <-;auto.
 - cbn [decode_block] in D;destruct (fetch images off) as [[n i]|] eqn:F;[|discriminate].
   destruct (transfer i) eqn:Branch.
   + injection D as <-. cbn [execute] in Exec;destruct (rip s=?w64(slide+off)) eqn:PC;[|discriminate].
     apply Z.eqb_eq in PC. cbn [length G.run].
     rewrite (fetched _ _ _ _ _ _ _ _ Im Text PC F (proj1 Read)).
     destruct (exec writes i _ s) as [u|] eqn:One;[|discriminate].
     injection Exec as <-;split;[reflexivity|exact (proj2 Read _ One)].
   + destruct (decode_block k images (off+Z.of_nat n)) as [tail|] eqn:Tail;[|discriminate].
     injection D as <-. cbn [execute] in Exec;destruct (rip s=?w64(slide+off)) eqn:PC;[|discriminate].
     apply Z.eqb_eq in PC. destruct Read as [Data Rest];cbn [length G.run].
     pose proof (fetched p writes _ _ _ _ _ _ Im Text PC F Data) as One;rewrite One.
     destruct (exec writes i _ s) as [u|] eqn:E;[|discriminate].
     eapply IH;[|exact Tail|exact (Rest _ eq_refl)|exact Exec].
     eapply (images_after _ _ _ 1 s u RO Im);cbn [Step.run];now rewrite (fetch_step _ _ _ _ _ _ _ Im PC F),E.
Qed.

Corollary execute_checked p writes slide images budget :
 readonly slide images writes -> executable (G.executable p) slide images -> forall off code s t,
 images_ok slide images s -> decode_block budget images off=Some code ->
 reads (G.readable p) writes slide off code s ->
 execute writes slide off code s=Some t -> G.run p writes (length code) s=Some t.
Proof. intros RO Text off code s t Map D Read Exec;exact (proj1 (execute_post _ _ _ _ _ _ RO Text _ _ _ _ Map D Read Exec)). Qed.

Corollary run_checked p writes slide images budget off code s t :
 readonly slide images writes -> executable (G.executable p) slide images ->
 images_ok slide images s -> rip s=w64(slide+off) ->
 decode_block budget images off=Some code -> reads (G.readable p) writes slide off code s ->
 Step.run writes (length code) s=Some t -> G.run p writes (length code) s=Some t.
Proof.
 intros RO Text Map PC Dec Read Run.
 eapply execute_checked; [exact RO|exact Text|exact Map|exact Dec|exact Read|].
 eapply execute_complete; eassumption.
Qed.

(* The decoder determines the instructions of a fixed-size block. Its
   operand precondition is evaluated on the live state at each instruction. *)
Definition block_contract perm writes origin bs off n (pre post:state->Prop) := exists ops,
 decode_block n [(0,bs)] off=Some ops /\ length ops=n /\
 forall c,pre c -> checks (G.readable perm) writes origin off ops c post.

Definition operands perm writes origin bs off n pre :=
 block_contract perm writes origin bs off n pre (fun _=>True).

Lemma run_symbol_post perm writes origin bs off n pre post s t :
 loaded s origin bs -> (0<=origin /\ origin+Z.of_nat(length bs)<=2^64) ->
 (forall j,(j<length bs)%nat -> writable writes (origin+Z.of_nat j)=false) ->
 (forall j,(j<length bs)%nat -> G.executable perm (origin+Z.of_nat j)=true) ->
 block_contract perm writes origin bs off n pre post -> rip s=w64(origin+off) -> pre s ->
 Step.run writes n s=Some t -> G.run perm writes n s=Some t /\ post t.
Proof.
 intros Map Fit RO X (ops & Dec & <- & Data) PC Pre Run.
 pose proof (one_image _ _ Map Fit) as Image.
 eapply (execute_post _ _ _ _ _ _ (one_readonly RO) (one_executable X) _ _ _ _ Image Dec (Data _ Pre)).
 eapply execute_complete;[exact (one_readonly RO)|exact Image|exact PC|exact Dec|exact Run].
Qed.

Corollary image_block perm writes slide images a bs off n pre post s t :
 readonly slide images writes -> executable (G.executable perm) slide images ->
 In (a,bs) images -> images_ok slide images s ->
 block_contract perm writes (slide+a) bs off n pre post -> rip s=w64(slide+a+off) -> pre s ->
 Step.run writes n s=Some t -> G.run perm writes n s=Some t /\ post t.
Proof.
 intros RO X Im Map;apply run_symbol_post;[exact (proj1(Map _ _ Im))|
   exact (proj2(Map _ _ Im))|exact (RO _ _ Im)|exact (X _ _ Im)].
Qed.

Lemma run_symbol perm writes origin bs off n pre s t :
 loaded s origin bs -> (0<=origin /\ origin+Z.of_nat(length bs)<=2^64) ->
 (forall j,(j<length bs)%nat -> writable writes (origin+Z.of_nat j)=false) ->
 (forall j,(j<length bs)%nat -> G.executable perm (origin+Z.of_nat j)=true) ->
 operands perm writes origin bs off n pre -> rip s=w64(origin+off) -> pre s ->
 Step.run writes n s=Some t -> G.run perm writes n s=Some t.
Proof.
 intros Map Fit RO X Data PC Pre Run;exact (proj1 (run_symbol_post _ _ _ _ _ _ _ _ _ _ Map Fit RO X Data PC Pre Run)).
Qed.

(* A relocatable image can use a closed template to compute the block.
   The resulting certificate still checks the decode against the live bytes. *)
Ltac decode_operands_from sample certify :=
 try unfold operands;
 lazymatch goal with |- block_contract _ _ _ _ ?off ?n _ _ =>
   let decoded:=eval vm_compute in (decode_block n [(0,sample)] off) in
   lazymatch decoded with Some ?ops=>exists ops;split;[solve [certify]|split;[reflexivity|]]
   | None=>fail "incomplete instruction block" end
 end.

Ltac decode_operands :=
 try unfold operands;
 lazymatch goal with |- block_contract _ _ _ ?bs _ _ _ _ =>
   decode_operands_from bs ltac:(vm_compute;reflexivity)
 end.

(* A read-only literal can share a symbol with executable instructions. Check
   its eight bytes against the same relocated image used by the decoder. *)
Definition image_byte slide images x := existsb (within (x-slide)) images.
Lemma image_member slide images a bs x : In (a,bs) images ->
 slide+a<=x<slide+a+Z.of_nat(length bs) -> image_byte slide images x=true.
Proof.
 intros Member X;apply existsb_exists;exists (a,bs);split;[exact Member|].
 unfold within;cbn [fst snd];apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia.
Qed.
Lemma mapped_executable slide images : executable (image_byte slide images) slide images.
Proof. intros a bs Member j J;eapply image_member;[exact Member|lia]. Qed.
Lemma literal_span slide images s off z : images_ok slide images s -> literal images off=Some z ->
 G.span_ok (image_byte slide images) (w64(slide+off)) 8=true.
Proof.
 intros Im Lit;unfold literal in Lit;destruct (find _ images) as [[a bs]|] eqn:F;[|discriminate].
 destruct (find_in _ _ _ F) as [Member Ends];apply andb_true_iff in Ends as [First Last].
 unfold within in First,Last;cbn [fst snd] in First,Last;apply andb_true_iff in First as [Lo _];
   apply andb_true_iff in Last as [_ Hi];apply Z.leb_le in Lo;apply Z.ltb_lt in Hi.
 destruct (Im _ _ Member) as [_ [Start End]];rewrite w64_small by lia.
 apply Permissions.span_checked;split;[lia|split;[change (slide+off+8<=2^64);lia|]].
 intros j J;eapply image_member;[exact Member|lia].
Qed.

(* A successful raw run identifies the real caller state. Compose checks
   on that same run, carrying only the postcondition the next block needs. *)
Definition fragment perm writes slide images n (pre post:State.state->Prop) :=
 forall s t,images_ok slide images s -> pre s -> Step.run writes n s=Some t ->
 G.run perm writes n s=Some t /\ post t.

Lemma compose perm writes slide images n m pre mid post : readonly slide images writes ->
 fragment perm writes slide images n pre mid -> fragment perm writes slide images m mid post ->
 fragment perm writes slide images (n+m) pre post.
Proof.
 intros RO First Last s t Map Start Run;destruct (Policy.run_prefix writes m n s t Run) as (u & Prefix & Tail).
 destruct (First s u Map Start Prefix) as [A M].
 destruct (Last u t (images_after _ _ _ _ _ _ RO Map Prefix) M Tail) as [B Q].
 split;[exact (Permissions.run_append _ _ _ _ _ _ _ A B)|exact Q].
Qed.

Lemma symbol_fragment perm writes slide images a bs off n pre post :
 readonly slide images writes -> executable (G.executable perm) slide images -> In (a,bs) images ->
 block_contract perm writes (slide+a) bs off n pre post ->
 fragment perm writes slide images n (fun s=>State.rip s=Bits.w64(slide+a+off) /\ pre s) post.
Proof. intros RO X Mem Block s t Map [PC P];exact (image_block _ _ _ _ _ _ _ _ _ _ _ _ RO X Mem Map Block PC P). Qed.

(* A register-and-store block may fetch the symbol and read no data. *)
Definition text_only origin (bs:list Z) :=
 G.Permissions (Permissions.within origin (Z.of_nat(length bs))) (fun _=>false).

Lemma text_executable origin bs j : (j<length bs)%nat ->
 G.executable (text_only origin bs) (origin+Z.of_nat j)=true.
Proof. intros J;apply Permissions.within_spec;lia. Qed.

(* TEST r,r followed by JE may end a translated block. Both widths and
   both encodings of the jump use the actual fall-through and preserve GPRs. *)
Lemma test_fallthrough read writes origin off n m w g short rel s (post:state->Prop) :
 trunc (width_bits w) (reg s g)<>0 ->
 (forall t,rip t=w64(origin+(off+Z.of_nat n)+Z.of_nat m) -> (forall r,reg t r=reg s r) -> post t) ->
 checks read writes origin off [(n,TESTrr w g g);(m,JCC CondE short rel)] s post.
Proof.
 intros Nonzero End;split;[intros ? ? []|intros u Test];successful Test.
 split;[intros ? ? []|intros t Branch].
 cbn [exec holds] in Branch;rewrite Reads.zf_with_pc,Reads.zf_set_flags,Z.land_diag,
   (proj2 (Z.eqb_neq _ _) Nonzero) in Branch;injection Branch as <-;apply End;reflexivity.
Qed.

(* A counted loop can finish at a different RIP when its counter reaches
   zero. Each iteration establishes the next value of the same invariant. *)
Lemma repeat_fragment perm writes slide images width (inv:nat->state->Prop) count :
 readonly slide images writes ->
 (forall k,(k<count)%nat -> fragment perm writes slide images width (inv (S k)) (inv k)) ->
 fragment perm writes slide images (count*width) (inv count) (inv O).
Proof.
 intros RO;induction count as [|n IH];intros Body.
 - intros s t Map I E;injection E as <-;auto.
 - cbn [Nat.mul];eapply compose;[exact RO|apply Body;lia|apply IH;intros;apply Body;lia].
Qed.
