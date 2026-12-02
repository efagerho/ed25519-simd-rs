(* One window ends at the physical RET or the staging loop's back edge, on
   the core state the window reaches. Bytes the caller does not lend keep
   their entry values, RAX holds the scatter status and [values] describes
   this window's output bytes. After the first window the frame also
   protects the output bytes of all earlier descriptors. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Permissions Policy ByteRanges SysV.
From Ed25519Simd.VerifyBatch Require Import Policy.
From Ed25519Simd.VerifyBatch Require Return BatchWindow ChunkContext Image ScoredChunk.
Local Open Scope Z_scope.

Section Window.
Context {window:BatchWindow.t}.
Definition final_frame e (m:Z->Z) (abi:Prop):=match BatchWindow.first with O=>abi | S _=>abi /\ BatchWindow.saved e m end.
Definition returned e (t:State.state):=State.rip t=Bits.w64(State.load 8 e (Return.sp e)) /\
 State.reg t State.RSP=Return.sp e+8 /\ forall g,In g SysV.callee_saved -> State.reg t g=State.reg e g.
Definition next entry e (t:State.state):=State.rip t=Bits.w64(entry+VerifyBatch.Image.offset VerifyBatch.Image.Choose) /\
 State.reg t State.RSP=Rows.frame e /\ State.reg t State.R12=Z.of_nat(BatchWindow.remaining e-8) /\
 BatchWindow.saved_caller e t /\ ChunkContext.bindings e t.
Definition ended (values:(Z->Z)->Prop) entry e (t:State.state):=
 (forall x,~Return.writable e x -> State.byte t x=State.byte e x) /\ State.reg t State.RAX=1 /\ values (State.byte t) /\
 ((BatchWindow.remaining e<=8)%nat /\ final_frame e (State.byte t) (returned e t) \/
  (8<BatchWindow.remaining e)%nat /\ next entry e t).
(* A rejected window writes zero at each live output index. *)
Definition zero_results e (m:Z->Z):=forall j,(j<Nat.min (BatchWindow.remaining e) 8)%nat ->
 m(Return.output e+Z.of_nat(Scatter.position e (BatchWindow.first+j)))=0.

Definition finished pol bias pc e t:=ended (ScoredChunk.outputs pol e) (bias+pc) e t.

Definition result pol bias pc e s:=exists n t,
 Step.run (Return.store_policy e) n s=Some t /\ finished pol bias pc e t.

Lemma prefix pol bias pc e n s t : Step.run (Return.store_policy e) n s=Some t ->
 result pol bias pc e t -> result pol bias pc e s.
Proof.
 intros First (k & u & Rest & End);exists (n+k)%nat,u;split;[eapply Policy.run_append;eassumption|exact End].
Qed.

Lemma ended_map (before after:(Z->Z)->Prop) entry e t : (forall m,before m -> after m) ->
 ended before entry e t -> ended after entry e t.
Proof. intros F (Kept & AX & V & Rest);exact (conj Kept (conj AX (conj (F _ V) Rest))). Qed.

Lemma final_abi e m abi : final_frame e m abi -> abi.
Proof. unfold final_frame;destruct BatchWindow.first;tauto. Qed.

Lemma rejected_outputs pol entry e t :
 (forall j,(j<8)%nat -> (j<BatchWindow.remaining e)%nat ->
   ~signature_accepts pol (read_input (State.byte e) (State.reg e State.RDI) (BatchWindow.row e j))) ->
 ended (zero_results e) entry e t -> ended (ScoredChunk.outputs pol e) entry e t.
Proof.
 intros None;apply ended_map;intros m Zeros j J;exists false;split;[apply Zeros,J|split;[discriminate|]].
 pose proof (None j ltac:(lia) ltac:(lia)) as Bad;now rewrite BatchWindow.own_row in Bad by lia.
Qed.

Lemma rejected pol bias pc e perm s :
 (exists n t,Machine.core.Access.run perm (Return.store_policy e) n s=Some t /\ ended (zero_results e) (bias+pc) e t) ->
 (forall j,(j<8)%nat -> (j<BatchWindow.remaining e)%nat ->
   ~signature_accepts pol (read_input (State.byte e) (State.reg e State.RDI) (BatchWindow.row e j))) ->
 result pol bias pc e s.
Proof.
 intros (n & t & Run & End) None;exists n,t;split;[exact (Permissions.run_erases _ _ _ _ _ Run)|].
 now apply rejected_outputs.
Qed.
End Window.

