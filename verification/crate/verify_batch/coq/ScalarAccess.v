(* From the preparation entry through S recoding, the only external data
   loads are the high halves of the signatures selected for this window. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds.
From Machine.core Require State Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess BlockWalk Policy Reads.
From Ed25519Simd.VerifyBatch Require Import Return BatchScalar.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Module S:=SignatureScalar.Audit.

Definition wrappers pol:=match pol with
 | Equations.Zip215=>[(PrepareNative.common,PrepareChunk.CommonBytes.symbol_bytes)] end.
Definition glue pol bias e:=G.Permissions (BlockAccess.image_byte bias (wrappers pol))
 (Permissions.within (Rows.frame e+576) 64).

Section Window.
Context {window:BatchWindow.t}.
Definition callee pol bias e:=let top:=common_top pol e in
 G.Permissions (Permissions.within (bias+PrepareNative.scalar) scalar_size)
 (fun x=>Permissions.within (top-104) 64 x ||
    existsb (fun j=>Permissions.within (ScalarReject.sig_ptr e (BatchWindow.row e j)+32) 32 x) (seq 0 8) ||
    Permissions.within (bias+SignatureScalar.OrderBytes.address) 32 x || Permissions.within (top-112) 8 x).
Definition permissions pol bias e:=Permissions.join (glue pol bias e) (callee pol bias e).

Lemma callee_reads pol bias e child :
 scalar_site pol bias e child -> ScalarInputs.borrowed e -> (0<BatchWindow.remaining e)%nat ->
 forall x,G.readable (S.access (machine child) (bias+PrepareNative.scalar) scalar_code
    (bias+SignatureScalar.OrderBytes.address)) x=G.readable (callee pol bias e) x.
Proof.
 intros [_ Src SP _ _ _ Ptr] Borrow Live x;cbn [S.access callee G.readable];unfold S.inputs_readable.
 assert (Same:forall j,(j<8)%nat -> S.ptr (machine child) j=ScalarReject.sig_ptr e (BatchWindow.row e j)+32).
 { intros j J;rewrite Ptr by exact J;destruct (Borrow _ (BatchWindow.live_row e j Live)) as [[Lo Hi] _].
   rewrite Basics.w64_small by lia;ring. }
 rewrite Src,SP;do 3 f_equal.
 apply Bool.eq_true_iff_eq;split;intro H;apply existsb_exists in H as (j & J & H);
   apply existsb_exists;exists j;split;[exact J| |exact J|];apply in_seq in J.
 - now rewrite Same in H by lia.
 - now rewrite Same by lia.
Qed.
End Window.

Lemma common_reads pol bias e : placement e ->
 BlockAccess.operands (glue pol bias e) (store_policy e) (bias+PrepareNative.common)
   PrepareChunk.CommonBytes.symbol_bytes 0 17 (fun c=>State.reg c State.RSI=Rows.frame e+512).
Proof.
 intro P;BlockAccess.decode_operands;intros c Ptr.
 (* The five PUSHes can fault on a denied store. On success the source
    pointer survives in RSI until VPADDQ reads the eight staged pointers. *)
 do 12 (eapply BlockAccess.follow_register with (src:=State.RSI) (dst:=State.RSI);
   [exact Ptr|intros ? ? []|
    let u:=fresh in let E:=fresh in intros u E;cbn [Step.exec Step.writes_result] in E;
    try (unfold State.store in E;destruct (State.permitted _ _ _);[|discriminate]);
    apply Policy.some_inj in E;subst u;reflexivity
   |clear Ptr;intros ? Ptr]).
 split.
 - unfold Permissions.data_allowed;cbn [G.operand_reads];apply Permissions.single_span;unfold Step.ea;
   cbn [Instr.tuple Step.disp_value];rewrite Ptr.
   destruct (stack_ok _ P) as [[Lo Hi] _];set(f:=Rows.frame e).
   assert (Fit:0<=f /\ f+960<2^64) by (unfold f,Rows.frame,sp in *;lia).
   change (G.span_ok (Permissions.within (f+576) 64) (Bits.w64 (f+512+0+1*64)) 64=true).
   rewrite Basics.w64_small by lia;apply Permissions.span_within;cbn [Z.of_nat];lia.
 - intros;apply BlockAccess.without_reads;repeat constructor.
Qed.
