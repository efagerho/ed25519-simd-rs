(* Feed the eight original chaining words from the stack into the eight
   working registers. The resulting registers are the SHA-512 compression. *)
From Coq Require Import ZArith NArith List Bool Lia.
From Machine Require sym.assembly.VectorMoves.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Program StraightLine Policy BlockWalk.
From Ed25519Simd.Sha512Challenge Require VectorRows.
Import VectorRows (frame, trans_frame).
From SHA512 Require Import Spec Compression.
From Ed25519Simd.Sha512Challenge Require Import Rounds Image CoreRounds CoreCompression.
From Ed25519Simd.Sha512Challenge Require Block.
Import ListNotations. Local Open Scope Z_scope.

Definition instruction i := VBIN VPADDQ (16+i) 0 false (16+i) (VMem (Image.at_ 4 (64*Z.of_nat i))).
Definition ops := seq 0 8.
Definition bytes := StraightLine.bytes instruction ops.
Definition offset := round_off false 16.
Definition linked_feed code := (offset+length bytes<=length code)%nat /\
 firstn (length bytes)(skipn offset code)=bytes.
Definition row s i := w64(reg s RSP+64*Z.of_nat i).
Definition saved s i j := load 8 s (row s i+8*Z.of_nat j).
Definition update s (m:nat->nat->Z) i z j :=
 if Nat.eqb z (16+i) then w64(m (16+i)%nat j+saved s i j) else m z j.
Definition tracks s (m:nat->nat->Z) u := frame s u /\ forall z j,lane u z j=m z j.
Definition accept i := (i<?8)%nat && valid (instruction i).

Lemma address i s next : (i<8)%nat -> ea s 64 next (Image.at_ 4 (64*Z.of_nat i))=row s i.
Proof.
 intro I;unfold Image.at_,VectorMoves.core_mem,ea,row.
 rewrite Z.add_0_r,disp_value_for by lia;reflexivity.
Qed.

Lemma add_row s i m u next : accept i=true -> tracks s m u ->
 exists v, exec readonly (instruction i) next u=Some v /\ rip v=w64 next /\ (forall a,byte v a=byte u a) /\
 frame u v /\ tracks s (update s m i) v.
Proof.
 unfold accept;rewrite andb_true_iff,Nat.ltb_lt;intros [I _] [F L].
 cbn [instruction exec];eexists;split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]].
 - repeat split;reflexivity.
 - split;[exact F|]. intros z j;rewrite lane_with_pc,lane_set_vec.
   unfold update;destruct (Nat.eqb_spec z (16+i)) as [->|];[|apply L].
   change (w64(w64(lane u (16+i)%nat j+vload u (ea u 64 next (Image.at_ 4 (64*Z.of_nat i))) j))=w64(m (16+i)%nat j+saved s i j)).
   rewrite w64_idem,address by exact I;unfold vload,saved,row.
   destruct F as [G [M _]]. rewrite G,(load_ext 8 u s _ (fun _ _=>M _)),L;reflexivity.
Qed.

Lemma writes_row s r j : (r<8)%nat ->
 fold_left (update s) ops (lane s) (16+r)%nat j=w64(lane s (16+r)%nat j+saved s r j).
Proof. do 8 (destruct r;[intros;reflexivity|]);lia. Qed.

Definition feed_permissions code a stack :=
 G.Permissions (GA.within a (Z.of_nat(length (A:=Z) code))) (GA.within stack 512).

Local Lemma feed_access s : reg s RSP+512<=2^64 ->
 forall i m u next,In i ops -> accept i=true -> tracks s m u ->
 GA.data_allowed (GA.within (reg s RSP) 512) u next (instruction i).
Proof.
 intros Room i m u next _ Good [[Gprs _] _];apply andb_true_iff in Good as [I _];apply Nat.ltb_lt in I.
 intros a n [[= <- <-]|[]].
 change (G.span_ok (GA.within (reg s RSP) 512) (ea u 64 next (Image.at_ 4 (64*Z.of_nat i))) 64=true).
 rewrite address by exact I;unfold row;rewrite Gprs;pose proof(reg_range s RSP).
 rewrite w64_small by lia;apply GA.span_within;change (Z.of_nat 64) with 64;lia.
Qed.

Lemma feed_block code a s : linked_feed code -> Program.loaded s a code ->
 0<=a -> a+Z.of_nat(length code)<=2^64 -> rip s=w64(a+Z.of_nat offset) ->
 reg s RSP+512<=2^64 ->
 exists u,G.run (feed_permissions code a (reg s RSP)) readonly 8 s=Some u /\ rip u=w64(a+Z.of_nat(offset+length bytes)) /\ frame s u /\
 forall r j,(r<8)%nat -> lane u (16+r)%nat j=w64(lane s (16+r)%nat j+saved s r j).
Proof.
 intros [Room Words] Map Lo Hi PC Stack.
 assert (M:Program.loaded s (a+Z.of_nat offset) bytes).
 { exact (loaded_slice _ _ _ _ _ Map Room Words). }
 destruct (StraightLine.read_only_checked instruction (update s) (tracks s) frame accept readonly
   ltac:(intro;repeat split;reflexivity) trans_frame
   ltac:(intros i A;apply andb_true_iff in A;exact (proj2 A))
   (add_row s) (feed_permissions code a (reg s RSP)) ops (feed_access s Stack) (lane s) s (a+Z.of_nat offset)
   ltac:(vm_compute;reflexivity) ltac:(split;[repeat split;reflexivity|reflexivity])
   M ltac:(lia) ltac:(change (a+Z.of_nat offset+Z.of_nat(length bytes)<=2^64);lia) PC
   ltac:(intros j J;change (j<length bytes)%nat in J;unfold feed_permissions,GA.within;cbn [G.executable];
     apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia))
   as [u [Run [Frame [End [_ L]]]]].
 exists u;split;[exact Run|split].
 - rewrite End,Nat2Z.inj_add;fold bytes;f_equal;ring.
 - split;[exact Frame|intros r j R;rewrite L;apply writes_row,R].
Qed.

Definition stack_words s initial := forall j r,(j<8)%nat -> (r<8)%nat ->
 saved s r j=Z.of_N(nth r (Block.spill (initial j)) 0%N).

Definition permissions (code:list Z) base table stack := G.Permissions
 (GA.within base (Z.of_nat(length code))) (fun x=>GA.within table 640 x || GA.within stack 512 x).

Definition native pc code ro literal := forall origin s initial blocks,
 let a:=origin+pc in Program.loaded s a code -> 0<=a -> a+Z.of_nat(length code)<=2^64 ->
 0<=origin+ro -> origin+ro+Z.of_nat(length literal)<=2^64 -> Program.loaded s (origin+ro) literal ->
 reg s R10=origin+ro+192 -> reg s RDX=origin+ro+704 -> rip s=w64(a+Z.of_nat(round_off true 0)) ->
 (forall j,(j<8)%nat -> agrees 0 s j (Block.load_regs (initial j) (blocks j))) ->
 reg s RSP+512<=2^64 -> stack_words s initial ->
 exists n u,G.run (permissions code a (origin+ro+192) (reg s RSP)) readonly n s=Some u /\ rip u=w64(a+Z.of_nat(offset+length bytes)) /\ CoreCompression.preserves s u /\
 forall j,(j<8)%nat -> view 80 (input u j)=Spec.compress (initial j) (blocks j).

Theorem checked pc code ro literal : CoreCompression.native_compression pc code ro literal ->
 linked_feed code -> native pc code ro literal.
Proof.
 intros Compression Link origin s initial blocks a Map Lo Hi Pos End ROM P R PC L Room Stack.
 destruct (Compression origin s initial blocks Map Lo Hi Pos End ROM P R PC L) as [n [v [Rounds [At [Kept Math]]]]].
 pose proof (proj2(proj2 Kept) RSP ltac:(discriminate)) as SP.
 pose proof (proj1 Kept) as M.
 assert (Read:forall b,load 8 v b=load 8 s b) by (intro b;apply load_ext;intros;apply M).
 assert (Live:Program.loaded v a code) by (intros k K;rewrite M;apply Map,K).
 destruct (feed_block _ _ _ Link Live Lo Hi At ltac:(lia)) as [u [Feed [IP [Frame Words]]]].
 exists (n+8)%nat,u;split.
 - eapply GA.run_append.
   + eapply (GA.run_weaken_reads _ (GA.within (origin+ro+192) 640));[intros x H;now rewrite H|exact Rounds].
   + rewrite SP in Feed;eapply (GA.run_weaken_reads _ (GA.within (reg s RSP) 512));[intros x H;now rewrite H,orb_true_r|exact Feed].
 - split;[exact IP|split].

   + exact (CoreCompression.preserves_trans _ _ _ Kept (CoreCompression.frame_preserves _ _ Frame)).
   + intros j J.
 rewrite <- (Math j J).
 assert (Each:forall i,(i<8)%nat -> input u j (16+i)%nat=
   add64 (input v j (16+i)%nat) (nth i (Block.spill (initial j)) 0%N)).
 { intros i I;apply N2Z.inj. unfold input at 1. rewrite Z2N.id by apply (proj1 (w64_range _)).
   rewrite Words by exact I.
   assert (Saved:saved v i j=saved s i j) by (unfold saved,row;now rewrite SP,Read).
   rewrite Saved,Stack by assumption. unfold add64;rewrite CoreRounds.word_N,N2Z.inj_add.
   unfold input;rewrite Z2N.id by apply (proj1 (w64_range _));reflexivity. }
 unfold view,Block.feed;cbn [Spec.a Spec.b Spec.c Spec.d Spec.e Spec.f Spec.g Spec.h].
 f_equal;first [exact (Each 0%nat ltac:(lia))|exact (Each 1%nat ltac:(lia))|
 exact (Each 2%nat ltac:(lia))|exact (Each 3%nat ltac:(lia))|exact (Each 4%nat ltac:(lia))|
 exact (Each 5%nat ltac:(lia))|exact (Each 6%nat ltac:(lia))|exact (Each 7%nat ltac:(lia))].
Qed.
