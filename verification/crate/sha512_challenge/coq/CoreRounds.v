(* The SHA-512 round and schedule evaluator on the linked core machine. *)
From Coq Require Import ZArith NArith List Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics BitWords StraightLine Reads Memory.
From Machine.core.theory Require Permissions.
From Ed25519Simd.Sha512Challenge Require VectorRows.
Module G := Machine.core.Access.
Module GA := Machine.core.theory.Permissions.
Import VectorRows (frame, trans_frame).
From SHA512 Require Import Spec Compression.
From Ed25519Simd.Sha512Challenge Require Import Rounds Image.
Import ListNotations. Local Open Scope Z_scope.

Local Lemma shr_N x n : Z.of_N (N.shiftr x n)=Z.shiftr (Z.of_N x) (Z.of_N n).
Proof. rewrite N.shiftr_div_pow2,Z.shiftr_div_pow2,N2Z.inj_div,N2Z.inj_pow by lia;reflexivity. Qed.
Local Lemma shl_N x n : Z.of_N (N.shiftl x n)=Z.shiftl (Z.of_N x) (Z.of_N n).
Proof. rewrite N.shiftl_mul_pow2,Z.shiftl_mul_pow2,N2Z.inj_mul,N2Z.inj_pow by lia;reflexivity. Qed.
Local Lemma lor_N x y : Z.of_N (N.lor x y)=Z.lor (Z.of_N x) (Z.of_N y).
Proof. destruct x,y;reflexivity. Qed.
Local Lemma word_N x : Z.of_N (word x)=Bits.w64(Z.of_N x).
Proof. unfold word,Bits.w64;rewrite N2Z.inj_mod;reflexivity. Qed.

Local Lemma rotate_N x n : Z.of_N x<2^64 -> (n<64)%nat ->
 Z.of_N (rotate_right x (N.of_nat n))=ror64 (Z.of_N x) (Z.of_nat n).
Proof.
 intros X N;unfold rotate_right,ror64. rewrite lor_N,shr_N,word_N,shl_N,N2Z.inj_sub by lia.
 rewrite nat_N_Z. change (Z.of_N 64) with 64. rewrite (Z.mod_small (Z.of_nat n) 64) by lia.
 unfold Bits.w64. rewrite <- (Z.land_ones (Z.lor _ _) 64),Z.land_lor_distr_l,!Z.land_ones by lia.
 rewrite (Z.mod_small (Z.shiftr _ _) (2^64)) by (apply shr_range;lia);reflexivity.
Qed.

Local Definition formula f := match f with Parity=>xor3 | Choose=>ch | Majority=>maj end.
Local Lemma formula_bit f x y z k : (k<64)%N ->
 N.testbit (formula f x y z) k =
 truth f (N.testbit x k) (N.testbit y k) (N.testbit z k).
Proof.
 intro K;destruct f;unfold formula,truth,ch,maj,xor3;
 rewrite ?N.lxor_spec,?N.lxor_spec,?N.land_spec,?N.lnot_spec_low by lia;
 destruct (N.testbit x k),(N.testbit y k),(N.testbit z k);reflexivity.
Qed.

Local Lemma tern_N f x y z : Z.of_N x<2^64 -> Z.of_N y<2^64 -> Z.of_N z<2^64 ->
 ternlog (immediate f) (Z.of_N x) (Z.of_N y) (Z.of_N z)=Z.of_N (formula f x y z).
Proof.
 intros X Y Zr. unfold ternlog. apply Z.bits_inj;intro k.
 destruct (Z_lt_ge_dec k 0);[now rewrite !Z.testbit_neg_r by lia|].
 rewrite Z.testbit_of_N' by lia. set (n:=Z.to_N k).
 destruct (Z_lt_ge_dec k 64) as [L|H].
 - match goal with |- Z.testbit (bits_value _ ?g) _ = _ =>
     pose proof (proj2 (bits_value_spec 64 g)) as B end.
   specialize (B (Z.to_nat k) ltac:(lia));rewrite Z2Nat.id in B by lia;rewrite B;rewrite !Z2Nat.id by lia.
   rewrite !Z.testbit_of_N' by lia;fold n. rewrite formula_bit by (unfold n;lia).
   destruct f,(N.testbit x n),(N.testbit y n),(N.testbit z n);reflexivity.
 - rewrite (above_word _ 64 k (proj1(bits_value_spec 64 _)) ltac:(lia)).
   assert (High:forall v,Z.of_N v<2^64 -> N.testbit v n=false).
   { intros v V;unfold n;rewrite <-Z.testbit_of_N' by lia;apply (above_word _ 64);lia. }
   destruct f;unfold formula,ch,maj,xor3;rewrite ?N.lxor_spec,?N.lxor_spec,?N.land_spec,
     ?N.lnot_spec_high,?High by (unfold n in *;lia);reflexivity.
Qed.

Definition key_address c i := w64(reg c R10+8*Z.of_nat i).
Definition key c i := Z.to_N (load 8 c (key_address c i)).
Definition input c j r := Z.to_N (lane c r j).
Definition tracks initial m c := frame initial c /\ forall r j,(j<8)%nat ->
 lane c r j=Z.of_N (value (input initial j) (key initial) (m r)).
Local Lemma identical_key s t i : frame s t -> load 8 t (key_address t i)=Z.of_N(key s i).
Proof.
 intros [G [M _]]. unfold key,key_address;rewrite G,(Memory.load_ext 8 t s _ (fun _ _=>M _)),Z2N.id;
 [reflexivity|apply (proj1 (Memory.load_range 8 s _))].
Qed.
Local Lemma key_ea s next i :
 ea s 8 next (Mem R10 None (if Nat.eqb i 0 then NoDisp else Disp8 (Z.of_nat i)))=key_address s i.
Proof.
 destruct i;unfold key_address,ea;cbn [Nat.eqb disp_value];f_equal;ring.
Qed.
Local Lemma output initial m c d expr fun_lane next :
 tracks initial m c ->
 (forall j,(j<8)%nat -> w64(fun_lane j)=Z.of_N(value (input initial j) (key initial) expr)) ->
 tracks initial (write_reg m d expr) (with_pc (set_vec c d fun_lane) next).
Proof.
 intros [F T] E;split;[exact F|]. intros r j J.
 rewrite Reads.lane_with_pc,lane_set_vec. unfold write_reg.
 destruct (Nat.eqb_spec r d);[apply E|apply T];exact J.
Qed.
Definition accepted op := valid(instruction op) &&
 match op with Ror _ _ n=>(n<?64)%nat|_=>true end.

Local Lemma execute_op initial op m c next : accepted op=true -> tracks initial m c ->
 exists u, exec (Policy (fun _=>false)) (instruction op) next c=Some u /\ rip u=w64 next /\
 (forall a,byte u a=byte c a) /\ frame c u /\ tracks initial (Rounds.step m op) u.
Proof.
 intros Good T;destruct T as [F V];pose proof (conj F V) as T.
 destruct op as [d a b|d a i|d a|d a n|d a n|f d a b].
 all: cbn [instruction exec];eexists;split;[reflexivity|];
 split;[reflexivity|];split;[reflexivity|];split;[repeat split;reflexivity|];
 apply output;[exact T|];intros j J.
 - change (w64(w64(lane c a j+lane c b j))=Z.of_N(add64 (value (input initial j) (key initial) (m a)) (value (input initial j) (key initial) (m b)))).
   unfold add64;rewrite word_N,N2Z.inj_add,w64_idem,!V by exact J;reflexivity.
 - change (w64(w64(lane c a j+load 8 c (ea c 8 next
    (Mem R10 None (if Nat.eqb i 0 then NoDisp else Disp8 (Z.of_nat i))))))=Z.of_N(add64 (value (input initial j) (key initial) (m a)) (key initial i))).
   unfold add64;rewrite word_N,N2Z.inj_add,w64_idem,key_ea,(identical_key _ _ _ F),V by exact J;reflexivity.
 - rewrite w64_small by apply w64_range;apply V,J.
 - apply andb_true_iff in Good as [_ N];apply Nat.ltb_lt in N.
   change (w64(ror64 (lane c a j) (Z.of_nat n))=Z.of_N(rotate_right (value (input initial j) (key initial) (m a)) (N.of_nat n))).
   rewrite w64_small by apply w64_range.
   pose proof (w64_range (vecs c a j)) as B;fold (lane c a j) in B.
   rewrite rotate_N by (rewrite <-?V by exact J;lia). now rewrite V by exact J.
 - change (w64 (Z.shiftr (lane c a j) (Z.of_nat n))=Z.of_N(N.shiftr (value (input initial j) (key initial) (m a)) (N.of_nat n))).
   rewrite shr_N,nat_N_Z,w64_small by (apply shr_range;[apply w64_range|lia]);now rewrite V by exact J.
 - change (w64(ternlog (immediate f) (lane c d j) (lane c a j) (lane c b j)) =
           Z.of_N (value (input initial j) (key initial) (match f with Parity=>Xor3|Choose=>Ch|Majority=>Maj end (m d) (m a) (m b)))).
   rewrite w64_small by apply (proj1 (bits_value_spec 64 _)).
   assert (B:forall r,Z.of_N(value (input initial j) (key initial) (m r))<2^64).
   { intro r;rewrite <-V by exact J;apply (proj2 (w64_range _)). }
   rewrite !V by exact J;rewrite tern_N by apply B;now destruct f.
Qed.

Definition chunk ex i := StraightLine.bytes instruction (program ex i).
Definition round_off (ex:bool) i := (Image.offset (if ex then Image.Expanded else Image.FinalRounds) Image.listing +
 length (flat_map (chunk ex) (seq 0 i)))%nat.

Local Lemma good_round ex i : (i<16)%nat -> forallb accepted (program ex i)=true.
Proof.
 intro I;assert (A:forallb (fun ex=>forallb (fun i=>forallb accepted (program ex i)) (seq 0 16))
   [true;false]=true) by (vm_compute;reflexivity).
 apply forallb_forall with (x:=ex) in A;[|destruct ex;cbn;auto].
 apply forallb_forall with (x:=i) in A;[exact A|apply in_seq;lia].
Qed.

(* Each round reads its one 64-bit constant through R10. The expansion
   instructions only touch registers. *)
Definition permissions (code:list Z) a table :=
 G.Permissions (GA.within a (Z.of_nat(length code))) (GA.within table 640).
Lemma round_operand ex i x d r h : In x (program ex i) -> x=AddK d r h -> h=i.
Proof.
 intros Member ->;destruct ex;cbn [program expansion app In] in Member;intuition congruence.
Qed.

Local Lemma round_access start ex i table : (i<16)%nat -> 0<=table -> table+640<=2^64 ->
 table<=reg start R10 -> reg start R10+128<=table+640 ->
 forall x m c next,In x (program ex i) -> accepted x=true -> tracks start m c ->
 GA.data_allowed (GA.within table 640) c next (instruction x).
Proof.
 intros I Lo Hi First Last x m c next Member _ [[Regs _] _].
 destruct x;try solve [intros addr width []].
 specialize (round_operand ex i _ _ _ _ Member eq_refl) as ->.
 intros addr width [[= <- <-]|[]];change (G.span_ok (GA.within table 640)
   (ea c 8 next (Mem R10 None (if Nat.eqb i 0 then NoDisp else Disp8 (Z.of_nat i)))) 8=true).
 rewrite key_ea;unfold key_address;rewrite Regs.
 rewrite w64_small by lia;apply GA.span_within;change (Z.of_nat 8) with 8;lia.
Qed.

Local Lemma after_round ex i start addr (code:list Z) base table :
 (i<16)%nat -> Program.loaded start addr (chunk ex i) ->
 0<=base -> base<=addr -> addr+Z.of_nat(length(chunk ex i))<=base+Z.of_nat(length code) ->
 base+Z.of_nat(length code)<=2^64 -> rip start=w64 addr ->
 0<=table -> table+640<=2^64 -> table<=reg start R10 -> reg start R10+128<=table+640 ->
 exists u,G.run (permissions code base table) (Policy (fun _=>false)) (length(program ex i)) start=Some u /\
 frame start u /\ rip u=w64(addr+Z.of_nat(length(chunk ex i))) /\ tracks start (trace ex i) u.
Proof.
 intros I Map Low Addr Fits Hi PC Tlo Thi Begin End.
 eapply (StraightLine.read_only_checked instruction Rounds.step (tracks start) frame accepted
   (Policy (fun _=>false)) VectorRows.same trans_frame
   (fun x A=>proj1 (proj1 (andb_true_iff _ _) A)) (execute_op start)
   (permissions code base table) (program ex i) (round_access start ex i table I Tlo Thi Begin End)
   Reg start addr).
 - apply good_round,I.
 - split;[repeat split;reflexivity|intros r j J;cbn [value];unfold input;
     rewrite Z2N.id;[reflexivity|apply (proj1 (w64_range _))]].
 - exact Map.
 - lia.
 - change (addr+Z.of_nat(length(chunk ex i))<=2^64);lia.
 - exact PC.
 - intros j J;unfold permissions,GA.within;cbn [G.executable].
   apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];change (j<length(chunk ex i))%nat in J;lia.
Qed.

Definition linked code := forall ex i,(i<16)%nat ->
 (round_off ex i+length(chunk ex i)<=length code)%nat /\
 firstn (length(chunk ex i)) (skipn (round_off ex i) code)=chunk ex i.

Definition native_rounds pc code := forall origin (start:State.state) ex t table,
 let i:=(t mod 16)%nat in let off:=round_off ex i in
 Program.loaded start (origin+pc) code ->
 0<=origin+pc -> origin+pc+Z.of_nat(length code)<=2^64 ->
 rip start=w64(origin+pc+Z.of_nat off) ->
 0<=table -> table+640<=2^64 -> table<=reg start R10 -> reg start R10+128<=table+640 ->
 exists u,G.run (permissions code (origin+pc) table) (Policy (fun _=>false)) (length(program ex i)) start=Some u /\
 frame start u /\ rip u=w64(origin+pc+Z.of_nat off+Z.of_nat(length(chunk ex i))) /\
 forall j,(j<8)%nat ->
 view (S t) (input u j)=scheduled_round (view t (input start j))
   (key start i,input start j i) /\
 forall slot,(slot<16)%nat -> input u j slot=
   if ex then replace_slot (input start j) t (next_word (input start j) t) slot else input start j slot.

Theorem rounds_on_core pc code : linked code -> native_rounds pc code.
Proof.
 intros Linked origin start ex t table i off Map Lo Hi At Tlo Thi Begin EndTable.
 assert (I:(i<16)%nat) by (unfold i;apply Nat.mod_upper_bound;lia).
 destruct (Linked ex i I) as [Extent Chunks]. fold off in Extent,Chunks.
 assert (Part:Program.loaded start (origin+pc+Z.of_nat off) (chunk ex i)).
 { intros k K;rewrite <-Z.add_assoc,<-Nat2Z.inj_add,Map by lia.
   rewrite <-Chunks. rewrite List.nth_firstn,List.nth_skipn.
   now rewrite (proj2 (Nat.ltb_lt _ _) K). }
 destruct (after_round ex i start _ code (origin+pc) table I Part Lo ltac:(lia) ltac:(lia) Hi At Tlo Thi Begin EndTable) as [u [Run [Frame [End [_ Values]]]]].
 exists u;split;[exact Run|split;[exact Frame|split;[exact End|]]].
 intros j J. assert (V:forall r,input u j r=execute ex t (key start) (input start j) r).
 { intro r;unfold input at 1;rewrite Values by exact J;apply N2Z.id. }
 split.
 - unfold i. rewrite <- (round_state ex t (key start) (input start j)).
   unfold view;now rewrite !V.
 - intros slot K;rewrite V;apply round_ring,K.
Qed.

Definition linked_check code := forallb (fun ex=>forallb (fun i=>
 let off:=round_off ex i in let bytes:=chunk ex i in
 (off+length bytes<=?length code)%nat && prefix_eqb bytes (skipn off code))
 (seq 0 16)) [true;false].
Lemma linked_checked code : linked_check code=true -> linked code.
Proof.
 intros A ex i I. unfold linked_check in A.
 apply forallb_forall with (x:=ex) in A;[|destruct ex;cbn;auto].
 apply forallb_forall with (x:=i) in A;[|apply in_seq;lia].
 apply andb_true_iff in A as [Fit Bytes];split;[now apply Nat.leb_le|now apply prefix_eqb_spec].
Qed.
