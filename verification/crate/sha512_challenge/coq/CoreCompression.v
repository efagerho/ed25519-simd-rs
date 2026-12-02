(* The four iterations of the linked expansion loop and its final group of
   sixteen rounds consume the standard 80 SHA-512 constants in order. *)
From Coq Require Import ZArith NArith List Bool Lia.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk.
From Ed25519Simd.Sha512Challenge Require VectorRows.
Import VectorRows (frame, trans_frame).
From SHA512 Require Import Spec Compression.
From Ed25519Simd.Sha512Challenge Require Import Rounds Image CoreRounds.
From Ed25519Simd.Sha512Challenge Require Block.
Import ListNotations. Local Open Scope nat_scope.

Definition agrees t (s:Machine.core.State.state) j r :=
  view t (input s j)=view t r /\ forall i,i<16 -> input s j i=r i.

Lemma next_agrees t (ring other:nat->N) : (forall i,i<16 -> ring i=other i) ->
 next_word ring t=next_word other t.
Proof. intros Match;unfold next_word,slot;now rewrite !Match by (apply Nat.mod_upper_bound;lia). Qed.

Lemma follow_round (ex:bool) t s u j r table :
 let i:=t mod 16 in agrees t s j r ->
 key s i=nth (t-t mod 16+i) table 0%N ->
 view (S t) (input u j)=scheduled_round (view t (input s j)) (key s i,input s j i) ->
 (forall h,h<16 -> input u j h=if ex then replace_slot (input s j) t (next_word (input s j) t) h else input s j h) ->
 agrees (S t) u j (execute ex t (fun h=>nth (t-t mod 16+h) table 0%N) r).
Proof.
 intros i [V Ring] K SV SR;split.
 - rewrite round_state,SV,V,K,Ring by (apply Nat.mod_upper_bound;lia);reflexivity.
 - intros h H. rewrite round_ring,SR by exact H;destruct ex;[|apply Ring,H].
   unfold replace_slot;destruct (h=?t mod 16);[apply next_agrees,Ring|apply Ring,H].
Qed.

Lemma off_succ ex i : round_off ex (S i)=round_off ex i+length(chunk ex i).
Proof. unfold round_off;rewrite seq_S, Nat.add_0_l,flat_map_app,app_length;cbn [flat_map];rewrite app_nil_r;lia. Qed.

Definition readonly := Policy (fun _=>false).

(* The group index locates sixteen table words starting at the live R10.
   The next round starts at the RIP returned by the preceding round. *)
Lemma group_tail pc code : native_rounds pc code -> forall origin table ex start_group count i s regs,
 start_group mod 16=0 -> i+count<=16 ->
 loaded s (origin+pc)%Z code -> (0<=origin+pc /\ origin+pc+Z.of_nat(length code)<=2^64)%Z ->
 rip s=w64(origin+pc+Z.of_nat(round_off ex i)) ->
 (0<=table /\ table+640<=2^64 /\ table<=reg s R10 /\ reg s R10+128<=table+640)%Z ->
 (forall h,h<16 -> key s h=nth(start_group+h) constants 0%N) ->
 (forall j,j<8 -> agrees (start_group+i) s j (regs j)) ->
 exists n u, G.run (permissions code (origin+pc) table) readonly n s=Some u /\ frame s u /\
 rip u=w64(origin+pc+Z.of_nat(round_off ex (i+count))) /\
 forall j,j<8 -> agrees (start_group+i+count) u j
   (Block.run count ex (start_group+i) (regs j)).
Proof.
 intros Native origin table ex g count;induction count as [|n IH];intros i s regs G Bound Map [Lo Hi] PC Bounds Ks A.
 - exists 0,s;split;[reflexivity|split;[repeat split;reflexivity|]]. now rewrite !Nat.add_0_r.
 - set (t:=g+i). assert (I:i<16) by lia.
   assert (Slot:t mod 16=i) by (unfold t;rewrite Nat.add_mod by lia;rewrite G,Nat.add_0_l,Nat.mod_mod by lia;apply Nat.mod_small;lia).
   destruct Bounds as [Tlo [Thi [Tbegin Tend]]].
   destruct (Native origin s ex t table Map Lo Hi ltac:(now rewrite Slot) Tlo Thi Tbegin Tend) as [v [Run [F [End Lanes]]]].
   rewrite Slot in Run,End. assert (Next:rip v=w64(origin+pc+Z.of_nat(round_off ex (S i)))).
   { rewrite off_succ,Nat2Z.inj_add,End;f_equal;ring. }
   set (rs:=fun j=>execute ex t (fun h=>nth (t-t mod 16+h) constants 0%N) (regs j)).
   assert (M:loaded v (origin+pc)%Z code).
   { destruct F as [_ [M _]]. intros j J;rewrite M;apply Map,J. }
   assert (Keys:forall h,h<16 -> key v h=nth (g+h) constants 0%N).
   { intros h H. unfold key at 1;rewrite (CoreRounds.identical_key s v h F),N2Z.id. apply Ks,H. }
   assert (A':forall j,j<8 -> agrees (g+S i) v j (rs j)).
   { intros j J. replace (g+S i) with (S t) by (unfold t;lia).
     destruct (Lanes j J) as [Word Ring]. eapply follow_round;[apply A,J| |exact Word|exact Ring].
     rewrite Slot;replace (t-i+i) with (g+i) by (unfold t;lia);apply Ks,I. }
   destruct (IH (S i) v rs G ltac:(lia) M (conj Lo Hi) Next ltac:(rewrite (proj1 F);auto) Keys A') as [k [u [Rest [F' [Stop Out]]]]].
   exists (length(program ex i)+k),u;split;[eapply GA.run_append;[exact Run|exact Rest]|].
   split;[eapply trans_frame;eassumption|].
   replace (i+S n) with (S i+n) by lia. split;[exact Stop|].
   intros j J;fold t. replace (t+S n) with (S t+n) by lia.
   specialize (Out j J);replace (g+S i) with (S t) in Out by (unfold t;lia);exact Out.
Qed.

Local Open Scope Z_scope.
Definition increment := Image.offset Image.KeyIncrement Image.listing.
Definition again := Z.of_nat(round_off true 0)-Z.of_nat(round_off false 0).
Definition control code :=
 Decode.decode(skipn increment code)=Some(7%nat,ALUri Instr.Add W64 R10 128 Imm32) /\
 Decode.decode(skipn (increment+7) code)=Some(3%nat,ALUrr Cmp W64 R10 RDX) /\
 Decode.decode(skipn (increment+10) code)=Some(6%nat,JCC CondNE false again) /\
 (round_off false 0<length code)%nat.

(* Only the round-constant pointer changes among the general registers.
   The caller still needs its row pointers and both publication masks. *)
Definition preserves s u := (forall a,byte u a=byte s a) /\ (forall k j,kbit u k j=kbit s k j) /\
 forall r,r<>R10 -> reg u r=reg s r.

Lemma frame_preserves s u : frame s u -> preserves s u.
Proof. intros [G [M [K _]]];split;[exact M|split;[exact K|intros;apply G]]. Qed.
Lemma preserves_trans s u v : preserves s u -> preserves u v -> preserves s v.
Proof.
 intros [M [K G]] [N [L H]];split;[intro;now rewrite N,M|split;[intros;now rewrite L,K|intros r R;now rewrite H,G]].
Qed.

(* All four branch decisions are fixed by the live constant pointers. *)
Lemma loop_control code a table g s :
 control code -> Program.loaded s a code -> 0<=a -> a+Z.of_nat(length code)<=2^64 ->
 (g<4)%nat -> 0<=table -> table+640<=2^64 ->
 rip s=w64(a+Z.of_nat(round_off true 16)) ->
 reg s R10=table+128*Z.of_nat g -> reg s RDX=table+512 ->
 exists u,G.run (permissions code a table) readonly 3 s=Some u /\ preserves s u /\ (forall z j,lane u z j=lane s z j) /\
 reg u R10=table+128*Z.of_nat (S g) /\
 rip u=w64(a+Z.of_nat(round_off (S g <? 4)%nat 0)).
Proof.
 intros [D0 [D1 [D2 Ext]]] Map Lo Hi G Key Room PC Ptr Limit.
 set (p:=a+Z.of_nat increment). set (v:=table+128*Z.of_nat (S g)).
 assert (Rel:(round_off true 16=increment /\ round_off false 0=increment+16)%nat) by (vm_compute;auto).
 destruct Rel as [Pre Post].
 assert (Bounds:0<=p /\ p+16<2^64).
 { rewrite Post in Ext;unfold p;lia. }
 assert (Address:rip s=p) by (rewrite PC,Pre;apply w64_small;lia).
 assert (Word:0<=v<2^64) by (unfold v;lia).
 set (u:=with_pc (set_flags (set_reg s R10 v) (Some (v=?0)) (Some false)) (p+7)).
 assert (Step0:G.step (permissions code a table) readonly s=Some u).
 { unfold permissions;rewrite (GA.in_image _ _ s a _ _ _ _ Lo Hi Map Address D0 ltac:(lia) eq_refl).
   cbn [exec alu_result width_bits writes_result];rewrite Address,Ptr.
   replace ((table+128*Z.of_nat g) mod 2^64) with (table+128*Z.of_nat g) by (symmetry;apply Z.mod_small;lia).
   change (128 mod 2^64) with 128.
   replace (table+128*Z.of_nat g+128) with v by (unfold v;lia).
   rewrite (Z.mod_small v _ Word),(proj2 (Z.leb_gt _ _) (proj2 Word));reflexivity. }
 assert (At:rip u=p+7) by (apply w64_small;lia).
 assert (K:reg u R10=v) by (unfold u;change (w64 v=v);apply w64_small,Word).
 set (last:=(v=?table+512)). set (u':=with_pc (set_flags u (Some last) (Some (v<?table+512))) (p+10)).
 assert (Step1:G.step (permissions code a table) readonly u=Some u').
 { unfold permissions;rewrite (GA.in_image _ _ u a code (increment+7)%nat _ _ Lo Hi (Map:Program.loaded u a code)
     ltac:(rewrite At;unfold p;lia) D1 ltac:(lia) eq_refl).
   cbn [exec alu_result width_bits writes_result]. change (reg u RDX) with (reg s RDX).
   rewrite K,Limit,(Z.mod_small v _ Word),(Z.mod_small (table+512) _) by lia.
   assert (Diff:v-(table+512)=128*Z.of_nat (S g)-512) by (unfold v;ring).
   assert (Eq:((v-(table+512)) mod 2^64=?0)=last).
   { unfold last;rewrite Diff;destruct g as [|[|[|[|g]]]];try lia;unfold v;cbn [Z.of_nat];apply eq_sym;
     first [apply Z.eqb_neq;lia|apply Z.eqb_eq;lia]. }
   rewrite Eq,At. unfold u';replace (p+7+Z.of_nat 3) with (p+10) by lia;reflexivity. }
 assert (At':rip u'=p+10) by (apply w64_small;lia).
 assert (End:G.step (permissions code a table) readonly u'=
    Some(with_pc u' (if negb last then p+16+again else p+16))).
 { unfold permissions;rewrite (GA.in_image _ _ u' a code (increment+10)%nat _ _ Lo Hi (Map:Program.loaded u' a code)
     ltac:(rewrite At';unfold p;lia) D2 ltac:(lia) eq_refl).
   cbn [exec holds]. change (zf u') with (Some last);cbn [option_map].
   rewrite At'. replace (p+10+Z.of_nat 6) with (p+16) by lia. destruct last;reflexivity. }
 cbn [G.run];rewrite Step0,Step1,End. eexists;split;[reflexivity|].
 split;[split;[reflexivity|split;[reflexivity|intros r Ne;destruct r;try reflexivity;contradiction]]|].
 split;[reflexivity|split;[exact K|]].
 change (w64 (if negb last then p+16+again else p+16)=w64(a+Z.of_nat(round_off (S g <? 4)%nat 0))).
 assert (Branch:negb last=(S g <?4)%nat).
 { unfold last,v;destruct (Nat.ltb_spec (S g) 4);[rewrite (proj2(Z.eqb_neq _ _))|rewrite (proj2(Z.eqb_eq _ _))];lia || reflexivity. }
 rewrite Branch;destruct (S g <?4)%nat;unfold p,again;rewrite Post,Nat2Z.inj_add;f_equal;ring.
Qed.

Lemma run_append ex t n m r : Block.run (n+m)%nat ex t r =
 Block.run m ex (t+n) (Block.run n ex t r).
Proof.
 revert t r;induction n;intros t r;[now rewrite Nat.add_0_r|].
 change (Block.run (n+m) ex (S t) (execute ex t (Block.key t) r)=
   Block.run m ex (t+S n) (Block.run n ex (S t) (execute ex t (Block.key t) r))).
 rewrite IHn;replace (S t+n)%nat with (t+S n)%nat by lia;reflexivity.
Qed.

Definition mapped_constants s table := forall i,(i<80)%nat ->
 Z.to_N(load 8 s (table+8*Z.of_nat i))=nth i constants 0%N.

Lemma group_keys s table g : (g<=4)%nat -> 0<=table -> table+640<=2^64 ->
 mapped_constants s table -> reg s R10=table+128*Z.of_nat g ->
 forall h,(h<16)%nat -> key s h=nth (16*g+h) constants 0%N.
Proof.
 intros G Lo Hi K Ptr h H;unfold key,key_address;rewrite Ptr,w64_small by lia.
 replace (table+128*Z.of_nat g+8*Z.of_nat h) with (table+8*Z.of_nat (16*g+h)) by lia.
 apply K;lia.
Qed.
Section CompressionLoop.
Variables (pc:Z) (code:list Z) (origin table:Z).
Let a:=origin+pc.
Variable (initial:nat->Spec.state) (block:nat->list Byte.byte).
Let start j:=Block.load_regs (initial j) (block j).
Hypothesis rounds : native_rounds pc code.
Hypothesis ctrl : control code.
Hypothesis image_room : 0<=a /\ a+Z.of_nat(length code)<=2^64.
Hypothesis key_room : 0<=table /\ table+640<=2^64.

Record invariant g s := Inv {
 code_here : Program.loaded s a code;
 keys_here : mapped_constants s table;
 key_pointer : reg s R10=table+128*Z.of_nat g;
 limit_at : reg s RDX=table+512;
 at_group : rip s=w64(a+Z.of_nat(round_off (g<?4)%nat 0));
 lanes_at : forall j,(j<8)%nat -> agrees (16*g) s j (Block.run (16*g) true 0 (start j))
}.

Lemma expand_group g s : (g<4)%nat -> invariant g s ->
 exists n u,G.run (permissions code a table) readonly n s=Some u /\ preserves s u /\ invariant (S g) u.
Proof.
 intros G [Map Keys Ptr Limit PC L]. rewrite (proj2(Nat.ltb_lt g 4) G) in PC.
 destruct key_room as [Key Space]. destruct image_room as [Lo Hi].
 destruct (group_tail pc code rounds origin table true (16*g) 16 0 s
   (fun j=>Block.run (16*g) true 0 (start j)) ltac:(rewrite Nat.mul_comm;apply Nat.mod_mul;lia)
   ltac:(lia) Map (conj Lo Hi) PC ltac:(lia) (group_keys s table g ltac:(lia) Key Space Keys Ptr)
   ltac:(now rewrite Nat.add_0_r)) as [n [v [Group [Frame [End V]]]]];pose proof Frame as [Regs [Mem _]].
 assert (Mv:Program.loaded v a code) by (intros i I;rewrite Mem;apply Map,I).
 assert (R:forall r,reg v r=reg s r) by exact Regs.
 destruct (loop_control code a table g v ctrl Mv Lo Hi G Key Space End
    ltac:(rewrite R;exact Ptr) ltac:(rewrite R;exact Limit)) as [u [Back [Kept [Vec [P At]]]]].
 exists (n+3)%nat,u;split;[eapply GA.run_append;[exact Group|exact Back]|].
 pose proof (preserves_trans _ _ _ (frame_preserves _ _ Frame) Kept) as Saved.
 split;[exact Saved|constructor];pose proof (proj1 Saved) as Flat.
 - intros i I;rewrite Flat;apply Map,I.
 - intros i I;rewrite (load_ext _ _ _ _ (fun _ _=>Flat _));apply Keys,I.
 - exact P.
 - rewrite (proj2(proj2 Saved) RDX ltac:(discriminate));exact Limit.
 - exact At.
 - intros j J;specialize (V j J);rewrite Nat.add_0_r in V.
   replace (16*S g)%nat with (16*g+16)%nat by lia.
   rewrite (run_append true 0 (16*g) 16).
   change (agrees (16*g+16) u j (Block.run 16 true (16*g) (Block.run (16*g) true 0 (start j)))).
   assert (Reads:forall r,input u j r=input v j r) by (intro;unfold input;now rewrite Vec).
   destruct V as [View Ring];split;[rewrite <-View;unfold view;now rewrite !Reads|intros i I;rewrite Reads;apply Ring,I].
Qed.

Lemma expansion groups : forall g s, (g+groups=4)%nat -> invariant g s ->
 exists n u,G.run (permissions code a table) readonly n s=Some u /\ preserves s u /\ invariant 4 u.
Proof.
 induction groups as [|h IH];intros g s G I.
 - exists 0%nat,s;replace 4%nat with g by lia;split;[reflexivity|split;[unfold preserves;auto|exact I]].
 - destruct (expand_group g s ltac:(lia) I) as [n [v [Run [SV V]]]].
   destruct (IH (S g) v ltac:(lia) V) as [k [u [Rest [VU U]]]].
   exists (n+k)%nat,u;split;[eapply GA.run_append;eassumption|split;[exact (preserves_trans _ _ _ SV VU)|exact U]].
Qed.

Theorem compress_block s : invariant 0 s ->
 exists n u,G.run (permissions code a table) readonly n s=Some u /\ rip u=w64(a+Z.of_nat(round_off false 16)) /\ preserves s u /\
 forall j,(j<8)%nat -> Block.feed (initial j) (view 80 (input u j))=Spec.compress (initial j) (block j).
Proof.
 intro Start;destruct (expansion 4 0 s eq_refl Start) as [n [v [First [SP [M K P R PC L]]]]].
 destruct key_room as [Lo Hi].
 destruct (group_tail pc code rounds origin table false 64 16 0 v (fun j=>Block.run 64 true 0 (start j))
   eq_refl ltac:(lia) M image_room PC ltac:(lia) (group_keys v table 4 ltac:(lia) Lo Hi K P) L)
   as [k [u [Last [Frame [End U]]]]].
 exists (n+k)%nat,u;split;[eapply GA.run_append;eassumption|split;[exact End|split]].
 - exact (preserves_trans _ _ _ SP (frame_preserves _ _ Frame)).
 - intros j J;destruct (U j J) as [Val _].
 change (view 80 (input u j)=Block.working (initial j) (block j)) in Val.
 rewrite Val;apply Block.block_step_correct.
Qed.
End CompressionLoop.

(* The precondition describes only the documented live inputs at .Lsha_expanded.
   Temporaries and incoming flags may have any value. *)
Definition literal_check (literal:list Z) :=
 (832<=?length literal)%nat && forallb (fun i=>
 let v:=Z.of_N(nth i constants 0%N) in (v<?2^64) &&
 forallb (fun j=>Z.eqb (nth (192+8*i+j) literal 0) (byte_of v (Z.of_nat j))) (seq 0 8)) (seq 0 80).

Lemma live_constants literal s ro : literal_check literal=true -> Program.loaded s ro literal ->
 mapped_constants s (ro+192).
Proof.
 unfold literal_check;rewrite andb_true_iff,Nat.leb_le;intros [Len All] Map i I.
 apply forallb_forall with (x:=i) in All;[|apply in_seq;lia].
 apply andb_true_iff in All as [Bound Bytes];apply Z.ltb_lt in Bound.
 rewrite (load8_bytes s _ (Z.of_N(nth i constants 0%N))).
 - rewrite w64_small by lia;apply N2Z.id.
 - intros j J;apply forallb_forall with (x:=j) in Bytes;[|apply in_seq;lia].
   apply Z.eqb_eq in Bytes.
   replace (ro+192+8*Z.of_nat i+Z.of_nat j) with (ro+Z.of_nat(192+8*i+j)) by lia.
   rewrite Map by lia;exact Bytes.
Qed.

Definition native_compression pc code ro literal := forall origin s initial block,
 let a:=origin+pc in
 Program.loaded s a code -> 0<=a -> a+Z.of_nat(length code)<=2^64 ->
 0<=origin+ro -> origin+ro+Z.of_nat(length literal)<=2^64 -> Program.loaded s (origin+ro) literal ->
 reg s R10=origin+ro+192 -> reg s RDX=origin+ro+704 ->
 rip s=w64(a+Z.of_nat(round_off true 0)) ->
 (forall j,(j<8)%nat -> agrees 0 s j (Block.load_regs (initial j) (block j))) ->
 exists n u,G.run (permissions code a (origin+ro+192)) readonly n s=Some u /\ rip u=w64(a+Z.of_nat(round_off false 16)) /\ preserves s u /\
 forall j,(j<8)%nat -> Block.feed (initial j) (view 80 (input u j))=Spec.compress (initial j) (block j).

Theorem checked pc code ro literal : linked code -> control code -> literal_check literal=true ->
 native_compression pc code ro literal.
Proof.
 intros Image Loop Checked origin s initial block a Map Lo Hi Key Space ROM P R PC L.
 pose proof Checked as Ext. unfold literal_check in Ext;apply andb_true_iff in Ext as [Ext _].
 apply Nat.leb_le in Ext.
 eapply (compress_block pc code origin (origin+ro+192) initial block (rounds_on_core pc code Image)
   Loop (conj Lo Hi) ltac:(lia) s);constructor;try assumption.
 - exact (live_constants _ _ _ Checked ROM).
 - rewrite P;ring.
 - rewrite R;ring.
Qed.
