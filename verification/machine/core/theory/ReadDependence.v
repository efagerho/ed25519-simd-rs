(* Checked execution is independent of bytes outside its fetch and read
   permissions. [checked_run] is the public run theorem. Its instruction
   lemma [exec_agrees_on_operands] covers every constructor of [instr],
   including implicit reads and the live lanes of masked instructions. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Decode Step.
From Machine.core.theory Require Import Basics BitWords Reads Memory Program.
From Machine.core.theory Require Permissions RoundTrip Runs.
Import ListNotations. Local Open Scope Z_scope.
Module G := Machine.core.Access.

Record agree (visible:Z->Prop) s t : Prop := {
 pc_eq : rip s=rip t;
 reg_eq : forall r,reg s r=reg t r;
 vec_eq : forall z j,(j<8)%nat -> lane s z j=lane t z j;
 mask_eq : forall k j,kbit s k j=kbit t k j;
 zero_eq : zf s=zf t;
 carry_eq : cf s=cf t;
 byte_eq : forall a,visible a -> byte s a=byte t a
}.
Arguments pc_eq {visible s t}.
Arguments reg_eq {visible s t}.
Arguments vec_eq {visible s t}.
Arguments mask_eq {visible s t}.
Arguments zero_eq {visible s t}.
Arguments carry_eq {visible s t}.
Arguments byte_eq {visible s t}.

Section Instruction.
Variable visible:Z->Prop.
Local Notation eqs := (agree visible).

Local Lemma pc_update s t a : eqs s t -> eqs (with_pc s a) (with_pc t a).
Proof. intros [];constructor;assumption || reflexivity. Qed.
Local Lemma register_update s t r v : eqs s t -> eqs (set_reg s r v) (set_reg t r v).
Proof.
 intros H;constructor;try apply H;intro g;rewrite !reg_set_reg;destruct (gpr_eqb g r); [reflexivity|apply H].
Qed.
Local Lemma flags_update s t z c : eqs s t -> eqs (set_flags s z c) (set_flags t z c).
Proof. intros [];constructor;assumption || reflexivity. Qed.
Local Lemma vector_update s t z f g : eqs s t -> (forall j,(j<8)%nat -> f j=g j) ->
 eqs (set_vec s z f) (set_vec t z g).
Proof.
 intros H E;constructor;try apply H;intros r j J;rewrite !lane_set_vec;destruct (r=?z)%nat; [now rewrite E|apply H,J].
Qed.
Local Lemma mask_update s t k f g : eqs s t -> (forall j,(j<64)%nat -> f j=g j) ->
 eqs (set_mask s k f) (set_mask t k g).
Proof.
 intros H E;constructor;try apply H;intros m j;rewrite !kbit_set_mask;destruct (m=?k)%nat; [|apply H].
 destruct (Nat.ltb_spec j 64); [now rewrite E|reflexivity].
Qed.

Definition same_result xs ys := match xs,ys with
 | Some s,Some t=>eqs s t | None,None=>True | _,_=>False end.

Local Lemma map_result f g xs ys : same_result xs ys -> (forall s t,eqs s t -> eqs (f s) (g t)) ->
 same_result (option_map f xs) (option_map g ys).
Proof. destruct xs,ys; cbn;auto;contradiction. Qed.

Local Lemma store_result writes s t a n f g : eqs s t -> (forall k,0<=k<Z.of_nat n -> f k=g k) ->
 same_result (store writes s a n f) (store writes t a n g).
Proof.
 intros H V;unfold store;destruct (permitted writes a n); [|exact I].
 constructor;try apply H. intros x X;unfold byte,with_mem; cbn [mem];unfold write_mem.
 destruct ((a<=?x)&&(x<?a+Z.of_nat n)) eqn:Inside; [|exact (byte_eq H _ X)].
 apply andb_true_iff in Inside as [L U];apply Z.leb_le in L;apply Z.ltb_lt in U;now rewrite V by lia.
Qed.
Local Lemma store_lanes_result writes s t a enabled on v w j n : eqs s t ->
 (j+n<=8)%nat -> (forall l,(l<8)%nat -> enabled l=on l) -> (forall l,(l<8)%nat -> v l=w l) ->
 same_result (store_lanes writes s a enabled v j n) (store_lanes writes t a on w j n).
Proof.
 revert j s t;induction n as [|n IH];intros j s t H Size Mask V; [exact H| ].
 cbn [store_lanes];rewrite Mask by lia;destruct (on j); [|apply IH;auto; lia].
 rewrite V by lia.
 pose proof (store_result writes _ _ (a+8*Z.of_nat j) 8 (byte_of(w j)) _ H (fun _ _=>eq_refl)) as E.
 destruct (store writes s _ _ _), (store writes t _ _ _); cbn in *;try contradiction; [apply IH;auto; lia|exact I].
Qed.

Local Lemma address_eq s t n next a : eqs s t -> ea s n next a=ea t n next a.
Proof.
 intro H;destruct a as [base [[idx sc]|] d|d];unfold ea;now rewrite ?(reg_eq H).
Qed.
Local Lemma condition_eq s t c : eqs s t -> holds c s=holds c t.
Proof. intro H;destruct c;unfold holds;now rewrite ?(zero_eq H),?(carry_eq H). Qed.
Local Lemma enabled_eq s t k j : eqs s t -> enabled s k j=enabled t k j.
Proof. intro H;unfold enabled, Step.selected;now rewrite (mask_eq H). Qed.
Local Lemma any_eq s t k : eqs s t -> any_qword s k=any_qword t k.
Proof. intro H;unfold any_qword;f_equal;induction (seq 0 8) as [|j js IH]; cbn [existsb];now rewrite ?(mask_eq H),?IH. Qed.
Local Lemma word_bytes_ext f g : (forall i,(i<8)%nat -> f i=g i) -> word_of_bytes f=word_of_bytes g.
Proof. intro E;unfold word_of_bytes;f_equal;apply map_ext_in;intros i I;apply E;apply in_seq in I; lia. Qed.
Local Lemma vector_bytes_ext f g : (forall j,(j<64)%nat -> f j=g j) ->
 forall j,(j<8)%nat -> from_bytes f j=from_bytes g j.
Proof. intros E j J;apply word_bytes_ext;intros;apply E; lia. Qed.
Local Lemma store_vector writes s t a n src : eqs s t -> (n<=64)%nat ->
 same_result (store writes s a n (vbytes (lane s src)))
             (store writes t a n (vbytes (lane t src))).
Proof.
 intros H Size;apply store_result; [exact H| ]. intros x X;unfold vbytes.
 rewrite (vec_eq H); [reflexivity| ].
 assert (0<=x/8<8) by (split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia); lia.
Qed.

Local Lemma vbyte_eq s t z i : eqs s t -> (i<64)%nat -> vbyte (lane s z) i=vbyte (lane t z) i.
Proof. intros H I;unfold vbyte;rewrite (vec_eq H); [reflexivity|apply Nat.Div0.div_lt_upper_bound; lia]. Qed.

(* The operand list uses pre-instruction indices and masks. No observed lane
   or effective address depends on an inaccessible byte in this calculation. *)
Local Lemma operands_eq s t i next : eqs s t -> G.operand_reads s i next=G.operand_reads t i next.
Proof.
 intro H;destruct i; cbn [G.operand_reads];try reflexivity;
 repeat match goal with |- context[match ?v with VReg _=>_ | _=>_ end] =>destruct v end;
 try rewrite (reg_eq H);try rewrite (address_eq _ _ _ _ _ H);try reflexivity.
 all: try match goal with |- context[if (?k=?0)%nat then _ else _] =>destruct (k=?0)%nat; [reflexivity|] end.
 all: rewrite !flat_map_concat_map;f_equal;apply map_ext_in;intros j Member;apply in_seq in Member;
 rewrite ?(mask_eq H),?(enabled_eq _ _ _ _ H),?(address_eq _ _ _ _ _ H),?(vec_eq H) by lia; reflexivity.
Qed.
(* Agreement on each byte of every declared span is the only memory
   hypothesis required to simulate an instruction's operands. *)
Definition covered s t (spans:list(Z*nat)) := forall a n,In (a,n) spans ->
 forall x,a<=x<a+Z.of_nat n -> byte s x=byte t x.
Local Lemma octet s t a size x : covered s t [(a,size)] -> a<=x<a+Z.of_nat size -> byte s x=byte t x.
Proof. intros C;apply (C a size (or_introl eq_refl)). Qed.
Local Lemma word s t a size x n : covered s t [(a,size)] -> a<=x -> x+Z.of_nat n<=a+Z.of_nat size ->
 load n s x=load n t x.
Proof. intros C L U;apply load_ext;intros j J;eapply octet; [exact C|lia]. Qed.

Local Lemma source_eq s t tuple next b : eqs s t ->
 covered s t (match b with VReg _=>[]|VMem a=>[(ea s tuple next a,64%nat)]|VBcst a=>[(ea s tuple next a,8%nat)] end) ->
 forall j,(j<8)%nat -> vsrc_value s tuple next b j=vsrc_value t tuple next b j.
Proof.
 intros H C j J;destruct b; cbn [vsrc_value]; [apply (vec_eq H);assumption| | ].
 all: rewrite <-(address_eq _ _ _ _ _ H);apply (word _ _ _ _ _ _ C); cbn [Z.of_nat]; lia.
Qed.
Local Lemma vbin_eq op old old' a a' b b' j : (j<8)%nat ->
 (forall k,(k<8)%nat -> old k=old' k) -> (forall k,(k<8)%nat -> a k=a' k) ->
 (forall k,(k<8)%nat -> b k=b' k) -> vbin_lane op old a b j=vbin_lane op old' a' b' j.
Proof.
 intros J O A B;destruct op; cbn [vbin_lane unpack_source];try solve [rewrite ?O,?A,?B by exact J; reflexivity].
 1,2: assert (j/2<4)%nat by (apply Nat.Div0.div_lt_upper_bound; lia);
   destruct (Nat.even j); [apply A|apply B]; lia.
 rewrite A by exact J;destruct (a' j mod 16<?8); [apply O|apply B];pose proof(Z.mod_pos_bound (a' j mod 16) 8 ltac:(lia)); lia.
Qed.
Local Lemma masked_eq s t k zero dst f g j : eqs s t -> (j<8)%nat ->
 (enabled s k j=true -> f j=g j) -> masked s k zero dst f j=masked t k zero dst g j.
Proof.
 intros H J V;unfold masked;rewrite <-(enabled_eq _ _ _ _ H);destruct (enabled s k j) eqn:On;
 [now apply V|destruct zero; [reflexivity|apply (vec_eq H);assumption]].
Qed.
Local Lemma vbinb_eq s t op a b i : eqs s t -> (i<64)%nat ->
 vbinb_byte op (lane s a) (lane s b) i=vbinb_byte op (lane t a) (lane t b) i.
Proof.
 intros H I;assert (i/16<4)%nat by (apply Nat.Div0.div_lt_upper_bound; lia).
 pose proof (Nat.mod_upper_bound i 16 ltac:(lia)) as Within.
 assert (i mod 16/2<8)%nat by (apply Nat.Div0.div_lt_upper_bound; lia).
 destruct op; cbn [vbinb_byte];try destruct (Nat.even i);
 repeat rewrite (vbyte_eq _ _ _ _ H) by lia;try reflexivity.
 all: destruct (vbyte (lane t b) i<?128); [|reflexivity].
 all: apply vbyte_eq; [exact H|pose proof (Z.mod_pos_bound (vbyte (lane t b) i) 16 ltac:(lia)); lia].
Qed.

Local Lemma list_masked s t n (on:nat->bool) (addr:nat->Z) size j : (j<n)%nat -> on j=true ->
 covered s t (flat_map (fun k=>if on k then [(addr k,size)] else []) (seq 0 n)) ->
 covered s t [(addr j,size)].
Proof.
 intros J On C a w [E|[]];apply (C a w);apply in_flat_map;exists j;split; [apply in_seq; lia|rewrite On;now left].
Qed.

Local Lemma move_qwords s t aligned dst k zero a next : eqs s t ->
 let i:=VMOV aligned dst k zero (VMem a) in covered s t (G.operand_reads s i next) ->
 forall j,(j<8)%nat -> masked s k zero dst (vload s (ea s 64 next a)) j=
   masked t k zero dst (vload t (ea t 64 next a)) j.
Proof.
 intros H i C j J;apply masked_eq; [exact H|exact J|];unfold vload;rewrite <-(address_eq _ _ _ _ _ H).
 unfold i in C; cbn [G.operand_reads tuple] in C;destruct (k=?0)%nat eqn:K.
 - intros;apply (word _ _ _ _ _ _ C); cbn [Z.of_nat]; lia.
 - unfold enabled, Step.selected;rewrite K;intro On.
   pose proof (list_masked s t 8 (kbit s k) (fun l=>ea s 64 next a+8*Z.of_nat l) 8 j J On C) as R.
   apply (word _ _ _ _ _ _ R); lia.
Qed.

Local Lemma move_bytes s t dst k zero src next : eqs s t -> covered s t (G.operand_reads s (VMOVDQU8 dst k zero src) next) ->
 forall j,(j<8)%nat ->
 let out u:=from_bytes (fun i=>if enabled u k i then
   match src with VReg z=>vbyte (lane u z) i|VMem a|VBcst a=>byte u (ea u 64 next a+Z.of_nat i) end
   else if zero then 0 else vbyte (lane u dst) i) in out s j=out t j.
Proof.
 intros H C j J;apply vector_bytes_ext; [|exact J].
 intros l L;rewrite <-(enabled_eq _ _ _ _ H);destruct (enabled s k l) eqn:On.
 - destruct src; [apply vbyte_eq;assumption| |];rewrite <-(address_eq _ _ _ _ _ H);
   pose proof (list_masked s t 64 (enabled s k) (fun i=>ea s 64 next a+Z.of_nat i) 1 l L On C) as R;
   apply (octet _ _ _ _ _ R); cbn; lia.
 - destruct zero; [reflexivity|apply vbyte_eq;assumption].
Qed.

Local Lemma gather_lane s t dst k index d next : eqs s t -> covered s t (G.operand_reads s (VPGATHERQQ dst k index d) next) ->
 forall j,(j<8)%nat -> masked s k false dst (fun l=>load 8 s (w64(lane s index l+d))) j=
 masked t k false dst (fun l=>load 8 t (w64(lane t index l+d))) j.
Proof.
 intros H C j J;apply masked_eq; [exact H|exact J|intro On].
 rewrite <-(vec_eq H index j J);pose proof
   (list_masked s t 8 (enabled s k) (fun i=>w64(lane s index i+d)) 8 j J On C) as R.
 apply (word _ _ _ _ _ _ R); lia.
Qed.

 Local Ltac normalize_inputs H :=
   rewrite <-?(reg_eq H),<-?(carry_eq H),<-?(zero_eq H),<-?(mask_eq H),
     <-?(condition_eq _ _ _ H),<-?(address_eq _ _ _ _ _ H),<-?(any_eq _ _ _ H).
 Local Ltac read_operands s t C :=
   repeat match goal with
   | |- context[load ?n t ?a] =>
     let E:=fresh in assert (E:load n s a=load n t a) by (apply (word _ _ _ _ _ _ C); lia);rewrite <-E;clear E
   | |- context[byte t ?a] =>
     let E:=fresh in assert (E:byte s a=byte t a) by (apply (octet _ _ _ _ _ C); cbn [Z.of_nat]; lia);rewrite <-E;clear E
   end.
 Local Ltac state_updates H :=
   first [exact H|exact I|apply pc_update;state_updates H|apply flags_update;state_updates H|
     apply register_update;state_updates H|apply store_result; [exact H|reflexivity]|
     apply map_result; [state_updates H|intros ? ? HH;state_updates HH]].

 Local Ltac comparison H C :=
   apply pc_update,mask_update; [exact H|];intros j J;
   destruct (Nat.ltb_spec j 8); [|reflexivity];
   rewrite (vec_eq H) by assumption;
   now rewrite (enabled_eq _ _ _ _ H),(source_eq _ _ _ _ _ H C j) by assumption.

(* Equality of input registers, flags and the declared operand bytes suffices
   for both the result and the success or failure of the instruction. *)
Theorem exec_agrees_on_operands i next writes s t : eqs s t -> covered s t (G.operand_reads s i next) ->
 same_result (exec writes i next s) (exec writes i next t).
Proof.
 intros H C;destruct i; cbn [exec].
 (* Most scalar instructions read one operand and update registers and flags. *)
 all: try solve [
   unfold set_low_byte,set_zf; cbn [cf set_reg];normalize_inputs H;read_operands s t C;
   repeat match goal with
   | |- context[alu_result ?op ?bits ?a ?b] =>destruct (alu_result op bits a b) as [[? ?] ?]
   | |- context[if ?b then _ else _] =>destruct b
   | |- context[holds ?cond ?st] =>destruct (holds cond st) as [[|]|]
   end;
   cbn [option_map];state_updates H].
 (* Vector arithmetic, shuffles and moves. *)
 - apply pc_update,vector_update; [exact H| ]. intros j J;apply masked_eq; [exact H|exact J| ].
   intros _;apply vbin_eq; [exact J|apply (vec_eq H)|apply (vec_eq H)|apply source_eq;assumption].
 - apply pc_update,vector_update; [exact H| ]. intros j J;rewrite (enabled_eq _ _ _ _ H).
   destruct (enabled t k j);apply (vec_eq H);assumption.
 - apply pc_update,vector_update; [exact H| ]. intros j J;now rewrite (vec_eq H) by exact J.
 - apply pc_update,vector_update; [exact H| ]. intros j J;apply (vec_eq H).
   pose proof (Nat.mod_upper_bound (Z.to_nat imm / 4 ^ (j / 2)) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound j 2 ltac:(lia)); lia.
 - apply pc_update,vector_update; [exact H| ]. intros j J;destruct (Bool.eqb _ _); [|apply (vec_eq H),J].
   unfold vload;rewrite <-(address_eq _ _ _ _ _ H);apply (word _ _ _ _ _ _ C);
   cbn [Z.of_nat];pose proof (Nat.mod_upper_bound j 4 ltac:(lia)); lia.
 - normalize_inputs H;apply map_result; [|intros;now apply pc_update]. apply store_result; [exact H| ].
   intros x X;unfold vbytes;rewrite (vec_eq H); [reflexivity| ].
   change (0<=x<32) in X;assert (0<=x/8<4) by (split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia);destruct (imm=?1); lia.
 - destruct src; [apply pc_update,vector_update; [exact H|apply (vec_eq H)]| | ].
   all: cbn [tuple];rewrite <-(any_eq _ _ _ H),<-(address_eq _ _ _ _ _ H);
     destruct (aligned && _ && _); [exact I|];rewrite (address_eq s t 64 next a H) at 2;
     apply pc_update,vector_update; [exact H|apply (move_qwords s t aligned dst k zero a next H C)].
 - apply pc_update,vector_update; [exact H|pose proof (move_bytes _ _ _ _ _ _ _ H C) as Move;destruct src;exact Move].
 - normalize_inputs H;destruct (aligned && _ && _); [exact I|];destruct (k=?0)%nat;
   apply map_result;try solve [intros;now apply pc_update].
   + apply store_vector; [exact H|lia].
   + apply store_lanes_result; [exact H|lia|intros;apply enabled_eq,H|apply (vec_eq H)].
 - apply pc_update,vector_update; [exact H|intros;apply (reg_eq H)].
 - apply pc_update,vector_update; [exact H| ]. intros;normalize_inputs H;apply (word _ _ _ _ _ _ C); lia.
 (* Comparisons and conversions between vector and mask registers. *)
 - comparison H C.
 - comparison H C.
 - apply pc_update,mask_update; [exact H| ]. intros j J;destruct (Nat.ltb_spec j 8); [|reflexivity].
   rewrite (vec_eq H) by assumption;now rewrite (source_eq _ _ _ _ _ H C j) by assumption.
 - apply pc_update,mask_update; [exact H| ]. intros j J;now repeat rewrite (vec_eq H) by (apply Nat.Div0.div_lt_upper_bound; lia).
 - apply pc_update,mask_update; [exact H| ]. intros j J;destruct (Nat.ltb_spec j 8); [now rewrite (vec_eq H) by assumption|reflexivity].
 - apply pc_update,vector_update; [exact H| ]. intros j J;apply word_bytes_ext;intros;now rewrite (mask_eq H).
 - apply pc_update,vector_update; [exact H| ]. intros j J;now rewrite (vec_eq H) by exact J.
 - apply pc_update,vector_update; [exact H| ]. intros j J;normalize_inputs H;apply (word _ _ _ _ _ _ C); cbn [Z.of_nat]; lia.
 - apply pc_update,vector_update; [exact H| ]. intros j J;normalize_inputs H;apply (octet _ _ _ _ _ C); cbn [Z.of_nat]; lia.
 - apply pc_update,mask_update; [apply vector_update; [exact H|exact (gather_lane _ _ _ _ _ _ _ H C)]|reflexivity].
 (* Opmask instructions. *)
 - assert (E:bits_value 16 (kbit s k)=bits_value 16 (kbit t k)) by (apply bits_value_ext;intros;apply H).
   rewrite E;state_updates H.
 - apply pc_update,mask_update; [exact H|intros;now rewrite (reg_eq H)].
 - apply pc_update,mask_update; [exact H|intros;now rewrite (reg_eq H)].
 - assert (E:bits_value 16 (fun j=>kbit s a j || kbit s b j)=bits_value 16 (fun j=>kbit t a j || kbit t b j))
     by (apply bits_value_ext;intros;now rewrite !(mask_eq H)).
   rewrite E;state_updates H.
 - apply pc_update,mask_update; [exact H|intros;now rewrite (mask_eq H)].
 - apply pc_update,mask_update; [exact H|intros;now rewrite !(mask_eq H)].
 (* VZEROUPPER, short vector accesses and byte operations. *)
 - apply pc_update;constructor;try apply H. intros z j J;unfold lane; cbn [vecs].
   destruct ((z <? 16)%nat && (2 <=? j)%nat); [reflexivity|exact (vec_eq H z j J)].
 - apply pc_update,vector_update; [exact H| ]. intros j J;destruct (Nat.ltb_spec j 2); [|reflexivity].
   unfold vload;normalize_inputs H;apply (word _ _ _ _ _ _ C); cbn [Z.of_nat]; lia.
 - normalize_inputs H;apply map_result; [|intros;now apply pc_update]. apply store_vector; [exact H|lia].
 - apply pc_update,vector_update; [exact H| ]. intros j J;destruct (Nat.ltb_spec j 4); [|reflexivity].
   unfold vload;normalize_inputs H;apply (word _ _ _ _ _ _ C); cbn [Z.of_nat]; lia.
 - normalize_inputs H;destruct (aligned && _); [exact I| ]. apply map_result; [|intros;now apply pc_update].
   apply store_vector; [exact H|lia].
 - normalize_inputs H;rewrite (vec_eq H) by lia;state_updates H.
 - apply pc_update,vector_update; [exact H| ]. intros j J;destruct (j=?0)%nat; [|reflexivity].
   normalize_inputs H;apply (word _ _ _ _ _ _ C); lia.
 - apply pc_update,vector_update; [exact H| ]. intros j J;now rewrite !(vec_eq H) by exact J.
 - apply pc_update,vector_update; [exact H| ]. apply vector_bytes_ext;intros;apply vbinb_eq;assumption.
 - apply pc_update,vector_update; [exact H| ]. intros;now rewrite (reg_eq H).
 - apply pc_update,vector_update; [exact H| ]. intros j J;now rewrite (vec_eq H) by exact J.
 - apply pc_update,vector_update; [exact H| ]. intros j J;now rewrite !(vec_eq H) by exact J.
Qed.
End Instruction.

(* Only the consumed prefix of the decoder window needs to agree. *)
Local Lemma fetch visible s u n i : agree visible s u -> decode (window s)=Some(n,i) ->
 (forall j,(j<n)%nat -> visible (rip s+Z.of_nat j)) -> decode (window u)=Some(n,i).
Proof.
 intros H D X. destruct (decode_sound _ _ _ D) as [V [Size Enc]]. subst n.
 pose proof (proj2 (RoundTrip.encode_length _ V)) as Short.
 assert (Win:window u=Encode.encode i++skipn (length(Encode.encode i)) (window u)).
 { apply starts_with; [rewrite window_length;exact Short| ]. intros j J.
   rewrite <-Enc,nth_firstn. rewrite (proj2 (Nat.ltb_lt _ _) J).
   rewrite !window_nth by lia;rewrite <-(pc_eq H);symmetry;apply (byte_eq H),X,J. }
 now rewrite Win,RoundTrip.decode_encode by exact V.
Qed.

Local Lemma checked_step visible p writes s t u : agree visible s u ->
 (forall a,G.executable p a=true \/ G.readable p a=true -> visible a) ->
 G.step p writes s=Some t -> exists v,G.step p writes u=Some v /\ agree visible t v.
Proof.
 intros H Visible One.
 destruct (Permissions.step_allowed _ _ _ _ One) as [n [i [D [Allowed Raw]]]].
 destruct (Permissions.step_reads _ _ _ _ One) as [n' [i' [D' [Code Data]]]].
 rewrite D in D';injection D' as <- <-.
 pose proof (fetch _ _ _ _ _ H D (fun j J=>Visible _ (or_introl (Code j J)))) as Du.
 assert (OK:G.permitted p u n i=true).
 { unfold G.permitted in *;rewrite <-(pc_eq H),<-(operands_eq _ _ _ _ _ H);exact Allowed. }
 unfold Step.step in Raw;rewrite D in Raw. unfold G.step;rewrite Du,OK,<-(pc_eq H).
 assert (C:covered s u (G.operand_reads s i (rip s+Z.of_nat n))).
 { intros a m I x X;apply (byte_eq H),Visible;right.
   replace x with (a+Z.of_nat (Z.to_nat (x-a))) by lia. apply (Data a m I); lia. }
 pose proof (exec_agrees_on_operands visible i (rip s+Z.of_nat n) writes s u H C) as E;rewrite Raw in E.
 destruct (exec writes i (rip s+Z.of_nat n) u) as [v|]; [exists v;auto|contradiction].
Qed.

(* Changing any bytes outside the visible set preserves the entire checked
   run, its control flow, architectural values and visible final memory.
   Visibility may include observed outputs in addition to fetches and inputs. *)
Theorem checked_run visible p writes n : forall s t u,agree visible s u ->
 (forall a,G.executable p a=true \/ G.readable p a=true -> visible a) ->
 G.run p writes n s=Some t -> exists v,G.run p writes n u=Some v /\ agree visible t v.
Proof.
 induction n as [|n IH];intros s t u H V Run.
 - cbn in Run;injection Run as <-;exists u;auto.
 - cbn [G.run] in Run |- *;destruct (G.step p writes s) as [w|] eqn:One; [|discriminate].
   destruct (checked_step _ _ _ _ _ _ H V One) as [x [Step HX]]. rewrite Step;exact (IH _ _ _ HX V Run).
Qed.

(* [State.same] is agreement on every byte, so the plain machine cannot tell
   two such states apart either: they take the same steps, fail together,
   and stay observably equal. A theorem can therefore describe a state by
   its canonical reads alone. *)
Lemma same_agree s t : same s t <-> agree (fun _=>True) s t.
Proof.
 split.
 - intros (PC & R & V & K & Z & C & B);constructor;auto.
 - intros H;repeat split;try apply H;intros;apply H;auto.
Qed.

Theorem step_same pol s u t : same s u -> Step.step pol s=Some t ->
 exists v,Step.step pol u=Some v /\ same t v.
Proof.
 intros S One;apply same_agree in S;unfold Step.step in *.
 destruct (decode (window s)) as [[n i]|] eqn:D; [|discriminate].
 rewrite (fetch _ _ _ _ _ S D (fun _ _=>I)),<-(pc_eq S).
 assert (C:covered s u (G.operand_reads s i (rip s+Z.of_nat n))) by (intros a m _ x _;apply (byte_eq S),I).
 pose proof (exec_agrees_on_operands _ i (rip s+Z.of_nat n) pol s u S C) as E;rewrite One in E.
 destruct (exec pol i (rip s+Z.of_nat n) u) as [v|]; [exists v;split;[reflexivity|apply same_agree,E]|contradiction].
Qed.

Theorem run_same pol n s u t : same s u -> Step.run pol n s=Some t ->
 exists v,Step.run pol n u=Some v /\ same t v.
Proof. exact (Runs.iterate_simulation same (Step.step pol) (Step.step pol) (step_same pol) n s u t). Qed.

Theorem checked_run_same p pol n s u t : same s u -> G.run p pol n s=Some t ->
 exists v,G.run p pol n u=Some v /\ same t v.
Proof.
 intros S Run;destruct (checked_run (fun _=>True) p pol n s t u (proj1 (same_agree _ _) S) (fun _ _=>I) Run) as [v [R A]].
 exists v;split;[exact R|apply same_agree,A].
Qed.
