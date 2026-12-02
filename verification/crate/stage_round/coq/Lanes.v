(* The 24 load blocks of the staging routine. Each lane block computes its
   table entry address from one or two signed digits and loads that entry's
   words into four or three vector registers. The address arithmetic is
   proved once for each scalar block shape; the loads are walked per lane. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Policy ByteRanges.
From Machine.core.theory Require Import Symbolic.
From Machine.core.theory Require Permissions.
From Machine Require Import sym.regions.MemoryGeometry.
From Curve25519 Require Import SignedRadix16.
From Ed25519Simd.StageRound Require ObjectBytes.
From Machine.core.theory Require Import SymbolicBlocks.
From Ed25519Simd.StageRound Require Import Audit Digits.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=ObjectBytes.symbol_bytes.

Definition key_scalar n1 d1 n5 d2 : list instruction :=
 [(n1,MOVZXrm false RAX (Mem R8 None d1));(3%nat,ALUri And W32 RAX 15 Imm8);(3%nat,ALUri Xor W32 RAX 7 Imm8);
  (6%nat,IMUL3 W32 RAX RAX 160 false);(n5,ALUrm Add W64 RAX (Mem RSI None d2))].
Definition base_scalar n1 d1 : list instruction :=
 [(n1,MOVZXrm true RAX (Mem RCX None d1));(3%nat,MOVrr W32 R11 RAX);(4%nat,SHIFT false W32 R11 4);
  (3%nat,ALUri And W32 RAX 15 Imm8);(7%nat,ALUri And W32 R11 240 Imm32);(3%nat,ALUrr Or W32 RAX R11);
  (5%nat,ALUri Xor W32 RAX 136 ImmAcc);(3%nat,IMUL3 W32 RAX RAX 120 true)].

Section Lanes.
Variable c:state.
Hypothesis P:placement (rip c) (Z.of_nat(length code)) c.
Local Notation o:=(rip c).
Local Notation perm:=(access c o code).
Local Notation pol:=(policy c).

Lemma fit : 0<=o /\ o+Z.of_nat(length code)<=2^64.
Proof. exact (proj1 (code_range _ _ _ P)). Qed.
Lemma ro : forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false.
Proof.
 intros j J;cbn [policy writable];destruct (code_range _ _ _ P) as [_ D];unfold disjoint in D.
 apply Bool.not_true_iff_false;rewrite GuardFacts.within_spec;lia.
Qed.
Lemma text : forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true.
Proof. intros j J;cbn [access G.executable];apply GuardFacts.within_spec;lia. Qed.
Lemma region a n : In (a,n) (sources c) -> forall x,a<=x<a+n -> G.readable perm x=true.
Proof.
 intros Member x X;cbn [access G.readable];apply existsb_exists;exists (a,n);split;[exact Member|].
 apply GuardFacts.within_spec,X.
Qed.
Lemma lane_region j r : (j<8)%nat -> In r (lane_sources c j) -> In r (sources c).
Proof. intros J R;apply in_or_app;right;apply in_flat_map;exists j;split;[apply in_seq;lia|exact R]. Qed.
Lemma mem_load u n a : (forall x,~destination c x -> byte u x=byte c x) ->
 a+Z.of_nat n<=reg c RDI \/ reg c RDI+3520<=a -> load n u a=load n c a.
Proof. intros M D;apply load_ext;intros i I;apply M;unfold destination;lia. Qed.
Lemma byte_legal x : -8<=signed_byte (byte c x)<8 -> legal (byte c x).
Proof. intro S;split;[unfold byte;apply Z.mod_pos_bound;lia|exact S]. Qed.

(* Each selected entry lies in its table, which the output does not overlap. *)
Lemma entry_range k l : (l<8)%nat -> 0<=selected c k l /\ selected c k l+8*Z.of_nat(columns k)<=2^64 /\
 (selected c k l+8*Z.of_nat(columns k)<=reg c RDI \/ reg c RDI+3520<=selected c k l).
Proof.
 intro L;pose proof (signed_digits _ _ _ P R8 l 0 (or_intror eq_refl) L ltac:(lia)).
 pose proof (signed_digits _ _ _ P R8 l 1 (or_intror eq_refl) L ltac:(lia)).
 pose proof (signed_digits _ _ _ P RCX l 0 (or_introl eq_refl) L ltac:(lia)).
 pose proof (signed_digits _ _ _ P RCX l 1 (or_introl eq_refl) L ltac:(lia)).
 pose proof (key_range _ _ _ P l L) as [[KL KH] KD];pose proof (affine_range _ _ _ P) as [[AL AH] AD].
 unfold disjoint in KD,AD;destruct k;unfold selected,parity;cbn [columns Z.of_nat Pos.of_succ_nat Pos.succ];lia.
Qed.

Record regs_kept u : Prop := {
 k_rcx : reg u RCX=reg c RCX+reg c R9*2;
 k_r8 : reg u R8=reg c R8+reg c R9*2;
 k_rdx : reg u RDX=reg c RDX; k_rsi : reg u RSI=reg c RSI; k_rdi : reg u RDI=reg c RDI;
 k_mem : forall x,~destination c x -> byte u x=byte c x
}.

Lemma key_scalar_walk k l n1 d1 n5 d2 b u post : In (n1,n5) [(5,3);(5,4);(8,4);(4,3)]%nat -> (l<8)%nat -> k<>Base ->
 disp_value 1 d1=64*Z.of_nat l+parity k -> disp_value 1 d2=8*Z.of_nat l -> regs_kept u ->
 (forall t,rip t=w64(b+(0+BlockWalk.bytes (key_scalar n1 d1 n5 d2))) -> reg t RAX=selected c k l-160 ->
   (forall g,g<>RAX -> reg t g=reg u g) -> (forall z j,lane t z j=lane u z j) -> (forall x,byte t x=byte u x) -> post t) ->
 walk (G.readable perm) pol b 0 (key_scalar n1 d1 n5 d2) post u.
Proof.
 intros Len L K D1 D2 [Kcx K8 Kdx Ksi Kdi Mem] Post.
 pose proof (digits_range _ _ _ P R8 (or_intror eq_refl)) as [[DL DH] D8].
 pose proof (pair_range _ _ _ P) as N9.
 pose proof (pointers_range _ _ _ P) as [[PL PH] DP].
 assert (Digit:forall x,digit_addr c R8 l 0<=x<digit_addr c R8 l 0+2 -> G.readable perm x=true).
 { apply region,(lane_region l);[lia|right;left;reflexivity]. }
 unfold digit_addr in Digit.
 assert (Ptr:forall x,reg c RSI<=x<reg c RSI+64 -> G.readable perm x=true) by (apply region;left;reflexivity).
 assert (Pk:0<=parity k<=1) by (destruct k;cbn;lia).
 destruct Len as [E|[E|[E|[E|[]]]]];injection E as <- <-;
 sym_run ltac:(idtac;first [sym_side|fail]);
 match goal with |- post ?t => apply Post end.
 all: try (intros;sym_eval;reflexivity).
 all: (sym_eval;unfold disjoint in D8,DP;
   rewrite (mem_load u 8) by (first [exact Mem|lia]);
   match goal with |- context [byte ?v ?A] => rewrite (Mem A) by (unfold destination;lia);
     replace A with (digit_addr c R8 l (parity k)) by (unfold digit_addr;lia) end;
   match goal with |- context [(w64 (Z.lxor (w64 (Z.land (w64 ?b) 15 mod 2^32)) 7 mod 2^32) * 160) mod 2^32] =>
     change ((w64 (Z.lxor (w64 (Z.land (w64 b) 15 mod 2^32)) 7 mod 2^32) * 160) mod 2^32) with (key_index b);
     rewrite (key_offset b) by (apply byte_legal,(signed_digits _ _ _ P R8 l (parity k));auto;lia) end;
   pose proof (signed_digits _ _ _ P R8 l (parity k) (or_intror eq_refl) L Pk) as S;
   pose proof (key_range _ _ _ P l L) as [[KL KH] _];
   match goal with |- context [load 8 c ?Y] => replace Y with (reg c RSI+8*Z.of_nat l) by lia end;
   change (load 8 c (reg c RSI+8*Z.of_nat l)) with (key_table c l);
   destruct k;[|contradiction|];unfold selected,digit in *;sym_small;lia).
Qed.

Lemma base_scalar_walk l n1 d1 b u post : In n1 [3;4;7]%nat -> (l<8)%nat ->
 disp_value 1 d1=64*Z.of_nat l -> regs_kept u ->
 (forall t,rip t=w64(b+(0+BlockWalk.bytes (base_scalar n1 d1))) -> reg t RAX=selected c Base l-reg c RDX ->
   (forall g,g<>RAX -> g<>R11 -> reg t g=reg u g) -> (forall z j,lane t z j=lane u z j) -> (forall x,byte t x=byte u x) -> post t) ->
 walk (G.readable perm) pol b 0 (base_scalar n1 d1) post u.
Proof.
 intros Len L D1 [Kcx K8 Kdx Ksi Kdi Mem] Post.
 pose proof (digits_range _ _ _ P RCX (or_introl eq_refl)) as [[DL DH] DC].
 pose proof (pair_range _ _ _ P) as N9.
 assert (Digit:forall x,digit_addr c RCX l 0<=x<digit_addr c RCX l 0+2 -> G.readable perm x=true).
 { apply region,(lane_region l);[lia|left;reflexivity]. }
 unfold digit_addr in Digit.
 destruct Len as [<-|[<-|[<-|[]]]];
 sym_run ltac:(idtac;first [sym_side|fail]);
 match goal with |- post ?t => apply Post end.
 all: try (intros;sym_eval;reflexivity).
 all: (sym_eval;unfold disjoint in DC;
   rewrite (mem_load u 2) by (first [exact Mem|lia]);
   match goal with |- context [load 2 c ?A] =>
     replace (load 2 c A) with (byte c (digit_addr c RCX l 0)+256*byte c (digit_addr c RCX l 1))
       by (unfold load,digit_addr;cbn [read_le];f_equal;[f_equal;lia|f_equal;rewrite Z.add_0_r;f_equal;lia]) end;
   match goal with |- context [(w64 (Z.lxor (w64 (Z.lor (w64 (Z.land (w64 ?w) 15 mod 2^32))
     (w64 (Z.land (w64 (Z.shiftr (w64 (w64 ?w mod 2^32) mod 2^32) 4 mod 2^32)) 240 mod 2^32)) mod 2^32)) 136 mod 2^32) * 120) mod 2^32] =>
     change ((w64 (Z.lxor (w64 (Z.lor (w64 (Z.land (w64 w) 15 mod 2^32))
     (w64 (Z.land (w64 (Z.shiftr (w64 (w64 w mod 2^32) mod 2^32) 4 mod 2^32)) 240 mod 2^32)) mod 2^32)) 136 mod 2^32) * 120) mod 2^32)
     with (base_index w) end;
   rewrite base_offset by (apply byte_legal,(signed_digits _ _ _ P RCX l);auto;lia);
   pose proof (signed_digits _ _ _ P RCX l 0 (or_introl eq_refl) L ltac:(lia));
   pose proof (signed_digits _ _ _ P RCX l 1 (or_introl eq_refl) L ltac:(lia));
   unfold selected,digit in *;sym_small;lia).
Qed.

(* What one lane block leaves in the vector registers: the whole entry row
   for its full register, and a quarter row in each of its half registers,
   in the lower or the upper four lanes. *)
Definition halves k : list (nat*nat) := match k with Base=>[(0,8);(4,11)] | _=>[(0,0);(4,4);(8,16)] end%nat.
Definition full_col k : nat := match k with Base=>0 | _=>8 end.
Definition lane_reg (l:nat) : nat := l mod 2+2*(l/4).
Definition upper (l:nat) : bool := (2 <=? l mod 4)%nat.
Definition entry_word k l (col:nat) := load 8 c (selected c k l+8*Z.of_nat col).
Definition half k l (u t:state) r col := forall j,(j<8)%nat -> lane t (lane_reg l+r) j=
 if upper l then (if (j <? 4)%nat then lane u (lane_reg l+r) j else entry_word k l (col+(j-4)))
 else (if (j <? 4)%nat then entry_word k l (col+j) else 0).
Definition loaded_lanes k l u t :=
 (forall j,(j<8)%nat -> lane t (16+l) j=entry_word k l (full_col k+j)) /\
 fold_right (fun '(r,col) P=>half k l u t r col /\ P) True (halves k) /\
 (forall z j,z<>(16+l)%nat -> fold_right (fun '(r,_) P=>z<>(lane_reg l+r)%nat /\ P) True (halves k) -> lane t z j=lane u z j).
Definition steps k : nat := match k with Base=>11 | _=>9 end.
Definition lane_block k l off off' := forall u,loaded u o code -> rip u=w64(o+off) -> regs_kept u ->
 exists t,G.run perm pol (steps k) u=Some t /\ rip t=w64(o+off') /\
 (forall g,g<>RAX -> g<>R11 -> reg t g=reg u g) /\ (forall x,byte t x=byte u x) /\ loaded_lanes k l u t.

Ltac lane_finish Vv Bv :=
 first [intros z j ? H;cbn [fold_right] in H;repeat match type of H with _/\_ => destruct H as [? H] end;sym_eval;apply Vv
  |intros j J;sym_eval;unfold entry_word;destruct (Nat.ltb_spec j 4);destruct (Nat.leb_spec 4 j);try lia;
   cbn [Bool.eqb];rewrite ?w64_vload,?w64_lane;try reflexivity;try (apply Vv);unfold vload;
   try (rewrite (Nat.mod_small j 4) by lia);
   try (replace (j mod 4)%nat with (j-4)%nat by (first [apply Nat.mod_unique with 1%nat|symmetry;apply Nat.mod_unique with 1%nat];lia));
   rewrite (mem_load _ 8) by (first [exact Bv|lia]);f_equal;lia].

Ltac lane_tac k l scalar Dec :=
 let u:=fresh "u" in let Map:=fresh "Map" in let PC:=fresh "PC" in let K:=fresh "K" in
 intros u Map PC K;unfold loaded_lanes,half;cbn [halves full_col lane_reg upper fold_right steps Nat.add Nat.mul Nat.modulo Nat.div Nat.divmod fst snd Nat.leb Nat.sub];
 pose proof fit as Fit;pose proof ro as RO;pose proof text as X;
 eapply (walk_symbol _ _ _ _ _ _ _ _ _ Map Fit RO X Dec);[reflexivity|exact PC|];
 apply walk_app;match goal with |- walk _ _ _ ?off _ _ _ => apply (walk_moved _ _ _ (o+off) 0);[lia|] end;
 scalar;
 let v:=fresh "v" in let PCv:=fresh "PCv" in let Av:=fresh "Av" in let Gv:=fresh "Gv" in let Vv:=fresh "Vv" in let Bv:=fresh "Bv" in
 intros v PCv Av Gv Vv Bv;
 destruct K as [Kcx K8 Kdx Ksi Kdi Mem];
 assert (Dv:reg v RDX=reg c RDX) by (rewrite Gv by discriminate;exact Kdx);
 assert (Mv:forall x,~destination c x -> byte v x=byte c x) by (intros x D;rewrite Bv;apply Mem,D);
 pose proof (entry_range k l ltac:(lia)) as (SL & SH & SD);
 assert (Sel:forall x,selected c k l<=x<selected c k l+8*Z.of_nat(columns k) -> G.readable perm x=true)
   by (apply region,(lane_region l);[lia|right;right;apply in_map_iff;exists k;split;[reflexivity|cbn;tauto]]);
 cbn [columns Z.of_nat Pos.of_succ_nat Pos.succ] in Sel,SH,SD;
 sym_run ltac:(idtac;first [sym_side|fail]);
 try (intros g ? ?;sym_eval;apply Gv;assumption);try (intros x;sym_eval;apply Bv);
 lane_finish Vv Mv.

Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition lane_odd0 := Eval vm_compute in block 8 9.
Lemma lane_odd0_dec : decode_block 9 [(0,code)] 8=Some (key_scalar 5 (Disp8 1) 3 NoDisp++skipn 5 lane_odd0).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_odd0_ok : lane_block Odd 0 8 62.
Proof. lane_tac Odd 0%nat ltac:(apply (key_scalar_walk Odd 0);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_odd0_dec. Qed.
Definition lane_odd1 := Eval vm_compute in block 62 9.
Lemma lane_odd1_dec : decode_block 9 [(0,code)] 62=Some (key_scalar 5 (Disp8 65) 4 (Disp8 8)++skipn 5 lane_odd1).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_odd1_ok : lane_block Odd 1 62 117.
Proof. lane_tac Odd 1%nat ltac:(apply (key_scalar_walk Odd 1);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_odd1_dec. Qed.
Definition lane_odd2 := Eval vm_compute in block 117 9.
Lemma lane_odd2_dec : decode_block 9 [(0,code)] 117=Some (key_scalar 8 (Disp32 129) 4 (Disp8 16)++skipn 5 lane_odd2).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_odd2_ok : lane_block Odd 2 117 175.
Proof. lane_tac Odd 2%nat ltac:(apply (key_scalar_walk Odd 2);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_odd2_dec. Qed.
Definition lane_odd3 := Eval vm_compute in block 175 9.
Lemma lane_odd3_dec : decode_block 9 [(0,code)] 175=Some (key_scalar 8 (Disp32 193) 4 (Disp8 24)++skipn 5 lane_odd3).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_odd3_ok : lane_block Odd 3 175 233.
Proof. lane_tac Odd 3%nat ltac:(apply (key_scalar_walk Odd 3);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_odd3_dec. Qed.
Definition lane_odd4 := Eval vm_compute in block 233 9.
Lemma lane_odd4_dec : decode_block 9 [(0,code)] 233=Some (key_scalar 8 (Disp32 257) 4 (Disp8 32)++skipn 5 lane_odd4).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_odd4_ok : lane_block Odd 4 233 291.
Proof. lane_tac Odd 4%nat ltac:(apply (key_scalar_walk Odd 4);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_odd4_dec. Qed.
Definition lane_odd5 := Eval vm_compute in block 291 9.
Lemma lane_odd5_dec : decode_block 9 [(0,code)] 291=Some (key_scalar 8 (Disp32 321) 4 (Disp8 40)++skipn 5 lane_odd5).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_odd5_ok : lane_block Odd 5 291 349.
Proof. lane_tac Odd 5%nat ltac:(apply (key_scalar_walk Odd 5);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_odd5_dec. Qed.
Definition lane_odd6 := Eval vm_compute in block 349 9.
Lemma lane_odd6_dec : decode_block 9 [(0,code)] 349=Some (key_scalar 8 (Disp32 385) 4 (Disp8 48)++skipn 5 lane_odd6).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_odd6_ok : lane_block Odd 6 349 407.
Proof. lane_tac Odd 6%nat ltac:(apply (key_scalar_walk Odd 6);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_odd6_dec. Qed.
Definition lane_odd7 := Eval vm_compute in block 407 9.
Lemma lane_odd7_dec : decode_block 9 [(0,code)] 407=Some (key_scalar 8 (Disp32 449) 4 (Disp8 56)++skipn 5 lane_odd7).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_odd7_ok : lane_block Odd 7 407 465.
Proof. lane_tac Odd 7%nat ltac:(apply (key_scalar_walk Odd 7);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_odd7_dec. Qed.
Definition lane_base0 := Eval vm_compute in block 920 11.
Lemma lane_base0_dec : decode_block 11 [(0,code)] 920=Some (base_scalar 3 NoDisp++skipn 8 lane_base0).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_base0_ok : lane_block Base 0 920 970.
Proof. lane_tac Base 0%nat ltac:(apply (base_scalar_walk 0);[cbn;tauto|lia|reflexivity|exact K|]) lane_base0_dec. Qed.
Definition lane_base1 := Eval vm_compute in block 970 11.
Lemma lane_base1_dec : decode_block 11 [(0,code)] 970=Some (base_scalar 4 (Disp8 64)++skipn 8 lane_base1).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_base1_ok : lane_block Base 1 970 1021.
Proof. lane_tac Base 1%nat ltac:(apply (base_scalar_walk 1);[cbn;tauto|lia|reflexivity|exact K|]) lane_base1_dec. Qed.
Definition lane_base2 := Eval vm_compute in block 1021 11.
Lemma lane_base2_dec : decode_block 11 [(0,code)] 1021=Some (base_scalar 7 (Disp32 128)++skipn 8 lane_base2).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_base2_ok : lane_block Base 2 1021 1084.
Proof. lane_tac Base 2%nat ltac:(apply (base_scalar_walk 2);[cbn;tauto|lia|reflexivity|exact K|]) lane_base2_dec. Qed.
Definition lane_base3 := Eval vm_compute in block 1084 11.
Lemma lane_base3_dec : decode_block 11 [(0,code)] 1084=Some (base_scalar 7 (Disp32 192)++skipn 8 lane_base3).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_base3_ok : lane_block Base 3 1084 1147.
Proof. lane_tac Base 3%nat ltac:(apply (base_scalar_walk 3);[cbn;tauto|lia|reflexivity|exact K|]) lane_base3_dec. Qed.
Definition lane_base4 := Eval vm_compute in block 1147 11.
Lemma lane_base4_dec : decode_block 11 [(0,code)] 1147=Some (base_scalar 7 (Disp32 256)++skipn 8 lane_base4).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_base4_ok : lane_block Base 4 1147 1201.
Proof. lane_tac Base 4%nat ltac:(apply (base_scalar_walk 4);[cbn;tauto|lia|reflexivity|exact K|]) lane_base4_dec. Qed.
Definition lane_base5 := Eval vm_compute in block 1201 11.
Lemma lane_base5_dec : decode_block 11 [(0,code)] 1201=Some (base_scalar 7 (Disp32 320)++skipn 8 lane_base5).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_base5_ok : lane_block Base 5 1201 1255.
Proof. lane_tac Base 5%nat ltac:(apply (base_scalar_walk 5);[cbn;tauto|lia|reflexivity|exact K|]) lane_base5_dec. Qed.
Definition lane_base6 := Eval vm_compute in block 1255 11.
Lemma lane_base6_dec : decode_block 11 [(0,code)] 1255=Some (base_scalar 7 (Disp32 384)++skipn 8 lane_base6).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_base6_ok : lane_block Base 6 1255 1318.
Proof. lane_tac Base 6%nat ltac:(apply (base_scalar_walk 6);[cbn;tauto|lia|reflexivity|exact K|]) lane_base6_dec. Qed.
Definition lane_base7 := Eval vm_compute in block 1318 11.
Lemma lane_base7_dec : decode_block 11 [(0,code)] 1318=Some (base_scalar 7 (Disp32 448)++skipn 8 lane_base7).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_base7_ok : lane_block Base 7 1318 1381.
Proof. lane_tac Base 7%nat ltac:(apply (base_scalar_walk 7);[cbn;tauto|lia|reflexivity|exact K|]) lane_base7_dec. Qed.
Definition lane_even0 := Eval vm_compute in block 1743 9.
Lemma lane_even0_dec : decode_block 9 [(0,code)] 1743=Some (key_scalar 4 NoDisp 3 NoDisp++skipn 5 lane_even0).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_even0_ok : lane_block Even 0 1743 1796.
Proof. lane_tac Even 0%nat ltac:(apply (key_scalar_walk Even 0);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_even0_dec. Qed.
Definition lane_even1 := Eval vm_compute in block 1796 9.
Lemma lane_even1_dec : decode_block 9 [(0,code)] 1796=Some (key_scalar 5 (Disp8 64) 4 (Disp8 8)++skipn 5 lane_even1).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_even1_ok : lane_block Even 1 1796 1851.
Proof. lane_tac Even 1%nat ltac:(apply (key_scalar_walk Even 1);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_even1_dec. Qed.
Definition lane_even2 := Eval vm_compute in block 1851 9.
Lemma lane_even2_dec : decode_block 9 [(0,code)] 1851=Some (key_scalar 8 (Disp32 128) 4 (Disp8 16)++skipn 5 lane_even2).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_even2_ok : lane_block Even 2 1851 1909.
Proof. lane_tac Even 2%nat ltac:(apply (key_scalar_walk Even 2);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_even2_dec. Qed.
Definition lane_even3 := Eval vm_compute in block 1909 9.
Lemma lane_even3_dec : decode_block 9 [(0,code)] 1909=Some (key_scalar 8 (Disp32 192) 4 (Disp8 24)++skipn 5 lane_even3).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_even3_ok : lane_block Even 3 1909 1967.
Proof. lane_tac Even 3%nat ltac:(apply (key_scalar_walk Even 3);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_even3_dec. Qed.
Definition lane_even4 := Eval vm_compute in block 1967 9.
Lemma lane_even4_dec : decode_block 9 [(0,code)] 1967=Some (key_scalar 8 (Disp32 256) 4 (Disp8 32)++skipn 5 lane_even4).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_even4_ok : lane_block Even 4 1967 2025.
Proof. lane_tac Even 4%nat ltac:(apply (key_scalar_walk Even 4);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_even4_dec. Qed.
Definition lane_even5 := Eval vm_compute in block 2025 9.
Lemma lane_even5_dec : decode_block 9 [(0,code)] 2025=Some (key_scalar 8 (Disp32 320) 4 (Disp8 40)++skipn 5 lane_even5).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_even5_ok : lane_block Even 5 2025 2083.
Proof. lane_tac Even 5%nat ltac:(apply (key_scalar_walk Even 5);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_even5_dec. Qed.
Definition lane_even6 := Eval vm_compute in block 2083 9.
Lemma lane_even6_dec : decode_block 9 [(0,code)] 2083=Some (key_scalar 8 (Disp32 384) 4 (Disp8 48)++skipn 5 lane_even6).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_even6_ok : lane_block Even 6 2083 2141.
Proof. lane_tac Even 6%nat ltac:(apply (key_scalar_walk Even 6);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_even6_dec. Qed.
Definition lane_even7 := Eval vm_compute in block 2141 9.
Lemma lane_even7_dec : decode_block 9 [(0,code)] 2141=Some (key_scalar 8 (Disp32 448) 4 (Disp8 56)++skipn 5 lane_even7).
Proof. vm_compute;reflexivity. Qed.
Lemma lane_even7_ok : lane_block Even 7 2141 2199.
Proof. lane_tac Even 7%nat ltac:(apply (key_scalar_walk Even 7);[cbn;tauto|lia|discriminate|reflexivity|reflexivity|exact K|]) lane_even7_dec. Qed.

(* The same effect as one update of the lane contents, and eight of them. *)
Definition half_value k l (f:nat -> nat -> Z) z col j :=
 if upper l then (if (j <? 4)%nat then f z j else entry_word k l (col+(j-4)))
 else (if (j <? 4)%nat then entry_word k l (col+j) else 0).
Definition upd k l (f:nat -> nat -> Z) z j :=
 if (z =? 16+l)%nat then entry_word k l (full_col k+j)
 else fold_right (fun '(r,col) rest=>if (z =? lane_reg l+r)%nat then half_value k l f z col j else rest) (f z j) (halves k).
Fixpoint loads k n (f:nat -> nat -> Z) z j := match n with O=>f z j | S m=>upd k m (loads k m f) z j end.

Lemma upd_ext k l f g z j : (f z j=g z j) -> upd k l f z j=upd k l g z j.
Proof. intro E;unfold upd,half_value;destruct k;cbn [halves fold_right];rewrite ?E;reflexivity. Qed.

Lemma loaded_upd k l u t : (l<8)%nat -> loaded_lanes k l u t -> forall z j,(j<8)%nat -> lane t z j=upd k l (lane u) z j.
Proof.
 intros L [F [H K]] z j J;unfold upd.
 assert (R:(lane_reg l<4)%nat) by (unfold lane_reg;pose proof (Nat.mod_upper_bound l 2);pose proof (Nat.div_lt_upper_bound l 4 2);lia).
 destruct (Nat.eqb_spec z (16+l)) as [->|Z16];[apply F,J|].
 destruct k;cbn [halves fold_right] in H,K|-*;unfold half in H;unfold half_value;
 repeat match type of H with _/\_ => let H':=fresh "H" in destruct H as [H' H] end;
 repeat (match goal with |- context [(z =? ?a)%nat] => destruct (Nat.eqb_spec z a) as [->|?] end;
   [solve [match goal with Hh:forall j:nat,_ -> _ |- _ => apply Hh,J end]|]);
 apply K;[exact Z16|..];repeat split;assumption.
Qed.

Definition offsets k : list Z := match k with
 | Odd=>[8;62;117;175;233;291;349;407;465] | Base=>[920;970;1021;1084;1147;1201;1255;1318;1381]
 | Even=>[1743;1796;1851;1909;1967;2025;2083;2141;2199] end.
Definition offset k l := nth l (offsets k) 0.
Lemma lane_blocks k l : (l<8)%nat -> lane_block k l (offset k l) (offset k (S l)).
Proof.
 intro L;destruct k;do 8 (destruct l as [|l];[cbn [offset offsets nth];first [exact lane_odd0_ok|exact lane_odd1_ok|exact lane_odd2_ok|exact lane_odd3_ok|exact lane_odd4_ok|exact lane_odd5_ok|exact lane_odd6_ok|exact lane_odd7_ok|exact lane_base0_ok|exact lane_base1_ok|exact lane_base2_ok|exact lane_base3_ok|exact lane_base4_ok|exact lane_base5_ok|exact lane_base6_ok|exact lane_base7_ok|exact lane_even0_ok|exact lane_even1_ok|exact lane_even2_ok|exact lane_even3_ok|exact lane_even4_ok|exact lane_even5_ok|exact lane_even6_ok|exact lane_even7_ok]|]);lia.
Qed.

Lemma kept_after u t : regs_kept u -> (forall g,g<>RAX -> g<>R11 -> reg t g=reg u g) -> (forall x,byte t x=byte u x) -> regs_kept t.
Proof.
 intros [Kcx K8 Kdx Ksi Kdi Mem] G B;constructor;try (rewrite G by discriminate;assumption).
 intros x D;rewrite B;apply Mem,D.
Qed.

Theorem phase_loads k n u : (n<=8)%nat -> loaded u o code -> rip u=w64(o+offset k 0) -> regs_kept u ->
 exists t,G.run perm pol (n*steps k) u=Some t /\ rip t=w64(o+offset k n) /\ loaded t o code /\
 (forall g,g<>RAX -> g<>R11 -> reg t g=reg u g) /\ (forall x,byte t x=byte u x) /\
 (forall z j,(j<8)%nat -> lane t z j=loads k n (lane u) z j).
Proof.
 intros N Map PC K;induction n as [|n IH].
 - exists u;repeat split;try reflexivity;assumption.
 - destruct (IH ltac:(lia)) as (t & Run & PCt & Mt & Gt & Bt & Lt).
   destruct (lane_blocks k n ltac:(lia) t Mt PCt (kept_after u t K Gt Bt)) as (t' & Run' & PC' & G' & B' & Ln).
   exists t';split;[replace (S n*steps k)%nat with (n*steps k+steps k)%nat by lia;exact (Permissions.run_append _ _ _ _ _ _ _ Run Run')|].
   split;[exact PC'|split;[exact (run_loaded _ _ _ _ _ _ _ Run' Mt ro)|]].
   split;[intros g A B;rewrite G',Gt by assumption;reflexivity|split;[intros x;rewrite B',Bt;reflexivity|]].
   intros z j J;rewrite (loaded_upd k n t t' ltac:(lia) Ln z j J);cbn [loads];apply upd_ext,Lt,J.
Qed.
End Lanes.
