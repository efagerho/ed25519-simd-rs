(* The wrapper from its first instruction through RET: three pushes,
   copies of the arguments, five calls with their argument setup, three
   pops and the return. Between calls it keeps its saved slots and copies;
   each call is the callee's own contract run under the wrapper's
   permissions. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Policy ByteRanges.
From Machine.core.theory Require Import Symbolic.
From Machine.core.theory Require Permissions SysV.
From Machine Require Import sym.regions.FlatMemory sym.regions.MemoryGeometry sym.regions.RegionCore.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.Double4 Require Double4Spec.
From Ed25519Simd.CachedAdd Require Import CachedAddABI CachedAddSpec.
From Ed25519Simd.LadderStep Require Import LinkedBytes Callees Audit.
From Ed25519Simd.LadderStep Require Import CallSites.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=LinkedBytes.symbol_bytes.

Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition entry := Eval vm_compute in block 0 7.
Definition odd := Eval vm_compute in block 19 5.
Definition second := Eval vm_compute in block 40 2.
Definition base := Eval vm_compute in block 48 5.
Definition even := Eval vm_compute in block 74 5.
Definition epilogue := Eval vm_compute in block 98 4.
Lemma blocks : decode_block 7 [(0,code)] 0=Some entry /\ decode_block 5 [(0,code)] 19=Some odd /\
 decode_block 2 [(0,code)] 40=Some second /\ decode_block 5 [(0,code)] 48=Some base /\
 decode_block 5 [(0,code)] 74=Some even /\ decode_block 4 [(0,code)] 98=Some epilogue.
Proof. vm_compute;repeat split. Qed.

Lemma words_load s b k : words s b k=load 8 s (b+8*Z.of_nat k).
Proof. reflexivity. Qed.

Section Wrapper.
Variables (slide sc pad pt cache:Z) (full:bool).
Hypothesis Place:placement_ok slide sc pad pt cache.
Local Notation perm:=(permissions slide sc pad pt cache).
Local Notation pol:=(store_policy sc pad pt).
Local Notation o:=(slide+wrapper_pc).

Lemma fit : 0<=o /\ o+Z.of_nat(length code)<=2^64.
Proof. destruct (code_regions _ _ _ _ _ Place _ _ (or_introl eq_refl)) as [F _];exact F. Qed.
Lemma texts_ro b raw : In (b,raw) texts -> forall j,(j<length raw)%nat -> State.writable pol (slide+b+Z.of_nat j)=false.
Proof.
 intros Member j J;destruct (State.writable pol _) eqn:Wr;[|reflexivity];exfalso.
 assert (Text:In(b,Z.of_nat(length raw)) [(wrapper_pc,wrapper_size);(double4_pc,dsize);(cached_pc,asize)])
  by (destruct Member as [Eq|[Eq|[Eq|[]]]];injection Eq as <- <-;repeat first [left;reflexivity|right]).
 apply permits in Wr;destruct (code_regions _ _ _ _ _ Place _ _ Text) as [_ [P [_ S]]].
 unfold writable,disjoint in *;lia.
Qed.
Lemma ro : forall j,(j<length code)%nat -> State.writable pol (o+Z.of_nat j)=false.
Proof. exact (texts_ro _ _ (or_introl eq_refl)). Qed.
Lemma text : forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true.
Proof. intros j J;apply (BlockAccess.image_member slide texts wrapper_pc code);[now left|lia]. Qed.
Lemma stack_read : forall x,sc-16<=x<sc+1328+pad -> G.readable perm x=true.
Proof. intros x X;eapply RegionAccess.byte_region with (base:=sc-16) (size:=1344+pad);[now right;right;left|lia]. Qed.
Lemma stack_write : forall x,sc-16<=x<sc+1320+pad -> State.writable pol x=true.
Proof. intros x X;apply permits;unfold writable;lia. Qed.
Lemma cache_ro x : cache<=x<cache+3520 -> State.writable pol x=false.
Proof.
 intro C;destruct (State.writable pol x) eqn:Wr;[|reflexivity];apply permits in Wr.
 pose proof (cache_point _ _ _ _ _ Place);pose proof (cache_stack _ _ _ _ _ Place);unfold writable,disjoint in *;lia.
Qed.
Lemma code_kept s t n : G.run perm pol n s=Some t -> (forall b raw,In (b,raw) texts -> loaded s (slide+b) raw) ->
 forall b raw,In (b,raw) texts -> loaded t (slide+b) raw.
Proof. intros Run Code b raw I;exact (run_loaded _ _ _ _ _ _ _ Run (Code _ _ I) (texts_ro _ _ I)). Qed.

(* The wrapper between calls: its three saved slots, the copies of its
   arguments in RBX, R12 and R13, and every byte its policy excludes. *)
Record ready s u off : Prop := {
 r_code : forall b raw,In (b,raw) texts -> loaded u (slide+b) raw;
 r_pc : rip u=w64(o+off);
 r_sp : reg u RSP=sc+1320+pad-24;
 r_rbx : reg u RBX=pt; r_r12 : reg u R12=cache; r_r13 : reg u R13=flag_word full;
 r_rbp : reg u RBP=reg s RBP; r_r14 : reg u R14=reg s R14; r_r15 : reg u R15=reg s R15;
 r_s13 : load 8 u (sc+1320+pad-24)=reg s R13;
 r_s12 : load 8 u (sc+1320+pad-16)=reg s R12;
 r_s3 : load 8 u (sc+1320+pad-8)=reg s RBX;
 r_out : forall x,State.writable pol x=false -> byte u x=byte s x
}.

Lemma resume s e u n off : G.run perm pol n e=Some u -> returned sc pad pt e u ->
 (forall b raw,In (b,raw) texts -> loaded e (slide+b) raw) ->
 load 8 e (reg e RSP)=w64(o+off) -> reg e RSP=sc+1288+pad ->
 reg e RBX=pt -> reg e R12=cache -> reg e R13=flag_word full ->
 reg e RBP=reg s RBP -> reg e R14=reg s R14 -> reg e R15=reg s R15 ->
 load 8 e (sc+1320+pad-24)=reg s R13 -> load 8 e (sc+1320+pad-16)=reg s R12 -> load 8 e (sc+1320+pad-8)=reg s RBX ->
 (forall x,State.writable pol x=false -> byte e x=byte s x) -> ready s u off.
Proof.
 intros Run (Link & Top & Saved & Frame) Code Ret SP B12 B13 B3 BP B14 B15 S13 S12 S3 Out.
 pose proof (stack_fits _ _ _ _ _ Place) as [Lo Hi];pose proof (point_stack _ _ _ _ _ Place) as PS.
 pose proof (pad_cases _ _ _ _ _ Place) as Pads;unfold disjoint in PS.
 assert (Slot:forall a,sc+1296+pad<=a<=sc+1312+pad -> load 8 u a=load 8 e a).
 { intros a A;apply load_ext;intros i I;apply Frame;lia. }
 constructor.
 - exact (code_kept _ _ _ Run Code).
 - rewrite Link,Ret;reflexivity.
 - rewrite Top,SP,w64_small by lia;ring.
 - rewrite Saved by (cbv;tauto);exact B12.
 - rewrite Saved by (cbv;tauto);exact B13.
 - rewrite Saved by (cbv;tauto);exact B3.
 - rewrite Saved by (cbv;tauto);exact BP.
 - rewrite Saved by (cbv;tauto);exact B14.
 - rewrite Saved by (cbv;tauto);exact B15.
 - rewrite Slot by lia;exact S13.
 - rewrite Slot by lia;exact S12.
 - rewrite Slot by lia;exact S3.
 - intros x X;rewrite (run_outside _ _ _ _ _ Run x X);apply Out,X.
Qed.

Ltac context_bounds :=
 pose proof fit as Fit;pose proof ro as RO;pose proof text as X;pose proof stack_read as SR;pose proof stack_write as SW;
 pose proof (stack_fits _ _ _ _ _ Place) as [Lo Hi];pose proof (point_fits _ _ _ _ _ Place) as [PL PH];
 pose proof (cache_fits _ _ _ _ _ Place) as [CL CH];pose proof (point_stack _ _ _ _ _ Place) as PS;
 pose proof (cache_stack _ _ _ _ _ Place) as CS;pose proof (cache_point _ _ _ _ _ Place) as CP;
 assert (FB:0<=flag_word full<=1) by (destruct full;cbv;split;congruence);
 pose proof (pad_cases _ _ _ _ _ Place) as Pads;unfold disjoint in PS,CS,CP;
 assert (WS:104<=Z.of_nat(length code)) by (vm_compute;discriminate).

Ltac name_entry e := match goal with |- exists k t,G.run _ _ k ?u=Some t /\ _ => rename u into e end.

Ltac resume_at s e u n off Call Back Run Code Out :=
 apply (resume s e u n off Call Back (code_kept _ _ _ Run Code));sym_eval;try lia;try reflexivity;
 intros x Nw;rewrite (run_outside _ _ _ _ _ Run x Nw);first [reflexivity|apply Out,Nw].
Ltac block_point :=
 intros k K;rewrite !words_load;apply load_ext;intros i I;sym_eval;reflexivity.
Ltac block_cache Run Out :=
 intros k K;cbn in K;rewrite !words_load;apply load_ext;intros i I;
 rewrite (run_outside _ _ _ _ _ Run) by (apply cache_ro;lia);symmetry;first [reflexivity|apply Out,cache_ro;lia].
Ltac add_call e Run Code off f a d :=
 eapply (run_call perm pol perm pol e (fun u=>returned sc pad pt e u /\
   cached_add_spec f a (words e pt) (words e (cache+d)) (words u pt)));
  [intros ? A;exact A|intros ? A;exact A|intros ? A;exact A| |];
 [destruct (add_at slide sc pad pt cache Place e (w64(o+off)) f a d) as (n & u & R & Back & Spec);
  [exact (code_kept _ _ _ Run Code _ _ (or_intror (or_intror (or_introl eq_refl))))
  |sym_eval;unfold LinkedBytes.wrapper_pc,LinkedBytes.cached_pc;f_equal;lia
  |sym_eval;lia|sym_eval;lia|sym_eval;lia|sym_eval;reflexivity|sym_eval;reflexivity|cbn [cache_length];lia|cbn [cache_length];lia
  |sym_eval;lia|rewrite w64_small;unfold wrapper_size;lia|exists n,u;exact (conj R (conj Back Spec))]|].
Ltac double_call e Run Code off :=
 eapply (run_call perm pol perm pol e (fun u=>returned sc pad pt e u /\
   Double4Spec.double4_spec (words e pt) (words u pt)));
  [intros ? A;exact A|intros ? A;exact A|intros ? A;exact A| |];
 [destruct (double_at slide sc pad pt cache Place e (w64(o+off))) as (n & u & R & Back & Spec);
  [exact (code_kept _ _ _ Run Code _ _ (or_intror (or_introl eq_refl)))
  |sym_eval;unfold LinkedBytes.wrapper_pc,LinkedBytes.double4_pc;f_equal;lia
  |sym_eval;lia|sym_eval;lia|sym_eval;lia|rewrite w64_small;unfold wrapper_size;lia
  |exists n,u;exact (conj R (conj Back Spec))]|].

Theorem wrapper s : (forall b raw,In (b,raw) texts -> loaded s (slide+b) raw) ->
 rip s=w64 o -> reg s RSP=sc+1320+pad -> reg s RDI=pt -> reg s RSI=cache -> reg s RDX=flag_word full ->
 exists k t,G.run perm pol k s=Some t /\ SysV.returns_to s t /\
 exists w1 w2 w3 w4,Double4Spec.double4_spec (words s pt) w1 /\ cached_add_spec false false w1 (words s cache) w2 /\
 Double4Spec.double4_spec w2 w3 /\ cached_add_spec true true w3 (words s (cache+1280)) w4 /\
 cached_add_spec full false w4 (words s (cache+2240)) (words t pt).
Proof.
 intros Code PC SP Pt Cs Fl.
 pose proof (Code _ _ (or_introl eq_refl)) as Map.
 context_bounds.
 assert (PC0:rip s=w64(o+0)) by (rewrite Z.add_0_r;exact PC).
 symbolic_on Map Fit RO X (proj1 blocks).
 intros Run1 _;name_entry e1.
 double_call e1 Run1 Code 19.
 intros n1 u1 Call1 [Back1 Spec1].
 assert (Ready1:ready s u1 19) by (resume_at s e1 u1 n1 19 Call1 Back1 Run1 Code PC).
 assert (W1:Double4Spec.double4_spec (words s pt) (words u1 pt)).
 { refine (Double4Spec.spec_ext _ _ _ _ _ (fun _ _=>eq_refl) Spec1);block_point. }
 destruct Ready1 as [C1 PC1 SP1 B1 B12 B13 BP1 B14 B15 S13 S12 S3 Out1].
 pose proof (C1 _ _ (or_introl eq_refl)) as Map1.
 symbolic_on Map1 Fit RO X (proj1 (proj2 blocks)).
 intros Run2 _;name_entry e2.
 add_call e2 Run2 C1 40 false false 0.
 intros n2 u2 Call2 [Back2 Spec2].
 assert (Ready2:ready s u2 40) by (resume_at s e2 u2 n2 40 Call2 Back2 Run2 C1 Out1).
 assert (W2:cached_add_spec false false (words u1 pt) (words s cache) (words u2 pt)).
 { rewrite Z.add_0_r in Spec2;refine (CachedAddSpec.spec_ext _ _ _ _ _ _ _ _ _ _ (fun _ _=>eq_refl) Spec2);[block_point|block_cache Run2 Out1]. }
 clear C1 PC1 SP1 B1 B12 B13 BP1 B14 B15 S13 S12 S3 Map1.
 destruct Ready2 as [C2 PC2 SP2 B1 B12 B13 BP1 B14 B15 S13 S12 S3 Out2].
 pose proof (C2 _ _ (or_introl eq_refl)) as Map2.
 symbolic_on Map2 Fit RO X (proj1 (proj2 (proj2 blocks))).
 intros Run3 _;name_entry e3.
 double_call e3 Run3 C2 48.
 intros n3 u3 Call3 [Back3 Spec3].
 assert (Ready3:ready s u3 48) by (resume_at s e3 u3 n3 48 Call3 Back3 Run3 C2 Out2).
 assert (W3:Double4Spec.double4_spec (words u2 pt) (words u3 pt)).
 { refine (Double4Spec.spec_ext _ _ _ _ _ (fun _ _=>eq_refl) Spec3);block_point. }
 clear C2 PC2 SP2 B1 B12 B13 BP1 B14 B15 S13 S12 S3 Map2.
 destruct Ready3 as [C3 PC3 SP3 B1 B12 B13 BP1 B14 B15 S13 S12 S3 Out3].
 pose proof (C3 _ _ (or_introl eq_refl)) as Map3.
 symbolic_on Map3 Fit RO X (proj1 (proj2 (proj2 (proj2 blocks)))).
 intros Run4 _;name_entry e4.
 add_call e4 Run4 C3 74 true true 1280.
 intros n4 u4 Call4 [Back4 Spec4].
 assert (Ready4:ready s u4 74) by (resume_at s e4 u4 n4 74 Call4 Back4 Run4 C3 Out3).
 assert (W4:cached_add_spec true true (words u3 pt) (words s (cache+1280)) (words u4 pt)).
 { refine (CachedAddSpec.spec_ext _ _ _ _ _ _ _ _ _ _ (fun _ _=>eq_refl) Spec4);[block_point|block_cache Run4 Out3]. }
 clear C3 PC3 SP3 B1 B12 B13 BP1 B14 B15 S13 S12 S3 Map3.
 destruct Ready4 as [C4 PC4 SP4 B1 B12 B13 BP1 B14 B15 S13 S12 S3 Out4].
 pose proof (C4 _ _ (or_introl eq_refl)) as Map4.
 symbolic_on Map4 Fit RO X (proj1 (proj2 (proj2 (proj2 (proj2 blocks))))).
 intros Run5 _;name_entry e5.
 add_call e5 Run5 C4 98 full false 2240.
 intros n5 u5 Call5 [Back5 Spec5].
 assert (Ready5:ready s u5 98) by (resume_at s e5 u5 n5 98 Call5 Back5 Run5 C4 Out4).
 assert (W5:forall t,(forall k,(k<160)%nat -> words t pt k=words u5 pt k) ->
   cached_add_spec full false (words u4 pt) (words s (cache+2240)) (words t pt)).
 { intros t T;refine (CachedAddSpec.spec_ext _ _ _ _ _ _ _ _ _ _ T Spec5);[block_point|block_cache Run5 Out4]. }
 clear C4 PC4 SP4 B1 B12 B13 BP1 B14 B15 S13 S12 S3 Map4.
 destruct Ready5 as [C5 PC5 SP5 B1 B12 B13 BP1 B14 B15 S13 S12 S3 Out5].
 pose proof (C5 _ _ (or_introl eq_refl)) as Map5.
 assert (Back:load 8 u5 (sc+1320+pad)=load 8 s (sc+1320+pad)).
 { apply load_ext;intros i I;apply Out5;destruct (State.writable pol _) eqn:Wr;[|reflexivity];apply permits in Wr;unfold writable in Wr;lia. }
 assert (SP0:reg s RSP=sc+1320+pad) by exact SP.
 assert (S12':load 8 u5 (sc+1320+pad-24+8)=reg s R12) by (replace (sc+1320+pad-24+8) with (sc+1320+pad-16) by ring;exact S12).
 assert (S3':load 8 u5 (sc+1320+pad-24+16)=reg s RBX) by (replace (sc+1320+pad-24+16) with (sc+1320+pad-8) by ring;exact S3).
 exists 4%nat.
 symbolic Map5 Fit RO X (proj2 (proj2 (proj2 (proj2 (proj2 blocks))))).
 - split;[sym_eval;replace (sc+1320+pad-24+24) with (sc+1320+pad) by ring;exact Back|split;[sym_eval;lia|]].
   intros g G;apply SysV.saved_number in G;cbv [SysV.callee_saved In] in G;
   destruct G as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];sym_eval;reflexivity.
 - exists (words u1 pt),(words u2 pt),(words u3 pt),(words u4 pt);split;[exact W1|split;[exact W2|split;[exact W3|split;[exact W4|]]]].
   apply W5;block_point.
Qed.
End Wrapper.
