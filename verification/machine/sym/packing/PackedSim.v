(* Packed register expressions and forwarded row stores on flat core memory. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.WordBounds sym.regions.ByteMemory
  sym.regions.MemoryGeometry sym.packing.PackedMemory sym.packing.PackedRegisterWords.
From Machine Require sym.packing.Packed sym.packing.IndexedRegisterWords.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Octets Policy Program RoundTrip.
From Machine Require Import sym.cursors.Related sym.cursors.VectorSim sym.packing.PackedView.
From Machine.core.theory Require Access.
Module Guard := Machine.core.Access.
Import ListNotations. Local Open Scope Z_scope.
Module P := Packed.

Definition instruction op := hd RET (P.core_of op).
Lemma singleton op : P.core_of op=[instruction op].
Proof. destruct op;try destruct wide;try destruct octets;reflexivity. Qed.
Lemma encoding op : P.encode op=encode (instruction op).
Proof. unfold P.encode;rewrite singleton;cbn [flat_map];apply app_nil_r. Qed.
Definition checked aligned rows op := P.valid_with_alignment aligned rows op && valid (instruction op).
Definition base e := LinkedCalls.regs e 7%nat.
Definition addr e row := base e+64*Z.of_nat row.

Record agrees rows e st c : Prop := {
  acc_ok : reg c RAX=P.value e (P.acc st);
  other_ok : forall g, g<>RAX -> reg c g=LinkedCalls.regs e (Correspond.gn g);
  vec_ok : forall r j,(j<8)%nat -> lane c r j=P.value e (P.qword (P.zmm st r) j);
  mem_ok : forall x, byte c x=LinkedCalls.mem (P.finish rows st e) x
}.

Lemma octet_read rows e st c r i : agrees rows e st c -> words e st -> (i<64)%nat ->
 vbyte (lane c r) i=P.value e (P.byte (P.zmm st r) i).
Proof.
 intros A W I. rewrite <-octet_at by (try exact I;apply (registers _ _ W)).
 unfold vbyte;rewrite (vec_ok _ _ _ _ A) by (apply Nat.div_lt_upper_bound;lia);reflexivity.
Qed.

Lemma row_address rows e st c next row : agrees rows e st c -> (row<rows)%nat ->
 fits64 (base e) (64*Z.of_nat rows) -> ea c 64 next (P.row_addr row)=addr e row.
Proof.
 intros A R [Lo Hi]. unfold P.row_addr,ea,addr. rewrite (other_ok _ _ _ _ A) by discriminate.
 cbn [Correspond.gn]. rewrite Z.add_0_r,disp_value_for by lia. apply w64_small;unfold base in *;lia.
Qed.

Lemma load_row rows e st c row j : agrees rows e st c -> words e st -> (row<rows)%nat -> (j<8)%nat ->
 vload c (addr e row) j=P.value e (match P.stores st row with Some v=>P.qword v j|None=>P.Load row j end).
Proof.
 intros A W R J;unfold vload. destruct (P.stores st row) as [v|] eqn:S.
 - assert (B:bounded e v) by exact (memory_rows _ _ W _ _ S).
   rewrite (load8_bytes _ _ (P.value e (P.qword v j)));[apply w64_small,qword_ok;assumption|].
   intros k K. replace (addr e row+8*Z.of_nat j+Z.of_nat k) with
     (LinkedCalls.regs e 7%nat+64*Z.of_nat row+Z.of_nat (8*j+k)) by (unfold addr,base;lia).
   rewrite (mem_ok _ _ _ _ A),row_byte,S by lia.
   rewrite <-octet_at by (try exact B;lia);unfold vbyte. destruct (lane_index j k K) as [D M];now rewrite D,M.
 - cbn [P.value]. unfold buffer_words,read_word.
   replace (LinkedCalls.regs e 7%nat+8*Z.of_nat(8*row+j)) with (addr e row+8*Z.of_nat j) by (unfold addr,base;lia).
   set (start:=addr e row+8*Z.of_nat j).
   assert (B:forall k,(k<8)%nat -> byte c (start+Z.of_nat k)=LinkedCalls.mem e (start+Z.of_nat k)).
   { intros k K. replace (start+Z.of_nat k) with (LinkedCalls.regs e 7%nat+64*Z.of_nat row+Z.of_nat(8*j+k))
       by (unfold start,addr,base;lia). rewrite (mem_ok _ _ _ _ A),row_byte,S by lia;reflexivity. }
   apply read_le_ext. intros k K. replace k with (Z.of_nat (Z.to_nat k)) by lia.
   apply B; lia.
Qed.

Definition kept c u := zf u=zf c /\ cf u=cf c /\ kmasks u=kmasks c.

Lemma with_pc_agrees rows e st c ip : agrees rows e st c -> agrees rows e st (with_pc c ip).
Proof. destruct 1;constructor;assumption. Qed.

Lemma vector rows e st c d v f : agrees rows e st c ->
 (forall j,(j<8)%nat -> w64(f j)=P.value e (P.qword v j)) ->
 agrees rows e (P.putv st d v) (set_vec c d f).
Proof.
 intros [A G V B] New;constructor;[exact A|exact G| |exact B].
 intros r j J;rewrite lane_set_vec;cbn [P.putv P.zmm];unfold P.update.
 destruct (r=?d)%nat;[apply New|apply V];exact J.
Qed.

Lemma store_row rows e st c pol row r : agrees rows e st c -> words e st -> (row<rows)%nat ->
 (forall x,base e<=x<base e+64*Z.of_nat rows -> writable pol x=true) ->
 exists u, store pol c (addr e row) 64 (vbytes (lane c r))=Some u /\
   kept c u /\ agrees rows e (P.step st (P.Store row r)) u.
Proof.
 intros A W R Allow. assert (Perm:permitted pol (addr e row) 64=true).
 { unfold permitted;apply forallb_forall;intros i I;apply in_seq in I;apply Allow;unfold addr;lia. }
 unfold store;rewrite Perm. eexists;split;[reflexivity|split;[repeat split;reflexivity|]].
 destruct A as [Ax G V B];constructor;[exact Ax|exact G|exact V|].
 intro x;rewrite store_writes_bytes by exact R. fold (base e) (addr e row).
 unfold State.byte;cbn [State.mem with_mem];unfold write_mem.
 change (Z.of_nat 64) with 64.
 destruct ((addr e row<=?x)&&(x<?addr e row+64)) eqn:In;[|exact (B x)].
 apply andb_true_iff in In as [L H];apply Z.leb_le in L;apply Z.ltb_lt in H.
 set (d:=x-addr e row). assert (D:0<=d<64) by (unfold d;lia).
 unfold vbytes. rewrite Z.mod_small by apply word_byte_bound.
 rewrite <- (octet_at e (P.zmm st r) (Z.to_nat d) (registers _ _ W r) ltac:(lia)).
 unfold vbyte. rewrite Z2Nat.inj_div,Nat2Z.inj_mod by lia.
 rewrite Z2Nat.id by lia.
 rewrite V by (apply Nat.div_lt_upper_bound;lia). reflexivity.
Qed.

Ltac register_step :=
  eexists;split;[reflexivity|split;[reflexivity|split;[repeat split;reflexivity|]]];apply with_pc_agrees.

Lemma scalar rows e st c n bits : agrees rows e st c -> 0<=n<2^bits -> bits<=64 ->
 agrees rows e (P.State (P.Lit n) (P.zmm st) (P.stores st)) (set_reg c RAX n).
Proof.
 intros [A G V M] N Max;constructor;[rewrite reg_set_reg_same;apply w64_small| |exact V|exact M].
 - change (0<=n<2^64);assert (2^bits<=2^64) by (apply Z.pow_le_mono_r;lia);lia.
 - intros r D;rewrite reg_set_reg_other by congruence;apply G,D.
Qed.

Lemma imm_bounds bits n : Bits.fits_unsigned bits n=true -> 0<=n<2^bits.
Proof. unfold Bits.fits_unsigned;rewrite andb_true_iff,Z.leb_le,Z.ltb_lt;auto. Qed.

(* A permutation moves whole qwords. Its byte-level expression preserves the
   byte's position in the selected source qword. *)
Lemma permute rows e st c (select:nat->nat*nat) j :
 agrees rows e st c -> words e st -> (j<8)%nat ->
 (forall h,(h<8)%nat -> (snd(select h)<8)%nat) ->
 let get h:=let '(r,k):=select h in lane c r k in
 let routed i:=let '(r,k):=select (i/8)%nat in P.byte (P.zmm st r) (8*k+i mod 8)%nat in
 w64 (get j)=P.value e (P.qword (P.Bytes routed) j).
Proof.
 intros A W J Range get routed. apply (match_qword e _ get j);[|exact J|].
 - intros i I. unfold routed. pose proof (Range (i/8)%nat ltac:(apply Nat.div_lt_upper_bound;lia)) as R.
   destruct (select (i/8)%nat) as [r k]. cbn [snd] in R. apply byte_ok;[apply (registers _ _ W)|].
   pose proof(Nat.mod_upper_bound i 8 ltac:(lia));lia.
 - intros i I. unfold vbyte,get,P.byte,routed. pose proof (Range (i/8)%nat ltac:(apply Nat.div_lt_upper_bound;lia)) as R.
   destruct (select (i/8)%nat) as [r k];cbn [snd] in R.
   pose proof (Nat.mod_upper_bound i 8 ltac:(lia)) as M.
   rewrite <- (octet_read rows e st c r (8*k+i mod 8)%nat A W ltac:(lia)). unfold vbyte.
   destruct (lane_index k _ M) as [D E];now rewrite D,E.
Qed.

Lemma unpack_index (hi:bool) i : (i<64)%nat ->
 (16*(i/16)+(if hi then 8 else 0)+i mod 16/2<64)%nat.
Proof.
 intro I;assert ((i/16<4)%nat) by (apply Nat.div_lt_upper_bound;lia).
 assert ((i mod 16/2<8)%nat) by (apply Nat.div_lt_upper_bound;[lia|apply Nat.mod_upper_bound;lia]).
 destruct hi;lia.
Qed.

Lemma operation aligned rows e st c pol op next :
 (aligned=true -> base e mod 64=0) -> fits64 (base e) (64*Z.of_nat rows) ->
 (forall x,base e<=x<base e+64*Z.of_nat rows -> writable pol x=true) ->
 P.valid_with_alignment aligned rows op=true -> agrees rows e st c -> words e st ->
 exists t, exec pol (instruction op) next c=Some t /\ State.pc t=next /\
   kept c t /\ agrees rows e (P.step st op) t.
Proof.
 intros Align Fit Allow Valid A W. pose proof (vec_ok _ _ _ _ A) as V.
 assert (Bytes:forall r i,(i<64)%nat -> vbyte (lane c r) i=P.value e (P.byte (P.zmm st r) i))
   by (intros;eapply octet_read;eassumption).
 pose proof (registers _ _ W) as Regs.
 destruct op as [wide n|oct d|d a row|d a b|left d a n|d a b|d a b|hi d a b|
   hi d a b|d a b imm|row r|row r|].
 - destruct wide;apply imm_bounds in Valid;register_step.
   + rewrite w64_small by exact Valid. apply (scalar _ _ _ _ n 64 A Valid ltac:(lia)).
   + cbn [instruction P.core_of ProgramLayout.op_instrs hd exec trunc width_bits].
     unfold trunc;rewrite Z.mod_small by exact Valid. apply (scalar _ _ _ _ n 32 A Valid ltac:(lia)).
 - destruct oct;register_step;apply (vector _ _ _ _ _ _ _ A);intros j J.
   + apply match_qword;[intros k K;apply word_byte_bound|exact J|]. intros i I.
     rewrite from_bytes_at by (intros;try lia;apply Z.mod_pos_bound;lia).
     cbn [P.byte P.value];rewrite word_byte_zero,(acc_ok _ _ _ _ A);reflexivity.
   + cbn [P.qword]. rewrite w64_small by apply reg_range;exact (acc_ok _ _ _ _ A).
 - cbn [P.valid_with_alignment] in Valid;repeat rewrite andb_true_iff in Valid. destruct Valid as [[[_ _] R] _];apply Nat.ltb_lt in R.
   register_step;apply (vector _ _ _ _ _ _ _ A);intros j J;rewrite masked0.
   cbn [vbin_lane vsrc_value P.qword P.value instruction P.core_of hd tuple]. rewrite w64_idem.
   rewrite (row_address _ _ _ _ _ _ A R Fit),(load_row _ _ _ _ _ _ A W R J),V by exact J.
   unfold Bits.vpaddq;rewrite low64_w64;destruct (P.stores st row);reflexivity.
 - register_step;apply (vector _ _ _ _ _ _ _ A);intros j J;rewrite masked0.
   cbn [vbin_lane vsrc_value P.qword P.value]. rewrite w64_idem,!V by exact J.
   unfold Bits.vpaddq;now rewrite low64_w64.
 - register_step;apply (vector _ _ _ _ _ _ _ A);intros j J;cbn [P.qword P.value].
   destruct left;cbn [P.value];rewrite V by exact J.
   + unfold Bits.vpsllq;now rewrite low64_w64,w64_idem.
   + apply w64_small,shr_word,qword_ok;auto.
 - register_step;apply (vector _ _ _ _ _ _ _ A);intros j J;rewrite masked0.
   cbn [vbin_lane vsrc_value];apply (match_qword e _ (fun k=>Z.land (lane c a k) (lane c b k)) j);[intros k K;apply and_octet,byte_ok;auto|exact J|].
   intros i I;unfold vbyte at 1. rewrite byte_land by lia. cbn [P.byte P.value].
   rewrite <- (Bytes a i),<- (Bytes b i) by lia;reflexivity.
 - register_step;apply (vector _ _ _ _ _ _ _ A);intros j J;apply match_qword;
     [intros k K;apply Z.mod_pos_bound;lia|exact J|]. intros i I.
   rewrite from_bytes_at by (intros;try lia;apply Z.mod_pos_bound;lia).
   cbn [vbinb_byte P.byte P.value];now rewrite !Bytes by lia.

 - register_step;apply (vector _ _ _ _ _ _ _ A);intros j J;apply match_qword.
   + intros i I. cbn [P.value]. destruct (Nat.even i);apply byte_ok;[apply Regs|apply unpack_index,I|apply Regs|apply unpack_index,I].
   + exact J.
   + intros i I. rewrite from_bytes_at.
     * destruct hi;cbn [vbinb_byte P.byte P.value];destruct (Nat.even i);
         rewrite ?Nat.add_0_r;apply Bytes;first [exact (unpack_index true i ltac:(lia))|pose proof (unpack_index false i ltac:(lia)) as K;rewrite Nat.add_0_r in K;exact K].
     * intros k K;destruct hi;cbn [vbinb_byte];destruct (Nat.even k);apply word_byte_bound.
     * lia.
 - register_step;apply (vector _ _ _ _ _ _ _ A);intros j J;rewrite masked0.
   pose proof (permute rows e st c (P.unpack_source hi a b) j A W J
      ltac:(intros;apply IndexedRegisterWords.unpack_range;assumption)) as Routed.
   destruct hi;cbn [vbin_lane vsrc_value P.unpack_source] in Routed |- *;
     rewrite ?Nat.add_0_r in Routed;destruct (Nat.even j);exact Routed.
 - register_step;apply (vector _ _ _ _ _ _ _ A);intros j J.
   rewrite Nat2Z.id. apply (permute rows e st c (P.shuffle_source a b imm) j A W J).
   intros h H;apply IndexedRegisterWords.shuffle_range.
 - cbn [P.valid_with_alignment] in Valid;repeat rewrite andb_true_iff in Valid;destruct Valid as [[_ R] _];apply Nat.ltb_lt in R.
   cbn [instruction P.core_of hd tuple exec]. rewrite (row_address _ _ _ _ _ _ A R Fit).
   destruct (store_row _ _ _ _ _ row r A W R Allow) as [u [Store [Kept U]]].
   rewrite Store;exists (with_pc u next);split;[reflexivity|split;[reflexivity|split;[exact Kept|apply with_pc_agrees,U]]].
 - cbn [P.valid_with_alignment] in Valid;repeat rewrite andb_true_iff in Valid;destruct Valid as [[[Al _] R] _];apply Nat.ltb_lt in R.
   cbn [instruction P.core_of hd tuple exec]. rewrite (row_address _ _ _ _ _ _ A R Fit).
   assert ((addr e row mod 64=?0)=true) by
     (apply Z.eqb_eq;unfold addr;rewrite Z.mul_comm,Z.mod_add by lia;apply Align,Al).
   rewrite H;cbn [negb andb]. destruct (store_row _ _ _ _ _ row r A W R Allow) as [u [Store [Kept U]]].
   rewrite Store;exists (with_pc u next);split;[reflexivity|split;[reflexivity|split;[exact Kept|apply with_pc_agrees,U]]].
 - register_step;destruct A as [Ax G Z Mem];constructor;[exact Ax|exact G| |exact Mem].
   intros r j J;cbn [P.step P.zmm];unfold lane;cbn [vecs].
   destruct (r<?16)%nat;cbn [andb P.qword];[|apply Z,J].
   destruct (Nat.ltb_spec j 2); [rewrite (proj2(Nat.leb_gt 2 j) ltac:(lia));apply Z,J|
     rewrite (proj2(Nat.leb_le 2 j) ltac:(lia));reflexivity].
Qed.
From Machine.core.theory Require StraightLine.

Lemma bytes_encode ops : StraightLine.bytes instruction ops=flat_map P.encode ops.
Proof. induction ops;cbn [StraightLine.bytes flat_map];[reflexivity|rewrite encoding;f_equal;assumption]. Qed.

Lemma valid_literal aligned rows op : P.valid_with_alignment aligned rows op=true -> literals op.
Proof.
 destruct op;try exact (fun _=>I). destruct wide;intro H;apply imm_bounds in H;unfold literals,word64;lia.
Qed.

Definition outside e rows x := ~(base e<=x<base e+64*Z.of_nat rows).

Definition reads_row e x op := match op with
 | P.AddRow _ _ row=>Access.within (addr e row) 64 x | _=>false end.
Definition permissions e ops a :=
 Guard.Permissions (Access.within a (Z.of_nat(length(flat_map P.encode ops))))
   (fun x=>existsb (reads_row e x) ops).

Lemma reads_rows aligned rows ops e st c next op : In op ops ->
 P.valid_with_alignment aligned rows op=true -> agrees rows e st c -> fits64 (base e) (64*Z.of_nat rows) ->
 Access.data_allowed (fun x=>existsb (reads_row e x) ops) c next (instruction op).
Proof.
 intros Member V A Room. destruct op;try destruct wide;try destruct octets;try destruct high;
 unfold Access.data_allowed;cbn [instruction P.core_of ProgramLayout.op_instrs hd Guard.operand_reads In];try contradiction.
 cbn [P.valid_with_alignment] in V;apply andb_true_iff in V as [V _];
 apply andb_true_iff in V as [_ J];apply Nat.ltb_lt in J.
 apply Access.single_span;rewrite (row_address _ _ _ _ _ _ A J Room).
 apply (Access.span_weaken (Access.within (addr e row) 64)).
 - intros x Allowed;apply existsb_exists;exists (P.AddRow d a row);auto.
 - destruct Room as [Lo Hi];apply Access.span_within;unfold addr;lia.
Qed.

Theorem execute_checked aligned rows ops e c carry ks pol a :
 forallb (checked aligned rows) ops=true -> loaded c a (flat_map P.encode ops) ->
 fits64 a (Z.of_nat(length(flat_map P.encode ops))) -> rip c=w64 a ->
 (forall i,(i<length(flat_map P.encode ops))%nat -> outside e rows (a+Z.of_nat i)) ->
 (aligned=true -> base e mod 64=0) -> fits64 (base e) (64*Z.of_nat rows) ->
 (forall x,base e<=x<base e+64*Z.of_nat rows -> writable pol x=true) ->
 well_formed e -> related e carry ks c ->
 exists t,Guard.run (permissions e ops a) pol (length ops) c=Some t /\ kept c t /\
   rip t=w64(a+Z.of_nat(length(flat_map P.encode ops))) /\ related (P.execute rows ops e) carry ks t.
Proof.
 intros Check Map [Lo Hi] At Code Align Room Allow W R.
 set (track:=fun m u=>words e m /\ agrees rows e m u).
 assert (Start:track P.initial c).
 { split;[apply initial_words,W|constructor].
   - exact (rd_reg _ _ _ _ W R RAX).
   - intros;apply (rd_reg _ _ _ _ W R).
   - intros;apply (rd_vec _ _ _ _ W R);assumption.
   - intro x;unfold P.finish;cbn [LinkedCalls.mem P.stores].
     destruct (_ && _)%bool;apply (rd_mem _ _ _ _ W R). }
 rewrite <-bytes_encode in Map,Hi,Code |- *.
 destruct (StraightLine.execute_checked instruction P.step track kept (checked aligned rows) pol (outside e rows)
   ltac:(intro;repeat split;reflexivity)
   ltac:(intros x y z [Z [C K]] [Z' [C' K']];repeat split;congruence)
   ltac:(intros op H;apply andb_true_iff in H;exact (proj2 H))
   ltac:(intros op st u next Valid [Bounds A];apply andb_true_iff in Valid as [Good _];
     destruct (operation aligned rows e st u pol op next Align Room Allow Good A Bounds)
       as [t [One [PC [F T]]]];
     exists t;split;[exact One|split;[exact PC|split]];
     [intros x X;rewrite (mem_ok _ _ _ _ T),(mem_ok _ _ _ _ A),!outside_rows by exact X;reflexivity|
      split;[exact F|split;[eapply step_words;[exact W|exact Bounds|eapply valid_literal;exact Good]|exact T]]])
   (permissions e ops a) ops
   ltac:(intros op st u next Member V [_ A];apply andb_true_iff in V as [V _];exact (reads_rows _ _ _ _ _ _ _ _ Member V A Room))
   P.initial c a Check Start Map Lo Hi At
   ltac:(intros i I;split;[apply Code,I|unfold permissions;cbn [Guard.executable];unfold Access.within;
     rewrite <-bytes_encode;apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia])) as [t [Run [F [PC [Bound End]]]]].
 exists t;split;[exact Run|split;[exact F|split;[exact PC|]]].
 set (st:=fold_left P.step ops P.initial) in *. destruct End as [Ax G V B]. destruct F as [Z [CF K]].
 constructor.
 - intro g;change (reg t g=w64(P.update (LinkedCalls.regs e) 0 (P.value e (P.acc st)) (Correspond.gn g))).
   unfold P.update. destruct (Nat.eqb_spec (Correspond.gn g) 0) as [Eq|Ne].
   + assert (g=RAX) by (destruct g;try discriminate;reflexivity). subst g;rewrite <-Ax;apply eq_sym,w64_idem.
   + rewrite <-G by (intro E;subst g;apply Ne;reflexivity). apply eq_sym,w64_idem.
 - intros r j J;change (lane t r j=w64 (P.value e (P.qword (P.zmm st r) j))).
   rewrite <-V by exact J;apply eq_sym,w64_idem.
 - change (flag_le (flag e) (zf t));rewrite Z;exact (rel_zf _ _ _ _ R).
 - rewrite CF;exact (rel_cf _ _ _ _ R).
 - intro x;change (byte t x=LinkedCalls.mem (P.finish rows st e) x mod 256).
   rewrite <-B;unfold byte;now rewrite Z.mod_mod by lia.
 - intros k j;unfold kbit;rewrite K;apply (rel_k _ _ _ _ R k j).
Qed.

Theorem execute_sim aligned rows ops e c carry ks pol a :
 forallb (checked aligned rows) ops=true -> loaded c a (flat_map P.encode ops) ->
 fits64 a (Z.of_nat(length(flat_map P.encode ops))) -> rip c=w64 a ->
 (forall i,(i<length(flat_map P.encode ops))%nat -> outside e rows (a+Z.of_nat i)) ->
 (aligned=true -> base e mod 64=0) -> fits64 (base e) (64*Z.of_nat rows) ->
 (forall x,base e<=x<base e+64*Z.of_nat rows -> writable pol x=true) ->
 well_formed e -> related e carry ks c ->
 exists t,run pol (length ops) c=Some t /\ kept c t /\
   rip t=w64(a+Z.of_nat(length(flat_map P.encode ops))) /\ related (P.execute rows ops e) carry ks t.
Proof.
 intros Good Image Fit PC Code Align Room Allow W R.
 destruct (execute_checked _ _ _ _ _ _ _ _ _ Good Image Fit PC Code Align Room Allow W R)
   as (t & Run & F & End).
 exists t;split;[eapply Access.run_erases;exact Run|auto].
Qed.

Corollary execute_words aligned rows ops e : forallb (checked aligned rows) ops=true ->
 well_formed e -> well_formed (P.execute rows ops e).
Proof.
 intros Good W;apply PackedRegisterWords.execute_words;[exact W|].
 apply Forall_forall;intros op In. apply forallb_forall with (x:=op) in Good;[|exact In].
 apply andb_true_iff in Good as [V _];exact (valid_literal _ _ _ V).
Qed.
