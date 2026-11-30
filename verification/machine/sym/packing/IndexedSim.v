(* Indexed scalar and vector loads are read-only. Their symbolic expressions
   refer to one entry memory, including when a pointer comes from an earlier
   load. Registers and flags relate to the state at each instruction. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.regions.ByteMemory sym.regions.MemoryGeometry sym.regions.WordBounds.
From Machine Require sym.assembly.ProgramLayout sym.assembly.IndexedLoad sym.packing.IndexedLoads sym.packing.IndexedRegisterWords
  sym.cursors.LinkedCalls sym.packing.Packed.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Program.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related sym.masks.BlockSim.
Import ListNotations. Local Open Scope Z_scope.
Module I := IndexedLoad.
Module X := IndexedLoads.
Local Notation g := ProgramLayout.gpr_nat.

Definition instruction op := hd RET (I.core_of op).
Lemma singleton op : I.core_of op=[instruction op].
Proof. destruct op;reflexivity. Qed.
Lemma encoding op : I.encode op=encode (instruction op).
Proof. unfold I.encode;rewrite singleton;cbn [flat_map];apply app_nil_r. Qed.
Definition checked op := I.valid op && valid (instruction op).

Definition flag_value e st := match X.zf st with
 | X.Incoming => LinkedCalls.flag e | X.Undefined => None
 | X.IsZero t => Some (X.eval e t=?0) end.

Record agrees e st c : Prop := {
  gprs_match : forall r, reg c r=X.eval e (X.gp st (gn r));
  lanes_match : forall r j, (j<8)%nat -> lane c r j=X.eval e (X.vec st r j);
  zf_matches : flag_le (flag_value e st) (zf c);
  bytes_match : forall a, byte c a=LinkedCalls.mem e a
}.

Lemma load_value e st c n a : agrees e st c -> load n c a=read_le n (LinkedCalls.mem e) a.
Proof. intro A; apply read_le_ext; intros; apply (bytes_match _ _ _ A). Qed.

Lemma address_value e st c tuple next a : agrees e st c -> I.addr_ok a=true -> 0<tuple ->
  ea c tuple next (I.core_addr tuple a)=X.eval e (X.effective (X.gp st) a).
Proof.
  intros [G V F B] Good N. unfold I.addr_ok in Good. repeat rewrite andb_true_iff in Good.
  destruct Good as [[Base _] _]. apply Nat.ltb_lt in Base.
  unfold I.core_addr,X.effective. cbn [ea X.eval]. rewrite disp_value_for by exact N.
  rewrite G,gn_gpr_nat by exact Base. destruct (I.indexed a);cbn [scale_factor X.eval].
  - rewrite G,Z.mul_1_r. reflexivity.
  - now rewrite Z.add_0_r.
Qed.

Lemma pc_agrees e st c ip : agrees e st c -> agrees e st (with_pc c ip).
Proof. destruct 1;constructor;assumption. Qed.

(* The symbolic access list has no effect on arithmetic or the zero flag. *)
Lemma gpr_update e st c d r term f val z carry logs :
  agrees e st c -> gn r=d -> w64 val=X.eval e term ->
  flag_le (flag_value e (X.State (Packed.update (X.gp st) d term) (X.vec st) f logs)) z ->
  agrees e (X.State (Packed.update (X.gp st) d term) (X.vec st) f logs)
    (set_flags (set_reg c r val) z carry).
Proof.
  intros [G V F B] <- New Flag. constructor;[|exact V|exact Flag|exact B].
  intro h. rewrite reg_set_flags,reg_set_reg. cbn [X.gp]. unfold Packed.update.
  rewrite Nat.eqb_sym,gn_eqb. destruct (gpr_eqb h r);[exact New|apply G].
Qed.

Lemma vector_update e st c d row f logs :
 agrees e st c -> (forall j,(j<8)%nat -> w64(f j)=X.eval e (row j)) ->
 agrees e (X.State (X.gp st) (Packed.update (X.vec st) d row) (X.zf st) logs) (set_vec c d f).
Proof.
 intros [G V F B] New;constructor;[exact G| |exact F|exact B].
 intros r j J. rewrite lane_set_vec;cbn [X.vec];unfold Packed.update.
 destruct (r=?d)%nat;[apply New|apply V];exact J.
Qed.

Definition unchanged c t := State.mem t=State.mem c /\ kmasks t=kmasks c.

Ltac begin_op :=
  eexists;split;[reflexivity|split;[reflexivity|split;[split;reflexivity|]]];
  apply pc_agrees.

(* Flag-preserving register writes are the special case that writes back the
   current flags. This equality is definitional after opening [state]. *)
Lemma gpr_plain e st c d r term val logs : agrees e st c -> gn r=d -> w64 val=X.eval e term ->
  agrees e (X.State (Packed.update (X.gp st) d term) (X.vec st) (X.zf st) logs) (set_reg c r val).
Proof.
  intros A R Val. pose proof (gpr_update e st c d r term (X.zf st) val (zf c) (cf c) logs A R Val
    (zf_matches _ _ _ A)) as H. destruct c;exact H.
Qed.

Lemma operation e st c next op pol : agrees e st c -> I.valid op=true ->
 exists t,exec pol (instruction op) next c=Some t /\ State.pc t=next /\
   unchanged c t /\ agrees e (X.step st op) t.
Proof.
 intros A Good. pose proof (gprs_match _ _ _ A) as G. pose proof (lanes_match _ _ _ A) as V.
 destruct op as [d i|d addr|hi d a b|d a b imm|two addr| |n|d imm|imm| |imm|addr|d addr|d addr|d r addr hi].
 - cbn [I.valid] in Good. repeat rewrite andb_true_iff in Good. destruct Good as [[[D I'] _] _].
   apply Nat.ltb_lt in D,I'. begin_op. apply (gpr_plain e st c); [exact A|now apply gn_gpr_nat|].
   unfold ea;cbn [scale_factor disp_value X.eval]. rewrite w64_idem,!G,!gn_gpr_nat by assumption.
   rewrite Z.add_0_r. f_equal. ring.
 - apply andb_true_iff in Good as [D Addr]. apply Nat.ltb_lt in D. begin_op.
   eapply (gpr_plain e st c);[exact A|now apply gn_gpr_nat|]. cbn [X.eval instruction I.core_of hd tuple].
   rewrite (address_value _ _ _ 1 next addr A Addr ltac:(lia)),w64_small by apply load8_range.
   apply (load_value _ _ _ _ _ A).
 - destruct hi;begin_op;apply (vector_update e st c);[exact A| |exact A|];
     intros j J;rewrite VectorSim.masked0;cbn [vbin_lane vsrc_value Packed.unpack_source];
     destruct (Nat.even j);rewrite w64_small by apply w64_range;rewrite ?Nat.add_0_r;apply V;
     pose proof (IndexedRegisterWords.unpack_range true j J) as Bound;change (2*(j/2)+1<8)%nat in Bound;lia.
 - begin_op. apply (vector_update e st c);[exact A|]. intros j J.
   rewrite w64_small by apply w64_range. cbn [Packed.shuffle_source].
   rewrite Nat2Z.id. destruct (j/2<?2)%nat; apply V,IndexedRegisterWords.shuffle_range.
 - begin_op. apply (gpr_plain e st c);[exact A|reflexivity|]. cbn [X.eval instruction I.core_of hd tuple].
   rewrite (address_value _ _ _ 1 next addr A Good ltac:(lia)).
   destruct two;rewrite w64_small by (pose proof (load_range 2 c (X.eval e (X.effective (X.gp st) addr)));
     pose proof (load_range 1 c (X.eval e (X.effective (X.gp st) addr)));lia);apply (load_value _ _ _ _ _ A).
 - begin_op. apply (gpr_plain e st c);[exact A|reflexivity|]. cbn [X.eval width_bits]. unfold trunc.
   rewrite w64_small by apply mod32_word. rewrite G. reflexivity.
 - cbn [I.valid] in Good. apply andb_true_iff in Good as [Pos Small]. apply Nat.ltb_lt in Pos,Small.
   unfold instruction; cbn [I.core_of hd exec width_bits].
   rewrite (Z.mod_small (Z.of_nat n) 32) by lia. rewrite (proj2 (Z.eqb_neq (Z.of_nat n) 0) ltac:(lia)).
   begin_op. apply (gpr_update e st c);[exact A|reflexivity| |];cbn [flag_value X.zf X.eval flag_le];
     unfold trunc;rewrite ?w64_small by apply mod32_word;rewrite G;reflexivity.
 - apply andb_true_iff in Good as [Good _]. apply andb_true_iff in Good as [D _]. apply Nat.ltb_lt in D.
   begin_op. apply (gpr_update e st c);[exact A|now apply gn_gpr_nat| |];cbn [width_bits X.eval flag_value X.zf flag_le instruction I.core_of hd tuple];
     rewrite ?w64_small by apply mod32_word;rewrite G,gn_gpr_nat by exact D;reflexivity.
 - begin_op. apply (gpr_update e st c);[exact A|reflexivity| |];cbn [width_bits X.eval flag_value X.zf flag_le instruction I.core_of hd tuple];
     rewrite ?w64_small by apply mod32_word;rewrite G;reflexivity.
 - begin_op. apply (gpr_update e st c);[exact A|reflexivity| |];cbn [width_bits X.eval flag_value X.zf flag_le instruction I.core_of hd tuple];
     rewrite ?w64_small by apply mod32_word;rewrite !G;reflexivity.
 - begin_op. apply (gpr_update e st c);[exact A|reflexivity| |exact Logic.I].
   cbn [X.eval width_bits]. unfold trunc. rewrite w64_small by apply mod32_word. now rewrite G.
 - begin_op. apply (gpr_update e st c);[exact A|reflexivity| |];cbn [width_bits X.eval flag_value X.zf flag_le instruction I.core_of hd tuple];
     rewrite (address_value _ _ _ 1 next addr A Good ltac:(lia));
     rewrite ?w64_idem,(Z.mod_small (reg c RAX)) by apply reg_range;
     rewrite (Z.mod_small (load 8 c _)) by apply load8_range;rewrite G,(load_value _ _ _ _ _ A);unfold w64;rewrite ?Z.mod_mod by lia;reflexivity.
 - apply andb_true_iff in Good as [_ Addr]. begin_op. apply (vector_update e st c);[exact A|].
   intros j J. cbn [X.eval instruction I.core_of hd tuple]. destruct (j<?4)%nat;[|reflexivity].
   unfold vload. cbn [instruction I.core_of hd tuple]. rewrite (address_value _ _ _ 1 next addr A Addr ltac:(lia)),w64_small by apply load8_range.
   apply (load_value _ _ _ _ _ A).
 - apply andb_true_iff in Good as [_ Addr]. begin_op. apply (vector_update e st c);[exact A|].
   intros j J. rewrite VectorSim.masked0. cbn [vsrc_value X.eval instruction I.core_of hd tuple]. unfold vload.
   rewrite (address_value _ _ _ 64 next addr A Addr ltac:(lia)),w64_small by apply load8_range.
   apply (load_value _ _ _ _ _ A).
 - apply andb_true_iff in Good as [_ Addr]. begin_op. apply (vector_update e st c);[exact A|].
   intros j J. destruct hi;cbn [Z.eqb];destruct (4<=?j)%nat;cbn [Bool.eqb X.eval];
     try (rewrite w64_small by apply w64_range;apply V,J);
     unfold vload;cbn [instruction I.core_of hd tuple];rewrite (address_value _ _ _ 32 next addr A Addr ltac:(lia)),w64_small by apply load8_range;
     apply (load_value _ _ _ _ _ A).
Qed.

From Machine.core.theory Require StraightLine.

Lemma bytes_encode ops : StraightLine.bytes instruction ops=flat_map I.encode ops.
Proof.
  induction ops as [|x xs IH];cbn [StraightLine.bytes flat_map];[reflexivity|].
  rewrite encoding;f_equal;exact IH.
Qed.

(* Track an incoming carry flag through an indexed load or transpose. An
   integer ALU operation can replace CF before the caller resumes. *)
Definition keeps_carry op := match op with
 | I.ShrR11d _ | I.And32 _ _ | I.XorEax _ | I.OrEaxR11d | I.ImulEax _ | I.AddRax _ => false
 | _ => true end.
Definition carry_after ops (carry:option bool) := match carry with
 | None=>None | Some b=>if forallb keeps_carry ops then Some b else None end.

Lemma carry_kept ops carry : forallb keeps_carry ops=true -> carry_after ops carry=carry.
Proof. intro H;destruct carry;unfold carry_after;now rewrite ?H. Qed.

Lemma carry_step op pol next s u : keeps_carry op=true ->
  exec pol (instruction op) next s=Some u -> cf u=cf s.
Proof.
  destruct op;cbn [keeps_carry];intros Keep H;try discriminate Keep.
  all: try (destruct high);cbn [instruction I.core_of hd exec] in H;injection H as <-;reflexivity.
Qed.

(* The symbolic register file and its incoming-memory expressions describe
   the full decoded run. Undefined legacy flags impose no constraint. *)
Theorem execute_sim ops e c carry ks pol a :
  forallb checked ops=true -> loaded c a (flat_map I.encode ops) ->
  fits64 a (Z.of_nat(length(flat_map I.encode ops))) -> rip c=w64 a ->
  LinkedCalls.well_formed e -> related e carry ks c ->
  exists t, run pol (length ops) c=Some t /\ unchanged c t /\
    rip t=w64(a+Z.of_nat(length(flat_map I.encode ops))) /\
    related (X.execute ops e) (carry_after ops carry) ks t.
Proof.
  intros Check Map [Lo Hi] At W R.
  assert (Start:agrees e X.initial c).
  { constructor.
    - apply (rd_reg _ _ _ _ W R).
    - apply (rd_vec _ _ _ _ W R).
    - exact (rel_zf _ _ _ _ R).
    - apply (rd_mem _ _ _ _ W R). }
  rewrite <-bytes_encode in Map,Hi |- *.
  set (keep:=forallb keeps_carry ops).
  set (accept:=fun op=>checked op && (negb keep || keeps_carry op)).
  assert (Selected:forallb accept ops=true).
  { apply forallb_forall;intros op InOp;unfold accept.
    rewrite (proj1 (forallb_forall _ _) Check op InOp);cbn.
    destruct keep eqn:All;[|reflexivity];exact (proj1 (forallb_forall _ _) All op InOp). }
  set (frame:=fun first last=>unchanged first last /\ (keep=true -> cf last=cf first)).
  destruct (StraightLine.read_only instruction X.step (agrees e) frame accept pol
    ltac:(intro;repeat split;reflexivity)
    ltac:(intros ? ? ? [[M K] F] [[N L] H];split;[split;congruence|intro B;now rewrite (H B),(F B)])
    ltac:(intros x H;apply andb_true_iff in H as [Good _];apply andb_true_iff in Good;exact (proj2 Good))
    ltac:(intros x st u next H A;apply andb_true_iff in H as [Good Flag];apply andb_true_iff in Good as [V _];
      destruct (operation e st u next x pol A V) as [t [Exec [PC [F T]]]];
      exists t;split;[exact Exec|split;[exact PC|split;[exact (proj1 F)|split;[|exact T]]]];
      split;[exact F|intro E;rewrite E in Flag;exact (carry_step _ _ _ _ _ Flag Exec)])
    ops X.initial c a Selected Start Map Lo Hi At) as [t [Run [[F CF] [PC End]]]].
  exists t;split;[exact Run|split;[exact F|split;[exact PC|]]].
  destruct End as [G V Z M]. constructor.
  - intro r;change (reg t r=w64 (X.eval e (X.gp (X.summary ops) (gn r)))).
    rewrite <-G;apply eq_sym,w64_idem.
  - intros r j J;change (lane t r j=w64 (X.eval e (X.vec (X.summary ops) r j))).
    rewrite <-V by exact J;apply eq_sym,w64_idem.
  - exact Z.
  - unfold carry_after;fold keep. destruct carry as [b|];[destruct keep eqn:K|];try exact Logic.I.
    rewrite (CF eq_refl);exact (rel_cf _ _ _ _ R).
  - intro h;rewrite M;apply eq_sym,Z.mod_small,(proj2 (proj2 W)).
  - destruct F as [_ K]. intro k;intro j;unfold kbit;rewrite K;exact (rel_k _ _ _ _ R k j).
Qed.
