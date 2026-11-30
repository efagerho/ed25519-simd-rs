(* The signed-scalar block between the input transpose and digit stores.
   Its RIP-relative comparisons, carry propagation and blending execute on
   the core with all writes disabled. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Program.
From Machine Require sym.cursors.Related sym.packing.IndexedSim sym.packing.IndexedAccess sym.masks.MaskedWordsSim sym.masks.MaskedWordsAccess.
From Machine.core.theory Require BlockWalk Basics.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.MemoryGeometry.
From Machine Require sym.masks.MaskedWords sym.packing.IndexedRegisterWords.
From Ed25519Simd.SignatureScalar Require Import Audit.
From Ed25519Simd.SignatureScalar Require Program Inputs.
Local Open Scope Z_scope.

Definition read_only := State.Policy (fun _ => false).
Definition compare_pc pc := pc+Z.of_nat(length Program.load_bytes).

Definition packing := flat_map Packed.encode Radix16Output.write_digits ++
  MaskTrace.encoding (MaskTrace.KmovEax Program.result_mask) ++
  Packed.encode Packed.Upper ++ LinkedCalls.encoding 0 LinkedCalls.Return.

Definition core_comparison pc code ro := forall slide s carry ks c,
  well_formed s -> Related.related (Program.loaded s) carry ks c ->
  Machine.core.theory.Program.loaded c (slide+pc) code ->
  placement s (slide+pc) (Z.of_nat(length code)) (slide+ro) -> State.rip c=Bits.w64 (slide+compare_pc pc) ->
  let ops:=Program.compare_order ro++Program.bias_words in
  exists mid t, Guard.run (access s (slide+pc) code (slide+ro)) read_only (length ops) c=Some t /\
    MaskedWordsSim.registers_only c t /\ State.rip t=Bits.w64 (slide+compare_pc pc+Z.of_nat(length mid)) /\
    MaskedWordsSim.agrees t (Program.lanes ro slide s (fun j r=>ks r j)) /\
    (* The next byte is precisely the beginning of the linked packing code. *)
    code=Program.load_bytes++mid++packing.

Theorem checked pc code ro : Program.image pc ro=Some code -> core_comparison pc code ro.
Proof.
  unfold Program.image,Program.image_for;fold (compare_pc pc).
  set (ops:=Program.compare_order ro++Program.bias_words).
  destruct (MaskedWords.assemble (compare_pc pc) ops) as [bytes|] eqn:Asm;[|discriminate].
  intros [= <-] slide s carry ks c W Rel Map Place PC.
  destruct (proj1(code_fits _ _ _ _ Place)) as [Lo Hi].
  change (Machine.core.theory.Program.loaded c (slide+pc) (Program.load_bytes++bytes++packing)) in Map.
  change (slide+pc+Z.of_nat(length (Program.load_bytes++bytes++packing))<=2^64) in Hi.
  pose proof (Machine.core.theory.Program.loaded_suffix _ _ Program.load_bytes (bytes++packing) Map) as Suffix.
  set (n:=Z.of_nat(length bytes)).
  assert (Mid:Machine.core.theory.Program.loaded c (slide+compare_pc pc) bytes).
  { intros i I. unfold compare_pc. rewrite Z.add_assoc,Suffix by (rewrite length_app;lia).
    now rewrite app_nth1. }
  rewrite !length_app,!Nat2Z.inj_add in Hi.
  destruct (MaskedWordsSim.execute_sim slide (compare_pc pc) ops bytes (Program.loaded s) carry ks c read_only
    Asm Mid ltac:(unfold compare_pc;split;lia) PC (IndexedRegisterWords.execute_words _ _ W) Rel)
    as [t [Run [Kept [At Words]]]].
  exists bytes,t;split;[|exact (conj Kept (conj At (conj Words eq_refl)))].
  eapply (MaskedWordsAccess.check_run _ _ _ slide ops _ bytes);[exact Asm| |exact Mid|unfold compare_pc;split;lia| |exact PC|exact Run].
  - apply Forall_forall;intros op Member.
    assert (Lit:forallb (literal_access ro) ops=true) by
      (unfold ops,Program.compare_order,Program.bias_words;cbn [map flat_map seq app forallb literal_access];
       repeat rewrite Z.leb_refl;repeat match goal with |-context[?a<=??b]=>rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end;reflexivity).
    apply forallb_forall with (x:=op) in Lit;[|exact Member].
    destruct op as [pred d g a [b|addr]| | | | | |];try reflexivity.
    apply Bool.andb_true_iff in Lit as [L H];apply Z.leb_le in L,H.
    destruct (proj1(literals_fit _ _ _ _ Place)) as [OL OH].
    unfold MaskedWordsAccess.reads_literal;rewrite Basics.w64_small by lia.
    eapply (GuardFacts.span_weaken (GuardFacts.within (slide+ro) 32)).
    + intros x OK;unfold access;cbn [Guard.readable];now rewrite OK,Bool.orb_true_r.
    + apply GuardFacts.span_within;lia.
  - intros j J;unfold access,GuardFacts.within,compare_pc;cbn [Guard.executable].
    apply Bool.andb_true_iff;split;[apply Z.leb_le;lia|apply Z.ltb_lt].
    change (slide+(pc+Z.of_nat(length Program.load_bytes))+Z.of_nat j<
      slide+pc+Z.of_nat(length(Program.load_bytes++bytes++packing)));rewrite !length_app,!Nat2Z.inj_add;lia.
Qed.

(* Starting at the actual symbol entry, follow the eight pointers, transpose
   the scalars and compare all eight lanes. The same flat memory supplies the
   program, inputs and order constants throughout the run. *)
Definition core_prefix pc code ro := forall slide s carry ks c,
  well_formed s -> Related.related s carry ks c ->
  Machine.core.theory.Program.loaded c (slide+pc) code ->
  placement s (slide+pc) (Z.of_nat(length code)) (slide+ro) -> State.rip c=Bits.w64 (slide+pc) ->
  let count:=(length Program.inputs+length (Program.compare_order ro++Program.bias_words))%nat in
  exists mid t, Guard.run (access s (slide+pc) code (slide+ro)) read_only count c=Some t /\ State.mem t=State.mem c /\
    State.rip t=Bits.w64 (slide+compare_pc pc+Z.of_nat(length mid)) /\
    MaskedWordsSim.agrees t (Program.lanes ro slide s (fun j r=>ks r j)) /\
    Related.related (Program.prepared ro slide s (fun j r=>ks r j)) carry (State.kbit t) t /\
    code=Program.load_bytes++mid++packing.

Theorem entry_checked pc code ro : Program.image pc ro=Some code -> core_prefix pc code ro.
Proof.
  intros Image slide s carry ks c W Rel Map Place At count.
  pose proof (proj1(code_fits _ _ _ _ Place)) as Fit.
  assert (Prefix:exists suffix,code=Program.load_bytes++suffix).
  { unfold Program.image,Program.image_for in Image.
    destruct (MaskedWords.assemble _ _) as [bytes|];[injection Image as <-;eexists;reflexivity|discriminate]. }
  destruct Prefix as [suffix E].
  assert (M:Machine.core.theory.Program.loaded c (slide+pc) Program.load_bytes).
  { subst code;intros i I;rewrite Map by (rewrite length_app;lia);now rewrite app_nth1. }
  assert (Range:fits64 (slide+pc) (Z.of_nat(length Program.load_bytes))).
  { rewrite E,length_app in Fit;unfold fits64 in *;lia. }
  destruct (IndexedSim.execute_sim Program.inputs s c carry ks read_only (slide+pc)
    ltac:(vm_compute;reflexivity) M Range At W Rel) as [u [Load [[Mem _] [PC Loaded]]]].
  assert (Checked:Guard.run (access s (slide+pc) code (slide+ro)) read_only (length Program.inputs) c=Some u).
  { eapply (IndexedAccess.check_run _ _ _ Program.inputs _ s IndexedLoads.initial _ _);[reflexivity|
      exact (Inputs.readable_inputs _ _ _ _ Place)| |exact At|exact M|exact Range| |exact Load].
    - constructor;[apply (Related.rd_reg _ _ _ _ W Rel)|apply (Related.rd_vec _ _ _ _ W Rel)|
        exact (Related.rel_zf _ _ _ _ Rel)|apply (Related.rd_mem _ _ _ _ W Rel)].
    - intros j J;change (j<length Program.load_bytes)%nat in J;assert (In:slide+pc<=slide+pc+Z.of_nat j<slide+pc+Z.of_nat(length code)) by (rewrite E,length_app;lia).
      split;[apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia|].
      reflexivity. }
  rewrite IndexedSim.carry_kept in Loaded by (vm_compute;reflexivity).
  assert (M':Machine.core.theory.Program.loaded u (slide+pc) code).
  { intros i I;unfold State.byte;rewrite Mem;exact (Map i I). }
  destruct (checked _ _ _ Image slide s carry ks u W Loaded M' Place
    ltac:(unfold compare_pc;rewrite Z.add_assoc;exact PC)) as [mid [t [Compare [[Keep [ZF [CF G]]]
      [End [Words ImageBytes]]]]]].
  exists mid,t;split;[eapply GuardFacts.run_append;[exact Checked|exact Compare]|split;[congruence|]].
  split;[exact End|split;[exact Words|split;[|exact ImageBytes]]].
  constructor.
  - intro g;change (State.reg t g=Bits.w64 (Packed.update (regs (Program.loaded s)) 0
      (MaskedWords.rax (Program.lanes ro slide s (fun j r=>ks r j) 0%nat)) (Correspond.gn g))).
    unfold Packed.update. destruct (Nat.eqb_spec (Correspond.gn g) 0) as [Rg|N].
    + assert (g=State.RAX) by (destruct g;try discriminate;reflexivity).
      subst g;rewrite <- (MaskedWordsSim.acc_value _ _ Words);apply eq_sym,Basics.w64_idem.
    + rewrite G by (intro Rg;subst g;apply N;reflexivity);exact (Related.rel_reg _ _ _ _ Loaded g).
  - intros r j J. change (State.lane t r j=Bits.w64 (MaskedWords.zmm (Program.lanes ro slide s (fun j r=>ks r j) j) r)).
    rewrite <- (MaskedWordsSim.vector_value _ _ Words) by exact J;apply eq_sym,Basics.w64_idem.
  - change (Related.flag_le (flag (Program.loaded s)) (State.zf t));rewrite ZF;exact (Related.rel_zf _ _ _ _ Loaded).
  - rewrite CF;exact (Related.rel_cf _ _ _ _ Loaded).
  - intro x;unfold State.byte;rewrite Keep;exact (Related.rel_mem _ _ _ _ Loaded x).
  - intros k j;unfold State.kbit;now destruct (j<?64)%nat.
Qed.
