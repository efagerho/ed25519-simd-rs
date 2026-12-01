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
Notation compare_pc := Program.compare_pc (only parsing).

Definition packing := flat_map Packed.encode Radix16Output.write_digits ++
  MaskTrace.encoding (MaskTrace.KmovEax Program.result_mask) ++
  Packed.encode Packed.Upper ++ LinkedCalls.encoding 0 LinkedCalls.Return.

Definition core_comparison pc code ro := forall slide s carry ks c,
  well_formed s -> Related.related (Program.loaded s) carry ks c ->
  Machine.core.theory.Program.loaded c (slide+pc) code ->
  placement s (slide+pc) (Z.of_nat(length code)) (slide+ro) -> State.rip c=Bits.w64 (slide+compare_pc pc) ->
  let ops:=Program.block pc ro in
  exists mid t, Guard.run (access s (slide+pc) code (slide+ro)) read_only (length ops) c=Some t /\
    MaskedWordsSim.registers_only c t /\ State.rip t=Bits.w64 (slide+compare_pc pc+Z.of_nat(length mid)) /\
    MaskedWordsSim.agrees t (Program.lanes pc ro slide s (fun j r=>ks r j)) /\
    (* The next byte is precisely the beginning of the linked packing code. *)
    code=Program.load_bytes++mid++packing.

Theorem checked pc code ro : Program.image pc ro=Some code -> core_comparison pc code ro.
Proof.
  unfold Program.image,Program.image_for.
  set (ops:=Program.block pc ro).
  destruct (MaskedWords.assemble ops) as [bytes|] eqn:Asm;[|discriminate].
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
  cbv zeta.
  match goal with |- exists mid t, Guard.run ?p _ _ _ = _ /\ _ =>
    assert (Go:exists t,Guard.run (Guard.Permissions (Guard.executable p) (Guard.readable p)) read_only (length ops) c=Some t /\
      MaskedWordsSim.registers_only c t /\ State.rip t=Bits.w64 (slide+compare_pc pc+Z.of_nat(length bytes)) /\
      MaskedWordsSim.agrees t (MaskedWords.execute (compare_pc pc) ops slide (Program.loaded s) (fun j r=>ks r j)));
    [apply (MaskedWordsAccess.execute_checked (Guard.readable p) (Guard.executable p) read_only slide (compare_pc pc) ops bytes
       (Program.loaded s) carry ks c Asm);
       [ |exact Mid|unfold compare_pc;split;lia| |exact PC|exact (IndexedRegisterWords.execute_words _ _ W)|exact Rel]
    |destruct Go as [t [Run [Kept [At Words]]]];
     exists bytes,t;split;[exact Run|exact (conj Kept (conj At (conj Words eq_refl)))]]
  end.
  - apply Forall_forall;intros addr Member.
    unfold ops,Program.block in Member;rewrite (MaskedWords.targets_link _ (Program.sources ro)) in Member.
    change (In addr (ro::ro+8::ro+8::ro+24::ro+24::nil)) in Member;cbn [In] in Member.
    destruct (proj1(literals_fit _ _ _ _ Place)) as [OL OH].
    rewrite Basics.w64_small by lia.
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
  let count:=(length Program.inputs+length (Program.block pc ro))%nat in
  exists mid t, Guard.run (access s (slide+pc) code (slide+ro)) read_only count c=Some t /\ (forall a,State.byte t a=State.byte c a) /\
    State.rip t=Bits.w64 (slide+compare_pc pc+Z.of_nat(length mid)) /\
    MaskedWordsSim.agrees t (Program.lanes pc ro slide s (fun j r=>ks r j)) /\
    Related.related (Program.prepared pc ro slide s (fun j r=>ks r j)) carry (State.kbit t) t /\
    code=Program.load_bytes++mid++packing.

Theorem entry_checked pc code ro : Program.image pc ro=Some code -> core_prefix pc code ro.
Proof.
  intros Image slide s carry ks c W Rel Map Place At count.
  pose proof (proj1(code_fits _ _ _ _ Place)) as Fit.
  assert (Prefix:exists suffix,code=Program.load_bytes++suffix).
  { unfold Program.image,Program.image_for in Image.
    destruct (MaskedWords.assemble _) as [bytes|];[injection Image as <-;eexists;reflexivity|discriminate]. }
  destruct Prefix as [suffix E].
  assert (M:Machine.core.theory.Program.loaded c (slide+pc) Program.load_bytes).
  { subst code;intros i I;rewrite Map by (rewrite length_app;lia);now rewrite app_nth1. }
  assert (Range:fits64 (slide+pc) (Z.of_nat(length Program.load_bytes))).
  { rewrite E,length_app in Fit;unfold fits64 in *;lia. }
  assert (Go:exists u,Guard.run (access s (slide+pc) code (slide+ro)) read_only (length Program.inputs) c=Some u /\
    IndexedSim.unchanged c u /\ State.rip u=Bits.w64(slide+pc+Z.of_nat(length Program.load_bytes)) /\
    Related.related (IndexedLoads.execute Program.inputs s) (IndexedSim.carry_after Program.inputs carry) ks u).
  { eapply (IndexedAccess.execute_checked _ _ read_only Program.inputs (slide+pc) s carry ks c);
      [vm_compute;reflexivity|exact (Inputs.readable_inputs _ _ _ _ Place)|exact M|exact Range|exact At| |exact W|exact Rel].
    intros j J;change (j<length Program.load_bytes)%nat in J;assert (In:slide+pc<=slide+pc+Z.of_nat j<slide+pc+Z.of_nat(length code)) by (rewrite E,length_app;lia).
    split;[apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia|].
    reflexivity. }
  destruct Go as [u [Checked [[Mem _] [PC Loaded]]]].
  rewrite IndexedSim.carry_kept in Loaded by (vm_compute;reflexivity).
  assert (M':Machine.core.theory.Program.loaded u (slide+pc) code).
  { intros i I;rewrite Mem;exact (Map i I). }
  destruct (checked _ _ _ Image slide s carry ks u W Loaded M' Place
    ltac:(unfold compare_pc;rewrite Z.add_assoc;exact PC)) as [mid [t [Compare [[Keep [ZF [CF G]]]
      [End [Words ImageBytes]]]]]].
  exists mid,t;split;[eapply GuardFacts.run_append;[exact Checked|exact Compare]|split;[intro a;now rewrite Keep,Mem|]].
  split;[exact End|split;[exact Words|split;[|exact ImageBytes]]].
  constructor.
  - intro g;change (State.reg t g=Bits.w64 (Packed.update (regs (Program.loaded s)) 0
      (MaskedWords.rax (Program.lanes pc ro slide s (fun j r=>ks r j) 0%nat)) (Correspond.gn g))).
    unfold Packed.update. destruct (Nat.eqb_spec (Correspond.gn g) 0) as [Rg|N].
    + assert (g=State.RAX) by (destruct g;try discriminate;reflexivity).
      subst g;rewrite <- (MaskedWordsSim.acc_value _ _ Words);apply eq_sym,Basics.w64_idem.
    + rewrite G by (intro Rg;subst g;apply N;reflexivity);exact (Related.rel_reg _ _ _ _ Loaded g).
  - intros r j J. change (State.lane t r j=Bits.w64 (MaskedWords.zmm (Program.lanes pc ro slide s (fun j r=>ks r j) j) r)).
    rewrite <- (MaskedWordsSim.vector_value _ _ Words) by exact J;apply eq_sym,Basics.w64_idem.
  - change (Related.flag_le (flag (Program.loaded s)) (State.zf t));rewrite ZF;exact (Related.rel_zf _ _ _ _ Loaded).
  - rewrite CF;exact (Related.rel_cf _ _ _ _ Loaded).
  - intro x;rewrite Keep;exact (Related.rel_mem _ _ _ _ Loaded x).
  - intros k j;unfold State.kbit;now destruct (j<?64)%nat.
Qed.
