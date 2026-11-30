(* A routine proved with a region ABI can expose its result directly on
   core registers and bytes. Only argument placement and output decoding
   are specific to the caller. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.ByteExecution
  sym.regions.MemoryGeometry sym.regions.RegionResult.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Program Images.
From Machine Require Import sym.cursors.Correspond sym.regions.Transfers sym.regions.Buffers sym.regions.Operations sym.regions.RegionRun.
Import ListNotations.
Local Open Scope Z_scope.

Definition regs s n := reg s (gpr_nat n).
Definition vectors s j r := lane s r j.
Definition words s base := buffer_words (byte s) base.
Notation returns_to := SysV.returns_to (only parsing).
Definition routine pol s (post : State.state -> Prop) := exists k t,
  Step.run pol k s = Some t /\ returns_to s t /\ post t.

Definition checked_routine access pol s (post : State.state -> Prop) := exists k t,
  RegionAccess.G.run access pol k s=Some t /\ returns_to s t /\ post t.

Lemma reg_at s g : regs s (gn g) = reg s g.
Proof. destruct g;reflexivity. Qed.
Lemma entry_register loc v g s : (match v with
    | Int n => Some n | Ptr a => Some (address_of loc a) | Unknown => None end) = Some (regs s (gn g)) ->
  represents loc v (reg s g).
Proof.
  rewrite reg_at. destruct v; cbn [represents]; try discriminate; intros [= ->]; apply eq_sym,w64_small,w64_range.
Qed.
Lemma known_value loc (v:scalar) n : (match v with
    | Int z => Some z | Ptr a => Some (address_of loc a) | Unknown => None end) = Some n ->
  match v with Unknown => False | _ => True end.
Proof. destruct v; [exact (fun _ => I)|exact (fun _ => I)|discriminate]. Qed.
Lemma bytes_valid s : byte_memory (byte s).
Proof. intros x. unfold byte. apply Z.mod_pos_bound; lia. Qed.
Lemma reads_any s base : read_word (byte s) base = load 8 s base.
Proof. symmetry; apply flat_load; reflexivity. Qed.
Lemma words_eq flat s : (forall x, byte s x = flat x) -> forall base k,
  words s base k = buffer_words flat base k.
Proof. intros B base k. unfold words,buffer_words. rewrite reads_any. apply flat_load,B. Qed.

Definition between lo hi x := (lo <=? x) && (x <? hi).
Lemma between_spec lo hi x : between lo hi x = true <-> lo <= x < hi.
Proof. unfold between. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. reflexivity. Qed.
Definition buffers_policy a end_a b end_b := Policy (fun x => between a end_a x || between b end_b x).
Lemma buffers_allow a hi b end_b x : a<=x<hi \/ b<=x<end_b -> writable (buffers_policy a hi b end_b) x=true.
Proof. cbn [buffers_policy writable]. rewrite orb_true_iff,!between_spec; auto. Qed.
Lemma buffers_readonly raw base a hi b end_b :
  disjoint a (hi-a) base (Z.of_nat (length raw)) -> disjoint b (end_b-b) base (Z.of_nat (length raw)) ->
  readonly base [(0,raw)] (buffers_policy a hi b end_b).
Proof.
  intros Da Db o bs [Eq|[]] k K. injection Eq as <- <-.
  apply Bool.not_true_is_false. cbn [buffers_policy writable]. rewrite orb_true_iff,!between_spec.
  unfold disjoint in *; lia.
Qed.
Lemma vector_readable l a w : vector_ok l a w=true -> vector_ok l a false=true.
Proof. unfold vector_ok. destruct (access l a),w; cbn; intro H; try exact H; now rewrite ?andb_false_r in H. Qed.

Lemma returned_registers loc initial final before after s t :
  restores_rsp initial final -> preserves_sysv initial final ->
  (forall g, match Blocks.gpr (fst initial) (gn g) with Unknown => False | _ => True end) ->
  matches loc (fst initial) (snd initial) before s -> matches loc (fst final) (snd final) after t ->
  rip t = w64 (caller_pc loc) -> caller_pc loc = load 8 s (reg s RSP) -> returns_to s t.
Proof.
  intros SP Kept Known [Ri _] [Ro _] End Caller. split.
  - rewrite End,Caller. apply w64_small,Memory.load8_range.
  - split.
    + specialize (Ri RSP);specialize (Ro RSP). change (gn RSP) with 4%nat in *.
      unfold restores_rsp,pointer_at in SP. destruct (Blocks.gpr (fst initial) 4%nat) as [|a|] eqn:A;
        try discriminate. injection SP as SP. rewrite SP in Ro. cbn [represents] in Ri,Ro. rewrite Ro,Ri.
      unfold address_of,offset,w64; cbn [fst snd]. rewrite Z.add_mod_idemp_l by lia. now rewrite Z.add_assoc.
    + intros g In. change (List.In (gn g) sysv_saved) in In. specialize (Ri g); specialize (Ro g);specialize (Known g).
      rewrite (Kept _ In) in Ro. destruct (Blocks.gpr (fst initial) (gn g)); congruence || contradiction.
Qed.

Theorem call p l loc pol (tracked:cell -> Prop) raw (writable_bytes:Z -> Prop) initial final after s access post :
  RegionRun.certificate p raw -> readonly (code_base loc) [(0,raw)] pol ->
  addresses loc l -> (forall a, vector_ok l a false=true -> tracked (VectorCell a)) ->
  (forall a, return_ok l a=true -> w64 (address_of loc a)=address_of loc a) ->
  (forall off c op, In (off,op) (RegionRun.sites p) -> alignment loc c op) ->
  (forall x, writable_bytes x -> writable pol x=true) ->
  images_ok (code_base loc) [(0,raw)] s ->
  rip s = w64 (pc_word loc (Blocks.rip (fst initial))) ->
  caller_pc loc = load 8 s (reg s RSP) ->
  (forall g, match Blocks.gpr (fst initial) (gn g) with Unknown => False | _ => True end) ->
  matches loc (fst initial) (snd initial) (byte s) s ->
  call_result p l initial final access
    (byte_execution p l loc tracked writable_bytes initial final (byte s) after) post ->
  exists n t,RegionAccess.segment loc l raw pol (RegionAccess.pop_region loc (fst initial) writable_bytes) n s t /\
    returns_to s t /\ forall x,byte t x=after x.
Proof.
  intros Cert Out Rows Map Slots Al Allow Im PC PCret Known M Call.
  destruct (byte_run_with_access p l loc pol tracked raw Cert Out Rows Map Slots Al initial final (byte s) after s writable_bytes
    (did_return Call) (byte_guarantee Call) Allow Im PC M) as [k [t [Run [Back [_ Final]]]]].
  exists k,t. split; [exact Run|]. split; [|exact (proj2 (proj2 (proj2 Final)))].
  eapply returned_registers; [exact (restored_stack Call)|exact (saved_registers Call)|exact Known|
    exact M|exact Final|exact Back|exact PCret].
Qed.

From Machine Require sym.cursors.LinkedCalls sym.regions.KnownRegisters.
From Machine Require sym.cursors.Related.

(* A caller resuming after a region routine reads every returned register and
   byte from the same physical state. The core supplies the live opmask bank. *)
Lemma exported loc final flat t bank :
 KnownRegisters.known_registers (fst final) -> matches loc (fst final) (snd final) flat t ->
 (forall k j,kbit t k j=(j<?64)%nat && bank k j) ->
 Related.related (LinkedCalls.export_state loc final flat) None bank t.
Proof.
 intros Known [R [F [V M]]] K;constructor.
 - intro g;specialize (R g);specialize (Known (gn g));unfold LinkedCalls.export_state,LinkedCalls.decode;
   cbn [LinkedCalls.regs];destruct (Blocks.gpr(fst final)(gn g));cbn [resolve_scalar represents] in *;
   [rewrite w64_idem;exact R|rewrite w64_idem;exact R|contradiction].
 - intros z j J;change (lane t z j=w64 (Blocks.zmm(snd final) j z));rewrite <- (V _ _ J);symmetry;apply w64_idem.
 - unfold Related.flag_le;cbn [LinkedCalls.export_state LinkedCalls.flag].
   destruct (Blocks.zf (fst final)) eqn:B;[exact (F _ B)|exact I].
 - exact I.
 - intro x;change (byte t x=flat x mod 256);rewrite <- (M x). unfold byte;rewrite Z.mod_mod by discriminate;reflexivity.
 - exact K.
Qed.

From Machine Require sym.regions.RegionCursor sym.cursors.LinkedRun.

(* Import a cursor into a routine's region-tagged state. Its argument proof
   supplies the concrete address for every tagged register. *)
Lemma import_cursor loc st p bank c :
 LinkedCalls.well_formed (LinkedRun.machine p) ->
 Related.related (LinkedRun.machine p) (LinkedRun.carry p) bank c ->
 (forall r,resolve_scalar loc (Blocks.gpr (fst st) r)=Some(LinkedCalls.regs (LinkedRun.machine p) r)) ->
 Blocks.zf (fst st)=LinkedCalls.flag (LinkedRun.machine p) ->
 (forall j z,(j<8)%nat -> Blocks.zmm (snd st) j z=LinkedCalls.vectors (LinkedRun.machine p) j z) ->
 matches loc (fst st) (snd st) (LinkedCalls.mem(LinkedRun.machine p)) c.
Proof.
 intros W R G F V;split;[|split;[|split]].
 - intro g;specialize (G (gn g));rewrite (Related.rd_reg _ _ _ _ W R).
   destruct (Blocks.gpr (fst st) (gn g));cbn [resolve_scalar represents] in *;
     try discriminate;injection G as H;rewrite H;symmetry;apply w64_small,(proj1 W).
 - intros b B;rewrite F in B;exact (Related.rd_zf _ _ _ _ R _ B).
 - intros j z J;rewrite (Related.rd_vec _ _ _ _ W R) by exact J;symmetry;apply V,J.
 - exact (Related.rd_mem _ _ _ _ W R).
Qed.

(* The same return transfers the concrete registers, memory and all opmasks
   to the caller. No new mask assignment may be chosen at the boundary. *)
Lemma resume program l loc fuel st p r (execution:nat->State.state->State.state->Prop) c bank :
 RegionCursor.summarize program l loc fuel st p=Some r ->
 Blocks.returns program l st (RegionCursor.final_state r) -> KnownRegisters.known_registers(fst st) ->
 Related.related (LinkedRun.machine p) (LinkedRun.carry p) bank c ->
 let last:=RegionCursor.final_state r in let q:=RegionCursor.resumed r in
 (exists n t,execution n c t /\ rip t=w64(caller_pc loc) /\ kmasks t=kmasks c /\
   matches loc (fst last) (snd last) (LinkedCalls.mem(LinkedRun.machine q)) t) ->
 exists n t,execution n c t /\ rip t=w64(LinkedRun.ip q) /\
   Related.related (LinkedRun.machine q) (LinkedRun.carry q) bank t.
Proof.
 intros Exec [Reached Ret] Known R last q [n [t [Run [Back [Masks Match]]]]].
 destruct (RegionCursor.view _ _ _ _ _ _ _ Exec) as [Out [Carry PC]];fold last q in Out,Carry,PC,Ret,Reached.
 exists n,t;split;[exact Run|split;[now rewrite PC,Ret|]].
 rewrite Out at 1;rewrite Carry;eapply exported;[eapply KnownRegisters.reaches_known;eassumption|exact Match|].
 intros k j;unfold kbit;rewrite Masks;exact (Related.rel_k _ _ _ _ R k j).
Qed.
