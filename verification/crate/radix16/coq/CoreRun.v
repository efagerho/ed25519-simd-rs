(* PUSH/CALL, the scalar reducer, POP, packed digit stores and RET share
   one stack and one byte memory. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.MemoryGeometry sym.regions.RegionResult
 sym.cursors.LinkedCalls sym.regions.WordBounds.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics Reads Program Memory Policy Images Calls BlockWalk.
From Machine Require Import sym.cursors.Related sym.cursors.Correspond.
From Machine Require sym.regions.RegionABI sym.regions.RegionAccess sym.cursors.StateView sym.packing.BlockPipeline sym.packing.PackedSim.
From Machine.core.theory Require Access BlockAccess.
Module G := Machine.core.Access.
Module GA := Machine.core.theory.Access.
From Curve25519 Require Import SignedRadix16.
From Ed25519Simd.Scalar Require Import ScalarSpec.
From Ed25519Simd.Scalar Require Audit ScalarMemory Object ObjectBytes.
From Ed25519Simd.Radix16 Require Import LinkedBytes Program Audit Execution Packing Routing.
Import ListNotations. Local Open Scope Z_scope.
Module C := Machine.core.theory.Program.
Module P := Packed.
Module N := Ed25519Simd.Scalar.Audit.
Module H := RegionABI.
Local Notation pc := wrapper_pc.
Local Notation target := reducer_pc.
Definition code := LinkedBytes.symbol_bytes.
Definition helper := Ed25519Simd.Scalar.ObjectBytes.symbol_bytes.
Definition bodybytes := flat_map P.encode tail.
Definition rel := target-(pc+6).
Lemma save_bytes : Decode.decode code=Some(1%nat,PUSH RDI).
Proof. vm_compute;reflexivity. Qed.
Lemma call_bytes : Decode.decode (skipn 1 code)=Some(5%nat,CALL rel).
Proof. vm_compute;reflexivity. Qed.
Lemma pop_bytes : Decode.decode (skipn 6 code)=Some(1%nat,POP RDI).
Proof. vm_compute;reflexivity. Qed.
Lemma image_tail : skipn 7 code=bodybytes++encode RET.
Proof. vm_compute;reflexivity. Qed.
Lemma lengths : size code=7+Z.of_nat(length bodybytes)+1 /\ 0<size helper /\
 disjoint pc (size code) target (size helper).
Proof. vm_compute;intuition discriminate. Qed.
Lemma packing_checked : BlockPipeline.checked false 8 (BlockPipeline.Pack tail)=true.
Proof. vm_compute;reflexivity. Qed.

Local Notation outer := Audit.store_policy.
Lemma allows c x : State.writable (outer c) x=true <->
 reg c RDI<=x<reg c RDI+512 \/ reg c RSP-16<=x<reg c RSP.
Proof. unfold Audit.store_policy,H.buffers_policy;cbn [State.writable];rewrite orb_true_iff,!H.between_spec;tauto. Qed.
Section Entry.
Variables (slide:Z) (c:State.state).
Let sp:=reg c RSP. Let dst:=reg c RDI. Let src:=reg c RSI.
Let a:=slide+pc. Let b:=slide+target.
Hypotheses (M:C.loaded c a code) (Child:C.loaded c b helper) (IP:rip c=w64 a)
  (Place:Audit.placement sp dst src a (size code) b (size helper)).
Local Ltac geom :=
 let bounds:=fresh in
 destruct Place as [? ? ? ? ? ? ? bounds];
 destruct (bounds _ _ (or_introl eq_refl)) as [? [? [? ?]]];
 destruct (bounds _ _ (or_intror (or_introl eq_refl))) as [? [? [? ?]]];
 destruct lengths as [? [? ?]];unfold a,b in *;
 unfold fits64,disjoint,word64 in *;lia.
Let perm:=Audit.permissions c a code b helper.
Lemma wrapper_fetch : BlockAccess.executable (G.executable perm) a [(0,code)].
Proof.
 intros off bs [Eq|[]] j J;injection Eq as <- <-.
 apply RegionAccess.byte_region with (base:=a) (size:=size code);[now left|unfold size;lia].
Qed.
Lemma wrapper_read s off n i : C.loaded s a code -> rip s=w64(a+off) ->
 fetch [(0,code)] off=Some(n,i) -> GA.data_allowed (G.readable perm) s (a+off+Z.of_nat n) i ->
 G.step perm (outer c) s=Step.step (outer c) s.
Proof.
 intros Map At Dec Data.
 assert (Im:images_ok a [(0,code)] s).
 { apply Images.one_image;[exact Map|apply (code_ranges _ _ _ _ _ _ _ Place a (size code));now left]. }
 rewrite (BlockAccess.fetched _ _ _ _ _ _ _ _ Im wrapper_fetch At Dec Data).
 symmetry;apply (fetch_step _ _ _ _ _ _ _ Im At Dec).
Qed.
Lemma stack_read x : sp-16<=x -> x+8<=sp+8 -> G.span_ok (G.readable perm) x 8=true.
Proof.
 intros L U;eapply RegionAccess.span_region with (base:=sp-16) (size:=24);
   [now right;right;left|geom|geom|exact L|change (x+8<=sp-16+24);lia].
Qed.

Definition saved := Calls.enter c dst (a+1).
Definition invoked := Calls.enter saved (a+6) b.
Lemma slot0 : Calls.slot c=sp-8.
Proof. unfold Calls.slot;fold sp;apply w64_small;geom. Qed.
Lemma saved_sp : reg saved RSP=sp-8.
Proof. unfold saved;rewrite Calls.stack_pointer,slot0;reflexivity. Qed.
Lemma slot1 : Calls.slot saved=sp-16.
Proof. unfold Calls.slot;rewrite saved_sp,w64_small by geom;ring. Qed.
Lemma invoked_sp : reg invoked RSP=sp-16.
Proof. unfold invoked;rewrite Calls.stack_pointer;exact slot1. Qed.
Lemma invoked_pc : rip invoked=b.
Proof. unfold invoked,Calls.enter;rewrite rip_with_pc;apply w64_small;geom. Qed.
Lemma original_arg g : g<>RSP -> reg invoked g=reg c g.
Proof. intro G;unfold invoked,saved;now rewrite !Calls.argument by exact G. Qed.
Lemma return_slot : load 8 invoked (reg invoked RSP)=a+6.
Proof. unfold invoked;rewrite Calls.stack_pointer,Calls.stack_word;apply w64_small;geom. Qed.
Lemma saved_word : load 8 saved (sp-8)=dst.
Proof. rewrite <-slot0;unfold saved;rewrite Calls.stack_word;apply w64_idem. Qed.
Lemma stack_permission address : sp-16<=address /\ address+8<=sp -> permitted (outer c) address 8=true.
Proof. intros Bound;unfold permitted;apply forallb_forall;intros i I;apply in_seq in I;apply allows;right;fold sp;lia. Qed.
Lemma wrapper_ro i : (i<length code)%nat -> State.writable (outer c) (a+Z.of_nat i)=false.
Proof. intro I;apply not_true_is_false;rewrite allows;fold sp dst;intro X;unfold size in *;geom. Qed.
Lemma helper_ro i : (i<length helper)%nat -> State.writable (outer c) (b+Z.of_nat i)=false.
Proof. intro I;apply not_true_is_false;rewrite allows;fold sp dst;intro X;unfold size in *;geom. Qed.
Lemma prologue_checked : G.run perm (outer c) 2 c=Some invoked.
Proof.
 assert (Save:Step.step (outer c) c=Some saved).
 { rewrite (C.step_loaded _ _ a code 0 _ _ M ltac:(rewrite Z.add_0_r,IP;apply w64_small;geom)
     save_bytes ltac:(lia)).
   unfold saved,Calls.enter;cbn [exec]. unfold store.
   change (permitted (outer c) (w64(reg c RSP-8)) 8) with (permitted (outer c) (Calls.slot c) 8).
   rewrite (stack_permission (Calls.slot c) ltac:(rewrite slot0;lia)).
   rewrite IP,(w64_small a) by geom;reflexivity. }
 assert (One:Step.run (outer c) 1 c=Some saved) by (cbn [Step.run];now rewrite Save).
 assert (At:rip saved=a+1) by (unfold saved,Calls.enter;rewrite rip_with_pc;apply w64_small;geom).
 assert (Call:Step.step (outer c) saved=Some invoked).
 { unfold invoked. replace b with (a+6+rel) by (unfold a,b,rel;ring).
   apply Calls.direct.
   - rewrite (C.step_loaded _ _ a code 1 _ _ (Images.loaded_after _ _ _ _ _ _ One M wrapper_ro) At call_bytes ltac:(lia)),At.
     replace (a+1+Z.of_nat 5) with (a+6) by ring;reflexivity.
   - apply stack_permission;rewrite slot1;lia. }
 cbn [G.run];rewrite (wrapper_read c 0 1 (PUSH RDI) M ltac:(now rewrite Z.add_0_r)
   ltac:(vm_compute;reflexivity) ltac:(intros x n [])),Save.
 rewrite (wrapper_read saved 1 5 (CALL rel) (Images.loaded_after _ _ _ _ _ _ One M wrapper_ro)
   ltac:(rewrite At;apply eq_sym,w64_small;geom) ltac:(vm_compute;reflexivity) ltac:(intros x n [])),Call;reflexivity.
Qed.

Lemma prologue : Step.run (outer c) 2 c=Some invoked.
Proof. exact (GA.run_erases _ _ _ _ _ prologue_checked). Qed.

Lemma child_place : ScalarMemory.valid_placement (N.layout invoked) (size helper).
Proof.
 unfold ScalarMemory.valid_placement,N.layout;cbn [origin code_base caller_pc ScalarABI.output ScalarABI.input ScalarABI.stack Nat.eqb].
 rewrite invoked_pc,return_slot,invoked_sp,!original_arg by discriminate;fold src dst.
 repeat split;try geom.
 replace (sp-16) with (sp+(-1)*16) by ring;rewrite Z.mod_add by lia;apply Place.
Qed.

Lemma preserves_saved : load 8 invoked (sp-8)=dst.
Proof.
 rewrite <-saved_word;unfold invoked,Calls.enter;rewrite load_with_pc,load_set_reg,<-!H.reads_any.
 apply preserved_read with(outside:=fun x=>sp-8<=x<sp);[|intros k K;change (0<=k<8) in K;lia].
 intros x X;unfold byte,with_mem,write_mem;cbn [State.mem];rewrite slot1.
 replace ((sp-16<=?x)&&(x<?sp-16+8)) with false;[reflexivity|].
 symmetry;apply andb_false_iff;right;apply Z.ltb_ge;lia.
Qed.
Lemma reducer_allows : includes (outer c) (N.policy (N.layout invoked)).
Proof.
 intros x Write;apply allows;left;change (H.between (reg invoked RDI) (reg invoked RDI+320) x=true) in Write.
 rewrite H.between_spec,original_arg in Write by discriminate;lia.
Qed.
Lemma child_fetch x : G.executable (N.permissions (N.layout invoked) helper) x=true -> G.executable perm x=true.
Proof.
 change (GA.within (rip invoked) (size helper) x=true -> G.executable perm x=true);rewrite invoked_pc.
 intro X;apply RegionAccess.byte_region with (base:=b) (size:=size helper);[now right;left|].
 unfold GA.within in X;apply andb_true_iff in X as [L U];apply Z.leb_le in L;apply Z.ltb_lt in U;lia.
Qed.
Lemma child_read x : G.readable (N.permissions (N.layout invoked) helper) x=true -> G.readable perm x=true.
Proof.
 change (RegionAccess.in_regions [(reg invoked RSI,512);(reg invoked RDI,320);(reg invoked RSP,8)] x=true -> G.readable perm x=true).
 rewrite invoked_sp,!original_arg by discriminate;fold sp dst src.
 cbn [RegionAccess.in_regions existsb G.readable perm Audit.permissions].
 rewrite !orb_false_r,!orb_true_iff;intros [A|[B|C]];[tauto|tauto|right;right].
 unfold GA.within in *;apply andb_true_iff in C as [L U];apply Z.ltb_lt in U;
 apply andb_true_iff;split;[exact L|apply Z.ltb_lt;lia].
Qed.

Lemma input_words j : (j<8)%nat -> lane_input (H.words invoked src) j=lane_input (H.words c src) j.
Proof.
 intro J;unfold lane_input;f_equal;apply map_ext_in;intros i I;apply in_seq in I.
 unfold H.words,ByteRanges.buffer_words;rewrite !H.reads_any.
 apply (Policy.load_after _ _ _ _ prologue 8 _);intros x X;apply not_true_is_false;rewrite allows.
 fold dst sp;rewrite Nat2Z.inj_add,Nat2Z.inj_mul in X;change (Z.of_nat 8) with 8 in X;geom.
Qed.
Lemma suffix_at s : C.loaded s a code -> C.loaded s (a+7) (bodybytes++encode RET).
Proof.
 intro Image;rewrite <-image_tail.
 assert (Split:C.loaded s a (firstn 7 code++skipn 7 code)) by now rewrite firstn_skipn.
 exact (C.loaded_suffix _ _ _ _ Split).
Qed.
Definition restored back := with_pc (set_reg (set_reg back RSP (w64(reg back RSP+8)))
  RDI (load 8 back (reg back RSP))) (a+7).
Lemma restore back : C.loaded back a code -> rip back=a+6 -> reg back RSP=sp-8 ->
 load 8 back (sp-8)=dst ->
 Step.step (outer c) back=Some(restored back) /\ reg (restored back) RDI=dst /\
 reg (restored back) RSP=sp /\ rip (restored back)=w64(a+7).
Proof.
 intros Map At Stack Saved;split.
 - rewrite (C.step_loaded _ _ a code 6 _ _ Map At pop_bytes ltac:(lia)),At.
   unfold restored;cbn [exec];replace (a+6+Z.of_nat 1) with (a+7) by ring;reflexivity.
 - split;[change (w64(load 8 back (reg back RSP))=dst);rewrite Stack,Saved;apply w64_idem|split].
   + change (w64(w64(reg back RSP+8))=sp);rewrite w64_idem,Stack;replace (sp-8+8) with sp by ring;apply w64_idem.
   + reflexivity.
Qed.
Lemma packed_gprs s r : r<>RAX -> regs (P.execute 8 tail s) (gn r)=regs s (gn r).
Proof. destruct r;intros N;try contradiction;reflexivity. Qed.
Local Opaque P.execute.
Lemma body_run back n : G.run (N.permissions (N.layout invoked) helper) (N.policy (N.layout invoked)) n invoked=Some back ->
 rip back=load 8 invoked (reg invoked RSP) -> reg back RSP=w64(reg invoked RSP+8) ->
 (forall g,g<>RAX -> g<>RSP -> reg back g=reg invoked g) ->
 scalar_spec (H.words invoked (reg invoked RSI)) (H.words back (reg invoked RDI)) ->
 exists k t,G.run perm (outer c) k c=Some t /\ H.returns_to c t /\
 forall j,(j<8)%nat -> let ds:=signed_digits (byte t) dst j in
 Forall (fun d=> -8<=d<8) ds /\ number 16 ds=lane_input (H.words c src) j mod L.
Proof.
 intros GuardedChild Back Stack Saved Spec.
 pose proof (GA.run_erases _ _ _ _ _ GuardedChild) as ChildRun.
 assert (FullChecked:G.run perm (outer c) (2+n) c=Some back).
 { eapply GA.run_append;[exact prologue_checked|eapply GA.run_weaken;[exact reducer_allows|exact child_fetch|exact child_read|exact GuardedChild]]. }
 pose proof (GA.run_erases _ _ _ _ _ FullChecked) as Full.
 rewrite invoked_sp in Stack;replace (sp-16+8) with (sp-8) in Stack by ring;rewrite w64_small in Stack by geom.
 assert (At:rip back=a+6) by now rewrite Back,return_slot.
 assert (Word:load 8 back (sp-8)=dst).
 { rewrite <-preserves_saved;apply (Policy.load_after _ _ _ _ ChildRun 8 _);intros x X;apply not_true_is_false.
   change (H.between (reg invoked RDI) (reg invoked RDI+320) x=true -> False).
   rewrite H.between_spec,original_arg by discriminate;fold dst;geom. }
 set (up:=restored back).
 destruct (restore back (Images.loaded_after _ _ _ _ _ _ Full M wrapper_ro) At Stack Word) as [Pop [D [S PC]]].
 fold up in Pop,D,S,PC.
 assert (BeforeChecked:G.run perm (outer c) ((2+n)+1) c=Some up).
 { eapply GA.run_append;[exact FullChecked|]. cbn [G.run].
   rewrite (wrapper_read back 6 1 (POP RDI) (Images.loaded_after _ _ _ _ _ _ Full M wrapper_ro)
     ltac:(rewrite At;apply eq_sym,w64_small;geom) ltac:(vm_compute;reflexivity)),Pop;[reflexivity|].
   assert (OK:G.span_ok (G.readable perm) (reg back RSP) 8=true) by (rewrite Stack;apply stack_read;lia).
   exact (GA.single_span _ _ _ OK). }
 pose proof (GA.run_erases _ _ _ _ _ BeforeChecked) as Before.
 set (st:=StateView.cpu up). set (p:=BlockPipeline.policy 8 st).
 assert (Sub:includes (outer c) p).
 { intros x Yes;apply allows;left;apply BlockPipeline.allowed in Yes.
   change (reg up RDI<=x<reg up RDI+512) in Yes;rewrite D in Yes;exact Yes. }
 assert (Win:BlockPipeline.window 8 st (a+7) (bodybytes++encode RET) up).
 { constructor;[exact PC|apply suffix_at;exact (Images.loaded_after _ _ _ _ _ _ Before M wrapper_ro)| |].
   - rewrite length_app,Nat2Z.inj_add;change (Z.of_nat (length (encode RET))) with 1;geom.
   - intros i I.
     change (~(reg up RDI<=a+7+Z.of_nat i<reg up RDI+512));rewrite D.
     apply Nat2Z.inj_lt in I;rewrite length_app,Nat2Z.inj_add in I;change (Z.of_nat(length(encode RET))) with 1 in I;geom. }
 destruct (BlockPipeline.execute_block 8 st false ltac:(discriminate)
   ltac:(change (fits64 (reg up RDI) 512);rewrite D;apply Place)
   (BlockPipeline.Pack tail) st up (State.kmasks up) (a+7) packing_checked
   (BlockPipeline.front _ _ _ _ _ _ Win) eq_refl (StateView.words up) (StateView.unknown_carry up))
   as (k & last & Stores & Guarded & AtLast & WF & RL).
 change (Step.run p k up=Some last) in Stores.
 change (related (P.execute 8 tail st) None (State.kmasks up) last) in RL.
 change (well_formed (P.execute 8 tail st)) in WF.
 set (lastpc:=a+7+Z.of_nat(length bodybytes)).
 pose proof (BlockPipeline.after _ _ _ _ _ _ _ _ Win Stores AtLast) as End.
 change (BlockPipeline.window 8 st lastpc (encode RET) last) in End.
 destruct End as [LastPC RetBytes [Lower Upper] _].
 assert (Region:G.run perm p k up=Some last).
 { apply Guarded.
   - intros j J;apply RegionAccess.byte_region with (base:=a) (size:=size code);[now left|].
     cbn [flat_map] in J;rewrite app_nil_r in J;change (j<length bodybytes)%nat in J;geom.
   - split;[|exact I]. intros x InRow;apply existsb_exists in InRow as [op [Present Read]].
     assert (Rows:forallb (fun op=>match op with P.AddRow _ _ r=>(r<?5)%nat|_=>true end) tail=true) by reflexivity.
     apply forallb_forall with (x:=op) in Rows;[|exact Present];destruct op;try discriminate.
     cbn [PackedSim.reads_row] in Read;apply Nat.ltb_lt in Rows;unfold GA.within in Read.
     apply andb_true_iff in Read as [Lo Hi];apply Z.leb_le in Lo;apply Z.ltb_lt in Hi.
     change (reg up RDI+64*Z.of_nat row<=x) in Lo;change (x<reg up RDI+64*Z.of_nat row+64) in Hi;
     rewrite D in Lo,Hi;apply RegionAccess.byte_region with (base:=dst) (size:=320);[now right;left|lia]. }
 assert (PackedChecked:G.run perm (outer c) (((2+n)+1)+k) c=Some last).
 { eapply GA.run_append;[exact BeforeChecked|eapply GA.run_weaken;[exact Sub| | |exact Region];auto]. }
 pose proof (GA.run_erases _ _ _ _ _ PackedChecked) as Packed.
 assert (LastSP:reg last RSP=sp).
 { rewrite (rd_reg _ _ _ _ WF RL),packed_gprs by discriminate;exact S. }
 assert (Link:load 8 last sp=load 8 c sp).
 { apply (Policy.load_after _ _ _ _ Packed 8 _);intros x X;apply not_true_is_false;rewrite allows;fold sp dst;geom. }
 assert (RetStep:Step.step (outer c) last=exec (outer c) RET (lastpc+1) last).
 { apply (C.step_encoded (outer c) last lastpc RET [] eq_refl RetBytes).
   rewrite LastPC;apply w64_small;change (lastpc+1<=2^64) in Upper;lia. }
 set (t:=with_pc (set_reg last RSP (w64(reg last RSP+8))) (load 8 last (reg last RSP))).
 exists ((((2+n)+1)+k)+1)%nat,t;split.
 - eapply GA.run_append;[exact PackedChecked|cbn [G.run]].
   set (off:=7+Z.of_nat(length bodybytes)).
   rewrite (wrapper_read last off 1 RET (Images.loaded_after _ _ _ _ _ _ Packed M wrapper_ro)
     ltac:(unfold off;rewrite Z.add_assoc;exact LastPC) ltac:(vm_compute;reflexivity)),RetStep;[reflexivity|].
   assert (OK:G.span_ok (G.readable perm) (reg last RSP) 8=true) by (rewrite LastSP;apply stack_read;lia).
   exact (GA.single_span _ _ _ OK).
 - split.
   + unfold H.returns_to,t;rewrite rip_with_pc,LastSP,Link,w64_small by apply Memory.load8_range.
     split;[reflexivity|split;[change (w64(w64(sp+8))=w64(sp+8));apply w64_idem|]].
     intros g Keep. assert (A:g<>RAX /\ g<>RSP /\ g<>RDI) by
       (destruct g;vm_compute in Keep;intuition discriminate).
     destruct A as [RA [RS RD]]. assert (SpEq:gpr_eqb g RSP=false) by (apply not_true_is_false;now rewrite gpr_eqb_eq).
     assert (DiEq:gpr_eqb g RDI=false) by (apply not_true_is_false;now rewrite gpr_eqb_eq).
     rewrite reg_with_pc,reg_set_reg,SpEq.
     rewrite (rd_reg _ _ _ _ WF RL),packed_gprs by exact RA.
     change (RegionABI.regs up (gn g)=reg c g);rewrite RegionABI.reg_at.
     unfold up,restored;rewrite reg_with_pc,!reg_set_reg.
     rewrite DiEq,SpEq;now rewrite Saved,original_arg by assumption.
   + intros j J.
     destruct (Spec j J) as [Value Bounds]. rewrite !original_arg in Value,Bounds by discriminate;fold src dst in Value,Bounds.
     rewrite input_words in Value by exact J.
     assert (Outputs:limb_words st=H.words back dst).
     { unfold limb_words,st,H.words;change (buffer_words (byte up) (reg up RDI)=buffer_words (byte back) dst).
       rewrite D;reflexivity. }
     specialize (digits_from_residue st (lane_input (H.words c src) j mod L) j J
       ltac:(rewrite Outputs;exact Value) ltac:(rewrite Outputs;exact Bounds) (canonical_residue _)) as Digits.
     replace (signed_digits (byte t) dst j) with (signed_digits (LinkedCalls.mem (P.execute 8 tail st)) (regs st 7%nat) j).
     * exact Digits.
     * unfold signed_digits;apply map_ext;intro i;f_equal;change (regs st 7%nat) with (reg up RDI);rewrite D.
       symmetry;apply (rd_mem _ _ _ _ WF RL).
Qed.

Theorem complete :
 exists k t,G.run perm (outer c) k c=Some t /\ H.returns_to c t /\
 forall j,(j<8)%nat -> let ds:=signed_digits (byte t) dst j in
 Forall (fun d=> -8<=d<8) ds /\ number 16 ds=lane_input (H.words c src) j mod L.
Proof.
 pose proof (Images.loaded_after _ _ _ _ _ _ prologue Child helper_ro) as Map.
 rewrite <-invoked_pc in Map. destruct (Scalar.Audit.core_return _ Scalar.Object.assembled_scalar_correct invoked Map child_place)
   as (n & back & Run & Back & Stack & Saved & Spec).
 exact (body_run back n Run Back Stack Saved Spec).
Qed.
End Entry.
