From Ed25519Simd.KeyTable Require ExitAccess.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.WordSemantics sym.regions.WordBounds
 sym.cursors.MappedFetch sym.cursors.InstructionRoute sym.regions.ByteMemory sym.regions.FlatMemory sym.regions.MemoryGeometry sym.regions.RegionResult.
From Machine Require sym.cursors.StoreHistory.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Permissions Basics Images.
From Machine Require sym.cursors.CursorProgram sym.cursors.Related.
From Ed25519Simd.KeyTable Require Import CallLayout.
From Ed25519Simd.KeyTable Require NativeEntry NativeReturn NativeTable TableContents IdentityAccess.
From Ed25519Simd.Decode Require DecoderBytes.
Import ListNotations. Local Open Scope Z_scope.

Definition buffers p:=let s:=machine p in
 let sp:=regs s 4%nat in let pt:=regs s 7%nat in let dst:=regs s 6%nat in
 Layout sp pt dst (footprint sp pt dst).

Definition execute bias p ks:=let e:=buffers p in
 let base:=CallLayout.base bias in
 bind (NativeEntry.execute base text (StoreHistory.fresh p)) (fun init=>
 bind (TableRounds.observe bias e init ks) (fun '(last,k)=>
 option_map (fun q=>(StoreHistory.rejoin p q,k)) (NativeReturn.execute base text last))).

Record result p q : Prop:=Result {
 return_pc:ip q=read_word (mem(machine p)) (sp (buffers p));
 words:well_formed(machine q);
 return_sp:regs(machine q) 4%nat=word(sp (buffers p)+8);
 saved_registers:forall r,In r sysv_saved -> regs(machine q) r=regs(machine p) r;
 stores:StoreHistory.extends (private (buffers p)) p q;
 parent:let e:=buffers p in preserved (Frame.keep (sp e) (point_ptr e) (table_ptr e))
    (Frame.saved (sp e) p) (mem(machine q));
 table:let e:=buffers p in NativeTable.contents (table_ptr e)
    (buffer_words (mem(machine p)) (point_ptr e)) (mem(machine q))
}.

Definition store_policy sp pt dst:=State.Policy (fun x=>Permissions.within (sp-2424) 2424 x ||
 Permissions.within pt 1280 x || Permissions.within dst 21760 x).
Lemma stores_spec sp pt dst x : State.writable (store_policy sp pt dst) x=true <-> footprint sp pt dst x.
Proof. unfold store_policy,footprint,span;cbn [State.writable];rewrite !orb_true_iff,!Permissions.within_spec;intuition lia. Qed.

Definition permissions bias sp pt dst:=Permissions.join
 (CorePass.permissions bias (Layout sp pt dst (footprint sp pt dst))) (ExitAccess.permissions bias sp).

Definition return_under bias pol p ks q bank := forall s,
 State.rip s=Bits.w64(ip p) -> Related.related (machine p) (carry p) ks s ->
 exists u,Machine.core.Access.run (IdentityAccess.permissions bias) pol IdentityAccess.ticks s=Some u /\
 NativeTable.center (table_ptr (buffers p)) (State.byte u) /\
 exists n t,Machine.core.Access.run (permissions bias (sp (buffers p)) (point_ptr (buffers p)) (table_ptr (buffers p))) pol n u=Some t /\ State.rip t=Bits.w64(ip q) /\
   Related.related (machine q) (carry q) bank t.

Definition core_return bias p ks q bank := forall pol,
 (forall x,private (buffers p) x -> State.writable pol x=true) -> return_under bias pol p ks q bank.

Definition contract pc raw decoder ds helper hs cached cs:=forall bias p ks,
 let e:=buffers p in
 ip p=bias+pc -> regs(machine p) 2%nat=8 -> well_formed(machine p) ->
 Frame.placement [] 8 (sp e) (point_ptr e) (table_ptr e) ->
 (bias+decoder) mod 64=0 ->
 loaded_images [(pc,raw);(decoder,ds);(helper,hs);(cached,cs)] (machine p) bias e ->
 exists q bank,execute bias p ks=Some(q,bank) /\ result p q /\ core_return bias p ks q bank.

Lemma local_placement p : let e:=buffers p in
 Frame.placement [] 8 (sp e) (point_ptr e) (table_ptr e) -> placement e.
Proof.
 intros e [SA [PA [_ [Stack [Point [Table [PT [SP [ST _]]]]]]]]].
 constructor;try assumption;try exact (fun x X=>X).
 - unfold disjoint in *;tauto.
 - unfold disjoint in *;tauto.
Qed.

Theorem checked : NativeEntry.image CallLayout.text -> linked CallLayout.text NativeReturn.path ->
 contract KeyTable.ObjectBytes.address KeyTable.ObjectBytes.symbol_bytes DecoderBytes.address DecoderBytes.symbol_bytes
 HelperBytes.address HelperBytes.symbol_bytes KeyTable.CachedBytes.address KeyTable.CachedBytes.symbol_bytes.
Proof.
 intros Entry Return bias p ks e At Eight W Place Align Image.
 pose proof(local_placement p Place) as P;fold e in P.
 set (a:=StoreHistory.fresh p);set (o:=CallLayout.base bias).
 pose proof(proj2(symbols _ _ _ Image _ _ builder_in)) as Map.
 assert (Valid:CursorSegment.valid_cursor (machine p) (writable e) a) by (split;[apply initial_accounted|exact W]).
 destruct (NativeEntry.checked (machine p) (writable e) o text (sp e) (point_ptr e) (table_ptr e) a
   Entry Map Valid At ltac:(destruct(stack_fit _ P);lia)
   ltac:(destruct(table_fit _ P);unfold word64;lia)
   ltac:(intros x X;apply (permits _ P);left;unfold NativeEntry.save_area,span in *;lia)
   eq_refl eq_refl eq_refl Eight) as [init [Start Init]].
 destruct(TableContents.checked (machine p) bias e a init ks (Environment _ _ _ P Image) Align Init)
   as (last & k & Rounds & [PC Paid F Ptr] & Kept & Rows & d & Begin & Center & Body).
 destruct (NativeReturn.checked (machine p) (writable e) o text (sp e) (point_ptr e) (table_ptr e) a last
    Return Map (conj Paid F) PC (TableMultiple.multiple _ _ _ Ptr) (TableMultiple.frame_pointer _ _ _ Ptr)
    ltac:(destruct(stack_fit _ P);lia) ltac:(destruct(stack_fit _ P);lia) W
    ltac:(intros x X;pose proof(CallLayout.depth e P);pose proof(CallLayout.point_stack _ P);pose proof(table_stack _ P);
      unfold Frame.keep,CallLayout.stage,disjoint in *;intuition lia) Kept)
   as [t [Finish [Ret [[History WF] [SP [Regs Mem]]]]]].
 exists (StoreHistory.rejoin p t),k;split.
 - unfold execute;fold e o a;rewrite Start;cbn [bind];rewrite Rounds;cbn [bind];now rewrite Finish.
 - split.
   + constructor;[exact Ret|exact WF|exact SP|exact Regs|apply StoreHistory.rejoin_history;exact History| |].
     all: cbn [StoreHistory.rejoin machine];rewrite Mem;assumption.
   + intros pol Allow s IP Rel;set (Site:=Environment _ _ _ P Image).
     set (local:=store_policy (sp e) (point_ptr e) (table_ptr e)).
     assert (Local:forall x,writable e x -> State.writable local x=true) by (intro x;apply stores_spec).
     assert (Lend:Policy.includes pol local) by (intros x X;apply Allow,(proj1(stores_spec _ _ _ _) X)).
     pose proof (CorePass.initialization _ _ _ Site local _ _ _ ks Local Start Begin) as Prefix.
     assert (FieldRO:Images.readonly bias FieldAccess.images local).
     { intros addr bs M j J;destruct (symbols _ _ _ Image _ _ (BuilderBlocks.member _ _ M)) as [_ [_ Apart]].
       apply Bool.not_true_is_false;intro X;apply (Apart (bias+addr+Z.of_nat j) ltac:(lia));apply (proj1(stores_spec _ _ _ _) X). }
     pose proof (Body local Local FieldRO) as Pass.
     pose proof (proj1 Paid) as Mid.
     destruct (CursorProgram.suffix _ _ _ _ _ _ _ Pass) as [xs Log].
     rewrite Log in Mid;apply List.Forall_app in Mid as [Mid _].
     destruct (CursorProgram.fixed_native _ _ _ _ _ _ _ _ Prefix s
       (conj IP (conj W (conj (initial_accounted _ _ _ _) Rel))) Mid) as (u & Raw & Cur).
     destruct (symbols _ _ _ Image _ _ builder_in) as (Fit & Bytes & Apart).
     assert (Code:Images.images_ok bias [(KeyTable.ObjectBytes.address,text)] s).
     { intros addr bs [E|[]];injection E as <- <-;split;[exact (Related.rd_image W Rel Bytes)|exact Fit]. }
     assert (RO:Images.readonly bias [(KeyTable.ObjectBytes.address,text)] local).
     { intros addr bs [E|[]] j J;injection E as <- <-;apply Bool.not_true_is_false;intro X.
       apply (Apart (bias+origin+Z.of_nat j) ltac:(unfold text in J;lia));exact (proj1(stores_spec _ _ _ _) X). }
     assert (Args:State.rip s=Bits.w64(bias+KeyTable.ObjectBytes.address+0) /\ State.reg s State.RDX=8).
     { split;[rewrite IP,At,Z.add_0_r;reflexivity|rewrite (Related.rd_reg _ _ _ _ W Rel);exact Eight]. }
     destruct (IdentityAccess.initialize bias local RO s u Code Args Raw) as [Checked _].
     exists u;split;[eapply Permissions.run_weaken;[exact Lend| | |exact Checked];auto|split].
     * intros j i J I;rewrite <-(Center j i J I);apply Basics.read_le_ext;intros.
       exact (Related.rd_mem _ _ _ _ (proj1(proj2 Cur)) (proj2(proj2(proj2 Cur))) _).
     * destruct (CursorProgram.native _ _ _ _ _ _ _ Pass u Cur (proj1 Paid)) as (n & v & Steps & V).
       destruct (CursorProgram.counted (machine p) _ local _ _ 11 _ _ k v Local Fit
         (conj Bytes Apart) V History Finish) as [out [Tail End]].
       assert (ArgsV:State.rip v=Bits.w64(bias+origin+1947) /\ State.reg v State.R15=8 /\ State.reg v State.RBP=sp e-8).
       { destruct V as [I [Wv [_ Rv]]];rewrite I,PC;split;[reflexivity|].
         rewrite !(Related.rd_reg _ _ _ _ Wv Rv);exact (conj (TableMultiple.multiple _ _ _ Ptr) (TableMultiple.frame_pointer _ _ _ Ptr)). }
       destruct (stack_fit _ P) as [Low High].
       destruct (ExitAccess.checked bias (sp e) local RO ltac:(lia) ltac:(lia) v out
         (Images.images_after _ _ _ _ _ _ RO (Images.images_after _ _ _ _ _ _ RO Code Raw) (Permissions.run_erases _ _ _ _ _ Steps)) ArgsV Tail) as [Exit _].
       exists (n+11)%nat,out;split;[|exact (conj (proj1 End) (proj2(proj2(proj2 End))))].
       eapply Permissions.run_join.
       -- eapply Permissions.run_weaken;[exact Lend| | |exact Steps];auto.
       -- eapply Permissions.run_weaken;[exact Lend| | |exact Exit];auto.
Qed.
