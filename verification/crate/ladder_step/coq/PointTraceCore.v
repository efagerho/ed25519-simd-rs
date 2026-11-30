(* Resume the ladder caller from the actual double4 or cached-add return.
   Both leaves preserve the caller's entire opmask bank. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.cursors.LinkedCalls sym.cursors.LinkedRun
 sym.regions.KnownRegisters sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.ByteExecution sym.regions.RegionResult.
From Machine.core Require Bits Step State.
From Machine.core.theory Require Import Images.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.regions.RegionCalls sym.regions.RegionRun sym.regions.RegionABI sym.regions.Operations sym.regions.Buffers.
From Ed25519Simd Require Import PointFrame PointCore.
From Ed25519Simd.LadderStep Require Import Callees.
Import ListNotations. Local Open Scope Z_scope.

Definition returned loc gap raw extra c ret out bank :=
 exists n t,RegionAccess.G.run (PointCore.permissions loc gap raw extra) (PointCore.policy loc gap) n c=Some t /\ State.rip t=Bits.w64 ret /\ related out None bank t.

Lemma leaf program l loc gap p c bank raw extra st last after ret out :
 let s:=machine p in
 point_placement loc (Z.of_nat (length raw)) gap ->
 (forall a,return_ok l a=true -> Bits.w64(address_of loc a)=address_of loc a) ->
 (forall r,origin loc r mod 64=0) -> RegionRun.certificate program raw -> Buffers.addresses loc l ->
 MappedFetch.mapped (mem s) (code_base loc) raw ->
 well_formed s -> related s (carry p) bank c -> State.rip c=Bits.w64(code_base loc) ->
 Blocks.rip(fst st)=At 0 -> (forall r,resolve_scalar loc (Blocks.gpr(fst st) r)=Some(regs s r)) ->
 (forall a,return_memory (fst st) a=if ptr_eq a (caller_slot gap) then Some Caller else None) ->
 RegionAccess.vectors loc l (RegionAccess.in_regions (read_regions loc gap extra)) ->
 Blocks.zf(fst st)=flag s -> (forall j z,(j<8)%nat -> Blocks.zmm(snd st) j z=vectors s j z) ->
 returns program l st last ->
 byte_execution program l loc (point_mapped l gap) (writable_byte loc gap) st last (mem s) after ->
 callee_returns program l loc st (mem s) ret out -> returned loc gap raw extra c ret out bank.
Proof.
 intros s Place Slots Align Cert Rows Map W R IP Start G Slots0 Inputs F V Ret Trace Call.
 assert (Known:known_registers(fst st)) by (intros r U;specialize(G r);rewrite U in G;discriminate).
 assert (Im:images_ok (code_base loc) [(0,raw)] c).
 { apply Images.one_image.
   - exact (rd_image W R Map).
   - exact (proj1(proj2(proj2(proj2(proj2(proj2 Place)))))). }
 assert (PC:State.rip c=Bits.w64(pc_word loc (Blocks.rip(fst st)))) by (rewrite Start;cbn [pc_word];now rewrite Z.add_0_r).
 eapply RegionCalls.project;[exact Known|exact Ret|exact Trace|exact Call|exact (rel_k _ _ _ _ R)|].
 assert (Covers:=PointCore.permitted_reads loc gap raw extra l (fst st) Place Slots0 Inputs).
 enough (Body:exists n t,RegionAccess.segment loc l raw (PointCore.policy loc gap)
     (RegionAccess.pop_region loc (fst st) (writable_byte loc gap)) n c t /\
     State.rip t=Bits.w64(caller_pc loc) /\ State.kmasks t=State.kmasks c /\
     Operations.matches loc (fst last) (snd last) after t).
 { destruct Body as (n & t & Run & Post);exists n,t;exact (conj (RegionAccess.checked Run _ Covers) Post). }
 eapply (RegionRun.byte_run_with_access program l loc (PointCore.policy loc gap) (point_mapped l gap) raw);[exact Cert|exact (readonly_point _ _ _ Place)|exact Rows|exact (fun a H=>H)|
   exact Slots| |exact Ret|exact Trace|apply RegionABI.buffers_allow|exact Im|exact PC|].
 - intros off control op _;destruct op;try exact Logic.I;intros r d _;apply Align.
 - exact (RegionABI.import_cursor loc st p bank c W R G F V).
Qed.

Lemma double dp sc gap p c bank ret out : let s:=machine p in let loc:=double_loc sc dp s in
 well_formed s -> related s (carry p) bank c -> State.rip c=Bits.w64 dp ->
 MappedFetch.mapped (mem s) dp doubling_bytes -> regs s 4%nat=sc+1288+gap ->
 Double4Memory.valid_placement loc dsize gap ->
 let st:=D.entry_from_bytes loc gap (regs s) (vectors s) (flag s) (mem s) in
 callee_returns Double4.Program.double4_program Double4ABI.abi_layout loc st (mem s) ret out ->
 returned loc gap doubling_bytes nil c ret out bank.
Proof.
 intros s loc W R IP Map SP P st Call.
 assert (E:D.concrete_entry loc dsize gap (regs s)(vectors s)(mem s)).
 { constructor;try apply W;try assumption;try reflexivity;change(read_word(mem s)(sc+1288+gap)=read_word(mem s)(regs s 4%nat));now rewrite SP. }
 destruct (Double4.Native.region_result Callees.dsize _ _ _ _ (flag s) _ E)
   as [_ [last [after X]]].
 destruct (D.concrete_entry_representable _ _ _ _ _ (flag s) _ E) as [_ [_ [_ G]]].
 eapply (leaf _ Double4ABI.abi_layout loc gap p c bank doubling_bytes nil st last after ret out);
   [exact P|exact (point_slots (fun _ _=>Unmapped) _ _ _ (fun _ _=>Logic.I) P)| |exact Double4.Object.native_sites|exact (Double4.Native.rows _ _ _ P)|
    exact Map|exact W|exact R|exact IP|reflexivity|exact G|reflexivity|exact (Double4.Native.readable_rows _ _ _ P)|reflexivity|reflexivity|
    exact (did_return X)|exact (byte_guarantee X)|exact Call].
 intros [|[|r]];[exact (proj1(proj2(proj2(proj2(proj2 P)))))|exact (proj1(proj2(proj2 P)))|reflexivity].
Qed.

Lemma add ap sc gap f a p c bank ret out : let s:=machine p in let loc:=add_loc sc ap s in
 well_formed s -> related s (carry p) bank c -> State.rip c=Bits.w64 ap ->
 MappedFetch.mapped (mem s) ap addition_bytes -> regs s 4%nat=sc+1288+gap ->
 regs s 2%nat=CachedAddABI.flag_word f -> regs s 1%nat=CachedAddABI.flag_word a ->
 CachedAddMemory.valid_placement a loc asize gap ->
 let st:=A.entry_from_bytes f a loc gap (regs s) (vectors s) (flag s) (mem s) in
 callee_returns CachedAdd.Program.add_cached_program (CachedAddABI.abi_layout a) loc st (mem s) ret out ->
 returned loc gap addition_bytes (CachedAdd.Audit.operand loc a) c ret out bank.
Proof.
 intros s loc W R IP Map SP F Af Place st Call.
 assert (E:A.concrete_entry f a loc asize gap (regs s)(vectors s)(mem s)).
 { constructor;try apply W;try assumption;try reflexivity;change(read_word(mem s)(sc+1288+gap)=read_word(mem s)(regs s 4%nat));now rewrite SP. }
 destruct (CachedAdd.Native.region_result Callees.asize f a _ _ _ _ (flag s) _ E)
   as [_ [last [after X]]].
 destruct (A.concrete_entry_representable _ _ _ _ _ _ _ (flag s) _ E) as [_ [_ [_ G]]].
 destruct Place as [P [Cache [Aligned _]]].
 eapply (leaf _ (CachedAddABI.abi_layout a) loc gap p c bank addition_bytes (CachedAdd.Audit.operand loc a) st last after ret out);
   [exact P|exact (CachedAdd.Native.slots _ _ _ _ P)| |exact CachedAdd.Object.native_sites|exact (CachedAdd.Native.rows _ _ _ _ P Cache)|
    exact Map|exact W|exact R|exact IP|reflexivity|exact G|reflexivity|exact (CachedAdd.Native.readable_rows _ _ _ _ P Cache)|reflexivity|reflexivity|
    exact (did_return X)|exact (byte_guarantee X)|exact Call].
 intros [|[|r]];[exact (proj1(proj2(proj2(proj2(proj2 P)))))|exact (proj1(proj2(proj2 P)))|exact Aligned].
Qed.

From Ed25519Simd.LadderStep Require Import Calls LinkedBytes.
From Ed25519Simd.LadderStep Require Audit.
From Machine.core.theory Require Policy.

Lemma invoke slide sc gap pt cache addr s ret out carry bank c pol :
 checked_call slide sc gap pt cache addr s ret out -> related s carry bank c ->
 State.rip c=Bits.w64 addr ->
 MappedFetch.mapped (mem s) (slide+double4_pc) doubling_bytes ->
 MappedFetch.mapped (mem s) (slide+cached_pc) addition_bytes ->
 (forall x,callee_writable sc s x -> State.writable pol x=true) ->
 exists n t,RegionAccess.G.run (Audit.permissions slide sc gap pt cache) pol n c=Some t /\ State.rip t=Bits.w64 ret /\ related out None bank t.
Proof.
 intros [D [W [SP [_ [Point [k [Addr Layout]]]]]]] R PC Md Ma Allow.
 set (p:=initial addr s carry).
 assert (Loan:forall loc base raw extra,origin loc point=regs s 7%nat -> origin loc scratch=sc ->
   code_base loc=slide+base -> In (base,raw) Audit.texts ->
   (forall a size,In (a,size) extra -> cache<=a /\ a+size<=cache+3520) ->
   returned loc gap raw extra c ret out bank ->
   exists n t,RegionAccess.G.run (Audit.permissions slide sc gap pt cache) pol n c=Some t /\
     State.rip t=Bits.w64 ret /\ related out None bank t).
 { intros loc base raw extra Pt Stack Code Member Cache (n & t & Run & End).
   exists n,t;split;[|exact End];eapply Access.run_weaken;[| | |exact Run].
   - intros x Perm;apply Allow;unfold PointCore.policy,RegionABI.buffers_policy in Perm;cbn [State.writable] in Perm.
     rewrite orb_true_iff,!RegionABI.between_spec in Perm;unfold entry_rsp in Perm;rewrite Pt,Stack,<-SP in Perm;exact Perm.
   - intros x Fetch;apply Access.within_spec in Fetch;rewrite Code in Fetch;exact (BlockAccess.image_member _ _ _ _ _ Member Fetch).
   - intros x Read;apply existsb_exists in Read as [[a width] [Region InRange]];apply Access.within_spec in InRange.
     cbn [read_regions app In] in Region;destruct Region as [Eq|[Eq|Other]].
     + injection Eq as <- <-;rewrite Pt,Point in InRange;eapply RegionAccess.byte_region;[now left|exact InRange].
     + injection Eq as <- <-;rewrite Stack in InRange;change (sc-16<=x<sc-16+(1312+gap)) in InRange;eapply RegionAccess.byte_region with (base:=sc-16) (size:=1344+gap);
         [now right;right;left|lia].
     + specialize (Cache _ _ Other);eapply RegionAccess.byte_region with (base:=cache) (size:=3520);[now right;left|lia]. }
 assert (Apart:slide+double4_pc<>slide+cached_pc) by (assert (double4_pc<>cached_pc) by (vm_compute;discriminate);lia).
 destruct k as [|f a d].
 - change (addr=slide+double4_pc) in Addr;rewrite Addr in D,PC.
   inversion D;subst;try solve [exfalso;apply Apart;congruence].
   eapply (Loan (double_loc sc (slide+double4_pc) s) double4_pc doubling_bytes nil);
     [reflexivity|reflexivity|reflexivity|now right;left|contradiction|].
   eapply (double _ _ _ p);eassumption.
 - destruct Layout as [Flags [P [Offset [Low High]]]].
   assert (F:regs s 2%nat=CachedAddABI.flag_word f /\ regs s 1%nat=CachedAddABI.flag_word a) by (destruct f,a;exact Flags).
   assert (At:addr=slide+cached_pc) by (destruct f,a;change (addr=slide+(cached_pc+0)) in Addr;lia).
   rewrite At in D,PC;inversion D;subst;try congruence.
   assert (full=f) by (apply flag_unique;intuition congruence).
   assert (affine=a) by (apply flag_unique;intuition congruence).
   subst full affine;destruct F as [F A].
   set (loc:=add_loc sc (slide+cached_pc) s).
   eapply (Loan loc cached_pc addition_bytes (CachedAdd.Audit.operand loc a));
     [reflexivity|reflexivity|reflexivity|now right;right;left| |].
   + intros b size [Eq|[]];injection Eq as <- <-;change (cache<=regs s 6%nat /\ regs s 6%nat+CachedAddABI.cache_length a<=cache+3520);lia.
   + eapply (add _ _ _ f a p);eassumption.
Qed.
