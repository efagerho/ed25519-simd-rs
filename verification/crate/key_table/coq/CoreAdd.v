(* Resume the builder from the actual cached-add RET, including its
   volatile registers, written bytes and all eight physical opmasks. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.RegionCursor
 sym.regions.KnownRegisters sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Import Basics Images.
From Machine.core.theory Require Access.
From Machine Require Import sym.cursors.Correspond sym.regions.RegionABI sym.cursors.Related.
From Machine Require sym.cursors.CursorProgram sym.regions.RegionRun sym.regions.Buffers sym.regions.Operations.
From Ed25519Simd Require Import PointFrame PointCore.
From Ed25519Simd.CachedAdd Require Import CachedAddABI CachedAddMemory CachedAddBytes.
From Ed25519Simd.CachedAdd Require Native Object ObjectBytes.
From Ed25519Simd.KeyTable Require TableAddLayout TableAdd TableAddCall.
From Ed25519Simd.KeyTable Require Import CallLayout.
Import ListNotations. Local Open Scope Z_scope.

Definition permissions bias e:=let loc:=TableAddLayout.layout bias e in
 PointCore.permissions loc TableAddLayout.pad CachedAdd.ObjectBytes.symbol_bytes
   (CachedAdd.Audit.operand loc true).

Lemma run root bias e pol a p q bank : CallLayout.environment root bias e ->
 (forall x,CallLayout.writable e x -> State.writable pol x=true) ->
 TableAddCall.entry root bias e a p -> TableAdd.execute bias e p=Some q ->
 CursorProgram.checked_fragment root (CallLayout.writable e) pol (permissions bias e) p bank q bank.
Proof.
 intros Site Allow E Run.
 destruct (TableAdd.checked_call _ _ _ _ _ Site E) as [r [Call [Returns [Frame Post]]]].
 unfold TableAdd.execute in Run;rewrite Call in Run;injection Run as <-.
 constructor;[eapply RegionCursor.suffix;exact Call|].
 intros s [IP [WF [Paid R]]] Safe.
 set (loc:=TableAddLayout.layout bias e) in *;set (gap:=TableAddLayout.pad) in *.
 set (initial:=TableAdd.initial bias e p) in *;set (raw:=CachedAdd.ObjectBytes.symbol_bytes).
 pose proof (TableAddCall.arguments _ _ _ _ _ E) as Args.
 pose proof (proj2(proj2(proj2(concrete_entry_representable true true _ _ _ _ _ (flag(machine p)) _ Args)))) as G.
 change (forall reg, resolve_scalar loc (Blocks.gpr(fst initial) reg)=Some(LinkedCalls.regs(machine p) reg)) in G.
 assert (M:Operations.matches loc (fst initial) (snd initial) (mem(machine p)) s)
   by (apply (RegionABI.import_cursor loc initial p bank s WF R G);reflexivity).
 assert (Known:known_registers(fst initial)).
 { intros reg Unknown;specialize (G reg);rewrite Unknown in G;discriminate. }
 pose proof (TableAddLayout.valid _ _ _ Site) as [Point [Cache [Aligned _]]];fold loc gap in Point,Cache,Aligned.
 destruct Site as [P I];pose proof (CallLayout.mapped_now _ _ _ I _ _ _ Paid TableAddLayout.image) as [Map _].
 assert (Im:Images.images_ok (code_base loc) [(0,raw)] s).
 { apply Images.one_image.
   - exact (rd_image WF R Map).
   - exact (proj1 (CallLayout.symbols _ _ _ I _ _ TableAddLayout.image)). }
 assert (PC:State.rip s=Bits.w64(pc_word loc (Blocks.rip(fst initial)))).
 { rewrite IP,(TableAddCall.address _ _ _ _ _ E).
   change (Bits.w64(bias+TableAddLayout.origin)=Bits.w64(bias+TableAddLayout.origin+0));now rewrite Z.add_0_r. }
 assert (Al:forall off c op,In(off,op)(RegionRun.sites TableAdd.program) -> Operations.alignment loc c op).
 { intros off c op _;destruct op;try exact Logic.I.
   intros [|[|reg]] d _;pose proof (CallLayout.depth _ P) as [_ [_ D]].
   - change ((CallLayout.stage e-1344) mod 64=0);rewrite Zminus_mod,D;reflexivity.
   - exact (point_alignment _ P).
   - exact D. }
 assert (Slots:forall a,return_ok (abi_layout true) a=true -> Bits.w64(address_of loc a)=address_of loc a).
 { apply (point_slots _ loc TableAddLayout.size gap);[intros reg idx;destruct (_ && _)%bool;exact Logic.I|exact Point]. }
 set (local:=PointCore.policy loc gap).
 pose proof (RegionRun.byte_run_with_access TableAdd.program (abi_layout true) loc local (mapped true gap) raw
   CachedAdd.Object.native_sites (readonly_point _ _ _ Point) (CachedAdd.Native.rows _ _ _ _ Point Cache)
   (fun a H=>H) Slots Al initial (final_state r) (mem(machine p)) (mem(machine(resumed r))) s _
   Returns Frame (buffers_allow _ _ _ _) Im PC M) as Body.
 destruct (RegionABI.resume _ _ _ _ _ _ _ _ _ _ Call Returns Known R Body) as [n [t [Steps [At End]]]].
 exists n,t;split;[|exact (conj At (conj (TableAdd.words _ _ _ _ _ Post) (conj (TableAdd.writes _ _ _ _ _ Post) End)))].
 assert (Checked:Machine.core.Access.run (permissions bias e) local n s=Some t).
 { apply (RegionAccess.checked Steps),PointCore.permitted_reads;[exact Point|reflexivity|].
   exact (CachedAdd.Native.readable_rows loc true gap _ Point Cache). }
 eapply (Access.run_weaken (permissions bias e) (permissions bias e) local pol n);[|auto|auto|exact Checked].
 intros x OK;apply Allow,(CallLayout.permits _ P).
 change (between (CallLayout.point_ptr e) (CallLayout.point_ptr e+1280) x ||
   between (CallLayout.stage e-1344-16) (entry_rsp loc gap) x=true) in OK.
 rewrite Bool.orb_true_iff,!between_spec in OK;unfold loc,gap in OK;rewrite TableAddLayout.entry_sp in OK.
 pose proof (CallLayout.depth _ P);unfold CallLayout.private,CallLayout.footprint,CallLayout.span;destruct OK as [A|B];[right;left;exact A|left;lia].
Qed.
