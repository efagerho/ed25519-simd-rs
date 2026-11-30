From Coq Require Import List ZArith.
From Machine Require Import sym.regions.Blocks sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.LocatedEvents
 sym.regions.MemoryTrace sym.regions.FlatMemory sym.regions.ByteExecution sym.regions.BlockWrites core.theory.WriteTrace.
Local Open Scope Z_scope.

Record result:=Result { final_state:Blocks.state; resumed:cursor }.
(* Block control tracks ZF and leaves CF unspecified. The next physical
   segment can consume a carry flag only after an instruction defines it. *)
(* This constructs a caller witness from a region certificate. The physical
   call rule checks the live entry RIP, code image and return state. *)
Definition summarize p l loc fuel st prior :=
 match LocatedEvents.run (code_base loc) fuel p l (fst st) with
 | None => None
 | Some (last,es) =>
   let row := LocatedEvents.collect p loc (snd st) es in
   let final := (last,fst row) in
   let flat := WriteTrace.replay (mem(machine prior)) (snd row) in
   Some (Result final (Cursor (pc_word loc (rip last)) (export_state loc final flat)
     None (log prior++snd row))) end.

Theorem checked p l loc fuel tracked region st final prior after :
 (exists c es,record_path fuel p l (fst st)=Some(c,es)) -> returns p l st final ->
 byte_execution p l loc tracked region st final (mem(machine prior)) after ->
 exists ws,summarize p l loc fuel st prior=Some(Result final
    (Cursor (caller_pc loc) (export_state loc final after) None (log prior++ws))) /\
 confined region ws /\ after=WriteTrace.replay (mem(machine prior)) ws.
Proof.
 intros [c [es Trace]] Ret Bytes.
 destruct(byte_execution_writes _ _ _ _ _ _ _ _ _ Bytes) as [n [events [Path [Mem Every]]]].
 rewrite (LocatedEvents.run_projection (code_base loc)) in Trace.
 destruct(LocatedEvents.run (code_base loc) fuel p l (fst st)) as [[ctrl found]|] eqn:Run;[|discriminate].
 pose proof(walk_unique _ _ _ _ _ _ Run Path) as Same;injection Same as Ctrl Ev;subst ctrl found.
 assert (Plain:record_path fuel p l (fst st)=Some(fst final,map snd events)).
 { rewrite (LocatedEvents.run_projection (code_base loc)),Run;reflexivity. }
 pose proof(proj1(record_path_sound _ _ _ _ _ _ Plain)) as PathData.
 pose proof(path_returns _ _ _ _ _ _ PathData (snd st)) as End.
 assert (F:(fst final,effects p (data_effects (map snd events)) (snd st))=final).
 { destruct st as [c0 data];exact (return_unique _ _ _ _ _ End Ret). }
 exists (LocatedEvents.stores p loc (snd st) events);split.
 - unfold summarize;rewrite Run,LocatedEvents.collected_data,F,(proj2 Ret).
   fold (LocatedEvents.stores p loc (snd st) events);now rewrite <-Mem.
 - split;[apply (Every events nil);symmetry;apply app_nil_r|exact Mem].
Qed.

(* The returned cursor exports the final region registers, lanes and bytes.
   A region routine does not publish a carry flag. *)
Lemma view p l loc fuel st prior r : summarize p l loc fuel st prior=Some r ->
 let q:=resumed r in let last:=final_state r in
 machine q=export_state loc last (mem(machine q)) /\ carry q=None /\
 ip q=pc_word loc (rip(fst last)).
Proof.
 unfold summarize.
 destruct (LocatedEvents.run _ _ _ _ _) as [[last es]|];[|discriminate].
 intros [= <-];repeat split;reflexivity.
Qed.

Lemma suffix p l loc fuel st prior r : summarize p l loc fuel st prior=Some r ->
 exists ws, log (resumed r)=log prior++ws.
Proof.
 unfold summarize.
 destruct (LocatedEvents.run _ _ _ _ _) as [[last es]|];[|discriminate].
 intros [= <-];eexists;reflexivity.
Qed.

(* Clients use checked, view and suffix. Conversion on two call boundaries
   must not speculate through a thousand-instruction symbolic trace. *)
Global Opaque summarize.
