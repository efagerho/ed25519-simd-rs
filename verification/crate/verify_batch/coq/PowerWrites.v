From Ed25519Simd.Decode Require PowAddress.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds
 sym.regions.RegionCursor sym.regions.KnownRegisters sym.regions.MemoryTrace sym.regions.FlatMemory sym.regions.ByteMemory core.theory.WriteTrace sym.regions.BlockWrites sym.regions.RegionResult.
From Machine Require sym.regions.LocatedEvents.
From Coqprime.Z Require Import ZCAux.
From Curve25519 Require Field Radix51.
From Ed25519Simd Require Wide51.
From Ed25519Simd.VerifyBatch Require PowerInputs PowerCall.
From Ed25519Simd.Pow2 Require Import Pow2ABI Pow2Memory Pow2Spec Pow2Bytes.
From Ed25519Simd.Pow2 Require Program FrameProof Object Audit ObjectBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage DecoderPower NativeWords.
Local Open Scope Z_scope.

Definition program:=Pow2.Program.pow2_program.
Definition initial pol bias e p:=let s:=machine p in
 entry_from_bytes (locations pol bias e) (regs s) (vectors s) (flag s) (mem s).
Definition execute pol bias e p:=RegionCursor.summarize program abi_layout (locations pol bias e) 1024 (initial pol bias e p) p.
Definition returned pol bias e p r:=let loc:=locations pol bias e in let st:=initial pol bias e p in
 let last:=final_state r in let q:=resumed r in let flat:=mem(machine q) in
 call_result program abi_layout st last (output_initialized program st last)
  (byte_result program loc st last (mem(machine p)) flat)
  (pow2_spec (buffer_words (mem(machine p)) (origin loc input_a))
             (buffer_words (mem(machine p)) (origin loc input_b))
             (buffer_words flat (origin loc Pow2ABI.output))) /\
 callee_returns program abi_layout loc st (mem(machine p)) (ip q) (machine q) /\
 ip q=return_pc bias /\ well_formed(machine q) /\ accounted e (Return.writable e) q.

Lemma search incoming : exists c es,record_path 1024 program abi_layout (initial_control incoming)=Some(c,es).
Proof.
 pose proof(Pow2.FrameProof.frame_checked incoming) as Enough;fold program in Enough.
 destruct(record_path _ _ _ _) as [[c trace]|];[eauto|discriminate].
Qed.
Local Opaque program.

From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Lemma entry_arguments pol bias e p : DecoderPower.entry pol bias e p -> well_formed(machine p) ->
 valid_placement (locations pol bias e) DecoderPower.size ->
 concrete_entry (locations pol bias e) DecoderPower.size (regs(machine p)) (vectors(machine p)) (mem(machine p)).
Proof.
 intros [_ [_ [SP [Out [A [B [Link _]]]]]]] W Place.
 constructor;[exact Place|apply W|apply W|apply W| |exact Out|exact A|exact B|].
 - change (regs(machine p) 4%nat=KeySquare.link_slot pol e-1928+1928);lia.
 - change (read_word (mem(machine p)) (KeySquare.link_slot pol e-1928+1928)=return_pc bias).
   replace (KeySquare.link_slot pol e-1928+1928) with (KeySquare.link_slot pol e) by ring;exact Link.
Qed.

Theorem from_entry pol bias e p : LoadedImage.environment pol bias e -> DecoderPower.entry pol bias e p ->
 well_formed(machine p) -> valid_placement (locations pol bias e) DecoderPower.size ->
 exists r,execute pol bias e p=Some r /\ returned pol bias e p r.
Proof.
 intros Site Entered W Place;pose proof Entered as [At [Paid [SP [Out [A [B [Link Signs]]]]]]];pose proof Site as [P I].
 set (loc:=locations pol bias e) in *;set (s:=machine p) in *;set (st:=initial pol bias e p).
 pose proof (entry_arguments pol bias e p Entered W Place) as Args;fold loc s in Args.
 destruct(Pow2.Native.region_result DecoderPower.size loc (regs s) (vectors s) (flag s) (mem s) Args) as [final [after Cert]].
 fold st in Cert.
 pose proof (byte_guarantee Cert) as Bytes.
 assert (Known:known_registers (fst st)).
 { intros r;change (Blocks.gpr (fst (entry_from_bytes loc (regs s) (vectors s) (flag s) (mem s))) r<>Unknown).
   pose proof(proj2(proj2(proj2(concrete_entry_representable _ _ _ _ (flag s) _ Args))) r) as Word.
   intro U;rewrite U in Word;discriminate. }
 destruct(lift_return _ _ _ _ _ _ _ _ _ Known (did_return Cert) Bytes) as [Call [WF Keep]].
 destruct(RegionCursor.checked program abi_layout loc 1024 _ _ st final p after (search _) (did_return Cert) Bytes)
   as [ws [Run [Inside Mem]]].
 assert (Bound:confined (Return.writable e) ws).
 { apply Forall_impl with (P:=permits (writable_byte loc));[|exact Inside].
   intros w R x X;specialize(R x X);left;unfold span.
   change (KeySquare.link_slot pol e+8<=x<KeySquare.link_slot pol e+8+640 \/ KeySquare.link_slot pol e-1928+1928-1936<=x<KeySquare.link_slot pol e-1928+1928-8) in R.
   pose proof(KeySquare.depth pol e);lia. }
 unfold execute;fold loc st;rewrite Run;eexists;split;[reflexivity|].
 unfold returned;fold loc st s;cbn [final_state resumed ip log machine export_state mem].
 split;[exact Cert|split;[exact Call|split;[reflexivity|split;[exact WF|]]]].
 split;[apply Forall_app;exact (conj (proj1 Paid) Bound)|].
 intro x;change (after x=WriteTrace.replay (mem e) (log p++ws) x);rewrite Mem,WriteTrace.replay_app;apply replay_equal, Paid.
Qed.

(* The input to each exponentiation comes from that lane's original 32
   descriptor bytes, including the noncanonical encodings accepted by ZIP-215. *)
Definition stored_powers pol e flat:=let out:=buffer_words flat (KeySquare.link_slot pol e+8) in
 forall (sig:bool) j,(j<8)%nat ->
 let first:=if sig then 5%nat else 0%nat in
 (forall i,(i<5)%nat -> 0<=Wide51.cell out (first+i)%nat j<=public_bound i) /\
 Wide51.field_at out first j mod Field.prime=
  ((Decompression.integer_uv (BatchDecode.original_encoding sig e j mod 2^255))^exponent) mod Field.prime.

Definition powers pol e q:=stored_powers pol e (mem(machine q)).

Lemma pow_residue a b k : 0<=k -> Field.represents a b -> a^k mod Field.prime=b^k mod Field.prime.
Proof.
 intros K V;apply Field.represents_mod in V.
 rewrite (Zpower_mod a k Field.prime), (Zpower_mod b k Field.prime) by (unfold Field.prime;lia).
 now rewrite V.
Qed.

Lemma computed pol bias e t r : DecoderPower.post pol bias e t -> PowerInputs.inputs e t ->
 returned pol bias e (exponent_entry t) r -> powers pol e (resumed r).
Proof.
 intros D Inputs [Cert _];pose proof(PowerInputs.certified _ _ _ _ D Inputs) as Values.
 pose proof(computed_output Cert) as Result.
 set (s:=machine(exponent_entry t)) in *;set (out:=buffer_words (mem(machine(resumed r))) (KeySquare.link_slot pol e+8)).
 change (pow2_spec (buffer_words (mem s) (Return.scratch e+1984)) (buffer_words (mem s) (Return.scratch e+3264)) out) in Result.
 replace (Return.scratch e+1984) with (BatchDecode.point e false+960) in Result by (unfold BatchDecode.point,BatchDecode.point_offset;ring).
 replace (Return.scratch e+3264) with (BatchDecode.point e true+960) in Result by (unfold BatchDecode.point,BatchDecode.point_offset;ring).
 change (pow2_spec (PowerInputs.argument e s false) (PowerInputs.argument e s true) out) in Result.
 assert (Bounds:forall i j,(i<5)%nat -> (j<8)%nat ->
  0<=Wide51.cell (PowerInputs.argument e s false) i j<Radix51.split /\
  0<=Wide51.cell (PowerInputs.argument e s true) i j<Radix51.split).
 { intros i j I J;split;[apply (proj1(Values false j J))|apply (proj1(Values true j J))];exact I. }
 unfold powers,stored_powers;fold out;intros sig j J;destruct(Result Bounds sig j J) as [B R];split;[exact B|].
 rewrite R;apply pow_residue;[vm_compute;discriminate || reflexivity|].
 destruct sig;apply (proj2(Values _ j J)).
Qed.

Record checkpoints:=Checkpoints { before_power:DecoderPower.trace; after_power:result }.
Definition return_masks r:=SetupTail.masks (PairedSetup.signature_r (DecoderPower.setup_points (before_power r))).
Definition observe pol bias e p bank:=
 bind (DecoderPower.observe bias p bank) (fun args=>option_map (Checkpoints args) (execute pol bias e (exponent_entry args))).
Definition post pol bias e r:=DecoderPower.post pol bias e (before_power r) /\
 returned pol bias e (exponent_entry(before_power r)) (after_power r) /\ powers pol e (resumed(after_power r)).
Theorem from_decoder pol bias e p bank : LoadedImage.environment pol bias e ->
 (bias+DecoderFrame.origin) mod 64=0 -> BatchDecode.entry pol bias e p -> well_formed(machine p) ->
 exists r,observe pol bias e p bank=Some r /\ post pol bias e r.
Proof.
 intros Site Al Entry W;pose proof Site as [P I];destruct(DecoderPower.from_decoder _ _ _ _ bank Site Al Entry) as [args [To Args]].
 destruct(from_entry _ _ _ _ Site (proj1(proj2 Args)) (pow2_entry_words _ _ _ _ W To) (proj2(proj2 Args))) as [r [R Done]].
 exists (Checkpoints args r);split;[unfold observe;rewrite To;cbn [bind];now rewrite R|split;[exact Args|split;[exact Done|]]].
 eapply computed;[exact Args|exact (PowerInputs.from_decoder _ _ _ _ _ _ Site Al Entry W To)|exact Done].
Qed.
End Iteration.
