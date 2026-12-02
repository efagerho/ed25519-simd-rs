From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.WordBounds sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.MemoryGeometry sym.regions.RegionResult.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.Sha512Challenge Require ObjectBytes.
From Ed25519Simd.Zip215 Require DecodedBytes ScatterBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Image Tables Scatter Return LoadedImage.
From Ed25519 Require Optimized.
From Machine.core Require Bits State Step Access.
From Ed25519Simd.VerifyBatch Require EmptyCore ScalarReject Screened.
From Machine.core.theory Require Policy BlockWalk SysV.
Local Open Scope Z_scope.

Definition destination pol t := match t with
 | Prepare => match pol with Zip215=>PrepareChunk.CommonBytes.address end
 | Hash => Sha512Challenge.ObjectBytes.address
 | Score => match pol with Zip215=>Zip215.DecodedBytes.address end
 | Scatter => Zip215.ScatterBytes.address end.

(* The arguments are the actual SysV entry registers. For nonempty batches
   the caller supplies immutable input slices and tables, writable output and
   scratch, the image load alignment and the message length bound. *)
Definition separate_input e a n := fits64 a n /\ forall x, a<=x<a+n -> ~writable e x.
Definition borrowed e :=
 let row:=descriptor (State.byte e) (State.reg e State.RDI) in
 separate_input e (State.reg e State.RDI) (40*Z.of_nat(count e)) /\
 forall i,(i<count e)%nat -> separate_input e (row i 0) 32 /\
   separate_input e (row i 8) 64 /\ separate_input e (row i 16) (row i 24).
(* The SHA length comes from the original descriptor. The assembly zeroes
   the lengths of ineligible lanes before calling SHA. *)
Definition message_lengths pol e := forall i,(i<count e)%nat ->
 Optimized.eligible_input pol (read_input (State.byte e) (State.reg e State.RDI) i) ->
 descriptor (State.byte e) (State.reg e State.RDI) i 24 < 2^63.

Record hash_layout pol bias e : Prop := {
 load_alignment : bias mod 64=0;
 sha_lengths : message_lengths pol e
}.
Record caller_conditions pol bias pc (text:list Z) e := {
 entry_range : fits64 (bias+pc) (Z.of_nat (length text));
 entry_text : State.bytes_at (State.byte e) (bias+pc) text;
 caller_sp : word64 (sp e+8);
 live_inputs : (0<count e)%nat -> Return.placement e /\ borrowed e /\
     separate_input e (bias+pc) (Z.of_nat(length text)) /\ Tables.mapped e bias /\
     indices e /\ hash_layout pol bias e;
 callee_image : (0<count e)%nat -> LoadedImage.loaded pol bias (State.byte e) (Return.writable e)
}.

Lemma batch_inputs pol bias pc text e (A:caller_conditions pol bias pc text e) (Live:(0<count e)%nat) :
 Return.placement e /\ borrowed e /\ separate_input e (bias+pc) (Z.of_nat(length text)) /\
 Tables.mapped e bias /\ indices e /\ hash_layout pol bias e.
Proof. exact (live_inputs _ _ _ _ _ A Live). Qed.

(* The four-instruction empty path grants fetch permission to the entry
   symbol, read permission to the return slot, and no store permission. *)
Definition empty_execution origin text entry :=
 let stack:=State.reg entry State.RSP in
 exists out, Access.run (EmptyCore.access origin text stack) EmptyCore.no_stores 4 entry=Some out /\
 State.rip out=State.load 8 entry stack /\ State.reg out State.RSP=stack+8 /\ State.reg out State.RAX=1 /\
 (forall g,In g SysV.callee_saved -> State.reg out g=State.reg entry g) /\
 forall x,State.byte out x=State.byte entry x.

(* The inner cofactored kernel contract. The verdict refers directly to the input bytes,
   the Rust output index and the machine state reached from the entry RIP. *)
Definition batch_return pol entry final :=
 State.rip final=State.load 8 entry (State.reg entry State.RSP) /\
 State.reg final State.RSP=State.reg entry State.RSP+8 /\ State.reg final State.RAX=1 /\
 (forall g,In g SysV.callee_saved -> State.reg final g=State.reg entry g) /\
 (forall x,~writable entry x -> State.byte final x=State.byte entry x) /\
 (count entry=0%nat -> forall x,State.byte final x=State.byte entry x) /\
 forall i,(i<count entry)%nat -> exists v:bool,
 State.byte final (output entry+Z.of_nat(position entry i))=Z.b2z v /\
 (v=true <-> signature_accepts pol (read_input (State.byte entry) (State.reg entry State.RDI) i)).

Definition batch_execution pol pc text (request:Z->State.state->Access.permissions->Prop) :=
 forall bias entry, State.rip entry=Bits.w64(bias+pc) ->
   caller_conditions pol bias pc text entry ->
   exists n final,Step.run (Return.store_policy entry) n entry=Some final /\
     (count entry=0%nat -> n=4%nat /\
       Access.run (EmptyCore.access (bias+pc) text (State.reg entry State.RSP)) EmptyCore.no_stores n entry=Some final) /\
     (forall perm,request bias entry perm ->
       Access.run perm (Return.store_policy entry) n entry=Some final) /\
     batch_return pol entry final.

Record batch_contract pol pc text : Prop := {
 linked : matches pc (destination pol) text;
 static_tables : Tables.verified;
 verify : batch_execution pol pc text (fun bias=>Screened.requests pol bias pc text)
}.
