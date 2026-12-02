From Coq Require Import List Bool ZArith Lia.
From Machine Require Import sym.regions.Blocks sym.regions.ExecutionProperties sym.regions.WordBounds
 sym.regions.MemoryTrace sym.regions.VectorBuffer sym.regions.ByteMemory sym.regions.ByteExecution sym.regions.FlatMemory sym.regions.RegionResult.
From Ed25519Simd Require Import Wide51 PointFrame.
From Curve25519 Require Import Radix51.
From Ed25519Simd.CachedAdd Require CachedAddABI CachedAddBytes CachedAddSpec.
From Ed25519Simd.Double4 Require Double4Bytes.
From Ed25519Simd.Point Require Import DoublePath AddPath Frame Arithmetic.
Import ListNotations. Local Open Scope Z_scope.

Definition buffers_spec k w t out := match k with
 | Doubling b=>double_spec b w out | Addition m=>add_spec m w t out end.
Definition destination k := match k with Doubling b=>if b then DoubleBytes.private_pc else DoubleBytes.public_pc
 | Addition PrivateAffine=>AddBytes.private_pc | Addition _=>AddBytes.public_pc end.
Definition base_pc k := match k with Doubling _=>DoubleBytes.private_pc | Addition _=>AddBytes.private_pc end.
(* The region entry state built from register, vector, flag and byte values. *)
Definition from_values k loc pad (regs:nat->Z) vectors flag before : state :=
 (entry k (Control Caller (fun r=>Int(regs r)) flag (fun _=>None)) pad (regs 5%nat),
  data_from_bytes loc vectors before).
Definition arguments k loc pad (regs:nat->Z) := regs 4%nat=entry_rsp loc pad /\ regs 7%nat=origin loc point /\
  match k with Doubling _=>True | Addition m=>regs 6%nat=origin loc CachedAddABI.cached /\
    match m with Public f a=>regs 2%nat=CachedAddABI.flag_word f /\ regs 1%nat=CachedAddABI.flag_word a
               | PrivateAffine=>True end end.
Lemma entry_registers k loc pad regs vectors flag before : arguments k loc pad regs ->
 forall r,resolve_scalar loc (gpr(fst(from_values k loc pad regs vectors flag before))r)=Some(regs r).
Proof.
 intros [SP [PT Args]] r. destruct k as [b|[f a|]];cbn in Args;
 [|destruct Args as [CA [F A]]|destruct Args as [CA _]];
 destruct r as [|[|[|[|[|[|[|[|r]]]]]]]];
 cbn [from_values fst entry double_entry enter add_entry Double4ABI.initial_control CachedAddABI.initial_control
 gpr Instructions.put Nat.eqb resolve_scalar address_of snd];
 rewrite ?Z.add_0_r,?SP,?PT,?CA,?F,?A;try reflexivity;unfold entry_rsp,address_of;cbn [fst snd];f_equal;lia.
Qed.
Lemma entry_state k loc pad regs vectors flag before :
 (forall r,word64(regs r)) -> (forall j r,(j<8)%nat -> word64(vectors j r)) -> byte_memory before ->
 placement_ok k loc pad -> arguments k loc pad regs -> read_word before (regs 4%nat)=caller_pc loc ->
 let i:=from_values k loc pad regs vectors flag before in
 state_words i /\ agrees loc(tracked k pad)(snd i)(return_memory(fst i)) before.
Proof.
 intros W V B Place Args Ret i. split.
 - split;[|apply data_from_bytes_words;assumption]. intro r.
   pose proof(entry_registers _ _ _ _ vectors flag before Args r) as E.
   destruct(gpr(fst i)r)as[n|p|]eqn:G;try exact I.
   change (resolve_scalar loc (gpr(fst i)r)=Some(regs r)) in E;rewrite G in E;injection E as ->;apply W.
 - apply data_from_bytes_agrees;[exact B|]. intros a t M.
   assert (S:return_memory(fst i)a=(if ptr_eq a(caller_slot pad) then Some Caller else None))
     by (destruct k as [[]|[f aff|]];reflexivity).
   rewrite S.
   destruct(ptr_eq a(caller_slot pad))eqn:E;try discriminate;intros[= <-].
   apply ptr_eq_true in E;subst a. pose proof(place_point _ _ _ Place) as P.
   destruct P as (_&_&_&_&_&Bound&_);split;[exact Bound|].
   rewrite (proj1 Args) in Ret. change (read_word before (origin loc scratch+(1288+pad))=caller_pc loc).
   unfold entry_rsp in Ret;now rewrite Z.add_assoc.
Qed.

Lemma math_ext k w t o w' t' o' :
 agrees_words 160 w' w -> agrees_words 160 t' t -> agrees_words 160 o' o ->
 buffers_spec k w t o ->buffers_spec k w' t' o'.
Proof.
 intros W T O;destruct k as [b|m];[apply double_spec_ext;assumption|].
 apply addition_spec_ext;auto;intros i I;apply T;destruct (affine m);lia.
Qed.

(* The routine's region result from any register, vector, flag and byte
   values with word-sized registers and lanes and byte-sized memory. *)
Definition concrete_contract k := forall loc pad regs vectors flag before,
 placement_ok k loc pad -> (forall r,word64(regs r)) -> (forall j r,(j<8)%nat -> word64(vectors j r)) ->
 byte_memory before -> arguments k loc pad regs -> read_word before (regs 4%nat)=caller_pc loc ->
 let i:=from_values k loc pad regs vectors flag before in
 rip(fst i)=At (destination k-base_pc k) /\
 (forall r,resolve_scalar loc(gpr(fst i)r)=Some(regs r)) /\
 exists final after es, record_path (fuel k) (body k)(layout_for k)(fst i)=Some(fst final,es) /\
 call_result (body k)(layout_for k)i final (footprint k loc es)
  (byte_execution (body k)(layout_for k)loc (tracked k pad)(writable_byte loc pad)i final before after)
  (buffers_spec k (buffer_words before(origin loc point)) (buffer_words before(origin loc CachedAddABI.cached))
                  (buffer_words after(origin loc point))).
Theorem concrete_correct k : concrete_contract k.
Proof.
 intros loc pad regs vectors flag before Place W V B Args Ret i. split.
 { destruct k as [[]|[f a|]];cbn [destination base_pc];try reflexivity;rewrite Z.sub_diag;reflexivity. }
 split;[apply entry_registers,Args|]. destruct(entry_state k loc pad regs vectors flag before W V B Place Args Ret)as[State Agree].
 destruct(point_frame k _ pad (regs 5%nat) (snd i) loc before Place (W _) State B Agree)
   as[last[es[R Result]]].
 destruct Result as [Returns SP Saved Access Bytes _]. exists (last,effects (body k) (events k) (snd i)), (replay (body k) loc es (snd i) before), es;split;[exact R|].
 constructor;[exact Returns|exact SP|exact Saved|exact Access|exact Bytes|].
 eapply math_ext with (w:=words_at(memory(snd i))point) (t:=words_at(memory(snd i))CachedAddABI.cached)
   (o:=output (body k) (events k) (snd i)).
 - intros n N;symmetry;apply decoded_buffer.
 - intros n N;symmetry;apply decoded_buffer.
 - intros n N;destruct k as [b|m];eapply (PointFrame.point_output_bytes _ loc pad);
     [apply (proj1(proj2(proj2 Bytes)))|exact N|apply (proj1(proj2(proj2 Bytes)))|exact N].
 - destruct k;[apply doubling_correct|apply addition_correct];apply State.
Qed.
