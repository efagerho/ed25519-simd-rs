(* Rust's disjoint borrowed allocations and the linked image survive descriptor
   screening. Reconstruct the cofactored callee's ABI from those entry facts. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import State Bits.
From Machine.core.theory Require Import Basics Images Program.
From Machine Require sym.cursors.StateView.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.ByteMemory sym.regions.MemoryGeometry.
From Ed25519Simd.VerifyBatch Require Import Policy Scatter Return Audit.
From Ed25519Simd.VerifyBatch Require AdmissionCall AdmissionLoop AdmissionHandoff AdmissionInputs
 LoadedImage Tables ZipBytes StrictBytes BaseTable IdentityTable.
Import ListNotations. Local Open Scope Z_scope.
Module L:=AdmissionLoop.
Module H:=AdmissionHandoff.

Definition protected s x:=State.writable (H.policy s) x=false.
Definition kernel_text bias x:=bias+ZipBytes.address<=x<bias+ZipBytes.address+Z.of_nat(length ZipBytes.symbol_bytes).

(* All premises concern the memory and arguments before the first instruction. *)
Record live_layout (bias:Z) s:Prop:=Layout {
 loop_layout:L.layout bias s;
 wrapper_readonly:Images.readonly bias AdmissionCall.images (H.policy s);
 payload_disjoint:forall i,(i<count (StateView.cpu s))%nat -> forall x,
   AdmissionInputs.borrowed s i x -> protected s x;
 image_disjoint:forall x,LoadedImage.readonly Zip215 bias x \/ kernel_text bias x -> protected s x;
 return_disjoint:forall x,L.top s<=x<L.top s+8 -> protected s x;
 sentinel_readable:separate_input (StateView.cpu s) (L.sentinel bias) 64;
 slice_lengths:forall i,(i<count (StateView.cpu s))%nat -> L.word_at s s i 24<2^63
}.

Section Handoff.
Variables (bias:Z) (s t:state).
Let e:=StateView.cpu s. Let u:=StateView.cpu t.
Hypothesis LR:live_layout bias s.
Hypothesis K:forall g,g<>RAX -> g<>R10 -> g<>R11 -> reg t g=reg s g.
Hypothesis Words:L.descriptor_words bias s (Z.to_nat(L.total s)) t.
Hypothesis Mem:forall x,protected s x -> byte t x=byte s x.
Local Lemma args : regs u 7%nat=regs e 7%nat /\ regs u 2%nat=regs e 2%nat /\
 regs u 1%nat=regs e 1%nat /\ regs u 4%nat=regs e 4%nat /\
 regs u 6%nat=regs e 6%nat /\ regs u 8%nat=regs e 8%nat /\ regs u 9%nat=regs e 9%nat.
Proof. repeat split;apply K;discriminate. Qed.
Local Ltac same_args:=destruct args as (A7&A2&A1&A4&A6&A8&A9);
 unfold Return.writable,Return.scratch,Return.output,Return.sp,count,Tables.mapped in *;
 rewrite ?A7,?A2,?A1,?A4,?A6,?A8,?A9 in *.
Lemma stores : store_policy u=store_policy e.
Proof. unfold store_policy;same_args;reflexivity. Qed.
Lemma row i f : (i<count e)%nat -> In f L.fields ->
 descriptor (mem u) (regs u 7%nat) i f=
 if (f=?8) && negb (L.accepted s i) then L.sentinel bias else descriptor (mem e) (regs e 7%nat) i f.
Proof. intros N F;rewrite (proj1 args);exact (AdmissionInputs.field bias s t Words i f N F). Qed.
Lemma position_same i:(i<count e)%nat -> position u i=position e i.
Proof. intro N;unfold position,output_index;rewrite row by (auto;simpl;tauto);reflexivity. Qed.
Local Lemma writable_same x:Return.writable u x <-> Return.writable e x.
Proof. same_args;reflexivity. Qed.
Local Lemma sep a n:separate_input e a n -> separate_input u a n.
Proof. intros [Fit W];split;[exact Fit|];intros x X Bad;apply (W x X),writable_same,Bad. Qed.
Local Lemma tables : Tables.mapped e bias -> Tables.mapped u bias.
Proof.
 destruct args as (_&_&_&_&_&R8&R9);intros [B D];split;
   unfold Tables.mapped_table in *;[rewrite R9;destruct B as [At W]|rewrite R8;destruct D as [At W]];
   split;try assumption;intros d Range i Bound;rewrite <- (W d Range i Bound).
 all:apply Basics.read_le_ext;intros j J;apply Mem,(image_disjoint _ _ LR);left;right.
 - exists BaseTable.address,(273*120);split;[now left|].
   unfold LoadedImage.extent;rewrite At;change (-136<=d<=136) in Range;change (i<15)%nat in Bound;lia.
 - exists IdentityTable.address,(17*160);split;[right;now left|].
   unfold LoadedImage.extent;rewrite At;change (-8<=d<=8) in Range;change (i<20)%nat in Bound;lia.
Qed.
Theorem conditions:
 caller_conditions Zip215 bias ZipBytes.address ZipBytes.symbol_bytes e ->
 caller_conditions Zip215 bias ZipBytes.address ZipBytes.symbol_bytes u.
Proof.
 intros C;assert (N:count u=count e) by (same_args;reflexivity).
 constructor.
 - exact (entry_range _ _ _ _ _ C).
 - intros j J;change (mem u) with (byte t);rewrite Mem;[apply (entry_text _ _ _ _ _ C),J|].
   apply (image_disjoint _ _ LR);right;unfold kernel_text;lia.
 - same_args;apply (caller_sp _ _ _ _ _ C).
 - intros Live;rewrite N in Live.
   destruct (live_inputs _ _ _ _ _ C Live) as (Layout & [Array Rows] & Text & Tbl & [I1 I2] & [Align Len]).
   split;[destruct Layout;constructor;same_args;assumption|].
   split.
   + split;[rewrite N,(proj1 args);apply sep,Array|].
     intros i I;rewrite N in I;destruct (Rows i I) as (Key&Sig&Msg).
     rewrite (row i 0),(row i 8),(row i 16),(row i 24) by (auto;simpl;tauto).
     cbn [Z.eqb andb];split;[apply sep,Key|];split;[|apply sep,Msg].
     destruct (L.accepted s i);[apply sep,Sig|apply sep,(sentinel_readable _ _ LR)].
   + split;[apply sep,Text|];split;[apply tables,Tbl|]. split.
     * split;rewrite N;intros;rewrite ?position_same in * by assumption;auto.
     * constructor;[exact Align|]. intros i I _;rewrite N in I;rewrite row by (auto;simpl;tauto).
       apply (slice_lengths _ _ LR i I).
 - intros Live;rewrite N in Live;destruct (callee_image _ _ _ _ _ C Live) as [Sy Fit Ro].
   constructor;[|exact Fit|intros x X W;apply (Ro x X),writable_same,W].
   intros a bs In;destruct (Sy _ _ In) as [Range Map];split;[exact Range|].
   intros i I;change (mem u) with (byte t);rewrite Mem;[apply Map,I|].
   apply (image_disjoint _ _ LR);left;left;exists a,bs;split;[exact In|unfold LoadedImage.extent;lia].
Qed.
End Handoff.
