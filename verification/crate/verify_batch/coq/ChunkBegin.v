(* The entry of a nonempty batch on the core machine: fifteen instructions
   from the Rust call to Choose with data reads disabled. The five pushed
   registers are the caller's spills and R8, R9 are kept in the frame. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions ByteRanges.
From Machine Require sym.assembly.Instructions sym.regions.MemoryGeometry.
From Ed25519Simd.VerifyBatch Require Import Policy.
From Ed25519Simd.VerifyBatch Require Return Rows Image CallerSpills PrologueNative.
Local Open Scope Z_scope.
Local Notation writable:=Return.writable.
Local Notation store_policy:=Return.store_policy.
Local Notation sp:=Return.sp.

Definition permissions:=BlockAccess.text_only.

Lemma spill_bytes rs m top xs : ByteRanges.byte_memory m -> ByteRanges.byte_memory (Return.spill rs m top xs).
Proof.
 revert m top;induction xs as [|r xs IH];intros m top B;[exact B|];cbn [Return.spill];apply IH.
 intro x;unfold State.write_mem;destruct (_ && _);[unfold Bits.byte_of;apply Z.mod_pos_bound;lia|apply B].
Qed.

(* Five words that hold the caller's registers in push order are its spills. *)
Lemma saved_from_loads e t :
 (forall i r,nth_error Image.saved i=Some r -> load 8 t (sp e-8*(1+Z.of_nat i))=reg e (Instructions.gpr_nat r)) -> CallerSpills.saved e (byte t).
Proof.
 intros L x X.
 assert (I:exists i,(i<5)%nat /\ sp e-8*(1+Z.of_nat i)<=x<sp e-8*Z.of_nat i).
 { destruct (Z_lt_dec x (sp e-32));[exists 4%nat|destruct (Z_lt_dec x (sp e-24));[exists 3%nat|
   destruct (Z_lt_dec x (sp e-16));[exists 2%nat|destruct (Z_lt_dec x (sp e-8));[exists 1%nat|exists 0%nat]]]];cbn;lia. }
 destruct I as (i & Ii & Xi).
 destruct (nth_error Image.saved i) as [r|] eqn:N;[|apply nth_error_None in N;cbn in N;lia].
 replace x with (sp e-8*(1+Z.of_nat i)+(x-(sp e-8*(1+Z.of_nat i)))) by ring.
 rewrite <-byte_of_load8 by lia;rewrite (L i r N).
 rewrite <-(Return.saved_word e i r N).
 unfold Return.saved_memory;apply ByteRanges.read_word_byte;[apply spill_bytes,Return.byte_bound|lia].
Qed.

Section Entry.
Variables (o:Z) (text:list Z) (e:state).
Hypotheses (code:PrologueNative.bound text) (fit:MemoryGeometry.fits64 o (Z.of_nat(length text)))
 (text_at:State.bytes_at (byte e) o text) (text_ro:forall x,o<=x<o+Z.of_nat(length text) -> ~writable e x)
 (place:Return.placement e) (live:(0<Scatter.count e)%nat) (pc_at:rip e=w64 o).

Theorem checked : exists t,G.run (permissions o text) (store_policy e) 15 e=Some t /\
 rip t=w64(o+Image.offset Image.Choose) /\ reg t RSP=Rows.frame e /\ reg t RBX=reg e RDI /\
 reg t R12=Z.of_nat(Scatter.count e) /\ reg t R13=reg e RSI /\ reg t R14=Return.output e /\
 reg t R15=Return.scratch e /\ reg t RBP=reg e RBP /\
 CallerSpills.saved e (byte t) /\ CallerSpills.table_arguments e (byte t) /\
 forall x,x<sp e-64 \/ sp e-48<=x<sp e-40 \/ sp e<=x -> byte t x=byte e x.
Proof.
 destruct (Return.stack_ok _ place) as [[Lo Hi] _].
 assert (Count:Z.of_nat(Scatter.count e)=reg e RSI).
 { unfold Scatter.count;rewrite Z2Nat.id;[reflexivity|pose proof (Return.reg_range e RSI);lia]. }
 assert (Map:loaded e o text) by (intros i Ii;apply text_at,Ii).
 assert (RO:forall j,(j<length text)%nat -> State.writable (store_policy e) (o+Z.of_nat j)=false).
 { intros j J;apply not_true_is_false;intro Wr;apply (text_ro (o+Z.of_nat j));[lia|apply Return.store_policy_spec,Wr]. }
 assert (Stack:forall x,sp e-16384<=x<sp e -> State.writable (store_policy e) x=true).
 { intros x X;apply Return.store_policy_spec;left;unfold Return.span;lia. }
 destruct (PrologueNative.prologue (permissions o text) (store_policy e) o text (sp e) code fit RO
   ltac:(intros j J;apply Permissions.within_spec;lia) ltac:(lia)
   ltac:(intros x X;apply Stack;lia) ltac:(intros x X;apply Stack;lia) e Map pc_at ltac:(lia) eq_refl)
   as (t & Run & PC & SP & BX & R12' & R13' & R14' & R15' & S8 & S16 & S24 & S32 & S40 & T8 & T9 & Kept & Bytes).
 exists t;split;[exact Run|].
 split;[exact PC|split;[rewrite SP;reflexivity|split;[exact BX|split;[rewrite R12',Count;reflexivity|]]]].
 split;[exact R13'|split;[exact R14'|split;[exact R15'|split;[rewrite Kept by discriminate;reflexivity|]]]].
 split;[|split;[split|exact Bytes]].
 - apply saved_from_loads.
   intros i r N;destruct i as [|[|[|[|[|i]]]]];cbn in N;inversion N;subst.
   + replace (sp e-8*(1+Z.of_nat 0)) with (sp e-8) by (cbn;ring);exact S8.
   + replace (sp e-8*(1+Z.of_nat 1)) with (sp e-16) by (cbn;ring);exact S16.
   + replace (sp e-8*(1+Z.of_nat 2)) with (sp e-24) by (cbn;ring);exact S24.
   + replace (sp e-8*(1+Z.of_nat 3)) with (sp e-32) by (cbn;ring);exact S32.
   + replace (sp e-8*(1+Z.of_nat 4)) with (sp e-40) by (cbn;ring);exact S40.
   + destruct i;discriminate.
 - change (ByteRanges.read_word (byte t)) with (load 8 t);replace (Rows.frame e+936) with (sp e-64) by (unfold Rows.frame,sp;ring);exact T8.
 - change (ByteRanges.read_word (byte t)) with (load 8 t);replace (Rows.frame e+944) with (sp e-56) by (unfold Rows.frame,sp;ring);exact T9.
Qed.
End Entry.
