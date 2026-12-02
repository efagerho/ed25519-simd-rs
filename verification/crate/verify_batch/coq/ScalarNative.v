(* The call into the signature-scalar routine, on the core machine.

   The preparation wrapper saves five registers, adds 32 to the eight
   signature pointers, spills them as the routine's pointer table and calls
   it. One checked run follows the seventeen instructions and the CALL,
   composes the routine's core contract under the caller's permissions and
   store policy and stops at the return address. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions Policy ByteRanges.
From Machine Require sym.assembly.Instructions sym.regions.MemoryGeometry.
From Curve25519 Require Import Scalar SignedRadix16.
From ProofArithmetic Require Import Radix.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.SignatureScalar Require ObjectBytes OrderBytes Audit Object.
Import ListNotations. Local Open Scope Z_scope.

Definition text := CommonBytes.symbol_bytes.
Definition glue : list instruction := Eval vm_compute in
 match decode_block 17 [(0,text)] 0 with Some ops=>ops | None=>[] end.
Lemma glue_at : decode_block 17 [(0,text)] 0=Some glue.
Proof. vm_compute;reflexivity. Qed.

(* The signed digits of row [j] at [dst]. *)
Definition digits (t:state) dst j := map (fun k=>signed_byte (byte t (dst+64*Z.of_nat j+Z.of_nat k))) (seq 0 64).
Definition recoded (t:state) dst (scalar:nat->Z) := 0<=reg t RAX<256 /\ forall j,(j<8)%nat ->
 let x:=scalar j in let ds:=digits t dst j in
 (Z.testbit (reg t RAX) (Z.of_nat j)=true <-> x<L) /\
 (if x <? L then Forall (fun d=> -8<=d<8) ds /\ number 16 ds=x else ds=repeat 0 64).

Section Call.
Variables (perm:G.permissions) (pol:policy) (bias sp dst src:Z) (c:state).
Local Notation wrapper:=(bias+CommonBytes.address).
Local Notation callee:=(bias+ObjectBytes.address).
Local Notation order:=(bias+OrderBytes.address).
Local Notation code:=ObjectBytes.symbol_bytes.
(* Signature [j] is at the staged pointer; its scalar is 32 bytes further. *)
Definition pointer j := load 8 c (src+64+8*Z.of_nat j)+32.
Hypotheses
 (text_at:loaded c wrapper text) (code_at:loaded c callee code)
 (order_at:loaded c order OrderBytes.symbol_bytes)
 (fit:0<=wrapper /\ wrapper+Z.of_nat(length text)<=2^64)
 (code_fit:0<=callee /\ callee+Z.of_nat(length code)<=2^64) (order_fit:0<=order /\ order+32<=2^64)
 (text_ro:forall j,(j<length text)%nat -> writable pol (wrapper+Z.of_nat j)=false)
 (code_ro:forall j,(j<length code)%nat -> writable pol (callee+Z.of_nat j)=false)
 (order_ro:forall j,(j<length OrderBytes.symbol_bytes)%nat -> writable pol (order+Z.of_nat j)=false)
 (text_ok:forall j,(j<length text)%nat -> G.executable perm (wrapper+Z.of_nat j)=true)
 (code_ok:forall x,callee<=x<callee+Z.of_nat(length code) -> G.executable perm x=true)
 (read_table:forall x,src+64<=x<src+128 -> G.readable perm x=true)
 (read_frame:forall x,sp-112<=x<sp-40 -> G.readable perm x=true)
 (read_order:forall x,order<=x<order+32 -> G.readable perm x=true)
 (read_scalars:forall j x,(j<8)%nat -> pointer j<=x<pointer j+32 -> G.readable perm x=true)
 (write_frame:forall x,sp-112<=x<sp -> writable pol x=true)
 (write_digits:forall x,dst+512<=x<dst+1024 -> writable pol x=true)
 (at_entry:rip c=w64(wrapper+0)) (stack:reg c RSP=sp) (output:reg c RDI=dst) (table:reg c RSI=src)
 (stack_fit:112<=sp<2^64) (src_fit:0<=src /\ src+128<=2^64) (dst_fit:0<=dst /\ dst+1024<=2^64)
 (table_apart:src+128<=sp-112 \/ sp<=src+64)
 (scalars_fit:forall j,(j<8)%nat -> pointer j+32<=2^64)
 (scalars_apart:forall j,(j<8)%nat -> (pointer j+32<=sp-112 \/ sp<=pointer j) /\
    (pointer j+32<=dst+512 \/ dst+1024<=pointer j))
 (digits_apart:(dst+1024<=sp-112 \/ sp<=dst+512) /\
    (dst+1024<=callee \/ callee+Z.of_nat(length code)<=dst+512) /\ (dst+1024<=order \/ order+32<=dst+512)).

(* At the return address: the registers the wrapper set and saved, the five
   pushed words, the result mask and the recoded rows. Other bytes keep
   their values outside the private frame and the digit rows. *)
Record returned (t:state) : Prop := Returned {
 ret_pc : rip t=w64(wrapper+65);
 ret_sp : reg t RSP=sp-104;
 ret_rows : reg t RBX=dst;
 ret_table : reg t R15=src;
 ret_r12 : reg t R12=reg c RDX;
 ret_r13 : reg t R13=reg c RCX;
 ret_r14 : reg t R14=reg c R14;
 ret_rbp : reg t RBP=reg c RBP;
 ret_pushed : load 8 t (sp-8)=reg c RBX /\ load 8 t (sp-16)=reg c R12 /\ load 8 t (sp-24)=reg c R13 /\
   load 8 t (sp-32)=reg c R14 /\ load 8 t (sp-40)=reg c R15;
 ret_bytes : forall x,~(sp-112<=x<sp) -> ~(dst+512<=x<dst+1024) -> byte t x=byte c x;
 ret_digits : recoded t (dst+512) (fun j=>load 32 c (pointer j))
}.

Theorem returns : exists k t,G.run perm pol k c=Some t /\ returned t.
Proof.
 symbolic_on text_at fit text_ro text_ok glue_at.
 intros Glue Text.
 match goal with |- exists k t,G.run perm pol k ?u=Some t /\ _ => rename u into entry end.
 assert (Ptr:forall j,(j<8)%nat -> Audit.ptr entry j=pointer j).
 { intros j J;unfold Audit.ptr;sym_eval;unfold vpaddq;rewrite ?w64_idem.
   pose proof(load8_range c (src+64+8*Z.of_nat j));pose proof(scalars_fit j J);unfold pointer in *.
   rewrite w64_small by lia;ring. }
 assert (Low:forall j,0<=pointer j) by (intro j;pose proof(load8_range c (src+64+8*Z.of_nat j));unfold pointer;lia).
 assert (Placed:Audit.placement entry callee (Z.of_nat(length code)) order).
 { constructor;try intros j J;try rewrite Ptr by exact J;
   unfold Audit.source,MemoryGeometry.fits64,ByteRanges.disjoint;sym_eval;
   try pose proof(scalars_fit j J);try pose proof(scalars_apart j J);try pose proof(Low j);lia. }
 assert (At:rip entry=w64 callee) by (sym_eval;f_equal;unfold CommonBytes.address,ObjectBytes.address;lia).
 destruct (Audit.core_return _ _ _ _ Object.assembled_signature_scalar_correct bias entry Placed
   (run_loaded _ _ _ _ _ _ _ Glue order_at order_ro) (run_loaded _ _ _ _ _ _ _ Glue code_at code_ro) At)
   as (n & t & Body & Back & Top & Saved & Rest & Mask & Digits).
 eapply (run_call perm pol _ _ entry (fun u=>u=t));[| | |exists n,t;split;[exact Body|reflexivity]|].
 - intros x;unfold Audit.output_policy;cbn [writable];sym_eval;intro X.
   apply andb_true_iff in X as [Lo Hi];apply Z.leb_le in Lo;apply Z.ltb_lt in Hi;apply write_digits;lia.
 - intros x X;apply Permissions.within_spec in X;apply code_ok;exact X.
 - intros x;unfold Audit.access,Audit.inputs_readable;cbn [G.readable];rewrite !orb_true_iff.
   intros [[[X|X]|X]|X].
   + revert X;sym_eval;intro X;apply Permissions.within_spec in X;apply read_frame;lia.
   + apply existsb_exists in X as (j & J & X);apply in_seq in J;rewrite Ptr in X by lia.
     apply Permissions.within_spec in X;exact (read_scalars j x ltac:(lia) X).
   + apply Permissions.within_spec in X;apply read_order;exact X.
   + revert X;sym_eval;intro X;apply Permissions.within_spec in X;apply read_frame;lia.
 - intros m u Here ->.
   exists 0%nat,t;split;[reflexivity|].
   assert (Outside:forall x,~(sp-112<=x<sp) -> ~(dst+512<=x<dst+1024) -> byte t x=byte c x).
   { intros x Frame Out;rewrite Rest;[sym_eval;reflexivity|].
     unfold Audit.output;sym_eval;lia. }
   assert (Slot:forall a,sp-40<=a -> a+8<=sp -> load 8 t a=load 8 entry a).
   { intros a A B;apply load_ext;intros i I;rewrite Rest;[reflexivity|].
     unfold Audit.output;sym_eval;lia. }
   constructor.
   + rewrite Back;sym_eval;reflexivity.
   + rewrite Top;sym_eval;lia.
   + rewrite Saved by (cbn;tauto);sym_eval;reflexivity.
   + rewrite Saved by (cbn;tauto);sym_eval;reflexivity.
   + rewrite Saved by (cbn;tauto);sym_eval;reflexivity.
   + rewrite Saved by (cbn;tauto);sym_eval;reflexivity.
   + rewrite Saved by (cbn;tauto);sym_eval;reflexivity.
   + rewrite Saved by (cbn;tauto);sym_eval;reflexivity.
   + repeat split;rewrite Slot by lia;sym_eval;reflexivity.
   + exact Outside.
   + split;[exact Mask|].
     intros j J;pose proof(scalars_apart j J) as Apart;pose proof(Digits j J) as D;cbv zeta in D.
     assert (Value:Audit.scalar entry j=load 32 c (pointer j)).
     { unfold Audit.scalar;rewrite Ptr by exact J;
       change (read_le 32 (byte entry) (pointer j)) with (load 32 entry (pointer j));sym_eval;reflexivity. }
     assert (Out:reg entry RDI=dst+512) by (sym_eval;reflexivity).
     rewrite Value,Out in D;exact D.
Qed.
End Call.
