(* The other message-row paths. A full row loads all 64 bytes in increasing
   address order. An exhausted row clears its register without a data read. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Octets Program Permissions.
Module Guard:=Machine.core.Access.
From Ed25519Simd.Sha512Challenge Require Image CoreTail RowFrame.
Import ListNotations. Local Open Scope Z_scope.

Inductive kind := Fast | Full | Empty.
Definition label k := match k with Fast=>Image.Fast | Full=>Image.Full | Empty=>Image.Empty end.
Definition offset k j := Image.offset (label k j) Image.listing.
Definition op k z := match k with Empty=>Image.empty_instruction z | _=>Image.full_instruction z end.
Definition size k := match k with Empty=>0 | _=>64 end.
Definition width k := match k with Empty=>6 | _=>7 end.
Definition output k s i := match k with Empty=>0 | _=>byte s (CoreTail.base s+Z.of_nat i) end.
Definition linked code := forall k j,(j<8)%nat -> let ins:=op k (8+j)%nat in
 let bs:=encode ins in (offset k j+length bs<=length code)%nat /\
 firstn (length bs) (skipn (offset k j) code)=bs /\ valid ins=true /\ Z.of_nat(length bs)=width k.

Lemma full_step pol next s z :
 exists t,exec pol (Image.full_instruction z) next s=Some t /\ rip t=w64 next /\
 forall i,(i<64)%nat -> vbyte (lane t z) i=output Full s i.
Proof.
 unfold Image.full_instruction;cbn [exec];eexists;split;[reflexivity|split;[reflexivity|]].
 intros i I;unfold vbyte at 1;rewrite lane_with_pc,lane_set_vec_same.
 change (byte_of (w64 (vload s (ea s 64 next Image.tail_source) (i/8)%nat)) (Z.of_nat (i mod 8))=output Full s i).
 rewrite w64_small by apply load8_range. change (vbyte (vload s (ea s 64 next Image.tail_source)) i=output Full s i).
 rewrite vload_byte. unfold output,Image.tail_source,ea,CoreTail.base;cbn [scale_factor disp_value].
 now rewrite Z.mul_1_r,Z.add_0_r.
Qed.

Lemma empty_step pol next s z :
 exists t,exec pol (Image.empty_instruction z) next s=Some t /\ rip t=w64 next /\
 forall i,(i<64)%nat -> vbyte (lane t z) i=0.
Proof.
 cbn [Image.empty_instruction exec];eexists;split;[reflexivity|split;[reflexivity|]].
 intros i I. change (vbyte (lane (set_vec s z (from_bytes (vbinb_byte VPXORD (lane s z) (lane s z)))) z) i=0).
 rewrite register_byte;[cbn [vbinb_byte];apply Z.lxor_nilpotent| |exact I].
 intros k K;cbn [vbinb_byte];rewrite Z.lxor_nilpotent;lia.
Qed.

Definition native code := forall k origin j s,
 (j<8)%nat -> loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(offset k j)) -> CoreTail.base s+size k<=2^64 ->
 exists t,Guard.run (Guard.Permissions (within origin (Z.of_nat(length code))) (within (CoreTail.base s) (size k)))
  CoreTail.no_stores 1 s=Some t /\ rip t=w64(origin+Z.of_nat(offset k j)+width k) /\
  RowFrame.frame (8+j)%nat s t /\ forall i,(i<64)%nat -> vbyte (lane t (8+j)%nat) i=output k s i.

Theorem checked code : linked code -> native code.
Proof.
 intros Link k origin j s J Map Lo Hi PC Fit.
 destruct (Link k j J) as [Room [Bytes [Valid Len]]].
 set(z:=(8+j)%nat) in *. set(a:=origin+Z.of_nat(offset k j)) in *.
 assert (One:exists t,exec CoreTail.no_stores (op k z) (a+width k) s=Some t /\
   rip t=w64(a+width k) /\ forall i,(i<64)%nat -> vbyte (lane t z) i=output k s i)
   by (destruct k;[apply full_step|apply full_step|apply empty_step]).
 destruct One as [t [Step [Next Out]]];exists t;split.
 2: { split;[exact Next|]. split;[|exact Out]. eapply RowFrame.load;[|exact Step].
      destruct k;unfold op;auto. }
 assert (Path:checked_path (within (CoreTail.base s) (size k)) CoreTail.no_stores a [op k z] s t).
 { eapply next_instruction with (u:=t);[exact PC| |rewrite Len;exact Step|constructor].
   destruct k;intros x n In;cbn [op Image.full_instruction Image.empty_instruction Guard.operand_reads] in In;
    destruct In as [E|[]] || contradiction;
    injection E as <- <-;unfold Image.tail_source,ea;cbn [scale_factor disp_value];
    rewrite Z.mul_1_r,Z.add_0_r;apply span_within;unfold CoreTail.base,size in *;pose proof (w64_range (reg s R10+reg s R8));lia. }
 apply (path_in_image _ _ _ _ _ _ _ _ Path);cbn [flat_map forallb];rewrite ?app_nil_r,?Valid;
   try assumption;reflexivity.
Qed.
