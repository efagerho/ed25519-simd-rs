From Machine.core.theory Require Basics.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.MemoryGeometry sym.regions.ByteMemory.
From Machine Require sym.assembly.VectorMoves.
From Machine.core Require Bits Instr Encode.
From Ed25519Simd.SignatureScalar Require ObjectBytes.
From Ed25519Simd.PrepareChunk Require Import Caller.
Import ListNotations. Local Open Scope Z_scope.

Record inputs := Inputs { original : bytes; pointers : Z; scratch : Z; selected : Z;
                          identity_ptr : Z; stack : Z }.
Definition source p (signature:bool) off := read_word (original p)
 (pointers p+(if signature then signature_row else 0)+off).
Definition lane_ptr p sig j := source p sig (8*Z.of_nat j).
Definition s_ptr p j := lane_ptr p true j+scalar_offset.
Definition workspace p := stack p-frame.
(* The common entry stores the pointer vector at +43 and calls the scalar
   checker at +60. Both offsets are checked against the linked bytes. *)
Definition pointer_store_offset := 43%nat.
Definition scalar_call_offset := 60%nat.
Definition scalar_rel common_pc := ObjectBytes.address-(common_pc+Z.of_nat scalar_call_offset+5).
Lemma scalar_target slide common_pc :
 slide+common_pc+65+scalar_rel common_pc=slide+ObjectBytes.address.
Proof. unfold scalar_rel,scalar_call_offset;change (Z.of_nat 60) with 60;ring. Qed.
Definition linked_scalar_call common_pc (text:list Z) :=
 firstn 7 (skipn pointer_store_offset text)=Encode.encode (VectorMoves.Output 0 4 0) /\
 firstn 5 (skipn scalar_call_offset text)=Encode.encode (Instr.CALL (scalar_rel common_pc)) /\
 Bits.fits_signed 32 (scalar_rel common_pc)=true.

(* Follow the actual copying loop. Each entry names the destination byte
   offset, source pointer-row byte offset and choice of signature or key. *)
Fixpoint copies fuel ptr_off dst_off : list (Z*(bool*Z)) := match fuel with
 | O=>[] | S n=>(dst_off,(false,ptr_off))::(r_bytes+dst_off,(true,ptr_off))::
   (if reaches common CopyLane (dst_off+encoding_size=?r_bytes) CopyLane
    then copies n (ptr_off+8) (dst_off+encoding_size) else []) end.
Definition copy_trace := copies 9 0 0.
Fixpoint copied off (xs:list (Z*(bool*Z))) := match xs with
 | []=>None | (dst,src)::rest=>if (dst<=?off)&&(off<?dst+encoding_size)
   then Some(src,off-dst) else copied off rest end.
Definition staged p x := match copied (x-scratch p) copy_trace with
 | Some ((sig,ptr_off),b)=>original p (source p sig ptr_off+b)
 | None=>original p x end.
Definition encoded_ptr p (sig:bool) j := scratch p+(if sig then r_bytes else 0)+encoding_size*Z.of_nat j.
Lemma copy_layout :
 length copy_trace=16%nat /\ forallb (fun n=>let off:=Z.of_nat n in
 match copied off copy_trace with Some ((sig,ptr_off),b)=>
 Bool.eqb sig (256<=?off) && (ptr_off=?8*((off/32) mod 8)) && (b=?off mod 32)
 | None=>false end) (seq 0 512)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma staged_bytes p (sig:bool) j k : (j<8)%nat -> 0<=k<32 ->
 staged p (encoded_ptr p sig j+k)=original p (lane_ptr p sig j+k).
Proof.
 intros J K;set (d:=(if sig then 256 else 0)+32*Z.of_nat j+k).
 assert (Range:0<=d<512) by (unfold d;destruct sig;lia).
 pose proof (proj2 copy_layout) as C.
 apply forallb_forall with (x:=Z.to_nat d) in C;[|apply in_seq;lia].
 cbv beta zeta in C;rewrite Z2Nat.id in C by lia.
 unfold staged;replace (encoded_ptr p sig j+k-scratch p) with d by
 (unfold encoded_ptr,r_bytes,encoding_size,d;ring).
 destruct (copied d copy_trace) as [[[side off] b]|];[|discriminate].
 apply andb_true_iff in C as [C B];apply andb_true_iff in C as [Side Off].
 apply Bool.eqb_prop in Side;apply Z.eqb_eq in Off,B.
 assert (D:d= k+((if sig then 8 else 0)+Z.of_nat j)*32) by (unfold d;destruct sig;ring).
 rewrite D,Z.div_add,Z.div_small,Z.add_0_l in Off by lia.
 rewrite D,Z.mod_add,Z.mod_small in B by lia.
 assert (E:(256<=?d)=sig) by (unfold d;destruct sig;[apply Z.leb_le|apply Z.leb_gt];lia).
 rewrite E in Side;subst side b;unfold lane_ptr;rewrite Off.
 f_equal;f_equal;f_equal;destruct sig;[replace (8+Z.of_nat j) with (Z.of_nat j+1*8) by ring;
 rewrite Z.mod_add by lia|];rewrite Z.mod_small by lia;reflexivity.
Qed.
Lemma staged_encoding p sig j : (j<8)%nat ->
 read_le 32 (staged p) (encoded_ptr p sig j)=read_le 32 (original p) (lane_ptr p sig j).
Proof. intros J;apply Basics.read_le_ext;intros;apply staged_bytes;assumption. Qed.
Lemma staged_wf p : byte_memory (original p) -> byte_memory (staged p).
Proof. intros B x;unfold staged;destruct(copied _ _) as [[[? ?] ?]|];apply B. Qed.
