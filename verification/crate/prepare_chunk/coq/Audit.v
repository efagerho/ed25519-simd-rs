From Ed25519Simd.Decode Require PowAddress.
From Coq Require Import ZArith List Bool.
From Machine Require Import sym.regions.ByteMemory sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Machine.core Require Bits State Access.
From Ed25519Simd.Decode Require Audit Image Program Kernels Chunks Caller DecoderBytes HelperBytes.
From Ed25519Simd.Pow2 Require ObjectBytes.
From Ed25519Simd.KeyTable Require Audit ObjectBytes CachedBytes.
From Ed25519Simd.SignatureScalar Require ObjectBytes.
From Ed25519Simd.PostHash Require Import Lanes.
From Ed25519Simd.PrepareChunk Require Import CommonBytes Caller Staging Dispatch Composition ScalarEntry.
Import ListNotations. Local Open Scope Z_scope.

Definition pc s := match s with
 | Common=>CommonBytes.address
 | Scalar=>SignatureScalar.ObjectBytes.address | DecodePair=>DecoderBytes.address
 | Tables=>KeyTable.ObjectBytes.address end.
Definition raw s := match s with
 | Common=>CommonBytes.symbol_bytes
 | Scalar=>SignatureScalar.ObjectBytes.symbol_bytes | DecodePair=>DecoderBytes.symbol_bytes
 | Tables=>KeyTable.ObjectBytes.symbol_bytes end.
Definition image_layout := KeyTable.Audit.linked
 (map (fun s=>KeyTable.Audit.span (pc s) (raw s)) [Common;Scalar;DecodePair;Tables])=true.

(* A 4 KiB reserved stack region includes the nested decoder and table calls. *)
Definition placement p :=
 let stack_region:=(stack p-4096,4120) in
 let writes:=[(scratch p,25344);(selected p,80);stack_region] in
 let separated a n:=forall r,In r writes -> disjoint a n (fst r) (snd r) in
 layout p /\ scratch p mod 64=0 /\ stack p mod 16=8 /\
 (forall r,In r writes -> fits64 (fst r) (snd r)) /\
 disjoint (scratch p) 25344 (fst stack_region) (snd stack_region) /\
 disjoint (selected p) 80 (fst stack_region) (snd stack_region) /\
 fits64 (pointers p) 128 /\ separated (pointers p) 128 /\
 fits64 (identity_ptr p) 2720 /\ separated (identity_ptr p) 2720 /\
 forall sig j,(j<8)%nat -> let n:=if sig:bool then 64 else 32 in
 fits64 (lane_ptr p sig j) n /\ separated (lane_ptr p sig j) n.

(* These are the bytes exposed to Rust on success. The post-hash consumer
   receives the upper decoder octet even when its corresponding S is invalid. *)
Definition metadata p (m:bytes) s :=
 let r:=write_bytes m (selected p+r_mask_offset) 1 (fun _=>octet (decoded p) 1) in
 write_bytes r (selected p+flags_offset) 8
   (fun i=>Z.b2z(final_flag s (decoded p) (Z.to_nat i))).

Definition common_pc := CommonBytes.address.
Definition chunk_result p out table_scratch :=
 let s:=State.reg out State.RAX in let tables:=table_bytes p table_scratch in
 let result:=dispatch s (decoded p) in
 (snd result=true <-> exists j,(j<8)%nat /\ accepts p j) /\
 (snd result=true ->
   scalar_result p out /\ initialized_tables p table_scratch /\ tables_result p table_scratch /\
   forall j,(j<8)%nat ->
   let m:=metadata p tables s in
   (forall sig k,0<=k<32 ->
     staged p (encoded_ptr p sig j+k)=original p (lane_ptr p sig j+k)) /\
   (forall sig,lane_result p sig j) /\
   bit (m (selected p+72)) j=returned_bit p true j /\
   (m (selected p+64+Z.of_nat j)=1 <-> accepts p j) /\
   (m (selected p+64+Z.of_nat j)=0 \/ m (selected p+64+Z.of_nat j)=1) /\
   read_word m (selected p+8*Z.of_nat j)=
   (if returned_bit p false j then scratch p+3584+2720*Z.of_nat j else identity_ptr p)).

(* The paired decoder's native return is the same packed mask consumed
   by the two wrapper branches, for every allowed decoder stack padding. *)
Definition decoder_handoff :=
 let h:=HelperBytes.address-pc DecodePair in let pow:=PowAddress.address-pc DecodePair in
 forall p pad,(pad<4)%nat ->
 Decode.Caller.caller_result h pow true pad /\
 Decode.Caller.return_value h pow true pad
   (Chunks.chunk_mask Decode.Program.code (staged p) (scratch p) true)=decoded p.
Definition exits := forall zero,
 next common Scalars zero=Some(if zero then Finish else CopyInit) /\
 next common CopyInit zero=Some CopyLane /\
 next common CopyLane zero=Some(if zero then Decode else CopyLane) /\
 next common Decode zero=Some(if zero then Reject else Build) /\
 next common Build zero=Some Finish /\ next common Reject zero=Some Finish /\
 next common Finish zero=None.

(* The scalar checker returns to offset 65 with the call-site RSP. Below it
   lie the return word and the eight scalar pointers; outside the saved
   registers, that spill and the digit rows every byte is unchanged. *)
Definition scalar_handoff slide p t :=
 State.rip t=Bits.w64(slide+common_pc+65) /\ State.reg t State.RSP=workspace p /\
 State.load 8 t (workspace p-8)=Bits.w64(slide+common_pc+65) /\
 (forall j,(j<8)%nat -> State.load 8 t (workspace p+8*Z.of_nat j)=s_ptr p j) /\
 (forall x,~scalar_frame p x -> ~digit_area p x -> State.byte t x=original p x) /\
 scalar_result p t.

Record prepare_chunk_contract : Prop := {
 common_image : image pc Common common=raw Common;
 relative_targets : image_layout /\ forallb (fits_jump pc Common common) common=true /\
   forallb (fun j=>(0<=?table_offset j)&&(table_offset j<?2^16)) (seq 0 8)=true;
 decoder : Decode.Audit.decode_contract (pc DecodePair) (raw DecodePair)
   HelperBytes.address HelperBytes.symbol_bytes PowAddress.address Pow2.ObjectBytes.symbol_bytes;
 scalar_site_binding : linked_scalar_call common_pc CommonBytes.symbol_bytes;
 scalar_returns : forall slide perm pol p c,placement p ->
   scalar_setup common_pc CommonBytes.symbol_bytes slide perm pol p c ->
   exists k t,Access.run perm pol k c=Some t /\ scalar_handoff slide p t;
 paired_call : decoder_handoff;
 branch_targets : exits;
 decoder_kernels : Decode.Image.kernel_image Decode.Program.code (pc DecodePair) (raw DecodePair)
   HelperBytes.address HelperBytes.symbol_bytes;
 builder : KeyTable.Audit.key_table_contract (pc Tables) (raw Tables) (pc DecodePair) (raw DecodePair)
   HelperBytes.address HelperBytes.symbol_bytes CachedBytes.address CachedBytes.symbol_bytes;
 preparation : forall p out table_scratch,
   placement p -> byte_memory(original p) -> scalar_result p out ->
   (forall t,WordBounds.data_words(table_scratch t)) ->
   chunk_result p out table_scratch
}.
