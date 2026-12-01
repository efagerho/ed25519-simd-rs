From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.ByteMemory sym.regions.FlatMemory sym.regions.WordBounds.
From Curve25519.group Require Import PrimeField Affine Representation SignedMultiple.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.CachedAdd Require Audit.
From Ed25519Simd.Decode Require Import Kernels Image Decode.
From Machine Require sym.cursors.InstructionRoute.
From Ed25519Simd.KeyTable Require NativeBuilder NativeTable.
From Ed25519Simd.KeyTable Require Import Frame Image Rows Advance Execution.
Import ListNotations. Local Open Scope Z_scope.

(* Decode the actual little-endian table at the addressing convention of the
   ladder. The witness of initialization is independent of incoming RSI bytes. *)
Definition slot:=NativeTable.slot.
Definition output_byte incoming k w writes base a :=
 let off:=(a-base)/8 in
 match lookup (store_all writes) off with
 | Some v=>Some(word_byte (resolve incoming k w v) ((a-base) mod 8)) | None=>None end.
Definition table_view incoming k w writes base flat a :=
 match output_byte incoming k w writes base a with Some b=>b | None=>flat a end.
Definition signed_table_result incoming k count w base := exists writes,
 returning count=Some writes /\
 (forall off ws, In (off,ws) writes -> 0<=off /\ off+Z.of_nat(length ws)<=340*Z.of_nat count) /\
 (forall a,a<base \/ base+2720*Z.of_nat count<=a -> output_byte incoming k w writes base a=None) /\
 forall j digit,(j<count)%nat -> -8<=digit<=8 ->
 (forall i b,(i<20)%nat -> 0<=b<8 -> exists v,
   output_byte incoming k w writes base (slot base j digit i+b)=Some v) /\
 forall prior, let entry i := read_word (table_view incoming k w writes base prior) (slot base j digit i) in
 (forall i,(i<20)%nat -> 0<=entry i<2^52) /\
 (forall P, represents_point true (point_values w j) P -> value (coord w j 2)=1%fp ->
   represents_cache (scalar_cache false entry) (scale digit P)).

Definition span pc (raw:list Z) := (pc,pc+Z.of_nat(length raw)).
Fixpoint linked (spans:list (Z*Z)) := match spans with []=>true | (a,b)::tail=>
 (0<=?a)&&(b<?2^64)&&forallb (fun cd=>let '(c,d):=cd in
 ((b<=?c)||(d<=?a)) && (d-a <? 2^31) && (b-c <? 2^31)) tail && linked tail end.
Definition preserves_kept k := forall ins, In ins (Kernels.carry k) ->
 (Instructions.destination ins<5 \/ 10<=Instructions.destination ins<15)%nat.

Record component_facts pc raw decoder ds helper hs cached cs : Prop := {
 entry_image : image raw (decoder-pc) (helper-pc) (cached-pc);
 linked_layout : pc mod 64=0 /\ linked [span pc raw;span decoder ds;span helper hs;span cached cs]=true;
 cached_add_object : Audit.cached_add_contract cs;
 table_execution : exists k, helper_image k decoder ds helper hs /\ kernel_frame k Multiply /\
   field_frame (Kernels.carry k) (live Square) /\ preserves_kept k /\ forall count flat sp point_ptr table_ptr incoming,
   (count=1%nat \/ count=8%nat) ->
   placement [span pc raw;span decoder ds;span helper hs;span cached cs] count sp point_ptr table_ptr ->
   byte_memory flat -> (forall t,data_words(incoming t)) -> cache_bounds false (buffer_words flat point_ptr) ->
   staging sp mod 64=0 /\ sp-2424<=lowest sp /\
   signed_table_result incoming k count (buffer_words flat point_ptr) table_ptr
}.

From Machine.core Require Bits State Step.
From Machine.core.theory Require Permissions Images.
From Machine Require sym.cursors.Correspond.
From Machine Require sym.regions.RegionResult.

Definition stores s := NativeBuilder.store_policy (State.reg s State.RSP) (State.reg s State.RDI) (State.reg s State.RSI).

(* The production call builds eight tables. Inputs and every returned row use
   the physical bytes at RDI and RSI. Store permissions hold at every prefix. *)
Definition eight_tables pc raw decoder ds helper hs cached cs := forall bias s,
 let sp:=State.reg s State.RSP in let pt:=State.reg s State.RDI in let dst:=State.reg s State.RSI in
 let images:=[(pc,raw);(decoder,ds);(helper,hs);(cached,cs)] in
 State.rip s=Bits.w64(bias+pc) -> State.reg s State.RDX=8 ->
 Frame.placement [] 8 sp pt dst -> (bias+decoder) mod 64=0 ->
 Images.images_ok bias images s -> Images.readonly bias images (stores s) ->
 exists initialized,
 Machine.core.Access.run (BlockAccess.text_only (bias+pc) raw) (stores s) IdentityAccess.ticks s=Some initialized /\
 NativeTable.center dst (State.byte initialized) /\
 exists n t,Machine.core.Access.run (NativeBuilder.permissions bias sp pt dst) (stores s) n initialized=Some t /\ State.rip t=State.load 8 s sp /\
 State.reg t State.RSP=Bits.w64(sp+8) /\
 (forall g,In (Correspond.gn g) SysV.sysv_saved -> State.reg t g=State.reg s g) /\
 NativeTable.center dst (State.byte t) /\
 let input:=buffer_words (State.byte s) pt in
 forall j digit,cache_bounds false input -> (j<8)%nat -> -8<=digit<=8 ->
 NativeTable.signed_value input j digit (fun i=>read_word (State.byte t) (slot dst j digit i)).

(* The single-table mode has a separate certificate over the grouped stores. *)
Record key_table_contract pc raw decoder ds helper hs cached cs : Prop := {
 native_eight : eight_tables pc raw decoder ds helper hs cached cs;
 image_layout : pc mod 64=0 /\ linked [span pc raw;span decoder ds;span helper hs;span cached cs]=true;
 single_table : exists k,helper_image k decoder ds helper hs /\ forall flat sp pt dst incoming,
   placement [span pc raw;span decoder ds;span helper hs;span cached cs] 1 sp pt dst ->
   byte_memory flat -> (forall t,data_words(incoming t)) -> cache_bounds false (buffer_words flat pt) ->
   staging sp mod 64=0 /\ sp-2424<=lowest sp /\ signed_table_result incoming k 1 (buffer_words flat pt) dst
}.
