(* Both internal CALL sites enter the same row loader. The return slot is the
   only memory that can change in the caller. All row bytes refer to the
   actual memory seen by the callee after the return address is pushed. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Decode Step.
From Machine.core.theory Require Import Basics Reads Memory Program Permissions BlockWalk.
From Machine.core.theory Require Calls Policy Images.
From Ed25519Simd.Sha512Challenge Require Image RowFrame RowDispatch MixedRows RowReturn RowLoader CoreTail.
Local Open Scope Z_scope.

Definition rows:=Eval vm_compute in RowDispatch.pos Image.Rows.
Definition linked code site back:=(back<length code)%nat /\ back=(site+5)%nat /\
 Decode.decode (skipn site code)=Some(5%nat,CALL (Z.of_nat rows-Z.of_nat back)).
Definition pushed s next:=with_mem s (write_mem (mem s) (Calls.slot s) 8 (byte_of next)).
Definition stack_policy s:=Policy (within (Calls.slot s) 8).
Definition returned origin back s t:=
 rip t=origin+Z.of_nat back /\ reg t RSP=reg s RSP /\ reg t R8=w64(reg s R8+64) /\
 (forall a,byte t a=byte (pushed s (origin+Z.of_nat back)) a) /\
 (forall g,RowFrame.saved g -> g<>R8 -> g<>RSP -> reg t g=reg s g) /\
 (forall z k,((z<8)%nat \/ (16<=z)%nat) -> z<>24%nat -> lane t z k=lane s z k) /\
 forall j i,(j<8)%nat -> (i<64)%nat -> vbyte (lane t (8+j)%nat) i=RowDispatch.row (pushed s (origin+Z.of_nat back)) j i.

Lemma inputs s u : (forall a,byte u a=byte s a) -> reg u R11=reg s R11 ->
 reg u R9=reg s R9 -> reg u R8=reg s R8 -> forall j,
 (MixedRows.fits u j <-> MixedRows.fits s j) /\ forall i,RowDispatch.row u j i=RowDispatch.row s j i.
Proof.
 intros M L P O j;unfold MixedRows.fits,RowDispatch.row,RowDispatch.msg,RowDispatch.used,
   RowDispatch.row_pointer,RowDispatch.row_length,RowDispatch.address;
 rewrite L,P,O;repeat rewrite (load_ext _ u s _ (fun _ _=>M _));split;[reflexivity|intro;now rewrite M].
Qed.

Lemma pushed_same s u next : Calls.slot u=Calls.slot s -> (forall a,byte u a=byte s a) ->
 forall a,byte (pushed u next) a=byte (pushed s next) a.
Proof.
 intros Slot M a;unfold pushed,byte;cbn [mem with_mem];rewrite Slot;unfold write_mem.
 destruct (_ && _)%bool;[reflexivity|apply M].
Qed.

(* The CALL stores its return address before the loader dereferences the
   pointer and length arrays. Use the memory actually visible after PUSH. *)
Definition reads s next x :=
 within (reg s R11) 64 x || MixedRows.permitted_data (pushed s next) x || within (Calls.slot s) 8 x.

Lemma same_data s u : (forall a,byte u a=byte s a) -> reg u R11=reg s R11 -> reg u R9=reg s R9 -> reg u R8=reg s R8 ->
 forall x,MixedRows.permitted_data u x=MixedRows.permitted_data s x.
Proof.
 intros M L P O x;unfold MixedRows.permitted_data;induction (seq 0 8) as [|j js IH];[reflexivity|].
 cbn [existsb];rewrite IH;unfold RowDispatch.reads,RowDispatch.msg,RowDispatch.used,
    RowDispatch.row_pointer,RowDispatch.row_length,RowDispatch.address.
 now rewrite L,P,O,!(load_ext _ u s _ (fun _ _=>M _)).
Qed.

Lemma same_reads s u next : Calls.slot u=Calls.slot s -> (forall a,byte (pushed u next) a=byte (pushed s next) a) ->
 reg u R11=reg s R11 -> reg u R9=reg s R9 -> reg u R8=reg s R8 ->
 forall x,reads u next x=reads s next x.
Proof.
 intros Slot M L P O x;unfold reads;now rewrite L,Slot,(same_data _ _ M L P O).
Qed.

Theorem call_return code site back origin s : linked code site back -> RowLoader.native code ->
 loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat site) -> 8<=reg s RSP ->
 (forall i,(i<length code)%nat -> writable (stack_policy s) (origin+Z.of_nat i)=false) ->
 reg s R11+64<=2^64 -> reg s R8+64<2^64 ->
 (forall j,(j<8)%nat -> MixedRows.fits (pushed s (origin+Z.of_nat back)) j) ->
 exists n t, RowDispatch.Guard.run (RowDispatch.permissions code origin (reads s (origin+Z.of_nat back))) (stack_policy s) n s=Some t /\ returned origin back s t.
Proof.
 intros [Room [Width Bytes]] Loader Map Lo Hi PC Stack Protect L O Bounds.
 set (next:=origin+Z.of_nat back). set (target:=origin+Z.of_nat rows).
 set (child:=Calls.enter s next target). set (pol:=stack_policy s).
 assert (IP:rip s=origin+Z.of_nat site) by (rewrite PC;apply w64_small;lia).
 assert (Push:step pol s=Some child).
 { unfold child;replace target with (next+(Z.of_nat rows-Z.of_nat back)) by (unfold target,next;ring).
   apply Calls.direct.
   - rewrite (step_loaded _ _ _ _ _ _ _ Map IP Bytes ltac:(lia)),IP;unfold next;f_equal;lia.
   - unfold pol,stack_policy,State.permitted;apply forallb_forall;intros i I;apply in_seq in I.
     unfold within;apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia. }
 assert (One:run pol 1 s=Some child) by (cbn [run];now rewrite Push).
 assert (MapChild:loaded child origin code) by (eapply Images.loaded_after;eassumption).
 assert (Slot:Calls.slot s=reg s RSP-8) by (unfold Calls.slot;apply w64_small;pose proof (reg_range s RSP);lia).
 assert (Top:reg child RSP=reg s RSP-8) by (unfold child;now rewrite Calls.stack_pointer).
 assert (Args:forall j,(MixedRows.fits child j <-> MixedRows.fits (pushed s next) j) /\
   forall i,RowDispatch.row child j i=RowDispatch.row (pushed s next) j i).
 { apply inputs;try reflexivity. }
 destruct (Loader origin child MapChild Lo Hi eq_refl L O ltac:(rewrite Top;pose proof(reg_range s RSP);lia)
   ltac:(intros j J;apply (Args j),Bounds,J)) as (n & t & Run & Back & SP & Off & M & G & V & Rows).
 set (perm:=RowDispatch.permissions code origin (reads s next)).
 assert (Checked:RowDispatch.Guard.step perm pol s=Some child).
 { unfold perm,RowDispatch.permissions;rewrite (in_image _ _ _ _ _ _ _ _ Lo Hi Map IP Bytes ltac:(lia) eq_refl).
   rewrite (step_loaded _ _ _ _ _ _ _ Map IP Bytes ltac:(lia)) in Push;exact Push. }
 exists (S n),t;split.
 - cbn [RowDispatch.Guard.run];fold next perm pol;rewrite Checked.
   eapply (run_weaken (RowDispatch.permissions code origin (RowLoader.readable child)) perm CoreTail.no_stores pol);
     [intros x Bad;discriminate Bad|intros x X;exact X| |exact Run].
   intros x H;change (RowLoader.readable child x=true) in H;change (reads s next x=true).
   unfold RowLoader.readable,RowReturn.read_set in H;unfold reads.
   change (reg child R11) with (reg s R11) in H.
   assert (Sp:reg child RSP=Calls.slot s) by apply Calls.stack_pointer.
   assert (RowReads:MixedRows.permitted_data child x=MixedRows.permitted_data (pushed s next) x).
   { apply same_data;reflexivity. }
   rewrite RowReads,Sp in H;now rewrite orb_assoc in H.
 - unfold returned;fold next;split.
   + rewrite Back;unfold child;rewrite Calls.stack_pointer,Calls.stack_word;apply w64_small;unfold next;lia.
   + split;[rewrite SP,Top;replace (reg s RSP-8+8) with (reg s RSP) by ring;apply w64_small,reg_range|].
     split;[exact Off|split;[exact M|split]].
     * intros g Saved A B;rewrite G by assumption;apply Calls.argument,B.
     * split;[apply V|intros j i J I;rewrite Rows by assumption;apply (Args j)].
Qed.
