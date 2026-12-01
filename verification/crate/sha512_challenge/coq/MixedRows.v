(* Compose the eight variable-length rows. Each invocation starts on the
   state left by the preceding one, including its completed ZMM rows. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Reads Memory Program Permissions.
From Ed25519Simd.Sha512Challenge Require Import RowDispatch.
From Ed25519Simd.Sha512Challenge Require Image RowFrame CoreTail.
Import ListNotations. Local Open Scope Z_scope.

Definition at_row j := if (j<?8)%nat then Image.TailRow j else Image.TailAdvance.
Lemma next_row j : (j<8)%nat -> pos (Image.Loaded j)=pos (at_row (S j)).
Proof. do 8 (destruct j;[vm_compute;reflexivity|]);lia. Qed.

Local Opaque Image.offset Image.listing.
Definition permitted_data s x := existsb (fun j=>reads s j x) (seq 0 8).
Definition fits s j := address s R11 j+8<=2^64 /\
 (reg s R8<=row_length s j -> address s R9 j+8<=2^64 /\ msg s j+used s j<=2^64).

Record inputs (s u:state) : Prop := {
 same_memory : forall a,byte u a=byte s a;
 same_registers : forall g,RowFrame.saved g -> reg u g=reg s g
}.
Lemma input_rows s u (H:inputs s u) j :
 row_length u j=row_length s j /\ row_pointer u j=row_pointer s j /\
 address u R9 j=address s R9 j /\ address u R11 j=address s R11 j /\
 reg u R8=reg s R8.
Proof.
 destruct H as [M G]. unfold row_length,row_pointer,address.
 rewrite (G R9),(G R11),(G R8) by (repeat split;discriminate).
 rewrite !(load_ext 8 u s _ (fun _ _=>M _));auto.
Qed.

Lemma data_at s u (H:inputs s u) j :
 (forall x,reads u j x=reads s j x) /\ (fits u j <-> fits s j) /\
 forall i,row u j i=row s j i.
Proof.
 destruct (input_rows s u H j) as [L [P [A [B O]]]].
 unfold reads,fits,row,msg,used;rewrite L,P,A,B,O.
 split;[reflexivity|split;[reflexivity|intro;now rewrite (same_memory _ _ H)]].
Qed.

Record prefix s j u : Prop := {
 arguments : inputs s u;
 completed : forall h i,(h<j)%nat -> (i<64)%nat ->
   vbyte (lane u (8+h)%nat) i=row s h i;
 untouched : forall z k,((z<8)%nat \/ (8+j<=z)%nat) -> lane u z k=lane s z k
}.

Definition native code := forall origin s,
 loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(pos(Image.TailRow 0))) ->
 (forall j,(j<8)%nat -> fits s j) ->
 (forall i,(i<64)%nat -> vbyte (lane s 24) i=128) ->
 exists n t,Guard.run (permissions code origin (permitted_data s)) CoreTail.no_stores n s=Some t /\
 rip t=w64(origin+Z.of_nat(pos Image.TailAdvance)) /\ prefix s 8 t.

(* Compose either row layout with the same prefix invariant. The caller
   supplies the actual next address and the proof for one row. *)
Theorem sequence code origin s (offset:nat->nat) :
 rip s=w64(origin+Z.of_nat(offset 0%nat)) ->
 (forall j u,(j<8)%nat -> prefix s j u -> loaded u origin code ->
   rip u=w64(origin+Z.of_nat(offset j)) ->
   exists m v,Guard.run (permissions code origin (reads u j)) CoreTail.no_stores m u=Some v /\
   rip v=w64(origin+Z.of_nat(offset (S j))) /\ RowFrame.frame (8+j)%nat u v /\
   forall i,(i<64)%nat -> vbyte (lane v (8+j)%nat) i=row u j i) ->
 loaded s origin code -> forall j,(j<=8)%nat -> exists n u,
 Guard.run (permissions code origin (permitted_data s)) CoreTail.no_stores n s=Some u /\
 rip u=w64(origin+Z.of_nat(offset j)) /\ prefix s j u.
Proof.
 intros Entry Each Map j;induction j as [|j IH];intro Bound.
 - exists 0%nat,s;split;[reflexivity|split;[exact Entry|]].
   constructor;[constructor;auto|intros;lia|auto].
 - assert (J:(j<8)%nat) by lia.
   destruct (IH ltac:(lia)) as [n [u [Run [PC Prefix]]]].
   destruct (Each j u J Prefix (loaded_after _ _ _ _ _ _ Run Map) PC)
     as [m [v [Step [End [[M G V] Bytes]]]]].
   destruct Prefix as [Args Done Kept].
   destruct (data_at s u Args j) as [Reads [_ Value]].
   exists (n+m)%nat,v;split.
   + eapply run_append;[exact Run|]. eapply run_weaken_reads;[|exact Step].
     intros x R;unfold permitted_data;apply existsb_exists;exists j.
     split;[apply in_seq;lia|now rewrite <-Reads].
   + split;[exact End|]. constructor.
     * destruct Args as [M' G'];constructor;[intro;now rewrite M,M'|intros;now rewrite G,G'].
     * intros h i H I;destruct (Nat.eq_dec h j) as [->|N].
       -- now rewrite Bytes,Value by exact I.
       -- unfold vbyte;rewrite V by lia;apply Done;lia.
     * intros z k Z;rewrite V by lia;apply Kept;lia.
Qed.

Theorem checked code : RowDispatch.native code -> native code.
Proof.
 intros Each origin s Map Lo Hi Entry Bounds Marker.
 refine (sequence code origin s (fun j=>pos(at_row j)) Entry _ Map 8%nat ltac:(lia)).
 intros j u J [Args Done Kept] MapU PC.
 unfold at_row in PC;rewrite (proj2 (Nat.ltb_lt _ _) J) in PC.
 destruct (proj2 (proj1 (proj2 (data_at _ _ Args j))) (Bounds _ J)) as [Lengths Active].
 rewrite <-next_row by exact J. apply Each;try assumption.
 intros i I;unfold vbyte;rewrite Kept by lia;apply Marker,I.
Qed.
