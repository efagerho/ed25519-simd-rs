(* One window from Choose to the entry of preparation, on the core machine.

   Selection keeps the descriptor rows in place (a full window) or copies
   eight padded rows into the frame (a short window). The stage block then
   transposes the four pointer fields, copies the output indices and calls
   preparation. One checked run gives the staged frame. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions ByteRanges.
From Machine Require sym.regions.MemoryGeometry sym.regions.RegionAccess.
From Ed25519Simd.VerifyBatch Require Import Policy.
From Ed25519Simd.VerifyBatch Require Return Image ChunkRows IndexStores CallerSpills StageAccess
 SelectionNative StageNative.
Local Open Scope Z_scope.
Local Notation writable:=Return.writable.
Local Notation store_policy:=Return.store_policy.

Definition permissions o text e first n :=
 StageAccess.permissions o text (StageAccess.ranges (ChunkRows.base e first) n (Rows.frame e)).
Definition field e first n j f := descriptor (byte e) (reg e RDI) (ChunkRows.lane first n j) f.

(* The frame at the entry of preparation. *)
Record staged o delta e first n (t:state) : Prop := Staged {
 at_entry : rip t=w64(o+delta);
 stack : reg t RSP=Rows.frame e-8;
 return_slot : load 8 t (Rows.frame e-8)=w64(o+VerifyBatch.Image.offset VerifyBatch.Image.Prepared);
 matrix : forall j,(j<8)%nat -> load 8 t (Rows.frame e+512+8*Z.of_nat j)=field e first n j 0 /\
   load 8 t (Rows.frame e+576+8*Z.of_nat j)=field e first n j 8 /\
   load 8 t (Rows.frame e+640+8*Z.of_nat j)=field e first n j 16 /\
   load 8 t (Rows.frame e+704+8*Z.of_nat j)=field e first n j 24;
 metadata : IndexStores.metadata (Rows.frame e) (ChunkRows.active n) (fun j=>field e first n j 32) (byte t);
 arguments : reg t RSI=Rows.frame e+512 /\ reg t RCX=Rows.frame e+768 /\ reg t RDI=Return.scratch e /\
   reg t RDX=reg e R8;
 context : reg t R15=Return.scratch e /\ reg t R13=reg e RSI /\ reg t R14=Return.output e;
 frame_pointer : reg t RBP=reg e RBP;
 remaining : reg t R12=Z.of_nat(n-8);
 descriptor_cursor : (8<n)%nat -> reg t RBX=ChunkRows.base e (first+8);
 spills : CallerSpills.saved e (byte t);
 tables : CallerSpills.table_arguments e (byte t);
 untouched : forall x,~writable e x -> byte t x=byte e x
}.

Section Stage.
Variables (o delta:Z) (text:list Z) (e:State.state) (first n:nat).
Hypotheses (choose:SelectionNative.bound text) (stage:StageAccess.bound text delta)
 (fit:MemoryGeometry.fits64 o (Z.of_nat(length text))) (place:Return.placement e) (rows:ChunkRows.readable e)
 (live:(0<n)%nat) (total:(first+n=Scatter.count e)%nat) (text_at:State.bytes_at (byte e) o text)
 (text_ro:forall x,o<=x<o+Z.of_nat(length text) -> ~writable e x).
Local Notation f:=(Rows.frame e).
Local Notation perm:=(permissions o text e first n).
Local Notation pol':=(store_policy e).

Theorem checked s : rip s=w64(o+VerifyBatch.Image.offset VerifyBatch.Image.Choose) -> reg s RSP=f ->
 reg s RBX=ChunkRows.base e first -> reg s R12=Z.of_nat n ->
 reg s R15=Return.scratch e -> reg s R13=reg e RSI -> reg s R14=Return.output e -> reg s RBP=reg e RBP ->
 CallerSpills.saved e (byte s) -> CallerSpills.table_arguments e (byte s) -> (forall x,~writable e x -> byte s x=byte e x) ->
 exists t,G.run perm pol' (ChunkRows.length n+42) s=Some t /\ staged o delta e first n t /\
 forall x,x<f-8 \/ f+936<=x -> byte t x=byte s x.
Proof.
 intros PC SP BX Count R15 R13 R14 BP Saved Tables Kept.
 destruct (Return.stack_ok _ place) as [[Lo Hi] _].
 pose proof(ChunkRows.bounds e first n rows live ltac:(lia)) as [RowFit Away].
 set(base:=ChunkRows.base e first) in *.
 assert (Map:loaded s o text) by (intros i I;unfold loaded;rewrite Kept by (apply text_ro;lia);apply text_at,I).
 assert (RO:forall j,(j<length text)%nat -> State.writable pol' (o+Z.of_nat j)=false).
 { intros j J;apply not_true_is_false;intro W;apply (text_ro (o+Z.of_nat j));[lia|apply Return.store_policy_spec,W]. }
 assert (X:forall j,(j<length text)%nat -> G.executable perm (o+Z.of_nat j)=true) by (intros j J;apply Permissions.within_spec;lia).
 assert (Stack:forall x,f-8<=x<f+936 -> State.writable pol' x=true).
 { intros x Xx;apply Return.store_policy_spec;left;unfold Return.span,Rows.frame,Return.sp in *;lia. }
 assert (Region:forall a size x,In (a,size) (StageAccess.ranges base n f) -> a<=x<a+size -> G.readable perm x=true).
 { intros a size x I Xx;change (RegionAccess.in_regions (StageAccess.ranges base n f) x=true).
   eapply RegionAccess.byte_region;[exact I|exact Xx]. }
 (* Selection. *)
 destruct (SelectionNative.choose perm pol' o text f base n choose fit RO X
   ltac:(intros x Xx;apply (Region base (40*Z.of_nat(Nat.min n 8)));[left;reflexivity|lia])
   ltac:(intros x Xx;apply Stack;lia) live ltac:(unfold MemoryGeometry.fits64 in RowFit;lia)
   ltac:(unfold Rows.frame,Return.sp in *;lia) ltac:(unfold ByteRanges.disjoint in Away;lia) s Map PC SP BX Count)
   as (t1 & Run1 & PC1 & Sel).
 destruct Sel as [Left RowsAt Kept1 Slot RowsCopy Rest].
 assert (S:ChunkRows.selected e first n s t1).
 { constructor.
   - repeat split;rewrite Kept1 by discriminate;assumption.
   - exact Left.
   - rewrite RowsAt;destruct (n<?8)%nat eqn:Short;[|apply Nat.ltb_ge in Short];
       (split;[unfold MemoryGeometry.fits64,Rows.frame,Return.sp in *;lia|unfold IndexStores.allowed_inputs,ByteRanges.disjoint in *;lia]).
   - exact Slot.
   - intros x Xx;apply Rest;lia.
   - intros j k J K;rewrite RowsCopy by assumption.
     replace (ChunkRows.base e (ChunkRows.lane first n j)) with (base+40*Z.of_nat (Nat.min j (n-1)))
       by (unfold base,ChunkRows.base,ChunkRows.lane;rewrite Nat2Z.inj_add;ring).
     apply Kept;intro W;destruct rows as [_ Borrowed];apply (Borrowed (base+40*Z.of_nat (Nat.min j (n-1))+k));
       [unfold base,ChunkRows.base in *;lia|exact W].
   - intros Full;rewrite RowsAt;now rewrite (proj2 (Nat.ltb_ge n 8) Full).
   - intros Short;rewrite RowsAt;now rewrite (proj2 (Nat.ltb_lt n 8) Short). }
 pose proof (ChunkRows.selected_word _ _ _ _ _ S) as Fields.
 destruct (ChunkRows.row_area _ _ _ _ _ S) as [Fits Apart].
 set (rbx:=reg t1 RBX) in *.
 assert (ReadRows:forall x,rbx<=x<rbx+320 -> G.readable perm x=true).
 { intros x Xx;unfold rbx in *;rewrite RowsAt in Xx;destruct (Nat.ltb_spec n 8) as [Short|Full].
   - apply (Region f 320);[right;right;left;now rewrite (proj2 (Nat.ltb_lt n 8) Short)|lia].
   - apply (Region base (40*Z.of_nat(Nat.min n 8)));[left;reflexivity|rewrite Nat.min_r by lia;lia]. }
 assert (RowsApart:rbx+320<=f-8 \/ f<=rbx /\ rbx+320<=f+512 \/ f+960<=rbx).
 { unfold rbx in *;rewrite RowsAt;destruct (Nat.ltb_spec n 8) as [Short|Full];[right;left;unfold Rows.frame in *;lia|].
   destruct (Z_le_dec (base+320) (f-8));[left;exact l|];destruct (Z_le_dec (f+960) base);[right;right;exact l|exfalso].
   destruct rows as [_ Borrowed];set (x:=Z.max base (f-8)).
   apply (Borrowed x);[unfold x,base,ChunkRows.base in *;lia|].
   left;unfold Return.span,x,Rows.frame,Return.sp in *;lia. }
 (* Stage. *)
 destruct (StageNative.staged perm pol' o text delta f rbx stage fit RO X ReadRows
   ltac:(intros x Xx;apply (Region (f+936) 8);[right;left;reflexivity|lia])
   ltac:(intros x Xx;apply Stack;lia) ltac:(intros x Xx;apply Stack;lia) ltac:(intros x Xx;apply Stack;lia)
   ltac:(unfold Rows.frame,Return.sp in *;lia) ltac:(unfold MemoryGeometry.fits64 in Fits;lia)
   RowsApart t1 (run_loaded _ _ _ _ _ _ _ Run1 Map RO) PC1 ltac:(rewrite Kept1 by discriminate;exact SP) eq_refl)
   as (t & Run2 & PC2 & SP2 & Ret2 & BX2 & DI2 & SI2 & DX2 & CX2 & Kept2 & Matrix & Index & Bytes2).
 exists t;split;[exact (Permissions.run_append _ _ _ _ _ _ _ Run1 Run2)|].
 assert (Above:forall x,x<f-8 \/ f+936<=x -> byte t x=byte s x).
 { intros x Xx;rewrite Bytes2 by lia;apply Rest;lia. }
 assert (Same:forall g,g<>RAX -> g<>RBX -> g<>RCX -> g<>RDX -> g<>RSI -> g<>RDI -> g<>RSP -> g<>R12 -> reg t g=reg s g).
 { intros g;intros;rewrite Kept2 by assumption;apply Kept1;assumption. }
 split;[|exact Above].
 constructor.
 - exact PC2.
 - exact SP2.
 - exact Ret2.
 - intros j J;destruct (Matrix j J) as (M0 & M8 & M16 & M24).
   assert (FF:forall off,0<=off<=32 -> load 8 t1 (rbx+40*Z.of_nat j+off)=field e first n j off).
   { intros off Off;rewrite (Fields j off J Off);reflexivity. }
   rewrite M0,M8,M16,M24,<-!FF by lia;rewrite Z.add_0_r;repeat split.
 - split.
   + unfold ChunkRows.active;change (ByteRanges.read_word (byte t)) with (load 8 t);rewrite <-Slot;apply load_ext;intros k K;rewrite Bytes2 by lia;reflexivity.
   + intros j J;unfold IndexStores.index_slot;change (ByteRanges.read_word (byte t)) with (load 8 t).
     rewrite Index by exact J;rewrite (Fields j 32 J ltac:(lia));reflexivity.
 - split;[exact SI2|split;[exact CX2|split;[rewrite DI2,Kept1 by discriminate;exact R15|]]].
   rewrite DX2;destruct Tables as [T8 _];rewrite <-T8;change (ByteRanges.read_word (byte s)) with (load 8 s).
   apply load_ext;intros k K;apply Rest;lia.
 - repeat split;rewrite Same by discriminate;assumption.
 - rewrite Same by discriminate;exact BP.
 - rewrite Kept2 by discriminate;exact Left.
 - intros More;rewrite BX2,RowsAt,(proj2 (Nat.ltb_ge n 8) ltac:(lia)).
   rewrite w64_small by (unfold MemoryGeometry.fits64 in RowFit;lia);unfold base,ChunkRows.base;rewrite Nat2Z.inj_add;ring.
 - intros x Xx;rewrite Above by (unfold Rows.frame,Return.sp in *;lia);apply Saved,Xx.
 - destruct Tables as [T8 T9];split;change (ByteRanges.read_word (byte t)) with (load 8 t);
     change (ByteRanges.read_word (byte s)) with (load 8 s) in T8,T9;[rewrite <-T8|rewrite <-T9];
     apply load_ext;intros k K;apply Above;lia.
 - intros x Xx;rewrite (run_outside _ _ _ _ _ (Permissions.run_append _ _ _ _ _ _ _ Run1 Run2) x);[apply Kept,Xx|].
   apply not_true_is_false;intro W;apply Xx,Return.store_policy_spec,W.
Qed.
End Stage.
