(* After the key-table call the common preparation publishes eight table
   pointers and eight eligibility bytes for its caller, restores five
   registers and returns with EAX = 1. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions.
From Ed25519Simd.PrepareChunk Require CommonBytes Caller.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=CommonBytes.symbol_bytes.

Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition outputs := Eval vm_compute in block 181 13.
Definition epilogue := Eval vm_compute in block 256 7.
Definition reject := Eval vm_compute in block 254 8.
Lemma blocks : decode_block 13 [(0,code)] 181=Some outputs /\ decode_block 7 [(0,code)] 256=Some epilogue /\
 decode_block 8 [(0,code)] 254=Some reject.
Proof. vm_compute;repeat split;reflexivity. Qed.

From Machine.core.theory Require Octets.
Lemma packed_byte g j : (forall i,(i<8)%nat -> 0<=g i<256) -> (j<8)%nat ->
 byte_of (w64 (word_of_bytes g)) (Z.of_nat j)=g j.
Proof.
 intros B J;change (word_of_bytes g) with (Octets.pack g 0 8).
 pose proof (Octets.pack_bound g 0 8 ltac:(intros;apply B;lia)) as R;change (256^Z.of_nat 8) with (2^64) in R.
 rewrite w64_small by lia;apply (Octets.pack_at g 0 8 j);[intros;apply B;lia|exact J].
Qed.
Lemma abs_bound x : 0<=x<256 -> 0<=abs_byte x<256.
Proof. unfold abs_byte;destruct (Z.ltb_spec x 128);lia. Qed.
(* VPMOVM2B and VPABSB turn mask bits into bytes 0 and 1. *)
Lemma mask_bytes (f:nat->bool) j : (j<8)%nat ->
 byte_of (w64 (word_of_bytes (fun i=>abs_byte (byte_of (w64 (word_of_bytes (fun i0=>if f i0 then 255 else 0))) (Z.of_nat i)))))
   (Z.of_nat j)=Z.b2z (f j).
Proof.
 intros J;assert (Inner:forall i,(i<8)%nat -> byte_of (w64 (word_of_bytes (fun i0=>if f i0 then 255 else 0))) (Z.of_nat i)=
   if f i then 255 else 0) by (intros i I;apply packed_byte;[intros k K;destruct (f k);lia|exact I]).
 rewrite packed_byte by (exact J || (intros i I;rewrite Inner by exact I;apply abs_bound;destruct (f i);lia)).
 rewrite Inner by exact J;destruct (f j);reflexivity.
Qed.

Section Publish.
Variables (perm:G.permissions) (pol:policy) (o top dst:Z).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (frame:104<=top /\ top+8<2^64) (rows:0<=dst /\ dst+72<=2^64)
 (literal:forall x,o+270<=x<o+286 -> G.readable perm x=true)
 (slots:forall x,top-40<=x<top+8 -> G.readable perm x=true)
 (writes:forall x,dst<=x<dst+72 -> writable pol x=true)
 (apart:dst+72<=top-40 \/ top+8<=dst).

Lemma offsets c j : loaded c o code -> (j<8)%nat -> load 2 c (o+270+2*Z.of_nat j)=Caller.table_offset j.
Proof.
 intros Map J;replace (o+270+2*Z.of_nat j) with (o+Z.of_nat(270+2*j)) by lia.
 rewrite (load_loaded 2 c o _ code Map) by (change (length code) with 286%nat;lia).
 do 8 (destruct j as [|j];[vm_compute;reflexivity|]);lia.
Qed.

Theorem published c : loaded c o code -> rip c=w64(o+181) -> reg c RSP=top-104 -> reg c R13=dst ->
 exists t,G.run perm pol 20 c=Some t /\ rip t=load 8 c top /\ reg t RSP=top+8 /\ reg t RAX=1 /\
 reg t RBX=load 8 c (top-8) /\ reg t R12=load 8 c (top-16) /\ reg t R13=load 8 c (top-24) /\
 reg t R14=load 8 c (top-32) /\ reg t R15=load 8 c (top-40) /\ reg t RBP=reg c RBP /\
 (forall j,(j<8)%nat -> load 8 t (dst+8*Z.of_nat j)=
   if Z.testbit (reg c R15) (Z.of_nat j) then w64(reg c RBX+Caller.table_offset j) else reg c R12) /\
 (forall j,(j<8)%nat -> byte t (dst+64+Z.of_nat j)=Z.b2z (Z.testbit (reg c R14) (Z.of_nat j))) /\
 (forall x,x<dst \/ dst+72<=x -> byte t x=byte c x).
Proof.
 intros Map PC SP DST;assert (Len:Z.of_nat(length code)=286) by reflexivity.
 change 20%nat with (13+7)%nat;symbolic_then Map fit ro fetch (proj1 blocks).
 intros _ M;symbolic M fit ro fetch (proj1(proj2 blocks)).
 - intros j J;sym_eval;unfold masked,enabled,selected,vbin_lane;cbn [Nat.eqb orb];sym_eval.
   rewrite (proj2 (Nat.ltb_lt j 64)),(proj2 (Nat.ltb_lt j 16)),offsets by (assumption||lia);cbn [andb].
   destruct (Z.testbit _ _);[|apply w64_reg].
   unfold vpaddq;rewrite (w64_small (Caller.table_offset j)) by (unfold Caller.table_offset,Caller.tables_offset,Caller.table_stride;lia).
   apply w64_idem.
 - intros j J;sym_eval;replace (dst+64+Z.of_nat j-(dst+64)) with (Z.of_nat j) by ring.
   rewrite (mask_bytes _ j J);sym_eval;change (8*0+j)%nat with j.
   rewrite (proj2 (Nat.ltb_lt j 64)),(proj2 (Nat.ltb_lt j 16)) by lia;reflexivity.
 - intros x X;sym_eval;reflexivity.
Qed.

End Publish.

Section Epilogue.
Variables (perm:G.permissions) (pol:policy) (o top:Z).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (frame:104<=top /\ top+8<2^64)
 (slots:forall x,top-40<=x<top+8 -> G.readable perm x=true).

(* The common epilogue: five POPs and RET below [top]. *)
Definition restored c t := rip t=load 8 c top /\ reg t RSP=top+8 /\
 reg t RBX=load 8 c (top-8) /\ reg t R12=load 8 c (top-16) /\ reg t R13=load 8 c (top-24) /\
 reg t R14=load 8 c (top-32) /\ reg t R15=load 8 c (top-40) /\ reg t RBP=reg c RBP /\ forall x,byte t x=byte c x.
Theorem unwound c : loaded c o code -> rip c=w64(o+256) -> reg c RSP=top-104 ->
 exists t,G.run perm pol 7 c=Some t /\ restored c t /\ reg t RAX=reg c RAX.
Proof.
 intros Map PC SP;unfold restored;symbolic Map fit ro fetch (proj1(proj2 blocks)).
Qed.
(* A rejected window clears EAX before the same epilogue. *)
Theorem rejected c : loaded c o code -> rip c=w64(o+254) -> reg c RSP=top-104 ->
 exists t,G.run perm pol 8 c=Some t /\ restored c t /\ reg t RAX=0.
Proof.
 intros Map PC SP;unfold restored;symbolic Map fit ro fetch (proj2(proj2 blocks)).
Qed.
End Epilogue.
