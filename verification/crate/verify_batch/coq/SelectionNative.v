(* Window selection on the core machine.

   At the Choose label R12 holds the number of descriptors left and RBX the
   first of them. A full window (eight or more) records the count 8 and
   leaves RBX on the caller's rows. A short window records its count, copies
   eight padded rows into the frame with the loop of [TailCopyNative], and
   leaves RBX on that copy. Either way one checked run reaches the Stage
   label, and the same theorem gives the values, the confinement of the
   stores and the operand reads. [ChunkStaging.checked_frame] enters this
   run from its cursor and continues on the cursor it hands back. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions Policy.
From Ed25519Simd.VerifyBatch Require Image TailCopyNative.
Import ListNotations. Local Open Scope Z_scope.

Definition block n off : list instruction :=
 match decode_block n [(0,Image.local_code)] off with Some ops=>ops | None=>[] end.
Definition choose_code := Eval vm_compute in block 2 56.
Definition full_code := Eval vm_compute in block 2 66.
Definition tail_code := Eval vm_compute in block 7 610.
Definition done_code := Eval vm_compute in block 1 679.
Record bound text : Prop := Bound {
 at_choose : decode_block 2 [(0,text)] 56=Some choose_code;
 at_full : decode_block 2 [(0,text)] 66=Some full_code;
 at_tail : decode_block 7 [(0,text)] 610=Some tail_code;
 at_loop : TailCopyNative.bound text;
 at_done : decode_block 1 [(0,text)] 679=Some done_code
}.
Lemma linked pc address text : Image.matches pc address text -> bound text.
Proof. intro M;split;try (destruct M as [<- _];reflexivity);exact (TailCopyNative.linked _ _ _ M). Qed.

(* Instructions from Choose to Stage. *)
Definition steps n := if (n<?8)%nat then 90%nat else 4%nat.

Section Selection.
Variables (perm:G.permissions) (pol:policy) (o:Z) (text:list Z) (frame base:Z) (n:nat).
Hypotheses (code:bound text) (fit:0<=o /\ o+Z.of_nat(length text)<=2^64)
 (ro:forall j,(j<length text)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch_ok:forall j,(j<length text)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (read_ok:forall x,base<=x<base+40*Z.of_nat(Nat.min n 8) -> G.readable perm x=true)
 (write_ok:forall x,frame<=x<frame+936 -> writable pol x=true)
 (live:(0<n)%nat) (source_fit:0<=base /\ base+40*Z.of_nat n<=2^64)
 (frame_fit:0<=frame /\ frame+960<=2^64)
 (rows_apart:base+40*Z.of_nat n<=frame \/ frame+960<=base).

Record selected (c t:state) : Prop := Selected {
 left : reg t R12=Z.of_nat(n-8);
 rows_at : reg t RBX=if (n<?8)%nat then frame else base;
 kept : forall r,r<>RAX -> r<>RCX -> r<>RSI -> r<>RDI -> r<>RBX -> r<>R12 -> reg t r=reg c r;
 count_slot : load 8 t (frame+928)=Z.of_nat(Nat.min n 8);
 rows : forall j k,(j<8)%nat -> 0<=k<40 ->
   byte t (reg t RBX+40*Z.of_nat j+k)=byte c (base+40*Z.of_nat(Nat.min j (n-1))+k);
 outside : forall x,x<frame \/ frame+936<=x -> byte t x=byte c x
}.

Theorem choose c : loaded c o text -> rip c=w64(o+56) ->
 reg c RSP=frame -> reg c RBX=base -> reg c R12=Z.of_nat n ->
 exists t,G.run perm pol (steps n) c=Some t /\ rip t=w64(o+82) /\ selected c t.
Proof.
 intros Map PC SP BX Count;unfold steps;destruct (Nat.ltb_spec n 8) as [Short|Full].
 - change 90%nat with (2+(7+(80+1)))%nat.
   symbolic_then Map fit ro fetch_ok (at_choose _ code).
   intros Run1 Map1.
   symbolic_then Map1 fit ro fetch_ok (at_tail _ code).
   intros Run2 Map2.
   eapply run_seq.
   { destruct (TailCopyNative.copied perm o text frame base (Z.of_nat n) (at_loop _ code) fit fetch_ok
       ltac:(intros x X;apply read_ok;lia) ltac:(lia) ltac:(lia) ltac:(lia)
       ltac:(intros j J X;pose proof (write_ok (o+Z.of_nat j) ltac:(lia)) as Hit;rewrite (ro j J) in Hit;discriminate)
       ltac:(lia) _ Map2)
       as (u & Loop & Facts).
     - sym_eval;reflexivity.
     - unfold TailCopyNative.held,TailCopyNative.source,TailCopyNative.last;repeat split;sym_eval;lia.
     - exists u;split;[|exact Facts].
       eapply Permissions.run_weaken;[| | |exact Loop];[|auto|auto].
       intros x X;apply write_ok;apply Permissions.within_spec in X;lia. }
   intros u Loop (End & (BX8 & CX8 & SI8 & DI8) & Kept & Rows & Out).
   symbolic (run_loaded _ _ _ _ _ _ _ Loop Map2 ro) fit ro fetch_ok (at_done _ code).
   unfold TailCopyNative.kept in Kept;split.
   + sym_eval;rewrite Kept by discriminate;sym_eval;lia.
   + sym_eval;now rewrite (proj2 (Nat.ltb_lt n 8) Short).
   + intros r AX CX SI DI BX' R12';sym_eval;rewrite Kept by assumption;sym_eval;reflexivity.
   + sym_eval;rewrite (load_ext 8 u _ (frame+928) (fun i I=>Out (frame+928+Z.of_nat i) ltac:(lia)));sym_eval;lia.
   + intros j k J K;sym_eval;rewrite Rows by assumption;unfold TailCopyNative.source;sym_eval;f_equal;lia.
   + intros x X;sym_eval;rewrite Out by lia;sym_eval;reflexivity.
 - change 4%nat with (2+2)%nat.
   symbolic_then Map fit ro fetch_ok (at_choose _ code).
   intros Run1 Map1.
   symbolic Map1 fit ro fetch_ok (at_full _ code).
   split.
   + sym_eval;lia.
   + sym_eval;now rewrite (proj2 (Nat.ltb_ge n 8) Full).
   + intros r AX CX SI DI BX' R12';sym_eval;reflexivity.
   + sym_eval;lia.
   + intros j k J K;sym_eval;f_equal;lia.
   + intros x X;sym_eval;reflexivity.
Qed.
End Selection.
