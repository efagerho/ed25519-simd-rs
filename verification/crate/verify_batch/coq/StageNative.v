(* The stage block of the batch wrapper, on the core machine.

   From the Stage label RBX addresses eight 40-byte rows. The block
   transposes their first four qwords into four pointer rows of the frame,
   copies the eight output indices into the scatter record, advances RBX by
   the eight rows and calls preparation. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions.
From Ed25519Simd.VerifyBatch Require Image StageAccess.
Import ListNotations. Local Open Scope Z_scope.

(* Closed lane and register indices, as decided by the case split. *)
Ltac closed := repeat match goal with
 | |- context [lane ?s ?z ?i] =>
     let z' := eval vm_compute in z in let i' := eval vm_compute in i in progress change (lane s z i) with (lane s z' i')
 | |- context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in progress change (Z.of_nat n) with v
 end.

Section Stage.
Variables (perm:G.permissions) (pol:policy) (o:Z) (text:list Z) (delta frame base:Z).
Hypotheses (code:StageAccess.bound text delta) (fit:0<=o /\ o+Z.of_nat(length text)<=2^64)
 (ro:forall j,(j<length text)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch_ok:forall j,(j<length text)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (read_rows:forall x,base<=x<base+320 -> G.readable perm x=true)
 (read_table:forall x,frame+936<=x<frame+944 -> G.readable perm x=true)
 (write_ret:forall x,frame-8<=x<frame -> writable pol x=true)
 (write_matrix:forall x,frame+512<=x<frame+768 -> writable pol x=true)
 (write_indices:forall x,frame+864<=x<frame+928 -> writable pol x=true)
 (frame_fit:8<=frame /\ frame+960<=2^64) (rows_fit:0<=base /\ base+320<=2^64)
 (rows_apart:base+320<=frame-8 \/ frame<=base /\ base+320<=frame+512 \/ frame+960<=base).

Definition kept c t := forall r,r<>RAX -> r<>RBX -> r<>RCX -> r<>RDX -> r<>RSI -> r<>RDI -> r<>RSP -> reg t r=reg c r.

Theorem staged c : loaded c o text -> rip c=w64(o+82) -> reg c RSP=frame -> reg c RBX=base ->
 exists t,G.run perm pol 42 c=Some t /\ rip t=w64(o+delta) /\ reg t RSP=frame-8 /\
 load 8 t (frame-8)=w64(o+385) /\ reg t RBX=w64(base+320) /\ reg t RDI=reg c R15 /\ reg t RSI=frame+512 /\
 reg t RDX=load 8 c (frame+936) /\ reg t RCX=frame+768 /\ kept c t /\
 (forall j,(j<8)%nat -> load 8 t (frame+512+8*Z.of_nat j)=load 8 c (base+40*Z.of_nat j) /\
   load 8 t (frame+576+8*Z.of_nat j)=load 8 c (base+40*Z.of_nat j+8) /\
   load 8 t (frame+640+8*Z.of_nat j)=load 8 c (base+40*Z.of_nat j+16) /\
   load 8 t (frame+704+8*Z.of_nat j)=load 8 c (base+40*Z.of_nat j+24)) /\
 (forall j,(j<8)%nat -> load 8 t (frame+864+8*Z.of_nat j)=load 8 c (base+40*Z.of_nat j+32)) /\
 (forall x,x<frame-8 \/ frame<=x<frame+512 \/ frame+768<=x<frame+864 \/ frame+928<=x -> byte t x=byte c x).
Proof.
 intros Map PC SP BX.
 symbolic Map fit ro fetch_ok code.
 - change (Image.offset Image.Prepared) with 385;f_equal;ring.
 - intros r;intros;sym_eval;reflexivity.
 - intros j J;split;[|split;[|split]];sym_eval.
   all: destruct j as [|[|[|[|[|[|[|[|j]]]]]]]];try lia.
   all: cbv beta iota zeta delta [shuffle_source];closed;sym_eval.
   all: cbv beta iota zeta delta [unpack_source];cbn -[vload w64 load Z.add Z.mul Z.of_nat].
   all: unfold vload;rewrite ?w64_idem,?w64_load8;closed;f_equal;lia.
 - intros j J;destruct j as [|[|[|[|[|[|[|[|j]]]]]]]];try lia;closed;sym_eval;f_equal;lia.
 - intros x X;sym_eval;reflexivity.
Qed.
End Stage.
