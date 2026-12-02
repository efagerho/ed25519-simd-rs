(* The rejection path of a window, on the core machine: the branches into it.

   When every scalar or every point of the window fails, preparation
   returns zero through its common epilogue. The batch caller then clears
   the eight lane bytes of its scatter record and calls scatter with an
   empty mask, which writes zero at each live output index. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require Image.
Import ListNotations. Local Open Scope Z_scope.

(* Preparation: the test of the scalar mask, taken to the common epilogue
   when no scalar is canonical. *)
Definition common := CommonBytes.symbol_bytes.
Definition tested_code := Eval vm_compute in
 match decode_block 2 [(0,common)] 65 with Some ops=>ops | None=>[] end.
Lemma tested_at : decode_block 2 [(0,common)] 65=Some tested_code.
Proof. vm_compute;reflexivity. Qed.

(* The batch caller: the test of the preparation result and the scatter
   arguments. *)
Definition block n off : list instruction :=
 match decode_block n [(0,Image.local_code)] off with Some ops=>ops | None=>[] end.
Definition result_code := Eval vm_compute in block 2 385.
Definition arguments_code := Eval vm_compute in block 5 541.
Record bound text (call:Z) : Prop := Bound {
 at_result : decode_block 2 [(0,text)] 385=Some result_code;
 at_arguments : decode_block 6 [(0,text)] 541=Some (arguments_code++[(5%nat,CALL call)])
}.

Section Test.
Variables (perm:G.permissions) (pol:policy) (bias:Z).
Local Notation o:=(bias+CommonBytes.address).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length common)<=2^64)
 (ro:forall j,(j<length common)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch_ok:forall j,(j<length common)%nat -> G.executable perm (o+Z.of_nat j)=true).

Theorem tested c : loaded c o common -> rip c=w64(o+65) -> reg c RAX mod 2^32=0 ->
 exists t,G.run perm pol 2 c=Some t /\ rip t=w64(o+260) /\ (forall g,reg t g=reg c g) /\ forall x,byte t x=byte c x.
Proof.
 intros Map PC Zero;symbolic Map fit ro fetch_ok tested_at.
Qed.
End Test.

Section Dispatch.
Variables (perm:G.permissions) (pol:policy) (o:Z) (text:list Z) (call f:Z).
Hypotheses (code:bound text call) (fit:0<=o /\ o+Z.of_nat(length text)<=2^64)
 (ro:forall j,(j<length text)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch_ok:forall j,(j<length text)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (write_ret:forall x,f-8<=x<f -> writable pol x=true)
 (write_meta:forall x,f+856<=x<f+864 -> writable pol x=true)
 (frame_fit:8<=f /\ f+864<2^64).

Definition kept c t := forall g,g<>RAX -> g<>RDI -> g<>RSI -> g<>RDX -> g<>RSP -> reg t g=reg c g.

Theorem dispatch c : loaded c o text -> rip c=w64(o+385) -> reg c RAX mod 2^32=0 -> reg c RSP=f ->
 exists t,G.run perm pol 8 c=Some t /\ rip t=w64(o+574+call) /\
 reg t RDI=f+856 /\ reg t RSI=reg c R14 /\ reg t RDX=reg c R13 /\ reg t RAX=0 /\ reg t RSP=f-8 /\ kept c t /\
 load 8 t (f-8)=w64(o+574) /\ (forall k,0<=k<8 -> byte t (f+856+k)=0) /\
 (forall x,x<f-8 \/ f<=x<f+856 \/ f+864<=x -> byte t x=byte c x).
Proof.
 intros Map PC Zero SP.
 match goal with |- exists t,G.run ?p ?q 8 ?s=Some t /\ @?P t => change (exists t,G.run p q (2+6) s=Some t /\ P t) end.
 symbolic_then Map fit ro fetch_ok (at_result _ _ code).
 intros Run1 Map1.
 symbolic Map1 fit ro fetch_ok (at_arguments _ _ code).
 - intros g;intros;sym_eval;reflexivity.
 - intros k K;sym_eval;reflexivity.
 - intros x X;sym_eval;reflexivity.
Qed.
End Dispatch.
