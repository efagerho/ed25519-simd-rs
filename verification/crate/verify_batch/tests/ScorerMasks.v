(* Check the scorer against the physical RAX mask after the point check
   returns: each live output byte is the verdict of its descriptor. *)
From Coq Require Import ZArith.
From Machine.core Require State Access.
From Ed25519Simd.VerifyBatch Require Import Policy Audit.
From Ed25519Simd.VerifyBatch Require ScoreNative LadderNative ScoreAccess ScorePublishCore ScoredChunk.
Local Open Scope Z_scope.

Section Masks.
Context {window:BatchWindow.t}.

Lemma zip_return_mask bias pc text e c : caller_conditions Zip215 bias pc text e -> (0<BatchWindow.remaining e)%nat ->
 ScoreNative.entered bias pc e c ->
 exists n t m u,Access.run (ScoreAccess.permissions bias e) (Return.store_policy e) n c=Some t /\
 Access.run (ScorePublishCore.scatter_permissions bias e) (Return.store_policy e) m t=Some u /\
 ScoredChunk.outputs Zip215 e (State.byte u).
Proof.
 intros A R En;destruct (ScoreNative.scored bias pc text e A R (LadderNative.call bias pc text e A R) c En)
   as (n & t & m & u & S1 & S2 & _ & _ & _ & _ & O & _);exists n,t,m,u;auto.
Qed.

End Masks.

From Coq Require Import List Bool.
From Machine.core Require Bits.
From Machine.core.theory Require BlockAccess ImageMemory.
Import ListNotations.

From Machine.core.theory Require Permissions.
From Ed25519Simd.Zip215 Require DecodedBytes ScatterBytes.
From Ed25519Simd.VerifyBatch Require RejectedBatch.

(* Check the surviving mask and each stack slot on the jump to scatter. *)
Local Definition frame:=Rows.frame (RejectedBatch.start 0)-16.
Local Definition unwind off n missing:=
 let base:=Zip215.DecodedBytes.address in let image:=[(base,Zip215.DecodedBytes.symbol_bytes)] in
 let s:=State.State (base+off)
   (fun r=>match r with State.RBP=>frame | State.RAX=>150
                         | State.R12=>60 | _=>0 end)
   (fun _ _=>0) (fun _ _=>false) None None
   (ImageMemory.contents image (fun x=>Bits.byte_of (1+(x-frame+40)/8) ((x-frame+40) mod 8))) in
 let grant:=Access.Permissions (Permissions.within base (Z.of_nat(length Zip215.DecodedBytes.symbol_bytes)))
   (Permissions.within (frame-40) 48) in
 Access.run (Access.Permissions (Access.executable grant)
   (fun x=>Access.readable grant x && negb (x=?frame-40+missing))) (State.Policy (fun _=>false)) n s.

Local Definition scatter_jump off n mask:=
 (match unwind off n 48 with Some t=>(State.rip t=?Zip215.ScatterBytes.address) &&
  (State.reg t State.RAX=?mask) && (State.reg t State.RSP=?frame+8) &&
  (State.reg t State.R15=?1) && (State.reg t State.RBP=?6) | None=>false end)=true /\
 Forall (fun last=>unwind off n last=None) [7;15;23;31;39;47].

Local Ltac check_jump :=
 unfold scatter_jump;split;[vm_compute;reflexivity|repeat (constructor;[vm_compute;reflexivity|]);constructor].

Example scorer_publication : scatter_jump 62 12 20.
Proof. check_jump. Qed.
