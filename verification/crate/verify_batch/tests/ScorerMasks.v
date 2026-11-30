(* Check each scorer against the physical RAX mask after its callee returns.
   The incoming opmasks are universally quantified at the actual CALL. *)
From Coq Require Import ZArith.
From Machine.core Require State Access.
From Machine Require sym.cursors.Related.
From Curve25519.group Require Affine.
From Ed25519Simd.VerifyBatch Require Import Policy Audit.
From Ed25519Simd.VerifyBatch Require ZipTorsion.
Local Open Scope Z_scope.

Section Masks.
Context {window:BatchWindow.t}.

Lemma zip_return_mask bias pc e caller p bank s :
 LoadedImage.environment Zip215 bias e ->
 ZipTorsionCall.called bias pc e caller p -> cursor_at e p bank s ->
 exists n t,Access.run (ZipTorsion.permissions bias s) (Return.store_policy e) n s=Some t /\
 forall j,(j<8)%nat -> HashLayout.eligible Zip215 e j ->
 (Z.testbit (State.reg t State.RAX) (Z.of_nat j)=true <-> signature_accepts Zip215 (HashLayout.row e j)).
Proof.
 intros Site Call Start.
 destruct (ZipTorsion.checked _ _ _ _ _ _ _ Site Call Start)
   as (n & t & q & Run & [_ [W [_ R]]] & End).
 exists n,t;split;[exact Run|]. rewrite (Related.rd_reg _ _ _ _ W R).
 exact (ZipTorsion.accepts _ _ _ _ _ End).
Qed.

End Masks.

From Coq Require Import List Bool.
From Machine.core Require Bits.
From Machine.core.theory Require BlockAccess ImageMemory.
Import ListNotations.

From Ed25519Simd.VerifyBatch Require ScoreTailAccess RejectedBatch.

(* Check the surviving mask and each stack slot on the jump to scatter. *)
Local Definition frame:=ScoreFrame.top RejectedBatch.initial-8.
Local Definition unwind pol off n missing:=
 let base:=ScoreSetup.callee pol in let image:=[(base,ScoreSetup.code pol)] in
 let s:=State.State (base+off)
   (fun r=>match r with State.RBP=>frame | State.RAX=>150
                         | State.R12=>60 | _=>0 end)
   (fun _ _=>0) (fun _ _=>false) None None
   (ImageMemory.contents image (fun x=>Bits.byte_of (1+(x-frame+40)/8) ((x-frame+40) mod 8))) in
 let grant:=ScoreTailAccess.permissions pol 0 RejectedBatch.initial in
 Access.run (Access.Permissions (Access.executable grant)
   (fun x=>Access.readable grant x && negb (x=?frame-40+missing))) (State.Policy (fun _=>false)) n s.

Local Definition scatter_jump pol off n mask:=
 (match unwind pol off n 48 with Some t=>(State.rip t=?Zip215.ScatterBytes.address) &&
  (State.reg t State.RAX=?mask) && (State.reg t State.RSP=?frame+8) &&
  (State.reg t State.R15=?1) && (State.reg t State.RBP=?6) | None=>false end)=true /\
 Forall (fun last=>unwind pol off n last=None) [7;15;23;31;39;47].

Local Ltac check_jump :=
 unfold scatter_jump;split;[vm_compute;reflexivity|repeat (constructor;[vm_compute;reflexivity|]);constructor].

Example scorer_publication : scatter_jump Zip215 62 12 20.
Proof. check_jump. Qed.
