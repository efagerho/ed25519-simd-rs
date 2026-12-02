(* The permissions of a live window from the SHA-512 call through the window
   decision: SHA's data, the scorer's arguments, the scorer, scatter and the
   exit. *)
From Coq Require Import List ZArith.
From Machine.core.theory Require Permissions.
From Ed25519Simd.VerifyBatch Require Import Audit.
From Ed25519Simd.VerifyBatch Require HashAccess ScoreArgumentAccess ScoreBodyCore ScorePublishCore.
Local Open Scope Z_scope.

Section Call.
Context {window:BatchWindow.t}.
Variables (pol:Ed25519.Equations.policy) (bias pc:Z) (text:list Z) (e:State.state).
Definition publication_permissions on:=Permissions.join (HashAccess.permissions bias e on)
 (Permissions.join (ScoreArgumentAccess.permissions (bias+pc) text (Rows.frame e))
    (ScorePublishCore.permissions (ScoreBodyCore.permissions pol bias e) bias pc text e)).
End Call.
