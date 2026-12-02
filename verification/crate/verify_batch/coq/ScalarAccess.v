(* From the preparation entry through S recoding, the only external data
   loads are the high halves of the signatures selected for this window. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.WordBounds.
From Machine.core Require State Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess BlockWalk Policy Reads.
From Ed25519Simd.VerifyBatch Require Import Return BatchScalar.
From Ed25519Simd.VerifyBatch Require ScalarReject BatchWindow.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition wrappers pol:=match pol with
 | Equations.Zip215=>[(PrepareNative.common,PrepareChunk.CommonBytes.symbol_bytes)] end.
Definition glue pol bias e:=G.Permissions (BlockAccess.image_byte bias (wrappers pol))
 (Permissions.within (Rows.frame e+576) 64).

Section Window.
Context {window:BatchWindow.t}.
Definition callee pol bias e:=let top:=common_top pol e in
 G.Permissions (Permissions.within (bias+PrepareNative.scalar) scalar_size)
 (fun x=>Permissions.within (top-104) 64 x ||
    existsb (fun j=>Permissions.within (ScalarReject.sig_ptr e (BatchWindow.row e j)+32) 32 x) (seq 0 8) ||
    Permissions.within (bias+SignatureScalar.OrderBytes.address) 32 x || Permissions.within (top-112) 8 x).
Definition permissions pol bias e:=Permissions.join (glue pol bias e) (callee pol bias e).

End Window.

