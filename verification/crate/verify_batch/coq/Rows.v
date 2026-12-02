From Coq Require Import ZArith.
From Machine.core Require Import State.
Local Open Scope Z_scope.

Definition frame e := reg e RSP - 1000. (* five pushes followed by sub rsp,960 *)
