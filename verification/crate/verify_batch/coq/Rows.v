From Coq Require Import ZArith.
From Machine Require Import sym.cursors.LinkedCalls.
Local Open Scope Z_scope.

Definition frame e := regs e 4%nat - 1000. (* five pushes followed by sub rsp,960 *)
