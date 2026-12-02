(* Each coordinate finish reads its power rows at this offset in the frame and
   returns to this decoder offset. *)
From Coq Require Import ZArith.
Local Open Scope Z_scope.

Definition power_offset (sig:bool):=if sig then 320 else 0.
Definition return_offset (sig:bool):=if sig then 222 else 190.
