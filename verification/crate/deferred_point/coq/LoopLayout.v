(* Symbol-relative offsets used to check the linked loop and its two calls. *)
From Coq Require Import ZArith.

Notation loop_init := 812%Z (only parsing).
Notation round_entry := 818%Z (only parsing).
Notation stage_return := 843%Z (only parsing).
Notation flag_offset := 857%Z (only parsing).
Notation step_call := 860%Z (only parsing).
Notation step_return := 865%Z (only parsing).
Notation loop_exit := 870%Z (only parsing).
Notation text_size := 885%Z (only parsing).
Notation stage_distance := 3611%Z (only parsing).
Notation step_distance := 961%Z (only parsing).
