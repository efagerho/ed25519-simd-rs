(* Symbol-relative offsets used to check the linked loop and its two calls. *)
From Coq Require Import ZArith.

Notation loop_init := 822%Z (only parsing).
Notation round_entry := 828%Z (only parsing).
Notation stage_return := 853%Z (only parsing).
Notation flag_offset := 867%Z (only parsing).
Notation step_call := 870%Z (only parsing).
Notation step_return := 875%Z (only parsing).
Notation loop_exit := 880%Z (only parsing).
Notation text_size := 895%Z (only parsing).
Notation stage_distance := 3637%Z (only parsing).
Notation step_distance := 987%Z (only parsing).
