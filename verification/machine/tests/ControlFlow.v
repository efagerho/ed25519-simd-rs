(* Compare the decoder's instruction boundaries and direct successors with
   an independent disassembler. A linear instruction may fall through only. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Import Bits Instr Encode Decode.
From Machine.core.theory Require BlockWalk.

Definition agrees (bytes:list Z) (expected:option instr) :=
 match decode bytes with
 | Some (n,i)=>Nat.eqb n (length bytes) &&
     match expected with
     | None=>negb (BlockWalk.transfer i)
     | Some branch=>if list_eq_dec Z.eq_dec (encode branch) (encode i) then true else false
     end
 | None=>false
 end.
