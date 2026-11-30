From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.Instructions sym.masks.MaskTrace.
From Machine Require Import sym.masks.MaskPrograms.
Import ListNotations. Local Open Scope Z_scope.

(* A call after a vector spill must push its own relocated continuation.
   The helper clears EAX and returns. The outer frame then restores RBP. *)
Local Definition code:=map Op [PushBP;SetBP;SubSP 64;Vector (2%nat,Add 0 1);
 MaskTrace.Store 2 4 0;Call 5;RestoreSP;PopBP;Return;ZeroEax;Return].
Local Definition t:=program_writes 11 80 0 code 3.
Local Definition input (_ _:nat) (_:nat):=0.
Local Definition lane_register (j r:nat):=256*Z.of_nat j+Z.of_nat r.
Example symbolic_stack_writes :
 result t input lane_register=Some 0 /\
 let sites:=writes_on t input lane_register in
 map (fun w=>4216-56+stack_offset w) sites=[4208;4144;4136] /\
 map byte_count sites=[8;64;8].
Proof. vm_compute;repeat split;reflexivity. Qed.

From Machine.core Require Bits State Access.
From Machine.core.theory Require BlockAccess ImageMemory.
Local Definition run ops count :=
 let image:=[(65536,MaskTrace.bytes ops)] in
 let entry:=State.State 65536 (fun r=>match r with State.RSP=>4216|_=>0x1234 end)
   (fun r j=>lane_register j r) (fun _ _=>true) (Some false) (Some true)
   (ImageMemory.contents image (fun x=>Bits.byte_of 0xabcdef (x-4216))) in
 let frame a:=(4136<=?a)&&(a<?4216) in
 Access.run (Access.Permissions (BlockAccess.image_byte 0 image) (fun a=>(4136<=?a)&&(a<?4224)))
   (State.Policy frame) count entry.

Example returned_registers_and_flags :
 match run code 11 with
 | Some q=>State.rip q=0xabcdef /\ State.reg q State.RSP=4224 /\ State.reg q State.RBP=0x1234 /\
   State.lane q 2 7=3585 /\ State.zf q=Some true /\ State.cf q=Some false /\ State.kbit q 1 40=true /\
   State.load 8 q 4144=1 /\ State.load 8 q 4200=3585 /\ State.load 8 q 4208=0x1234 /\
   State.load 8 q 4136=65536+Z.of_nat(length(MaskTrace.bytes(firstn 6 code)))
 | None=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* Testing an all-eight-lane predicate sets neither ZF nor CF. KORTESTW
   also inspects the eight zero high bits of this qword comparison. *)
Local Definition masks:=map Op
 [CompareQ 1 0 0;TestMask 1;KmovEax 1;VZeroUpper;MaskTrace.Return].
Example all_lanes_kortestw :
 match run masks 5 with
 |Some q=>State.reg q State.RAX=255 /\ State.zf q=Some false /\ State.cf q=Some false /\
   State.kbit q 1 7=true /\ State.kbit q 1 8=false /\ State.lane q 15 6=0 /\
   State.lane q 16 6=1552
 |None=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
