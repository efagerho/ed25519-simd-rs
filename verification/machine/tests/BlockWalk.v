(* Two loop iterations call a helper that copies a SIMD row. The image and
   input/output are unaligned; only the output and nested return slot may be
   written. These are instruction bytes, so changing the branch displacement,
   buffer base, or nesting behavior changes the result of the test. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require BlockWalk.
Import ListNotations.
Local Open Scope Z_scope.

Module W := BlockWalk.
Definition text := flat_map encode
  [MOVri32 RCX 2; CALL 5; DEC W32 RCX; JCC CondNE true (-9); RET;
   VMOV false 1 0 false (VMem (Mem RSI None NoDisp));
   VMOVstore false (Mem RDI None NoDisp) 0 1; RET].
Definition base := 4099.
Definition entry := State base
  (fun r => match r with RSP => 2048 | RSI => 513 | RDI => 1027 | _ => 0 end)
  (fun _ _ => 0) (fun _ _ => false) None None
  (fun x => if (base <=? x) && (x <? base + Z.of_nat (length text))
            then nth (Z.to_nat (x-base)) text 0
            else if (513 <=? x) && (x <? 577) then x-512
            else if x =? 2048 then 99 else 0).
Definition allow_stack x := (2040 <=? x) && (x <? 2048).
Definition allowed := Policy (fun x => allow_stack x || ((1027 <=? x) && (x <? 1091))).
Definition observe (r : option (nat * state)) := option_map (fun '(k,s) =>
  (k, rip s, reg s RSP, reg s RCX, map (byte s) [1026;1027;1090;1091])) r.

Example nested_loop :
  observe (W.routine 8 32 allowed base [(0,text)] entry) =
  Some (14%nat,99,2056,0,[0;1;64;0]).
Proof. vm_compute. reflexivity. Qed.

Example output_not_writable :
  W.routine 8 32 (Policy allow_stack) base [(0,text)] entry = None.
Proof. vm_compute. reflexivity. Qed.

Example nested_return_is_not_the_caller :
  W.routine 2 32 allowed base [(0,text)] entry = None.
Proof. vm_compute. reflexivity. Qed.

(* A caller may itself reside in the image. An outer RET stops at the
   saved PC even when that byte would decode as another RET. *)
Definition returning (code : list Z) := State base (fun _ => 2048) (fun _ _ => 0)
  (fun _ _ => false) None None (fun x =>
    if (base <=? x) && (x <? base + Z.of_nat (length code))
    then nth (Z.to_nat (x-base)) code 0
    else if x =? 2048 then 3 else if x =? 2049 then 16 else 0).
Example caller_inside_image :
  option_map (fun '(n,s) => (n,rip s,reg s RSP)) (W.routine 1 0 State.open base [(0,[195])] (returning [195]))
  = Some (1%nat,base,2056).
Proof. vm_compute. reflexivity. Qed.

(* Both possible target bytes are valid RETs. The helper overwrites its
   return word with the address of the second one, which has the same
   observable effect as the first. The walk still rejects that wrong return. *)
Definition forged := flat_map encode [CALL 2; RET; RET;
  MOVmsi (Mem RSP None NoDisp) (base+6); RET].
Example corrupted_nested_return :
  W.routine 5 8 (Policy allow_stack) base [(0,forged)] (returning forged) = None.
Proof. vm_compute. reflexivity. Qed.

Example forged_target_is_executable :
  option_map (fun s => (rip s,reg s RSP)) (Step.run (Policy allow_stack) 4 (returning forged))
  = Some (base,2056).
Proof. vm_compute. reflexivity. Qed.

From Machine.core.theory Require RegisterCalls.
(* The direct-call certificate decodes its route with a bounded return stack.
   Replacing register arithmetic with a memory operand invalidates it. *)
Local Definition helper_image source := [(0,flat_map encode
  [CALL 1; RET; CALL 1; RET; VBIN VPADDQ 0 0 false 0 source; RET])].
Example checked_register_call_tree :
 RegisterCalls.route 5 2 (helper_image (VReg 1)) 0 []=Some(5,[]) /\
 RegisterCalls.route 5 1 (helper_image (VReg 1)) 0 []=None /\
 RegisterCalls.route 5 2 (helper_image (VMem (Mem RDI None NoDisp))) 0 []=None.
Proof. vm_compute;auto. Qed.
