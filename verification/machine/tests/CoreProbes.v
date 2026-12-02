(* The native fixtures, fetched and executed from one flat core state.
   Addresses are relocated to compare the same relative stack and buffer
   values as the native capture functions. *)
From Coq Require Import List Bool ZArith Strings.String.
From Machine Require tests.Control tests.Mixed tests.Prologue tests.Aligned
  tests.Mask tests.Filter tests.MaskedWordProbe tests.PackedRows tests.Indexed.
From Machine Require Import tests.model.Oracle.
From Machine Require sym.packing.PackedOps sym.assembly.IndexedLoad.
From Machine.core Require Import Bits State Step.
Import ListNotations. Local Open Scope Z_scope.

Definition code_base := 0x10000.
Definition frame := 0x20000.
Definition caller := 0x8000.
Definition buf (i : Z) := 0x30000 + 1024*i.
Definition inside x base size := (base <=? x) && (x <? base+size).
Definition word_bytes (f:Z->Z) d := byte_of (f (d/8)) (d mod 8).

Definition entry text seed sp gp data :=
 State code_base (fun r => match r with RSP => sp | _ => gp r end)
   (fun r j => initial_zmm seed j r) (fun _ _ => true) None None
   (fun x => if inside x code_base (Z.of_nat (List.length text))
             then nth (Z.to_nat (x-code_base)) text 0
             else if inside x sp 8 then byte_of caller (x-sp) else data x).

(* Force vector lanes once between steps. Without sharing, repeated IFMA
   and memory operands expand the same earlier lane computations exponentially
   in the Coq VM. Reads outside the cache still go to the original function. *)
Definition cache {A} n (f:nat->A) :=
  let values := map f (seq 0 n) in
  fun j => match nth_error values j with Some x => x | None => f j end.
Lemma cache_read {A} n (f:nat->A) j : cache n f j = f j.
Proof.
  unfold cache. rewrite nth_error_map. destruct (nth_error (seq 0 n) j) as [i|] eqn:E; [|reflexivity].
  apply nth_error_nth with (d:=0%nat) in E as V.
  assert ((j<n)%nat) by (rewrite <- (length_seq n 0); apply nth_error_Some; congruence).
  now rewrite seq_nth in V by assumption; subst.
Qed.
Definition cache_vectors s :=
  State (pc s) (gprs s) (cache 32 (fun r => cache 8 (vecs s r)))
    (kmasks s) (zf s) (cf s) (mem s).
Lemma cache_lane s r j : lane (cache_vectors s) r j = lane s r j.
Proof. unfold lane,cache_vectors; cbn [vecs]. now rewrite !cache_read. Qed.

Fixpoint run_to_return fuel s : option state :=
 if rip s =? caller then Some s else match fuel with
 | O => None | S n => match Step.step State.open s with
                      | Some t => run_to_return n (cache_vectors t) | None => None end end.
Definition capture text seed sp gp data (observe:state->list Z) :=
 match run_to_return 64 (entry text seed sp gp data) with
 | Some t => if reg t RSP =? sp+8 then seed :: observe t else []
 | None => [] end.
Definition words s base n := map (fun j => load 8 s (base+8*Z.of_nat j)) (seq 0 n).
Definition vectors s := flat_map (fun r => map (lane s r) (seq 0 8)) (seq 0 32).
Definition flag s := match zf s with Some b => [Z.b2z b] | None => [] end.
Definition report text (row:Z->list Z) seeds :=
 String.concat "|"%string (numbers text :: map (fun x => numbers (row x)) seeds).

Definition control is_flags :=
 let text := ProgramLayout.image (if is_flags:bool then Control.flag_probe else Control.branch_probe) in
 report text (fun seed => capture text seed frame
   (fun r => match r with RCX | RDX => seed | _ => 0 end) (fun _ => 0)
   (fun t => [reg t RAX] ++ (if is_flags then [] else [reg t RCX]) ++ flag t)).
Definition mixed :=
 let text := ProgramLayout.image Mixed.mixed_probe in let base := buf 0+8 in
 report text (fun seed => capture text seed frame
   (fun r => match r with RCX => 1+seed mod 3 | RDI => base | _ => 0 end)
   (fun x => word_bytes (fun i => initial_word seed (256+i)) (x-base))
   (fun t => [reg t RCX] ++ flag t ++ vectors t ++ words t base 24)).

Definition prologue :=
 let text := ProgramLayout.image Prologue.prologue_probe in
 let row i := buf i+8*(i+1) in
 report text (fun seed =>
   let top := frame+16*(seed mod 4) in
   let memory x := if x <? buf 0 then word_bytes (fun i => initial_word seed (264+i)) (x-top)
      else let i := (x-buf 0)/1024 in word_bytes (fun j => initial_word seed (504+32*i+j)) (x-row i) in
   capture text seed (top+1928)
     (fun r => match r with RDI => row 0+64 | RSI => row 1+64 | RDX => row 2+64 | RCX => -1 | _ => 0 end)
     memory (fun t => [reg t RAX;reg t RCX;reg t R8-top] ++ vectors t ++ words t (top-64) 248 ++
                     flat_map (fun i => words t (row i) 32) [0;1;2])).

Definition aligned :=
 let text := ProgramLayout.image Aligned.aligned_probe in
 report text (fun seed =>
   let saved := frame+1280+Aligned.padding seed in
   let memory x := if x <? buf 0 then word_bytes (fun i => initial_word seed (264+i)) (x-frame)
                   else word_bytes (fun i => initial_word seed (448+i)) (x-buf 0) in
   capture text seed (saved+8)
     (fun r => match r with RDX | RBP => seed | RDI => buf 0 | _ => 0 end)
     memory (fun t => [reg t RBP;reg t RSP-frame;reg t RSI-frame;reg t R8-frame;load 8 t saved;
                       load 8 t (frame-8)-code_base;load 8 t (frame-16)-code_base] ++
                       vectors t ++ words t frame 160 ++ words t (buf 0) 8)).

Definition mask_case text (inputs : Z->nat->nat->nat->Z) :=
 report text (fun seed =>
   let memory x := let rhs := buf 1 <=? x in let d := x-(if rhs then buf 1 else buf 0) in
      word_bytes (fun i => inputs seed (Z.to_nat (i mod 8)) (if rhs then 6 else 7)%nat (Z.to_nat (i/8))) d in
   capture text seed frame (fun r => match r with RDI => buf 0 | RSI => buf 1 | _ => 0 end)
     memory (fun t => [reg t RAX])).
Definition mask := mask_case (MaskTrace.bytes Mask.mask_probe) Mask.mask_inputs.
Definition filter := mask_case (MaskTrace.bytes Filter.filter_probe) Filter.inputs.
Definition masked_words :=
 let text := MaskedWordProbe.bytes in
 report text (fun seed => capture text seed frame (fun r=>match r with RSI=>seed|_=>buf 0 end)
   (fun x => word_bytes (fun j => MaskedWordProbe.sample seed (Z.to_nat j)) (x-buf 0))
   (fun t => reg t RAX :: bits_value 64 (fun j=>Z.testbit (byte t (buf 0+64+Z.of_nat j)) 7) :: words t (buf 0) 8)).

Definition packed_case indexed text :=
 let base := buf 0 + (if indexed:bool then 0 else 1) in
 report text (fun seed => capture text seed frame (fun r => match r with RDI => base | _ => 0 end)
   (fun x => let i := x-base in if indexed && inside i 128 8 then (if i=?128 then 9 else 0)
                                else (7*i+seed+53*(i/16)) mod 256)
   (fun t => if indexed then words t (base+192) 32 else words t base 48)).
Definition packed := packed_case false (flat_map PackedOps.encode PackedRows.code ++ [195]).
Definition indexed := packed_case true
  (flat_map IndexedLoad.encode Indexed.loads ++ flat_map PackedOps.encode Indexed.route ++ [195]).

(* This is the SHA tail mask sequence. The native source ends immediately
   before a protected page, including when the input has zero bytes. *)
From Machine.core Require Import Instr Encode.
Definition tail_code := flat_map encode [
  MOVrr W64 RCX RDX; MOVri32 RAX 128; VPBROADCASTBr 24 RAX;
  MOVri32 RAX 1; SHIFTcl true W64 RAX; KMOVQkr 1 RAX; DEC W64 RAX; KMOVQkr 2 RAX;
  VMOVDQU8 8 2 true (VMem (Mem RSI None NoDisp)); VMOVDQU8 8 1 false (VReg 24);
  VMOVstore false (Mem RDI None NoDisp) 0 8;
  MOVrr W64 RCX RDX; SHIFT false W64 RCX 3; MOVri32 RAX 1; SHIFTcl true W64 RAX; DEC W64 RAX;
  KMOVWkr 2 RAX; VMOV false 9 2 true (VMem (Mem RSI None NoDisp)); VMOVstore false (Mem RDI None (Disp8 1)) 0 9;
  MOVri32 RAX 256; KMOVWkr 3 RAX; VMOV true 10 3 true (VMem (Mem RSI None (Disp32 1)));
  VMOVstore true (Mem RSI None (Disp32 1)) 3 10; VZEROUPPER; RET].
Definition tail_counts : list Z := map Z.of_nat (seq 0 64).
Definition tail := report tail_code (fun count =>
  let input:=buf 1-count in
  capture tail_code count frame (fun r => match r with
    | RDI => buf 0 | RSI => input | RDX => count mod 64 | _ => 0 end)
    (fun x => (13*(x-input)+count) mod 256)
    (fun t => words t (buf 0) 16)).
