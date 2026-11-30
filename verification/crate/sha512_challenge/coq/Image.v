From Machine.core Require Bits.
From Coq Require Import List Bool ZArith Lia.
From Machine Require Import sym.assembly.ProgramLayout sym.packing.Packed.
From Machine Require sym.assembly.VectorMoves.
From Machine.core Require State Instr Encode.
From SHA512 Require Import Spec.
From Ed25519Simd.Sha512Challenge Require Import Rounds Transpose Block.
Import ListNotations.
Local Open Scope Z_scope.

Definition le64 (n:N) := map (fun i => (Z.of_N n / 2^(8*Z.of_nat i)) mod 256) (seq 0 8).
Definition literals :=
  map (fun i=>Z.of_nat (swap i)) (seq 0 64) ++ le64 64 ++ le64 80 ++ repeat 0 48 ++
  flat_map le64 (spill Spec.initial ++ constants).

Inductive label := Block | Rows | Expanded | Next | Return | Tails
  | AfterUpper | AfterLower | FullAdvance | TailAdvance | FrameSize
| PrefixLength | LastBias | IV (word:nat) | SwapMask (first:nat) | PublishMask
| KeyStart | KeyLimit | KeyIncrement | FinalRounds
| SaveLength (row:nat) | SpillRow (row:nat) | StoreDigest (row:nat)
| Fast (lane:nat) | TailRow (lane:nat) | SelectRow (lane:nat) | Partial (lane:nat) | Full (lane:nat) | Empty (lane:nat) | Loaded (lane:nat).
Scheme Equality for label.
Inductive atom := Bytes (raw:list Z) | Label (l:label)
  | Rip (prefix:list Z) (literal:Z) | Branch (short:bool) (opcode:list Z) (l:label).
Definition width a := match a with
  | Bytes xs => length xs | Label _ => 0%nat | Rip xs _ => (length xs+4)%nat
  | Branch short xs _ => (length xs+(if short then 1 else 4))%nat end.
Fixpoint offset l code : nat := match code with
  | [] => 0%nat | Label q :: rest => if label_beq l q then 0%nat else offset l rest
  | x::rest => (width x + offset l rest)%nat end.
Fixpoint assemble (code_pc literal_pc:Z) (at_label:label->nat) at_pc body := match body with
  | [] => [] | x::rest =>
    let next := at_pc + Z.of_nat (width x) in
    (match x with
    | Bytes xs => xs | Label _ => []
    | Rip xs off => xs ++ Bits.le_bytes 4 (literal_pc + off - (code_pc+next))
    | Branch short xs l => let disp := Z.of_nat (at_label l) - next in
        xs ++ (if short then [disp mod 256] else Bits.le_bytes 4 disp) end) ++
    assemble code_pc literal_pc at_label next rest end.
Definition lanes {A} (f:nat->list A) := flat_map f (seq 0 8).

(* Instruction bytes come from the core encoder. A RIP-relative entry keeps
   the bytes before its four-byte displacement. *)
Definition ins (i:Instr.instr) := Encode.encode i.
Definition rip_head (mk:Z->Instr.instr) :=
  let bs:=Encode.encode (mk 0) in firstn (length bs - 4) bs.
Definition at_ b d := VectorMoves.core_mem 64 b d.

Definition pdisp i:=32*Z.of_nat i.
Definition prefix_low i:=Instr.VMOVDQUy (8+i)%nat (VectorMoves.core_mem 1 6 (pdisp i)).
Definition prefix_high i:=Instr.VINSERTI64X4 (8+i)%nat (8+i)%nat (VectorMoves.core_mem 32 2 (pdisp i)) 1.
Definition prefix_ops i:=[prefix_low i;prefix_high i].
Definition zero_counters:=[Instr.ALUrr Instr.Xor Instr.W32 State.RSI State.RSI;Instr.ALUrr Instr.Xor Instr.W32 State.R8 State.R8].
Definition prefix_row i := map (fun op=>Bytes (ins op)) (prefix_ops i).
Definition entry :=
 [Bytes (exit_bytes PushRbp);
  Bytes (op_bytes (Program [] []) (MovReg 5 4) ++ op_bytes (Program [] []) AlignRsp64);
  Label FrameSize; Bytes (op_bytes (Program [] []) (AdjustRsp true 704));
  Bytes (op_bytes (Program [] []) (MovReg 9 1) ++ op_bytes (Program [] []) (MovReg 11 8));
  Bytes (ins (Instr.VMOV false 24 0 false (Instr.VMem (at_ 11%nat 0))));
  Rip (rip_head (fun d=>Instr.VBIN Instr.VPADDQ 25 0 false 24 (Instr.VBcst (Instr.RipRel d)))) 64; Label PrefixLength;
  Rip (rip_head (fun d=>Instr.VBIN Instr.VPADDQ 26 0 false 24 (Instr.VBcst (Instr.RipRel d)))) 72; Label LastBias;
  Bytes (ins (Instr.VSHIFT false 24 25 61) ++ ins (Instr.VSHIFT true 25 25 3) ++ ins (Instr.VSHIFT false 26 26 7))] ++
 flat_map (fun i=>[Label (SaveLength i); Bytes (ins (Instr.VMOVstore true (at_ 4%nat (512+64*Z.of_nat i)) 0 (24+i)%nat))]) (seq 0 3) ++
 lanes (fun i=>[Rip (rip_head (fun d=>Instr.VPBROADCASTQm (16+i)%nat (Instr.RipRel d))) (128+8*Z.of_nat i); Label (IV i)]) ++
 lanes prefix_row ++ [Bytes (flat_map ins zero_counters)].

Definition transpose_code first := flat_map (fun ins=>match ins with
  | Mask => [Rip (rip_head (fun d=>Instr.VMOV true 8 0 false (Instr.VMem (Instr.RipRel d)))) 0; Label (SwapMask first)]
  | _ => [Bytes (Transpose.encode 0 ins)] end) (transpose first).
Definition round_code expanding := flat_map (fun i=>map (fun ins=>Bytes (Rounds.encode ins))
   (program expanding i)) (seq 0 16).
Definition padding_operand d:=Instr.VMem (at_ 4%nat d).
Definition padding_ops:=[Instr.VPBROADCASTQr 24 State.RSI;Instr.VPCMPEQQ 4 0 24 (padding_operand 640);
 Instr.VPCMPUQ 5 0 24 (padding_operand 640) 1;Instr.VMOV true 14 4 false (padding_operand 512);
 Instr.VMOV true 15 4 false (padding_operand 576)].
Definition body :=
 [Label Block] ++ transpose_code 0 ++ [Branch false [0xe8] Rows; Label AfterUpper] ++ transpose_code 8 ++
 map (fun i=>Bytes (ins i)) padding_ops ++
 lanes (fun i=>[Label (SpillRow i); Bytes (ins (Instr.VMOVstore true (at_ 4%nat (64*Z.of_nat i)) 0 (16+i)%nat))]) ++
 [Label KeyStart; Rip (rip_head (fun d=>Instr.LEA State.R10 (Instr.RipRel d))) 192; Label KeyLimit; Rip (rip_head (fun d=>Instr.LEA State.RDX (Instr.RipRel d))) (192+512); Label Expanded] ++
 round_code true ++
 [Label KeyIncrement; Bytes [0x49;0x81;0xc2;0x80;0;0;0;0x49;0x39;0xd2]; Branch false [0x0f;0x85] Expanded; Label FinalRounds] ++
 round_code false ++
 lanes (fun i=>[Bytes (ins (Instr.VBIN Instr.VPADDQ (16+i)%nat 0 false (16+i)%nat (Instr.VMem (at_ 4%nat (64*Z.of_nat i)))))]) ++
 [Bytes [0xc5;0xf8;0x98;0xe4]; Branch true [0x74] Next;
  Rip (rip_head (fun d=>Instr.VMOV true 25 0 false (Instr.VMem (Instr.RipRel d)))) 0; Label PublishMask] ++
 lanes (fun i=>[Bytes (ins (Instr.VBINB Instr.VPSHUFB 24 (16+i)%nat 25));
   Label (StoreDigest i); Bytes (ins (Instr.VMOVstore false (at_ 7%nat (64*Z.of_nat i)) 4 24))]) ++
 [Label Next; Bytes [0xc5;0xf8;0x98;0xed]; Branch true [0x74] Return;
  Bytes [0x48;0xff;0xc6]; Branch false [0xe8] Rows; Label AfterLower; Branch false [0xe9] Block;
  Label Return; Bytes (op_bytes (Program [] []) (MovReg 4 5) ++ exit_bytes PopRbp ++
    op_bytes (Program [] []) ZeroUpper ++ exit_bytes Ret)].

Definition descriptor_slot b i := Instr.Mem b None (Encode.disp_for 1 b (8*Z.of_nat i)).
Definition get_length i := Instr.MOVrm Instr.W64 State.RCX (descriptor_slot State.R11 i).
Definition get_pointer i := Instr.MOVrm Instr.W64 State.R10 (descriptor_slot State.R9 i).
Definition remaining := Instr.ALUrr Instr.Sub Instr.W64 State.RCX State.R8.
Definition compare_size := Instr.ALUri Instr.Cmp Instr.W64 State.RCX 64 Instr.Imm8.
Definition tail_source := Instr.Mem State.R10 (Some (State.R8,Instr.S1)) Instr.NoDisp.
Definition full_instruction z := Instr.VMOV false z 0 false (Instr.VMem tail_source).
Definition empty_instruction z := Instr.VBINB Instr.VPXORD z z z.
Definition full_row i := ins (full_instruction (8+i)%nat).
Definition partial_ops z :=
 [Instr.MOVri32 State.RAX 1; Instr.SHIFTcl true Instr.W64 State.RAX; Instr.KMOVQkr 1 State.RAX;
  Instr.DEC Instr.W64 State.RAX; Instr.KMOVQkr 2 State.RAX;
  Instr.VMOVDQU8 z 2 true (Instr.VMem tail_source); Instr.VMOVDQU8 z 1 false (Instr.VReg 24)].
Definition tail_row i :=
 [Label (TailRow i); Bytes (ins (get_length i) ++ ins remaining); Branch true [0x72] (Empty i);
  Label (SelectRow i); Bytes (ins (get_pointer i) ++ ins compare_size); Branch true [0x73] (Full i);
  Label (Partial i); Bytes (flat_map ins (partial_ops (8+i)%nat)); Branch true [0xeb] (Loaded i);
  Label (Full i); Bytes (full_row i); Branch true [0xeb] (Loaded i);
  Label (Empty i); Bytes (ins (empty_instruction (8+i)%nat)); Label (Loaded i)].
Definition rows :=
 [Label Rows; Bytes [0x49;0x8d;0x40;0x40]; Bytes (ins (Instr.VPBROADCASTQr 24 State.RAX));
  Bytes (ins (Instr.VPCMPUQ 1 0 24 (Instr.VMem (at_ 11%nat 0)) 6)); Bytes [0xc5;0xf8;0x98;0xc9];
  Branch true [0x75] Tails] ++
 lanes (fun i=>[Bytes (ins (get_pointer i)); Label (Fast i); Bytes (full_row i)]) ++
 [Label FullAdvance; Bytes [0x49;0x83;0xc0;0x40;0xc3]; Label Tails; Bytes [0xb8;0x80;0;0;0];
  Bytes (ins (Instr.VPBROADCASTBr 24 State.RAX))] ++ lanes tail_row ++ [Label TailAdvance; Bytes [0x49;0x83;0xc0;0x40;0xc3]].
Definition listing := entry ++ body ++ rows.
Definition image pc ro := assemble pc ro (fun l=>offset l listing) 0 listing.

(* Truncation by le32 or the short-jump encoder must preserve the signed
   displacement. Both sides of a PC-relative reference share the load bias. *)
Fixpoint displacements pc ro at_pc code := match code with
  | [] => true | a::rest =>
    let next := at_pc+Z.of_nat (width a) in
    (match a with
     | Rip _ k => (-(2^31) <=? ro+k-(pc+next)) && (ro+k-(pc+next) <? 2^31)
     | Branch short _ l =>
       let disp:=Z.of_nat (offset l listing)-next in let limit:=if short then 128 else 2^31 in
       (-limit <=? disp) && (disp <? limit)
     | _ => true end) && displacements pc ro next rest end.
