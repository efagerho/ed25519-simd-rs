From Machine.core Require Bits.
From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.Instructions sym.masks.MaskTrace.
From Ed25519Simd.Decode Require Import Glue Image.
From Ed25519Simd.PostHash Require Staging.
From Machine Require sym.assembly.ProgramLayout sym.assembly.VectorMoves.
From Machine.core Require State Instr Encode.
Import ListNotations. Local Open Scope Z_scope.

(* Each block includes the instructions setting its outgoing condition flags.
   Both the control-flow interpreter and the encoder consume [exit_of]. *)
Inductive symbol := Candidate | Scatter | Decoded | Digest | Ladder | Torsion.
Inductive label :=
 | MakeProduct
 | LaneCount | StartLanes | ReadIndex | WriteLane | Success | BadIndex
 | DecodedCheck.
Scheme Equality for label.
Definition order s : list label := match s with
 | Candidate=>[MakeProduct]
 | Scatter=>[LaneCount;StartLanes;ReadIndex;WriteLane;Success;BadIndex]
 | Decoded=>[DecodedCheck]
 | _=>[] end.
Inductive condition := Eq | Ne | Below | AtLeast | Above | Always.
Inductive target := Local (l:label) | Entry (s:symbol).
Inductive exit := Fall | Ret | Jump (cc:condition)(short_form:bool)(dest:target).
Definition exit_of l := match l with
 | MakeProduct=>Ret
 | LaneCount=>Jump Above true (Local BadIndex)
 | StartLanes=>Jump Eq true (Local Success)
 | ReadIndex=>Jump AtLeast true (Local BadIndex)
 | WriteLane=>Jump Below true (Local ReadIndex)
 | Success=>Ret
 | BadIndex=>Ret
 | DecodedCheck=>Jump Always false (Entry Scatter) end.
Definition opcode cc := match cc with Eq=>0x74 | Ne=>0x75 | Below=>0x72 | AtLeast=>0x73
 | Above=>0x77 | Always=>0xeb end.
Definition near op dst : fragment := fun pc=>op++Bits.le_bytes 4(dst-pc-Z.of_nat(length op)-4).
Definition tail cc (short_form:bool) dst : fragment := if short_form then short (opcode cc) dst else
 near (match cc with Always=>[0xe9] | _=>[0x0f;opcode cc+16] end) dst.
Definition staging pc:=Staging.instr (fun c=>match c with Staging.Reduce=>pc Digest
 | Staging.MultiplyPoint=>pc Ladder end).
Definition body (pc:symbol->Z) l : fragment := match l with
 | MakeProduct=>group(map (staging pc) Staging.candidate_ops)
 | LaneCount=>group [
   fixed [0x48;0x8b;0x4f;0x48] (* mov rcx,qword ptr [rdi+0x48] *);
   fixed [0x48;0x83;0xf9;0x08] (* cmp rcx,0x8 *)]
 | StartLanes=>group [
   fixed [0x45;0x31;0xc0] (* xor r8d,r8d *);
   fixed [0x48;0x85;0xc9] (* test rcx,rcx *)]
 | ReadIndex=>group [
   fixed [0x4e;0x8b;0x4c;0xc7;0x08] (* mov r9,qword ptr [rdi+r8*8+0x8] *);
   fixed [0x49;0x39;0xd1] (* cmp r9,rdx *)]
 | WriteLane=>group [
   fixed [0x46;0x8a;0x14;0x07] (* mov r10b,byte ptr [rdi+r8*1] *);
   fixed [0x41;0x20;0xc2] (* and r10b,al *);
   fixed [0x46;0x88;0x14;0x0e] (* mov byte ptr [rsi+r9*1],r10b *);
   fixed [0xd1;0xe8] (* shr eax,1 *);
   fixed [0x49;0xff;0xc0] (* inc r8 *);
   fixed [0x49;0x39;0xc8] (* cmp r8,rcx *)]
 | Success=>group [
   fixed [0xb8;0x01;0x00;0x00;0x00] (* mov eax,0x1 *)]
 | BadIndex=>group [
   fixed [0x31;0xc0] (* xor eax,eax *)]
 | DecodedCheck=>group [
   fixed [0x55] (* push rbp *);
   fixed [0x48;0x89;0xe5] (* mov rbp,rsp *);
   fixed [0x53] (* push rbx *);
   fixed [0x41;0x54] (* push r12 *);
   fixed [0x41;0x55] (* push r13 *);
   fixed [0x41;0x56] (* push r14 *);
   fixed [0x41;0x57] (* push r15 *);
   fixed [0x48;0x83;0xe4;0xc0] (* and rsp,0xffffffffffffffc0 *);
   fixed [0x48;0x81;0xec;0x00;0x05;0x00;0x00] (* sub rsp,0x500 *);
   fixed [0x48;0x89;0xf3] (* mov rbx,rsi *);
   fixed [0x44;0x0f;0xb6;0xe2] (* movzx r12d,dl *);
   fixed [0x49;0x89;0xcd] (* mov r13,rcx *);
   fixed [0x4d;0x89;0xc6] (* mov r14,r8 *);
   fixed [0x4d;0x89;0xcf] (* mov r15,r9 *);
   fixed [0x48;0x89;0xfe] (* mov rsi,rdi *);
   fixed [0x48;0x89;0xe7] (* mov rdi,rsp *);
   invoke (pc Candidate);
   fixed [0x48;0x89;0xe7] (* mov rdi,rsp *);
   fixed [0x48;0x89;0xde] (* mov rsi,rbx *);
   invoke (pc Torsion);
   fixed [0x44;0x21;0xe0] (* and eax,r12d *);
   fixed [0x4c;0x89;0xef] (* mov rdi,r13 *);
   fixed [0x4c;0x89;0xf6] (* mov rsi,r14 *);
   fixed [0x4c;0x89;0xfa] (* mov rdx,r15 *);
   fixed [0x48;0x8d;0x65;0xd8] (* lea rsp,[rbp-0x28] *);
   fixed [0x41;0x5f] (* pop r15 *);
   fixed [0x41;0x5e] (* pop r14 *);
   fixed [0x41;0x5d] (* pop r13 *);
   fixed [0x41;0x5c] (* pop r12 *);
   fixed [0x5b] (* pop rbx *);
   fixed [0x5d] (* pop rbp *)]
 end.

Definition branch_bytes (addr:target->Z) e : fragment := match e with
 | Fall=>fixed [] | Ret=>fixed [0xc3] | Jump cc s t=>tail cc s (addr t) end.
Definition block_bytes pc addr l := group [body pc l;branch_bytes addr (exit_of l)].
Fixpoint offset pc l blocks := match blocks with []=>0 | h::t=>
 if label_beq h l then 0 else Z.of_nat(length(block_bytes pc (fun _=>0) h 0))+offset pc l t end.
Definition target_pc pc s t := match t with Entry r=>pc r | Local l=>pc s+offset pc l (order s) end.
Definition image pc s := group(map (block_bytes pc (target_pc pc s)) (order s)) (pc s).
Definition fits pc s l := match exit_of l with Jump _ short_form t=>
 let endpc:=target_pc pc s (Local l)+Z.of_nat(length(block_bytes pc (target_pc pc s) l 0)) in
 let d:=target_pc pc s t-endpc in let bound:=if short_form then 128 else 2^31 in
 (-bound<=?d)&&(d<?bound) | _=>true end.
Fixpoint following l blocks := match blocks with []=>None | h::t=>
 if label_beq h l then hd_error t else following l t end.
Definition successor s l equal below := let fall:=following l (order s) in
 match exit_of l with Ret=>None | Fall=>fall | Jump cc _ target=>
 let taken:=match cc with Eq=>equal | Ne=>negb equal | Below=>below
 | AtLeast=>negb below | Above=>negb(equal||below) | Always=>true end in
 if taken then match target with Local dst=>Some dst | Entry _=>None end else fall end.
