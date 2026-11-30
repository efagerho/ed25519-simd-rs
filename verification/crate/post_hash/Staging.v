From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls.
From Ed25519Simd.Decode Require Import Glue.
From Machine Require sym.assembly.ProgramLayout.
From Machine.core Require State Instr Encode.
Import ListNotations. Local Open Scope Z_scope.

Inductive callee := Reduce | MultiplyPoint.
Inductive op := PushReg (r:nat) | PopReg (r:nat) | Mov (dst src:nat)
 | LoadInput (d:nat)(disp:Z) | SetReg (r:nat)(imm:Z)
 | Reserve | Release | Call (c:callee).
Definition candidate_ops := [PushReg 3;PushReg 12;Reserve;Mov 3 7;Mov 12 6;
 Mov 7 4;LoadInput 6 80;Call Reduce;Mov 7 3;Mov 6 12;LoadInput 2 64;
 LoadInput 1 72;Mov 8 4;SetReg 9 1;Call MultiplyPoint;Release;PopReg 12;PopReg 3].
Definition instr (address:callee->Z) command : fragment := match command with
 | PushReg r=>fixed(Encode.encode (Instr.PUSH (ProgramLayout.gpr_nat r))) | PopReg r=>fixed(Encode.encode (Instr.POP (ProgramLayout.gpr_nat r)))
 | Mov d s=>fixed(LinkedCalls.encoding 0 (Copy d s))
 | SetReg r v=>if v=?0 then fixed((if (8<=?Z.of_nat r) then [0x45] else [])++[0x31;0xc0+9*(Z.of_nat r mod 8)]) else fixed(Encode.encode (Instr.MOVri32 (ProgramLayout.gpr_nat r) v))
 | LoadInput d n=>fixed[0x49;0x8b;0x44+8*Z.of_nat d;0x24;n]
 | Reserve=>fixed[0x48;0x81;0xec;0x08;0x02;0;0] | Release=>fixed[0x48;0x81;0xc4;0x08;0x02;0;0]
 | Call c=>invoke(address c) end.


Inductive region := Stack | Inputs | Result | Digests | BaseTable | Digits.
Inductive value := Ptr (r:region)(off:Z) | Number (n:Z) | Incoming (r:nat) | Unknown.
Definition off p n := match p with Ptr r a=>Ptr r (a+n) | _=>Unknown end.
Inductive event := Invoke (c:callee)(args:list value)(stack:value).
Record state := St { regs:nat->value; saved:Z->value; events:list event }.
Definition put {T} (xs:nat->T) r v i := if Nat.eqb i r then v else xs i.
Definition initial pad :=
 let rs:=put (put Incoming 7 (Ptr Result 0)) 6 (Ptr Inputs 0) in
 St (put rs 4 (Ptr Stack (8+16*Z.of_nat pad))) (fun _=>Unknown) [].

Definition step st op :=
 let r:=regs st in let m:=saved st in let e:=events st in
 let reg i x:=St (put r i x) m e in
 match op with
 | PushReg i=>let sp:=off(r 4%nat)(-8) in
   St(put r 4 sp)(match sp with Ptr Stack a=>fun j=>if j=?a then r i else m j | _=>m end) e
 | PopReg i=>let sp:=r 4%nat in St(put(put r i (match sp with Ptr Stack a=>m a | _=>Unknown end))
    4 (off sp 8)) m e
 | Reserve=>reg 4%nat (off(r 4%nat)(-520)) | Release=>reg 4%nat (off(r 4%nat)520)
 | Mov d s=>reg d (r s) | SetReg d x=>reg d (Number x)
 | LoadInput d disp=>reg d (match off(r 12%nat)disp with
   | Ptr Inputs 80=>Ptr Digests 0 | Ptr Inputs 64=>Ptr BaseTable 0 | Ptr Inputs 72=>Ptr Digits 0 | _=>Unknown end)
 | Call c=>let args:=map r (match c with MultiplyPoint=>[7;6;2;1;8;9] | Reduce=>[7;6] end)%nat in
   let clobber i:=if existsb (Nat.eqb i) [3;4;5;12;13;14;15]%nat then r i else Unknown in
   St clobber m (Invoke c args (r 4%nat)::e) end.
Definition restored st pad := map(regs st)[3;5;12;13;14;15]%nat=map Incoming [3;5;12;13;14;15]%nat /\
 regs st 4%nat=Ptr Stack(8+16*Z.of_nat pad).
Definition candidate_abi := forall pad,(pad<4)%nat ->
 let st:=fold_left step candidate_ops (initial pad) in
 let sp:=Ptr Stack(16*Z.of_nat pad-528) in
 restored st pad /\ rev(events st)=
 [Invoke Reduce [sp;Ptr Digests 0] sp;Invoke MultiplyPoint
  [Ptr Result 0;Ptr Inputs 0;Ptr BaseTable 0;Ptr Digits 0;sp;Number 1] sp].
Lemma candidate_abi_ok : candidate_abi.
Proof. intros pad P;do 4 (destruct pad;[vm_compute;auto|]);lia. Qed.
