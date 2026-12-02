(* Optional execution and data-read permissions. The instruction still runs
   through Step.exec, including its existing store policy. A certificate can
   require a whole contiguous source operand to be readable even when EVEX
   masking suppresses some elements. Gather sources follow the live mask. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Import Bits State Instr Decode Step.
Import ListNotations. Local Open Scope Z_scope.

Record permissions := Permissions {
 executable : Z -> bool;
 readable : Z -> bool
}.

Definition span_ok (allow:Z->bool) a n :=
 (0<=?a) && (a+Z.of_nat n<=?2^64) &&
 forallb (fun i=>allow (a+Z.of_nat i)) (seq 0 n).

Definition operand_reads s i next : list (Z*nat) :=
 let read a n:=[(ea s (tuple i) next a,n)] in
 let scalar w a:=read a (match w with W32=>4%nat|W64=>8%nat end) in
 let vector operand:=match operand with VReg _=>[]|VMem a=>read a 64%nat|VBcst a=>read a 8%nat end in
 match i with
 | MOVrm w _ a | ALUrm _ w _ a | ALUmi _ w a _ _ => scalar w a
 | MOVrm8 _ a | ALUrm8 _ _ a | CMPmi8 a _ => read a 1%nat
 | MOVZXrm two _ a => read a (if two then 2%nat else 1%nat)
 | POP _ | RET => [(reg s RSP,8%nat)]
 | VBIN _ _ _ _ _ v | VPCMPEQQ _ _ _ v | VPCMPUQ _ _ _ v _ | VPTESTMQ _ _ v => vector v
 | VMOV _ _ _ _ (VReg _) => []
 | VMOV _ _ k _ (VMem a) | VMOV _ _ k _ (VBcst a) =>
     if (k =? 0)%nat then read a 64%nat
     else flat_map (fun j=>if kbit s k j then [(ea s (tuple i) next a+8*Z.of_nat j,8%nat)] else []) (seq 0 8)
 | VMOVDQU8 _ _ _ (VReg _) => []
 | VMOVDQU8 _ k _ (VMem a) | VMOVDQU8 _ k _ (VBcst a) =>
     flat_map (fun j=>if enabled s k j then [(ea s (tuple i) next a+Z.of_nat j,1%nat)] else []) (seq 0 64)
 | VMOVDQUx _ a => read a 16%nat
 | VINSERTI64X4 _ _ a _ | VMOVDQUy _ a => read a 32%nat
 | VPBROADCASTQm _ a | VMOVQload _ a | VPMOVZXBQ _ a => read a 8%nat
 | VPMOVZXWQ _ a => read a 16%nat
 | VPGATHERQQ _ k idx d => flat_map (fun j=>if enabled s k j
     then [(w64(lane s idx j+d),8%nat)] else []) (seq 0 8)
 | MOVrr _ _ _ | MOVmr _ _ _ | MOVmr8 _ _ | MOVmr16 _ _ | MOVri32 _ _ | MOVri64 _ _ | MOVrsi _ _ | MOVmsi _ _
 | MOVZXrr8 _ _ | LEA _ _ | ALUrr _ _ _ _ | ALUrr8 _ _ _ | ALUri _ _ _ _ _
 | TESTrr _ _ _ | TESTri _ _ | INC _ _ | DEC _ _ | NOT _ _ | SHIFT _ _ _ _ | SHIFTcl _ _ _ | SHR1 _ _ | SHL1 _ _
 | CMPal _ | TESTrr8 _ _ | BTSri _ _ _ | NOT8 _ | VMOVDQUx_store _ _ | KMOVQkr _ _
 | IMUL3 _ _ _ _ _ | CMOV _ _ _ _ | SETCC _ _ | PUSH _ | CALL _ | JMP _ _ | JCC _ _ _
 | VPBLENDMQ _ _ _ _ | VSHIFT _ _ _ _ | VSHUFI64X2 _ _ _ _ | VEXTRACTI64X4 _ _ _
 | VMOVstore _ _ _ _ | VPBROADCASTQr _ _ | VPTESTMB _ _ _ | VPMOVQ2M _ _ | VPMOVM2B _ _
 | VPABSB _ _ | KMOVWrk _ _ | KMOVWkr _ _ | KORTESTW _ _ | KNOTW _ _ | KBIN _ _ _ _
 | VZEROUPPER | VMOVDQy_store _ _ _ | VMOVQstore _ _ | VPANDNx _ _ _ | VBINB _ _ _ _
 | VPBROADCASTBr _ _ | VPRORQ _ _ _ | VPTERNLOGQ _ _ _ _ => []
 end.

Definition permitted (p:permissions) s n i :=
 span_ok (executable p) (rip s) n &&
 forallb (fun '(a,width)=>span_ok (readable p) a width) (operand_reads s i (rip s+Z.of_nat n)).

(* The checked step and its iteration. The permissions and the store policy
   are fixed for a run, as the policy is for [Step.run]. *)
Section Run.
Variables (p:permissions) (writes:policy).
Definition step s := match decode (window s) with
 | Some (n,i)=>if permitted p s n i then exec writes i (rip s+Z.of_nat n) s else None
 | None=>None end.

Fixpoint run n s := match n with
 | O=>Some s | S k=>match step s with Some t=>run k t|None=>None end end.
End Run.
