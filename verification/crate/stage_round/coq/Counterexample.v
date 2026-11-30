From Coq Require Import List ZArith Lia Bool.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.ByteMemory sym.regions.MemoryGeometry sym.regions.FlatMemory.
From Machine.core Require Bits State.
From Machine.core.theory Require ImageMemory Search.
From Machine Require sym.cursors.StateView.
From Ed25519Simd.StageRound Require Import Program Audit MutantBytes.
Import ListNotations. Local Open Scope Z_scope.

Example changed_code_is_bound : image=symbol_bytes /\ valid_code=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Definition pc:=77824.
Local Definition arg (r:State.gpr) : Z := match r with
 | State.RDI=>4096 | State.RSI=>8192 | State.RDX=>32768 | State.RCX=>69632
 | State.R8=>70656 | State.RSP=>73736 | _=>0 end.
Local Definition data x:=if (8192<=?x)&&(x<?8256) then word_byte 16384 (x mod 8)
 else if (69632<=?x)&&(x<?70144) then 0
 else if (70656<=?x)&&(x<?71168) then 248 else x mod 251.
Local Definition entry:=State.State pc arg (fun _ _=>0) (fun _ _=>false) None None
 (ImageMemory.contents [(pc,symbol_bytes)] data).
Local Definition sample:=StateView.cpu entry.
Local Ltac each_lane j:=do 8 (destruct j as [|j];[vm_compute;intuition discriminate|]);lia.
Local Lemma sample_keys j : (j<8)%nat -> key_table sample j=16384.
Proof. intro J;each_lane j. Qed.
Local Lemma placed : placement pc (Z.of_nat (length symbol_bytes)) sample.
Proof.
 constructor.
 1-6: vm_compute;intuition discriminate.
 - intros j J;rewrite sample_keys by assumption;vm_compute;intuition discriminate.
 - vm_compute;intuition discriminate.
 - intros r [->| ->];vm_compute;intuition discriminate.
 - vm_compute;intuition discriminate.
 - intros r j p R J P;assert (p=0 \/ p=1) by lia.
   destruct R as [->| ->], H as [->| ->];each_lane j.
Qed.
Local Lemma loaded : Machine.core.theory.Program.loaded entry pc symbol_bytes.
Proof.
 apply (ImageMemory.mapped [(pc,symbol_bytes)] 0 data);[vm_compute;reflexivity|intro x;now rewrite Z.add_0_l|now left].
Qed.

(* Both key digits select the last key entry. The preceding row still
   belongs to the same allocated table. Only the selected row is readable. *)
Example key_entry_edges :
 let read:=Guard.readable (access sample pc symbol_bytes) in
 map read [18943;18944;19103;19104;4096]=[false;true;true;false;false] /\
 Guard.span_ok read 19072 32=true /\ Guard.span_ok read 19073 32=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition accepts t:=
 (State.rip t=?State.load 8 entry (arg State.RSP)) && (State.reg t State.RSP=?arg State.RSP+8) &&
 (State.load 8 t 4096=?State.load 8 entry (selected sample Odd 0)).
Theorem mutated_public_contract_fails : ~stage_contract symbol_bytes.
Proof.
 intro H;destruct (core_return _ H entry loaded placed) as (n & t & Run & [PC [SP _]] & Words).
 assert (Accept:accepts t=true).
 { unfold accepts;rewrite PC,SP. specialize (Words Odd O O ltac:(cbn;lia) ltac:(lia)).
   change (State.load 8 t 4096=State.load 8 entry (selected sample Odd 0)) in Words.
   rewrite Words,!Z.eqb_refl;reflexivity. }
 assert (Stop:Search.until (access sample pc symbol_bytes) (BlockPipeline.policy 55 sample) accepts 800 entry=Search.stopped)
   by (vm_compute;reflexivity).
 pose proof (Search.stopped_misses _ _ _ _ _ Stop _ _ Run);congruence.
Qed.
