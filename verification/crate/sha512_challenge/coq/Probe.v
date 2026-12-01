From Coq Require Import List NArith ZArith.
From Ed25519Simd.Sha512Challenge Require Import Rounds Transpose.
Import ListNotations. Local Open Scope nat_scope.

(* Differential probe for the new round and byte-shuffle operations. The
   native harness starts with independent input words for all eight lanes. *)
Definition round_probe := [Ror 3 0 39; Tern Parity 0 1 2; Tern Choose 1 2 3; Tern Majority 2 3 0].
Definition observed_round (input:list N) r j :=
  value (fun reg=>nth (8*reg+j) input 0%N) (fun _=>0%N)
    (fold_left Rounds.step round_probe Reg r).
Definition observed_shuffle (data mask:list nat) :=
  let regs r i:=if Nat.eqb r 0 then Input 0 i else Literal (nth i mask 0) in
  map (fun i=>match Transpose.step regs (ShuffleBytes 2 0 1) 2 i with
     | Input _ k=>nth k data 0 | Literal v=>v | Unknown=>256 end) (seq 0 64).

From Machine.core Require State Access.
From Machine.core.theory Require Permissions.
From Ed25519Simd.Sha512Challenge Require ObjectBytes CoreFeed CoreRounds.
Local Open Scope Z_scope.

(* Run the actual last round-constant broadcast and all eight feed-forward
   loads with the final operand byte just inside or outside the allocation. *)
Local Definition table := 16384.
Local Definition stack := 32768.
Local Definition complete off steps data :=
 let code:=ObjectBytes.symbol_bytes in
 let initial:=State.State (Z.of_nat off)
   (fun r=>match r with State.R10=>table+512 | State.RSP=>stack | _=>0 end)
   (fun _ _=>0) (fun _ _=>false) None None (fun x=>nth (Z.to_nat x) code 0) in
 match CoreRounds.G.run (CoreRounds.G.Permissions
    (CoreRounds.GA.within 0 (Z.of_nat(length code))) data) CoreCompression.readonly steps initial with
 | Some _=>true | None=>false end.
Example final_round_constant_boundary :
 let read:=fun n=>complete (CoreRounds.round_off false 15) 1 (CoreRounds.GA.within table n) in
 (read 640,read 639)=(true,false).
Proof. vm_compute;reflexivity. Qed.
Example feed_forward_boundary :
 let read:=fun n=>complete CoreFeed.offset 8 (CoreRounds.GA.within stack n) in
 (read 512,read 511)=(true,false).
Proof. vm_compute;reflexivity. Qed.

From Ed25519Simd.Sha512Challenge Require CallFrame.
(* Lane zero borrows one byte at 4096. Lane one has a non-null pointer
   to 6144 and length zero. Its descriptor grants no bytes at that pointer. The destination at 12288 is write-only. *)
Local Definition slices := State.State 0
 (fun r=>match r with State.RCX=>2048 | State.R8=>1024 | State.RDI=>12288
      | State.RSP=>32768 | _=>512 end)
 (fun _ _=>0) (fun _ _=>false) None None
 (fun x=>if x=?1024 then 1 else if x=?2049 then 16 else if x=?2057 then 24 else 0).
Example external_sha_read_bounds :
 map (CallFrame.readable slices 8192)
   [4095;4096;4097;6144;12288;8192+831;8192+832;32768+7;32768+8]=
 [false;true;false;false;false;true;false;true;false].
Proof. vm_compute;reflexivity. Qed.
