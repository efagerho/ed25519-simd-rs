From Coq Require Import List ZArith Bool.
From Machine.core Require State Step.
From Ed25519Simd.KeyTable Require ObjectBytes Image.
Import ListNotations. Local Open Scope Z_scope.

(* Start with dirty bytes on both sides of all eight zero-digit entries.
   The run may store only inside the eight 160-byte entries. *)
Definition center j:=4096+2720*Z.of_nat j.
Definition code:=65536.
Definition image text x:=if (code<=?x)&&(x<?code+Z.of_nat(length text)) then nth (Z.to_nat (x-code)) text 0 else 165.
Definition entry text:=State.State (code+50) (fun r=>match r with State.RAX=>center O | State.RCX=>8 | _=>17 end)
 (fun _ _=>0) (fun _ _=>false) None (Some true) (image text).
Definition rows:=State.Policy (fun x=>existsb (fun j=>(center j<=?x)&&(x<?center j+160)) (seq 0 8)).
Definition matches text:=match Step.run rows 72 (entry text) with
 | Some out=>(State.rip out=?code+104) && forallb (fun j=>let a:=center j in
    (State.byte out (a-1)=?165) && (State.byte out (a+160)=?165) && forallb (fun i=>
      State.load 8 out (a+8*Z.of_nat i)=?Image.identity_word (Z.of_nat i)) (seq 0 20)) (seq 0 8)
 | None=>false end.
Example linked_rows: matches KeyTable.ObjectBytes.symbol_bytes=true.
Proof. vm_compute;reflexivity. Qed.

(* Change MOV qword [rax+120],2 to MOV qword [rax+120],1.
   The same instructions return at the same PC and write incorrect identities. *)
Definition damaged:=firstn 90 KeyTable.ObjectBytes.symbol_bytes++[1]++skipn 91 KeyTable.ObjectBytes.symbol_bytes.
Example changed_projective_z: matches damaged=false.
Proof. vm_compute;reflexivity. Qed.
