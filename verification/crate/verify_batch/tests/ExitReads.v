(* Execute both linked wrappers after scatter. The back edge has no data
   operands. The epilogue must read all six words even on the error exit. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Bits State Access.
From Machine.core.theory Require ImageMemory.
From Ed25519Simd.VerifyBatch Require ExitAccess ZipBytes.
Import ListNotations. Local Open Scope Z_scope.

Local Definition top:=8192.
Local Definition origin:=1024.
Local Definition text:=ZipBytes.symbol_bytes.
Local Definition after_scatter status remaining:=
 let bs:=text in State.State (origin+535)
 (fun r=>match r with State.RSP=>top-1000 | State.RAX=>status | State.R12=>remaining | _=>0 end)
 (fun _ _=>0) (fun _ _=>false) None None
 (ImageMemory.contents [(origin+535,firstn 2 (skipn 535 bs));(origin+570,firstn 30 (skipn 570 bs))]
   (fun x=>Bits.byte_of (1+(x-(top-40))/8) ((x-(top-40)) mod 8))).
Local Definition resume status remaining grants n:=
 let p:=ExitAccess.permissions origin text top in
 Access.run (Access.Permissions (Access.executable p) (fun x=>Access.readable p x && grants x))
 (State.Policy (fun _=>false)) n (after_scatter status remaining).
Local Definition restored status s:=
 (State.rip s=?6) && (State.reg s State.RSP=?top+8) && (State.reg s State.RAX=?status) &&
 (State.reg s State.R15=?1) && (State.reg s State.R14=?2) && (State.reg s State.R13=?3) &&
 (State.reg s State.R12=?4) && (State.reg s State.RBX=?5).

Example both_edges :
 option_map State.rip (resume 1 9 (fun _=>false) 5)=Some(origin+56) /\
 option_map (restored 1) (resume 1 0 (fun _=>true) 12)=Some true /\
 option_map (restored 0) (resume 0 9 (fun _=>true) 10)=Some true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example last_byte_of_each_slot :
 Forall (fun k=>resume 1 0 (fun x=>negb(x=?top-40+k)) 12=None) [7;15;23;31;39;47].
Proof. repeat (constructor;[vm_compute;reflexivity|]);constructor. Qed.
