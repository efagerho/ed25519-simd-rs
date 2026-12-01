(* Execute the same header on a full window and on one descriptor next to
   an unreadable boundary. Revoke individual bytes from the source, the
   padded stack copy and the saved table pointer. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require State Access.
From Machine.core.theory Require Permissions ImageMemory.
From Ed25519Simd.VerifyBatch Require StageAccess StageSelection ChunkRows ZipBytes.
From Ed25519Simd.PrepareChunk Require CommonBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Local Definition frame:=8192.
Local Definition rows:=16384.
Local Definition run n grant :=
 let '(pc,bs):=(ZipBytes.address,ZipBytes.symbol_bytes) in
 let s:=State.State (pc+56)
   (fun r=>match r with State.RSP=>frame | State.RBX=>rows | State.R12=>Z.of_nat n | _=>0 end)
   (fun _ _=>0) (fun _ _=>false) None None (ImageMemory.contents [(pc,bs)] (fun _=>0)) in
 let p:=StageAccess.permissions pc bs (StageSelection.ranges rows n frame) in
 G.run (G.Permissions (G.executable p) (fun x=>G.readable p x && grant x))
   (State.Policy (Permissions.within (frame-8) 968)) (ChunkRows.length n+42) s.

Example reaches_preparation :
 let dest:=CommonBytes.address in
 option_map State.rip (run 1 (fun _=>true))=Some dest /\
 option_map State.rip (run 8 (fun _=>true))=Some dest.
Proof. vm_compute;split;reflexivity. Qed.

Example requires_last_bytes :
 run 1 (fun x=>negb (x=?rows+39))=None /\
 run 1 (fun x=>negb (x=?frame+319))=None /\
 run 8 (fun x=>negb (x=?rows+319))=None /\
 run 8 (fun x=>negb (x=?frame+943))=None.
Proof. vm_compute;repeat split;reflexivity. Qed.
