(* Both rejection offsets unwind the same frame. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Bits State Access.
From Machine.core.theory Require ImageMemory.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require UnwindAccess.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Definition top:=8192.
Local Definition origin:=1024.

Local Definition resume (decoded:bool) grant :=
 let '(bs,off,steps,depth,width):=(CommonBytes.symbol_bytes,if decoded then 254 else 65,if decoded then 8%nat else 9%nat,104,48) in
 let s:=State.State (origin+off) (fun r=>match r with State.RSP=>top-depth|_=>0 end)
   (fun _ _=>0) (fun _ _=>false) None None
   (ImageMemory.contents [(origin,bs)] (fun x=>Bits.byte_of 777 (x-top))) in
 let p:=UnwindAccess.permissions origin bs (top+8-width) width in
 G.run (G.Permissions (G.executable p) (fun x=>G.readable p x && grant x)) (State.Policy (fun _=>false)) steps s.

Example returned :
 forall decoded,option_map (fun t=>(State.rip t, State.reg t State.RSP))
   (resume decoded (fun _=>true))=Some (777,top+8).
Proof. intros [];vm_compute;reflexivity. Qed.

Example denied_common decoded :
 Forall (fun off=>resume decoded (fun x=>negb (x=?top+off))=None) [-33;-25;-17;-9;-1;7].
Proof. destruct decoded;repeat (constructor;[vm_compute;reflexivity|]);constructor. Qed.

From Ed25519Simd.VerifyBatch Require PublishAccess.
From Ed25519Simd.PrepareChunk Require Caller.
Local Definition dest:=16384.
Local Definition published fetch_hole read_hole :=
 let s:=State.State (origin+181)
   (fun r=>match r with State.RSP=>top-104 | State.RBX=>32768 | State.R12=>42 | State.R13=>dest
   | State.R14=>17 | State.R15=>170 | _=>0 end)
   (fun _ _=>0) (fun _ _=>false) None None
   (ImageMemory.contents [(origin,CommonBytes.symbol_bytes)] (fun x=>Bits.byte_of 777 (x-top))) in
 let p:=PublishAccess.permissions (origin-CommonBytes.address) top in
 let guard:=G.Permissions (fun x=>G.executable p x && negb(x=?fetch_hole))
                          (fun x=>G.readable p x && negb(x=?read_hole)) in
 option_map (fun t=>(State.rip t,State.reg t State.RAX,State.reg t State.RSP,
    State.load 8 t dest,State.load 8 t (dest+8),map (fun j=>State.byte t (dest+64+Z.of_nat j)) (seq 0 8)))
   (G.run guard (State.Policy (fun x=>Permissions.within dest 72 x)) 20 s).

Example publishes_on_return :
 published (-1) (-1)=Some (777,1,top+8,42,32768+Caller.table_offset 1,[1;0;0;0;1;0;0;0]).
Proof. vm_compute;reflexivity. Qed.

Example publication_requires_literal_and_frame :
 published (-1) (origin+285)=None /\ published (-1) (top-33)=None /\
 published (-1) (top+7)=None /\ published (origin+253) (-1)=None.
Proof. vm_compute;repeat split;reflexivity. Qed.
