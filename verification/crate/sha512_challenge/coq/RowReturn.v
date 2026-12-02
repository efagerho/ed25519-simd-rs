(* Both row routes end in ADD R8,64; RET. The link is read from the
   current stack and the eight output registers pass through the return. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Octets Program Permissions.
From Ed25519Simd.Sha512Challenge Require Import MixedRows.
From Ed25519Simd.Sha512Challenge Require RowDispatch RowFrame CoreTail Image.
Import ListNotations. Local Open Scope Z_scope.
Module Guard:=Machine.core.Access.

Definition setup := [MOVri32 RAX 128; VPBROADCASTBr 24 RAX].
Definition advance := [ALUri Add W64 R8 64 Imm8; RET].
Definition linked_at code label ops := encoded_at code (RowDispatch.pos label) ops.
Definition start code := linked_at code Image.Tails setup /\
 (RowDispatch.pos Image.Tails+length(flat_map encode setup)=RowDispatch.pos(Image.TailRow 0))%nat.
Definition link code := start code /\ linked_at code Image.TailAdvance advance.

Lemma mark code origin s :
 start code -> loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(RowDispatch.pos Image.Tails)) ->
 exists u,Guard.run (RowDispatch.permissions code origin (fun _=>false)) CoreTail.no_stores 2 s=Some u /\
 rip u=w64(origin+Z.of_nat(RowDispatch.pos (Image.TailRow 0))) /\
 RowFrame.frame 24 s u /\ forall i,(i<64)%nat -> vbyte (lane u 24) i=128.
Proof.
 intros [[Room [Bytes Valid]] Size] Map Lo Hi PC.
 set (a:=origin+Z.of_nat(RowDispatch.pos Image.Tails)) in *.
 set (u:=with_pc (set_reg s RAX 128) (a+5)).
 set (v:=with_pc (set_vec u 24 (from_bytes (fun _=>128))) (a+5+6)).
 assert (Path:checked_path (fun _=>false) CoreTail.no_stores a setup s v).
 { eapply next_instruction with (u:=u);[exact PC|intros x n []|reflexivity|].
   eapply next_instruction with (u:=v);[reflexivity|intros x n []|reflexivity|constructor]. }
 exists v;split;[eapply (path_in_image _ _ _ _ _ _ _ _ Path);eauto;reflexivity|].
 split.
 - unfold v;rewrite rip_with_pc. rewrite <-Size,Nat2Z.inj_add. unfold a;change (Z.of_nat(length(flat_map encode setup))) with 11;f_equal;ring.
 - split;[unfold v,u;RowFrame.updates|].
   intros i I. change (vbyte (lane (set_vec u 24 (from_bytes (fun _=>128))) 24) i=128).
   rewrite register_byte by (try exact I;intros;lia);reflexivity.
Qed.

Lemma finish code origin site s :
 linked_at code site advance -> loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(RowDispatch.pos site)) -> reg s RSP+8<=2^64 ->
 exists t,Guard.run (RowDispatch.permissions code origin (within (reg s RSP) 8)) CoreTail.no_stores 2 s=Some t /\
 rip t=load 8 s (reg s RSP) /\ reg t RSP=w64(reg s RSP+8) /\ reg t R8=w64(reg s R8+64) /\
 (forall a,byte t a=byte s a) /\ (forall g,g<>R8 -> g<>RSP -> reg t g=reg s g) /\ forall z j,lane t z j=lane s z j.
Proof.
 intros [Room [Bytes Valid]] Map Lo Hi PC Fit.
 set (a:=origin+Z.of_nat(RowDispatch.pos site)) in *.
 set (u:=with_pc (set_flags (set_reg s R8 (trunc 64 (trunc 64 (reg s R8)+64)))
    (Some (trunc 64 (trunc 64 (reg s R8)+64)=?0)) (Some (2^64<=?trunc 64 (reg s R8)+64))) (a+4)).
 set (t:=with_pc (set_reg u RSP (w64(reg u RSP+8))) (load 8 u (reg u RSP))).
 assert (Path:checked_path (within (reg s RSP) 8) CoreTail.no_stores a advance s t).
 { eapply next_instruction with (u:=u);[exact PC|intros x n []|reflexivity|].
   eapply next_instruction with (u:=t);[reflexivity| |reflexivity|constructor].
   intros x n [[= <- <-]|[]]. change (Guard.span_ok (within (reg s RSP) 8) (reg s RSP) 8=true). apply span_within;[apply (proj1 (reg_range s RSP))|exact Fit|lia|lia]. }
 exists t;split;[eapply (path_in_image _ _ _ _ _ _ _ _ Path);eauto;reflexivity|].
 unfold t,u. split;[apply w64_small,load8_range|].
 split;[rewrite reg_with_pc,reg_set_reg_same;apply w64_idem|].
 split.
 - autorewrite with reads.
   change (trunc 64 (reg s R8)) with (w64 (reg s R8));rewrite (w64_small _ (reg_range _ _));apply w64_idem.
 - split;[reflexivity|]. split;[|reflexivity]. intros g A B.
   repeat first [progress autorewrite with reads|rewrite reg_set_reg_other by congruence];reflexivity.
Qed.

Definition read_set s x := permitted_data s x || within (reg s RSP) 8 x.
Definition returned s t :=
 rip t=load 8 s (reg s RSP) /\ reg t RSP=w64(reg s RSP+8) /\ reg t R8=w64(reg s R8+64) /\
 (forall a,byte t a=byte s a) /\ (forall g,RowFrame.saved g -> g<>R8 -> g<>RSP -> reg t g=reg s g) /\
 (forall z k,((z<8)%nat \/ (16<=z)%nat) -> z<>24%nat -> lane t z k=lane s z k) /\
 forall j i,(j<8)%nat -> (i<64)%nat -> vbyte (lane t (8+j)%nat) i=RowDispatch.row s j i.

Lemma finish_rows origin site code s u :
 linked_at code site advance -> loaded u origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip u=w64(origin+Z.of_nat(RowDispatch.pos site)) -> reg s RSP+8<=2^64 -> prefix s 8 u ->
 exists t,Guard.run (RowDispatch.permissions code origin (within (reg s RSP) 8)) CoreTail.no_stores 2 u=Some t /\
 returned s t.
Proof.
 intros Link Map Lo Hi PC Stack [[M G] Bytes Other].
 assert (SP:reg u RSP=reg s RSP) by (apply G;repeat split;discriminate).
 assert (Off:reg u R8=reg s R8) by (apply G;repeat split;discriminate).
 destruct (finish _ _ _ _ Link Map Lo Hi PC ltac:(now rewrite SP)) as [t [Ret [Back [Top [Next [Mem [Regs V]]]]]]].
 exists t;split;[now rewrite <-SP|]. unfold returned;rewrite Back,Top,Next,SP,Off,(load_ext 8 u s _ (fun _ _=>M _)).
 do 3 (split;[reflexivity|]). split;[intro;now rewrite Mem,M|repeat split].
 - intros g Saved A B;now rewrite Regs,G.
 - intros z k Outside _;rewrite V;apply Other,Outside.
 - intros j i J I;unfold vbyte;rewrite V;apply Bytes;assumption.
Qed.

Lemma initial_frame s u t : RowFrame.frame 24 s u -> returned u t -> returned s t.
Proof.
 intros [M G V] [Back [Top [Next [Mem [Regs [Other Bytes]]]]]].
 assert (Args:inputs s u) by (constructor;assumption).
 assert (SP:reg u RSP=reg s RSP) by (apply G;repeat split;discriminate).
 assert (Off:reg u R8=reg s R8) by (apply G;repeat split;discriminate).
 unfold returned;rewrite Back,Top,Next,SP,Off,(load_ext 8 u s _ (fun _ _=>M _)).
 do 3 (split;[reflexivity|]). split;[intro;now rewrite Mem,M|repeat split].
 - intros;now rewrite Regs,G.
 - intros;now rewrite Other,V.
 - intros j i J I;rewrite Bytes by assumption;apply (proj2(proj2(data_at _ _ Args j))).
Qed.

Definition native code := forall origin s,
 loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(RowDispatch.pos Image.Tails)) -> reg s RSP+8<=2^64 ->
 (forall j,(j<8)%nat -> fits s j) ->
 exists n t,Guard.run (RowDispatch.permissions code origin (read_set s)) CoreTail.no_stores n s=Some t /\ returned s t.

Theorem checked code : link code -> MixedRows.native code -> native code.
Proof.
 intros [Setup Advance] Rows origin s Map Lo Hi PC Stack Bounds.
 destruct (mark _ _ _ Setup Map Lo Hi PC) as [u [Init [At [[M G V] Mark]]]].
 assert (Args:inputs s u) by (constructor;assumption).
 destruct (Rows origin u (RowDispatch.loaded_after _ _ _ _ _ _ Init Map) Lo Hi At
   ltac:(intros j J;apply (proj2 (proj1 (proj2 (data_at s u Args j)))),Bounds,J) Mark)
   as [n [v [Body [End Prefix]]]].
 assert (SP:reg u RSP=reg s RSP) by (apply G;repeat split;discriminate).
 pose proof (RowDispatch.loaded_after _ _ _ _ _ _ Body (RowDispatch.loaded_after _ _ _ _ _ _ Init Map)) as Mapped.
 destruct (finish_rows _ _ _ _ _ Advance Mapped Lo Hi End ltac:(now rewrite SP) Prefix) as [t [Exit Result]].
 exists (2+(n+2))%nat,t;split.
 - eapply run_append;[eapply run_weaken_reads;[|exact Init];intros x Bad;discriminate|].
   eapply run_append; eapply run_weaken_reads;[|exact Body| |exact Exit].
   + intros x Present;unfold read_set;apply orb_true_iff;left.
     apply existsb_exists in Present as [j [J Read]];apply existsb_exists;exists j.
     split;[exact J|now rewrite <-(proj1 (data_at s u Args j))].
   + intros x Read;unfold read_set;apply orb_true_iff;right;now rewrite <-SP.
 - apply (initial_frame s u t);[constructor;assumption|exact Result].
Qed.
