(* The caller interprets EAX, optionally substitutes the sentinel, advances
   one 40-byte descriptor, and tests the decremented 64-bit loop counter. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits Instr State Step.
From Machine.core.theory Require Import Basics Images Program BranchTree Reads.
From Machine.core.theory Require Permissions BlockAccess Policy Symbolic.
From Ed25519Simd.VerifyBatch Require StrictBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation text:=StrictBytes.symbol_bytes.
Local Definition images:list image:=[(0,text)].
Local Definition stop off:=(off=?17)||(off=?29)||(off=?62).
Local Definition decision (second:bool):=if second then 38 else 25.
Local Definition path (second:bool):=match build 8 images stop (decision second) with
 | Some p=>p|None=>End end.
Local Definition after_key:=Eval vm_compute in path false.
Local Definition after_signature:=Eval vm_compute in path true.
Definition policy row:=State.Policy (Permissions.within (row+8) 8).
Definition result base s t (second admitted:bool) :=
 let row:=reg s R10 in let count:=reg s R11 in
 let advance:=second || negb admitted in
 rip t=w64(base+if advance then (if count=?1 then 62 else 17) else 29) /\
 reg t R10=(if advance then w64(row+40) else row) /\
 reg t R11=(if advance then count-1 else count) /\
 (forall g,g<>RAX -> g<>R10 -> g<>R11 -> reg t g=reg s g) /\
 (if admitted then forall x,byte t x=byte s x
  else load 8 t (row+8)=base+73 /\ forall x,~(row+8<=x<row+16) -> byte t x=byte s x).

Theorem checked base s (second admitted:bool) :
 loaded s base text -> (0<=base /\ base+Z.of_nat(length text)<=2^64) ->
 (forall j,(j<length text)%nat -> State.writable (policy (reg s R10)) (base+Z.of_nat j)=false) ->
 rip s=w64(base+decision second) -> reg s RAX=Z.b2z admitted ->
 0<reg s R11 -> reg s R10+16<=2^64 ->
 exists n t,G.run (BlockAccess.text_only base text) (policy (reg s R10)) n s=Some t /\ result base s t second admitted.
Proof.
 intros Map Fit RO PC AX Count Row.
 assert (X:forall j,(j<length text)%nat -> G.executable (BlockAccess.text_only base text) (base+Z.of_nat j)=true) by apply BlockAccess.text_executable.
 assert (Permit:permitted (policy (reg s R10)) (reg s R10+8) 8=true).
 { unfold permitted;apply forallb_forall;intros j J;apply in_seq in J;apply Permissions.within_spec;lia. }
 pose proof (w64_range (gprs s R11)) as CR;fold (reg s R11) in CR.
 pose proof (w64_range (gprs s R10)) as RR;fold (reg s R10) in RR.
 assert(Dec:trunc 64 (reg s R11-1)=reg s R11-1) by (apply Z.mod_small;lia).
 assert(Address:w64(reg s R10+0+8*1)=reg s R10+8) by (rewrite Z.add_0_r;apply w64_small;lia).
 assert(Rel:w64 (base+49+24)=base+73).
 { replace (base+49+24) with (base+73) by ring;apply w64_small;
   change (0<=base /\ base+137<=2^64) in Fit;lia. }
 assert(Sentinel:w64(base+73)=base+73) by (rewrite <-Rel at 2;f_equal;ring).
 destruct second;[eapply (in_symbol _ _ base text 8 stop _ after_signature _ _ Map Fit RO X PC ltac:(vm_compute;reflexivity))
                 |eapply (in_symbol _ _ base text 8 stop _ after_key _ _ Map Fit RO X PC ltac:(vm_compute;reflexivity))].
 all: unfold after_key,after_signature,result;destruct admitted;
   cbn [pre exec holds set_zf tuple ea disp_value option_map width_bits writes_result alu_result Z.b2z negb orb] in *;
   repeat rewrite ?reg_with_pc,?reg_set_flags,?zf_with_pc,?zf_set_flags,?AX;
   cbv beta iota.
 all: try change (trunc 32 (Z.land 1 1) =? 0) with false.
 all: try change (trunc 32 (Z.land 0 0) =? 0) with true.
 all: cbv beta iota;repeat split;try solve [intros ? ? []].
 all: try solve [intros g A B C;reflexivity].
 all: try reflexivity.
 all: assert (Flag:(reg s R11-1=?0)=(reg s R11=?1)) by
   (destruct (Z.eqb_spec (reg s R11) 1);subst;apply Z.eqb_eq || apply Z.eqb_neq;lia).
 all: assert (Add:w64 ((reg s R10 mod 2^64+40 mod 2^64) mod 2^64)=w64(reg s R10+40))
   by (rewrite <-Z.add_mod by lia;apply w64_idem).
 all: unfold set_zf,store.
 Local Ltac clean Address Permit Dec Rel Flag := repeat first [rewrite reg_with_pc|rewrite reg_set_flags|rewrite zf_with_pc|rewrite zf_set_flags
   |rewrite reg_with_mem|rewrite reg_set_reg_same|rewrite reg_set_reg_other by discriminate
   |rewrite w64_idem|rewrite Address|rewrite Permit|rewrite Dec|rewrite Rel|rewrite Flag
   |progress cbv beta iota zeta delta [option_map] ].
 all: clean Address Permit Dec Rel Flag; destruct (reg s R11=?1) eqn:Last;cbv beta iota;clean Address Permit Dec Rel Flag;
   repeat split;try solve [intros ? ? []|reflexivity|apply w64_small;lia|apply Add].
 all: try solve [intro;reflexivity].
 all: try solve [transitivity (w64(base+73));[apply (Symbolic.load_as_stored _ s);intro;reflexivity|exact Sentinel]].
 all: try solve [intros x Out;apply (Symbolic.byte_as_stored _ s (reg s R10+8) 8 (byte_of (base+73)));[intro;reflexivity|lia]].
 all: try (intros g A B C;destruct g;contradiction || reflexivity).
Qed.
