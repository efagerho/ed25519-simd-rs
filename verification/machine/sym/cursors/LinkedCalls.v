From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Bits State Instr Encode.
From Machine.core.theory Require Basics.
From Machine Require Import sym.assembly.Instructions sym.regions.Blocks sym.regions.RegionResult sym.regions.MemoryTrace sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.ByteExecution sym.regions.WordBounds sym.cursors.ScalarRefinement sym.regions.KnownRegisters.
Import ListNotations. Open Scope Z_scope.

(* Straight-line x86-64 callers. Call operands are symbol addresses in the
   ELF, with the signed rel32 range checked before encoding. A load bias
   relocates the caller and its callees together. The callee relation receives the
   concrete state AFTER the hardware call has pushed its continuation. *)
Inductive command :=
| Save (r:nat) | Restore (r:nat) | Copy (dst src:nat)
| Immediate (dst:nat) (imm:Z) | LeaSIB (dst base:nat) (disp:Z)
| Invoke (target:Z) | Return.
(* Each command is one core instruction; its bytes are the core encoder's. *)
Definition command_instrs pc op : list Instr.instr := match op with
 | Save r => [Instr.PUSH (gpr_nat r)] | Restore r => [Instr.POP (gpr_nat r)]
 | Copy d s => op_instrs (Program [] []) (MovReg d s)
 | Immediate d n => op_instrs (Program [] []) (Mov32 d n)
 | LeaSIB d b n => [Instr.LEA (gpr_nat d) (Instr.Mem (gpr_nat b) None (Instr.Disp32 n))]
 | Invoke target => exit_instrs (CallRel32 (target-(pc+5)))
 | Return => exit_instrs Ret end.
Definition encoding pc op := flat_map Encode.encode (command_instrs pc op).
Definition encodable pc op := match op with
 | Save r | Restore r => (r <? 16)%nat && negb (r =? 4)%nat
 | Copy d s => valid_op (Program [] []) (MovReg d s)
 | Immediate d n => valid_op (Program [] []) (Mov32 d n)
 | LeaSIB d b n => (d <? 16)%nat && ((b =? 4) || (b =? 12))%nat && signed 32 n
 | Invoke t => signed 32 (t-(pc+5))
 | Return => true end.
Definition next_pc pc op := pc + Z.of_nat (length (encoding pc op)).
(* Read the target back from the encoded call's four little-endian bytes.
   A proof of a linked caller must reach the callee at this address. *)
Definition displacement32 octets :=
 signed_value (2^31) (read_le 4 (fun i => nth (Z.to_nat i) octets 0) 0).
Definition call_destination pc target :=
 next_pc pc (Invoke target) + displacement32 (tl (encoding pc (Invoke target))).

Lemma displacement32_le_bytes d : signed 32 d=true -> displacement32 (Bits.le_bytes 4 d)=d.
Proof.
 intro Fits;unfold displacement32. replace (read_le 4 _ 0) with (d mod 2^32).
 - change (signed_value (2^31) (d mod (2*2^31))=d).
   unfold signed_value;rewrite Z.mod_mod by lia;now apply signed32_id.
 - cbn [Bits.le_bytes read_le nth]. change (Z.to_nat 0) with 0%nat.
   change (Z.to_nat (0+1)) with 1%nat; change (Z.to_nat (0+1+1)) with 2%nat;
   change (Z.to_nat (0+1+1+1)) with 3%nat. cbn [nth].
   rewrite !Zdiv_Zdiv by lia. Z.div_mod_to_equations. lia.
Qed.
Lemma call_destination_correct pc target : encodable pc (Invoke target)=true ->
 call_destination pc target=target.
Proof.
 intro Fits;change (pc+5+displacement32(Bits.le_bytes 4 (target-(pc+5))++[])=target).
 rewrite app_nil_r,displacement32_le_bytes by exact Fits;ring.
Qed.

Fixpoint assemble pc code : option (list Z) := match code with
 | [] => Some []
 | op::tail => if encodable pc op then
     option_map (app (encoding pc op)) (assemble (next_pc pc op) tail)
   else None end.

Record cpu := CPU { regs : nat->Z; vectors : nat->nat->Z; flag : option bool; mem : bytes }.
Definition set_regs s rs := CPU rs (vectors s) (flag s) (mem s).
Definition set s r v := set_regs s (put (regs s) r v).
Definition with_words s rs flat := CPU rs (vectors s) (flag s) flat.
Definition apply_stack s result := with_words s (result_regs result) (result_mem result).
Definition push s v := let '(rs, flat) := push_words (regs s) (mem s) v in with_words s rs flat.
Definition pop s r := apply_stack s (stack_step 0 0 (PopRegister r) (regs s) (mem s)).
Definition returning s := apply_stack s (stack_step 0 0 NearReturn (regs s) (mem s)).
Definition write_register s d src := set_regs s (register_write (regs s) d src).
Definition well_formed s := (forall r,word64(regs s r)) /\
 (forall j r,(j<8)%nat -> word64(vectors s j r)) /\ byte_memory(mem s).

Definition caller_step slide pc op s :=
 let next := next_pc pc op in
 let transfer ins := let result := stack_step slide next ins (regs s) (mem s) in
                     (target_ip result, apply_stack s result) in
 let assign dst src := (word (slide+next), write_register s dst src) in
 match op with
 | Save r => transfer (PushRegister r)
 | Restore r => transfer (PopRegister r)
 | Copy d r => assign d (FromRegister r)
 | Immediate d n => assign d (Unsigned32 n)
 | LeaSIB d b n => assign d (EffectiveAddress b n)
 | Invoke t =>
   let disp := read_le 4 (fun i => nth (Z.to_nat i) (tl (encoding pc (Invoke t))) 0) 0 in
   transfer (NearCall disp)
 | Return => transfer NearReturn
 end.

(* Invoke resumes only after its callee returns to the pushed continuation. *)
Fixpoint runs (call:Z->cpu->Z->cpu->Prop) slide pc code s exit_ip out : Prop :=
 match code with
 | [] => False
 | op::tail => let next := next_pc pc op in
   let '(ip, state) := caller_step slide pc op s in
   match op with
   | Invoke _ => exists mid, call ip state (word (slide+next)) mid /\
                             runs call slide next tail mid exit_ip out
   | Return => exit_ip=ip /\ out=state
   | _ => runs call slide next tail state exit_ip out
   end end.

Notation scalar_value := FlatMemory.resolve_scalar (only parsing).
Definition decode loc v := match scalar_value loc v with Some n=>word n | None=>0 end.
Definition export_state loc (s:state) m :=
 CPU (fun r=>decode loc (gpr(fst s)r)) (zmm(snd s)) (zf(fst s)) m.
(* A terminating callee is witnessed by the existing block interpreter
   and the byte replay of its own recorded events. *)
Definition callee_returns p layout loc (s:state) before exit_ip out :=
 exists final fuel events,
 returns p layout s final /\ known_registers(fst final) /\
 record_path fuel p layout (fst s)=Some(fst final,events) /\
 exit_ip=pc_word loc (rip(fst final)) /\
 out=export_state loc final (replay p loc events (snd s) before).

Definition preserved (outside:Z->Prop) (before after:bytes) := forall x, outside x -> after x=before x.
Lemma preserved_read n outside before after a :
 preserved outside before after ->
 (forall k,0<=k<Z.of_nat n -> outside(a+k)) ->
 read_le n after a=read_le n before a.
Proof. intros Keep Area; apply Basics.read_le_ext; intros k K; now apply Keep, Area. Qed.
Lemma export_words loc final m : data_words(snd final) -> byte_memory m ->
 well_formed(export_state loc final m).
Proof.
 intros [V _] M;split;[intro r;unfold export_state;cbn [regs];destruct(gpr _ r);
   cbn [decode scalar_value];try apply mod64_word;unfold word64;lia|auto].
Qed.

Lemma word_fits n : word64 n -> word n=n.
Proof. apply Z.mod_small. Qed.
Lemma put_words rs r x : (forall i,word64(rs i)) -> word64 x ->
 forall i,word64(put rs r x i).
Proof. intros W X i;unfold put;destruct Nat.eqb;auto. Qed.
Lemma set_wf s r x : well_formed s -> word64 x -> well_formed(set s r x).
Proof. intros [R [V B]] X;split;[apply put_words;assumption|auto]. Qed.
Lemma push_wf s v : well_formed s -> well_formed(push s v).
Proof.
 intros [R [V B]];split;[apply put_words;[exact R|apply mod64_word]|].
 split;[exact V|apply write_bytes_well_formed;auto using word_byte_bound].
Qed.
Lemma read_store_away m a v base k :
 disjoint a 8 base (8*Z.of_nat k+8) ->
 buffer_words(store_word m a v) base k=buffer_words m base k.
Proof.
 intros D;apply preserved_read with (outside:=fun x=>~(a<=x<a+8)).
 - intros x;apply write_outside.
 - unfold disjoint in D;cbn [Z.of_nat];lia.
Qed.

Lemma read_other_word m a v b : disjoint a 8 b 8 ->
 read_word(store_word m a v)b=read_word m b.
Proof. intro H;pose proof(read_store_away m a v b 0%nat H) as E;unfold buffer_words in E;now rewrite Z.add_0_r in E. Qed.
Lemma wf_copy s d r : well_formed s -> well_formed(set s d (regs s r)).
Proof. intro H;apply set_wf;[exact H|apply H]. Qed.

(* Shared elimination rule for the two public byte certificates. *)
Lemma lift_return p l loc tracked writable initial final before after :
 known_registers(fst initial) -> returns p l initial final ->
 byte_execution p l loc tracked writable initial final before after ->
 let out := export_state loc final after in
 callee_returns p l loc initial before (caller_pc loc) out /\
 well_formed out /\ preserved (fun x=>~writable x) before after.
Proof.
 intros K R [W [B [_ [F [fuel [es [Trace [E _]]]]]]]] out.
 split.
 - exists final,fuel,es;split;[exact R|];split;[exact(reaches_known _ _ _ _ (proj1 R) K)|].
   split;[exact Trace|].
   split;[now rewrite (proj2 R)|now rewrite <-E].
 - split;[apply export_words;[apply (W final (proj1 R))|];assumption|exact F].
Qed.

(* Fuel bounds a certificate search. Two successful searches from the same
   control state must give the same trace, even with different bounds. *)
Lemma walk_unique {A} advance n m c (x y:control*list A) :
 walk advance n c=Some x -> walk advance m c=Some y -> x=y.
Proof.
 revert m c x y;induction n;intros m c x y;destruct m;
 cbn [walk];destruct (rip c);try congruence.
 destruct (advance c) as [[next es]|];try discriminate.
 destruct (walk advance n next) as [[cx xs]|]eqn:X;try discriminate.
 destruct (walk advance m next) as [[cy ys]|]eqn:Y;try discriminate.
 specialize(IHn _ _ _ _ X Y);congruence.
Qed.
Definition functional (call:Z->cpu->Z->cpu->Prop) :=
 forall target s ip out ip' out',call target s ip out ->call target s ip' out' ->
 ip=ip' /\ out=out'.
Lemma callee_unique p l loc s before ip out ip' out' :
 callee_returns p l loc s before ip out -> callee_returns p l loc s before ip' out' ->
 ip=ip' /\ out=out'.
Proof.
 intros [f[n[es[R[_ [T[-> ->]]]]]]] [g[m[ts[S[_ [U[-> ->]]]]]]].
 pose proof(return_unique _ _ _ _ _ R S);subst g.
 pose proof(walk_unique _ _ _ _ _ _ T U);split;congruence.
Qed.
Lemma runs_unique call slide pc code s ip out ip' out' :
 functional call -> runs call slide pc code s ip out -> runs call slide pc code s ip' out' ->
 ip=ip' /\ out=out'.
Proof.
 intros F;revert pc s;induction code as [|op tail IH];[simpl;tauto|].
 intros pc s;destruct op;cbn [runs];try apply IH.
 - intros [a[A B]][b[C D]];destruct(F _ _ _ _ _ _ A C)as[_ E];subst b;eauto.
 - intros [-> ->][-> ->];auto.
Qed.

(* At callee entry, RSP points at the return address pushed by the caller. *)
Definition sysv_return (writable : Z -> Prop) (entry out : cpu) :=
 well_formed out /\ regs out 4%nat = regs entry 4%nat + 8 /\
 (forall r, In r sysv_saved -> regs out r = regs entry r) /\
 preserved (fun x => ~writable x) (mem entry) (mem out).

Lemma project_sysv_return loc s entry final after next_rsp writable :
 (forall r, scalar_value loc (gpr (fst entry) r) = Some (regs s r)) ->
 (forall r, word64 (regs s r)) -> word64 (regs s 4%nat + 8) ->
 pointer_at (fst entry) 4 8 = Some next_rsp ->
 address_of loc next_rsp = regs s 4%nat + 8 ->
 restores_rsp entry final -> preserves_sysv entry final ->
 well_formed (export_state loc final after) ->
 preserved (fun x => ~writable x) (mem s) after ->
 sysv_return writable s (export_state loc final after).
Proof.
 intros Entry Words End Addr Next Stack Saved W Frame.
 split; [exact W|]; split.
 - unfold restores_rsp in Stack; rewrite Addr in Stack; injection Stack as R.
   unfold export_state; cbn [regs]; rewrite R.
   change (word (address_of loc next_rsp) = regs s 4%nat + 8).
   now rewrite Next, word_fits.
 - split; [|exact Frame]. intros r S.
   unfold export_state; cbn [regs]; rewrite Saved by exact S.
   unfold decode; rewrite Entry; apply word_fits, Words.
Qed.

Lemma pushed_return_word s ip : word64 ip ->
 read_word (mem (push s ip)) (regs (push s ip) 4%nat) = ip.
Proof. apply write_read_word. Qed.

(* A caller may protect any bytes outside the callee's writable region
   and the eight bytes written by the call instruction itself. *)
Lemma resume_sysv_frame s ip out writable (protected : Z -> Prop) :
 word64 (regs s 4%nat - 8) ->
 (forall x, protected x -> ~writable x /\ ~(regs s 4%nat - 8 <= x < regs s 4%nat)) ->
 sysv_return writable (push s ip) out ->
 well_formed out /\ regs out 4%nat = regs s 4%nat /\
 (forall r, In r sysv_saved -> regs out r = regs s r) /\
 preserved protected (mem s) (mem out).
Proof.
 intros SP Disjoint [W [Rsp [Reg Frame]]]; split; [exact W|]; split.
 - rewrite Rsp; change (word (regs s 4%nat - 8) + 8 = regs s 4%nat).
   rewrite word_fits by exact SP; lia.
 - split.
   + intros r H; rewrite Reg by exact H.
     destruct H as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; reflexivity.
   + intros x H; destruct (Disjoint x H) as [Outside Slot].
     rewrite Frame by exact Outside; unfold push, push_words; cbn [with_words mem].
     rewrite word_fits by exact SP; apply write_outside; lia.
Qed.

Lemma runs_weaken (call view:Z->cpu->Z->cpu->Prop) :
 (forall a s r f,call a s r f -> view a s r f) ->
 forall slide code pc s r f,runs call slide pc code s r f -> runs view slide pc code s r f.
Proof.
 intros Sub slide code;induction code as [|op tail IH];intros pc s r f R;[exact R|].
 cbn [runs] in *;destruct(caller_step _ _ _ _) as [a e];destruct op;try (apply IH;exact R);try exact R.
 destruct R as [mid [C R]];exists mid;split;[apply Sub,C|apply IH,R].
Qed.
