From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.WordSemantics sym.cursors.LinkedCalls sym.cursors.ScalarBytes
 sym.cursors.MappedFetch core.theory.WriteTrace sym.regions.MemoryGeometry.
From Machine Require sym.cursors.Composition sym.cursors.Cutpoint.
Import ListNotations. Local Open Scope Z_scope.

(* Cross a symbol boundary with the CPU that actually reached it. CALL and
   nested RET both supply the next absolute PC. The caller can resume at any
   instruction in its text, including a return address read from memory. *)
Record cursor := Cursor { ip:Z; machine:cpu; carry:option bool; log:list store }.
Definition initial ip s c := Cursor ip s c [].
Definition absolute origin s := match loc s with Running off=>origin+off | Returned addr=>addr end.
Definition finish origin prior (r:state*list store) :=
 let '(s,ws):=r in Cursor (absolute origin s) (cpu_state s) (cf s) (log prior++ws).
Definition segment origin (text:list Z) n prior :=
 option_map (finish origin prior)
   (run n (MappedFetch.fetch origin (length text))
      (State (Running (ip prior-origin)) (machine prior) (carry prior))).
Definition bind {A B} (x:option A) (f:A->option B) := match x with Some a=>f a |None=>None end.

(* Enter a block only when its complete encoding matches the live memory at
   the cursor. All callers use the same fallthrough, flag and log handling. *)
Definition fetches p bytes :=
 fits64b (ip p) (Z.of_nat(length bytes)) &&
 (if list_eq_dec Z.eq_dec (snapshot (mem(machine p)) (ip p) (length bytes)) bytes then true else false).
Lemma fetches_spec p bytes : fetches p bytes=true <->
 fits64 (ip p) (Z.of_nat(length bytes)) /\ mapped (mem(machine p)) (ip p) bytes.
Proof.
 unfold fetches;rewrite Bool.andb_true_iff,fits64b_spec. destruct (list_eq_dec _ _ _) as [E|N].
 - split;intros [F _];split;try assumption;[now apply snapshot_is_mapped|reflexivity].
 - split;[intros [_ E];discriminate|intros [_ M];exfalso;apply N;now apply snapshot_mapped].
Qed.

Definition checked_block {A} p (encoded:option (list Z)) (result:option(cpu*A)) :=
 bind encoded (fun bs=>
   if fetches p bs then
     option_map (fun '(s,k)=>(Cursor (word(ip p+Z.of_nat(length bs))) s (carry p) (log p),k)) result
    else None).

Lemma checked_mapped {A} p bytes (result:option(cpu*A)) s k :
 mapped (mem(machine p)) (ip p) bytes -> result=Some(s,k) -> fits64 (ip p) (Z.of_nat(length bytes)) ->
 checked_block p (Some bytes) result=Some(Cursor (word(ip p+Z.of_nat(length bytes))) s (carry p) (log p),k).
Proof.
 intros M -> F;unfold checked_block;cbn [bind];now rewrite (proj2(fetches_spec _ _) (conj F M)).
Qed.

Lemma checked_fits {A} p bytes (result:option(cpu*A)) q k :
 checked_block p (Some bytes) result=Some(q,k) -> fits64 (ip p) (Z.of_nat(length bytes)).
Proof.
 unfold checked_block;cbn [bind];destruct (fetches _ _) eqn:F;[intros _;exact (proj1 (proj1(fetches_spec _ _) F))|discriminate].
Qed.

Lemma checked_inv {A} p bytes (result:option(cpu*A)) q k :
 checked_block p (Some bytes) result=Some(q,k) ->
 exists s, result=Some(s,k) /\ mapped (mem(machine p)) (ip p) bytes /\
   q=Cursor (word(ip p+Z.of_nat(length bytes))) s (carry p) (log p).
Proof.
 unfold checked_block;cbn [bind];destruct (fetches _ _) eqn:F;[|discriminate].
 destruct result as [[s b]|];[|discriminate]. intros [= <- <-];exists s;split;[reflexivity|].
 split;[exact (proj2 (proj1(fetches_spec _ _) F))|reflexivity].
Qed.

(* If replacing an auxiliary input preserves the CPU and the observed part
   of the result, fetching the block preserves the same cursor as well. *)
Lemma checked_replace {A B} p bytes (u:option(cpu*A)) (v:option(cpu*B))
 (agree:A->B->Prop) q k :
 (forall s, u=Some(s,k) -> exists l,v=Some(s,l) /\ agree k l) ->
 checked_block p bytes u=Some(q,k) ->
 exists l,checked_block p bytes v=Some(q,l) /\ agree k l.
Proof.
 destruct bytes as [bs|];[|discriminate]. intros Replace One.
 pose proof (checked_fits _ _ _ _ _ One) as Fit;apply checked_inv in One as [s [Eval [Map ->]]].
 destruct (Replace s Eval) as [l [Next Agl]]. exists l;split;[now apply checked_mapped|exact Agl].
Qed.

Lemma ensures_bind {A B : Type} (step : option A) (next : A -> option B) (middle:A->Prop) (post:B->Prop):
 Composition.ensures (Composition.output step) middle ->
 (forall a,middle a -> Composition.ensures (Composition.output (next a)) post) ->
 Composition.ensures (Composition.output (bind step next)) post.
Proof.
 intros [[a R] All] Continue. specialize (All a R). unfold Composition.output in R. rewrite R. exact (Continue a All).
Qed.

Definition accounted (entry:cpu) (allowed:Z->Prop) p :=
 confined allowed (log p) /\ forall x,mem (machine p) x=WriteTrace.replay (mem entry) (log p) x.
Lemma initial_accounted e allowed start c : accounted e allowed (initial start e c).
Proof. split;[constructor|reflexivity]. Qed.

Lemma replay_equal m m' ws : (forall x,m x=m' x) ->
 forall x,WriteTrace.replay m ws x=WriteTrace.replay m' ws x.
Proof.
 revert m m';induction ws as [|w ws IH];intros m m' E x;[apply E|].
 apply IH;intro y;unfold commit,ByteRanges.write_bytes;destruct (_ && _)%bool;auto.
Qed.
Lemma append_accounted e allowed p pc s c ws : accounted e allowed p -> confined allowed ws ->
 (forall x,mem s x=WriteTrace.replay (mem (machine p)) ws x) ->
 accounted e allowed (Cursor pc s c (log p++ws)).
Proof.
 intros [W M] S F;split;[apply Forall_app;auto|].
 intro x;cbn [log machine];rewrite replay_app,F;apply replay_equal,M.
Qed.

(* The suffix is both the extension to the incoming log and the memory
   update between these two particular instruction boundaries. *)
Definition extends_log region p q:=exists ws,log q=log p++ws /\ confined region ws /\
 forall x,mem(machine q) x=replay (mem(machine p)) ws x.

Lemma account_history e region p q : accounted e region p -> extends_log region p q -> accounted e region q.
Proof.
 intros Paid [ws [L [W M]]];destruct q as [pc s c logs];cbn [log machine] in L,M;subst logs;
 apply append_accounted;[exact Paid|exact W|exact M].
Qed.

(* The PC may be an in-symbol offset, a relative call target outside the
   symbol, or the absolute address popped by RET. *)
Lemma segment_history region o text n p off t ws : ip p=o+off -> mapped (mem(machine p)) o text ->
 (forall x,o<=x<o+Z.of_nat(length text) -> ~region x) ->
 run n (ScalarBytes.fetch o text) (ScalarBytes.State (ScalarBytes.Running off) (machine p) (carry p))=Some(t,ws) ->
 confined region ws -> let q:=finish o p (t,ws) in
 segment o text n p=Some q /\ extends_log region p q.
Proof.
 intros PC Code Sep R Safe q;split.
 - unfold segment;rewrite PC;replace (o+off-o) with off by ring;now rewrite (run_lift _ _ _ _ _ _ _ R Safe Code Sep).
 - exists ws;split;[reflexivity|split;[exact Safe|intro x;exact (f_equal (fun m=>m x) (ScalarBytes.steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ R)))]].
Qed.

Definition available e (allowed:Z->Prop) base text := mapped (mem e) base text /\
 forall x,base<=x<base+Z.of_nat(length text) -> ~allowed x.

Lemma image_after e allowed p origin text : accounted e allowed p -> mapped (mem e) origin text ->
 (forall x,origin<=x<origin+Z.of_nat(length text)->~allowed x) -> mapped (mem(machine p)) origin text.
Proof. intros [W M] Code Sep i I;rewrite M;exact (keep_image _ _ _ _ _ Code Sep W i I). Qed.

(* Stop on the first RET. A step at a running PC that cannot be decoded
   still fails. The fuel counts instructions, including RET itself. *)
Definition at_return s := match loc s with Returned _=>true | Running _=>false end.
Definition until_return fuel := Cutpoint.until fuel at_return.

Lemma until_exact origin size k : forall fuel s t ws back, (k<=fuel)%nat ->
 run k (MappedFetch.fetch origin size) s=Some(t,ws) -> loc t=Returned back ->
 until_return fuel (MappedFetch.fetch origin size) s=Some(t,ws).
Proof.
 intros fuel s t ws back B R Ret. assert (Stopped:forall u,at_return u=true -> MappedFetch.fetch origin size u=None).
 { intros [[off|ip] cpu c];[discriminate|reflexivity]. }
 eapply (Cutpoint.terminal_exact at_return _ Stopped k);[exact B|exact R|unfold at_return;now rewrite Ret].
Qed.

Definition returning origin size fuel p :=
 option_map (finish origin p)
  (until_return fuel (MappedFetch.fetch origin size)
   (State (Running (ip p-origin)) (machine p) (carry p))).

(* Memory and store events come from the same fetched instructions even if
   the input did not satisfy a routine's calling convention. *)
Lemma fetched_memory origin size s t ws : MappedFetch.fetch origin size s=Some(t,ws) ->
 mem(cpu_state t)=WriteTrace.replay (mem(cpu_state s)) ws.
Proof.
 intro F;unfold MappedFetch.fetch in F.
 apply (steps_memory origin (snapshot (mem(cpu_state s)) origin size) s).
 rewrite <- (app_nil_r ws) at 1;eapply Trace.advance;[exact F|constructor].
Qed.

Section Memory.
Variables (origin:Z) (size:nat).
Local Notation tick := (MappedFetch.fetch origin size).
Lemma run_memory n : forall s t ws,run n tick s=Some(t,ws) ->
 mem(cpu_state t)=WriteTrace.replay (mem(cpu_state s)) ws.
Proof.
 induction n as [|n IH];intros s t ws R;[injection R as <- <-;reflexivity|].
 cbn [run] in R;destruct(tick s) as [[u head]|] eqn:F;[|discriminate].
 destruct(run n tick u) as [[last tail]|] eqn:T;[|discriminate].
 injection R as <- <-;rewrite replay_app,<-(fetched_memory _ _ _ _ _ F);exact (IH _ _ _ T).
Qed.

Lemma returned_run fuel : forall s t ws,until_return fuel tick s=Some(t,ws) ->
 exists n back, (n<=fuel)%nat /\ run n tick s=Some(t,ws) /\ loc t=Returned back.
Proof.
 intros s t ws R;destruct (Cutpoint.sound _ _ _ _ _ _ R) as [n [B [Run End]]].
 unfold at_return in End;destruct (loc t) as [off|back] eqn:At;[discriminate|].
 exists n,back;auto.
Qed.
End Memory.

Definition replays e p := forall x,mem(machine p) x=WriteTrace.replay (mem e) (log p) x.
Lemma composed_memory e p origin s ws : replays e p ->
 mem(cpu_state s)=WriteTrace.replay (mem(machine p)) ws -> replays e (finish origin p (s,ws)).
Proof.
 intros P M x;cbn [finish machine log];rewrite M,replay_app;apply replay_equal,P.
Qed.
Lemma segment_memory e p origin text n q : replays e p -> segment origin text n p=Some q -> replays e q.
Proof.
 intros P;unfold segment;destruct(run _ _ _) as [[s ws]|] eqn:R;[|discriminate].
 intro H;injection H as <-;apply composed_memory;[exact P|exact (run_memory _ _ _ _ _ _ R)].
Qed.
Lemma returning_memory e p origin size fuel q : replays e p -> returning origin size fuel p=Some q -> replays e q.
Proof.
 intros P;unfold returning;destruct(until_return _ _ _) as [[s ws]|] eqn:R;[|discriminate].
 intro H;injection H as <-;apply composed_memory;[exact P|].
 destruct(returned_run _ _ _ _ _ _ R) as [n [back [_ [Run _]]]];exact (run_memory _ _ _ _ _ _ Run).
Qed.
