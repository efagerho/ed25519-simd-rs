(* Iterate the physical row transformation. Every descriptor word is tied
   to the original array, including pointers in rows not yet visited. *)
From Coq Require Import ZArith Bool List Lia.
From Machine.core Require Import State Bits Step.
From Machine.core.theory Require Import Basics Images Memory.
From Machine.core.theory Require Permissions BlockAccess GuardedRun Policy.
From Ed25519Simd.VerifyBatch Require AdmissionCall AdmissionRow AdmissionDecision StrictBytes PointBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Section Batch.
Variables (bias:Z) (source:state).
Definition start:=reg source RDI.
Definition total:=reg source RSI.
Definition top:=reg source RSP.
Definition addr (i:nat):=start+40*Z.of_nat i.
Definition word_at s i f:=load 8 s (addr i+f).
Definition point i b:=word_at source i (AdmissionRow.field b).
Definition accepted i:=AdmissionRow.test source (point i false) && AdmissionRow.test source (point i true).
Definition base:=bias+StrictBytes.address.
Definition sentinel:=base+73.
Definition fields:list Z:=[0;8;16;24;32].
Definition descriptor_words n s:=forall i f,(Z.of_nat i<total) -> In f fields ->
 word_at s i f=if (i<?n)%nat && (f=?8) && negb (accepted i) then sentinel else word_at source i f.
Definition stack_slot x:=top-32<=x<top-24.
Definition private_stack x:=top-32<=x<top.
Definition array x:=start<=x<start+40*total.
Definition writes:=State.Policy (fun x=>Permissions.within (top-32) 8 x || Permissions.within start (40*total) x).
Definition data x:=Permissions.within (top-32) 8 x || Permissions.within start (40*total) x ||
 existsb (fun i=>Permissions.within (point i false) 32 x || Permissions.within (point i true) 32 x) (seq 0 (Z.to_nat total)).
Definition perms:=G.Permissions (BlockAccess.image_byte bias AdmissionCall.images) data.
Record layout:Prop:=Layout {
 stack_fit:32<=top; array_fit:start+40*total<=2^64;
 separate_array:forall x,private_stack x -> ~array x;
 immutable_points:forall i b,Z.of_nat i<total -> point i b+32<=2^64 /\
   forall x,point i b<=x<point i b+32 -> ~private_stack x /\ ~array x;
 code_ro:readonly bias AdmissionCall.images writes
}.
Hypothesis fits:layout.
Definition stable s:=forall x,~private_stack x -> ~array x -> byte s x=byte source x.
Definition regs_kept entry s:=forall g,g<>RAX -> g<>RDX -> g<>RDI -> g<>R10 -> g<>R11 ->
 reg s g=reg entry g.
Local Lemma ptr_value n s b : Z.of_nat n<total -> descriptor_words n s -> reg s R10=addr n ->
 AdmissionRow.pointer s b=point n b.
Proof.
 intros Live Words R;unfold AdmissionRow.pointer;rewrite R;unfold point.
 specialize (Words n (AdmissionRow.field b) Live ltac:(destruct b;simpl;tauto)).
 now rewrite Nat.ltb_irrefl in Words.
Qed.
Local Lemma entry_test n s b : Z.of_nat n<total -> stable s -> descriptor_words n s -> reg s R10=addr n ->
 AdmissionRow.test s (AdmissionRow.pointer s b)=AdmissionRow.test source (point n b).
Proof.
 intros Live Same Words R;rewrite ptr_value with (n:=n) by assumption.
 unfold AdmissionRow.test;f_equal;f_equal;apply Policy.octets_ext;intros k K;
 destruct (proj2 (immutable_points fits n b Live) (point n b+k) ltac:(lia));apply Same;assumption.
Qed.
Local Lemma stores x : writable writes x=true <-> stack_slot x \/ array x.
Proof. unfold writes,stack_slot,array;cbn [writable];rewrite orb_true_iff,!Permissions.within_spec;intuition lia. Qed.
Local Lemma after_run s t k : stable s -> G.run perms writes k s=Some t -> stable t.
Proof.
 intros Before Run x Stack Row;rewrite (Policy.run_confined _ _ _ _ (Permissions.run_erases _ _ _ _ _ Run) x);
 [apply Before;assumption|apply Bool.not_true_is_false;rewrite stores;unfold stack_slot,private_stack in *;intuition lia].
Qed.
Local Lemma calls i b : Z.of_nat i<total ->
 GuardedRun.includes perms (AdmissionCall.access bias (point i b) (top-24)).
Proof.
 intros I;split;[auto|]. intros x H;cbn [AdmissionCall.access G.readable] in H.
 apply orb_true_iff in H as [Point|Slot];unfold perms,data;cbn [G.readable].
 - apply orb_true_iff;right;apply existsb_exists;exists i;split;[apply in_seq;lia|].
   apply orb_true_iff;destruct b;auto.
 - apply orb_true_iff;left;apply orb_true_iff;left;replace (top-32) with (top-24-8) by ring;exact Slot.
Qed.
Local Lemma updated n s t yes : 0<=sentinel<2^64 -> Z.of_nat n<total -> reg s RSP=top-24 -> reg s R10=addr n ->
 descriptor_words n s -> yes=accepted n ->
 AdmissionRow.finished bias s yes t -> descriptor_words (S n) t.
Proof.
 intros Literal Live SP R Words -> [_ [_ [_ [_ Mem]]]] i f I F.
 pose proof (Words i f I F) as Previous.
 assert (Field:0<=f /\ f+8<=40) by (unfold fields in F;destruct F as [<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
 assert (Safe:forall x,addr i+f<=x<addr i+f+8 -> ~(reg s RSP-8<=x<reg s RSP)).
 { intros x J H;apply (separate_array fits x);[unfold private_stack;rewrite SP in H;lia|unfold array,addr in *;lia]. }
 destruct (Nat.eq_dec i n) as [->|Diff].
 - rewrite Nat.ltb_irrefl in Previous;replace (n<?S n)%nat with true by (symmetry;apply Nat.ltb_lt;lia).
   simpl andb;destruct (Z.eqb_spec f 8) as [->|Other];destruct (accepted n) eqn:V;cbn [negb andb] in Previous |- *.
   + rewrite <-Previous;apply read_le_ext;intros k K;rewrite Mem by (apply Safe;lia);reflexivity.
   + unfold word_at;unfold sentinel,base;rewrite <- (w64_small (bias+StrictBytes.address+73)).
     * apply load8_bytes;intros j J;rewrite Mem by (apply Safe;lia).
       unfold AdmissionDecision.replaced,write_mem;rewrite R.
       destruct (_ && _)%bool eqn:E;[replace (addr n+8+Z.of_nat j-(addr n+8)) with (Z.of_nat j) by ring;
       apply Z.mod_small,Z.mod_pos_bound;lia|apply andb_false_iff in E as [E|E];apply Z.leb_gt in E || apply Z.ltb_ge in E;lia].
     * exact Literal.
   + rewrite <-Previous;apply read_le_ext;intros k K;rewrite Mem by (apply Safe;lia);reflexivity.
   + rewrite <-Previous;apply read_le_ext;intros k K;rewrite Mem by (apply Safe;lia);
     unfold AdmissionDecision.replaced,write_mem;rewrite R;destruct (_ && _)%bool eqn:E;[|reflexivity].
     apply andb_true_iff in E as [L H];apply Z.leb_le in L;apply Z.ltb_lt in H;unfold fields in F;
     destruct F as [<-|[<-|[<-|[<-|[<-|[]]]]]];lia.
 - assert (Same:(i<?S n)%nat=(i<?n)%nat) by (destruct (Nat.ltb_spec i n),(Nat.ltb_spec i (S n));auto;lia).
   rewrite Same,<-Previous;apply read_le_ext;intros k K;rewrite Mem by (apply Safe;lia).
   destruct (accepted n);[reflexivity|]. unfold AdmissionDecision.replaced,write_mem;rewrite R.
   destruct ((addr n+8<=?addr i+f+k) && (addr i+f+k<?addr n+8+8))%bool eqn:E;[|reflexivity];apply andb_true_iff in E as [L H];
   apply Z.leb_le in L;apply Z.ltb_lt in H;unfold addr in *;lia.
Qed.
Local Lemma table_step i s : Z.of_nat i<total -> stable s -> descriptor_words i s ->
 images_ok bias AdmissionCall.images s -> rip s=w64(base+17) ->
 reg s RSP=top-24 -> reg s R10=addr i -> reg s R11=total-Z.of_nat i ->
 exists n t,G.run perms writes n s=Some t /\ AdmissionRow.finished bias s (accepted i) t.
Proof.
 intros I Stable Words Im PC SP R C.
 assert (PR:forall b,AdmissionRow.pointer s b=point i b) by (intro b;apply ptr_value;assumption).
 assert (Safe:forall x,top-32<=x<top-24 -> ~(addr i<=x<addr i+16)).
 { intros x A B;apply (separate_array fits x ltac:(unfold private_stack;lia));unfold addr,array in *;lia. }
 assert (CI:In (PointBytes.address,PointBytes.symbol_bytes) AdmissionCall.images) by (now right;left).
 assert (Out:forall x,top-32<=x<top-24 ->
 ~(bias+PointBytes.address<=x<bias+PointBytes.address+Z.of_nat(length PointBytes.symbol_bytes))).
 { intros x Slot In';set (j:=Z.to_nat(x-(bias+PointBytes.address))).
   assert (x=bias+PointBytes.address+Z.of_nat j) by (unfold j;lia).
   pose proof(code_ro fits _ _ CI j ltac:(unfold j;lia)) as No.
   rewrite <-H in No;assert (Yes:writable writes x=true) by (apply stores;now left);congruence. }
 destruct (AdmissionRow.checked bias perms writes s Im (code_ro fits) (BlockAccess.mapped_executable _ _))
  as (n & t & Run & Done).
 - rewrite SP;pose proof(stack_fit fits);lia.
 - rewrite R;pose proof(array_fit fits);unfold addr;lia.
 - rewrite C;lia.
 - intro b;rewrite PR;apply (proj1(immutable_points fits _ _ I)).
 - rewrite SP,R;intros x A;replace (top-24-8) with (top-32) in A by ring;split;[apply Safe,A|split;[|apply Out,A]].
   intros b Q;rewrite PR in Q;apply (proj1(proj2 (immutable_points fits _ b I) x Q));unfold private_stack;lia.
 - intro b;rewrite R;apply Permissions.span_checked.
   pose proof(array_fit fits) as Fit;pose proof(w64_range(gprs source RDI)) as Lo;fold (reg source RDI) in Lo;fold start in Lo.
   destruct b;unfold addr,AdmissionRow.field; (split;[lia|split;[lia|]]).
   all: intros k K;unfold perms,data;cbn [G.readable];apply orb_true_iff;left;apply orb_true_iff;right;
     apply Permissions.within_spec;lia.
 - intro b;rewrite SP,PR;apply calls,I.
 - rewrite SP;intros x Ok;apply stores;left;apply Permissions.within_spec in Ok;unfold stack_slot;lia.
 - rewrite R;intros x Ok;apply stores;right;apply Permissions.within_spec in Ok;unfold array,addr in *;lia.
 - exact PC.
 - exists n,t;split;[exact Run|];unfold accepted;now rewrite !entry_test with (n:=i) in Done by assumption.
Qed.

(* RSP stays below the two saved arguments. At the last row RIP advances
   to the epilogue; every preceding row takes the counted back edge. *)
Theorem rows entry n : forall i s,(0<n)%nat -> Z.of_nat i+Z.of_nat n=total ->
 images_ok bias AdmissionCall.images s -> stable s -> descriptor_words i s ->
 rip s=w64(base+17) -> reg s RSP=top-24 -> reg s R10=addr i -> reg s R11=Z.of_nat n ->
 regs_kept entry s ->
 exists k t,G.run perms writes k s=Some t /\ rip t=w64(base+62) /\ reg t RSP=top-24 /\
 regs_kept entry t /\ descriptor_words (Z.to_nat total) t.
Proof.
 induction n as [|n IH];intros i s N Total Im Bytes Words PC SP R C;intro Reg;[lia|].
 assert (I:Z.of_nat i<total) by lia.
 destruct (table_step i s I Bytes Words Im PC SP R ltac:(lia)) as (k & u & Run & Done).
 assert (Lit:0<=sentinel<2^64).
 { destruct (Im _ _ (or_introl eq_refl)) as [_ Fit];change (0<=base /\ base+137<=2^64) in Fit;unfold sentinel;lia. }
 pose proof (updated i s u _ Lit I SP R Words eq_refl Done) as Next.
 destruct Done as [At [Advance [Left [Saved _]]]].
 assert (Top:reg u RSP=top-24) by (rewrite Saved by discriminate;exact SP).
 assert (Keep:regs_kept entry u) by (intros g A B D E F;rewrite Saved,Reg by assumption;reflexivity).
 rewrite C in At,Left;destruct n as [|n].
 - exists k,u;split;[exact Run|split;[exact At|split;[exact Top|split;[exact Keep|]]]].
   replace (Z.to_nat total) with (S i) by lia;exact Next.
 - replace (Z.of_nat (S(S n))=?1) with false in At by (symmetry;apply Z.eqb_neq;lia).
   assert (Step:reg u R10=addr (S i)).
   { rewrite Advance,R;unfold addr;rewrite w64_small;pose proof(array_fit fits);pose proof(w64_range(gprs source RDI));
     fold (reg source RDI) in *;change (0<=reg source RDI<2^64) in H0;unfold start in *;lia. }
   destruct (IH (S i) u ltac:(lia) ltac:(lia)
     (images_after _ _ _ _ _ _ (code_ro fits) Im (Permissions.run_erases _ _ _ _ _ Run))
     (after_run _ _ _ Bytes Run) Next At Top Step ltac:(lia) Keep)
     as (m & t & Rest & End).
   exists (k+m)%nat,t;split;[eapply Permissions.run_append;eassumption|exact End].
Qed.
End Batch.
