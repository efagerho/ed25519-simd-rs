(* Read the two pointers from the descriptor on the physical machine. The
   return address push is the only memory change during a classifier call. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import State Instr Step Bits.
From Machine.core.theory Require Import Program Images Basics.
From Machine.core.theory Require Permissions BlockAccess Policy GuardedRun.
From Ed25519Simd.VerifyBatch Require AdmissionCall AdmissionDecision StrictBytes PointBytes Policy.
From Ed25519 Require Simd0376.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Definition field (second:bool):=if second then 8 else 0.
Definition insn (second:bool):=MOVrm W64 RDI (Mem R10 None (if second then Disp8 8 else NoDisp)).
Definition pointer s second:=load 8 s (reg s R10+field second).
Definition test s x:=Simd0376.admittedb (Signature.little_endian (Policy.octets (byte s) x 32)).
Definition preserved s t:=forall g,g<>RAX -> g<>RDX -> g<>RDI -> reg t g=reg s g.
Definition outside_slot sp s t:=forall x,~(sp-8<=x<sp) -> byte t x=byte s x.

Section Row.
Variables (bias:Z) (p:G.permissions) (pol:policy).
Local Notation images:=AdmissionCall.images.
Hypothesis X:BlockAccess.executable (G.executable p) bias images.

Lemma invoke s second :
 let sp:=reg s RSP in let row:=reg s R10 in let ptr:=pointer s second in
 let next:=bias+AdmissionCall.site second+5 in
 images_ok bias images s -> rip s=w64(bias+StrictBytes.address+(if second then 29 else 17)) ->
 8<=sp -> row+16<=2^64 -> ptr+32<=2^64 ->
 (forall x,sp-8<=x<sp -> ~(ptr<=x<ptr+32) /\
   ~(bias+PointBytes.address<=x<bias+PointBytes.address+Z.of_nat(length PointBytes.symbol_bytes))) ->
 G.span_ok (G.readable p) (row+field second) 8=true ->
 GuardedRun.includes p (AdmissionCall.access bias ptr sp) -> Policy.includes pol (AdmissionCall.writes sp) ->
 exists n t,G.run p pol n s=Some t /\ rip t=w64 next /\ reg t RAX=Z.b2z (test s ptr) /\
 preserved s t /\ outside_slot sp s t.
Proof.
 intros sp row ptr next Im PC Stack Row Point Apart Data [Text Read] Write.
 set (off:=StrictBytes.address+(if second then 29 else 17)).
 set (len:=if second then 4%nat else 3%nat).
 assert (F:fetch images off=Some(len,insn second)) by (destruct second;vm_compute;reflexivity).
 assert (A:ea s (tuple (insn second)) (bias+off+Z.of_nat len)
   (Mem R10 None (if second then Disp8 8 else NoDisp))=row+field second).
 { pose proof (w64_range (gprs s R10)) as RR;fold (reg s R10) in RR;fold row in RR.
   destruct second;cbn [insn field tuple ea disp_value];fold row;rewrite Z.add_0_r;apply w64_small;lia. }
 assert (D:Permissions.data_allowed (G.readable p) s (bias+off+Z.of_nat len) (insn second)).
 { unfold Permissions.data_allowed;apply Permissions.single_span;rewrite A;exact Data. }
 set (child:=with_pc (set_reg s RDI ptr) (bias+AdmissionCall.site second)).
 assert (One:G.step p pol s=Some child).
 { rewrite (BlockAccess.fetched p pol bias images off len (insn second) s Im X ltac:(unfold off;now rewrite Z.add_assoc) F D).
   unfold insn;cbn [exec];unfold insn in A;rewrite A;unfold child;f_equal;f_equal;unfold off,len,AdmissionCall.site;
     destruct second;cbn [Z.of_nat];ring. }
 assert (CD:reg child RDI=ptr) by (unfold child;rewrite Reads.reg_with_pc,Reads.reg_set_reg_same;apply w64_small,Memory.load8_range).
 assert (CS:reg child RSP=sp) by reflexivity.
 assert (CM:images_ok bias images child) by exact Im.
 destruct (AdmissionCall.resumes bias child second CM eq_refl ltac:(now rewrite CS) ltac:(now rewrite CD)
   ltac:(rewrite CS,CD;exact Apart)) as (k & t & Run & At & _ & Bit & Reg & Mem).
 rewrite CD,CS in Run;exists (S k),t;split.
 - cbn [G.run];rewrite One;eapply Permissions.run_weaken;eassumption.
 - split;[exact At|split;[rewrite CD in Bit;exact Bit|split]].
   + intros g N M I;rewrite Reg by assumption;unfold child;rewrite Reads.reg_with_pc;now apply Reads.reg_set_reg_other.
   + intros x Out;unfold byte;rewrite Mem,CS;unfold write_mem.
     destruct (_ && _)%bool eqn:E;[|reflexivity]. apply andb_true_iff in E as [L H];
       apply Z.leb_le in L;apply Z.ltb_lt in H;exfalso;apply Out;lia.
Qed.
End Row.

Section Complete.
Variables (bias:Z) (p:G.permissions) (pol:policy) (s:state).
Let base:=bias+StrictBytes.address.
Let imgs:=AdmissionCall.images.
Let sp:=reg s RSP.
Let row:=reg s R10.
Let count:=reg s R11.
Let key:=pointer s false.
Let sig:=pointer s true.
Let good:=test s key && test s sig.
Local Definition frame u:=preserved s u /\ outside_slot sp s u.
Definition finished (valid:bool) t:=
 rip t=w64(base+if count=?1 then 62 else 17) /\
 reg t R10=w64(row+40) /\ reg t R11=count-1 /\
 (forall g,g<>RAX -> g<>RDX -> g<>RDI -> g<>R10 -> g<>R11 -> reg t g=reg s g) /\
 forall x,~(sp-8<=x<sp) -> byte t x=
   (if valid then mem s x else AdmissionDecision.replaced base row (mem s) x) mod 256.

Hypotheses (Map:images_ok bias imgs s) (RO:readonly bias imgs pol)
 (X:BlockAccess.executable (G.executable p) bias imgs)
 (Stack:8<=sp) (Row:row+16<=2^64) (Count:0<count)
 (Point:forall second,pointer s second+32<=2^64)
 (Apart:forall x,sp-8<=x<sp -> ~(row<=x<row+16) /\
   (forall second,~(pointer s second<=x<pointer s second+32)) /\
   ~(bias+PointBytes.address<=x<bias+PointBytes.address+Z.of_nat(length PointBytes.symbol_bytes)))
 (Data:forall second,G.span_ok (G.readable p) (row+field second) 8=true)
 (Covers:forall second,GuardedRun.includes p (AdmissionCall.access bias (pointer s second) sp))
 (StackWrites:Policy.includes pol (AdmissionCall.writes sp))
 (RowWrites:Policy.includes pol (AdmissionDecision.policy row)).

Local Lemma pointer_kept second u : frame u -> pointer u second=pointer s second.
Proof.
 intros [Reg Mem];unfold pointer;rewrite (Reg R10) by discriminate.
 apply Basics.read_le_ext;intros k K;apply Mem;intro In';fold row in In' |- *.
 apply (proj1 (Apart _ In'));destruct second;cbn [field] in *;lia.
Qed.
Local Lemma test_kept second u : frame u -> test u (pointer u second)=test s (pointer s second).
Proof.
 intro F;rewrite (pointer_kept _ _ F);unfold test;f_equal;f_equal.
 apply Policy.octets_ext;intros i I;apply (proj2 F);intro A;apply (proj1(proj2(Apart _ A)) second);lia.
Qed.
Local Lemma next_call (second:bool) u : frame u -> images_ok bias imgs u ->
 rip u=w64(base+if second then 29 else 17) -> exists n t,
 G.run p pol n u=Some t /\ rip t=w64(bias+AdmissionCall.site second+5) /\
 reg t RAX=Z.b2z (test s (pointer s second)) /\ frame t.
Proof.
 intros F Im PC.
 destruct F as [Reg Mem];pose proof (conj Reg Mem:frame u) as F.
 assert (R:reg u R10=row) by (apply Reg;discriminate).
 assert (SP:reg u RSP=sp) by (apply Reg;discriminate).
 destruct (invoke bias p pol X u second Im PC) as (k & t & Run & At & Bit & Saved & Out).
 - now rewrite SP.
 - now rewrite R.
 - rewrite (pointer_kept _ _ F);apply Point.
 - rewrite SP,(pointer_kept _ _ F);intros x I;destruct (Apart x I) as [_ [Pts Image]];auto.
 - rewrite R;apply Data.
 - rewrite SP,(pointer_kept _ _ F);apply Covers.
 - now rewrite SP.
 - exists k,t;split;[exact Run|split;[exact At|split;[now rewrite (test_kept _ _ F) in Bit|split]]].
   + intros g A B D;now rewrite Saved,Reg by assumption.
   + intros x I;rewrite <-Mem by exact I;apply Out;now rewrite SP.
Qed.

Local Lemma decide (second admitted:bool) u : frame u -> images_ok bias imgs u ->
 rip u=w64(base+AdmissionDecision.decision second) -> reg u RAX=Z.b2z admitted ->
 exists n t,G.run p pol n u=Some t /\
 (if second || negb admitted then finished admitted t else rip t=w64(base+29) /\ frame t).
Proof.
 intros [Reg Mem] Im PC AX.
 assert (R:reg u R10=row) by (apply Reg;discriminate).
 assert (C:reg u R11=count) by (apply Reg;discriminate).
 destruct (Im _ _ (or_introl eq_refl)) as [Image Fit].
 assert (Safe:forall j,(j<length StrictBytes.symbol_bytes)%nat ->
   writable (AdmissionDecision.policy row) (base+Z.of_nat j)=false).
 { intros j J;apply Bool.not_true_is_false;intro Bad;apply RowWrites in Bad.
   unfold base in Bad;rewrite (RO _ _ (or_introl eq_refl) j J) in Bad;discriminate. }
 destruct (AdmissionDecision.checked base u second admitted Image Fit ltac:(now rewrite R) PC AX
   ltac:(now rewrite C) ltac:(now rewrite R)) as (n & t & Run & At & Next & Left & Others & Bytes).
 exists n,t;split.
 - rewrite R in Run;eapply Permissions.run_weaken;[exact RowWrites| | |exact Run].
   + intros x H;apply Permissions.within_spec in H.
     specialize (X _ _ (or_introl eq_refl) (Z.to_nat (x-base)) ltac:(lia)).
     replace x with (bias+StrictBytes.address+Z.of_nat(Z.to_nat(x-base))) by (unfold base in *;lia);exact X.
   + discriminate.
 - cbv beta iota zeta in At,Next,Left,Bytes;rewrite ?C in At;rewrite ?R in Next;rewrite ?C in Left;rewrite ?R in Bytes.
   destruct second,admitted;cbn [negb orb] in *.
   all: tryif match goal with |- finished _ _ => idtac end then
    (unfold finished;split;[exact At|split;[exact Next|split;[exact Left|split]]]) else idtac.
   all: try solve [intros g A B D E K;rewrite (Others g A E K);apply Reg;assumption].
   all: try solve [intros x I;unfold byte;rewrite Bytes;exact (Mem x I)].
   all: try solve [intros x I;unfold byte;rewrite Bytes;unfold AdmissionDecision.replaced,write_mem;
      destruct ((row+8<=?x) && (x<?row+8+8))%bool;[reflexivity|exact (Mem x I)]].
   split;[exact At|split].
   + intros g A B D;destruct (gpr_eqb g R10) eqn:E;[apply gpr_eqb_eq in E;subst;exact Next|].
     destruct (gpr_eqb g R11) eqn:K;[apply gpr_eqb_eq in K;subst;exact Left|].
     rewrite Others,Reg;try assumption;try reflexivity;intro Eq;subst;discriminate.
   + intros x I;unfold byte;rewrite Bytes;exact (Mem x I).
Qed.
Local Lemma mapped n u t : images_ok bias imgs u -> G.run p pol n u=Some t -> images_ok bias imgs t.
Proof. intros I Run;eapply images_after;[exact RO|exact I|eapply Permissions.run_erases;exact Run]. Qed.

Theorem checked : rip s=w64(base+17) -> exists n t,G.run p pol n s=Some t /\ finished good t.
Proof.
 intro PC;assert (F:frame s) by (split;unfold preserved,outside_slot;intros;reflexivity).
 destruct (next_call false s F Map PC) as (a & u & A & At & Bit & U).
 replace (bias+AdmissionCall.site false+5) with (base+25) in At by (unfold AdmissionCall.site,base;ring).
 destruct (decide false (test s key) u U (mapped _ _ _ Map A) At Bit) as (b & v & B & V).
 pose proof (Permissions.run_append _ _ _ _ _ _ _ A B) as Prefix.
 unfold good;destruct (test s key) eqn:K;cbn [negb orb andb] in *.
 - destruct V as [AtV FV]. pose proof (mapped _ _ _ Map Prefix) as MV.
   destruct (next_call true v FV MV AtV) as (c & w & C & AtW & WBit & FW).
   replace (bias+AdmissionCall.site true+5) with (base+38) in AtW by (unfold AdmissionCall.site,base;ring).
   destruct (decide true (test s sig) w FW (mapped _ _ _ MV C) AtW WBit) as (d & t & D & T).
   exists ((a+b)+(c+d))%nat,t;split;[eapply Permissions.run_append;[exact Prefix|eapply Permissions.run_append;eassumption]|exact T].
 - exists (a+b)%nat,v;auto.
Qed.
End Complete.
