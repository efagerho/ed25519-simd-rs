From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess.
From Machine.core.theory Require Import Symbolic SymbolicPacking.
From Machine.core.theory Require Permissions.
From Ed25519Simd.KeyTable Require ObjectBytes Pack Rows Image.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=ObjectBytes.symbol_bytes.

Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition transpose := Eval vm_compute in block 756 48.
Definition jump := Eval vm_compute in block 1076 1.
Definition loads := Eval vm_compute in block 1168 5.
Definition first := Eval vm_compute in block 1207 16.
Definition branch := Eval vm_compute in block 1314 2.
Definition rest := Eval vm_compute in block 1323 76.
Lemma blocks : decode_block 48 [(0,code)] 756=Some transpose /\ decode_block 1 [(0,code)] 1076=Some jump /\
 decode_block 5 [(0,code)] 1168=Some loads /\ decode_block 16 [(0,code)] 1207=Some first /\
 decode_block 2 [(0,code)] 1314=Some branch /\ decode_block 76 [(0,code)] 1323=Some rest.
Proof. vm_compute;repeat split. Qed.
Definition ticks:=(48+(1+(5+(16+(2+76)))))%nat.

(* The lanes after the transpose, and after the three literal loads. *)
Definition transposed : file := Eval vm_compute in
 match interpret (fun _=>None) (fun _=>false) 0 (fun _ _=>None) transpose identity [] with Some (R,_)=>R | None=>[] end.
Lemma transposes : interpret (fun _=>None) (fun _=>false) 0 (fun _ _=>None) transpose identity []=Some (transposed,[]).
Proof. vm_compute;reflexivity. Qed.
Definition literal k j:=le_value (firstn 8 (skipn (2048+64*k+8*j) code)).
Definition literal_lanes k:=lanes (fun j=>Lit (literal k j)) 8.
Definition staged:=put (put (put transposed 28 (literal_lanes 0)) 29 (literal_lanes 1)) 30 (literal_lanes 2).

(* R13 and R14 address the positive and negative entries of digit [d] in
   the table at [dst]; k1 enables lanes 2 to 6. *)
Definition base d (g:gpr):=match g with R13=>Some (1280+160*d) | R14=>Some (1280-160*d) | _=>None end.
Definition row_bytes d k:=existsb (fun j=>let p:=1280+160*d+2720*Z.of_nat j in let n:=1280-160*d+2720*Z.of_nat j in
 ((p<=?k) && (k<?p+160)) || ((n<=?k) && (k<?n+160))) (seq 0 8).
Lemma base_spec d g b : base d g=Some b -> g=R13 /\ b=1280+160*d \/ g=R14 /\ b=1280-160*d.
Proof. destruct g;cbn [base];intro B;try discriminate B;[left|right];split;congruence. Qed.
Definition mask k (j:nat):=if Nat.eqb k 1 then Some (Z.testbit 124 (Z.of_nat j)) else None.
Fixpoint word w:=match w with Pack.Input i j=>Entry (Image.reg_for i) j | Pack.Literal z=>Lit z
 | Pack.Subtract z w=>Minus z (word w) | Pack.Unknown=>Unknown end.
Definition index d (sign:bool) j i:=160+(if sign then 20*d else -(20*d))+340*Z.of_nat j+Z.of_nat i.
Definition check d:=match interpret (base d) (row_bytes d) 21760 mask first staged [] with
 | Some (R,M)=>match interpret (base d) (row_bytes d) 21760 mask rest R M with
   | Some (_,N)=>forallb (fun sign=>forallb (fun j=>forallb (fun i=>
       qword_eqb (find N (index d sign j i)) (word (Pack.signed_word sign i j))) (seq 0 20)) (seq 0 8)) [true;false]
   | None=>false end
 | None=>false end.
Lemma checked d : 1<=d<=8 -> check d=true.
Proof.
 intro D;assert (d=1\/d=2\/d=3\/d=4\/d=5\/d=6\/d=7\/d=8) as Cases by lia.
 destruct Cases as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];vm_compute;reflexivity.
Qed.

Lemma word_known sign i j : known (word (Pack.signed_word sign i j))=true.
Proof.
 destruct sign;unfold Pack.signed_word;
 repeat match goal with |- context[(?a <? ?b)%nat] => destruct (a <? b)%nat end;reflexivity.
Qed.
Lemma word_value c w : value c (word w)=Rows.eval (fun j i=>lane c (Image.reg_for i) j) w.
Proof. induction w;cbn [word value Rows.eval];congruence. Qed.

(* Row [key] of digit [d] in the signed table; [pos] selects +d or -d. *)
Definition row dst d (pos:bool) key:=(if pos then dst+1280+160*d else dst+1280-160*d)+2720*key.
Definition rows dst d x:=exists (pos:bool) key,0<=key<8 /\ row dst d pos key<=x<row dst d pos key+160.
Lemma row_bytes_rows dst d x : row_bytes d (x-dst)=true -> rows dst d x.
Proof.
 unfold row_bytes;rewrite existsb_exists;intros (j & J & R);apply in_seq in J.
 apply orb_true_iff in R as [R|R];apply andb_true_iff in R as [L H];apply Z.leb_le in L;apply Z.ltb_lt in H;
 [exists true|exists false];exists (Z.of_nat j);unfold row;lia.
Qed.

Section Packing.
Variables (bias dst d:Z) (perm:G.permissions) (pol:policy).
Local Notation o:=(bias+ObjectBytes.address).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (text:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (literals:forall x,o+2048<=x<o+2280 -> G.readable perm x=true)
 (digit:1<=d<=8) (cells:0<=dst /\ dst+21760<=2^64)
 (writes:forall x,rows dst d x -> writable pol x=true)
 (aligned:o mod 64=0).

(* The run is proved under the stores to the rows alone, which confines it. *)
Let narrow:=Policy (fun x=>writable pol x && row_bytes d (x-dst)).
Local Lemma narrow_ro j : (j<length code)%nat -> writable narrow (o+Z.of_nat j)=false.
Proof. intro J;cbn [writable narrow];rewrite (ro j J);reflexivity. Qed.
Local Lemma narrow_rows k : row_bytes d k=true -> writable narrow (dst+k)=true.
Proof.
 intro K;cbn [writable narrow];replace (dst+k-dst) with k by ring;rewrite K,writes;[reflexivity|].
 apply row_bytes_rows;replace (dst+k-dst) with k by ring;exact K.
Qed.
Local Lemma length_code : Z.of_nat(length code)=2280.
Proof. reflexivity. Qed.

Lemma transposition s : loaded s o code -> rip s=w64(o+756) ->
 exists t,G.run perm narrow 48 s=Some t /\ rip t=w64(o+1076) /\ vector_only s t /\ agree s dst transposed [] t.
Proof.
 intros Map PC.
 destruct (interpret_run perm narrow o code 756 48 transpose s dst 0 (fun _=>None) (fun _=>false) (fun _ _=>None)
   identity [] transposed [] s Map fit narrow_ro text (proj1 blocks) eq_refl ltac:(lia) ltac:(intros k K;discriminate K)
   PC ltac:(split;intros;discriminate) ltac:(apply agree_empty;intros z j J K;rewrite get_identity by assumption;reflexivity)
   transposes) as (t & Run & At & V & A).
 exists t;split;[exact Run|split;[rewrite At;reflexivity|split;[exact V|exact A]]].
Qed.

Lemma jumps u : loaded u o code -> rip u=w64(o+1076) ->
 exists t,G.run perm narrow 1 u=Some t /\ rip t=w64(o+1168) /\ flags_only u t.
Proof.
 intros Map PC;pose proof length_code;unfold flags_only.
 symbolic Map fit narrow_ro text (proj1 (proj2 blocks)).
 all: intros;sym_eval;reflexivity.
Qed.

Lemma literal_load s k j : loaded s o code -> (k<3)%nat -> (j<8)%nat ->
 load 8 s (o+2048+64*Z.of_nat k+8*Z.of_nat j)=literal k j.
Proof.
 intros Map K J;pose proof length_code;unfold literal;rewrite <-(load_loaded 8 s o _ code Map) by lia;f_equal;lia.
Qed.

Lemma loaded_literals u : loaded u o code -> rip u=w64(o+1168) ->
 exists t,G.run perm narrow 5 u=Some t /\ rip t=w64(o+1207) /\ (forall g,g<>RAX -> reg t g=reg u g) /\
 (forall z j,(z<>28)%nat -> (z<>29)%nat -> (z<>30)%nat -> lane t z j=lane u z j) /\
 (forall k j,(k<3)%nat -> (j<8)%nat -> lane t (28+k) j=literal k j) /\
 forall j,(j<8)%nat -> kbit t 1 j=Z.testbit 124 (Z.of_nat j).
Proof.
 intros Map PC;pose proof length_code.
 symbolic Map fit narrow_ro text (proj1 (proj2 (proj2 blocks))).
 1,2: intros;sym_eval;reflexivity.
 - intros k j K J;destruct k as [|[|[|k]]];[..|lia];cbn [Nat.add];sym_eval;unfold vload;
   rewrite <-(literal_load u _ j Map) by lia;f_equal;cbn [Z.of_nat Pos.of_succ_nat];lia.
 - intros j J;sym_eval;rewrite !(proj2 (Nat.ltb_lt _ _)) by lia;reflexivity.
Qed.

Lemma chooses x : loaded x o code -> rip x=w64(o+1314) -> reg x RBX=8 ->
 exists t,G.run perm narrow 2 x=Some t /\ rip t=w64(o+1323) /\ flags_only x t.
Proof.
 intros Map PC BX;pose proof length_code;unfold flags_only.
 symbolic Map fit narrow_ro text (proj1 (proj2 (proj2 (proj2 (proj2 blocks))))).
 all: intros;sym_eval;reflexivity.
Qed.

Theorem packed c : loaded c o code -> rip c=w64(o+756) ->
 reg c R13=dst+1280+160*d -> reg c R14=dst+1280-160*d -> reg c RBX=8 ->
 exists k t,G.run perm pol k c=Some t /\ rip t=w64(o+1947) /\
 (forall r,r<>RAX -> reg t r=reg c r) /\
 (forall (pos:bool) j i,(j<8)%nat -> (i<20)%nat ->
    load 8 t (row dst d pos (Z.of_nat j)+8*Z.of_nat i)=
    Rows.eval (fun j i=>lane c (Image.reg_for i) j) (Pack.signed_word pos i j)) /\
 (forall x,~rows dst d x -> byte t x=byte c x).
Proof.
 intros Map PC P13 P14 BX.
 destruct (transposition c Map PC) as (a & Run1 & PC1 & V1 & A1).
 pose proof (run_loaded _ _ _ _ _ _ _ Run1 Map narrow_ro) as Map1.
 destruct (jumps a Map1 PC1) as (u & Run2 & PC2 & K2).
 pose proof (run_loaded _ _ _ _ _ _ _ Run2 Map1 narrow_ro) as Map2.
 destruct (loaded_literals u Map2 PC2) as (w & Run3 & PC3 & G3 & L3 & Lit3 & M3).
 pose proof (run_loaded _ _ _ _ _ _ _ Run3 Map2 narrow_ro) as Map3.
 assert (Gw:forall g,g<>RAX -> reg w g=reg c g).
 { intros g N;rewrite G3,(proj1 K2),(proj1 V1) by exact N;reflexivity. }
 assert (F3:fixed dst (base d) mask w).
 { split.
   - intros g b B;destruct (base_spec d g b B) as [[-> ->]|[-> ->]];rewrite Gw by discriminate;lia.
   - intros k j b J B;unfold mask in B;destruct (Nat.eqb_spec k 1) as [->|];[injection B as <-;apply M3,J|discriminate]. }
 assert (A3:agree c dst staged [] w).
 { apply agree_empty;intros z j J;unfold staged;rewrite !get_put_eq.
   destruct (Nat.ltb z 32);[|discriminate].
   destruct (Nat.eqb_spec z 30) as [->|N30];
     [intros _;cbn [Nat.eqb];unfold literal_lanes;rewrite nth_lanes by exact J;exact (Lit3 2%nat j ltac:(lia) J)|].
   destruct (Nat.eqb_spec z 29) as [->|N29];
     [intros _;cbn [Nat.eqb];unfold literal_lanes;rewrite nth_lanes by exact J;exact (Lit3 1%nat j ltac:(lia) J)|].
   destruct (Nat.eqb_spec z 28) as [->|N28];
     [intros _;cbn [Nat.eqb];unfold literal_lanes;rewrite nth_lanes by exact J;exact (Lit3 0%nat j ltac:(lia) J)|].
   intro K;rewrite L3,(proj1 (proj2 K2)) by assumption;exact (proj1 A1 z j J K). }
 pose proof (checked d digit) as C;unfold check in C.
 destruct (interpret (base d) (row_bytes d) 21760 mask first staged []) as [[R1 M1]|] eqn:E1;[|discriminate].
 destruct (interpret (base d) (row_bytes d) 21760 mask rest R1 M1) as [[R2 M2]|] eqn:E2;[|discriminate].
 destruct (interpret_run perm narrow o code 1207 16 first c dst 21760 (base d) (row_bytes d) mask staged [] R1 M1 w
   Map3 fit narrow_ro text (proj1 (proj2 (proj2 (proj2 blocks)))) eq_refl cells narrow_rows PC3 F3 A3 E1)
   as (x & Run4 & PC4 & V4 & A4).
 pose proof (run_loaded _ _ _ _ _ _ _ Run4 Map3 narrow_ro) as Map4.
 destruct (chooses x Map4 ltac:(rewrite PC4;reflexivity) ltac:(rewrite (proj1 V4),Gw by discriminate;exact BX))
   as (y & Run5 & PC5 & K5).
 pose proof (run_loaded _ _ _ _ _ _ _ Run5 Map4 narrow_ro) as Map5.
 destruct (interpret_run perm narrow o code 1323 76 rest c dst 21760 (base d) (row_bytes d) mask R1 M1 R2 M2 y
   Map5 fit narrow_ro text (proj2 (proj2 (proj2 (proj2 (proj2 blocks))))) eq_refl cells narrow_rows PC5
   (fixed_flags_only _ _ _ _ _ (fixed_after _ _ _ _ _ F3 V4) K5) (agree_flags_only _ _ _ _ _ _ A4 K5) E2)
   as (t & Run6 & PC6 & V6 & A6).
 assert (Run:G.run perm narrow ticks c=Some t).
 { exact (Permissions.run_append _ _ _ _ _ _ _ Run1 (Permissions.run_append _ _ _ _ _ _ _ Run2
     (Permissions.run_append _ _ _ _ _ _ _ Run3 (Permissions.run_append _ _ _ _ _ _ _ Run4
     (Permissions.run_append _ _ _ _ _ _ _ Run5 Run6))))). }
 assert (Gt:forall g,reg t g=reg w g).
 { intro g;rewrite (proj1 V6),(proj1 K5),(proj1 V4);reflexivity. }
 exists ticks,t;split;[exact (Permissions.run_weaken perm perm narrow pol ticks
   ltac:(intros z Z;cbn [writable narrow] in Z;apply andb_true_iff in Z;exact (proj1 Z)) (fun _ X=>X) (fun _ X=>X) c t Run)|].
 split;[rewrite PC6;reflexivity|split;[intros g N;rewrite Gt;exact (Gw g N)|split]].
 - intros sign j i J I.
   assert (Hit:qword_eqb (find M2 (index d sign j i)) (word (Pack.signed_word sign i j))=true).
   { rewrite forallb_forall in C;specialize (C sign ltac:(destruct sign;cbn;tauto)).
     rewrite forallb_forall in C;specialize (C j ltac:(apply in_seq;lia)).
     rewrite forallb_forall in C;exact (C i ltac:(apply in_seq;lia)). }
   apply qword_eqb_eq in Hit.
   replace (row dst d sign (Z.of_nat j)+8*Z.of_nat i) with (dst+8*index d sign j i) by (unfold row,index;destruct sign;ring).
   rewrite (proj2 A6) by (rewrite Hit;apply word_known);rewrite Hit;apply word_value.
 - intros z Z;apply (run_outside _ _ _ _ _ Run);cbn [writable narrow].
   destruct (row_bytes d (z-dst)) eqn:R;[exfalso;exact (Z (row_bytes_rows dst d z R))|apply andb_false_r].
Qed.
End Packing.
