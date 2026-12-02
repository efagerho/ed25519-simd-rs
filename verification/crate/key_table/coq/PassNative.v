(* One pass of the builder from the field columns to the packed rows of
   its digit. The transpose and packed stores are the statement [packing]. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Memory ByteRanges.
From Machine Require Import sym.assembly.Instructions.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.Decode Require Kernels Power NativeProduct.
From Ed25519Simd.KeyTable Require Fields Image Rows.
From Ed25519Simd.KeyTable Require FieldNative StageNative.
From Machine.core.theory Require Import Program BlockAccess Images.
From Machine.core.theory Require Import Symbolic.
From Machine.core.theory Require Permissions.
From Machine Require sym.regions.Dependencies.
From Machine Require sym.assembly.KernelCalls.
From Ed25519Simd.KeyTable Require ObjectBytes Pack.
Import ListNotations. Local Open Scope Z_scope.
Local Notation kernel:=NativeProduct.kernel.
Module F:=FieldNative.
Module S:=StageNative.
Local Notation code:=ObjectBytes.symbol_bytes.

Lemma coord_load c pt j q k : (k<5)%nat ->
 Rows.coord (buffer_words (byte c) pt) j q k=load 8 c (pt+320*Z.of_nat q+64*Z.of_nat k+8*Z.of_nat j).
Proof. intro K;unfold Rows.coord,cell,buffer_words,read_word,load;f_equal;lia. Qed.

(* The twenty columns of a pass, as [Rows] computes them from the point. *)
Lemma columns pt c t : (forall j i,(j<8)%nat -> (i<5)%nat ->
 lane t (5+i) j=Power.apply_kernel kernel Kernels.Multiply (F.coordinate pt c j) Fields.two_d i /\
 lane t (16+i) j=Fields.linear_result kernel Fields.Difference (F.row pt c j 320) (F.row pt c j 0) i /\
 lane t (21+i) j=Fields.linear_result kernel Fields.Sum (F.row pt c j 320) (F.row pt c j 0) i /\
 lane t i j=Fields.linear_result kernel Fields.Twice (F.row pt c j 640) (F.row pt c j 0) i) ->
 forall j i,(j<8)%nat -> (i<20)%nat -> lane t (Image.reg_for i) j=Rows.column kernel (buffer_words (byte c) pt) j i.
Proof.
 intros L j i J I.
 assert (Feed:forall f x y x' y',(forall k,(k<5)%nat -> x k=x' k /\ y k=y' k) ->
   forall n,Fields.linear_result kernel f x y n=Fields.linear_result kernel f x' y' n).
 { intros f x y x' y' E n;unfold Fields.linear_result;apply Instructions.run_ext;[reflexivity|].
   intro r;unfold Power.feed;destruct (Kernels.constant r);[reflexivity|].
   destruct (Nat.ltb_spec r 5);[apply E;lia|];destruct (Nat.ltb_spec r 10);[apply E;lia|reflexivity]. }
 unfold Rows.column,Rows.fields,Image.reg_for.
 destruct (Nat.ltb_spec i 10) as [A|A];[destruct (Nat.ltb_spec i 5) as [B|B]|destruct (Nat.ltb_spec i 15) as [B|B]].
 - replace (i/5)%nat with 0%nat by (symmetry;apply Nat.div_small;lia);rewrite Nat.mod_small by lia.
   destruct (L j i J B) as (_ & D & _ & _);rewrite D;apply Feed;intros k K;unfold F.row,vload.
   rewrite !coord_load by exact K;split;f_equal;cbn [Z.of_nat Pos.of_succ_nat];lia.
 - replace (i/5)%nat with 1%nat by (apply Nat.div_unique with (r:=(i-5)%nat);lia).
   replace (i mod 5)%nat with (i-5)%nat by (apply Nat.mod_unique with (q:=1%nat);lia).
   destruct (L j (i-5)%nat J ltac:(lia)) as (_ & _ & S & _);replace (16+i)%nat with (21+(i-5))%nat by lia;rewrite S.
   apply Feed;intros k K;unfold F.row,vload;rewrite !coord_load by exact K;split;f_equal;cbn [Z.of_nat Pos.of_succ_nat];lia.
 - replace (i/5)%nat with 2%nat by (apply Nat.div_unique with (r:=(i-10)%nat);lia).
   replace (i mod 5)%nat with (i-10)%nat by (apply Nat.mod_unique with (q:=2%nat);lia).
   destruct (L j (i-10)%nat J ltac:(lia)) as (P & _ & _ & _);replace (i-5)%nat with (5+(i-10))%nat by lia;rewrite P.
   unfold Power.apply_kernel;apply Instructions.run_ext;[reflexivity|].
   intro r;unfold Power.feed;destruct (Kernels.constant r);[reflexivity|].
   destruct (Nat.ltb_spec r 5);[|reflexivity].
   unfold F.coordinate;rewrite coord_load by exact H;f_equal;cbn [Z.of_nat Pos.of_succ_nat];lia.
 - replace (i/5)%nat with 3%nat by (apply Nat.div_unique with (r:=(i-15)%nat);lia).
   replace (i mod 5)%nat with (i-15)%nat by (apply Nat.mod_unique with (q:=3%nat);lia).
   destruct (L j (i-15)%nat J ltac:(lia)) as (_ & _ & _ & T);rewrite T.
   cbn [Fields.compute Fields.linear_op Fields.field_op Fields.source Fields.rhs].
   rewrite <-(F.carried Fields.Twice (Rows.coord (buffer_words (byte c) pt) j 2) (Rows.coord (buffer_words (byte c) pt) j 2)
     (fun _ _=>0) (F.prefix Fields.Twice (F.row pt c j 640) (F.row pt c j 0)));
     [unfold Fields.linear_result,Fields.linear_code;rewrite Instructions.run_app;reflexivity| |lia].
   intros r R;apply F.known_spec in R;destruct R as [R|R].
   + unfold F.prefix;do 5 (destruct r as [|r];[cbn [Fields.prefix flat_map seq app Instructions.run Instructions.put Nat.eqb
       Instructions.destination Instructions.bits Instructions.operand_bits Step.vbin_lane Instructions.Add Power.feed
       Kernels.constant Nat.ltb Nat.leb Nat.sub Nat.add];unfold F.row,vload;rewrite !coord_load by lia;
       f_equal;f_equal;cbn [Z.of_nat Pos.of_succ_nat];lia|]);lia.
   + replace r with (28+(r-28))%nat by lia;rewrite !F.prefix_high by lia;reflexivity.
Qed.

(* Row [key] of digit [d] in the signed table; [pos] selects +d or -d. *)
Definition row dst d (pos:bool) key:=(if pos then dst+1280+160*d else dst+1280-160*d)+2720*key.
Definition rows dst d x:=exists (pos:bool) key,0<=key<8 /\ row dst d pos key<=x<row dst d pos key+160.

(* The transpose and packed stores of a pass (code offsets 756 to 1947). *)
Definition packing bias dst d (perm:G.permissions) (pol:policy):=forall c,
 loaded c (bias+ObjectBytes.address) code -> rip c=w64(bias+ObjectBytes.address+756) ->
 reg c R13=dst+1280+160*d -> reg c R14=dst+1280-160*d -> reg c RBX=8 ->
 exists k t,G.run perm pol k c=Some t /\ rip t=w64(bias+ObjectBytes.address+1947) /\
 (forall r,r<>RAX -> reg t r=reg c r) /\
 (forall (pos:bool) j i,(j<8)%nat -> (i<20)%nat ->
    load 8 t (row dst d pos (Z.of_nat j)+8*Z.of_nat i)=
    Rows.eval (fun j i=>lane c (Image.reg_for i) j) (Pack.signed_word pos i j)) /\
 (forall x,~rows dst d x -> byte t x=byte c x).

Lemma eval_signed f g pos j i : (forall j i,(j<8)%nat -> (i<20)%nat -> f j i=g j i) -> (j<8)%nat -> (i<20)%nat ->
 Rows.eval f (Pack.signed_word pos i j)=Rows.eval g (Pack.signed_word pos i j).
Proof.
 intros E J I;unfold Pack.signed_word;destruct pos;[cbn [Rows.eval];apply E;lia|].
 destruct (Nat.ltb_spec i 5);[cbn [Rows.eval];apply E;lia|].
 destruct (Nat.ltb_spec i 10);[cbn [Rows.eval];apply E;lia|].
 destruct (Nat.ltb_spec i 15);cbn [Rows.eval];rewrite E by lia;reflexivity.
Qed.

Section Pass.
Variables (bias pt stage dst d:Z) (perm:G.permissions) (pol:policy).
Local Notation o:=(bias+ObjectBytes.address).
Hypotheses (ro:readonly bias F.images pol) (text:BlockAccess.executable (G.executable perm) bias F.images)
 (digit:1<=d<=8) (point:0<=pt /\ pt+1280<=2^64) (point_aligned:pt mod 64=0)
 (frame:0<=stage-24 /\ stage+960<=2^64) (stage_aligned:stage mod 64=0) (cells:0<=dst /\ dst+21760<=2^64)
 (point_stage:pt+1280<=stage-24 \/ stage+960<=pt)
 (cells_stage:dst+21760<=stage-24 \/ stage+960<=dst) (cells_point:dst+21760<=pt \/ pt+1280<=dst)
 (read_point:forall x,pt<=x<pt+1280 -> G.readable perm x=true)
 (read_constants:forall x,bias+HelperBytes.address+0xde0<=x<bias+HelperBytes.address+0xe00 -> G.readable perm x=true)
 (read_literals:forall x,o+2048<=x<o+2280 -> G.readable perm x=true)
 (read_slots:forall x,stage-24<=x<stage -> G.readable perm x=true)
 (write_frame:forall x,stage-24<=x<stage+960 -> writable pol x=true)
 (write_rows:forall x,rows dst d x -> writable pol x=true)
 (pack:packing bias dst d perm pol).

Theorem pass c : images_ok bias F.images c -> rip c=w64(o+124) -> reg c R12=pt -> reg c RSP=stage ->
 reg c R13=dst+1280+160*d -> reg c R14=dst+1280-160*d -> reg c R15=d -> reg c RBX=8 ->
 exists k t,G.run perm pol k c=Some t /\ rip t=w64(o+1947) /\ (forall r,r<>RAX -> reg t r=reg c r) /\
 (forall (pos:bool) j i,(j<8)%nat -> (i<20)%nat ->
    load 8 t (row dst d pos (Z.of_nat j)+8*Z.of_nat i)=Rows.row kernel (buffer_words (byte c) pt) pos j i) /\
 (d=1 -> forall n,(n<120)%nat -> buffer_words (byte t) stage n=Rows.staged kernel (buffer_words (byte c) pt) n) /\
 (forall x,~rows dst d x -> ~(stage-24<=x<stage) -> d<>1 \/ ~(stage<=x<stage+960) -> byte t x=byte c x).
Proof.
 intros M PC P SP B13 B14 D BX.
 destruct (M _ _ (or_introl eq_refl)) as [Map Fit].
 edestruct (F.fields bias pt stage perm pol) as (k1 & t1 & Run1 & PC1 & Keep1 & SP1 & L1);
   try eassumption;try (intros;apply write_frame;lia);try lia.
 assert (M1:images_ok bias F.images t1) by exact (images_after _ _ _ _ _ _ ro M (Permissions.run_erases _ _ _ _ _ Run1)).
 destruct (M1 _ _ (or_introl eq_refl)) as [Map1 _].
 destruct Keep1 as (G1 & _ & _ & _ & Bytes1).
 assert (RO:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false) by exact (ro _ _ (or_introl eq_refl)).
 assert (X:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true) by exact (text _ _ (or_introl eq_refl)).
 edestruct (S.staged bias stage d perm pol Fit RO X digit stage_aligned ltac:(lia)
   ltac:(intros;apply write_frame;lia) t1 Map1 PC1) as (k2 & t2 & Run2 & PC2 & G2 & L2 & St2 & B2);
   [rewrite G1 by discriminate;exact D|rewrite G1 by discriminate;exact BX|exact SP1|].
 edestruct (pack t2) as (k3 & t3 & Run3 & PC3 & G3 & Rows3 & B3).
 { exact (run_loaded _ _ _ _ _ _ _ Run2 Map1 RO). }
 { rewrite PC2;f_equal;ring. }
 { rewrite G2,G1 by discriminate;exact B13. }
 { rewrite G2,G1 by discriminate;exact B14. }
 { rewrite G2,G1 by discriminate;exact BX. }
 assert (Col:forall j i,(j<8)%nat -> (i<20)%nat -> lane t2 (Image.reg_for i) j=Rows.column kernel (buffer_words (byte c) pt) j i).
 { intros j i J I;rewrite L2;exact (columns pt c t1 L1 j i J I). }
 exists (k1+(k2+k3))%nat,t3;split.
 { eapply Permissions.run_append;[exact Run1|];eapply Permissions.run_append;[exact Run2|exact Run3]. }
 split;[rewrite PC3;f_equal;ring|split;[|split;[|split]]].
 - intros r A;rewrite G3,G2 by exact A;destruct r;first [apply G1;discriminate|rewrite SP1,SP;reflexivity].
 - intros pos j i J I;rewrite Rows3 by assumption;unfold Rows.row;apply eval_signed;[|exact J|exact I].
   intros j' i' J' I';apply Col;assumption.
 - intros One n N;set (i:=(n/8)%nat);set (j:=(n mod 8)%nat).
   assert (E:n=(i*8+j)%nat) by (unfold i,j;pose proof (Nat.div_mod n 8);lia).
   assert (J:(j<8)%nat) by (apply Nat.mod_upper_bound;lia).
   assert (I:(i<15)%nat) by (unfold i;apply Nat.div_lt_upper_bound;lia).
   rewrite E;change (Rows.staged kernel (buffer_words (byte c) pt) (i*8+j)) with
     (cell (Rows.staged kernel (buffer_words (byte c) pt)) i j);rewrite Rows.stage_cell by assumption.
   rewrite <-(columns pt c t1 L1 j i J ltac:(lia)),<-(St2 One i j I J).
   change (load 8 t3 (stage+8*Z.of_nat (i*8+j))=load 8 t2 (stage+64*Z.of_nat i+8*Z.of_nat j)).
   transitivity (load 8 t2 (stage+8*Z.of_nat (i*8+j)));[apply load_ext;intros b B;apply B3|f_equal;lia].
   unfold rows,row;intros (pos & key & K & R);destruct pos;lia.
 - intros x R S Q;rewrite B3,B2 by first [exact R|exact Q].
   apply Bytes1;lia.
Qed.
End Pass.
