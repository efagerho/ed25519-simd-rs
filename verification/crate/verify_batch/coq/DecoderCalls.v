(* The decoder's field kernels, called from a CALL in the decoder and
   returning after it. Lanes 0..4 hold the field result; the kernel lanes
   are the lane evaluator's, connected once per kernel. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Images Symbolic.
From Machine.core.theory Require Permissions.
From Machine Require Import sym.assembly.Instructions.
From Machine Require sym.assembly.KernelCalls.
From Curve25519 Require Import Radix51 Radix51Digits.
From Ed25519Simd.Decode Require Kernels Power Decode NativeProduct FieldLiterals DecoderBytes HelperBytes ProductAccess.
Import ListNotations. Local Open Scope Z_scope.
Local Notation kernel:=NativeProduct.kernel.
Local Notation code:=DecoderBytes.symbol_bytes.
Local Notation d:=DecoderBytes.address.
Local Notation h:=HelperBytes.address.
Definition images:=ProductAccess.images.

(* The CALL at [site] enters [target]. *)
Definition calls site target:=KernelCalls.traced 1 3 images (d+site) []=Some([],d+target,[d+(site+5)]).

Definition product_ticks:=(1+(5+(length (Kernels.product kernel)+5)))%nat.
Definition sqrt_ticks:=(1+(6+(length (Kernels.product kernel)+5)))%nat.
Definition square_ticks:=(1+(length (Kernels.square kernel)+1))%nat.
Definition carry_ticks:=(1+(length (Kernels.carry kernel)+1))%nat.

Lemma product_route ret : KernelCalls.traced (length (Kernels.product kernel)+5) 3 images (d+0xa79) [ret]=
 Some(Kernels.product kernel,ret,[]).
Proof. vm_compute;reflexivity. Qed.
Lemma square_route ret : KernelCalls.traced (length (Kernels.square kernel)+1) 3 images (d+0x59b) [ret]=
 Some(Kernels.square kernel,ret,[]).
Proof. vm_compute;reflexivity. Qed.
Lemma carry_route ret : KernelCalls.traced (length (Kernels.carry kernel)+1) 3 images (d+0xa7e) [ret]=
 Some(Kernels.carry kernel,ret,[]).
Proof. vm_compute;reflexivity. Qed.
Lemma encoded : forallb encodable (Kernels.product kernel)=true /\ forallb encodable (Kernels.square kernel)=true /\
 forallb encodable (Kernels.carry kernel)=true.
Proof. vm_compute;auto. Qed.
Definition loads_block:=Eval vm_compute in match decode_block 5 [(0,code)] 0xa57 with Some b=>b | None=>[] end.
Lemma loads_at : decode_block 5 [(0,code)] 0xa57=Some loads_block.
Proof. vm_compute;reflexivity. Qed.
Definition sqrt_block:=Eval vm_compute in match decode_block 6 [(0,code)] 0xa23 with Some b=>b | None=>[] end.
Lemma sqrt_at : decode_block 6 [(0,code)] 0xa23=Some sqrt_block.
Proof. vm_compute;reflexivity. Qed.

Lemma squaring : Kernels.verified kernel Kernels.Square=true /\ Kernels.kernel_frame kernel Kernels.Square.
Proof. split;[vm_compute;reflexivity|apply Kernels.frame_ok;vm_compute;reflexivity]. Qed.
Lemma lane_square r y :
 (forall i,(i<5)%nat -> r i=y i) -> (forall i,(i<4)%nat -> r (28+i)%nat=FieldLiterals.constant i) ->
 forall i,(i<5)%nat -> Instructions.run (fun _ _=>0) (Kernels.square kernel) r i=Decode.sq kernel y i.
Proof.
 intros Inputs Constants;destruct squaring as [_ Frame].
 assert (Live:forall i,Kernels.live Kernels.Square i=true -> r i=Power.feed y y i).
 { intros i On;destruct (Nat.lt_ge_cases i 5) as [L|H].
   - do 5 (destruct i as [|i];[apply Inputs;lia|]);lia.
   - unfold Kernels.live in On;rewrite (proj2 (Nat.ltb_ge _ _) H) in On;cbn in On.
     do 28 (destruct i as [|i];[discriminate|]).
     do 4 (destruct i as [|i];[first [exact (Constants 0%nat ltac:(lia))|exact (Constants 1%nat ltac:(lia))|
        exact (Constants 2%nat ltac:(lia))|exact (Constants 3%nat ltac:(lia))]|]);discriminate. }
 exact (proj1 (Frame _ _ _ _ Live)).
Qed.
Lemma high_lanes op : Kernels.kernel_frame kernel op -> forall load r i,(28<=i)%nat ->
 Instructions.run load (Kernels.body kernel op) r i=r i.
Proof. intros Frame load r i I;exact (proj2 (Frame load load r r (fun _ _=>eq_refl)) i I). Qed.

(* Aligned EVEX moves at an address that is a multiple of 64. *)
Lemma aligned_guard x b : x mod 64=0 -> (negb (x mod 64 =? 0) && b)%bool=false.
Proof. intros ->;reflexivity. Qed.
Lemma aligned_plus a k : a mod 64=0 -> k mod 64=0 -> (a+k) mod 64=0.
Proof. intros A K;rewrite Z.add_mod,A,K by lia;reflexivity. Qed.
Ltac aligned := apply aligned_guard;first [assumption|apply aligned_plus;[assumption|reflexivity]].

Section Calls.
Variables (bias top:Z) (perm:G.permissions) (pol:policy).
Hypotheses (ro:readonly bias images pol) (text:BlockAccess.executable (G.executable perm) bias images)
 (frame:0<=top-24 /\ top<2^64)
 (read_slots:forall x,top-24<=x<top -> G.readable perm x=true)
 (write_slots:forall x,top-24<=x<top -> writable pol x=true).
Local Notation o:=(bias+d).

Local Lemma decoder c : images_ok bias images c -> loaded c o code /\ (0<=o /\ o+Z.of_nat(length code)<=2^64).
Proof. intro M;destruct (M _ _ (or_introl eq_refl)) as [Map Fit];exact (conj Map Fit). Qed.
Local Lemma helper c : images_ok bias images c ->
 loaded c (bias+h) HelperBytes.symbol_bytes /\ (0<=bias+h /\ bias+h+Z.of_nat(length HelperBytes.symbol_bytes)<=2^64).
Proof. intro M;exact (M _ _ (or_intror (or_introl eq_refl))). Qed.
Local Lemma code_ro j : (j<length code)%nat -> writable pol (o+Z.of_nat j)=false.
Proof. apply (ro _ _ (or_introl eq_refl)). Qed.
Local Lemma code_x j : (j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true.
Proof. apply (text _ _ (or_introl eq_refl)). Qed.
Local Lemma slots a : top-8*Z.of_nat 3<=a -> a+8<=top -> G.span_ok (G.readable perm) a 8=true.
Proof. intros L H;apply (span_range _ (top-24) top);[exact read_slots|lia..]. Qed.
Local Lemma stores x : top-8*Z.of_nat 3<=x<top -> writable pol x=true.
Proof. intro X;apply write_slots;cbn in X;lia. Qed.
Local Lemma space : 0<=top-8*Z.of_nat 3 /\ top<2^64.
Proof. cbn;lia. Qed.
Local Notation traced:=(KernelCalls.traced_run perm pol bias images top 3 ro text space slots stores) (only parsing).

(* The CALL itself. *)
Local Lemma enter site target c : calls site target -> images_ok bias images c ->
 rip c=w64(bias+(d+site)) -> reg c RSP=top ->
 exists t,G.run perm pol 1 c=Some t /\ rip t=w64(bias+(d+target)) /\ reg t RSP=top-8 /\
 load 8 t (top-8)=w64(bias+(d+(site+5))) /\ KernelCalls.kept top 3 c t /\ forall z j,lane t z j=lane c z j.
Proof.
 intros Route M PC SP;destruct (traced _ _ _ _ _ _ c Route eq_refl M PC ltac:(cbn;lia)
   ltac:(unfold KernelCalls.R.pointer;cbn;lia) I) as (t & Run & End & Top & Saved & Keep & Lanes).
 exists t;split;[exact Run|split;[exact End|split;[rewrite Top;unfold KernelCalls.R.pointer;cbn;lia|split]]].
 - destruct Saved as [W _];rewrite <-W;f_equal;unfold KernelCalls.R.pointer;cbn;lia.
 - split;[exact Keep|intros z j;exact (Lanes (fun _ _=>0) j z)].
Qed.

(* The kernel route from [off] back to the caller. *)
Local Lemma body off prog n ret c : (forall r,KernelCalls.traced n 3 images (d+off) [r]=Some(prog,r,[])) ->
 forallb encodable prog=true -> images_ok bias images c -> rip c=w64(bias+(d+off)) -> reg c RSP=top-8 ->
 load 8 c (top-8)=w64(bias+ret) ->
 exists t,G.run perm pol n c=Some t /\ rip t=w64(bias+ret) /\ reg t RSP=top /\ KernelCalls.kept top 3 c t /\
 forall load j z,lane t z j=Instructions.run load prog (fun r=>lane c r j) z.
Proof.
 intros Route Enc M PC SP Ret.
 assert (SP':reg c RSP=KernelCalls.R.pointer top [ret]) by (unfold KernelCalls.R.pointer;cbn [length Z.of_nat];lia).
 assert (Saved:KernelCalls.R.saved bias top [ret] c) by
   (split;[|exact I];unfold KernelCalls.R.pointer;rewrite <-Ret;f_equal;cbn [length Z.of_nat];lia).
 assert (Size:(length [ret]<=3)%nat) by (cbn;lia).
 destruct (traced _ _ _ _ _ _ c (Route ret) Enc M PC Size SP' Saved) as (t & Run & End & Top & _ & Keep & Lanes).
 exists t;split;[exact Run|split;[exact End|split;[rewrite Top;unfold KernelCalls.R.pointer;cbn [length Z.of_nat];lia|split;[exact Keep|exact Lanes]]]].
Qed.

Local Lemma loads c rhs : images_ok bias images c -> rip c=w64(bias+(d+0xa57)) -> reg c R8=rhs ->
 0<=rhs /\ rhs+320<=2^64 -> rhs mod 64=0 -> (forall x,rhs<=x<rhs+320 -> G.readable perm x=true) ->
 exists t,G.run perm pol 5 c=Some t /\ rip t=w64(bias+(d+0xa79)) /\ KernelCalls.kept top 3 c t /\
 reg t RSP=reg c RSP /\ (forall x,byte t x=byte c x) /\
 forall j,(forall z,(z<5 \/ 10<=z)%nat -> lane t z j=lane c z j) /\
 (forall i,(i<5)%nat -> lane t (5+i) j=load 8 c (rhs+64*Z.of_nat i+8*Z.of_nat j)).
Proof.
 intros M PC R8 Fit Al Rows;destruct (decoder c M) as [Map Fit'].
 symbolic Map Fit' code_ro code_x loads_at using aligned.
 all: lazymatch goal with
 | |- rip _=_ => rewrite PC;f_equal;ring
 | |- KernelCalls.kept _ _ _ _ => repeat split;intros;sym_eval;reflexivity
 | |- forall x,byte _ x=_ => intros x;sym_eval;reflexivity
 | |- forall j,_ => intro j;split;[intros z Z;sym_eval;reflexivity|
     intros i I;do 5 (destruct i as [|i];[cbn [Nat.add];sym_eval;unfold vload;f_equal;lia|]);lia]
 | |- _ => sym_eval;f_equal;lia
 end.
Qed.

Lemma literal s base bs off : loaded s base bs -> 0<=off -> off+8<=Z.of_nat(length bs) ->
 load 8 s (base+off)=le_value (firstn 8 (skipn (Z.to_nat off) bs)).
Proof. intros Map L H;rewrite <-(load_loaded 8 s base (Z.to_nat off) bs Map) by lia;f_equal;lia. Qed.
Local Lemma sqrt_literal i : (i<5)%nat ->
 le_value (firstn 8 (skipn (Z.to_nat (0xe20+8*Z.of_nat i)) HelperBytes.symbol_bytes))=sqrt_limbs i.
Proof. intro I;do 5 (destruct i as [|i];[vm_compute;reflexivity|]);lia. Qed.

Local Lemma broadcasts c : images_ok bias images c -> rip c=w64(bias+(d+0xa23)) ->
 (forall x,bias+h+0xe20<=x<bias+h+0xe48 -> G.readable perm x=true) ->
 exists t,G.run perm pol 6 c=Some t /\ rip t=w64(bias+(d+0xa79)) /\ KernelCalls.kept top 3 c t /\
 reg t RSP=reg c RSP /\ (forall x,byte t x=byte c x) /\
 forall j,(forall z,(z<5 \/ 10<=z)%nat -> lane t z j=lane c z j) /\ (forall i,(i<5)%nat -> lane t (5+i) j=sqrt_limbs i).
Proof.
 intros M PC Lit;destruct (decoder c M) as [Map Fit];destruct (helper c M) as [Help HFit].
 let displacement:=eval vm_compute in (d-h) in assert (Helper:h=d-displacement) by reflexivity.
 assert (Len:Z.of_nat(length code)=2984) by reflexivity.
 assert (HLen:Z.of_nat(length HelperBytes.symbol_bytes)=3656) by reflexivity.
 symbolic Map Fit code_ro code_x sqrt_at.
 all: lazymatch goal with
 | |- rip _=_ => rewrite PC;f_equal;ring
 | |- KernelCalls.kept _ _ _ _ => repeat split;intros;sym_eval;reflexivity
 | |- forall x,byte _ x=_ => intros x;sym_eval;reflexivity
 | |- forall j,_ => intro j;split;[intros z Z;sym_eval;reflexivity|
     intros i I;do 5 (destruct i as [|i];[cbn [Nat.add];sym_eval;
       match goal with |- load 8 _ ?a=sqrt_limbs ?n =>
         replace a with (bias+h+(0xe20+8*Z.of_nat n)) by (rewrite Helper;cbn [Z.of_nat];lia) end;
       rewrite (literal _ _ _ _ Help) by (cbn [Z.of_nat];lia);apply sqrt_literal;lia|]);lia]
 | |- _ => sym_eval;f_equal;lia
 end.
Qed.

Local Lemma join c u t n m : G.run perm pol n c=Some u -> G.run perm pol m u=Some t -> G.run perm pol (n+m) c=Some t.
Proof. apply Permissions.run_append. Qed.
Local Lemma kept3 a b c' : KernelCalls.kept top 3 a b -> KernelCalls.kept top 3 b c' -> KernelCalls.kept top 3 a c'.
Proof. apply KernelCalls.kept_trans. Qed.
Local Lemma after c u n : images_ok bias images c -> G.run perm pol n c=Some u -> images_ok bias images u.
Proof. intros M Run;exact (images_after _ _ _ _ _ _ ro M (Permissions.run_erases _ _ _ _ _ Run)). Qed.
Local Lemma constants op load r : Kernels.kernel_frame kernel op ->
 (forall k,(k<4)%nat -> r (28+k)%nat=FieldLiterals.constant k) ->
 forall k,(k<4)%nat -> Instructions.run load (Kernels.body kernel op) r (28+k)%nat=FieldLiterals.constant k.
Proof. intros Frame C k K;rewrite (high_lanes op Frame) by lia;apply C,K. Qed.

(* CALL 0xa57: the five registers times the five rows at R8. *)
Theorem product site rhs c : calls site 0xa57 -> images_ok bias images c -> rip c=w64(bias+(d+site)) ->
 reg c RSP=top -> reg c R8=rhs -> 0<=rhs /\ rhs+320<=2^64 -> rhs mod 64=0 -> rhs+320<=top-24 \/ top<=rhs ->
 (forall x,rhs<=x<rhs+320 -> G.readable perm x=true) ->
 (forall j k,(k<4)%nat -> lane c (28+k) j=FieldLiterals.constant k) ->
 exists t,G.run perm pol product_ticks c=Some t /\ rip t=w64(bias+(d+(site+5))) /\ reg t RSP=top /\
 KernelCalls.kept top 3 c t /\ forall j,(j<8)%nat ->
 (forall i,(i<5)%nat -> lane t i j=Decode.mul kernel (fun i=>lane c i j) (fun i=>load 8 c (rhs+64*Z.of_nat i+8*Z.of_nat j)) i) /\
 (forall k,(k<4)%nat -> lane t (28+k) j=FieldLiterals.constant k).
Proof.
 intros Route M PC SP R8 Fit Al Apart Rows Constants.
 destruct (enter _ _ _ Route M PC SP) as (a & Run1 & PCa & SPa & Reta & Keepa & La).
 destruct (loads a rhs (after _ _ _ M Run1) PCa ltac:(destruct Keepa as [G _];rewrite G by discriminate;exact R8) Fit Al Rows)
   as (b & Run2 & PCb & Keepb & SPb & Bb & Lb).
 destruct (body 0xa79 _ _ (d+(site+5)) b product_route (proj1 encoded) (after _ _ _ (after _ _ _ M Run1) Run2) PCb
   ltac:(rewrite SPb;exact SPa) ltac:(transitivity (load 8 a (top-8));[apply load_ext;intros;apply Bb|exact Reta]))
   as (t & Run3 & PCt & SPt & Keept & Lt).
 exists t;split;[exact (join _ _ _ _ _ Run1 (join _ _ _ _ _ Run2 Run3))|split;[exact PCt|split;[exact SPt|split]]].
 - exact (kept3 _ _ _ Keepa (kept3 _ _ _ Keepb Keept)).
 - intros j J;destruct (Lb j) as [Same New].
   assert (In:forall i,(i<5)%nat -> lane b i j=lane c i j /\ lane b (5+i) j=load 8 c (rhs+64*Z.of_nat i+8*Z.of_nat j)).
   { intros i I;rewrite Same,New,La by lia;split;[reflexivity|apply load_ext;intros k K].
     destruct Keepa as (_ & _ & _ & _ & B);apply B;cbn [Z.of_nat Pos.of_succ_nat] in *;lia. }
   split.
   + intros i I;rewrite (Lt (fun _ _=>0));apply NativeProduct.lane_product;[exact In|intros k K|exact I].
     rewrite Same,La by lia;apply Constants,K.
   + intros k K;rewrite (Lt (fun _ _=>0));apply (constants Kernels.Multiply);[exact (proj2 NativeProduct.multiplication)| |exact K].
     intros k' K';rewrite Same,La by lia;apply Constants,K'.
Qed.

(* CALL 0xa23: the five registers times the square root of -1. *)
Theorem sqrt site c : calls site 0xa23 -> images_ok bias images c -> rip c=w64(bias+(d+site)) -> reg c RSP=top ->
 (forall x,bias+h+0xe20<=x<bias+h+0xe48 -> G.readable perm x=true) ->
 (forall j k,(k<4)%nat -> lane c (28+k) j=FieldLiterals.constant k) ->
 exists t,G.run perm pol sqrt_ticks c=Some t /\ rip t=w64(bias+(d+(site+5))) /\ reg t RSP=top /\
 KernelCalls.kept top 3 c t /\ forall j,
 (forall i,(i<5)%nat -> lane t i j=Decode.mul kernel (fun i=>lane c i j) sqrt_limbs i) /\
 (forall k,(k<4)%nat -> lane t (28+k) j=FieldLiterals.constant k).
Proof.
 intros Route M PC SP Lit Constants.
 destruct (enter _ _ _ Route M PC SP) as (a & Run1 & PCa & SPa & Reta & Keepa & La).
 destruct (broadcasts a (after _ _ _ M Run1) PCa Lit) as (b & Run2 & PCb & Keepb & SPb & Bb & Lb).
 destruct (body 0xa79 _ _ (d+(site+5)) b product_route (proj1 encoded) (after _ _ _ (after _ _ _ M Run1) Run2) PCb
   ltac:(rewrite SPb;exact SPa) ltac:(transitivity (load 8 a (top-8));[apply load_ext;intros;apply Bb|exact Reta]))
   as (t & Run3 & PCt & SPt & Keept & Lt).
 exists t;split;[exact (join _ _ _ _ _ Run1 (join _ _ _ _ _ Run2 Run3))|split;[exact PCt|split;[exact SPt|split]]].
 - exact (kept3 _ _ _ Keepa (kept3 _ _ _ Keepb Keept)).
 - intro j;destruct (Lb j) as [Same New].
   split.
   + intros i I;rewrite (Lt (fun _ _=>0));apply NativeProduct.lane_product;[|intros k K|exact I].
     * intros k K;rewrite Same,New,La by lia;split;reflexivity.
     * rewrite Same,La by lia;apply Constants,K.
   + intros k K;rewrite (Lt (fun _ _=>0));apply (constants Kernels.Multiply);[exact (proj2 NativeProduct.multiplication)| |exact K].
     intros k' K';rewrite Same,La by lia;apply Constants,K'.
Qed.

(* CALL 0x59b: the square of the five registers. *)
Theorem square site c : calls site 0x59b -> images_ok bias images c -> rip c=w64(bias+(d+site)) -> reg c RSP=top ->
 (forall j k,(k<4)%nat -> lane c (28+k) j=FieldLiterals.constant k) ->
 exists t,G.run perm pol square_ticks c=Some t /\ rip t=w64(bias+(d+(site+5))) /\ reg t RSP=top /\
 KernelCalls.kept top 3 c t /\ forall j,
 (forall i,(i<5)%nat -> lane t i j=Decode.sq kernel (fun i=>lane c i j) i) /\
 (forall k,(k<4)%nat -> lane t (28+k) j=FieldLiterals.constant k).
Proof.
 intros Route M PC SP Constants.
 destruct (enter _ _ _ Route M PC SP) as (a & Run1 & PCa & SPa & Reta & Keepa & La).
 destruct (body 0x59b _ _ (d+(site+5)) a square_route (proj1 (proj2 encoded)) (after _ _ _ M Run1) PCa SPa Reta)
   as (t & Run2 & PCt & SPt & Keept & Lt).
 exists t;split;[exact (join _ _ _ _ _ Run1 Run2)|split;[exact PCt|split;[exact SPt|split]]].
 - exact (kept3 _ _ _ Keepa Keept).
 - intro j;split.
   + intros i I;rewrite (Lt (fun _ _=>0));apply lane_square;[intros k K;apply La|intros k K;rewrite La;apply Constants,K|exact I].
   + intros k K;rewrite (Lt (fun _ _=>0));apply (constants Kernels.Square);[exact (proj2 squaring)| |exact K].
     intros k' K';rewrite La;apply Constants,K'.
Qed.

(* CALL 0xa7e: the carry, as the lane evaluator runs it. *)
Theorem carry site c : calls site 0xa7e -> images_ok bias images c -> rip c=w64(bias+(d+site)) -> reg c RSP=top ->
 exists t,G.run perm pol carry_ticks c=Some t /\ rip t=w64(bias+(d+(site+5))) /\ reg t RSP=top /\
 KernelCalls.kept top 3 c t /\ forall load j z,lane t z j=Instructions.run load (Kernels.carry kernel) (fun r=>lane c r j) z.
Proof.
 intros Route M PC SP.
 destruct (enter _ _ _ Route M PC SP) as (a & Run1 & PCa & SPa & Reta & Keepa & La).
 destruct (body 0xa7e _ _ (d+(site+5)) a carry_route (proj2 (proj2 encoded)) (after _ _ _ M Run1) PCa SPa Reta)
   as (t & Run2 & PCt & SPt & Keept & Lt).
 exists t;split;[exact (join _ _ _ _ _ Run1 Run2)|split;[exact PCt|split;[exact SPt|split]]].
 - exact (kept3 _ _ _ Keepa Keept).
 - intros load j z;rewrite (Lt load);apply Instructions.run_ext;[reflexivity|intro r;apply La].
Qed.
End Calls.
