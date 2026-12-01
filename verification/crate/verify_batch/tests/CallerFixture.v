(* A nonempty Rust caller for the audited ELF. All three borrowed slices can
   contain arbitrary bytes. The code, constants and descriptor are fixed. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import State Bits.
From Machine.core.theory Require Import Images ImageMemory ByteRanges.
From Machine Require sym.cursors.StateView sym.regions.MemoryGeometry.
From Ed25519Simd.VerifyBatch Require Import Policy.
From Ed25519Simd.VerifyBatch Require Audit Return Scatter Tables LoadedImage
 AdmissionLoop AdmissionCall AdmissionKernel AdmissionHandoff StrictBytes ZipBytes BaseTable IdentityTable
 EntryContract Production.
Import ListNotations. Local Open Scope Z_scope.
Local Definition high := 1099511627776.
Local Definition stack := high+131080.
Local Definition scratch := high+24576.
Local Definition output := high+5120.
Local Definition fields := [high+1024; high+2048; high+3072; 3; 0].
Local Definition code := AdmissionCall.images ++
 (ZipBytes.address,ZipBytes.symbol_bytes)::LoadedImage.children Zip215.
Local Definition table_byte (rows:list (list Z)) width off :=
 byte_of (nth (Z.to_nat (off mod (8*width)/8)) (nth (Z.to_nat (off/(8*width))) rows []) 0) (off mod 8).
Local Definition ram payload x :=
 if (high<=?x)&&(x<?high+40) then
   byte_of (nth (Z.to_nat ((x-high)/8)) fields 0) ((x-high) mod 8)
 else if (BaseTable.address<=?x)&&(x<?BaseTable.address+32760) then
   table_byte BaseTable.rows 15 (x-BaseTable.address)
 else if (IdentityTable.address<=?x)&&(x<?IdentityTable.address+2720) then
   table_byte IdentityTable.rows 20 (x-IdentityTable.address)
 else payload x.
Local Definition entry payload := State StrictBytes.address
 (fun g=>match g with RDI=>high | RSI=>1 | RCX=>scratch | RDX=>output | RSP=>stack
                    | R8=>IdentityTable.address | R9=>BaseTable.address | _=>0 end)
 (fun _ _=>0) (fun _ _=>false) None None (ImageMemory.contents code (ram payload)).
Local Lemma linked_bounds a bs:In (a,bs) code -> 0<=a /\ a+Z.of_nat(length bs)<=high-1.
Proof.
 assert (All:forallb (fun im:Images.image=>(0<=?fst im)&&(fst im+Z.of_nat(length(snd im))<=?high-1)) code=true)
   by (vm_compute;reflexivity).
 intro M;apply forallb_forall with (x:=(a,bs)) in All;[|exact M].
 rewrite andb_true_iff,!Z.leb_le in All;exact All.
Qed.
Local Lemma mapped payload : images_ok 0 code (entry payload).
Proof.
 intros a bs M;split;[eapply (ImageMemory.mapped code 0 (ram payload));[vm_compute;reflexivity|reflexivity|exact M]|].
 destruct (linked_bounds _ _ M);unfold high in *;lia.
Qed.
Local Lemma static_bounds a n : In (a,n) LoadedImage.static_tables ->
 0<=a /\ a+n<=high-1 /\ forall b bs,In (b,bs) code -> a+n<=b \/ b+Z.of_nat(length bs)<=a.
Proof.
 intros [E|[E|[]]];injection E as <- <-;split;[vm_compute;discriminate|split|vm_compute;discriminate|split];
 try (vm_compute;discriminate || reflexivity).
 all: intros b bs M;match goal with |- ?a+?n<=_ \/ _<=_ =>
   assert (All:forallb (fun im:Images.image=>(a+n<=?fst im)||(fst im+Z.of_nat(length(snd im))<=?a)) code=true)
    by (vm_compute;reflexivity) end;
   apply forallb_forall with (x:=(b,bs)) in All;[|exact M];now rewrite orb_true_iff,!Z.leb_le in All.
Qed.
Local Lemma table_word payload a width (rows:list (list Z)) row i :
 0<width -> Z.of_nat i<width -> BitWords.word64 (nth i (nth (Z.to_nat row) rows []) 0) ->
 (forall k,0<=k<8 -> State.mem (entry payload) (a+8*width*row+8*Z.of_nat i+k)=table_byte rows width (8*width*row+8*Z.of_nat i+k)) ->
 read_word (byte (entry payload)) (a+8*width*row+8*Z.of_nat i)=nth i (nth (Z.to_nat row) rows []) 0.
Proof.
 intros W I Fit M;apply read_word_exact;[exact Fit|].
 intros k K;unfold byte;rewrite M by exact K;unfold table_byte.
 replace (8*width*row+8*Z.of_nat i+k) with ((8*Z.of_nat i+k)+row*(8*width)) by ring.
 rewrite Z.mod_add,Z.div_add by lia.
 rewrite (Z.mod_small (8*Z.of_nat i+k) (8*width)),(Z.div_small (8*Z.of_nat i+k) (8*width)) by lia;rewrite Z.add_0_l.
 replace (8*Z.of_nat i+k) with (k+Z.of_nat i*8) by ring.
 rewrite Z.div_add by lia;rewrite (Z.div_small k 8) by lia;rewrite Z.add_0_l.
 replace (k+Z.of_nat i*8+row*(8*width)) with (k+(Z.of_nat i+row*width)*8) by ring.
 rewrite Z.mod_add,(Z.mod_small k 8) by lia. rewrite Nat2Z.id;apply Z.mod_small,word_byte_bound.
Qed.

Local Lemma descriptor_at (c:State.state) i f :
 Policy.descriptor (LinkedCalls.mem (StateView.cpu c)) (LinkedCalls.regs (StateView.cpu c) 7%nat) i f =
 AdmissionLoop.word_at c c i f.
Proof. reflexivity. Qed.

Section Fixture.
Variable payload:Z->Z.
Local Notation s := (entry payload).
Local Notation e := (StateView.cpu s).
Local Lemma member_wrapper a bs: In(a,bs) AdmissionCall.images -> In(a,bs) code.
Proof. intro M;apply in_or_app;now left. Qed.
Local Lemma member_kernel : In(ZipBytes.address,ZipBytes.symbol_bytes) code.
Proof. apply in_or_app;right;now left. Qed.
Local Lemma member_child a bs : In(a,bs) (LoadedImage.children Zip215) -> In(a,bs) code.
Proof. intro M;apply in_or_app;right;now right. Qed.
Local Lemma row f : In f AdmissionLoop.fields ->
 AdmissionLoop.word_at s s 0 f=nth (Z.to_nat(f/8)) fields 0.
Proof. intros [<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
Local Lemma table_maps : Tables.mapped e 0.
Proof.
 assert (valid:forall aff d i,FullLadder.Operands.legal_index aff d -> (i<Tables.width aff)%nat ->
   BitWords.word64 (nth i (nth (Z.to_nat(Tables.radius aff+d)) (if aff then BaseTable.rows else IdentityTable.rows) []) 0)).
 { intros aff d i D I;set (rows:=if aff then BaseTable.rows else IdentityTable.rows).
   assert (All:forallb (forallb (fun v=>(0<=?v)&&(v<?2^64))) rows=true)
     by (destruct aff;vm_compute;reflexivity).
   apply forallb_forall with (x:=nth (Z.to_nat(Tables.radius aff+d)) rows []) in All.
   2:{ apply nth_In;unfold rows,Tables.radius,FullLadder.Operands.legal_index in *;destruct aff;change (length _) with 273%nat || change (length _) with 17%nat;lia. }
   destruct (lt_dec i (length (nth (Z.to_nat(Tables.radius aff+d)) rows []))) as [J|J].
   - apply forallb_forall with (x:=nth i (nth (Z.to_nat(Tables.radius aff+d)) rows []) 0) in All;
       [rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in All;exact All|apply nth_In,J].
   - rewrite nth_overflow by lia;unfold BitWords.word64;lia. }
 unfold Tables.mapped;split;split;try reflexivity;intros d D i I.
 all: first [apply (table_word payload BaseTable.address 15 BaseTable.rows (136+d) i)
            |apply (table_word payload IdentityTable.address 20 IdentityTable.rows (8+d) i)].
 all: try lia;try (change (i<15)%nat in I;lia);try (change (i<20)%nat in I;lia).
 all: try (first [apply (valid true)|apply (valid false)];assumption).
 all: intros k K;cbn [entry State.mem];rewrite ImageMemory.outside.
 all: try solve [intros b bs M;unfold FullLadder.Operands.legal_index,Tables.width in D,I;cbn in D,I;
   first [destruct (proj2(proj2(static_bounds BaseTable.address 32760 (or_introl eq_refl))) b bs M);lia
         |destruct (proj2(proj2(static_bounds IdentityTable.address 2720 (or_intror(or_introl eq_refl)))) b bs M);lia]].
 all: unfold ram; repeat match goal with |- context[?l <=? ?r] => destruct (Z.leb_spec l r)
      | |- context[?l <? ?r]=>destruct (Z.ltb_spec l r) end;
   unfold high,BaseTable.address,IdentityTable.address,FullLadder.Operands.legal_index in *;
   cbn [andb Tables.width] in *;try lia;try (f_equal;ring).
Qed.

(* Layout proofs use the established reads and image bounds. *)
Local Opaque code ram.
Local Definition shield x := x<high \/ high+40<=x<stack-32 \/ stack<=x.
Local Lemma protected x:shield x -> AdmissionKernel.protected s x.
Proof.
 intros H;apply Bool.not_true_is_false;rewrite AdmissionHandoff.writable_region.
 change (~(stack-32<=x<stack \/ high<=x<high+40));unfold shield,stack,high in *;lia.
Qed.
Local Lemma separate a n:0<=a -> a+n<=high+5000 -> Audit.separate_input e a n.
Proof.
 intros L H;split;[unfold MemoryGeometry.fits64,high in *;lia|].
 intros x X;change (~(stack-16384<=x<stack \/ scratch<=x<scratch+25344 \/ output<=x<output+1)).
 unfold stack,scratch,output,high in *;lia.
Qed.
Local Lemma loaded_extent x : LoadedImage.readonly Zip215 0 x -> x<high.
Proof.
 intros [(a & bs & M & B)|(a & n & M & B)];unfold LoadedImage.extent in B.
 - destruct(linked_bounds _ _ (member_child _ _ M));lia.
 - destruct (static_bounds _ _ M) as [_ [H _]];lia.
Qed.
Local Lemma cofactored : Audit.caller_conditions Zip215 0 ZipBytes.address ZipBytes.symbol_bytes e.
Proof.
 destruct(mapped payload _ _ member_kernel) as [Map Fit].
 pose proof (linked_bounds _ _ member_kernel) as [Pos Lim].
 constructor;[exact Fit|exact Map|change (0<=stack+8<2^64);unfold stack,high;lia| |].
 - intros _;split.
   + constructor;vm_compute;intuition discriminate.
   + split.
     * split;[change (Audit.separate_input e high 40);apply separate;unfold high;lia|]. intros i I;change (i<1)%nat in I;assert (i=0%nat) by lia;subst i.
       rewrite !descriptor_at,!row by (cbn [AdmissionLoop.fields In];tauto).
       change (Audit.separate_input e (high+1024) 32 /\ Audit.separate_input e (high+2048) 64 /\ Audit.separate_input e (high+3072) 3).
       split;[|split];apply separate;unfold high;lia.
     * split;[apply separate;lia|split;[exact table_maps|split]].
       -- change ((forall i,(i<1)%nat -> (Policy.output_index (byte s) high i<1)%nat) /\
              (forall i j,(i<1)%nat -> (j<1)%nat -> Policy.output_index (byte s) high i=Policy.output_index (byte s) high j -> i=j)).
          split;[intros [|i] I;[vm_compute;constructor|lia]|intros;lia].
       -- constructor;[reflexivity|]. intros i I _;change (i<1)%nat in I;assert (i=0%nat) by lia;subst.
          rewrite descriptor_at,row by (cbn [AdmissionLoop.fields In];tauto);vm_compute;reflexivity.
 - intros _;constructor.
   + intros a bs M;destruct(mapped payload _ _ (member_child _ _ M)) as [Data Bounds];split;assumption.
   + intros a n M;destruct(static_bounds _ _ M) as [Lo [Hi _]];unfold MemoryGeometry.fits64,high in *;lia.
   + intros x R;pose proof(loaded_extent _ R) as H.
     change (~(stack-16384<=x<stack \/ scratch<=x<scratch+25344 \/ output<=x<output+1)).
     unfold stack,scratch,output,high in *;lia.
Qed.

Local Lemma wrapper_ro : Images.readonly 0 AdmissionCall.images (AdmissionHandoff.policy s).
Proof.
 intros a bs M j J;apply protected;left;destruct (linked_bounds _ _ (member_wrapper _ _ M));lia.
Qed.
Local Lemma layout : AdmissionKernel.live_layout 0 s.
Proof.
 constructor.
 - constructor.
   + change (32<=stack);unfold stack,high;lia.
   + change (high+40<=2^64);unfold high;lia.
   + change (forall x,stack-32<=x<stack -> ~(high<=x<high+40));unfold stack,high;lia.
   + intros i b I;change (Z.of_nat i<1) in I;assert (i=0%nat) by lia;subst.
     unfold AdmissionLoop.point;destruct b;rewrite row by (cbn [AdmissionLoop.fields AdmissionRow.field In];tauto).
     all: change (AdmissionLoop.private_stack s) with (fun x=>stack-32<=x<stack);
          change (AdmissionLoop.array s) with (fun x=>high<=x<high+40).
     * change (nth _ fields 0) with (high+2048);unfold stack,high;split;[lia|intros x X;split;lia].
     * change (nth _ fields 0) with (high+1024);unfold stack,high;split;[lia|intros x X;split;lia].
   + intros a bs M j J;pose proof(linked_bounds _ _ (member_wrapper _ _ M)) as B.
     apply Bool.not_true_is_false;intro W;change ((Permissions.within (stack-32) 8 (0+a+Z.of_nat j) ||
       Permissions.within high 40 (0+a+Z.of_nat j))%bool=true) in W.
     rewrite orb_true_iff,!Permissions.within_spec in W;unfold stack,high in *;lia.
 - exact wrapper_ro.
 - intros i I x B;change (i<1)%nat in I;assert (i=0%nat) by lia;subst.
   unfold AdmissionInputs.borrowed,AdmissionLoop.point in B;rewrite !row in B by
    (cbn [AdmissionLoop.fields AdmissionRow.field In];tauto).
   change ((high+1024<=x<high+1024+32) \/ (high+2048<=x<high+2048+64) \/ (high+3072<=x<high+3072+3)) in B.
   apply protected;right;left;unfold stack,high in *;lia.
 - intros x [R|R];apply protected;left;[exact(loaded_extent _ R)|].
   destruct (linked_bounds _ _ member_kernel);unfold AdmissionKernel.kernel_text in R;lia.
 - intros x X;apply protected;right;right;exact (proj1 X).
 - pose proof (linked_bounds _ _ (member_wrapper _ _ (or_introl eq_refl))) as B.
   change (0<=StrictBytes.address /\ StrictBytes.address+137<=high-1) in B.
   apply separate;unfold AdmissionLoop.sentinel,AdmissionLoop.base;lia.
 - intros i I;change (i<1)%nat in I;assert (i=0%nat) by lia;subst.
   rewrite row by (cbn [AdmissionLoop.fields In];tauto);vm_compute;reflexivity.
Qed.

Example one_row_caller : EntryContract.caller 0 s.
Proof.
 constructor;[intros a bs M;apply (mapped payload),member_wrapper,M|exact cofactored|intros;exact layout].
Qed.

Example original_row_result : exists n t verdict,
 Machine.core.Access.run (AdmissionAccess.permissions 0 s) (EntryContract.stores s) n s=Some t /\
 rip t=load 8 s stack /\ reg t RAX=1 /\
 byte t output=Z.b2z verdict /\ (verdict=true <-> Simd0376.accepts (read_input (byte s) high 0)).
Proof.
 destruct (Production.assembled_verify_batch_correct 0 s eq_refl one_row_caller)
   as (n & t & Run & Ret & _ & Status & _ & _ & _ & Rows).
 destruct (Rows O ltac:(change (0<1)%nat;lia)) as (v & Written & Verdict).
 assert (Index:output_index (byte s) high O=O) by (vm_compute;reflexivity).
 change (byte t (output+Z.of_nat(output_index (byte s) high O))=Z.b2z v) in Written.
 rewrite Index,Z.add_0_r in Written;exists n,t,v;auto.
Qed.
End Fixture.
