From Machine.core Require Bits.
From Coq Require Import ZArith List Bool Lia Ring.
From Curve25519.group Require Import CoordinateEncoding.
From Machine Require Import sym.assembly.Instructions sym.assembly.ProgramLayout sym.regions.WordBounds.
From Curve25519 Require Import Field Radix51 Edwards.
From Curve25519.group Require Import PrimeField Affine Representation.
From Machine Require sym.assembly.ProgramLayout sym.assembly.VectorMoves.
From Machine.core Require State Instr Encode.
Import ListNotations. Local Open Scope nat_scope.

(* An aligned vector offset is expressed in 64-byte rows. RSP is the staged
   input and RBX is the output. Reads of RBX observe earlier seed stores. *)
Inductive op := Imm (wide:bool) (v:Z) | Broadcast (r:nat) | Vec (v:instruction)
 | ReadRow (d base row:nat) | AddRow (d a base row:nat) | StoreRow (base row src:nat).
Definition encode op := match op with
 | Imm w v=>Encode.encode (if w then MovAbsRax v else Mov32 0 v)
 | Broadcast r=>Encode.encode (BroadcastRax r)
 | Vec v=>Encode.encode v
 | ReadRow r b i=>Encode.encode (Instr.VMOV true r 0 false (Instr.VMem (VectorMoves.core_mem 64 b (64*Z.of_nat i))))
 | AddRow r a b i=>Encode.encode (Instr.VBIN Instr.VPADDQ r 0 false a (Instr.VMem (VectorMoves.core_mem 64 b (64*Z.of_nat i))))
 | StoreRow b i r=>Encode.encode (Instr.VMOVstore true (VectorMoves.core_mem 64 b (64*Z.of_nat i)) 0 r) end.

Definition bias i := (4*(radix-if Nat.eqb i 0 then 19 else 1))%Z.
Definition row i := [ReadRow 0 4 i; ReadRow 1 4 (5+i); Vec (Add 2 1 0)] ++
 (if Nat.eqb i 0 then [Vec (Add 1 1 8);ReadRow 3 4 15]
  else [Vec (Add 1 1 9);Vec (Add 1 1 4);Vec (Add 2 2 5);AddRow 3 6 4 (15+i)]) ++
 [Vec (Sub 1 1 0);Vec (Shr 4 1 51);Vec (Shr 5 2 51);Vec (Shr 6 3 51);
  Vec (And 1 1 10);Vec (And 2 2 10);Vec (And 3 3 10);
  StoreRow 3 i 1;StoreRow 3 (5+i) 2;StoreRow 3 (10+i) 3;StoreRow 3 (15+i) 7].
Definition code := [Imm true (bias 0);Broadcast 8;Imm true (bias 1);Broadcast 9;
 Imm true (radix-1);Broadcast 10;Vec (Xor 7 7 7)] ++ flat_map row (seq 0 5) ++
 [Imm false 19;Broadcast 0;Vec (Mul 4 4 0);Vec (Mul 5 5 0);Vec (Mul 6 6 0);
  AddRow 4 4 3 0;AddRow 5 5 3 5;AddRow 6 6 3 10;
  StoreRow 3 0 4;StoreRow 3 5 5;StoreRow 3 10 6].

Record lane := Lane { rax:Z; reg:nat->Z; out:nat->Z }.
Definition step (input:nat->Z) s op :=
 let set d v := Lane (rax s) (put (reg s) d v) (out s) in
 let load b := if Nat.eqb b 3 then out s else input in
 match op with
 | Imm _ v=>Lane v (reg s) (out s) | Broadcast r=>set r (rax s)
 | Vec v=>set (destination v) (bits (fun _ _=>0%Z) (reg s) v)
 | ReadRow d b i=>set d (load b i)
 | AddRow d a b i=>set d (Bits.vpaddq (reg s a) (load b i))
 | StoreRow _ i r=>Lane (rax s) (reg s) (put (out s) i (reg s r))
 end.
Definition execute input initial := fold_left (step input) code initial.

Local Open Scope Z_scope.
Definition raw (a:nat->Z) c i carry :=
 let m:=a i in let p:=a (5+i)%nat in
 match c with
 | O => Bits.vpsubq (if Nat.eqb i 0 then Bits.vpaddq p (bias i)
           else Bits.vpaddq (Bits.vpaddq p (bias i)) carry) m
 | S O => if Nat.eqb i 0 then Bits.vpaddq p m else Bits.vpaddq (Bits.vpaddq p m) carry
 | _ => if Nat.eqb i 0 then a (15+i)%nat else Bits.vpaddq carry (a (15+i)%nat) end.
Fixpoint carry a c i := match i with O=>0 | S j=>Bits.vpsrlq (raw a c j (carry a c j)) 51 end.
Definition low a c i := Z.land (raw a c i (carry a c i)) (radix-1).
Definition result a c i := if Nat.eqb i 0 then
 Bits.vpaddq (Bits.vpmullq (carry a c 5) 19) (low a c 0) else low a c i.
Definition bounded (a:nat->Z) := forall i,(i<20)%nat -> 0<=a i<2^52.
Definition column (a:nat->Z) c i := match c with O=> a (5+i)%nat+bias i-a i
 | S O=>a (5+i)%nat+a i | _=>a (15+i)%nat end.

Lemma routed a s c i : (c<3)%nat -> (i<5)%nat ->
 out (execute a s) (5*c+i)%nat=result a c i.
Proof. intros C I;destruct c as [|[|[|c]]];try lia;
 do 5 (destruct i as [|i];[cbv -[Z.add Z.sub Z.mul Z.modulo Z.pow Z.shiftr Z.land Z.lxor Z.of_nat];reflexivity|]);lia. Qed.
Lemma zero_t a s i : (i<5)%nat -> out (execute a s) (15+i)%nat=0.
Proof. intro I;do 5(destruct i as [|i];[apply Z.lxor_nilpotent|]);lia. Qed.

Local Ltac input_bounds A i :=
 pose proof(A i ltac:(lia));pose proof(A (5+i)%nat ltac:(lia));
 pose proof(A (15+i)%nat ltac:(lia)).
Lemma raw_ok a c i : bounded a -> (i<5)%nat -> 0<=carry a c i<=8 ->
 raw a c i (carry a c i)=column a c i+carry a c i /\
 0<=column a c i+carry a c i<8*radix.
Proof.
 intros A I C;input_bounds A i;unfold raw,column,bias;
 destruct i as [|i];cbn [Nat.eqb carry] in *;destruct c as [|[|c]];
 unfold Bits.vpaddq,Bits.vpsubq,radix in *;
 repeat match goal with |- context [Bits.w64 ?x] => rewrite (w64_id x ltac:(unfold word64;lia)) end;split;lia.
Qed.
Lemma carry_bound a c i : bounded a -> (i<=5)%nat -> 0<=carry a c i<=8.
Proof.
 intros A;induction i as [|i IH];intro I;[cbn;lia|].
 destruct(raw_ok a c i A ltac:(lia) (IH ltac:(lia))) as [E B].
 cbn [carry];unfold Bits.vpsrlq;rewrite Z.shiftr_div_pow2 by lia;rewrite E.
 change (0<=(column a c i+carry a c i)/radix<=8).
 split;[apply Z.div_pos;unfold radix in *;lia|].
 assert ((column a c i+carry a c i)/radix<8) by (apply Z.div_lt_upper_bound;unfold radix in *;lia);lia.
Qed.
Lemma digit_law a c i : bounded a -> (i<5)%nat ->
 low a c i+radix*carry a c (S i)=column a c i+carry a c i /\ 0<=low a c i<radix.
Proof.
 intros A I;pose proof (raw_ok a c i A I (carry_bound a c i A ltac:(lia))) as [E _].
 unfold low;change (radix-1) with (Z.ones 51);rewrite Z.land_ones by lia.
 cbn [carry];unfold Bits.vpsrlq;rewrite Z.shiftr_div_pow2 by lia;rewrite E.
 set (v:=column a c i+carry a c i). change (v mod radix + radix*(v/radix)=v /\ 0<=v mod radix<radix). split;[pose proof (Z.div_mod v radix ltac:(unfold radix;lia));lia|apply Z.mod_pos_bound;reflexivity].
Qed.
Lemma folded a c : bounded a -> result a c 0=19*carry a c 5+low a c 0.
Proof.
 intro A;pose proof(carry_bound a c 5 A ltac:(lia));destruct(digit_law a c 0 A ltac:(lia)) as [_ B].
 unfold result,Bits.vpaddq,Bits.vpmullq;cbn [Nat.eqb].
 repeat match goal with |- context [Bits.w64 ?x] => rewrite (w64_id x ltac:(unfold word64,radix in *;lia)) end;ring.
Qed.
Lemma seed_bound a c : bounded a -> loose (result a c).
Proof.
 intro A;apply ready_loose;intros i I;pose proof(carry_bound a c 5 A ltac:(lia));
 pose proof (proj2(digit_law a c i A I)) as B.
 destruct i;[rewrite folded by exact A|change (0<=low a c (S i)<=ready_bound)];
 unfold ready_bound,radix in *;lia.
Qed.
Definition seed_point (a:nat->Z) := Coordinates
 (limbs (fun i=>a (5+i)%nat)-limbs a) (limbs (fun i=>a (5+i)%nat)+limbs a)
 (limbs (fun i=>a (15+i)%nat)) 0.
Lemma seed_value a c : bounded a -> (c<3)%nat ->
 (limbs (result a c) mod prime = coordinate (seed_point a) c mod prime).
Proof.
 intros A C;pose proof (proj1(digit_law a c 0 A ltac:(lia))) as D0;
 pose proof (proj1(digit_law a c 1 A ltac:(lia))) as D1;
 pose proof (proj1(digit_law a c 2 A ltac:(lia))) as D2;
 pose proof (proj1(digit_law a c 3 A ltac:(lia))) as D3;
 pose proof (proj1(digit_law a c 4 A ltac:(lia))) as D4.
 unfold limbs at 1;rewrite folded by exact A.
 change (result a c 1) with (low a c 1);change (result a c 2) with (low a c 2);
 change (result a c 3) with (low a c 3);change (result a c 4) with (low a c 4).
 apply represents_mod.
 destruct c as [|[|[|c]]];try lia;
 [exists (4-carry a 0 5)|exists (-carry a 1 5)|exists (-carry a 2 5)];
 cbn [coordinate seed_point cx cy cz limbs column bias Nat.eqb Nat.add] in *;
 change (carry a 0 0) with 0 in *;change (carry a 1 0) with 0 in *;change (carry a 2 0) with 0 in *;
 unfold limbs,bias,radix,prime in *;cbn [Nat.eqb] in *;lia.
Qed.

Definition cache (a:nat->Z) := CachedCoordinates (limbs a)
 (limbs (fun i=>a (5+i)%nat)) (limbs (fun i=>a (10+i)%nat)) (Some (limbs (fun i=>a (15+i)%nat))).
Definition output_point a s := let f c:=limbs(fun i=>out (execute a s) (5*c+i)%nat) in
 Coordinates (f 0%nat) (f 1%nat) (f 2%nat) (f 3%nat).
Lemma seed_represents a s P : bounded a -> represents_cache (cache a) P ->
 represents_xyz (output_point a s) P.
Proof.
 intros B Cache.
 assert (E:forall c,(c<3)%nat -> residue(limbs(fun i=>out(execute a s)(5*c+i)%nat))=
   residue(coordinate(seed_point a)c)).
 { intros c C;rewrite (limbs_ext _ _ (fun i I=>routed a s c i C I));apply residue_eq,seed_value;assumption. }
 unfold represents_xyz,output_point;cbn [cx cy cz];rewrite !E by lia.
 exact (cache_seed_xyz _ _ _ _ _ Cache).
Qed.

(* Only these aligned, disjoint input/output views are projected by step.
   Reject every other base, out-of-range row, or hidden memory operand. *)
Definition valid op := match op with
 | Imm w v=>unsigned (if w then 64 else 32) v | Broadcast r=>Nat.ltb r 32
 | Vec v=>match reads v with []=>encodable v | _=>false end
 | ReadRow d b i=>Nat.ltb d 32 && Nat.eqb b 4 && Nat.ltb i 20
 | AddRow d a b i=>Nat.ltb d 32 && Nat.ltb a 32 && (Nat.eqb b 3 || Nat.eqb b 4) && Nat.ltb i 20
 | StoreRow b i r=>Nat.eqb b 3 && Nat.ltb i 20 && Nat.ltb r 32 end.
