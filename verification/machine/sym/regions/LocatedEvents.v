From Coq Require Import List ZArith.
From Machine Require Import sym.regions.Blocks sym.regions.MemoryTrace sym.regions.FlatMemory core.theory.WriteTrace.
Import ListNotations. Local Open Scope Z_scope.

(* Translate the existing block interpreter's memory effects without
   recomputing their destinations or values. *)
Definition block_store loc ip e d := match e with
 | DataOp (Write r a) => [vector ip (address_of loc a) (fun j=>zmm d j r)]
 | Push a t => [qword ip (address_of loc a) (pc_word loc t)]
 | _ => [] end.

Lemma block_store_memory loc ip e d m :
 replay m (block_store loc ip e d) = write_event loc e d m.
Proof. destruct e as [[]| |];reflexivity. Qed.

Lemma block_store_footprint loc ip e d x :
 (exists w, In w (block_store loc ip e d) /\ touches w x) <->
 exists cell, destination e=Some cell /\ inside loc cell x.
Proof.
 destruct e as [[]| |]; cbn [block_store destination In]; split;
 intros [w [H X]]; try contradiction; try discriminate;
 first [destruct H as [<-|[]];eexists;split;[reflexivity|exact X]|
        injection H as <-;eexists;split;[now left|exact X]].
Qed.

Definition at_pc {A} (ip:Z) (xs:list A) := map (fun x=>(ip,x)) xs.
Definition body_at p l c ip := walk_ops (@at_pc effect)
 (fun pos op => pos+Z.of_nat(length(op_bytes p op))) p l c ip.
Definition dispatch_at slide p l c := at_block p c (fun offset b =>
 let pc := slide+offset in
 let exit_pc := pc+Z.of_nat(length(flat_map (op_bytes p) (body b))) in
 option_map (fun '(last,es,ts) => (last,map (fun '(a,e) => (a,DataOp e)) es ++ at_pc exit_pc ts))
   (finish_block p l b (body_at p l c pc (body b)))).
Definition run slide fuel p l := walk (dispatch_at slide p l) fuel.

Lemma forget_pc {A} ip (xs:list A) : map snd (at_pc ip xs)=xs.
Proof. unfold at_pc;induction xs;cbn;congruence. Qed.
Lemma body_projection p l ops : forall c ip, exec_body p l c ops =
 option_map (fun '(last,es)=>(last,map snd es)) (body_at p l c ip ops).
Proof.
 induction ops as [|op tail IH];intros c ip;[reflexivity|]. rewrite exec_cons;cbn [body_at walk_ops].
 destruct (exec_op _ _ _ _) as [[mid es]|];[|reflexivity].
 fold (body_at p l mid (ip+Z.of_nat(length(op_bytes p op))) tail).
 rewrite (IH mid (ip+Z.of_nat(length(op_bytes p op)))).
 destruct (body_at _ _ _ _ _) as [[last rest]|];[|reflexivity].
 cbn;rewrite map_app,forget_pc;reflexivity.
Qed.
Lemma singleton_map {A B} (f:A->B) xs : flat_map (fun x=>[f x]) xs=map f xs.
Proof. induction xs;cbn;congruence. Qed.

Theorem run_projection slide fuel p l c : record_path fuel p l c =
 option_map (fun '(last,es)=>(last,map snd es)) (run slide fuel p l c).
Proof.
 unfold record_path,run.
 rewrite (walk_project (fun x:Z*event=>[snd x]) (dispatch_at slide p l) (dispatch_recorded p l)).
 - destruct (walk _ _ _) as [[last es]|];cbn;[rewrite singleton_map|];reflexivity.
 - intro state;unfold dispatch_recorded,dispatch_at,at_block,run_block,finish_block.
   destruct (rip state) as [pc| |];try reflexivity.
   destruct (lookup _ _) as [b|];[|reflexivity].
   rewrite (body_projection p l (body b) state (slide+pc)).
   destruct (body_at _ _ _ _ _) as [[mid es]|];[|reflexivity].
   cbn [option_map]. destruct (transfer_recorded _ _ _ _) as [[last ts]|];[|reflexivity].
   cbn [option_map]. rewrite singleton_map,map_app,forget_pc,!map_map.
   f_equal;f_equal;f_equal;apply map_ext;intros [a e];reflexivity.
Qed.

(* The runner exports the final lanes and the store history from one pass.
   Stores capture the source lanes before the corresponding effect. *)
Fixpoint collect p loc d (es:list (Z*event)) := match es with
 | [] => (d,[])
 | (ip,e)::tail =>
   let rest := collect p loc (next_data p d e) tail in
   (fst rest, block_store loc ip e d ++ snd rest) end.
Definition stores p loc d es := snd (collect p loc d es).
Lemma collected_data p loc es : forall d,
 fst (collect p loc d es)=effects p (data_effects (map snd es)) d.
Proof.
 induction es as [|[ip e] tail IH];intros d;[reflexivity|].
 cbn [collect fst];rewrite IH;destruct e;reflexivity.
Qed.
Lemma stores_cons p loc d ip e tail :
 stores p loc d ((ip,e)::tail) = block_store loc ip e d ++ stores p loc (next_data p d e) tail.
Proof. reflexivity. Qed.
Lemma replay_projection p loc es : forall d m,
 WriteTrace.replay m (stores p loc d es)=FlatMemory.replay p loc (map snd es) d m.
Proof.
 induction es as [|[ip e] t IH];intros;[reflexivity|].
 rewrite stores_cons;cbn [map snd FlatMemory.replay]. rewrite replay_app,block_store_memory,IH;reflexivity.
Qed.
Lemma writes_projection p loc es : forall d x,
 (exists w, In w (stores p loc d es) /\ touches w x) <-> writes_at loc (map snd es) x.
Proof.
 induction es as [|[ip e] t IH];intros d x.
 - split;[intros [w [[] _]]|intros [v [s [[] _]]]].
 - rewrite stores_cons;cbn [map snd]. unfold writes_at at 1.
   split.
   + intros [w [I X]]. apply in_app_or in I as [H|H].
     * destruct (proj1 (block_store_footprint loc ip e d x) (ex_intro _ w (conj H X))) as [s [S A]].
       exists e,s;auto using in_eq.
     * destruct (proj1 (IH _ x) (ex_intro _ w (conj H X))) as [v [s [I A]]].
       exists v,s;auto using in_cons.
   + intros [v [s [[<-|I] [S A]]]].
     * destruct (proj2 (block_store_footprint loc ip e d x) (ex_intro _ s (conj S A))) as [w [H X]].
       exists w;split;auto using in_or_app.
     * assert (W:writes_at loc (map snd t) x) by (exists v,s;auto).
       destruct (proj2 (IH (next_data p d e) x) W) as [w [H X]]. exists w;split;auto using in_or_app.
Qed.
