From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.WordBounds sym.cursors.WordSemantics sym.packing.IndexedLoads
 sym.packing.ProjectionWords sym.masks.MaskedWords sym.regions.ByteMemory sym.packing.PackedMemory.
From Machine Require sym.packing.Packed sym.packing.IndexedRegisterWords.
From Ed25519Simd Require Radix16Output.
From Ed25519Simd.SignatureScalar Require Import Program.
Import ListNotations. Local Open Scope Z_scope.

From Machine Require sym.packing.PackedSim.
From Ed25519Simd.SignatureScalar Require Import Words.

Lemma digit_vectors s : well_formed s -> forall j r,(j<8)%nat ->
 word64(vectors (Packed.execute 8 Radix16Output.write_digits s) j r).
Proof.
 intro W;exact (proj1 (proj2 (PackedSim.execute_words false 8 Radix16Output.write_digits s
   ltac:(vm_compute;reflexivity) W))).
Qed.

Theorem returned_words pc n ro slide s ks ip out :
 well_formed s -> Program.run pc n ro slide s ks=(ip,out) -> byte_memory (mem out) -> well_formed out.
Proof.
 intros W Run B;pose proof(f_equal snd Run) as E;change (returning (body pc ro slide s ks)=out) in E;subst out;clear Run.
 set (a:=prepared pc ro slide s ks).
 set (rows:=Packed.execute 8 Radix16Output.write_digits a).
 set (m:=mask16 (fun j=>MaskedWords.mask (lanes pc ro slide s ks j) result_mask)).
 assert (MW:word64 m).
 { pose proof (proj1(MaskTransfer.kmov_value (fun j=>MaskedWords.mask (lanes pc ro slide s ks j) result_mask))).
   unfold m,word64;lia. }
 assert (A:well_formed a) by (apply before_pack,W).
 split;[intro r|split;[intros j r J|exact B]].
 - change (word64 (Instructions.put (regs (Packed.execute 8 [Packed.Upper] (set rows 0 m))) 4
     (word(regs (Packed.execute 8 [Packed.Upper] (set rows 0 m)) 4%nat+8)) r)).
   unfold Instructions.put;destruct (4=?r)%nat;[apply mod64_word|]. rewrite upper_registers.
   change (word64 (Instructions.put (regs rows) 0 m r));unfold Instructions.put;destruct (0=?r)%nat eqn:R;[exact MW|].
   change (word64 (Packed.update (regs a) 0 (Packed.value a (Packed.acc Radix16Output.output_state)) r)).
   unfold Packed.update;rewrite Nat.eqb_sym,R;apply A.
 - change (word64 (vectors (Packed.execute 8 [Packed.Upper] (set rows 0 m)) j r)).
   cbn [Packed.execute Packed.finish fold_left Packed.step Packed.Upper Packed.initial Packed.zmm Packed.qword Packed.value vectors].
   destruct (r<?16)%nat;cbn [Packed.qword Packed.value];try destruct (j<?2)%nat;cbn [Packed.value set set_regs vectors];try exact (digit_vectors a A j r J);try (unfold word64;lia).
Qed.
