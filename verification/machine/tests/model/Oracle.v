From Coq Require Import ZArith List Bool Strings.String Numbers.DecimalString.
From Machine Require Import sym.assembly.Instructions.
From Machine.core Require Bits State Instr Encode Decode Step.
Import ListNotations.
Open Scope Z_scope.

(* One instruction can change only its named destination, for any input state. *)
Lemma preserved load dst op regs other : dst <> other ->
  run load [(dst, op)] regs other = regs other.
Proof. intro H. cbn [run]. unfold put. apply Nat.eqb_neq in H. now rewrite H. Qed.

Definition initial (overrides : list (nat * list Z)) lane reg :=
  match find (fun pair => Nat.eqb (fst pair) reg) overrides with
  | Some (_, lanes) => nth lane lanes 0
  | None => Z.of_nat (8 * reg + lane)
  end.

Definition numbers (values : list Z) :=
  String.concat " " (map (fun x => NilZero.string_of_int (Z.to_int x)) values).

Definition probe_seeds := [0;1;2;2^52-1;2^52;2^63;2^64-1].
Definition initial_word seed i := (seed + 0x0101010101010101 * i) mod 2^64.
Definition initial_zmm seed (lane reg : nat) := initial_word seed (Z.of_nat (8*reg+lane)).

Definition prediction (i : instruction) overrides (base : nat) disp memory :=
  let load lane b d := if Nat.eqb b base && Z.eqb d disp then nth lane memory 0 else 0 in
  let output lane := run (load lane) [i] (initial overrides lane) (fst i) in
  if encodable i then String.append (numbers (encode i))
    (String.append "|" (numbers (map output (seq 0 8)))) else "invalid"%string.

(* The same cases on the core machine. The instruction's bytes are placed in
   memory, fetched, decoded and executed by [Step.step]; the conformance
   backends compare these bytes with Intel XED and these lanes with hardware.
   The legacy prediction above must agree, or the row reports a mismatch. *)
Module C.
Import Bits State Instr Encode Decode Step.

(* Code at [code_at]; every general register holds [data_base]; the eight
   memory qwords sit at [data_base + disp]. The two areas cannot overlap. *)
Definition code_at : Z := 4096.
Definition data_base : Z := 2^32.
Definition start (bytes : list Z) overrides (disp : Z) (memory : list Z) : state :=
  State code_at (fun _ => data_base) (fun z j => initial overrides j z) (fun _ _ => false)
        None None
        (fun x =>
           let c := x - code_at in
           let d := x - (data_base + disp) in
           if (0 <=? c) && (c <? Z.of_nat (List.length bytes)) then nth (Z.to_nat c) bytes 0
           else if (0 <=? d) && (d <? 64) then byte_of (nth (Z.to_nat (d / 8)) memory 0) (d mod 8)
           else 0).

Definition prediction (i : instruction) overrides (base : nat) (disp : Z) (memory : list Z) : string :=
  match Instructions.to_core i with
  | None => "invalid"%string
  | Some c =>
      if valid c then
        let bytes := encode c in
        match step open (start bytes overrides disp memory) with
        | Some t =>
            String.append (numbers bytes)
              (String.append "|" (numbers (map (lane t (fst i)) (seq 0 8))))
        | None => "stuck"%string
        end
      else "invalid"%string
  end.
End C.

Definition checked_prediction (i : instruction) overrides (base : nat) disp memory : string :=
  let legacy := prediction i overrides base disp memory in
  let core := C.prediction i overrides base disp memory in
  if String.eqb legacy core then core else String.append "mismatch " (String.append legacy (String.append " / " core)).
