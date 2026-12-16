(*! Kalyx | Specialized semantic equivalence.

    For each registered design, the emitted Calyx step equals the source action
    step.  This is proved by weak reduction (`simpl`), not the general inductive
    theorem: the modulus `Nat.pow 2 width` is kept opaque so unfolding it does
    not recurse O(2^31) through `Nat.mul`.  The general `forall d` theorem still
    needs the fuel-independence lemma documented in KalyxSemantics.v. !*)
From Coq Require Import Strings.String Lists.List PeanoNat NArith.
From Koika Require Import Vect.
From Kalyx Require Import KalyxCore KalyxSemantics.
From Kalyx Require Import designs.counter designs.alu designs.subdemo
  designs.anddemo designs.ordemo designs.xordemo designs.nesteddemo
  designs.tworeg designs.toggle designs.invert designs.fromkoika
  designs.seqdemo designs.assigndemo designs.dsladd designs.dslseq
  designs.dslcat designs.dslif designs.shiftdemo designs.dsllt.

(* Keep `2^width` symbolic: `Nat.pow`/`Nat.mul` unfold to exponential recursion. *)
Opaque Nat.pow Nat.mul.

Lemma strip_out_r : strip_out "r.out" = "r".
Proof. simpl. reflexivity. Qed.

Lemma strip_in_r : strip_in "r.in" = "r".
Proof. simpl. reflexivity. Qed.

Lemma strip_out_s : strip_out "s.out" = "s".
Proof. simpl. reflexivity. Qed.

Lemma strip_in_s : strip_in "s.in" = "s".
Proof. simpl. reflexivity. Qed.

Lemma counter_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile counter) regs =
  fst (exec_action 32 (k_body counter) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, counter. simpl. reflexivity. Qed.

Lemma alu_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile alu) regs =
  fst (exec_action 32 (k_body alu) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, alu. simpl. reflexivity. Qed.

Lemma subdemo_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile subdemo) regs =
  fst (exec_action 32 (k_body subdemo) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, subdemo. simpl. reflexivity. Qed.

Lemma anddemo_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile anddemo) regs =
  fst (exec_action 32 (k_body anddemo) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, anddemo. simpl. reflexivity. Qed.

Lemma ordemo_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile ordemo) regs =
  fst (exec_action 32 (k_body ordemo) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, ordemo. simpl. reflexivity. Qed.

Lemma xordemo_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile xordemo) regs =
  fst (exec_action 32 (k_body xordemo) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, xordemo. simpl. reflexivity. Qed.

Lemma nesteddemo_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile nesteddemo) regs =
  fst (exec_action 32 (k_body nesteddemo) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, nesteddemo. simpl. reflexivity. Qed.

Lemma tworeg_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile tworeg) regs =
  fst (exec_action 32 (k_body tworeg) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, tworeg. simpl. unfold strip_out, strip_in. simpl. reflexivity. Qed.

Lemma toggle_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile toggle) regs =
  fst (exec_action 32 (k_body toggle) regs empty_env).
Proof.
  intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, toggle.
  simpl. rewrite strip_out_r, strip_in_r. destruct (Nat.eqb (regs "r") 0); reflexivity.
Qed.

Lemma invert_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile invert) regs =
  fst (exec_action 32 (k_body invert) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, invert. simpl. reflexivity. Qed.

Lemma fromkoika_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile fromkoika) regs =
  fst (exec_action 32 (k_body fromkoika) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, fromkoika. simpl. reflexivity. Qed.

Lemma seqdemo_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile seqdemo) regs =
  fst (exec_action 32 (k_body seqdemo) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, seqdemo. simpl. reflexivity. Qed.

Lemma assigndemo_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile assigndemo) regs =
  fst (exec_action 32 (k_body assigndemo) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, assigndemo. simpl. reflexivity. Qed.

Lemma dsladd_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile dsladd) regs =
  fst (exec_action 32 (k_body dsladd) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, dsladd. simpl. reflexivity. Qed.

Lemma dslseq_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile dslseq) regs =
  fst (exec_action 32 (k_body dslseq) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, dslseq. simpl. reflexivity. Qed.

Lemma dslcat_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile dslcat) regs =
  fst (exec_action 32 (k_body dslcat) regs empty_env).
Proof. intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, dslcat. simpl. reflexivity. Qed.

Lemma dslif_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile dslif) regs =
  fst (exec_action 32 (k_body dslif) regs empty_env).
Proof.
  intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, dslif.
  simpl. rewrite strip_out_r, strip_in_r.
  (* The DSL constants are bit vectors; reduce the condition's literal (the
     leftmost to_nat occurrence) so the branch case splits on regs "r" =? 0.
     The branch constants stay symbolic: both sides carry the same literal. *)
  match goal with
  | [ |- context[Vect.Bits.to_nat ?lit] ] =>
      let h := fresh "hlit" in
      assert (h : Vect.Bits.to_nat lit = 0) by (compute; reflexivity)
  end.
  rewrite hlit.
  destruct (Nat.eqb (regs "r") 0); reflexivity.
Qed.

Lemma shiftdemo_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile shiftdemo) regs =
  fst (exec_action 32 (k_body shiftdemo) regs empty_env).
Proof.
  intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, shiftdemo.
  simpl. reflexivity.
Qed.

Lemma dsllt_semantic : forall regs,
  calyx_next_from 32 (kalyx_compile dsllt) regs =
  fst (exec_action 32 (k_body dsllt) regs empty_env).
Proof.
  intro regs. unfold calyx_next_from, kalyx_compile, kalyx_wires, kalyx_groups, schedule_to_control, dsllt.
  simpl. rewrite strip_out_r, strip_in_r.
  match goal with
  | [ |- context[Vect.Bits.to_nat ?lit] ] =>
      let h := fresh "hlit" in
      assert (h : Vect.Bits.to_nat lit = 1) by (compute; reflexivity)
  end.
  rewrite hlit.
  destruct (Nat.ltb (regs "r") 1); reflexivity.
Qed.
