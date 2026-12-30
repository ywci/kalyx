(*! Kalyx | Memory-aware semantic-correctness facts.

    This file proves the memory-specific semantic facts that the memory-aware
    Calyx execution (`eval_rhs_mem`/`eval_port_mem`/`exec_control_mem`/…) must
    satisfy, together with the "transport" lemmas showing that on memory-free
    inputs the `_mem` functions coincide with the (already-proven) register-only
    functions.

    The full `lower_action_correct_mem` induction (the KSeq/KIf composition over
    the `_mem` execution tower) is NOT yet complete; see the note at the end of
    the file. *)
From Coq Require Import Strings.String Lists.List PeanoNat NArith Ascii Bool Lia.
From Kalyx Require Import KalyxCore KalyxSource KalyxCalyxAst KalyxSemantics GeneralProof.
Open Scope string_scope.

(* ===================================================================== *)
(* Memory-aware lowering accessors (mirrors of `lower_conns_at`, …).      *)
(* ===================================================================== *)

Definition lower_conns_at_mem (width : nat) (mems : list (string * nat * nat)) (n : nat) (e : k_expr) : list calyx_connection :=
  fst (fst (snd (lower_expr_mem width mems n e))).

Definition lower_rhs_at_mem (width : nat) (mems : list (string * nat * nat)) (n : nat) (e : k_expr) : calyx_rhs :=
  snd (fst (snd (lower_expr_mem width mems n e))).

Definition lower_groups_mem (width : nat) (mems : list (string * nat * nat)) (n : nat) (gname : string) (a : k_action) :=
  snd (fst (snd (lower_action_mem width mems n gname a))).

Definition lower_control_mem (width : nat) (mems : list (string * nat * nat)) (n : nat) (gname : string) (a : k_action) :=
  snd (snd (lower_action_mem width mems n gname a)).

(* ===================================================================== *)
(* `strip_suffix` correctly strips a suffix off a non-empty base.         *)
(* ===================================================================== *)

Lemma strip_suffix_app : forall base suffix, base <> "" -> strip_suffix suffix (base ++ suffix) = Some base.
Proof.
  intros base suffix Hb. unfold strip_suffix. rewrite length_app.
  destruct base as [|c rest]; [exfalso; apply Hb; reflexivity |].
  cbv zeta.
  assert (Hlen : 0 < String.length (String c rest)) by (cbn [String.length]; lia).
  assert (Hlt : Nat.ltb (String.length suffix) (String.length (String c rest) + String.length suffix) = true) by (apply Nat.ltb_lt; lia).
  rewrite Hlt.
  rewrite (Nat.add_sub (String.length (String c rest)) (String.length suffix)).
  rewrite (append_substring (String c rest) suffix).
  rewrite (substring_prefix (String c rest) suffix).
  rewrite string_eqb_refl.
  reflexivity.
Qed.

Lemma strip_suffix_read_data : forall base, base <> "" -> strip_suffix ".read_data" (base ++ ".read_data") = Some base.
Proof. intros. apply (strip_suffix_app base ".read_data" H). Qed.

Lemma strip_suffix_write_en : forall base, base <> "" -> strip_suffix ".write_en" (base ++ ".write_en") = Some base.
Proof. intros. apply (strip_suffix_app base ".write_en" H). Qed.

(* ===================================================================== *)
(* The core memory-read fact: reading `.read_data` of a `std_mem_d1`     *)
(* cell returns `mems base (eval addr0)`.                                 *)
(* ===================================================================== *)

Lemma mem_d1_neq_reg : "std_mem_d1" <> "std_reg".
Proof. congruence. Qed.

Lemma mem_d1_neq_mult_pipe : "std_mem_d1" <> "std_mult_pipe".
Proof. congruence. Qed.

Lemma eval_port_mem_read : forall f width regs mems pipe cells wires base raddr,
  base <> "" ->
  cell_prim base cells = Some "std_mem_d1" ->
  wire_lookup (base ++ ".addr0") wires = Some raddr ->
  eval_port_mem (S f) width regs mems pipe cells wires (base ++ ".read_data")
  = mems base (eval_rhs_mem f width regs mems pipe cells wires raddr).
Proof.
  intros f width regs mems pipe cells wires base raddr Hb Hprim Hw.
  cbn [eval_port_mem].
  assert (Hin : is_input_port (base ++ ".read_data") = false).
  { unfold is_input_port. rewrite has_dot_app. cbn [has_dot]. rewrite orb_true_r. reflexivity. }
  rewrite Hin.
  rewrite (strip_suffix_read_data base Hb).
  cbn.
  rewrite Hprim.
  cbn [String.eqb Ascii.eqb].
  rewrite Hw.
  reflexivity.
Qed.

(* ===================================================================== *)
(* The core memory-write fact: enabling a write group updates mems.      *)
(* ===================================================================== *)

Lemma exec_control_mem_write : forall f width regs mems pipe cells wires groups g conns mem raddr rdata,
  group_r_in_mem f width regs mems pipe cells wires groups g = None ->
  find_group g groups = Some conns ->
  find_mem_write conns = Some (mem, raddr, rdata) ->
  exec_control_mem (S f) width regs mems pipe cells wires groups (calyx_Enable g)
  = (regs, pipe, mem_update mems mem (eval_rhs_mem f width regs mems pipe cells wires raddr)
                                    (eval_rhs_mem f width regs mems pipe cells wires rdata)).
Proof.
  intros f width regs mems pipe cells wires groups g conns mem raddr rdata Hr Hg Hw.
  cbn [exec_control_mem].
  rewrite Hr. cbn.
  rewrite Hg. cbn.
  rewrite Hw. cbn.
  reflexivity.
Qed.

(* ===================================================================== *)
(* Transport: memory-free expressions/actions lower and evaluate          *)
(* identically under the `_mem` and register-only interpretations.       *)
(* ===================================================================== *)

Fixpoint expr_mem_free (e : k_expr) : Prop :=
  match e with
  | KMemRead _ _ => False
  | KConst _ | KVar _ | KRead _ | KInput _ | KUnsupportedE _ => True
  | KBinop _ l r | KCat _ l r => expr_mem_free l /\ expr_mem_free r
  | KPad _ e | KSext _ e | KUnop _ e => expr_mem_free e
  end.

Fixpoint action_mem_free (a : k_action) : Prop :=
  match a with
  | KWrite _ e => expr_mem_free e
  | KAssign _ e => expr_mem_free e
  | KSeq a1 a2 => action_mem_free a1 /\ action_mem_free a2
  | KIf c tb fb => expr_mem_free c /\ action_mem_free tb /\ action_mem_free fb
  | KMemWrite _ _ _ => False
  | KSkip | KUnsupported _ => True
  end.

Lemma eval_expr_mem_free : forall (e : k_expr), forall width regs mems env,
  expr_mem_free e -> eval_expr_mem width regs mems env e = eval_expr width regs env e.
Proof.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e IHe | mem addr IHaddr | what];
    intros width regs mems env Hmf; simpl in *.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - destruct Hmf as [Hl Hr]. rewrite (IHl width regs mems env Hl). rewrite (IHr width regs mems env Hr). reflexivity.
  - destruct Hmf as [Hl Hr]. rewrite (IHl width regs mems env Hl). rewrite (IHr width regs mems env Hr). reflexivity.
  - rewrite (IHe width regs mems env Hmf). reflexivity.
  - rewrite (IHe width regs mems env Hmf). reflexivity.
  - rewrite (IHe width regs mems env Hmf). reflexivity.
  - exfalso. exact Hmf.
  - reflexivity.
Qed.

Lemma lower_expr_mem_free : forall (e : k_expr), forall width mems n,
  expr_mem_free e -> lower_expr_mem width mems n e = lower_expr width n e.
Proof.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e IHe | mem addr IHaddr | what];
    intros width mems n Hmf; simpl in *.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - destruct Hmf as [Hl Hr]. rewrite (IHl width mems (S n) Hl).
    destruct (lower_expr width (S n) l) as [n1 [[cl rl] ccl]] eqn:EL.
    rewrite (IHr width mems n1 Hr). reflexivity.
  - destruct Hmf as [Hl Hr]. rewrite (IHl width mems (S (S (S n))) Hl).
    destruct (lower_expr width (S (S (S n))) l) as [n1 [[cl rl] ccl]] eqn:EL.
    rewrite (IHr width mems n1 Hr). reflexivity.
  - rewrite (IHe width mems (S n) Hmf). reflexivity.
  - rewrite (IHe width mems (S n) Hmf). reflexivity.
  - rewrite (IHe width mems (S n) Hmf). reflexivity.
  - exfalso. exact Hmf.
  - reflexivity.
Qed.

Lemma lower_action_mem_free : forall (a : k_action), forall width mems n gname,
  action_mem_free a -> lower_action_mem width mems n gname a = lower_action width n gname a.
Proof.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what];
    intros width mems n gname Hmf; simpl in *.
  - rewrite (lower_expr_mem_free e width mems n Hmf). reflexivity.
  - rewrite (lower_expr_mem_free e width mems n Hmf). reflexivity.
  - destruct Hmf as [H1 H2]. rewrite (IHa1 width mems n (gname ++ "a") H1).
    destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    rewrite (IHa2 width mems n1 (gname ++ "b") H2). reflexivity.
  - destruct Hmf as [Hc [Ht Hf]]. rewrite (lower_expr_mem_free c width mems n Hc).
    destruct (lower_expr width n c) as [nc [[gc crhs] ccells]] eqn:Ec.
    rewrite (IHtb width mems nc (gname ++ "t") Ht).
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    rewrite (IHfb width mems nt (gname ++ "f") Hf). reflexivity.
  - exfalso. exact Hmf.
  - reflexivity.
  - reflexivity.
Qed.

Lemma action_cells_mem_free : forall (a : k_action), forall width mems n,
  action_mem_free a -> action_cells_mem width mems n a = action_cells width n a.
Proof.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what];
    intros width mems n Hmf; simpl in *.
  - rewrite (lower_expr_mem_free e width mems n Hmf). reflexivity.
  - rewrite (lower_expr_mem_free e width mems n Hmf). reflexivity.
  - destruct Hmf as [H1 H2]. rewrite (IHa1 width mems n H1).
    destruct (action_cells width n a1) as [n1 c1] eqn:Ea1.
    rewrite (IHa2 width mems n1 H2). reflexivity.
  - destruct Hmf as [Hc [Ht Hf]]. rewrite (lower_expr_mem_free c width mems n Hc).
    destruct (lower_expr width n c) as [nc [[gc crhs] ccells]] eqn:Ec.
    rewrite (IHtb width mems nc Ht).
    destruct (action_cells width nc tb) as [nt ctb] eqn:Et.
    rewrite (IHfb width mems nt Hf). reflexivity.
  - exfalso. exact Hmf.
  - reflexivity.
  - reflexivity.
Qed.

Lemma exec_action_mem_free : forall (a : k_action), forall width regs mems env,
  action_mem_free a ->
  fst (fst (exec_action_mem width a regs mems env)) = fst (exec_action width a regs env)
  /\ snd (fst (exec_action_mem width a regs mems env)) = mems
  /\ snd (exec_action_mem width a regs mems env) = snd (exec_action width a regs env).
Proof.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what];
    intros width regs mems env Hmf; simpl in *.
  - rewrite (eval_expr_mem_free e width regs mems env Hmf). repeat split; reflexivity.
  - rewrite (eval_expr_mem_free e width regs mems env Hmf). repeat split; reflexivity.
  - destruct Hmf as [H1 H2].
    destruct (exec_action_mem width a1 regs mems env) as [[r1 m1] env1] eqn:E.
    destruct (exec_action width a1 regs env) as [R1 E1] eqn:EE.
    specialize (IHa1 width regs mems env H1) as IH1.
    destruct IH1 as [IH1f [IH1m IH1s]].
    cbn [fst snd] in IH1f, IH1m, IH1s.
    rewrite E in IH1f, IH1m, IH1s. cbn [fst snd] in IH1f, IH1m, IH1s.
    rewrite EE in IH1f, IH1s. cbn [fst snd] in IH1f, IH1s.
    subst r1; subst m1; subst env1.
    exact (IHa2 width R1 mems E1 H2).
  - destruct Hmf as [Hc [Ht Hf]].
    rewrite (eval_expr_mem_free c width regs mems env Hc).
    case_eq (Nat.eqb (eval_expr width regs env c) 0); intro Ec.
    + exact (IHfb width regs mems env Hf).
    + exact (IHtb width regs mems env Ht).
  - exfalso. exact Hmf.
  - repeat split; reflexivity.
  - repeat split; reflexivity.
Qed.

(* ===================================================================== *)
(* Memory-free designs compile identically under the two pipelines.      *)
(* ===================================================================== *)

Lemma kalyx_compile_mem_free : forall d,
  action_mem_free (k_body d) -> kalyx_compile_mem d = kalyx_compile d.
Proof.
  intros d Hmf.
  unfold kalyx_compile_mem, kalyx_compile, kalyx_cells_mem, kalyx_cells, kalyx_wires_mem, kalyx_wires,
         kalyx_groups_mem, kalyx_groups, schedule_to_control_mem, schedule_to_control.
  rewrite (action_cells_mem_free (k_body d) (k_width d) (k_mems d) 0 Hmf).
  rewrite (lower_action_mem_free (k_body d) (k_width d) (k_mems d) 0 "update" Hmf).
  reflexivity.
Qed.

(* ===================================================================== *)
(* NOTE: what remains for the full memory semantic-correctness theorem.  *)
(*                                                                        *)
(* The register-only `lower_action_correct` proves, by induction on      *)
(* `k_action`, that the emitted Calyx step equals the source action step  *)
(* for the register-only pipeline.  Its `_mem` mirror (`lower_action_     *)
(* correct_mem`) needs, in addition to the transport lemmas above, a      *)
(* mirror of the whole fuel/closedness/conns/cells machinery in           *)
(* GeneralProof.v (control_closed_depth2, exec_control_groups_app_*,     *)
(* exec_control_seq_compose, exec_control_mono_multi, ccd_*, …) threaded  *)
(* with `mems` and returning 3-tuples, plus the two new inductive cases:  *)
(*   KMemRead  (via `eval_port_mem_read` above, inside `lower_expr_*`),   *)
(*   KMemWrite (via `exec_control_mem_write` above).                      *)
(* That is a large mechanical mirror (thousands of lines spanning         *)
(* GeneralProof.v and KalyxSemanticCorrectness.v); this file supplies the *)
(* memory-specific core facts it will need.                               *)
(* ===================================================================== *)
