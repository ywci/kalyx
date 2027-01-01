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


(* _mem mirrors of the structural well-formedness predicates (Part A). *)

Fixpoint cells_ok_mem (width : nat) (mems : list (string * nat * nat)) (e : k_expr) (n : nat) (cells : list calyx_cell) : Prop :=
  match e with
  | KBinop op l r => cell_prim (binop_name op ++ nat_suffix n) cells = Some (binop_prim op) /\ cells_ok_mem width mems l (S n) cells /\ cells_ok_mem width mems r (fst (lower_expr_mem width mems (S n) l)) cells
  | KCat sz2 l r => cell_prim (cat_name n) cells = Some "std_cat" /\ cell_widths (cat_name n) cells = Some (cons (width - sz2) (cons sz2 (cons width nil))) /\ cell_prim (cat_name (S n)) cells = Some "std_slice" /\ cell_widths (cat_name (S n)) cells = Some (cons width (cons (width - sz2) nil)) /\ cell_prim (cat_name (S (S n))) cells = Some "std_slice" /\ cell_widths (cat_name (S (S n))) cells = Some (cons width (cons sz2 nil)) /\ cells_ok_mem width mems l (S (S (S n))) cells /\ cells_ok_mem width mems r (fst (lower_expr_mem width mems (S (S (S n))) l)) cells
  | KPad sz e => cell_prim (cat_name n) cells = Some "std_pad" /\ cell_widths (cat_name n) cells = Some (cons width (cons width nil)) /\ cells_ok_mem width mems e (S n) cells
  | KSext sz e => cell_prim (cat_name n) cells = Some "std_signext" /\ cell_widths (cat_name n) cells = Some (cons sz (cons width nil)) /\ cells_ok_mem width mems e (S n) cells
  | KUnop _ e => cell_prim ("inv" ++ nat_suffix n) cells = Some "std_not" /\ cells_ok_mem width mems e (S n) cells
  | KMemRead m a => cell_prim m cells = Some "std_mem_d1" /\ cells_ok_mem width mems a (S n) cells
  | _ => True
  end.

Fixpoint conns_ok_mem (width : nat) (mems : list (string * nat * nat)) (e : k_expr) (n : nat) (wires : list calyx_connection) : Prop :=
  match e with
  | KBinop op l r =>
      wire_lookup ((binop_name op ++ nat_suffix n) ++ ".left") wires = Some (lower_rhs_at_mem width mems (S n) l) /\
      wire_lookup ((binop_name op ++ nat_suffix n) ++ ".right") wires = Some (lower_rhs_at_mem width mems (fst (lower_expr_mem width mems (S n) l)) r) /\
      conns_ok_mem width mems l (S n) wires /\ conns_ok_mem width mems r (fst (lower_expr_mem width mems (S n) l)) wires
  | KCat _ l r =>
      wire_lookup ((cat_name (S n)) ++ ".in") wires = Some (lower_rhs_at_mem width mems (S (S (S n))) l) /\
      wire_lookup ((cat_name (S (S n))) ++ ".in") wires = Some (lower_rhs_at_mem width mems (fst (lower_expr_mem width mems (S (S (S n))) l)) r) /\
      wire_lookup ((cat_name n) ++ ".left") wires = Some (calyx_Sig ((cat_name (S n)) ++ ".out")) /\
      wire_lookup ((cat_name n) ++ ".right") wires = Some (calyx_Sig ((cat_name (S (S n))) ++ ".out")) /\
      conns_ok_mem width mems l (S (S (S n))) wires /\ conns_ok_mem width mems r (fst (lower_expr_mem width mems (S (S (S n))) l)) wires
  | KPad _ e => wire_lookup ((cat_name n) ++ ".in") wires = Some (lower_rhs_at_mem width mems (S n) e) /\ conns_ok_mem width mems e (S n) wires
  | KSext _ e => wire_lookup ((cat_name n) ++ ".in") wires = Some (lower_rhs_at_mem width mems (S n) e) /\ conns_ok_mem width mems e (S n) wires
  | KUnop _ e => wire_lookup (("inv" ++ nat_suffix n) ++ ".in") wires = Some (lower_rhs_at_mem width mems (S n) e) /\ conns_ok_mem width mems e (S n) wires
  | KMemRead m a => wire_lookup (m ++ ".addr0") wires = Some (lower_rhs_at_mem width mems (S n) a) /\ conns_ok_mem width mems a (S n) wires
  | _ => True
  end.


(* _mem mirrors of closed_rhs / closed_port, with the std_mem_d1 read case. *)

Fixpoint closed_rhs_mem (fuel width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (rhs : calyx_rhs) : Prop :=
  match fuel with
  | 0 => False
  | S f => match rhs with
           | calyx_Sig s => closed_port_mem f width regs cells wires s
           | calyx_Const _ _ => True
           end
  end
with closed_port_mem (fuel width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (port : string) : Prop :=
  match fuel with
  | 0 => False
  | S f =>
      if is_input_port port then True else
      match strip_suffix ".read_data" port with
      | Some base =>
          match cell_prim base cells with
          | Some prim =>
              if String.eqb prim "std_mem_d1" then
                match wire_lookup (base ++ ".addr0") wires with
                | Some r => closed_rhs_mem f width regs cells wires r
                | None => False
                end
              else False
          | None => False
          end
      | None =>
      let base := strip_out port in
      match cell_prim base cells with
      | Some prim =>
          if String.eqb prim "std_reg" then True
          else if String.eqb prim "std_mult_pipe" then True
          else if String.eqb prim "std_cat" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_slice" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => closed_rhs_mem f width regs cells wires r
            | None => False
            end
          else if String.eqb prim "std_pad" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => closed_rhs_mem f width regs cells wires r
            | None => False
            end
          else if String.eqb prim "std_signext" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => closed_rhs_mem f width regs cells wires r
            | None => False
            end
          else if String.eqb prim "std_add" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_sub" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_and" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_or" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_xor" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_eq" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_lsh" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_rsh" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_lt" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_le" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_gt" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_ge" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_neq" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_slt" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_sle" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_sgt" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_sge" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_srsh" then closed_port_mem f width regs cells wires (base ++ ".left") /\ closed_port_mem f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_not" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => closed_rhs_mem f width regs cells wires r
            | None => False
            end
          else if String.eqb prim "std_wire" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => closed_rhs_mem f width regs cells wires r
            | None => False
            end
          else True
      | None =>
          match wire_lookup port wires with
          | Some r => closed_rhs_mem f width regs cells wires r
          | None =>
              match wire_lookup (base ++ ".in") wires with
              | Some r => closed_rhs_mem f width regs cells wires r
              | None => False
              end
          end
      end
      end
  end.


(* _mem mirrors of fresh_rhs / fresh_port, with the std_mem_d1 read case. *)

Fixpoint fresh_rhs_mem (fuel width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (cells2 : list calyx_cell) (wires2 : list calyx_connection) (rhs : calyx_rhs) : Prop :=
  match fuel with
  | 0 => True
  | S f => match rhs with
           | calyx_Sig s => fresh_port_mem f width regs cells wires cells2 wires2 s
           | calyx_Const _ _ => True
           end
  end
with fresh_port_mem (fuel width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (cells2 : list calyx_cell) (wires2 : list calyx_connection) (port : string) : Prop :=
  match fuel with
  | 0 => True
  | S f =>
      if is_input_port port then True else
      match strip_suffix ".read_data" port with
      | Some base =>
          match cell_prim base cells with
          | Some prim =>
              if String.eqb prim "std_mem_d1" then
                match wire_lookup (base ++ ".addr0") wires with
                | Some r => fresh_rhs_mem f width regs cells wires cells2 wires2 r
                | None => wire_lookup (base ++ ".addr0") wires2 = None
                end
              else False
          | None => False
          end
      | None =>
      let base := strip_out port in
      match cell_prim base cells with
      | Some prim =>
          if String.eqb prim "std_reg" then True
          else if String.eqb prim "std_mult_pipe" then True
          else if String.eqb prim "std_cat" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_slice" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => fresh_rhs_mem f width regs cells wires cells2 wires2 r
            | None => wire_lookup (base ++ ".in") wires2 = None
            end
          else if String.eqb prim "std_pad" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => fresh_rhs_mem f width regs cells wires cells2 wires2 r
            | None => wire_lookup (base ++ ".in") wires2 = None
            end
          else if String.eqb prim "std_signext" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => fresh_rhs_mem f width regs cells wires cells2 wires2 r
            | None => wire_lookup (base ++ ".in") wires2 = None
            end
          else if String.eqb prim "std_add" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_sub" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_and" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_or" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_xor" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_eq" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_lsh" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_rsh" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_lt" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_le" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_gt" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_ge" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_neq" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_slt" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_sle" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_sgt" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_sge" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_srsh" then fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port_mem f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_not" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => fresh_rhs_mem f width regs cells wires cells2 wires2 r
            | None => wire_lookup (base ++ ".in") wires2 = None
            end
          else if String.eqb prim "std_wire" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => fresh_rhs_mem f width regs cells wires cells2 wires2 r
            | None => wire_lookup (base ++ ".in") wires2 = None
            end
          else True
      | None =>
          cell_prim base cells2 = None /\
          match wire_lookup port wires with
          | Some r => fresh_rhs_mem f width regs cells wires cells2 wires2 r
          | None => wire_lookup port wires2 = None /\
                    match wire_lookup (base ++ ".in") wires with
                    | Some r => fresh_rhs_mem f width regs cells wires cells2 wires2 r
                    | None => wire_lookup (base ++ ".in") wires2 = None
                    end
          end
      end
      end
  end.

(* ---- substring composition, used to discharge the strip_suffix ".read_data"
   negations that the _mem eval/closed char lemmas need ---- *)

Lemma substring_empty : forall n m, String.substring n m "" = "".
Proof. intros n m. destruct n; simpl; [destruct m; simpl; [reflexivity | reflexivity] | reflexivity]. Qed.

Lemma substring_sub : forall s n m k l,
  k + l <= m ->
  String.substring k l (String.substring n m s) = String.substring (n + k) l s.
Proof.
  induction s as [|c s' IH]; intros n m k l H.
  - rewrite !(substring_empty). reflexivity.
  - destruct n as [|n'].
    + destruct m as [|m'].
      * destruct k as [|k']; [destruct l as [|l']; [simpl; reflexivity | lia] | lia].
      * simpl. destruct k as [|k'].
        -- destruct l as [|l']; [simpl; reflexivity | simpl; f_equal; apply (IH 0 m' 0 l'); lia].
        -- simpl. apply (IH 0 m' k' l); lia.
    + simpl. apply (IH n' m k l H).
Qed.

Lemma strip_suffix_lt_ne : forall suffix suf c,
  String.length suf < String.length suffix ->
  suf <> String.substring (String.length suffix - String.length suf) (String.length suf) suffix ->
  strip_suffix suffix (c ++ suf) = None.
Proof.
  intros suffix suf c Hlen Hne.
  unfold strip_suffix. rewrite length_app.
  destruct (Nat.ltb (String.length suffix) (String.length c + String.length suf)) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt.
    assert (Hsub : String.substring (String.length c + String.length suf - String.length suffix) (String.length suffix) (c ++ suf) <> suffix).
    { intro H0.
      apply (f_equal (fun s => String.substring (String.length suffix - String.length suf) (String.length suf) s)) in H0.
      rewrite (substring_sub (c ++ suf) (String.length c + String.length suf - String.length suffix) (String.length suffix) (String.length suffix - String.length suf) (String.length suf)) in H0.
      2: { lia. }
      replace (String.length c + String.length suf - String.length suffix + (String.length suffix - String.length suf)) with (String.length c) in H0 by lia.
      rewrite (append_substring c suf) in H0.
      exfalso. apply Hne. exact H0.
    }
    rewrite (String_eqb_neq _ suffix Hsub). reflexivity.
  - reflexivity.
Qed.

Lemma strip_suffix_read_data_out : forall c, strip_suffix ".read_data" (c ++ ".out") = None.
Proof. intro c. apply (strip_suffix_lt_ne ".read_data" ".out" c). - cbn. lia. - cbn. congruence. Qed.

Lemma strip_suffix_read_data_left : forall c, strip_suffix ".read_data" (c ++ ".left") = None.
Proof. intro c. apply (strip_suffix_lt_ne ".read_data" ".left" c). - cbn. lia. - cbn. congruence. Qed.

Lemma strip_suffix_read_data_right : forall c, strip_suffix ".read_data" (c ++ ".right") = None.
Proof. intro c. apply (strip_suffix_lt_ne ".read_data" ".right" c). - cbn. lia. - cbn. congruence. Qed.

Lemma strip_suffix_read_data_in : forall c, strip_suffix ".read_data" (c ++ ".in") = None.
Proof. intro c. apply (strip_suffix_lt_ne ".read_data" ".in" c). - cbn. lia. - cbn. congruence. Qed.

(* ---- _mem mirrors of the eval/closed connection lemmas (GeneralProof.v
   eval_port_conn_left/right/in/... and closed_port_conn_left/right/in/...),
   threaded with `mst` and using the strip_suffix ".read_data" negations
   above ---- *)

Lemma eval_port_conn_left_mem : forall f width regs mst cells wires c rl,
  cell_prim (c ++ ".") cells = None ->
  wire_lookup (c ++ ".left") wires = Some rl ->
  eval_port_mem (S f) width regs mst (fun _ => 0) cells wires (c ++ ".left") = eval_rhs_mem f width regs mst (fun _ => 0) cells wires rl.
Proof.
  intros f width regs mst cells wires c rl H H0.
  cbn [eval_port_mem].
  rewrite is_input_port_left. rewrite (strip_suffix_read_data_left c). cbn. rewrite (strip_out_left c). cbn. rewrite H. cbn. rewrite H0. reflexivity.
Qed.

Lemma eval_port_conn_right_mem : forall f width regs mst cells wires c rr,
  cell_prim (c ++ ".r") cells = None ->
  wire_lookup (c ++ ".right") wires = Some rr ->
  eval_port_mem (S f) width regs mst (fun _ => 0) cells wires (c ++ ".right") = eval_rhs_mem f width regs mst (fun _ => 0) cells wires rr.
Proof.
  intros f width regs mst cells wires c rr H H0.
  cbn [eval_port_mem].
  rewrite is_input_port_right. rewrite (strip_suffix_read_data_right c). cbn. rewrite (strip_out_right c). cbn. rewrite H. cbn. rewrite H0. reflexivity.
Qed.

Lemma eval_port_conn_in_mem : forall f width regs mst cells wires c rhs,
  cell_prim c cells = Some "std_not" ->
  wire_lookup (c ++ ".in") wires = Some rhs ->
  eval_port_mem (S f) width regs mst (fun _ => 0) cells wires (c ++ ".out") = (Nat.pow 2 width - 1) - eval_rhs_mem f width regs mst (fun _ => 0) cells wires rhs.
Proof.
  intros f width regs mst cells wires c rhs H H0.
  cbn [eval_port_mem].
  rewrite is_input_port_out. rewrite (strip_suffix_read_data_out c). cbn. rewrite (strip_out_app c). cbn. rewrite H. cbn. rewrite H0. reflexivity.
Qed.

Lemma eval_port_conn_in_sext_mem : forall f width regs mst cells wires c rhs,
  cell_prim c cells = Some "std_signext" ->
  wire_lookup (c ++ ".in") wires = Some rhs ->
  eval_port_mem (S f) width regs mst (fun _ => 0) cells wires (c ++ ".out") =
  signext_value (sext_iw (cell_widths c cells)) width (eval_rhs_mem f width regs mst (fun _ => 0) cells wires rhs).
Proof.
  intros f width regs mst cells wires c rhs H H0.
  cbn [eval_port_mem].
  rewrite is_input_port_out. rewrite (strip_suffix_read_data_out c). cbn. rewrite (strip_out_app c). cbn. rewrite H. cbn. rewrite H0. reflexivity.
Qed.

Lemma eval_port_conn_in_pad_mem : forall f width regs mst cells wires c rhs,
  cell_prim c cells = Some "std_pad" ->
  wire_lookup (c ++ ".in") wires = Some rhs ->
  eval_port_mem (S f) width regs mst (fun _ => 0) cells wires (c ++ ".out") = eval_rhs_mem f width regs mst (fun _ => 0) cells wires rhs.
Proof.
  intros f width regs mst cells wires c rhs H H0.
  cbn [eval_port_mem].
  rewrite is_input_port_out. rewrite (strip_suffix_read_data_out c). cbn. rewrite (strip_out_app c). cbn. rewrite H. cbn. rewrite H0. reflexivity.
Qed.

Lemma closed_port_conn_left_mem : forall f width regs cells wires c,
  cell_prim (c ++ ".") cells = None ->
  closed_port_mem (S f) width regs cells wires (c ++ ".left") ->
  match wire_lookup (c ++ ".left") wires with
  | Some r => closed_rhs_mem f width regs cells wires r
  | None =>
      match wire_lookup ((c ++ ".") ++ ".in") wires with
      | Some r => closed_rhs_mem f width regs cells wires r
      | None => False
      end
  end.
Proof.
  intros f width regs cells wires c H H0.
  cbn [closed_port_mem] in H0. rewrite is_input_port_left in H0.
  rewrite (strip_suffix_read_data_left c) in H0. cbn in H0.
  rewrite (strip_out_left c) in H0. rewrite H in H0.
  exact H0.
Qed.

Lemma closed_port_conn_right_mem : forall f width regs cells wires c,
  cell_prim (c ++ ".r") cells = None ->
  closed_port_mem (S f) width regs cells wires (c ++ ".right") ->
  match wire_lookup (c ++ ".right") wires with
  | Some r => closed_rhs_mem f width regs cells wires r
  | None =>
      match wire_lookup ((c ++ ".r") ++ ".in") wires with
      | Some r => closed_rhs_mem f width regs cells wires r
      | None => False
      end
  end.
Proof.
  intros f width regs cells wires c H H0.
  cbn [closed_port_mem] in H0. rewrite is_input_port_right in H0.
  rewrite (strip_suffix_read_data_right c) in H0. cbn in H0.
  rewrite (strip_out_right c) in H0. rewrite H in H0.
  exact H0.
Qed.

Lemma closed_port_conn_in_mem : forall f width regs cells wires c,
  cell_prim c cells = Some "std_not" ->
  closed_port_mem (S f) width regs cells wires (c ++ ".out") ->
  match wire_lookup (c ++ ".in") wires with
  | Some r => closed_rhs_mem f width regs cells wires r
  | None => False
  end.
Proof.
  intros f width regs cells wires c H H0.
  cbn [closed_port_mem] in H0. rewrite is_input_port_out in H0.
  rewrite (strip_suffix_read_data_out c) in H0. cbn in H0.
  rewrite (strip_out_app c) in H0. rewrite H in H0.
  exact H0.
Qed.

Lemma closed_port_conn_in_pad_mem : forall f width regs cells wires c,
  cell_prim c cells = Some "std_pad" ->
  closed_port_mem (S f) width regs cells wires (c ++ ".out") ->
  match wire_lookup (c ++ ".in") wires with
  | Some r => closed_rhs_mem f width regs cells wires r
  | None => False
  end.
Proof.
  intros f width regs cells wires c H H0.
  cbn [closed_port_mem] in H0. rewrite is_input_port_out in H0.
  rewrite (strip_suffix_read_data_out c) in H0. cbn in H0.
  rewrite (strip_out_app c) in H0. rewrite H in H0.
  exact H0.
Qed.

Lemma closed_port_conn_in_sext_mem : forall f width regs cells wires c,
  cell_prim c cells = Some "std_signext" ->
  closed_port_mem (S f) width regs cells wires (c ++ ".out") ->
  match wire_lookup (c ++ ".in") wires with
  | Some r => closed_rhs_mem f width regs cells wires r
  | None => False
  end.
Proof.
  intros f width regs cells wires c H H0.
  cbn [closed_port_mem] in H0. rewrite is_input_port_out in H0.
  rewrite (strip_suffix_read_data_out c) in H0. cbn in H0.
  rewrite (strip_out_app c) in H0. rewrite H in H0.
  exact H0.
Qed.


Lemma eval_closed_app : forall fuel,
  (forall width regs cells wires rhs cells2 wires2,
    closed_rhs fuel width regs cells wires rhs ->
    fresh_rhs fuel width regs cells wires cells2 wires2 rhs ->
    eval_rhs fuel width regs (fun _ => 0) (cells ++ cells2) (wires ++ wires2) rhs =
    eval_rhs fuel width regs (fun _ => 0) cells wires rhs) /\
  (forall width regs cells wires port cells2 wires2,
    closed_port fuel width regs cells wires port ->
    fresh_port fuel width regs cells wires cells2 wires2 port ->
    eval_port fuel width regs (fun _ => 0) (cells ++ cells2) (wires ++ wires2) port =
    eval_port fuel width regs (fun _ => 0) cells wires port).
Proof.
  induction fuel as [|f [IHr IHp]].
  - split; intros; reflexivity.
  - split.
    + intros width regs cells wires rhs cells2 wires2 H F.
      destruct rhs as [s | w v]; simpl in *; [| reflexivity].
      apply (IHp width regs cells wires s cells2 wires2 H F).
    + intros width regs cells wires port cells2 wires2 H F.
      destruct (is_input_port port) eqn:Ei; [cbn [eval_port]; rewrite Ei; reflexivity | simpl in *; rewrite Ei in *; simpl in *].
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * rewrite cell_prim_app, Hcp. simpl.
        destruct (String.eqb prim "std_reg") eqn:E1; [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_cat") eqn:Ecat; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          rewrite (cell_widths_app_cell_prim (strip_out port) cells cells2 prim Hcp);
          reflexivity |].
        destruct (String.eqb prim "std_slice") eqn:Es; [
          destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw;
          [ rewrite wire_lookup_app, Hw; simpl;
            rewrite (cell_widths_app_cell_prim (strip_out port) cells cells2 prim Hcp);
            f_equal; apply (IHr width regs cells wires r cells2 wires2 H F)
          | exfalso; exact H ] |].
        destruct (String.eqb prim "std_pad") eqn:Esp; [
          destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw;
          [ rewrite wire_lookup_app, Hw; simpl;
            apply (IHr width regs cells wires r cells2 wires2 H F)
          | exfalso; exact H ] |].
        destruct (String.eqb prim "std_signext") eqn:Esgn0; [
          destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw;
          [ rewrite wire_lookup_app, Hw; simpl;
            rewrite (cell_widths_app_cell_prim (strip_out port) cells cells2 prim Hcp);
            f_equal; apply (IHr width regs cells wires r cells2 wires2 H F)
          | exfalso; exact H ] |].
        destruct (String.eqb prim "std_add") eqn:E2; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_sub") eqn:E3; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_and") eqn:E4; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_or") eqn:E5; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_xor") eqn:E6; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_eq") eqn:E7; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_lsh") eqn:E7a; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_rsh") eqn:E7b; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_lt") eqn:E7c; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_le") eqn:E7d; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_gt") eqn:E7e; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_ge") eqn:E7f; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_neq") eqn:E7g; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_slt") eqn:E7gZ0; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_sle") eqn:E7gZ1; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_sgt") eqn:E7gZ2; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_sge") eqn:E7gZ3; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_srsh") eqn:E7gZ3R; [
          destruct H as [Hl Hr]; destruct F as [Fl Fr];
          rewrite (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 Hl Fl);
          rewrite (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 Hr Fr);
          reflexivity |].
        destruct (String.eqb prim "std_not") eqn:E8; [
          destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw;
          [ rewrite wire_lookup_app, Hw; simpl; f_equal; apply (IHr width regs cells wires r cells2 wires2 H F)
          | exfalso; exact H ] |].
        destruct (String.eqb prim "std_wire") eqn:E9; [
          destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw;
          [ rewrite wire_lookup_app, Hw; simpl; apply (IHr width regs cells wires r cells2 wires2 H F)
          | exfalso; exact H ] |].
        reflexivity.
      * rewrite cell_prim_app, Hcp. simpl.
        destruct F as [Fcell Fw].
        rewrite Fcell. simpl.
        destruct (wire_lookup port wires) as [r|] eqn:Hw1.
        -- rewrite (wire_lookup_app port wires wires2), Hw1. simpl. apply (IHr width regs cells wires r cells2 wires2 H Fw).
        -- destruct Fw as [Fw1 Fw2].
           rewrite (wire_lookup_app port wires wires2), Hw1. simpl. rewrite Fw1. simpl.
           destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw2.
           ++ rewrite (wire_lookup_app (strip_out port ++ ".in") wires wires2), Hw2. simpl. apply (IHr width regs cells wires r cells2 wires2 H Fw2).
           ++ exfalso. exact H.
Qed.


Fixpoint dot_free (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c s' => if Ascii.eqb c "."%char then false else dot_free s'
  end.

Lemma dot_free_is_input_port : forall s, dot_free s = is_input_port s.
Proof.
  induction s as [|c s' IH]; simpl.
  - reflexivity.
  - unfold is_input_port. destruct (Ascii.eqb c "."%char) eqn:E.
    + simpl. rewrite E. reflexivity.
    + simpl. rewrite E. simpl. exact IH.
Qed.

Lemma dot_free_app : forall s1 s2, dot_free (s1 ++ s2) = andb (dot_free s1) (dot_free s2).
Proof.
  induction s1 as [|c s1' IH]; intros s2; simpl.
  - reflexivity.
  - destruct (Ascii.eqb c "."%char); simpl; [reflexivity | exact (IH s2)].
Qed.

Lemma ascii_x_neq_dot : Ascii.eqb "x"%char "."%char = false.
Proof. reflexivity. Qed.

Lemma dot_free_nat_suffix : forall n, dot_free (nat_suffix n) = true.
Proof.
  induction n; cbn.
  - reflexivity.
  - exact IHn.
Qed.

Lemma dot_free_binop_name : forall op, dot_free (binop_name op) = true.
Proof.
  intro op. unfold binop_name.
  destruct (String.eqb op "sub"); simpl; [reflexivity |].
  destruct (String.eqb op "and"); simpl; [reflexivity |].
  destruct (String.eqb op "or"); simpl; [reflexivity |].
  destruct (String.eqb op "xor"); simpl; [reflexivity |].
  destruct (String.eqb op "eq"); simpl; [reflexivity |].
  destruct (String.eqb op "lsl"); simpl; [reflexivity |].
  destruct (String.eqb op "lsr"); simpl; [reflexivity |].
  destruct (String.eqb op "lt"); simpl; [reflexivity |].
  destruct (String.eqb op "le"); simpl; [reflexivity |].
  destruct (String.eqb op "gt"); simpl; [reflexivity |].
  destruct (String.eqb op "ge"); simpl; [reflexivity |].
  destruct (String.eqb op "neq"); simpl; [reflexivity |].
  destruct (String.eqb op "slt"); simpl; [reflexivity |].
  destruct (String.eqb op "sle"); simpl; [reflexivity |].
  destruct (String.eqb op "sgt"); simpl; [reflexivity |].
  destruct (String.eqb op "sge"); simpl; [reflexivity |].
  destruct (String.eqb op "asr"); simpl; [reflexivity |].
  reflexivity.
Qed.

Lemma dot_free_with_dot : forall s, dot_free (s ++ ".") = false.
Proof.
  induction s as [|a s' IH]; simpl.
  - reflexivity.
  - destruct (Ascii.eqb a "."%char); [reflexivity | exact IH].
Qed.

Lemma binop_cell_dot_neq : forall op n op' m,
  String.append (binop_name op) (nat_suffix n) ++ "." <> String.append (binop_name op') (nat_suffix m).
Proof.
  intros op n op' m H.
  assert (dot_free (String.append (binop_name op) (nat_suffix n) ++ ".") = false) as H0.
  { rewrite dot_free_app. destruct (dot_free (binop_name op ++ nat_suffix n)); reflexivity. }
  assert (dot_free (String.append (binop_name op') (nat_suffix m)) = true) as H1.
  { rewrite dot_free_app. rewrite dot_free_binop_name, dot_free_nat_suffix. reflexivity. }
  rewrite H in H0. rewrite H1 in H0. discriminate.
Qed.


Definition cells_dot_free (cells : list calyx_cell) : bool :=
  List.forallb (fun c => match c with calyx_Cell n _ _ => dot_free n | calyx_CellW n _ _ => dot_free n end) cells.

Lemma dot_free_dot_neq : forall s t, dot_free t = true -> s ++ "." <> t.
Proof.
  intros s t Hdt H.
  assert (dot_free (s ++ ".") = false) by apply dot_free_with_dot.
  rewrite H in H0. rewrite Hdt in H0. discriminate.
Qed.

Lemma cell_prim_dot_neq : forall name cells, cells_dot_free cells = true -> cell_prim (name ++ ".") cells = None.
Proof.
  intros name cells H. induction cells as [|[n p w | n p ws] rest IH]; simpl in *.
  - reflexivity.
  - destruct (dot_free n) eqn:E; simpl in H; [| discriminate].
    destruct (String.eqb (name ++ ".") n) eqn:Eeq.
    + apply String.eqb_eq in Eeq. exfalso. apply (dot_free_dot_neq name n E Eeq).
    + apply IH. exact H.
  - destruct (dot_free n) eqn:E; simpl in H; [| discriminate].
    destruct (String.eqb (name ++ ".") n) eqn:Eeq.
    + apply String.eqb_eq in Eeq. exfalso. apply (dot_free_dot_neq name n E Eeq).
    + apply IH. exact H.
Qed.


Lemma string_eqb_refl : forall s, String.eqb s s = true.
Proof. intro s. apply String.eqb_eq. reflexivity. Qed.

Lemma reg_cell_prim : forall width r reg_list, In r reg_list -> cell_prim r (reg_cells width reg_list) = Some "std_reg".
Proof.
  induction reg_list as [|x rest IH]; intros H; simpl.
  - inversion H.
  - destruct H as [H|H].
    + subst. rewrite string_eqb_refl. reflexivity.
    + destruct (String.eqb r x); [reflexivity | apply IH; exact H].
Qed.


Lemma fresh_rhs_app : forall fuel,
  (forall width regs cells wires rhs cells2 wires2 extra_cells extra_wires,
    fresh_rhs fuel width regs cells wires cells2 wires2 rhs ->
    fresh_rhs fuel width regs cells wires extra_cells extra_wires rhs ->
    fresh_rhs fuel width regs (cells ++ extra_cells) (wires ++ extra_wires) cells2 wires2 rhs) /\
  (forall width regs cells wires port cells2 wires2 extra_cells extra_wires,
    fresh_port fuel width regs cells wires cells2 wires2 port ->
    fresh_port fuel width regs cells wires extra_cells extra_wires port ->
    fresh_port fuel width regs (cells ++ extra_cells) (wires ++ extra_wires) cells2 wires2 port).
Proof.
  induction fuel as [|f [IHr IHp]].
  - split; intros; simpl; exact I.
  - split.
    + intros width regs cells wires rhs cells2 wires2 ec ew Hc He.
      destruct rhs as [s | w v]; simpl in *.
      * apply (IHp width regs cells wires s cells2 wires2 ec ew Hc He).
      * exact I.
    + intros width regs cells wires port cells2 wires2 ec ew Hc He.
      destruct (is_input_port port) eqn:Ei; [cbn [fresh_port]; rewrite Ei; exact I |].
      simpl in *; rewrite Ei in *; simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * (* Some prim *)
        rewrite cell_prim_app, Hcp. simpl.
        destruct (String.eqb prim "std_reg") eqn:E1; [exact I |].
        destruct (String.eqb prim "std_mult_pipe"); [exact I |].
        destruct (String.eqb prim "std_cat") eqn:Ecat; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_slice") eqn:Es; [
          destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw;
          [ rewrite (wire_lookup_app (strip_out port ++ ".in") wires ew), Hw; simpl;
            apply (IHr width regs cells wires r cells2 wires2 ec ew Hc He)
          | rewrite (wire_lookup_app (strip_out port ++ ".in") wires ew), Hw; simpl; rewrite He; simpl; exact Hc ] |].
        destruct (String.eqb prim "std_pad") eqn:Esp; [
          destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw;
          [ rewrite (wire_lookup_app (strip_out port ++ ".in") wires ew), Hw; simpl;
            apply (IHr width regs cells wires r cells2 wires2 ec ew Hc He)
          | rewrite (wire_lookup_app (strip_out port ++ ".in") wires ew), Hw; simpl; rewrite He; simpl; exact Hc ] |].
destruct (String.eqb prim "std_signext") eqn:Esgn1; [
          destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw;
          [ rewrite (wire_lookup_app (strip_out port ++ ".in") wires ew), Hw; simpl;
            apply (IHr width regs cells wires r cells2 wires2 ec ew Hc He)
          | rewrite (wire_lookup_app (strip_out port ++ ".in") wires ew), Hw; simpl; rewrite He; simpl; exact Hc ] |].
        destruct (String.eqb prim "std_add") eqn:E2; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_sub") eqn:E3; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_and") eqn:E4; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_or") eqn:E5; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_xor") eqn:E6; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_eq") eqn:E7; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_lsh") eqn:E7a; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_rsh") eqn:E7b; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_lt") eqn:E7c; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_le") eqn:E7d; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_gt") eqn:E7e; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_ge") eqn:E7f; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_neq") eqn:E7g; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_slt") eqn:E7gZ0; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_sle") eqn:E7gZ1; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_sgt") eqn:E7gZ2; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_sge") eqn:E7gZ3; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_srsh") eqn:E7gZ3R; [
          destruct Hc as [Hcl Hcr]; destruct He as [Hel Her];
          split; [apply (IHp width regs cells wires (strip_out port ++ ".left") cells2 wires2 ec ew Hcl Hel)
                 | apply (IHp width regs cells wires (strip_out port ++ ".right") cells2 wires2 ec ew Hcr Her)] |].
        destruct (String.eqb prim "std_not") eqn:E8; [
          destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw;
          [ rewrite (wire_lookup_app (strip_out port ++ ".in") wires ew), Hw; simpl;
            apply (IHr width regs cells wires r cells2 wires2 ec ew Hc He)
          | rewrite (wire_lookup_app (strip_out port ++ ".in") wires ew), Hw; simpl; rewrite He; simpl; exact Hc ] |].
        destruct (String.eqb prim "std_wire") eqn:E9; [
          destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw;
          [ rewrite (wire_lookup_app (strip_out port ++ ".in") wires ew), Hw; simpl;
            apply (IHr width regs cells wires r cells2 wires2 ec ew Hc He)
          | rewrite (wire_lookup_app (strip_out port ++ ".in") wires ew), Hw; simpl; rewrite He; simpl; exact Hc ] |].
        exact I.
      * (* None: cell_prim base cells = None *)
        rewrite cell_prim_app, Hcp. simpl.
        destruct Hc as [Fc Wc]. destruct He as [Fe We].
        rewrite Fe. simpl.
        split.
        -- exact Fc.
        -- simpl. (* the wire_lookup recursion *)
           destruct (wire_lookup port wires) as [r|] eqn:Hw1.
           ++ rewrite (wire_lookup_app port wires ew), Hw1; simpl;
              apply (IHr width regs cells wires r cells2 wires2 ec ew Wc We).
           ++ simpl in Wc, We. destruct Wc as [Wc1 Wc2]. destruct We as [We1 We2].
              rewrite (wire_lookup_app port wires ew), Hw1; simpl; rewrite We1; simpl.
              split.
              ** exact Wc1.
              ** destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw2.
                 --- simpl in Wc2, We2.
                     rewrite (wire_lookup_app (strip_out port ++ ".in") wires ew), Hw2; simpl.
                     apply (IHr width regs cells wires r cells2 wires2 ec ew Wc2 We2).
                 --- simpl in Wc2, We2.
                     rewrite (wire_lookup_app (strip_out port ++ ".in") wires ew), Hw2; simpl; rewrite We2; simpl.
                     exact Wc2.
Qed.


Lemma append_substring : forall s suf, String.substring (String.length s) (String.length suf) (s ++ suf) = suf.
Proof.
  induction s as [|c s' IH]; intros suf; simpl.
  - induction suf as [|d suf' IHsuf]; simpl; [reflexivity | f_equal; exact IHsuf].
  - apply IH.
Qed.

Lemma substring_app : forall s suf n m, n + m <= String.length suf ->
  String.substring (String.length s + n) m (s ++ suf) = String.substring n m suf.
Proof.
  induction s as [|c s' IH]; intros suf n m H; simpl.
  - reflexivity.
  - apply IH. exact H.
Qed.

Lemma length_app : forall s1 s2, String.length (s1 ++ s2) = String.length s1 + String.length s2.
Proof.
  induction s1 as [|c s1' IH]; intros s2; simpl.
  - reflexivity.
  - f_equal. exact (IH s2).
Qed.

Lemma substring_in : forall s, String.substring (String.length s) 3 (s ++ ".in") = ".in".
Proof. intros s. exact (append_substring s ".in"). Qed.

Lemma substring_left_tail : forall t, String.substring (String.length t + 2) 3 (t ++ ".left") = "eft".
Proof. intros t. apply (substring_app t ".left" 2 3). simpl. lia. Qed.

Lemma substring_right_tail : forall t, String.substring (String.length t + 3) 3 (t ++ ".right") = "ght".
Proof. intros t. apply (substring_app t ".right" 3 3). simpl. lia. Qed.

Lemma dot_in_neq_dot_left : forall s t, s ++ ".in" <> t ++ ".left".
Proof.
  intros s t H.
  assert (String.length s = String.length t + 2) as Hs.
  { apply (f_equal String.length) in H. rewrite !length_app in H. simpl in H. lia. }
  apply (f_equal (fun x => String.substring (String.length s) 3 x)) in H.
  rewrite substring_in in H. rewrite Hs in H. rewrite substring_left_tail in H. discriminate.
Qed.

Lemma dot_in_neq_dot_right : forall s t, s ++ ".in" <> t ++ ".right".
Proof.
  intros s t H.
  assert (String.length s = String.length t + 3) as Hs.
  { apply (f_equal String.length) in H. rewrite !length_app in H. simpl in H. lia. }
  apply (f_equal (fun x => String.substring (String.length s) 3 x)) in H.
  rewrite substring_in in H. rewrite Hs in H. rewrite substring_right_tail in H. discriminate.
Qed.


Fixpoint expr_vars (e : k_expr) : list string :=
  match e with
  | KVar v => cons v nil
  | KBinop _ l r => List.app (expr_vars l) (expr_vars r)
  | KCat _ l r => List.app (expr_vars l) (expr_vars r)
  | KPad _ e => expr_vars e
  | KSext _ e => expr_vars e
  | KUnop _ e => expr_vars e
  | KMemRead _ addr => expr_vars addr
  | _ => nil
  end.

Fixpoint expr_dot_free (e : k_expr) : bool :=
  match e with
  | KConst _ => true
  | KVar v => dot_free v
  | KRead _ => true
  | KInput i => dot_free i
  | KBinop _ l r => expr_dot_free l && expr_dot_free r
  | KCat _ l r => expr_dot_free l && expr_dot_free r
  | KPad _ e => expr_dot_free e
  | KSext _ e => expr_dot_free e
  | KUnop _ e => expr_dot_free e
  | KMemRead _ addr => expr_dot_free addr
  | KUnsupportedE what => dot_free what
  end.

Definition lower_cells_at (width n : nat) (e : k_expr) : list calyx_cell :=
  snd (snd (lower_expr width n e)).

Lemma cells_dot_free_app : forall c1 c2, cells_dot_free (c1 ++ c2) = cells_dot_free c1 && cells_dot_free c2.
Proof.
  intros c1 c2. unfold cells_dot_free. apply List.forallb_app.
Qed.

Lemma binop_cell_dot_free : forall op n, dot_free (binop_name op ++ nat_suffix n) = true.
Proof.
  intros op n. rewrite dot_free_app, dot_free_binop_name, dot_free_nat_suffix. reflexivity.
Qed.

Lemma cat_cell_dot_free : forall n, dot_free (cat_name n) = true.
Proof.
  intros n. unfold cat_name. rewrite dot_free_app, dot_free_nat_suffix. simpl. reflexivity.
Qed.

Lemma dot_free_inv : forall n, dot_free ("inv" ++ nat_suffix n) = true.
Proof.
  intros n. rewrite dot_free_app, dot_free_nat_suffix. simpl. reflexivity.
Qed.

Lemma expr_cells_dot_free : forall width n e,
  expr_dot_free e = true ->
  cells_dot_free (lower_cells_at width n e) = true.
Proof.
  intros w nn e0. revert nn. revert w.
  induction e0 as [v0 | v | r0 | r0 | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e IHe | mem addr IHaddr | what]; intros w nn Hh; simpl in *.
  - reflexivity.
  - rewrite andb_true_r. exact Hh.
  - reflexivity.
  - reflexivity.
  - apply andb_true_iff in Hh. destruct Hh as [Hl Hr].
    unfold lower_cells_at. cbn [lower_expr].
    destruct (lower_expr w (S nn) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [snd]. rewrite !cells_dot_free_app.
    specialize (IHl w (S nn) Hl). unfold lower_cells_at in IHl. rewrite El in IHl. cbn [snd] in IHl.
    specialize (IHr w n1 Hr). unfold lower_cells_at in IHr. rewrite Er in IHr. cbn [snd] in IHr.
    rewrite IHl, IHr.
    simpl. rewrite binop_cell_dot_free. reflexivity.
  - apply andb_true_iff in Hh. destruct Hh as [Hl Hr].
    unfold lower_cells_at. cbn [lower_expr].
    destruct (lower_expr w (S (S (S nn))) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [snd]. rewrite !cells_dot_free_app.
    specialize (IHl w (S (S (S nn))) Hl). unfold lower_cells_at in IHl. rewrite El in IHl. cbn [snd] in IHl.
    specialize (IHr w n1 Hr). unfold lower_cells_at in IHr. rewrite Er in IHr. cbn [snd] in IHr.
    rewrite IHl, IHr.
    unfold cells_dot_free. cbn [forallb]. rewrite !cat_cell_dot_free. reflexivity.
  - simpl in Hh. unfold lower_cells_at. cbn [lower_expr].
    destruct (lower_expr w (S nn) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [snd]. rewrite !cells_dot_free_app.
    specialize (IHe w (S nn) Hh). unfold lower_cells_at in IHe. rewrite Ee in IHe. cbn [snd] in IHe.
    rewrite IHe.
    unfold cells_dot_free. cbn [forallb]. rewrite !cat_cell_dot_free. reflexivity.
  - simpl in Hh. unfold lower_cells_at. cbn [lower_expr].
    destruct (lower_expr w (S nn) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [snd]. rewrite !cells_dot_free_app.
    specialize (IHe w (S nn) Hh). unfold lower_cells_at in IHe. rewrite Ee in IHe. cbn [snd] in IHe.
    rewrite IHe.
    unfold cells_dot_free. cbn [forallb]. rewrite !cat_cell_dot_free. reflexivity.
  - simpl in Hh. unfold lower_cells_at. cbn [lower_expr].
    destruct (lower_expr w (S nn) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [snd]. rewrite !cells_dot_free_app.
    specialize (IHe w (S nn) Hh). unfold lower_cells_at in IHe. rewrite Ee in IHe. cbn [snd] in IHe.
    rewrite IHe.
    unfold cells_dot_free. simpl. rewrite dot_free_nat_suffix. simpl. reflexivity.
  - (* KMemRead *)
    simpl. unfold cells_dot_free. simpl. reflexivity.
  - simpl in Hh. unfold cells_dot_free. simpl. rewrite andb_true_r. exact Hh.
Qed.


Definition lower_conns_at (width n : nat) (e : k_expr) : list calyx_connection :=
  fst (fst (snd (lower_expr width n e))).
Definition lower_rhs_at (width n : nat) (e : k_expr) : calyx_rhs :=
  snd (fst (snd (lower_expr width n e))).

Lemma String_eqb_neq : forall s1 s2, s1 <> s2 -> String.eqb s1 s2 = false.
Proof.
  intros s1 s2 H. destruct (String.eqb s1 s2) eqn:E.
  - apply String.eqb_eq in E. exfalso. apply H. exact E.
  - reflexivity.
Qed.

Lemma substring_prefix : forall s suf, String.substring 0 (String.length s) (s ++ suf) = s.
Proof.
  induction s as [|c s' IH]; intros suf; simpl.
  - destruct suf; reflexivity.
  - f_equal. exact (IH suf).
Qed.

Lemma append_inj_l : forall s1 s2 s3, s1 ++ s3 = s2 ++ s3 -> s1 = s2.
Proof.
  intros s1 s2 s3 H.
  assert (String.length s1 = String.length s2) as Hlen.
  { apply (f_equal String.length) in H. rewrite !length_app in H. lia. }
  apply (f_equal (fun x => String.substring 0 (String.length s1) x)) in H.
  rewrite (substring_prefix s1 s3) in H. rewrite Hlen in H. rewrite (substring_prefix s2 s3) in H. exact H.
Qed.

Definition not_unop_name (v : string) : Prop := forall k, v <> "inv" ++ nat_suffix k.

Definition not_binop_name (v : string) : Prop := forall op m, v <> binop_name op ++ nat_suffix m.

Lemma lower_conns_wire_fresh : forall v width n e,
  not_unop_name v ->
  (forall m, v <> cat_name m) ->
  wire_lookup (v ++ ".in") (lower_conns_at width n e) = None.
Proof.
  intros v w nn e0 Hnf Hcat.
  revert w nn.
  induction e0 as [v0 | vv | r0 | r0 | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e IHe | mem addr IHaddr | what]; intros w nn; simpl in *.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S nn) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd].
    rewrite (wire_lookup_app (v ++ ".in")), (wire_lookup_app (v ++ ".in")).
    specialize (IHl w (S nn)). unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
    specialize (IHr w n1). unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
    rewrite IHl. simpl. rewrite IHr. simpl.
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix nn) ++ ".left") (v ++ ".in"))
      by (intro H; apply (dot_in_neq_dot_left v (binop_name op ++ nat_suffix nn)); symmetry; exact H).
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix nn) ++ ".right") (v ++ ".in"))
      by (intro H; apply (dot_in_neq_dot_right v (binop_name op ++ nat_suffix nn)); symmetry; exact H).
    reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S (S (S nn))) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd].
    rewrite (wire_lookup_app (v ++ ".in")), (wire_lookup_app (v ++ ".in")).
    specialize (IHl w (S (S (S nn)))). unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
    specialize (IHr w n1). unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
    setoid_rewrite IHl. cbn [wire_lookup]. setoid_rewrite IHr. cbn [wire_lookup].
    rewrite (String_eqb_neq ((cat_name (S nn)) ++ ".in") (v ++ ".in"))
      by (intro H; apply (Hcat (S nn)); apply append_inj_l in H; symmetry in H; exact H).
    rewrite (String_eqb_neq ((cat_name (S (S nn))) ++ ".in") (v ++ ".in"))
      by (intro H; apply (Hcat (S (S nn))); apply append_inj_l in H; symmetry in H; exact H).
    rewrite (String_eqb_neq ((cat_name nn) ++ ".left") (v ++ ".in"))
      by (intro H; apply (dot_in_neq_dot_left v (cat_name nn)); symmetry; exact H).
    rewrite (String_eqb_neq ((cat_name nn) ++ ".right") (v ++ ".in"))
      by (intro H; apply (dot_in_neq_dot_right v (cat_name nn)); symmetry; exact H).
    reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S nn) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd].
    rewrite (wire_lookup_app (v ++ ".in")).
    specialize (IHe w (S nn)). unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    setoid_rewrite IHe. cbn [wire_lookup].
    rewrite (String_eqb_neq ((cat_name nn) ++ ".in") (v ++ ".in"))
      by (intro H; apply (Hcat nn); apply append_inj_l in H; symmetry in H; exact H).
    reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S nn) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd].
    rewrite (wire_lookup_app (v ++ ".in")).
    specialize (IHe w (S nn)). unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    setoid_rewrite IHe. cbn [wire_lookup].
    rewrite (String_eqb_neq ((cat_name nn) ++ ".in") (v ++ ".in"))
      by (intro H; apply (Hcat nn); apply append_inj_l in H; symmetry in H; exact H).
    reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S nn) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd].
    rewrite (wire_lookup_app (v ++ ".in")).
    specialize (IHe w (S nn)). unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    setoid_rewrite IHe. cbn [wire_lookup].
    rewrite (String_eqb_neq (("inv" ++ nat_suffix nn) ++ ".in") (v ++ ".in"))
      by (intro H; apply (Hnf nn); apply append_inj_l in H; symmetry in H; exact H).
    reflexivity.
  - reflexivity.
  - reflexivity.
Qed.


Fixpoint expr_regs (e : k_expr) : list string :=
  match e with
  | KRead r => cons r nil
  | KBinop _ l r => List.app (expr_regs l) (expr_regs r)
  | KCat _ l r => List.app (expr_regs l) (expr_regs r)
  | KPad _ e => expr_regs e
  | KSext _ e => expr_regs e
  | KUnop _ e => expr_regs e
  | KMemRead _ addr => expr_regs addr
  | _ => nil
  end.


(* _mem mirrors of action_cells_ok / action_conns_ok, with the KMemWrite case. *)

Fixpoint action_cells_ok_mem (width : nat) (mems : list (string * nat * nat)) (a : k_action) (n : nat) (gname : string) (cells : list calyx_cell) : Prop :=
  match a with
  | KWrite _ e => cells_ok_mem width mems e n cells
  | KAssign _ e => cells_ok_mem width mems e n cells
  | KSeq a1 a2 => action_cells_ok_mem width mems a1 n (gname ++ "a") cells /\ action_cells_ok_mem width mems a2 (fst (lower_action_mem width mems n (gname ++ "a") a1)) (gname ++ "b") cells
  | KIf c tb fb => cells_ok_mem width mems c n cells /\ action_cells_ok_mem width mems tb (fst (lower_expr_mem width mems n c)) (gname ++ "t") cells /\ action_cells_ok_mem width mems fb (fst (lower_action_mem width mems (fst (lower_expr_mem width mems n c)) (gname ++ "t") tb)) (gname ++ "f") cells
  | KMemWrite m addr data => cells_ok_mem width mems addr n cells /\ cells_ok_mem width mems data (fst (lower_expr_mem width mems n addr)) cells
  | _ => True
  end.

Fixpoint action_conns_ok_mem (width : nat) (mems : list (string * nat * nat)) (a : k_action) (n : nat) (gname : string) (wires : list calyx_connection) : Prop :=
  match a with
  | KWrite _ e => conns_ok_mem width mems e n wires
  | KAssign _ e => conns_ok_mem width mems e n wires
  | KSeq a1 a2 => action_conns_ok_mem width mems a1 n (gname ++ "a") wires /\ action_conns_ok_mem width mems a2 (fst (lower_action_mem width mems n (gname ++ "a") a1)) (gname ++ "b") wires
  | KIf c tb fb => conns_ok_mem width mems c n wires /\ action_conns_ok_mem width mems tb (fst (lower_expr_mem width mems n c)) (gname ++ "t") wires /\ action_conns_ok_mem width mems fb (fst (lower_action_mem width mems (fst (lower_expr_mem width mems n c)) (gname ++ "t") tb)) (gname ++ "f") wires
  | KMemWrite m addr data => conns_ok_mem width mems addr n wires /\ conns_ok_mem width mems data (fst (lower_expr_mem width mems n addr)) wires
  | _ => True
  end.


(* _mem mirrors of groups_closed / control_closed_depth(_2), plus the write-group case. *)

Fixpoint groups_closed_mem (f width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (groups : list calyx_group) : Prop :=
  match groups with
  | nil => True
  | cons (calyx_Group _ conns) rest =>
      (match find_in conns with Some (_, rhs) => closed_rhs_mem f width regs cells wires rhs | None => True end) /\
      (match find_mem_write conns with
       | Some (_, raddr, rdata) => closed_rhs_mem f width regs cells wires raddr /\ closed_rhs_mem f width regs cells wires rdata
       | None => True
       end) /\ groups_closed_mem f width regs cells wires rest
  | cons (calyx_CombGroup _ _) rest => groups_closed_mem f width regs cells wires rest
  end.

Fixpoint control_closed_depth_mem (d f width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (groups : list calyx_group) (c : calyx_control) : Prop :=
  match d with
  | 0 => True
  | S d' => match c with
    | calyx_Seq steps => List.Forall (control_closed_depth_mem d' f width regs cells wires groups) steps
    | calyx_Enable _ => groups_closed_mem f width regs cells wires groups
    | calyx_If cond tb fb => closed_rhs_mem f width regs cells wires cond /\ control_closed_depth_mem d' f width regs cells wires groups tb /\ control_closed_depth_mem d' f width regs cells wires groups fb
    end
  end.

Fixpoint control_closed_depth2_mem (d f width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (groups : list calyx_group) (c : calyx_control) : Prop :=
  match d with
  | 0 => match c with
      | calyx_Enable _ => groups_closed_mem f width regs cells wires groups
      | _ => False
    end
  | S d' => match c with
      | calyx_Seq steps => List.Forall (control_closed_depth2_mem d' f width regs cells wires groups) steps
      | calyx_Enable _ => groups_closed_mem f width regs cells wires groups
      | calyx_If cond tb fb => closed_rhs_mem f width regs cells wires cond /\ control_closed_depth2_mem d' f width regs cells wires groups tb /\ control_closed_depth2_mem d' f width regs cells wires groups fb
    end
  end.


(* _mem mirror of action_closed_ok, with the KMemWrite case. *)

Fixpoint action_closed_ok_mem (fuel width : nat) (mems : list (string * nat * nat)) (n : nat) (gname : string) (regs : string -> nat) (cells : list calyx_cell) (w : list calyx_connection) (a : k_action) : Prop :=
  match a with
  | KWrite _ e =>
      closed_rhs_mem (S (fuel - 2)) width regs cells w (lower_rhs_at_mem width mems n e) /\
      (forall v, In v (expr_vars e) -> forall f, f >= 2 -> closed_port_mem f width regs cells w (v ++ ".out")) /\
      (forall r, In r (expr_regs e) -> forall f, f >= 2 -> closed_port_mem f width regs cells w (r ++ ".out"))
  | KAssign _ e =>
      closed_rhs_mem (S (fuel - 2)) width regs cells w (lower_rhs_at_mem width mems n e) /\
      (forall v, In v (expr_vars e) -> forall f, f >= 2 -> closed_port_mem f width regs cells w (v ++ ".out")) /\
      (forall r, In r (expr_regs e) -> forall f, f >= 2 -> closed_port_mem f width regs cells w (r ++ ".out"))
  | KSeq a1 a2 =>
      action_closed_ok_mem fuel width mems n (gname ++ "a") regs cells w a1 /\
      action_closed_ok_mem fuel width mems (fst (lower_action_mem width mems n (gname ++ "a") a1)) (gname ++ "b") regs cells w a2
  | KIf c tb fb =>
      (closed_rhs_mem (S (fuel - 2)) width regs cells w (lower_rhs_at_mem width mems n c) /\
       (forall v, In v (expr_vars c) -> forall f, f >= 2 -> closed_port_mem f width regs cells w (v ++ ".out")) /\
       (forall r, In r (expr_regs c) -> forall f, f >= 2 -> closed_port_mem f width regs cells w (r ++ ".out"))) /\
      action_closed_ok_mem fuel width mems (fst (lower_expr_mem width mems n c)) (gname ++ "t") regs cells w tb /\
      action_closed_ok_mem fuel width mems (fst (lower_action_mem width mems (fst (lower_expr_mem width mems n c)) (gname ++ "t") tb)) (gname ++ "f") regs cells w fb
  | KMemWrite _ addr data =>
      closed_rhs_mem (S (fuel - 2)) width regs cells w (lower_rhs_at_mem width mems n addr) /\
      closed_rhs_mem (S (fuel - 2)) width regs cells w (lower_rhs_at_mem width mems (fst (lower_expr_mem width mems n addr)) data) /\
      (forall v, In v (expr_vars addr) -> forall f, f >= 2 -> closed_port_mem f width regs cells w (v ++ ".out")) /\
      (forall r, In r (expr_regs addr) -> forall f, f >= 2 -> closed_port_mem f width regs cells w (r ++ ".out")) /\
      (forall v, In v (expr_vars data) -> forall f, f >= 2 -> closed_port_mem f width regs cells w (v ++ ".out")) /\
      (forall r, In r (expr_regs data) -> forall f, f >= 2 -> closed_port_mem f width regs cells w (r ++ ".out"))
  | _ => True
  end.

(* ===================================================================== *)
(* Read-half correctness (lower_expr_correct_mem): the KMemRead case and *)
(* the lowering accessor mirror.                                         *)
(* ===================================================================== *)

Lemma lower_rhs_at_Ee_mem : forall width mems n e n1 cs rhs ccs,
  lower_expr_mem width mems n e = (n1, (cs, rhs, ccs)) -> lower_rhs_at_mem width mems n e = rhs.
Proof. intros. unfold lower_rhs_at_mem. rewrite H. cbn [fst snd]. reflexivity. Qed.

(* The KMemRead induction case of lower_expr_correct_mem.  `mems` is the
   memory *declaration list* (used for lowering, via mem_lookup); `mst` is the
   memory *state* (used for evaluation, via eval_*_mem).  Reading a memory
   returns `mst m (eval addr)`. *)
Lemma lower_expr_memread_correct : forall f width n mems mem addr regs mst env cells wires,
  mem_lookup mems mem <> None ->
  mem <> "" ->
  cell_prim mem cells = Some "std_mem_d1" ->
  wire_lookup (mem ++ ".addr0") wires = Some (lower_rhs_at_mem width mems (S n) addr) ->
  eval_rhs_mem f width regs mst (fun _=>0) cells wires (lower_rhs_at_mem width mems (S n) addr)
    = eval_expr_mem width regs mst env addr ->
  eval_rhs_mem (S (S f)) width regs mst (fun _=>0) cells wires (lower_rhs_at_mem width mems n (KMemRead mem addr))
  = eval_expr_mem width regs mst env (KMemRead mem addr).
Proof.
  intros f width n mems mem addr regs mst env cells wires Hlk Hne Hprim Hconn Hih.
  unfold lower_rhs_at_mem. cbn [lower_expr_mem].
  destruct (lower_expr_mem width mems (S n) addr) as [n1 [[cs raddr] ccs]] eqn:Eaddr.
  cbn [fst snd].
  destruct (mem_lookup mems mem) eqn:Emem.
  - destruct p as [ew aw]. cbn [fst snd].
    cbn [eval_rhs_mem].
    rewrite (eval_port_mem_read f width regs mst (fun _=>0) cells wires mem (lower_rhs_at_mem width mems (S n) addr) Hne Hprim Hconn).
    rewrite Hih.
    cbn [eval_expr_mem]. reflexivity.
  - exfalso. apply Hlk. reflexivity.
Qed.

(* ===================================================================== *)
(* eval_expr_mem computation on a supported binop (mirror of              *)
(* GeneralProof.eval_expr_binop_prim).  This is the read-half's          *)
(* expression-side helper for the KBinop case; it does not involve the    *)
(* eval_port/eval_rhs/closed_* machinery, so it mirrors cleanly with only *)
(* the `mst` threading.                                                   *)
(* ===================================================================== *)

Lemma eval_expr_mem_binop_prim : forall op width regs mst env l r,
  binop_supported op ->
  eval_expr_mem width regs mst env (KBinop op l r) =
  (if String.eqb (binop_prim op) "std_add" then Nat.modulo (eval_expr_mem width regs mst env l + eval_expr_mem width regs mst env r) (Nat.pow 2 width)
   else if String.eqb (binop_prim op) "std_sub" then Nat.modulo (eval_expr_mem width regs mst env l + Nat.pow 2 width - eval_expr_mem width regs mst env r) (Nat.pow 2 width)
   else if String.eqb (binop_prim op) "std_and" then Nat.land (eval_expr_mem width regs mst env l) (eval_expr_mem width regs mst env r)
   else if String.eqb (binop_prim op) "std_or" then Nat.lor (eval_expr_mem width regs mst env l) (eval_expr_mem width regs mst env r)
   else if String.eqb (binop_prim op) "std_xor" then Nat.lxor (eval_expr_mem width regs mst env l) (eval_expr_mem width regs mst env r)
   else if String.eqb (binop_prim op) "std_eq" then (if Nat.eqb (eval_expr_mem width regs mst env l) (eval_expr_mem width regs mst env r) then 1 else 0)
   else if String.eqb (binop_prim op) "std_lsh" then Nat.modulo (Nat.shiftl (eval_expr_mem width regs mst env l) (eval_expr_mem width regs mst env r)) (Nat.pow 2 width)
   else if String.eqb (binop_prim op) "std_rsh" then Nat.shiftr (eval_expr_mem width regs mst env l) (eval_expr_mem width regs mst env r)
   else if String.eqb (binop_prim op) "std_lt" then (if Nat.ltb (eval_expr_mem width regs mst env l) (eval_expr_mem width regs mst env r) then 1 else 0)
   else if String.eqb (binop_prim op) "std_le" then (if Nat.leb (eval_expr_mem width regs mst env l) (eval_expr_mem width regs mst env r) then 1 else 0)
   else if String.eqb (binop_prim op) "std_gt" then (if Nat.ltb (eval_expr_mem width regs mst env r) (eval_expr_mem width regs mst env l) then 1 else 0)
   else if String.eqb (binop_prim op) "std_ge" then (if Nat.leb (eval_expr_mem width regs mst env r) (eval_expr_mem width regs mst env l) then 1 else 0)
   else if String.eqb (binop_prim op) "std_neq" then (if Nat.eqb (eval_expr_mem width regs mst env l) (eval_expr_mem width regs mst env r) then 0 else 1)
   else if String.eqb (binop_prim op) "std_slt" then (if Nat.ltb (Nat.lxor (eval_expr_mem width regs mst env l) (Nat.pow 2 (width - 1))) (Nat.lxor (eval_expr_mem width regs mst env r) (Nat.pow 2 (width - 1))) then 1 else 0)
   else if String.eqb (binop_prim op) "std_sle" then (if Nat.leb (Nat.lxor (eval_expr_mem width regs mst env l) (Nat.pow 2 (width - 1))) (Nat.lxor (eval_expr_mem width regs mst env r) (Nat.pow 2 (width - 1))) then 1 else 0)
   else if String.eqb (binop_prim op) "std_sgt" then (if Nat.ltb (Nat.lxor (eval_expr_mem width regs mst env r) (Nat.pow 2 (width - 1))) (Nat.lxor (eval_expr_mem width regs mst env l) (Nat.pow 2 (width - 1))) then 1 else 0)
   else if String.eqb (binop_prim op) "std_sge" then (if Nat.leb (Nat.lxor (eval_expr_mem width regs mst env r) (Nat.pow 2 (width - 1))) (Nat.lxor (eval_expr_mem width regs mst env l) (Nat.pow 2 (width - 1))) then 1 else 0)
   else if String.eqb (binop_prim op) "std_srsh" then asr_value width (eval_expr_mem width regs mst env l) (eval_expr_mem width regs mst env r)
   else 0).
Proof.
  intros op width regs mst env l r Hb. destruct Hb as [Hadd | [Hsub | [Hand | [Hor | [Hxor | [Heq | [Hlsl | [Hlsr | [Hlt | [Hle | [Hgt | [Hge | [Hneq | [Hslt | [Hsle | [Hsgt | [Hsge | Hasr]]]]]]]]]]]]]]]]]; subst op; cbn; reflexivity.
Qed.

Lemma eval_port_binop_char_mem : forall f width regs mst cells wires c,
  eval_port_mem (S f) width regs mst (fun _ => 0) cells wires (c ++ ".out") =
  match cell_prim c cells with
  | Some prim =>
      if String.eqb prim "std_reg" then regs c
      else if String.eqb prim "std_mult_pipe" then (fun _ => 0) (c ++ "._internal_2")
      else if String.eqb prim "std_cat" then Nat.modulo (Nat.shiftl (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (cat_sz2 (cell_widths c cells)) + eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) (Nat.pow 2 width)
      else if String.eqb prim "std_slice" then match wire_lookup (c ++ ".in") wires with Some r => Nat.modulo (eval_rhs_mem f width regs mst (fun _ => 0) cells wires r) (Nat.pow 2 (slice_ow (cell_widths c cells))) | None => 0 end
      else if String.eqb prim "std_pad" then match wire_lookup (c ++ ".in") wires with Some r => eval_rhs_mem f width regs mst (fun _ => 0) cells wires r | None => 0 end
      else if String.eqb prim "std_signext" then match wire_lookup (c ++ ".in") wires with Some r => signext_value (sext_iw (cell_widths c cells)) width (eval_rhs_mem f width regs mst (fun _ => 0) cells wires r) | None => 0 end
      else if String.eqb prim "std_add" then Nat.modulo (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left") + eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) (Nat.pow 2 width)
      else if String.eqb prim "std_sub" then Nat.modulo (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left") + Nat.pow 2 width - eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) (Nat.pow 2 width)
      else if String.eqb prim "std_and" then Nat.land (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right"))
      else if String.eqb prim "std_or" then Nat.lor (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right"))
      else if String.eqb prim "std_xor" then Nat.lxor (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right"))
      else if String.eqb prim "std_eq" then (if Nat.eqb (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) then 1 else 0)
      else if String.eqb prim "std_lsh" then Nat.modulo (Nat.shiftl (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right"))) (Nat.pow 2 width)
      else if String.eqb prim "std_rsh" then Nat.shiftr (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right"))
      else if String.eqb prim "std_lt" then (if Nat.ltb (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) then 1 else 0)
      else if String.eqb prim "std_le" then (if Nat.leb (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) then 1 else 0)
      else if String.eqb prim "std_gt" then (if Nat.ltb (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) then 1 else 0)
      else if String.eqb prim "std_ge" then (if Nat.leb (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) then 1 else 0)
      else if String.eqb prim "std_neq" then (if Nat.eqb (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) then 0 else 1)
      else if String.eqb prim "std_slt" then (if Nat.ltb (Nat.lxor (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (Nat.pow 2 (width - 1))) (Nat.lxor (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) (Nat.pow 2 (width - 1))) then 1 else 0)
      else if String.eqb prim "std_sle" then (if Nat.leb (Nat.lxor (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (Nat.pow 2 (width - 1))) (Nat.lxor (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) (Nat.pow 2 (width - 1))) then 1 else 0)
      else if String.eqb prim "std_sgt" then (if Nat.ltb (Nat.lxor (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) (Nat.pow 2 (width - 1))) (Nat.lxor (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (Nat.pow 2 (width - 1))) then 1 else 0)
      else if String.eqb prim "std_sge" then (if Nat.leb (Nat.lxor (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right")) (Nat.pow 2 (width - 1))) (Nat.lxor (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (Nat.pow 2 (width - 1))) then 1 else 0)
      else if String.eqb prim "std_srsh" then asr_value width (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".left")) (eval_port_mem f width regs mst (fun _ => 0) cells wires (c ++ ".right"))
      else if String.eqb prim "std_not" then match wire_lookup (c ++ ".in") wires with Some r => (Nat.pow 2 width - 1) - eval_rhs_mem f width regs mst (fun _ => 0) cells wires r | None => (Nat.pow 2 width - 1) end
      else if String.eqb prim "std_wire" then match wire_lookup (c ++ ".in") wires with Some r => eval_rhs_mem f width regs mst (fun _ => 0) cells wires r | None => 0 end
      else 0
  | None =>
      match wire_lookup (c ++ ".out") wires with
      | Some r => eval_rhs_mem f width regs mst (fun _ => 0) cells wires r
      | None => match wire_lookup (c ++ ".in") wires with Some r => eval_rhs_mem f width regs mst (fun _ => 0) cells wires r | None => 0 end
      end
  end.
Proof.
  intros. cbn [eval_port_mem].
  rewrite is_input_port_out. rewrite (strip_suffix_read_data_out c). cbn. rewrite (strip_out_app c). cbn.
  reflexivity.
Qed.

Lemma closed_port_binop_char_mem : forall f width regs cells wires c,
  closed_port_mem (S f) width regs cells wires (c ++ ".out") ->
  (match cell_prim c cells with
   | Some prim =>
       if String.eqb prim "std_reg" then True
       else if String.eqb prim "std_mult_pipe" then True
       else if String.eqb prim "std_cat" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_slice" then match wire_lookup (c ++ ".in") wires with Some r => closed_rhs_mem f width regs cells wires r | None => False end
       else if String.eqb prim "std_pad" then match wire_lookup (c ++ ".in") wires with Some r => closed_rhs_mem f width regs cells wires r | None => False end
       else if String.eqb prim "std_signext" then match wire_lookup (c ++ ".in") wires with Some r => closed_rhs_mem f width regs cells wires r | None => False end
       else if String.eqb prim "std_add" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_sub" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_and" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_or" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_xor" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_eq" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_lsh" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_rsh" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_lt" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_le" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_gt" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_ge" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_neq" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_slt" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_sle" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_sgt" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_sge" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_srsh" then closed_port_mem f width regs cells wires (c ++ ".left") /\ closed_port_mem f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_not" then match wire_lookup (c ++ ".in") wires with Some r => closed_rhs_mem f width regs cells wires r | None => False end
       else if String.eqb prim "std_wire" then match wire_lookup (c ++ ".in") wires with Some r => closed_rhs_mem f width regs cells wires r | None => False end
       else True
   | None =>
       match wire_lookup (c ++ ".out") wires with
       | Some r => closed_rhs_mem f width regs cells wires r
       | None => match wire_lookup (c ++ ".in") wires with Some r => closed_rhs_mem f width regs cells wires r | None => False end
       end
   end).
Proof.
  intros. cbn [closed_port_mem] in H. rewrite is_input_port_out in H.
  rewrite (strip_suffix_read_data_out c) in H. cbn in H.
  rewrite (strip_out_app c) in H.
  exact H.
Qed.

Lemma eval_mono_mem : forall f,
  (forall width regs mst cells wires rhs, closed_rhs_mem (S f) width regs cells wires rhs -> eval_rhs_mem (S f) width regs mst (fun _ => 0) cells wires rhs = eval_rhs_mem (S (S f)) width regs mst (fun _ => 0) cells wires rhs) /\
  (forall width regs mst cells wires port, closed_port_mem (S f) width regs cells wires port -> eval_port_mem (S f) width regs mst (fun _ => 0) cells wires port = eval_port_mem (S (S f)) width regs mst (fun _ => 0) cells wires port).
Proof.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs mst cells wires rhs H. simpl in H. destruct rhs as [s | w v]; simpl in H; [exfalso; exact H | reflexivity].
    + intros width regs mst cells wires port H.
      destruct (is_input_port port) eqn:Ei; [cbn [eval_port_mem]; rewrite Ei; reflexivity |].
      simpl in *; rewrite Ei in *; simpl in *.
      destruct (strip_suffix ".read_data" port) as [base |] eqn:Es.
      * simpl in *.
        destruct (cell_prim base cells) as [prim|] eqn:Hcp; simpl in H;
        [ destruct (String.eqb prim "std_mem_d1") eqn:E; simpl in H;
          [ destruct (wire_lookup (base ++ ".addr0") wires) as [r|] eqn:Hw; simpl in H;
            [ exfalso; exact H | exfalso; exact H ]
          | exfalso; exact H ]
        | exfalso; exact H ].
      * simpl in *.
        destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
        ** simpl in *.
           destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_cat"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_slice"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [exfalso; exact H | exfalso; exact H] |].
        destruct (String.eqb prim "std_pad"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [exfalso; exact H | exfalso; exact H] |].
destruct (String.eqb prim "std_signext"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [exfalso; exact H | exfalso; exact H] |].
        destruct (String.eqb prim "std_add"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_sub"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_and"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_or"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_xor"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_eq"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_lsh"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_rsh"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_lt"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_le"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_gt"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_ge"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_neq"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_slt"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_sle"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_sgt"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_sge"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_srsh"); [destruct H as [Hl Hr]; exfalso; exact Hl |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [exfalso; exact H | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [exfalso; exact H | exfalso; exact H] |].
        reflexivity.
        ** simpl in *. destruct (wire_lookup port wires) as [r|] eqn:Hw; simpl in H; [exfalso; exact H | destruct (wire_lookup (strip_out port ++ ".in") wires) as [r2|] eqn:Hw2; simpl in H; [exfalso; exact H | exfalso; exact H]].
  - split.
    + intros width regs mst cells wires rhs H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| reflexivity].
      simpl. apply (IHp width regs mst cells wires s H).
    + intros width regs mst cells wires port H.
      destruct (is_input_port port) eqn:Ei; [cbn [eval_port_mem]; rewrite Ei; reflexivity |].
      simpl in *; rewrite Ei in *; simpl in *.
      destruct (strip_suffix ".read_data" port) as [base |] eqn:Es.
      * simpl in *.
        destruct (cell_prim base cells) as [prim|] eqn:Hcp; simpl in H;
        [ destruct (String.eqb prim "std_mem_d1") eqn:E; simpl in H;
          [ destruct (wire_lookup (base ++ ".addr0") wires) as [r|] eqn:Hw; simpl in H;
            [ f_equal; apply (IHr width regs mst cells wires r H) | exfalso; exact H ]
          | exfalso; exact H ]
        | exfalso; exact H ].
      * simpl in *.
        destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
        ** simpl in *.
           destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_cat"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_slice"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [rewrite (IHr width regs mst cells wires r H); reflexivity | exfalso; exact H] |].
        destruct (String.eqb prim "std_pad"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [rewrite (IHr width regs mst cells wires r H); reflexivity | exfalso; exact H] |].
destruct (String.eqb prim "std_signext"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [rewrite (IHr width regs mst cells wires r H); reflexivity | exfalso; exact H] |].
        destruct (String.eqb prim "std_add"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_sub"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_and"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_or"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_xor"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_eq"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_lsh"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_rsh"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_lt"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_le"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_gt"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_ge"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_neq"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_slt"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_sle"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_sgt"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_sge"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_srsh"); [destruct H as [Hl Hr]; rewrite (IHp width regs mst cells wires (strip_out port ++ ".left") Hl), (IHp width regs mst cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [rewrite (IHr width regs mst cells wires r H); reflexivity | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [rewrite (IHr width regs mst cells wires r H); reflexivity | exfalso; exact H] |].
        reflexivity.
        ** simpl in *. destruct (wire_lookup port wires) as [r|] eqn:Hw; simpl in H; [rewrite (IHr width regs mst cells wires r H); reflexivity | destruct (wire_lookup (strip_out port ++ ".in") wires) as [r2|] eqn:Hw2; simpl in H; [rewrite (IHr width regs mst cells wires r2 H); reflexivity | exfalso; exact H]].
Qed.

Lemma closed_mono_mem : forall f,
  (forall width regs cells wires rhs, closed_rhs_mem f width regs cells wires rhs -> closed_rhs_mem (S f) width regs cells wires rhs) /\
  (forall width regs cells wires port, closed_port_mem f width regs cells wires port -> closed_port_mem (S f) width regs cells wires port).
Proof.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs cells wires rhs H. exfalso; exact H.
    + intros width regs cells wires port H. exfalso; exact H.
  - split.
    + intros width regs cells wires rhs H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| exact H].
      simpl. apply (IHp width regs cells wires s H).
    + intros width regs cells wires port H.
      destruct (is_input_port port) eqn:Ei; [cbn [closed_port_mem]; rewrite Ei; exact I |].
      simpl in *; rewrite Ei in *; simpl in *.
      destruct (strip_suffix ".read_data" port) as [base |] eqn:Es.
      * simpl in *.
        destruct (cell_prim base cells) as [prim|] eqn:Hcp; simpl in H;
        [ destruct (String.eqb prim "std_mem_d1") eqn:E; simpl in H;
          [ destruct (wire_lookup (base ++ ".addr0") wires) as [r|] eqn:Hw; simpl in H;
            [ apply (IHr width regs cells wires r H) | exfalso; exact H ]
          | exfalso; exact H ]
        | exfalso; exact H ].
      * simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
        ** simpl in *.
           destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
        destruct (String.eqb prim "std_cat"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_slice"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [apply (IHr width regs cells wires r H) | exfalso; exact H] |].
        destruct (String.eqb prim "std_pad"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [apply (IHr width regs cells wires r H) | exfalso; exact H] |].
destruct (String.eqb prim "std_signext"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [apply (IHr width regs cells wires r H) | exfalso; exact H] |].
        destruct (String.eqb prim "std_add"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_sub"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_and"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_or"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_xor"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_eq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_lsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_rsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_lt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_le"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_gt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_ge"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_neq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_slt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_sle"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_sgt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_sge"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_srsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [apply (IHr width regs cells wires r H) | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [apply (IHr width regs cells wires r H) | exfalso; exact H] |].
        exact H.
        ** simpl in *. destruct (wire_lookup port wires) as [r|] eqn:Hw; simpl in H; [apply (IHr width regs cells wires r H) | destruct (wire_lookup (strip_out port ++ ".in") wires) as [r2|] eqn:Hw2; simpl in H; [apply (IHr width regs cells wires r2 H) | exfalso; exact H]].
Qed.

Lemma eval_port_mono2_mem : forall f width regs mst cells wires port,
  closed_port_mem f width regs cells wires port ->
  eval_port_mem f width regs mst (fun _ => 0) cells wires port = eval_port_mem (S (S f)) width regs mst (fun _ => 0) cells wires port.
Proof.
  intros f width regs mst cells wires port H. destruct f as [|f']; [exfalso; exact H |].
  destruct (eval_mono_mem f') as [_ E1]. destruct (eval_mono_mem (S f')) as [_ E2]. destruct (closed_mono_mem (S f')) as [_ C1].
  transitivity (eval_port_mem (S (S f')) width regs mst (fun _ => 0) cells wires port).
  - apply (E1 width regs mst cells wires port H).
  - apply (E2 width regs mst cells wires port (C1 width regs cells wires port H)).
Qed.

Lemma eval_rhs_mono2_mem : forall f width regs mst cells wires rhs,
  closed_rhs_mem f width regs cells wires rhs ->
  eval_rhs_mem f width regs mst (fun _ => 0) cells wires rhs = eval_rhs_mem (S (S f)) width regs mst (fun _ => 0) cells wires rhs.
Proof.
  intros f width regs mst cells wires rhs H. destruct f as [|f']; [exfalso; exact H |].
  simpl in H. destruct rhs as [s | w v]; simpl in H; [| reflexivity].
  simpl. apply (eval_port_mono2_mem f' width regs mst cells wires s H).
Qed.


(* ===================================================================== *)
(* _mem mirrors of the remaining GeneralProof.v helper lemmas that the    *)
(* regs-only `lower_expr_correct` proof relies on.  Each carries the      *)
(* extra std_mem_d1 `.read_data` branch (via the strip_suffix_read_data_* *)
(* negations) and threads `mems`/`mst` exactly like the corresponding     *)
(* lowering/evaluation functions.                                         *)
(* ===================================================================== *)

Lemma closed_rhs_1_sig_false_mem : forall width regs cells wires s, closed_rhs_mem 1 width regs cells wires (calyx_Sig s) = False.
Proof. intros. simpl. reflexivity. Qed.

Lemma closed_port_1_conn_false_mem : forall width regs cells wires c,
  cell_prim (c ++ ".") cells = None ->
  is_input_port (c ++ ".left") = false ->
  closed_port_mem 1 width regs cells wires (c ++ ".left") -> False.
Proof.
  intros width regs cells wires c H Hni H0. cbn [closed_port_mem] in H0. rewrite Hni in H0.
  rewrite (strip_suffix_read_data_left c) in H0. cbn in H0.
  rewrite (strip_out_left c) in H0. rewrite H in H0. cbn in H0.
  destruct (wire_lookup (c ++ ".left") wires) as [r|] eqn:Hw; cbn in H0; [exact H0 |].
  destruct (wire_lookup ((c ++ ".") ++ ".in") wires) as [r2|] eqn:Hw2; cbn in H0; [exact H0 | exact H0].
Qed.

Lemma closed_port_binop_lt_false_mem : forall op n width regs cells wires,
  closed_port_mem 1 width regs cells wires (binop_name op ++ nat_suffix n ++ ".out") ->
  cell_prim (binop_name op ++ nat_suffix n) cells = Some (binop_prim op) ->
  False.
Proof.
  intros op n width regs cells wires H Hcp. cbn in H.
  rewrite <- (string_app_assoc (binop_name op) (nat_suffix n) ".out") in H.
  rewrite (strip_suffix_read_data_out (binop_name op ++ nat_suffix n)) in H.
  cbn in H.
  rewrite (strip_out_app (binop_name op ++ nat_suffix n)) in H.
  rewrite Hcp in H. cbn in H. rewrite is_input_port_out in H.
  unfold binop_prim in H.
  destruct (String.eqb op "sub") eqn:Esub; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "and") eqn:Eand; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "or") eqn:Eor; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "xor") eqn:Exor; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "eq") eqn:Eeq; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "lsl") eqn:Elsl; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "lsr") eqn:Elsr; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "lt") eqn:Elt; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "le") eqn:Ele; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "gt") eqn:Egt; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "ge") eqn:Ege; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "neq") eqn:Eneq; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "slt") eqn:EneqZ0; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "sle") eqn:EneqZ1; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "sgt") eqn:EneqZ2; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "sge") eqn:EneqZ3; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  destruct (String.eqb op "asr") eqn:EneqZ4; [ cbn in H; destruct H as [Hl Hr]; exact Hl |].
  cbn in H. destruct H as [Hl Hr]; exact Hl.
Qed.

Lemma closed_port_cat_lt_false_mem : forall n width regs cells wires,
  closed_port_mem 1 width regs cells wires ((cat_name n) ++ ".out") ->
  cell_prim (cat_name n) cells = Some "std_cat" ->
  False.
Proof.
  intros n width regs cells wires H Hcp.
  cbn [closed_port_mem] in H. rewrite is_input_port_out in H.
  rewrite (strip_suffix_read_data_out (cat_name n)) in H.
  rewrite (strip_out_app (cat_name n)) in H.
  cbv zeta in H. cbv iota in H.
  rewrite Hcp in H. cbn in H.
  destruct H as [Hl Hr]; exact Hl.
Qed.

Lemma closed_port_cat_lt_false3_mem : forall n width regs cells wires,
  cells_dot_free cells = true ->
  wire_lookup ((cat_name n) ++ ".left") wires = Some (calyx_Sig ((cat_name (S n)) ++ ".out")) ->
  closed_port_mem 3 width regs cells wires ((cat_name n) ++ ".out") ->
  cell_prim (cat_name n) cells = Some "std_cat" ->
  False.
Proof.
  intros n width regs cells wires Hdot Hwl H Hcp.
  apply (closed_port_binop_char_mem 2 width regs cells wires (cat_name n)) in H.
  rewrite Hcp in H. cbn in H. destruct H as [Hl Hr].
  apply (closed_port_conn_left_mem 1 width regs cells wires (cat_name n) (cell_prim_dot_neq (cat_name n) cells Hdot)) in Hl.
  rewrite Hwl in Hl. cbn in Hl. unfold closed_rhs_mem in Hl. cbn in Hl. exact Hl.
Qed.

Lemma closed_port_cat_lt_false4_mem : forall n width regs cells wires,
  cells_dot_free cells = true ->
  wire_lookup ((cat_name n) ++ ".left") wires = Some (calyx_Sig ((cat_name (S n)) ++ ".out")) ->
  cell_prim (cat_name (S n)) cells = Some "std_slice" ->
  closed_port_mem 4 width regs cells wires ((cat_name n) ++ ".out") ->
  cell_prim (cat_name n) cells = Some "std_cat" ->
  False.
Proof.
  intros n width regs cells wires Hdot Hwl Hsl_prim H Hcp.
  apply (closed_port_binop_char_mem 3 width regs cells wires (cat_name n)) in H.
  rewrite Hcp in H. cbn in H. destruct H as [Hl Hr].
  apply (closed_port_conn_left_mem 2 width regs cells wires (cat_name n) (cell_prim_dot_neq (cat_name n) cells Hdot)) in Hl.
  rewrite Hwl in Hl. cbn in Hl. unfold closed_rhs_mem in Hl. cbn in Hl.
  apply (closed_port_binop_char_mem 0 width regs cells wires (cat_name (S n))) in Hl.
  rewrite Hsl_prim in Hl. rewrite string_eqb_refl in Hl. cbv iota in Hl.
  destruct (wire_lookup ((cat_name (S n)) ++ ".in") wires) as [r|] eqn:Hw; [unfold closed_rhs_mem in Hl; cbn in Hl; exact Hl | exfalso; exact Hl].
Qed.

Lemma closed_port_1_not_false_mem : forall width regs cells wires c rhs,
  cell_prim c cells = Some "std_not" ->
  wire_lookup (c ++ ".in") wires = Some rhs ->
  closed_port_mem 1 width regs cells wires (c ++ ".out") = False.
Proof.
  intros. cbn [closed_port_mem]. rewrite is_input_port_out. rewrite (strip_suffix_read_data_out c). cbn. rewrite (strip_out_app c). rewrite H. simpl. rewrite H0. simpl. reflexivity.
Qed.

Lemma closed_port_1_not_false_pad_mem : forall width regs cells wires c rhs,
  cell_prim c cells = Some "std_pad" ->
  wire_lookup (c ++ ".in") wires = Some rhs ->
  closed_port_mem 1 width regs cells wires (c ++ ".out") = False.
Proof.
  intros. cbn [closed_port_mem]. rewrite is_input_port_out. rewrite (strip_suffix_read_data_out c). cbn. rewrite (strip_out_app c). rewrite H. simpl. rewrite H0. simpl. reflexivity.
Qed.

Lemma closed_port_1_not_false_sext_mem : forall width regs cells wires c rhs,
  cell_prim c cells = Some "std_signext" ->
  wire_lookup (c ++ ".in") wires = Some rhs ->
  closed_port_mem 1 width regs cells wires (c ++ ".out") = False.
Proof.
  intros. cbn [closed_port_mem]. rewrite is_input_port_out. rewrite (strip_suffix_read_data_out c). cbn. rewrite (strip_out_app c). rewrite H. simpl. rewrite H0. simpl. reflexivity.
Qed.

Lemma closed_rhs_3_unop_in_mem : forall width regs cells wires c,
  cell_prim c cells = Some "std_not" ->
  closed_rhs_mem 3 width regs cells wires (calyx_Sig (c ++ ".out")) =
  match wire_lookup (c ++ ".in") wires with
  | Some r => closed_rhs_mem 1 width regs cells wires r
  | None => False
  end.
Proof.
  intros. cbn [closed_rhs_mem closed_port_mem]. rewrite is_input_port_out. rewrite (strip_suffix_read_data_out c). cbn. rewrite (strip_out_app c). rewrite H. simpl. reflexivity.
Qed.

Lemma closed_rhs_3_pad_in_mem : forall width regs cells wires c,
  cell_prim c cells = Some "std_pad" ->
  closed_rhs_mem 3 width regs cells wires (calyx_Sig (c ++ ".out")) =
  match wire_lookup (c ++ ".in") wires with
  | Some r => closed_rhs_mem 1 width regs cells wires r
  | None => False
  end.
Proof.
  intros. cbn [closed_rhs_mem closed_port_mem]. rewrite is_input_port_out. rewrite (strip_suffix_read_data_out c). cbn. rewrite (strip_out_app c). rewrite H. simpl. reflexivity.
Qed.

Lemma closed_rhs_3_sext_in_mem : forall width regs cells wires c,
  cell_prim c cells = Some "std_signext" ->
  closed_rhs_mem 3 width regs cells wires (calyx_Sig (c ++ ".out")) =
  match wire_lookup (c ++ ".in") wires with
  | Some r => closed_rhs_mem 1 width regs cells wires r
  | None => False
  end.
Proof.
  intros. cbn [closed_rhs_mem closed_port_mem]. rewrite is_input_port_out. rewrite (strip_suffix_read_data_out c). cbn. rewrite (strip_out_app c). rewrite H. simpl. reflexivity.
Qed.

Lemma closed_rhs_2_unop_false_mem : forall width regs cells wires c rhs,
  cell_prim c cells = Some "std_not" ->
  wire_lookup (c ++ ".in") wires = Some rhs ->
  closed_rhs_mem 2 width regs cells wires (calyx_Sig (c ++ ".out")) = False.
Proof.
  intros. change (closed_port_mem 1 width regs cells wires (c ++ ".out") = False). apply (closed_port_1_not_false_mem width regs cells wires c rhs H H0).
Qed.

Lemma closed_rhs_2_pad_false_mem : forall width regs cells wires c rhs,
  cell_prim c cells = Some "std_pad" ->
  wire_lookup (c ++ ".in") wires = Some rhs ->
  closed_rhs_mem 2 width regs cells wires (calyx_Sig (c ++ ".out")) = False.
Proof.
  intros. change (closed_port_mem 1 width regs cells wires (c ++ ".out") = False). apply (closed_port_1_not_false_pad_mem width regs cells wires c rhs H H0).
Qed.

Lemma closed_rhs_2_sext_false_mem : forall width regs cells wires c rhs,
  cell_prim c cells = Some "std_signext" ->
  wire_lookup (c ++ ".in") wires = Some rhs ->
  closed_rhs_mem 2 width regs cells wires (calyx_Sig (c ++ ".out")) = False.
Proof.
  intros. change (closed_port_mem 1 width regs cells wires (c ++ ".out") = False). apply (closed_port_1_not_false_sext_mem width regs cells wires c rhs H H0).
Qed.

Lemma lower_expr_binop_neq_const_mem : forall width mems n o l0 r0 n1 cl ccl w v,
  lower_expr_mem width mems n (KBinop o l0 r0) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof.
  intros.
  assert (Hrhs : lower_rhs_at_mem width mems n (KBinop o l0 r0) = calyx_Const w v).
  { unfold lower_rhs_at_mem. rewrite H. cbn [fst snd]. reflexivity. }
  assert (Hsig : lower_rhs_at_mem width mems n (KBinop o l0 r0) = calyx_Sig ((binop_name o ++ nat_suffix n) ++ ".out")).
  { unfold lower_rhs_at_mem. cbn [lower_expr_mem]. destruct (lower_expr_mem width mems (S n) l0) as [m1 [[cl1 rl1] ccl1]]. destruct (lower_expr_mem width mems m1 r0) as [m2 [[cr1 rr1] ccr1]]. cbn [fst snd]. reflexivity. }
  rewrite Hsig in Hrhs. discriminate.
Qed.

Lemma lower_expr_cat_neq_const_mem : forall width mems n sz2 l0 r0 n1 cl ccl w v,
  lower_expr_mem width mems n (KCat sz2 l0 r0) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof.
  intros.
  assert (Hrhs : lower_rhs_at_mem width mems n (KCat sz2 l0 r0) = calyx_Const w v).
  { unfold lower_rhs_at_mem. rewrite H. cbn [fst snd]. reflexivity. }
  assert (Hsig : lower_rhs_at_mem width mems n (KCat sz2 l0 r0) = calyx_Sig ((cat_name n) ++ ".out")).
  { unfold lower_rhs_at_mem. cbn [lower_expr_mem]. destruct (lower_expr_mem width mems (S (S (S n))) l0) as [m1 [[cl1 rl1] ccl1]]. destruct (lower_expr_mem width mems m1 r0) as [m2 [[cr1 rr1] ccr1]]. cbn [fst snd]. reflexivity. }
  rewrite Hsig in Hrhs. discriminate.
Qed.

Lemma lower_expr_pad_neq_const_mem : forall width mems n sz e0 n1 cl ccl w v,
  lower_expr_mem width mems n (KPad sz e0) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof.
  intros.
  assert (Hrhs : lower_rhs_at_mem width mems n (KPad sz e0) = calyx_Const w v).
  { unfold lower_rhs_at_mem. rewrite H. cbn [fst snd]. reflexivity. }
  assert (Hsig : lower_rhs_at_mem width mems n (KPad sz e0) = calyx_Sig ((cat_name n) ++ ".out")).
  { unfold lower_rhs_at_mem. cbn [lower_expr_mem]. destruct (lower_expr_mem width mems (S n) e0) as [m1 [[cl1 rl1] ccl1]]. cbn [fst snd]. reflexivity. }
  rewrite Hsig in Hrhs. discriminate.
Qed.

Lemma lower_expr_sext_neq_const_mem : forall width mems n sz e0 n1 cl ccl w v,
  lower_expr_mem width mems n (KSext sz e0) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof.
  intros.
  assert (Hrhs : lower_rhs_at_mem width mems n (KSext sz e0) = calyx_Const w v).
  { unfold lower_rhs_at_mem. rewrite H. cbn [fst snd]. reflexivity. }
  assert (Hsig : lower_rhs_at_mem width mems n (KSext sz e0) = calyx_Sig ((cat_name n) ++ ".out")).
  { unfold lower_rhs_at_mem. cbn [lower_expr_mem]. destruct (lower_expr_mem width mems (S n) e0) as [m1 [[cl1 rl1] ccl1]]. cbn [fst snd]. reflexivity. }
  rewrite Hsig in Hrhs. discriminate.
Qed.

Lemma lower_expr_unop_neq_const_mem : forall width mems n o e0 n1 cl ccl w v,
  lower_expr_mem width mems n (KUnop o e0) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof.
  intros.
  assert (Hrhs : lower_rhs_at_mem width mems n (KUnop o e0) = calyx_Const w v).
  { unfold lower_rhs_at_mem. rewrite H. cbn [fst snd]. reflexivity. }
  assert (Hsig : lower_rhs_at_mem width mems n (KUnop o e0) = calyx_Sig (("inv" ++ nat_suffix n) ++ ".out")).
  { unfold lower_rhs_at_mem. cbn [lower_expr_mem]. destruct (lower_expr_mem width mems (S n) e0) as [m1 [[cs1 rhs1] ccs1]]. cbn [fst snd]. reflexivity. }
  rewrite Hsig in Hrhs. discriminate.
Qed.

Lemma lower_rhs_at_const_inv_spec_mem : forall wd mems n value w v,
  lower_rhs_at_mem wd mems n (KConst value) = calyx_Const w v -> value = v.
Proof.
  intros. unfold lower_rhs_at_mem in H. change (calyx_Const wd value = calyx_Const w v) in H. inversion H. subst. reflexivity.
Qed.

Lemma lower_expr_var_neq_const_mem : forall width mems n v0 n1 cl ccl w v,
  lower_expr_mem width mems n (KVar v0) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof. intros. cbn in H. congruence. Qed.

Lemma lower_expr_read_neq_const_mem : forall width mems n r0 n1 cl ccl w v,
  lower_expr_mem width mems n (KRead r0) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof. intros. cbn in H. congruence. Qed.

Lemma lower_expr_input_neq_const_mem : forall width mems n r0 n1 cl ccl w v,
  lower_expr_mem width mems n (KInput r0) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof. intros. cbn in H. congruence. Qed.

Lemma lower_expr_unsup_const_mem : forall width mems n what n1 cl ccl w v,
  lower_expr_mem width mems n (KUnsupportedE what) = (n1, (cl, calyx_Const w v, ccl)) -> v = 0.
Proof. intros. cbn in H. congruence. Qed.

Lemma lower_expr_memread_const_mem : forall width mems n mem addr n1 cl ccl w v,
  lower_expr_mem width mems n (KMemRead mem addr) = (n1, (cl, calyx_Const w v, ccl)) -> v = 0.
Proof.
  intros. cbn in H.
  destruct (lower_expr_mem width mems (S n) addr) as [m1 [[cs rhs] ccs]] eqn:Eaddr.
  cbn in H.
  destruct (mem_lookup mems mem) as [[ew aw]|] eqn:Emem; cbn in H.
  - congruence.
  - congruence.
Qed.

Lemma lower_expr_memread_neq_const_mem : forall width mems n mem addr n1 cl ccl w v,
  mem_lookup mems mem <> None ->
  lower_expr_mem width mems n (KMemRead mem addr) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof.
  intros width mems n mem addr n1 cl ccl w v Hlk H.
  cbn in H.
  destruct (lower_expr_mem width mems (S n) addr) as [m1 [[cs rhs] ccs]] eqn:Eaddr.
  cbn in H.
  destruct (mem_lookup mems mem) as [[ew aw]|] eqn:Emem; cbn in H.
  - congruence.
  - exfalso. apply Hlk. reflexivity.
Qed.

(* Memory names referenced by an expression (for the KMemRead well-formedness premise). *)
Fixpoint expr_mems (e : k_expr) : list string :=
  match e with
  | KBinop _ l r => List.app (expr_mems l) (expr_mems r)
  | KCat _ l r => List.app (expr_mems l) (expr_mems r)
  | KPad _ e => expr_mems e
  | KSext _ e => expr_mems e
  | KUnop _ e => expr_mems e
  | KMemRead m a => cons m (expr_mems a)
  | _ => nil
  end.

Lemma lower_expr_const_eval_mem : forall width mems n e n1 cl ccl w v regs mst env,
  (forall m, In m (expr_mems e) -> mem_lookup mems m <> None) ->
  lower_expr_mem width mems n e = (n1, (cl, calyx_Const w v, ccl)) ->
  eval_expr_mem width regs mst env e = v.
Proof.
  intros width mems n e n1 cl ccl w v regs mst env Hmems H.
  destruct e as [v0 | n0 | r0 | r0 | o l0 r0' | sz2 l0 r0' | sz e0 | sz e0 | o' e0 | mem addr | w0]; simpl.
  - assert (Hconst : lower_rhs_at_mem width mems n (KConst v0) = calyx_Const w v) by (unfold lower_rhs_at_mem; rewrite H; cbn [fst snd]; reflexivity).
    apply (lower_rhs_at_const_inv_spec_mem width mems n v0 w v) in Hconst. rewrite Hconst. reflexivity.
  - exfalso. apply (lower_expr_var_neq_const_mem width mems n n0 n1 cl ccl w v). exact H.
  - exfalso. apply (lower_expr_read_neq_const_mem width mems n r0 n1 cl ccl w v). exact H.
  - exfalso. apply (lower_expr_input_neq_const_mem width mems n r0 n1 cl ccl w v). exact H.
  - exfalso. apply (lower_expr_binop_neq_const_mem width mems n o l0 r0' n1 cl ccl w v). exact H.
  - exfalso. apply (lower_expr_cat_neq_const_mem width mems n sz2 l0 r0' n1 cl ccl w v). exact H.
  - exfalso. apply (lower_expr_pad_neq_const_mem width mems n sz e0 n1 cl ccl w v). exact H.
  - exfalso. apply (lower_expr_sext_neq_const_mem width mems n sz e0 n1 cl ccl w v). exact H.
  - exfalso. apply (lower_expr_unop_neq_const_mem width mems n o' e0 n1 cl ccl w v). exact H.
  - exfalso. apply (lower_expr_memread_neq_const_mem width mems n mem addr n1 cl ccl w v (Hmems mem ltac:(cbn [expr_mems]; left; reflexivity))). exact H.
  - apply (lower_expr_unsup_const_mem width mems n w0 n1 cl ccl w v) in H. simpl in H. rewrite <- H. reflexivity.
Qed.

Lemma eval_rhs_slice_mem : forall f width regs mst cells wires base r,
  cell_prim base cells = Some "std_slice" ->
  wire_lookup (base ++ ".in") wires = Some r ->
  eval_rhs_mem (S (S (S f))) width regs mst (fun _ => 0) cells wires (calyx_Sig (base ++ ".out")) =
  Nat.modulo (eval_rhs_mem (S f) width regs mst (fun _ => 0) cells wires r) (Nat.pow 2 (slice_ow (cell_widths base cells))).
Proof.
  intros f width regs mst cells wires base r Hcp Hw.
  cbn [eval_rhs_mem]. rewrite (eval_port_binop_char_mem (S f) width regs mst cells wires base).
  rewrite Hcp. cbv iota. rewrite Hw. reflexivity.
Qed.

Lemma closed_rhs_slice_mem : forall f width regs cells wires base r,
  cell_prim base cells = Some "std_slice" ->
  wire_lookup (base ++ ".in") wires = Some r ->
  closed_rhs_mem (S (S (S f))) width regs cells wires (calyx_Sig (base ++ ".out")) =
  closed_rhs_mem (S f) width regs cells wires r.
Proof.
  intros f width regs cells wires base r Hcp Hw.
  cbn [closed_rhs_mem]. unfold closed_port_mem. rewrite is_input_port_out. rewrite (strip_suffix_read_data_out base). rewrite (strip_out_app base). fold closed_port_mem.
  rewrite Hcp. cbv iota. rewrite Hw. reflexivity.
Qed.



(* ===================================================================== *)
(* Memory-aware collection functions (shadow the GeneralProof versions    *)
(* to recurse into the KMemRead address, so the read-half induction can   *)
(* descend through a memory read).                                        *)
(* ===================================================================== *)

Fixpoint expr_inputs (e : k_expr) : list string :=
  match e with
  | KInput i => cons i nil
  | KBinop _ l r => List.app (expr_inputs l) (expr_inputs r)
  | KCat _ l r => List.app (expr_inputs l) (expr_inputs r)
  | KPad _ e => expr_inputs e
  | KSext _ e => expr_inputs e
  | KUnop _ e => expr_inputs e
  | KMemRead _ addr => expr_inputs addr
  | _ => nil
  end.

Fixpoint expr_binops (e : k_expr) : list string :=
  match e with
  | KBinop op l r => op :: List.app (expr_binops l) (expr_binops r)
  | KCat _ l r => List.app (expr_binops l) (expr_binops r)
  | KPad _ e' => expr_binops e'
  | KSext _ e' => expr_binops e'
  | KUnop _ e' => expr_binops e'
  | KMemRead _ addr => expr_binops addr
  | _ => nil
  end.

Fixpoint expr_unops (e : k_expr) : list string :=
  match e with
  | KUnop op e' => op :: expr_unops e'
  | KBinop _ l r => List.app (expr_unops l) (expr_unops r)
  | KCat _ l r => List.app (expr_unops l) (expr_unops r)
  | KPad _ e' => expr_unops e'
  | KSext _ e' => expr_unops e'
  | KMemRead _ addr => expr_unops addr
  | _ => nil
  end.

Lemma expr_inputs_binop_l : forall op l r v, In v (expr_inputs l) -> In v (expr_inputs (KBinop op l r)).
Proof. intros op l r v H. simpl. apply in_or_app. left. exact H. Qed.
Lemma expr_inputs_binop_r : forall op l r v, In v (expr_inputs r) -> In v (expr_inputs (KBinop op l r)).
Proof. intros op l r v H. simpl. apply in_or_app. right. exact H. Qed.
Lemma expr_inputs_cat_l : forall sz2 l r v, In v (expr_inputs l) -> In v (expr_inputs (KCat sz2 l r)).
Proof. intros sz2 l r v H. simpl. apply in_or_app. left. exact H. Qed.
Lemma expr_inputs_cat_r : forall sz2 l r v, In v (expr_inputs r) -> In v (expr_inputs (KCat sz2 l r)).
Proof. intros sz2 l r v H. simpl. apply in_or_app. right. exact H. Qed.
Lemma expr_inputs_pad : forall sz e v, In v (expr_inputs e) -> In v (expr_inputs (KPad sz e)).
Proof. intros. exact H. Qed.
Lemma expr_inputs_sext : forall sz e v, In v (expr_inputs e) -> In v (expr_inputs (KSext sz e)).
Proof. intros. exact H. Qed.
Lemma expr_inputs_unop : forall op e v, In v (expr_inputs e) -> In v (expr_inputs (KUnop op e)).
Proof. intros. exact H. Qed.

Lemma in_expr_binops_self : forall op l r, In op (expr_binops (KBinop op l r)).
Proof. intros. cbn [expr_binops]. left. reflexivity. Qed.
Lemma in_expr_unops_self : forall op e, In op (expr_unops (KUnop op e)).
Proof. intros. cbn [expr_unops]. left. reflexivity. Qed.
Lemma in_expr_binops_l : forall op0 op l r, In op (expr_binops l) -> In op (expr_binops (KBinop op0 l r)).
Proof. intros. cbn [expr_binops]. right. apply in_app_iff. left. exact H. Qed.
Lemma in_expr_binops_r : forall op0 op l r, In op (expr_binops r) -> In op (expr_binops (KBinop op0 l r)).
Proof. intros. cbn [expr_binops]. right. apply in_app_iff. right. exact H. Qed.
Lemma in_expr_unops_l : forall op0 op l r, In op (expr_unops l) -> In op (expr_unops (KBinop op0 l r)).
Proof. intros. cbn [expr_unops]. apply in_app_iff. left. exact H. Qed.
Lemma in_expr_unops_r : forall op0 op l r, In op (expr_unops r) -> In op (expr_unops (KBinop op0 l r)).
Proof. intros. cbn [expr_unops]. apply in_app_iff. right. exact H. Qed.
Lemma in_expr_binops_cat_l : forall sz2 op l r, In op (expr_binops l) -> In op (expr_binops (KCat sz2 l r)).
Proof. intros. cbn [expr_binops]. apply in_app_iff. left. exact H. Qed.
Lemma in_expr_binops_cat_r : forall sz2 op l r, In op (expr_binops r) -> In op (expr_binops (KCat sz2 l r)).
Proof. intros. cbn [expr_binops]. apply in_app_iff. right. exact H. Qed.
Lemma in_expr_unops_cat_l : forall sz2 op l r, In op (expr_unops l) -> In op (expr_unops (KCat sz2 l r)).
Proof. intros. cbn [expr_unops]. apply in_app_iff. left. exact H. Qed.
Lemma in_expr_unops_cat_r : forall sz2 op l r, In op (expr_unops r) -> In op (expr_unops (KCat sz2 l r)).
Proof. intros. cbn [expr_unops]. apply in_app_iff. right. exact H. Qed.
Lemma in_expr_binops_unop : forall op0 op e, In op (expr_binops e) -> In op (expr_binops (KUnop op0 e)).
Proof. intros. cbn [expr_binops]. exact H. Qed.
Lemma in_expr_unops_unop : forall op0 op e, In op (expr_unops e) -> In op (expr_unops (KUnop op0 e)).
Proof. intros. cbn [expr_unops]. right. exact H. Qed.
Lemma in_expr_binops_pad : forall sz op e, In op (expr_binops e) -> In op (expr_binops (KPad sz e)).
Proof. intros. cbn [expr_binops]. exact H. Qed.
Lemma in_expr_binops_sext : forall sz op e, In op (expr_binops e) -> In op (expr_binops (KSext sz e)).
Proof. intros. cbn [expr_binops]. exact H. Qed.
Lemma in_expr_unops_pad : forall sz op e, In op (expr_unops e) -> In op (expr_unops (KPad sz e)).
Proof. intros. cbn [expr_unops]. exact H. Qed.
Lemma in_expr_unops_sext : forall sz op e, In op (expr_unops e) -> In op (expr_unops (KSext sz e)).
Proof. intros. cbn [expr_unops]. exact H. Qed.

Lemma in_expr_mems_binop_l : forall op m l r, In m (expr_mems l) -> In m (expr_mems (KBinop op l r)).
Proof. intros. cbn [expr_mems]. apply in_app_iff. left. exact H. Qed.
Lemma in_expr_mems_binop_r : forall op m l r, In m (expr_mems r) -> In m (expr_mems (KBinop op l r)).
Proof. intros. cbn [expr_mems]. apply in_app_iff. right. exact H. Qed.
Lemma in_expr_mems_cat_l : forall sz2 m l r, In m (expr_mems l) -> In m (expr_mems (KCat sz2 l r)).
Proof. intros. cbn [expr_mems]. apply in_app_iff. left. exact H. Qed.
Lemma in_expr_mems_cat_r : forall sz2 m l r, In m (expr_mems r) -> In m (expr_mems (KCat sz2 l r)).
Proof. intros. cbn [expr_mems]. apply in_app_iff. right. exact H. Qed.
Lemma in_expr_mems_pad : forall sz m e, In m (expr_mems e) -> In m (expr_mems (KPad sz e)).
Proof. intros. cbn [expr_mems]. exact H. Qed.
Lemma in_expr_mems_sext : forall sz m e, In m (expr_mems e) -> In m (expr_mems (KSext sz e)).
Proof. intros. cbn [expr_mems]. exact H. Qed.
Lemma in_expr_mems_unop : forall op m e, In m (expr_mems e) -> In m (expr_mems (KUnop op e)).
Proof. intros. cbn [expr_mems]. exact H. Qed.
Lemma in_expr_mems_memread : forall mem m addr, In m (expr_mems addr) -> In m (expr_mems (KMemRead mem addr)).
Proof. intros. cbn [expr_mems]. right. exact H. Qed.

Lemma closed_port_mem_read_eq : forall f width regs cells wires base raddr,
  base <> "" ->
  cell_prim base cells = Some "std_mem_d1" ->
  wire_lookup (base ++ ".addr0") wires = Some raddr ->
  closed_port_mem (S f) width regs cells wires (base ++ ".read_data") =
  closed_rhs_mem f width regs cells wires raddr.
Proof.
  intros f width regs cells wires base raddr Hne Hprim Hw.
  cbn [closed_port_mem].
  assert (Hin : is_input_port (base ++ ".read_data") = false).
  { unfold is_input_port. rewrite has_dot_app. cbn [has_dot]. rewrite orb_true_r. reflexivity. }
  rewrite Hin. rewrite (strip_suffix_read_data base Hne). cbn. rewrite Hprim. cbn. rewrite Hw. reflexivity.
Qed.
(* ===================================================================== *)
(* lower_expr_correct_mem: the memory-aware mirror of GeneralProof.v      *)
(* `lower_expr_correct`.  Threads the declaration list `mems` (lowering)  *)
(* and the memory state `mst` (evaluation).                               *)
(* ===================================================================== *)

