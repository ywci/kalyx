(*! Kalyx | Foundational lemmas toward the general forall-d semantic equivalence.

    These are the base facts the compositional proof needs: the cell-name counter
    is injective, and cell/wire lookup distributes over list append. *)
From Coq Require Import Strings.String Lists.List PeanoNat NArith Lia Ascii Bool.
From Kalyx Require Import KalyxCalyxAst KalyxSource KalyxCore KalyxSemantics.
Open Scope string_scope.

(* The per-occurrence suffix is injective, so distinct counters give distinct
   cell names (`add`, `addx`, `addxx`, …). *)
Lemma nat_suffix_inj : forall n m, nat_suffix n = nat_suffix m -> n = m.
Proof.
  induction n as [|n IHn]; destruct m as [|m]; simpl; intros H; try discriminate.
  - reflexivity.
  - inversion H. f_equal. apply IHn. exact H1.
Qed.

(* Lookup finds the first match, so appending on the right only matters when the
   prefix misses. *)
Lemma cell_prim_app : forall name cells1 cells2,
  cell_prim name (cells1 ++ cells2) =
  match cell_prim name cells1 with
  | Some p => Some p
  | None => cell_prim name cells2
  end.
Proof.
  intros name cells1 cells2. induction cells1 as [|[n p w | n p ws] rest IH]; simpl.
  - reflexivity.
  - destruct (String.eqb name n); simpl; [reflexivity | exact IH].
  - exact IH.
Qed.

Lemma wire_lookup_app : forall port wires1 wires2,
  wire_lookup port (wires1 ++ wires2) =
  match wire_lookup port wires1 with
  | Some r => Some r
  | None => wire_lookup port wires2
  end.
Proof.
  intros port wires1 wires2. induction wires1 as [|[lhs rhs] rest IH]; simpl.
  - reflexivity.
  - destruct (String.eqb lhs port); simpl; [reflexivity | exact IH].
Qed.


Fixpoint closed_rhs (fuel width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (rhs : calyx_rhs) : Prop :=
  match fuel with
  | 0 => False
  | S f => match rhs with
           | calyx_Sig s => closed_port f width regs cells wires s
           | calyx_Const _ _ => True
           end
  end
with closed_port (fuel width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (port : string) : Prop :=
  match fuel with
  | 0 => False
  | S f =>
      let base := strip_out port in
      match cell_prim base cells with
      | Some prim =>
          if String.eqb prim "std_reg" then True
          else if String.eqb prim "std_mult_pipe" then True
          else if String.eqb prim "std_add" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_sub" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_and" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_or" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_xor" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_eq" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_lsh" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_rsh" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_lt" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_le" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_gt" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_ge" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_neq" then closed_port f width regs cells wires (base ++ ".left") /\ closed_port f width regs cells wires (base ++ ".right")
          else if String.eqb prim "std_not" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => closed_rhs f width regs cells wires r
            | None => False
            end
          else if String.eqb prim "std_wire" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => closed_rhs f width regs cells wires r
            | None => False
            end
          else True
      | None =>
          match wire_lookup port wires with
          | Some r => closed_rhs f width regs cells wires r
          | None =>
              match wire_lookup (base ++ ".in") wires with
              | Some r => closed_rhs f width regs cells wires r
              | None => False
              end
          end
      end
  end.

(* Freshness: every name the resolution MISSES on in cells/wires also misses in
   cells2/wires2 (so appending never changes a lookup result). *)
Fixpoint fresh_rhs (fuel width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (cells2 : list calyx_cell) (wires2 : list calyx_connection) (rhs : calyx_rhs) : Prop :=
  match fuel with
  | 0 => True
  | S f => match rhs with
           | calyx_Sig s => fresh_port f width regs cells wires cells2 wires2 s
           | calyx_Const _ _ => True
           end
  end
with fresh_port (fuel width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (cells2 : list calyx_cell) (wires2 : list calyx_connection) (port : string) : Prop :=
  match fuel with
  | 0 => True
  | S f =>
      let base := strip_out port in
      match cell_prim base cells with
      | Some prim =>
          if String.eqb prim "std_reg" then True
          else if String.eqb prim "std_mult_pipe" then True
          else if String.eqb prim "std_add" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_sub" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_and" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_or" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_xor" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_eq" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_lsh" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_rsh" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_lt" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_le" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_gt" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_ge" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_neq" then fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")
          else if String.eqb prim "std_not" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => fresh_rhs f width regs cells wires cells2 wires2 r
            | None => wire_lookup (base ++ ".in") wires2 = None
            end
          else if String.eqb prim "std_wire" then
            match wire_lookup (base ++ ".in") wires with
            | Some r => fresh_rhs f width regs cells wires cells2 wires2 r
            | None => wire_lookup (base ++ ".in") wires2 = None
            end
          else True
      | None =>
          cell_prim base cells2 = None /\
          match wire_lookup port wires with
          | Some r => fresh_rhs f width regs cells wires cells2 wires2 r
          | None => wire_lookup port wires2 = None /\
                    match wire_lookup (base ++ ".in") wires with
                    | Some r => fresh_rhs f width regs cells wires cells2 wires2 r
                    | None => wire_lookup (base ++ ".in") wires2 = None
                    end
          end
      end
  end.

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
      simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * rewrite cell_prim_app, Hcp. simpl.
        destruct (String.eqb prim "std_reg") eqn:E1; [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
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
  - destruct (dot_free n) eqn:E; simpl in H; [| discriminate]. apply IH. exact H.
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
      simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * (* Some prim *)
        rewrite cell_prim_app, Hcp. simpl.
        destruct (String.eqb prim "std_reg") eqn:E1; [exact I |].
        destruct (String.eqb prim "std_mult_pipe"); [exact I |].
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
  | KUnop _ e => expr_vars e
  | _ => nil
  end.

Fixpoint expr_dot_free (e : k_expr) : bool :=
  match e with
  | KConst _ => true
  | KVar v => dot_free v
  | KRead _ => true
  | KBinop _ l r => expr_dot_free l && expr_dot_free r
  | KUnop _ e => expr_dot_free e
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

Lemma dot_free_inv : forall n, dot_free ("inv" ++ nat_suffix n) = true.
Proof.
  intros n. rewrite dot_free_app, dot_free_nat_suffix. simpl. reflexivity.
Qed.

Lemma expr_cells_dot_free : forall width n e,
  expr_dot_free e = true ->
  cells_dot_free (lower_cells_at width n e) = true.
Proof.
  intros w nn e0. revert nn. revert w.
  induction e0 as [v0 | v | r0 | op l IHl r IHr | op e IHe | what]; intros w nn Hh; simpl in *.
  - reflexivity.
  - rewrite andb_true_r. exact Hh.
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
  - simpl in Hh. unfold lower_cells_at. cbn [lower_expr].
    destruct (lower_expr w (S nn) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [snd]. rewrite !cells_dot_free_app.
    specialize (IHe w (S nn) Hh). unfold lower_cells_at in IHe. rewrite Ee in IHe. cbn [snd] in IHe.
    rewrite IHe.
    unfold cells_dot_free. simpl. rewrite dot_free_nat_suffix. simpl. reflexivity.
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
  wire_lookup (v ++ ".in") (lower_conns_at width n e) = None.
Proof.
  intros v w nn e0 Hnf.
  revert w nn.
  induction e0 as [v0 | vv | r0 | op l IHl r IHr | op e IHe | what]; intros w nn; simpl in *.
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
    destruct (lower_expr w (S nn) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd].
    rewrite (wire_lookup_app (v ++ ".in")).
    specialize (IHe w (S nn)). unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    rewrite IHe. cbn [wire_lookup].
    rewrite (String_eqb_neq (("inv" ++ nat_suffix nn) ++ ".in") (v ++ ".in"))
      by (intro H; apply (Hnf nn); apply append_inj_l in H; symmetry in H; exact H).
    reflexivity.
  - reflexivity.
Qed.


Fixpoint expr_regs (e : k_expr) : list string :=
  match e with
  | KRead r => cons r nil
  | KBinop _ l r => List.app (expr_regs l) (expr_regs r)
  | KUnop _ e => expr_regs e
  | _ => nil
  end.

(* Combined free names of an expression: source variables (KVar) and registers
   (KRead).  These are exactly the names that a source-level `.out` port can
   carry, so freshness of `expr_names e` is what makes the `.out` disjunct of
   `a1_rhs_port` non-vacuous. *)
Fixpoint expr_names (e : k_expr) : list string :=
  match e with
  | KVar v => cons v nil
  | KRead r => cons r nil
  | KBinop _ l r => List.app (expr_names l) (expr_names r)
  | KUnop _ e => expr_names e
  | _ => nil
  end.

Lemma expr_names_binop_l : forall op l r v, In v (expr_names l) -> In v (expr_names (KBinop op l r)).
Proof. intros op l r v H. simpl. apply in_or_app. left. exact H. Qed.
Lemma expr_names_binop_r : forall op l r v, In v (expr_names r) -> In v (expr_names (KBinop op l r)).
Proof. intros op l r v H. simpl. apply in_or_app. right. exact H. Qed.
Lemma expr_vars_binop_l : forall op l r v, In v (expr_vars l) -> In v (expr_vars (KBinop op l r)).
Proof. intros op l r v H. simpl. apply in_or_app. left. exact H. Qed.
Lemma expr_vars_binop_r : forall op l r v, In v (expr_vars r) -> In v (expr_vars (KBinop op l r)).
Proof. intros op l r v H. simpl. apply in_or_app. right. exact H. Qed.
Lemma expr_regs_binop_l : forall op l r v, In v (expr_regs l) -> In v (expr_regs (KBinop op l r)).
Proof. intros op l r v H. simpl. apply in_or_app. left. exact H. Qed.
Lemma expr_regs_binop_r : forall op l r v, In v (expr_regs r) -> In v (expr_regs (KBinop op l r)).
Proof. intros op l r v H. simpl. apply in_or_app. right. exact H. Qed.

(* All names an action can introduce as source-level `.in`/`.out` ports: free
   variables, registers, and assign left-hand sides.  Freshness of `action_names a`
   is the scoped replacement for the old (vacuous) global hypotheses. *)
Fixpoint action_names (a : k_action) : list string :=
  match a with
  | KWrite _ e => expr_names e
  | KAssign lhs e => cons lhs (expr_names e)
  | KSeq a1 a2 => List.app (action_names a1) (action_names a2)
  | KIf c tb fb => List.app (expr_names c) (List.app (action_names tb) (action_names fb))
  | KSkip => nil
  | KUnsupported _ => nil
  end.

Lemma action_names_seq_l : forall a1 a2 v, In v (action_names a1) -> In v (action_names (KSeq a1 a2)).
Proof. intros a1 a2 v H. simpl. apply in_or_app. left. exact H. Qed.
Lemma action_names_seq_r : forall a1 a2 v, In v (action_names a2) -> In v (action_names (KSeq a1 a2)).
Proof. intros a1 a2 v H. simpl. apply in_or_app. right. exact H. Qed.
Lemma action_names_if_c : forall c tb fb v, In v (expr_names c) -> In v (action_names (KIf c tb fb)).
Proof. intros c tb fb v H. simpl. apply in_or_app. left. exact H. Qed.
Lemma action_names_if_t : forall c tb fb v, In v (action_names tb) -> In v (action_names (KIf c tb fb)).
Proof. intros c tb fb v H. simpl. apply in_or_app. right. apply in_or_app. left. exact H. Qed.
Lemma action_names_if_f : forall c tb fb v, In v (action_names fb) -> In v (action_names (KIf c tb fb)).
Proof. intros c tb fb v H. simpl. apply in_or_app. right. apply in_or_app. right. exact H. Qed.

(* Names an action actually READS (KVar + KRead), excluding assigned left-hand
   sides.  This is the SSA read set: `Hdisj` is scoped over `read_names a`, so
   `lhs <> v` only needs to hold for names the action reads (which is satisfiable
   for any well-formed design, unlike scoping over all of `action_names`). *)
Fixpoint read_names (a : k_action) : list string :=
  match a with
  | KWrite _ e => expr_names e
  | KAssign _ e => expr_names e
  | KSeq a1 a2 => List.app (read_names a1) (read_names a2)
  | KIf c tb fb => List.app (expr_names c) (List.app (read_names tb) (read_names fb))
  | KSkip => nil
  | KUnsupported _ => nil
  end.

Lemma read_names_seq_l : forall a1 a2 v, In v (read_names a1) -> In v (read_names (KSeq a1 a2)).
Proof. intros a1 a2 v H. simpl. apply in_or_app. left. exact H. Qed.
Lemma read_names_seq_r : forall a1 a2 v, In v (read_names a2) -> In v (read_names (KSeq a1 a2)).
Proof. intros a1 a2 v H. simpl. apply in_or_app. right. exact H. Qed.
Lemma read_names_if_c : forall c tb fb v, In v (expr_names c) -> In v (read_names (KIf c tb fb)).
Proof. intros c tb fb v H. simpl. apply in_or_app. left. exact H. Qed.
Lemma read_names_if_t : forall c tb fb v, In v (read_names tb) -> In v (read_names (KIf c tb fb)).
Proof. intros c tb fb v H. simpl. apply in_or_app. right. apply in_or_app. left. exact H. Qed.
Lemma read_names_if_f : forall c tb fb v, In v (read_names fb) -> In v (read_names (KIf c tb fb)).
Proof. intros c tb fb v H. simpl. apply in_or_app. right. apply in_or_app. right. exact H. Qed.

Lemma read_names_KIf_Skip_mono : forall c tb fb v, In v (read_names (KIf c tb KSkip)) -> In v (read_names (KIf c tb fb)).
Proof.
  intros c tb fb v H. cbn [read_names] in *. rewrite app_nil_r in H. apply in_app_iff in H. destruct H as [H | H].
  - apply in_app_iff. left. exact H.
  - apply in_app_iff. right. apply in_app_iff. left. exact H.
Qed.

Lemma read_names_in_action_names : forall a v, In v (read_names a) -> In v (action_names a).
Proof.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros v H; cbn [read_names action_names] in *.
  - exact H.
  - right. exact H.
  - apply in_app_iff in H. destruct H as [H | H]; [apply in_app_iff; left; apply (IHa1 v H) | apply in_app_iff; right; apply (IHa2 v H)].
  - apply in_app_iff in H. destruct H as [H | H]; [apply in_app_iff; left; exact H | apply in_app_iff in H; destruct H as [H | H]; [apply in_app_iff; right; apply in_app_iff; left; apply (IHtb v H) | apply in_app_iff; right; apply in_app_iff; right; apply (IHfb v H)]].
  - contradiction.
  - contradiction.
Qed.

Lemma expr_vars_in_expr_names : forall e v, In v (expr_vars e) -> In v (expr_names e).
Proof.
  induction e as [c | v0 | r | op l IHl r IHr | op e IHe | what]; simpl; intros v H.
  - contradiction.
  - exact H.
  - contradiction.
  - apply in_app_iff. apply in_app_iff in H. destruct H as [H | H]; [left; apply (IHl v H) | right; apply (IHr v H)].
  - apply (IHe v H).
  - contradiction.
Qed.

Lemma expr_regs_in_expr_names : forall e v, In v (expr_regs e) -> In v (expr_names e).
Proof.
  induction e as [c | v0 | r | op l IHl r IHr | op e IHe | what]; simpl; intros v H.
  - contradiction.
  - contradiction.
  - exact H.
  - apply in_app_iff. apply in_app_iff in H. destruct H as [H | H]; [left; apply (IHl v H) | right; apply (IHr v H)].
  - apply (IHe v H).
  - contradiction.
Qed.

(* Source-level VARIABLES only (KVar + assign left-hand sides), excluding the
   KRead registers.  This is the satisfiable scope for `Hwire`: exactly these
   names carry a `std_wire` action cell. *)
Fixpoint action_vars (a : k_action) : list string :=
  match a with
  | KWrite _ e => expr_vars e
  | KAssign lhs e => cons lhs (expr_vars e)
  | KSeq a1 a2 => List.app (action_vars a1) (action_vars a2)
  | KIf c tb fb => List.app (expr_vars c) (List.app (action_vars tb) (action_vars fb))
  | KSkip => nil
  | KUnsupported _ => nil
  end.

(* Registers (KRead) actually read by an action. *)
Fixpoint action_regs (a : k_action) : list string :=
  match a with
  | KWrite _ e => expr_regs e
  | KAssign _ e => expr_regs e
  | KSeq a1 a2 => List.app (action_regs a1) (action_regs a2)
  | KIf c tb fb => List.app (expr_regs c) (List.app (action_regs tb) (action_regs fb))
  | KSkip => nil
  | KUnsupported _ => nil
  end.

Lemma action_vars_seq_l : forall a1 a2 v, In v (action_vars a1) -> In v (action_vars (KSeq a1 a2)).
Proof. intros a1 a2 v H. cbn [action_vars]. apply in_app_iff. left. exact H. Qed.
Lemma action_vars_seq_r : forall a1 a2 v, In v (action_vars a2) -> In v (action_vars (KSeq a1 a2)).
Proof. intros a1 a2 v H. cbn [action_vars]. apply in_app_iff. right. exact H. Qed.
Lemma action_vars_if_c : forall c tb fb v, In v (expr_vars c) -> In v (action_vars (KIf c tb fb)).
Proof. intros c tb fb v H. cbn [action_vars]. apply in_app_iff. left. exact H. Qed.
Lemma action_vars_if_t : forall c tb fb v, In v (action_vars tb) -> In v (action_vars (KIf c tb fb)).
Proof. intros c tb fb v H. cbn [action_vars]. apply in_app_iff. right. apply in_app_iff. left. exact H. Qed.
Lemma action_vars_if_f : forall c tb fb v, In v (action_vars fb) -> In v (action_vars (KIf c tb fb)).
Proof. intros c tb fb v H. cbn [action_vars]. apply in_app_iff. right. apply in_app_iff. right. exact H. Qed.

Lemma action_regs_seq_l : forall a1 a2 v, In v (action_regs a1) -> In v (action_regs (KSeq a1 a2)).
Proof. intros a1 a2 v H. cbn [action_regs]. apply in_app_iff. left. exact H. Qed.
Lemma action_regs_seq_r : forall a1 a2 v, In v (action_regs a2) -> In v (action_regs (KSeq a1 a2)).
Proof. intros a1 a2 v H. cbn [action_regs]. apply in_app_iff. right. exact H. Qed.
Lemma action_regs_if_c : forall c tb fb v, In v (expr_regs c) -> In v (action_regs (KIf c tb fb)).
Proof. intros c tb fb v H. cbn [action_regs]. apply in_app_iff. left. exact H. Qed.
Lemma action_regs_if_t : forall c tb fb v, In v (action_regs tb) -> In v (action_regs (KIf c tb fb)).
Proof. intros c tb fb v H. cbn [action_regs]. apply in_app_iff. right. apply in_app_iff. left. exact H. Qed.
Lemma action_regs_if_f : forall c tb fb v, In v (action_regs fb) -> In v (action_regs (KIf c tb fb)).
Proof. intros c tb fb v H. cbn [action_regs]. apply in_app_iff. right. apply in_app_iff. right. exact H. Qed.

Lemma action_vars_in_action_names : forall a v, In v (action_vars a) -> In v (action_names a).
Proof.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros v H; cbn [action_vars action_names] in *.
  - apply (expr_vars_in_expr_names e v H).
  - destruct H as [H | H]; [left; exact H | right; apply (expr_vars_in_expr_names e v H)].
  - apply in_app_iff in H. destruct H as [H | H]; [apply in_app_iff; left; apply (IHa1 v H) | apply in_app_iff; right; apply (IHa2 v H)].
  - apply in_app_iff in H. destruct H as [H | H]; [apply in_app_iff; left; apply (expr_vars_in_expr_names c v H) | apply in_app_iff; right; apply in_app_iff in H; destruct H as [H | H]; [apply in_app_iff; left; apply (IHtb v H) | apply in_app_iff; right; apply (IHfb v H)]].
  - contradiction.
  - contradiction.
Qed.

Lemma action_regs_in_action_names : forall a v, In v (action_regs a) -> In v (action_names a).
Proof.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros v H; cbn [action_regs action_names] in *.
  - apply (expr_regs_in_expr_names e v H).
  - right. apply (expr_regs_in_expr_names e v H).
  - apply in_app_iff in H. destruct H as [H | H]; [apply in_app_iff; left; apply (IHa1 v H) | apply in_app_iff; right; apply (IHa2 v H)].
  - apply in_app_iff in H. destruct H as [H | H]; [apply in_app_iff; left; apply (expr_regs_in_expr_names c v H) | apply in_app_iff; right; apply in_app_iff in H; destruct H as [H | H]; [apply in_app_iff; left; apply (IHtb v H) | apply in_app_iff; right; apply (IHfb v H)]].
  - contradiction.
  - contradiction.
Qed.

Lemma action_regs_in_read_names : forall a v, In v (action_regs a) -> In v (read_names a).
Proof.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros v H; cbn [action_regs read_names] in *.
  - apply (expr_regs_in_expr_names e v H).
  - apply (expr_regs_in_expr_names e v H).
  - apply in_app_iff in H. destruct H as [H | H]; [apply in_app_iff; left; apply (IHa1 v H) | apply in_app_iff; right; apply (IHa2 v H)].
  - apply in_app_iff in H. destruct H as [H | H]; [apply in_app_iff; left; apply (expr_regs_in_expr_names c v H) | apply in_app_iff; right; apply in_app_iff in H; destruct H as [H | H]; [apply in_app_iff; left; apply (IHtb v H) | apply in_app_iff; right; apply (IHfb v H)]].
  - contradiction.
  - contradiction.
Qed.

(* Freshness over the empty name list is trivially true; useful when lowering a
   constant expression (which has no free names). *)
Lemma not_binop_name_nil : forall v, In v nil -> not_binop_name v.
Proof. intros v H. destruct H. Qed.
Lemma not_unop_name_nil : forall v, In v nil -> not_unop_name v.
Proof. intros v H. destruct H. Qed.

Lemma cell_prim_not_in : forall v width reg_list, ~ In v reg_list -> cell_prim v (reg_cells width reg_list) = None.
Proof.
  induction reg_list as [|x rest IH]; intros H; simpl.
  - reflexivity.
  - destruct (String.eqb v x) eqn:E.
    + apply String.eqb_eq in E. subst. exfalso. apply H. left. reflexivity.
    + apply IH. intro Hin. apply H. right. exact Hin.
Qed.

Lemma strip_out_app : forall s, strip_out (s ++ ".out") = s.
Proof.
  intros s. unfold strip_out. rewrite length_app. simpl. rewrite Nat.add_sub. rewrite substring_prefix. reflexivity.
Qed.

Lemma kvar_cell_prim : forall v width reg_list,
  ~ In v reg_list ->
  cell_prim v (reg_cells width reg_list ++ cons (calyx_Cell v "std_wire" width) nil) = Some "std_wire".
Proof.
  intros v width reg_list H.
  rewrite cell_prim_app, (cell_prim_not_in v width reg_list H). simpl.
  rewrite string_eqb_refl. reflexivity.
Qed.


Lemma nat_suffix_neq : forall n m, n <> m -> nat_suffix n <> nat_suffix m.
Proof.
  intros n m H H'. apply H. apply nat_suffix_inj. exact H'.
Qed.

Lemma append_inj_r : forall s1 s2 s3, s1 ++ s2 = s1 ++ s3 -> s2 = s3.
Proof.
  intros s1 s2 s3 H.
  assert (String.length s2 = String.length s3) as Hlen.
  { apply (f_equal String.length) in H. rewrite !length_app in H. lia. }
  apply (f_equal (fun x => String.substring (String.length s1) (String.length s2) x)) in H.
  rewrite (append_substring s1 s2) in H. rewrite Hlen in H. rewrite (append_substring s1 s3) in H. exact H.
Qed.

Lemma binop_cell_neq : forall op n m, n <> m -> binop_name op ++ nat_suffix n <> binop_name op ++ nat_suffix m.
Proof.
  intros op n m H H'. apply (nat_suffix_neq n m H). exact (append_inj_r (binop_name op) (nat_suffix n) (nat_suffix m) H').
Qed.

Lemma lower_expr_counter_ge : forall width n e, n <= fst (lower_expr width n e).
Proof.
  intros w nn e0. revert nn. revert w.
  induction e0 as [v0 | vv | r0 | op l IHl r IHr | op e IHe | what]; intros w nn; simpl.
  - lia.
  - lia.
  - lia.
  - destruct (lower_expr w (S nn) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    specialize (IHl w (S nn)). rewrite El in IHl.
    specialize (IHr w n1). rewrite Er in IHr.
    simpl in IHl, IHr. cbn [fst snd]. lia.
  - destruct (lower_expr w (S nn) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    specialize (IHe w (S nn)). rewrite Ee in IHe. simpl in IHe. cbn [fst snd]. lia.
  - lia.
Qed.


Lemma string_app_nil_r : forall s, s ++ "" = s.
Proof. induction s as [|c s' IH]; simpl; [reflexivity | f_equal; exact IH]. Qed.

Lemma string_app_assoc : forall s1 s2 s3, (s1 ++ s2) ++ s3 = s1 ++ (s2 ++ s3).
Proof.
  induction s1 as [|c s1' IH]; intros s2 s3; simpl.
  - reflexivity.
  - f_equal. exact (IH s2 s3).
Qed.

Fixpoint rev_str (s : string) : string :=
  match s with
  | EmptyString => EmptyString
  | String c s' => rev_str s' ++ String c EmptyString
  end.

Fixpoint leading_x_count (s : string) : nat :=
  match s with
  | EmptyString => 0
  | String c s' => if Ascii.eqb c "x"%char then S (leading_x_count s') else 0
  end.

Lemma rev_str_app : forall s1 s2, rev_str (s1 ++ s2) = rev_str s2 ++ rev_str s1.
Proof.
  induction s1 as [|c s1' IH]; intros s2; simpl.
  - rewrite string_app_nil_r. reflexivity.
  - rewrite IH. rewrite string_app_assoc. reflexivity.
Qed.

Lemma nat_suffix_x_comm : forall n, nat_suffix n ++ "x" = "x" ++ nat_suffix n.
Proof.
  induction n; simpl.
  - reflexivity.
  - f_equal. exact IHn.
Qed.

Lemma rev_nat_suffix : forall n, rev_str (nat_suffix n) = nat_suffix n.
Proof.
  induction n; simpl.
  - reflexivity.
  - rewrite IHn. apply nat_suffix_x_comm.
Qed.

Lemma leading_x_nat_suffix : forall n s, leading_x_count s = 0 -> leading_x_count (nat_suffix n ++ s) = n.
Proof.
  induction n as [|n' IH]; intros s Hs; simpl.
  - exact Hs.
  - rewrite (IH s Hs). reflexivity.
Qed.

(* binop_name op does not end with 'x', so rev (binop_name op) does not start with 'x' *)
Lemma leading_x_rev_binop : forall op, leading_x_count (rev_str (binop_name op)) = 0.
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
  reflexivity.
Qed.

Lemma binop_name_neq : forall op op' n m, n <> m -> binop_name op ++ nat_suffix n <> binop_name op' ++ nat_suffix m.
Proof.
  intros op op' n m H H'.
  apply H.
  assert (leading_x_count (rev_str (binop_name op ++ nat_suffix n)) = leading_x_count (rev_str (binop_name op' ++ nat_suffix m))) as Hc.
  { f_equal. f_equal. exact H'. }
  rewrite !rev_str_app in Hc.
  rewrite !rev_nat_suffix in Hc.
  rewrite (leading_x_nat_suffix n (rev_str (binop_name op)) (leading_x_rev_binop op)) in Hc.
  rewrite (leading_x_nat_suffix m (rev_str (binop_name op')) (leading_x_rev_binop op')) in Hc.
  exact Hc.
Qed.


Lemma substring_0_0 : forall s, String.substring 0 0 s = "".
Proof. destruct s; reflexivity. Qed.

Lemma substring_head_app : forall s t, s <> "" -> String.substring 0 1 (s ++ t) = String.substring 0 1 s.
Proof.
  intros s t Hs. destruct s as [|c s']; [exfalso; apply Hs; reflexivity |].
  simpl. f_equal. rewrite !substring_0_0. reflexivity.
Qed.

Lemma binop_head_neq_i : forall op, String.substring 0 1 (binop_name op) <> "i".
Proof.
  intro op. unfold binop_name.
  destruct (String.eqb op "sub"); simpl; [discriminate |].
  destruct (String.eqb op "and"); simpl; [discriminate |].
  destruct (String.eqb op "or"); simpl; [discriminate |].
  destruct (String.eqb op "xor"); simpl; [discriminate |].
  destruct (String.eqb op "eq"); simpl; [discriminate |].
  destruct (String.eqb op "lsl"); simpl; [discriminate |].
  destruct (String.eqb op "lsr"); simpl; [discriminate |].
  destruct (String.eqb op "lt"); simpl; [discriminate |].
  destruct (String.eqb op "le"); simpl; [discriminate |].
  destruct (String.eqb op "gt"); simpl; [discriminate |].
  destruct (String.eqb op "ge"); simpl; [discriminate |].
  destruct (String.eqb op "neq"); simpl; [discriminate |].
  discriminate.
Qed.

Lemma binop_nonempty : forall op, binop_name op <> "".
Proof.
  intro op. unfold binop_name.
  destruct (String.eqb op "sub"); [discriminate |].
  destruct (String.eqb op "and"); [discriminate |].
  destruct (String.eqb op "or"); [discriminate |].
  destruct (String.eqb op "xor"); [discriminate |].
  destruct (String.eqb op "eq"); [discriminate |].
  destruct (String.eqb op "lsl"); [discriminate |].
  destruct (String.eqb op "lsr"); [discriminate |].
  destruct (String.eqb op "lt"); [discriminate |].
  destruct (String.eqb op "le"); [discriminate |].
  destruct (String.eqb op "gt"); [discriminate |].
  destruct (String.eqb op "ge"); [discriminate |].
  destruct (String.eqb op "neq"); [discriminate |].
  discriminate.
Qed.

Lemma binop_unop_neq : forall op n m, binop_name op ++ nat_suffix n <> "inv" ++ nat_suffix m.
Proof.
  intros op n m H.
  assert (String.substring 0 1 (binop_name op ++ nat_suffix n) = String.substring 0 1 ("inv" ++ nat_suffix m)) as Hc.
  { f_equal. exact H. }
  rewrite (substring_head_app (binop_name op) (nat_suffix n) (binop_nonempty op)) in Hc.
  simpl in Hc.
  apply (binop_head_neq_i op). exact Hc.
Qed.

Lemma unop_cell_neq : forall n m, n <> m -> "inv" ++ nat_suffix n <> "inv" ++ nat_suffix m.
Proof.
  intros n m H H'. apply (nat_suffix_neq n m H). exact (append_inj_r "inv" (nat_suffix n) (nat_suffix m) H').
Qed.

Lemma cell_prim_none : forall name cells, (forall n p w, In (calyx_Cell n p w) cells -> name <> n) -> cell_prim name cells = None.
Proof.
  induction cells as [|[n p w | n p ws] rest IH]; intros H; simpl.
  - reflexivity.
  - destruct (String.eqb name n) eqn:E.
    + apply String.eqb_eq in E. subst. exfalso. apply (H n p w). left. reflexivity. reflexivity.
    + apply IH. intros n' p' w' Hin. apply (H n' p' w'). right. exact Hin.
  - apply IH. intros n' p' w' Hin. apply (H n' p' w'). right. exact Hin.
Qed.


Lemma lower_cells_name_neq : forall (name : string) (width base : nat) (e : k_expr),
  (forall op' m, base <= m -> name <> binop_name op' ++ nat_suffix m) ->
  (forall m, name <> "inv" ++ nat_suffix m) ->
  (forall what, name <> "__UNSUPPORTED__" ++ what) ->
  (forall v, In v (expr_vars e) -> name <> v) ->
  forall n' p w, In (calyx_Cell n' p w) (lower_cells_at width base e) -> name <> n'.
Proof.
  intros name w base e0 Hbinop Hinv Hunsup Hv0.
  revert Hv0 base w Hbinop.
  induction e0 as [v0 | vv | r0 | op l IHl r IHr | op e IHe | what].
  - intros Hvar base w Hbinop. simpl in *. intros n' p ww Hin. inversion Hin.
  - intros Hvar base w Hbinop. simpl in *. intros n' p ww Hin. simpl in Hin. destruct Hin as [H | []].
    inversion H. subst n'. apply (Hvar vv). left. reflexivity.
  - intros Hvar base w Hbinop. simpl in *. intros n' p ww Hin. inversion Hin.
  - intros Hvar base w Hbinop. simpl in *.
    intros n' p ww Hin.
    unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr w (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hl | Hr].
      * specialize (IHl (fun v Hv => Hvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))) (S base) w
          (fun op' m Hm => Hbinop op' m (Nat.le_trans base (S base) m (Nat.le_succ_diag_r base) Hm))).
        unfold lower_cells_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
        exact (IHl n' p ww Hl).
      * assert (base <= n1) as Hbase_n1.
        { specialize (lower_expr_counter_ge w (S base) l). rewrite El. cbn [fst snd]. lia. }
        specialize (IHr (fun v Hv => Hvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))) n1 w
          (fun op' m Hm => Hbinop op' m (Nat.le_trans base n1 m Hbase_n1 Hm))).
        unfold lower_cells_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
        exact (IHr n' p ww Hr).
    + simpl in Hin. destruct Hin as [H | []]. inversion H. subst n'. apply (Hbinop op base). lia.
  - intros Hvar base w Hbinop. simpl in *.
    intros n' p ww Hin.
    unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr w (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + specialize (IHe (fun v Hv => Hvar v Hv) (S base) w
        (fun op' m Hm => Hbinop op' m (Nat.le_trans base (S base) m (Nat.le_succ_diag_r base) Hm))).
      unfold lower_cells_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
      exact (IHe n' p ww Hin).
    + simpl in Hin. destruct Hin as [H | []]. inversion H. subst n'. apply (Hinv base).
  - intros Hvar base w Hbinop. simpl in *. intros n' p ww Hin. simpl in Hin. destruct Hin as [H | []].
    inversion H. subst n'. apply (Hunsup what).
Qed.


Lemma reg_cells_in : forall r p w width reg_list, In (calyx_Cell r p w) (reg_cells width reg_list) -> In r reg_list /\ p = "std_reg" /\ w = width.
Proof.
  induction reg_list as [|x rest IH]; intros H; simpl in *.
  - inversion H.
  - destruct H as [H | H].
    + inversion H; subst; auto.
    + apply IH in H. destruct H as [Hr [Hp Hw]]; auto.
Qed.

Lemma binop_cell_fresh : forall (op : string) (n width : nat) (reg_list : list string) (cells : list calyx_cell),
  (forall r, In r reg_list -> binop_name op ++ nat_suffix n <> r) ->
  (forall n' p w, In (calyx_Cell n' p w) cells -> binop_name op ++ nat_suffix n <> n') ->
  cell_prim (binop_name op ++ nat_suffix n) (reg_cells width reg_list ++ cells) = None.
Proof.
  intros op n width reg_list cells Hreg Hcells.
  apply cell_prim_none. intros n' p w Hin.
  apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
  - apply reg_cells_in in Hin. destruct Hin as [Hr _]. apply (Hreg n' Hr).
  - apply (Hcells n' p w Hin).
Qed.

Lemma binop_cell_prim : forall (op : string) (n width : nat) (reg_list : list string) (cells : list calyx_cell),
  (forall r, In r reg_list -> binop_name op ++ nat_suffix n <> r) ->
  (forall n' p w, In (calyx_Cell n' p w) cells -> binop_name op ++ nat_suffix n <> n') ->
  cell_prim (binop_name op ++ nat_suffix n) (reg_cells width reg_list ++ cells ++ cons (calyx_Cell (binop_name op ++ nat_suffix n) (binop_prim op) width) nil) = Some (binop_prim op).
Proof.
  intros op n width reg_list cells Hreg Hcells.
  rewrite app_assoc. rewrite cell_prim_app, (binop_cell_fresh op n width reg_list cells Hreg Hcells). simpl. rewrite string_eqb_refl. reflexivity.
Qed.


Lemma binop_head_neq_us : forall op, String.substring 0 1 (binop_name op) <> "_".
Proof.
  intro op. unfold binop_name.
  destruct (String.eqb op "sub"); simpl; [discriminate |].
  destruct (String.eqb op "and"); simpl; [discriminate |].
  destruct (String.eqb op "or"); simpl; [discriminate |].
  destruct (String.eqb op "xor"); simpl; [discriminate |].
  destruct (String.eqb op "eq"); simpl; [discriminate |].
  destruct (String.eqb op "lsl"); simpl; [discriminate |].
  destruct (String.eqb op "lsr"); simpl; [discriminate |].
  destruct (String.eqb op "lt"); simpl; [discriminate |].
  destruct (String.eqb op "le"); simpl; [discriminate |].
  destruct (String.eqb op "gt"); simpl; [discriminate |].
  destruct (String.eqb op "ge"); simpl; [discriminate |].
  destruct (String.eqb op "neq"); simpl; [discriminate |].
  discriminate.
Qed.

Lemma binop_unsup_neq : forall op n what, binop_name op ++ nat_suffix n <> "__UNSUPPORTED__" ++ what.
Proof.
  intros op n what H.
  assert (String.substring 0 1 (binop_name op ++ nat_suffix n) = String.substring 0 1 ("__UNSUPPORTED__" ++ what)) as Hc.
  { f_equal. exact H. }
  rewrite (substring_head_app (binop_name op) (nat_suffix n) (binop_nonempty op)) in Hc.
  simpl in Hc. apply (binop_head_neq_us op). exact Hc.
Qed.


Lemma substring_left : forall s, String.substring (String.length s) 5 (s ++ ".left") = ".left".
Proof. intros s. exact (append_substring s ".left"). Qed.

Lemma substring_right : forall s, String.substring (String.length s) 6 (s ++ ".right") = ".right".
Proof. intros s. exact (append_substring s ".right"). Qed.

Lemma substring_right_tail_ight : forall t, String.substring (String.length t + 1) 5 (t ++ ".right") = "right".
Proof. intros t. rewrite (substring_app t ".right" 1 5) by (simpl; lia). simpl. reflexivity. Qed.

Lemma substring_left_tail_eft : forall s, String.substring (String.length s + 2) 3 (s ++ ".left") = "eft".
Proof. intros s. rewrite (substring_app s ".left" 2 3) by (simpl; lia). simpl. reflexivity. Qed.

Lemma substring_right_tail_ght : forall s, String.substring (String.length s + 3) 3 (s ++ ".right") = "ght".
Proof. intros s. rewrite (substring_app s ".right" 3 3) by (simpl; lia). simpl. reflexivity. Qed.

Lemma dot_left_neq_dot_right : forall s t, s ++ ".left" <> t ++ ".right".
Proof.
  intros s t H.
  assert (String.length s = String.length t + 1) as Hs.
  { apply (f_equal String.length) in H. rewrite !length_app in H. simpl in H. lia. }
  apply (f_equal (fun x => String.substring (String.length s) 5 x)) in H.
  rewrite substring_left in H. rewrite Hs in H. rewrite substring_right_tail_ight in H. discriminate.
Qed.

Lemma dot_left_neq_dot_in : forall s t, s ++ ".left" <> t ++ ".in".
Proof.
  intros s t H.
  assert (String.length t = String.length s + 2) as Hs.
  { apply (f_equal String.length) in H. rewrite !length_app in H. simpl in H. lia. }
  apply (f_equal (fun x => String.substring (String.length t) 3 x)) in H.
  rewrite substring_in in H. rewrite Hs in H. rewrite substring_left_tail_eft in H. discriminate.
Qed.

Lemma dot_right_neq_dot_left : forall s t, s ++ ".right" <> t ++ ".left".
Proof.
  intros s t H.
  assert (String.length t = String.length s + 1) as Hs.
  { apply (f_equal String.length) in H. rewrite !length_app in H. simpl in H. lia. }
  apply (f_equal (fun x => String.substring (String.length t) 5 x)) in H.
  rewrite substring_left in H. rewrite Hs in H. rewrite substring_right_tail_ight in H. discriminate.
Qed.

Lemma dot_right_neq_dot_in : forall s t, s ++ ".right" <> t ++ ".in".
Proof.
  intros s t H.
  assert (String.length t = String.length s + 3) as Hs.
  { apply (f_equal String.length) in H. rewrite !length_app in H. simpl in H. lia. }
  apply (f_equal (fun x => String.substring (String.length t) 3 x)) in H.
  rewrite substring_in in H. rewrite Hs in H. rewrite substring_right_tail_ght in H. discriminate.
Qed.


Lemma append_left_neq : forall s1 s2, s1 <> s2 -> s1 ++ ".left" <> s2 ++ ".left".
Proof.
  intros s1 s2 H H'. apply H. apply (append_inj_l s1 s2 ".left"). exact H'.
Qed.

Lemma append_right_neq : forall s1 s2, s1 <> s2 -> s1 ++ ".right" <> s2 ++ ".right".
Proof.
  intros s1 s2 H H'. apply H. apply (append_inj_l s1 s2 ".right"). exact H'.
Qed.

Lemma lower_conns_dot_left_fresh : forall name width base e,
  (forall op' m, base <= m -> name <> binop_name op' ++ nat_suffix m) ->
  wire_lookup (name ++ ".left") (lower_conns_at width base e) = None.
Proof.
  intros name w base e0 Hname. generalize dependent base. generalize dependent w.
  induction e0 as [v0 | vv | r0 | op l IHl r IHr | op e IHe | what]; intros w base Hname; simpl in *.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd].
    rewrite (wire_lookup_app (name ++ ".left")), (wire_lookup_app (name ++ ".left")).
    specialize (IHl w (S base) (fun op' m Hm => Hname op' m (Nat.le_trans base (S base) m (Nat.le_succ_diag_r base) Hm))).
    unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
    assert (base <= n1) as Hbase_n1.
    { specialize (lower_expr_counter_ge w (S base) l). rewrite El. cbn [fst snd]. lia. }
    specialize (IHr w n1 (fun op' m Hm => Hname op' m (Nat.le_trans base n1 m Hbase_n1 Hm))).
    unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
    rewrite IHl. simpl. rewrite IHr. simpl.
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".left") (name ++ ".left"))
      by (intro H; apply (append_left_neq name (binop_name op ++ nat_suffix base) (Hname op base (Nat.le_refl base))); symmetry; exact H).
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".right") (name ++ ".left"))
      by (intro H; apply (dot_left_neq_dot_right name (binop_name op ++ nat_suffix base)); symmetry; exact H).
    reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd].
    rewrite (wire_lookup_app (name ++ ".left")).
    specialize (IHe w (S base) (fun op' m Hm => Hname op' m (Nat.le_trans base (S base) m (Nat.le_succ_diag_r base) Hm))).
    unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    rewrite IHe. cbn [wire_lookup].
    rewrite (String_eqb_neq (("inv" ++ nat_suffix base) ++ ".in") (name ++ ".left"))
      by (intro H; apply (dot_left_neq_dot_in name ("inv" ++ nat_suffix base)); symmetry; exact H).
    reflexivity.
  - reflexivity.
Qed.

Lemma lower_conns_dot_right_fresh : forall name width base e,
  (forall op' m, base <= m -> name <> binop_name op' ++ nat_suffix m) ->
  wire_lookup (name ++ ".right") (lower_conns_at width base e) = None.
Proof.
  intros name w base e0 Hname. generalize dependent base. generalize dependent w.
  induction e0 as [v0 | vv | r0 | op l IHl r IHr | op e IHe | what]; intros w base Hname; simpl in *.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd].
    rewrite (wire_lookup_app (name ++ ".right")), (wire_lookup_app (name ++ ".right")).
    specialize (IHl w (S base) (fun op' m Hm => Hname op' m (Nat.le_trans base (S base) m (Nat.le_succ_diag_r base) Hm))).
    unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
    assert (base <= n1) as Hbase_n1.
    { specialize (lower_expr_counter_ge w (S base) l). rewrite El. cbn [fst snd]. lia. }
    specialize (IHr w n1 (fun op' m Hm => Hname op' m (Nat.le_trans base n1 m Hbase_n1 Hm))).
    unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
    rewrite IHl. simpl. rewrite IHr. simpl.
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".left") (name ++ ".right"))
      by (intro H; apply (dot_right_neq_dot_left name (binop_name op ++ nat_suffix base)); symmetry; exact H).
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".right") (name ++ ".right"))
      by (intro H; apply (append_right_neq name (binop_name op ++ nat_suffix base) (Hname op base (Nat.le_refl base))); symmetry; exact H).
    reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd].
    rewrite (wire_lookup_app (name ++ ".right")).
    specialize (IHe w (S base) (fun op' m Hm => Hname op' m (Nat.le_trans base (S base) m (Nat.le_succ_diag_r base) Hm))).
    unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    rewrite IHe. cbn [wire_lookup].
    rewrite (String_eqb_neq (("inv" ++ nat_suffix base) ++ ".in") (name ++ ".right"))
      by (intro H; apply (dot_right_neq_dot_in name ("inv" ++ nat_suffix base)); symmetry; exact H).
    reflexivity.
  - reflexivity.
Qed.


Lemma fresh_port_binop : forall op f width regs cells wires cells2 wires2 base,
  cell_prim base cells = Some (binop_prim op) ->
  fresh_port (S f) width regs cells wires cells2 wires2 (base ++ ".out") =
  (fresh_port f width regs cells wires cells2 wires2 (base ++ ".left") /\ fresh_port f width regs cells wires cells2 wires2 (base ++ ".right")).
Proof.
  intros op f width regs cells wires cells2 wires2 base Hcp.
  cbn [fresh_port]. rewrite strip_out_app.
  replace (cell_prim base cells) with (Some (binop_prim op)) by (rewrite Hcp; reflexivity).
  simpl.
  unfold binop_prim.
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
  reflexivity.
Qed.

Lemma S_n_le_m_neq : forall n m, S n <= m -> n <> m.
Proof. intros n m H. lia. Qed.

Lemma S_n_le_n1_le_m_neq : forall n m n1, S n <= n1 -> n1 <= m -> n <> m.
Proof. intros n m n1 H1 H2. lia. Qed.

Lemma reg_cells_dot_free : forall width reg_list, cells_dot_free (reg_cells width reg_list) = forallb dot_free reg_list.
Proof.
  intros width reg_list. induction reg_list as [|r rest IH]; simpl.
  - reflexivity.
  - unfold cells_dot_free in *. simpl. rewrite IH. reflexivity.
Qed.


Lemma strip_out_left : forall s, strip_out (s ++ ".left") = s ++ ".".
Proof.
  intros s. unfold strip_out.
  replace (String.length (s ++ ".left") - 4) with (String.length s + 1) by (rewrite length_app; simpl; lia).
  induction s as [|c s' IH]; simpl.
  - reflexivity.
  - f_equal. exact IH.
Qed.

Lemma strip_out_right : forall s, strip_out (s ++ ".right") = s ++ ".r".
Proof.
  intros s. unfold strip_out.
  replace (String.length (s ++ ".right") - 4) with (String.length s + 2) by (rewrite length_app; simpl; lia).
  induction s as [|c s' IH]; simpl.
  - reflexivity.
  - f_equal. exact IH.
Qed.

Lemma cell_prim_dot_any : forall s cells, dot_free s = false -> cells_dot_free cells = true -> cell_prim s cells = None.
Proof.
  intros s cells Hs Hcells. induction cells as [|[n p w | n p ws] rest IH]; simpl in *.
  - reflexivity.
  - destruct (dot_free n) eqn:E; simpl in Hcells; [| discriminate].
    destruct (String.eqb s n) eqn:Eeq.
    + apply String.eqb_eq in Eeq. subst. rewrite E in Hs. discriminate.
    + apply IH. exact Hcells.
  - destruct (dot_free n) eqn:E; simpl in Hcells; [| discriminate]. apply IH. exact Hcells.
Qed.

Lemma dot_free_dot_r : forall s, dot_free (s ++ ".r") = false.
Proof.
  intros s. rewrite (dot_free_app s ".r"). simpl. rewrite andb_false_r. reflexivity.
Qed.


Lemma Some_not_None : forall (A : Type) (x : option A) (p : A), x = Some p -> x <> None.
Proof. intros A x p H H'. rewrite H in H'. discriminate. Qed.

Lemma cell_prim_comm : forall name cellsA cellsB,
  (forall a, cell_prim a cellsA <> None -> cell_prim a cellsB = None) ->
  cell_prim name (cellsA ++ cellsB) = cell_prim name (cellsB ++ cellsA).
Proof.
  intros name cellsA cellsB H.
  rewrite (cell_prim_app name cellsA cellsB), (cell_prim_app name cellsB cellsA).
  destruct (cell_prim name cellsA) as [pa|] eqn:Ea.
  - assert (cell_prim name cellsA <> None) as Hne by (apply (Some_not_None _ _ _ Ea)).
    rewrite (H name Hne). simpl. reflexivity.
  - simpl. destruct (cell_prim name cellsB); reflexivity.
Qed.

Lemma wire_lookup_comm : forall port wiresA wiresB,
  (forall p, wire_lookup p wiresA <> None -> wire_lookup p wiresB = None) ->
  wire_lookup port (wiresA ++ wiresB) = wire_lookup port (wiresB ++ wiresA).
Proof.
  intros port wiresA wiresB H.
  rewrite (wire_lookup_app port wiresA wiresB), (wire_lookup_app port wiresB wiresA).
  destruct (wire_lookup port wiresA) as [ra|] eqn:Ewa.
  - assert (wire_lookup port wiresA <> None) as Hwne by (apply (Some_not_None _ _ _ Ewa)).
    rewrite (H port Hwne). simpl. reflexivity.
  - simpl. destruct (wire_lookup port wiresB); reflexivity.
Qed.

Lemma fresh_rhs_comm : forall fuel,
  (forall width regs cellsA cellsB wiresA wiresB cells2 wires2 rhs,
    (forall a, cell_prim a cellsA <> None -> cell_prim a cellsB = None) ->
    (forall p, wire_lookup p wiresA <> None -> wire_lookup p wiresB = None) ->
    fresh_rhs fuel width regs (cellsA ++ cellsB) (wiresA ++ wiresB) cells2 wires2 rhs ->
    fresh_rhs fuel width regs (cellsB ++ cellsA) (wiresB ++ wiresA) cells2 wires2 rhs) /\
  (forall width regs cellsA cellsB wiresA wiresB cells2 wires2 port,
    (forall a, cell_prim a cellsA <> None -> cell_prim a cellsB = None) ->
    (forall p, wire_lookup p wiresA <> None -> wire_lookup p wiresB = None) ->
    fresh_port fuel width regs (cellsA ++ cellsB) (wiresA ++ wiresB) cells2 wires2 port ->
    fresh_port fuel width regs (cellsB ++ cellsA) (wiresB ++ wiresA) cells2 wires2 port).
Proof.
  induction fuel as [|f [IHr IHp]].
  - split; intros; simpl; exact I.
  - split.
    + intros width regs cellsA cellsB wiresA wiresB cells2 wires2 rhs Hc Hw H.
      destruct rhs as [s | w v]; simpl in *.
      * apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 s Hc Hw H).
      * exact I.
    + intros width regs cellsA cellsB wiresA wiresB cells2 wires2 port Hc Hw H.
      simpl in H. simpl.
      rewrite (cell_prim_comm (strip_out port) cellsA cellsB Hc) in H.
      destruct (cell_prim (strip_out port) (cellsB ++ cellsA)) as [prim|] eqn:E.
      * destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
        destruct (String.eqb prim "std_add"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_sub"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_and"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_or"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_xor"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_eq"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_lsh"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_rsh"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_lt"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_le"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_gt"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_ge"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_neq"); [split; [apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs cellsA cellsB wiresA wiresB cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_not"); [ rewrite (wire_lookup_comm (strip_out port ++ ".in") wiresA wiresB Hw) in H; destruct (wire_lookup (strip_out port ++ ".in") (wiresB ++ wiresA)) as [r|] eqn:Esw; [ apply (IHr width regs cellsA cellsB wiresA wiresB cells2 wires2 r Hc Hw H) | exact H ] |].
        destruct (String.eqb prim "std_wire"); [ rewrite (wire_lookup_comm (strip_out port ++ ".in") wiresA wiresB Hw) in H; destruct (wire_lookup (strip_out port ++ ".in") (wiresB ++ wiresA)) as [r|] eqn:Esw; [ apply (IHr width regs cellsA cellsB wiresA wiresB cells2 wires2 r Hc Hw H) | exact H ] | exact I ].
      * destruct H as [Hcp Hw2]. split; [exact Hcp |].
        rewrite (wire_lookup_comm port wiresA wiresB Hw) in Hw2.
        destruct (wire_lookup port (wiresB ++ wiresA)) as [r|] eqn:Ew.
        -- apply (IHr width regs cellsA cellsB wiresA wiresB cells2 wires2 r Hc Hw Hw2).
        -- destruct Hw2 as [Hw2a Hw2b]. split; [exact Hw2a |].
           rewrite (wire_lookup_comm (strip_out port ++ ".in") wiresA wiresB Hw) in Hw2b.
           destruct (wire_lookup (strip_out port ++ ".in") (wiresB ++ wiresA)) as [r2|] eqn:Ew2.
           ++ apply (IHr width regs cellsA cellsB wiresA wiresB cells2 wires2 r2 Hc Hw Hw2b).
           ++ exact Hw2b.
Qed.


Lemma cell_prim_comm4 : forall name A B C D,
  (forall a, cell_prim a B <> None -> cell_prim a C = None) ->
  cell_prim name (List.app A (List.app B (List.app C D))) = cell_prim name (List.app A (List.app C (List.app B D))).
Proof.
  intros name A B C D H.
  rewrite (cell_prim_app name A (List.app B (List.app C D))), (cell_prim_app name A (List.app C (List.app B D))).
  destruct (cell_prim name A) as [pa|] eqn:Ea; [reflexivity |].
  simpl. rewrite (cell_prim_app name B (List.app C D)), (cell_prim_app name C (List.app B D)).
  destruct (cell_prim name B) as [pb|] eqn:Eb.
  - assert (cell_prim name B <> None) as Hne by (intro H0; rewrite Eb in H0; discriminate).
    rewrite (H name Hne). simpl. rewrite (cell_prim_app name B D), Eb. simpl. reflexivity.
  - simpl. rewrite (cell_prim_app name C D).
    destruct (cell_prim name C) as [pc|] eqn:Ec; [reflexivity |].
    simpl. rewrite (cell_prim_app name B D), Eb. simpl. reflexivity.
Qed.

Lemma wire_lookup_comm4 : forall port A B C D,
  (forall p, wire_lookup p B <> None -> wire_lookup p C = None) ->
  wire_lookup port (List.app A (List.app B (List.app C D))) = wire_lookup port (List.app A (List.app C (List.app B D))).
Proof.
  intros port A B C D H.
  rewrite (wire_lookup_app port A (List.app B (List.app C D))), (wire_lookup_app port A (List.app C (List.app B D))).
  destruct (wire_lookup port A) as [ra|] eqn:Ea; [reflexivity |].
  simpl. rewrite (wire_lookup_app port B (List.app C D)), (wire_lookup_app port C (List.app B D)).
  destruct (wire_lookup port B) as [rb|] eqn:Eb.
  - assert (wire_lookup port B <> None) as Hne by (intro H0; rewrite Eb in H0; discriminate).
    rewrite (H port Hne). simpl. rewrite (wire_lookup_app port B D), Eb. simpl. reflexivity.
  - simpl. rewrite (wire_lookup_app port C D).
    destruct (wire_lookup port C) as [rc|] eqn:Ec; [reflexivity |].
    simpl. rewrite (wire_lookup_app port B D), Eb. simpl. reflexivity.
Qed.

Lemma fresh_rhs_swap_mid : forall fuel,
  (forall width regs A B C D wA wB wC wD cells2 wires2 rhs,
    (forall a, cell_prim a B <> None -> cell_prim a C = None) ->
    (forall p, wire_lookup p wB <> None -> wire_lookup p wC = None) ->
    fresh_rhs fuel width regs (A ++ B ++ C ++ D) (wA ++ wB ++ wC ++ wD) cells2 wires2 rhs ->
    fresh_rhs fuel width regs (A ++ C ++ B ++ D) (wA ++ wC ++ wB ++ wD) cells2 wires2 rhs) /\
  (forall width regs A B C D wA wB wC wD cells2 wires2 port,
    (forall a, cell_prim a B <> None -> cell_prim a C = None) ->
    (forall p, wire_lookup p wB <> None -> wire_lookup p wC = None) ->
    fresh_port fuel width regs (A ++ B ++ C ++ D) (wA ++ wB ++ wC ++ wD) cells2 wires2 port ->
    fresh_port fuel width regs (A ++ C ++ B ++ D) (wA ++ wC ++ wB ++ wD) cells2 wires2 port).
Proof.
  induction fuel as [|f [IHr IHp]].
  - split; intros; simpl; exact I.
  - split.
    + intros width regs A B C D wA wB wC wD cells2 wires2 rhs Hc Hw H.
      destruct rhs as [s | w v]; simpl in *.
      * apply (IHp width regs A B C D wA wB wC wD cells2 wires2 s Hc Hw H).
      * exact I.
    + intros width regs A B C D wA wB wC wD cells2 wires2 port Hc Hw H.
      simpl in H. simpl.
      rewrite (cell_prim_comm4 (strip_out port) A B C D Hc) in H.
      destruct (cell_prim (strip_out port) (A ++ C ++ B ++ D)) as [prim|] eqn:E.
      * destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
        destruct (String.eqb prim "std_add"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_sub"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_and"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_or"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_xor"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_eq"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_lsh"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_rsh"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_lt"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_le"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_gt"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_ge"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_neq"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_not"); [ rewrite (wire_lookup_comm4 (strip_out port ++ ".in") wA wB wC wD Hw) in H; destruct (wire_lookup (strip_out port ++ ".in") (wA ++ wC ++ wB ++ wD)) as [r|] eqn:Esw; [ apply (IHr width regs A B C D wA wB wC wD cells2 wires2 r Hc Hw H) | exact H ] |].
        destruct (String.eqb prim "std_wire"); [ rewrite (wire_lookup_comm4 (strip_out port ++ ".in") wA wB wC wD Hw) in H; destruct (wire_lookup (strip_out port ++ ".in") (wA ++ wC ++ wB ++ wD)) as [r|] eqn:Esw; [ apply (IHr width regs A B C D wA wB wC wD cells2 wires2 r Hc Hw H) | exact H ] | exact I ].
      * destruct H as [Hcp Hw2]. split; [exact Hcp |].
        rewrite (wire_lookup_comm4 port wA wB wC wD Hw) in Hw2.
        destruct (wire_lookup port (wA ++ wC ++ wB ++ wD)) as [r|] eqn:Ew.
        -- apply (IHr width regs A B C D wA wB wC wD cells2 wires2 r Hc Hw Hw2).
        -- destruct Hw2 as [Hw2a Hw2b]. split; [exact Hw2a |].
           rewrite (wire_lookup_comm4 (strip_out port ++ ".in") wA wB wC wD Hw) in Hw2b.
           destruct (wire_lookup (strip_out port ++ ".in") (wA ++ wC ++ wB ++ wD)) as [r2|] eqn:Ew2.
           ++ apply (IHr width regs A B C D wA wB wC wD cells2 wires2 r2 Hc Hw Hw2b).
           ++ exact Hw2b.
Qed.


Definition gen_names_not_vars (e : k_expr) : Prop :=
  (forall op' m v, In v (expr_vars e) -> binop_name op' ++ nat_suffix m <> v) /\
  (forall m v, In v (expr_vars e) -> "inv" ++ nat_suffix m <> v) /\
  (forall what v, In v (expr_vars e) -> "__UNSUPPORTED__" ++ what <> v).

Lemma gen_vars_left : forall op l r, gen_names_not_vars (KBinop op l r) -> gen_names_not_vars l.
Proof.
  intros op l r [Hb [Hi Hu]]. split; [|split].
  - intros op' m v Hv. apply (Hb op' m v). apply in_or_app. left. exact Hv.
  - intros m v Hv. apply (Hi m v). apply in_or_app. left. exact Hv.
  - intros what v Hv. apply (Hu what v). apply in_or_app. left. exact Hv.
Qed.

Lemma gen_vars_right : forall op l r, gen_names_not_vars (KBinop op l r) -> gen_names_not_vars r.
Proof.
  intros op l r [Hb [Hi Hu]]. split; [|split].
  - intros op' m v Hv. apply (Hb op' m v). apply in_or_app. right. exact Hv.
  - intros m v Hv. apply (Hi m v). apply in_or_app. right. exact Hv.
  - intros what v Hv. apply (Hu what v). apply in_or_app. right. exact Hv.
Qed.

Lemma gen_vars_unop : forall op e, gen_names_not_vars (KUnop op e) -> gen_names_not_vars e.
Proof.
  intros op e [Hb [Hi Hu]]. split; [|split].
  - intros op' m v Hv. apply (Hb op' m v). exact Hv.
  - intros m v Hv. apply (Hi m v). exact Hv.
  - intros what v Hv. apply (Hu what v). exact Hv.
Qed.

Lemma binop_name_suffix_inj : forall op op' m m',
  binop_name op ++ nat_suffix m = binop_name op' ++ nat_suffix m' -> m = m'.
Proof.
  intros op op' m m' H.
  destruct (Nat.eq_dec m m') as [Hm | Hmn]; [exact Hm |].
  exfalso. apply (binop_name_neq op op' m m' Hmn). exact H.
Qed.

Lemma lower_cells_binop_lt : forall width base e,
  gen_names_not_vars e ->
  forall op m p w, In (calyx_Cell (binop_name op ++ nat_suffix m) p w) (lower_cells_at width base e) ->
  m < fst (lower_expr width base e).
Proof.
  intros width base e. revert base.
  induction e as [v | vv | r | op0 l IHl r IHr | op0 e IHe | what]; intros base Hgn op m p w Hin; simpl in *.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. simpl in Hin.
    destruct Hin as [Hin | []]. 
    injection Hin as Hname _ _.
    destruct Hgn as [Hb [Hi Hu]].
    exfalso. apply (Hb op m vv (or_introl eq_refl)). symmetry. exact Hname.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hl | Hr].
      * assert (m < fst (lower_expr width (S base) l)) as Hlt1.
        { apply (IHl (S base) (gen_vars_left op0 l r Hgn) op m p w). unfold lower_cells_at. rewrite El. cbn [snd]. exact Hl. }
        rewrite El in Hlt1. cbn [fst] in Hlt1.
        assert (n1 <= n2) as Hle.
        { pose proof (lower_expr_counter_ge width n1 r) as Hcg. rewrite Er in Hcg. cbn [fst] in Hcg. exact Hcg. }
        exact (Nat.lt_le_trans m n1 n2 Hlt1 Hle).
      * assert (m < fst (lower_expr width n1 r)) as Hlt2.
        { apply (IHr n1 (gen_vars_right op0 l r Hgn) op m p w). unfold lower_cells_at. rewrite Er. cbn [snd]. exact Hr. }
        rewrite Er in Hlt2. cbn [fst] in Hlt2. exact Hlt2.
    + simpl in Hin. destruct Hin as [Hin | []]. 
      injection Hin as Heq _ _.
      apply (binop_name_suffix_inj op0 op base m) in Heq. subst m.
      assert (S base <= n1) as Hsb.
      { pose proof (lower_expr_counter_ge width (S base) l) as Hcg. rewrite El in Hcg. cbn [fst] in Hcg. exact Hcg. }
      assert (n1 <= n2) as Hle.
      { pose proof (lower_expr_counter_ge width n1 r) as Hcg. rewrite Er in Hcg. cbn [fst] in Hcg. exact Hcg. }
      exact (Nat.lt_le_trans base (S base) n2 (Nat.lt_succ_diag_r base) (Nat.le_trans (S base) n1 n2 Hsb Hle)).
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + assert (m < fst (lower_expr width (S base) e)) as Hlt.
      { apply (IHe (S base) (gen_vars_unop op0 e Hgn) op m p w). unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin. }
      rewrite Ee in Hlt. cbn [fst] in Hlt. exact Hlt.
    + simpl in Hin. destruct Hin as [Hin | []]. 
      injection Hin as Heq _ _. exfalso. apply (binop_unop_neq op m base). symmetry. exact Heq.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. simpl in Hin.
    destruct Hin as [Hin | []]. 
    injection Hin as Heq _ _.
    exfalso. apply (binop_unsup_neq op m what). symmetry. exact Heq.
Qed.


Lemma cell_prim_not_in_lt : forall width base e a,
  gen_names_not_vars e ->
  (forall op m, a = binop_name op ++ nat_suffix m -> fst (lower_expr width base e) <= m) ->
  (forall m, a <> "inv" ++ nat_suffix m) ->
  (forall what, a <> "__UNSUPPORTED__" ++ what) ->
  (forall v, In v (expr_vars e) -> a <> v) ->
  cell_prim a (lower_cells_at width base e) = None.
Proof.
  intros width base e. revert base.
  induction e as [v | vv | r | op0 l IHl r IHr | op0 e IHe | what]; intros base a Hgn Hb Hi Hu Hvar.
  - unfold lower_cells_at. cbn [lower_expr]. reflexivity.
  - unfold lower_cells_at. cbn [lower_expr]. simpl.
    change ((if String.eqb a vv then Some "std_wire" else None) = None).
    rewrite (String_eqb_neq a vv) by (apply (Hvar vv (or_introl eq_refl))). simpl. reflexivity.
  - unfold lower_cells_at. cbn [lower_expr]. reflexivity.
  - unfold lower_cells_at. cbn [lower_expr].
    destruct (lower_expr width (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd]. cbn [lower_expr] in Hb. rewrite El in Hb. rewrite Er in Hb. cbn [fst snd] in Hb.
    assert (n1 <= n2) as Hle.
    { pose proof (lower_expr_counter_ge width n1 r) as Hcg. rewrite Er in Hcg. cbn [fst] in Hcg. exact Hcg. }
    rewrite (cell_prim_app a (List.app ccl ccr) (cons (calyx_Cell (binop_name op0 ++ nat_suffix base) (binop_prim op0) width) nil)).
    rewrite (cell_prim_app a ccl ccr).
    assert (forall op m, a = binop_name op ++ nat_suffix m -> fst (lower_expr width (S base) l) <= m) as Hb_l.
    { intros op m Heq. rewrite El. cbn [fst]. apply (Nat.le_trans n1 n2 m Hle). exact (Hb op m Heq). }
    specialize (IHl (S base) a (gen_vars_left op0 l r Hgn) Hb_l Hi Hu (fun v0 Hv0 => Hvar v0 (in_or_app (expr_vars l) (expr_vars r) v0 (or_introl Hv0)))) as Hcl.
    unfold lower_cells_at in Hcl. rewrite El in Hcl. cbn [snd] in Hcl.
    rewrite Hcl. simpl.
    assert (forall op m, a = binop_name op ++ nat_suffix m -> fst (lower_expr width n1 r) <= m) as Hb_r.
    { intros op m Heq. rewrite Er. cbn [fst]. exact (Hb op m Heq). }
    specialize (IHr n1 a (gen_vars_right op0 l r Hgn) Hb_r Hi Hu (fun v0 Hv0 => Hvar v0 (in_or_app (expr_vars l) (expr_vars r) v0 (or_intror Hv0)))) as Hcr.
    unfold lower_cells_at in Hcr. rewrite Er in Hcr. cbn [snd] in Hcr.
    rewrite Hcr. simpl.
    destruct (String.eqb a (binop_name op0 ++ nat_suffix base)) eqn:E; [| reflexivity].
    apply String.eqb_eq in E. exfalso.
    assert (n2 <= base) as Hbad by (apply (Hb op0 base); exact E).
    assert (S base <= n1) as Hsb.
    { pose proof (lower_expr_counter_ge width (S base) l) as Hcg. rewrite El in Hcg. cbn [fst] in Hcg. exact Hcg. }
    exfalso. apply (Nat.nle_succ_diag_l base). exact (Nat.le_trans (S base) n2 base (Nat.le_trans (S base) n1 n2 Hsb Hle) Hbad).
  - unfold lower_cells_at. cbn [lower_expr].
    destruct (lower_expr width (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd]. cbn [lower_expr] in Hb. rewrite Ee in Hb. cbn [fst snd] in Hb.
    rewrite (cell_prim_app a ccs (cons (calyx_Cell ("inv" ++ nat_suffix base) "std_not" width) nil)).
    assert (forall op m, a = binop_name op ++ nat_suffix m -> fst (lower_expr width (S base) e) <= m) as Hb_e.
    { intros op m Heq. rewrite Ee. cbn [fst]. exact (Hb op m Heq). }
    specialize (IHe (S base) a (gen_vars_unop op0 e Hgn) Hb_e Hi Hu (fun v0 Hv0 => Hvar v0 Hv0)) as Hcs.
    unfold lower_cells_at in Hcs. rewrite Ee in Hcs. cbn [snd] in Hcs.
    rewrite Hcs. simpl.
    change ((if String.eqb a ("inv" ++ nat_suffix base) then Some "std_not" else None) = None).
    rewrite (String_eqb_neq a ("inv" ++ nat_suffix base)) by (apply (Hi base)). simpl. reflexivity.
  - unfold lower_cells_at. cbn [lower_expr]. simpl.
    change ((if String.eqb a ("__UNSUPPORTED__" ++ what) then Some "std_wire" else None) = None).
    rewrite (String_eqb_neq a ("__UNSUPPORTED__" ++ what)) by (apply (Hu what)). simpl. reflexivity.
Qed.


Lemma lower_cells_binop_ge : forall width base e,
  gen_names_not_vars e ->
  forall op m p w, In (calyx_Cell (binop_name op ++ nat_suffix m) p w) (lower_cells_at width base e) ->
  base <= m.
Proof.
  intros width base e. revert base.
  induction e as [v | vv | r | op0 l IHl r IHr | op0 e IHe | what]; intros base Hgn op m p w Hin; simpl in *.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. simpl in Hin.
    destruct Hin as [Hin | []]. 
    injection Hin as Heq _ _.
    destruct Hgn as [Hb [Hi Hu]].
    exfalso. apply (Hb op m vv (or_introl eq_refl)). symmetry. exact Heq.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hl | Hr].
      * assert (S base <= m) as Hm.
        { apply (IHl (S base) (gen_vars_left op0 l r Hgn) op m p w). unfold lower_cells_at. rewrite El. cbn [snd]. exact Hl. }
        lia.
      * assert (n1 <= m) as Hm.
        { apply (IHr n1 (gen_vars_right op0 l r Hgn) op m p w). unfold lower_cells_at. rewrite Er. cbn [snd]. exact Hr. }
        assert (base <= n1) by (pose proof (lower_expr_counter_ge width (S base) l) as Hcg; rewrite El in Hcg; cbn [fst] in Hcg; lia).
        lia.
    + simpl in Hin. destruct Hin as [Hin | []]. 
      injection Hin as Heq _ _. apply (binop_name_suffix_inj op0 op base m) in Heq. subst m. lia.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + assert (S base <= m) as Hm.
      { apply (IHe (S base) (gen_vars_unop op0 e Hgn) op m p w). unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin. }
      lia.
    + simpl in Hin. destruct Hin as [Hin | []]. 
      injection Hin as Heq _ _. exfalso. apply (binop_unop_neq op m base). symmetry. exact Heq.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. simpl in Hin.
    destruct Hin as [Hin | []]. 
    injection Hin as Heq _ _. exfalso. apply (binop_unsup_neq op m what). symmetry. exact Heq.
Qed.


Lemma lower_cells_char : forall width base e,
  gen_names_not_vars e ->
  forall a p w, In (calyx_Cell a p w) (lower_cells_at width base e) ->
  (exists op m, a = binop_name op ++ nat_suffix m) \/
  (exists m, a = "inv" ++ nat_suffix m) \/
  (exists what, a = "__UNSUPPORTED__" ++ what) \/
  (exists v, a = v /\ In v (expr_vars e)).
Proof.
  intros width base e. revert base.
  induction e as [v | vv | r | op0 l IHl r IHr | op0 e IHe | what]; intros base Hgn a p w Hin; simpl in *.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. simpl in Hin.
    destruct Hin as [Hin | []].
    injection Hin as Ha _ _. subst a. right; right; right. exists vv. split; [reflexivity | left; reflexivity].
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hl | Hr].
      * specialize (IHl (S base) (gen_vars_left op0 l r Hgn) a p w). unfold lower_cells_at in IHl. rewrite El in IHl. cbn [snd] in IHl. specialize (IHl Hl).
        destruct IHl as [H | [H | [H | [v [H1 H2]]]]].
        -- left. exact H.
        -- right; left. exact H.
        -- right; right; left. exact H.
        -- right; right; right. exists v. split; [exact H1 | apply in_or_app; left; exact H2].
      * specialize (IHr n1 (gen_vars_right op0 l r Hgn) a p w). unfold lower_cells_at in IHr. rewrite Er in IHr. cbn [snd] in IHr. specialize (IHr Hr).
        destruct IHr as [H | [H | [H | [v [H1 H2]]]]].
        -- left. exact H.
        -- right; left. exact H.
        -- right; right; left. exact H.
        -- right; right; right. exists v. split; [exact H1 | apply in_or_app; right; exact H2].
    + simpl in Hin. destruct Hin as [Hin | []].
      injection Hin as Ha _ _. subst a. left. exists op0, base. reflexivity.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + specialize (IHe (S base) (gen_vars_unop op0 e Hgn) a p w). unfold lower_cells_at in IHe. rewrite Ee in IHe. cbn [snd] in IHe. specialize (IHe Hin).
      destruct IHe as [H | [H | [H | [v [H1 H2]]]]].
      -- left. exact H.
      -- right; left. exact H.
      -- right; right; left. exact H.
      -- right; right; right. exists v. split; [exact H1 | exact H2].
    + simpl in Hin. destruct Hin as [Hin | []].
      injection Hin as Ha _ _. subst a. right; left. exists base. reflexivity.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. simpl in Hin.
    destruct Hin as [Hin | []].
    injection Hin as Ha _ _. subst a. right; right; left. exists what. reflexivity.
Qed.


Lemma cell_prim_some_in : forall name p cells,
  cell_prim name cells = Some p -> exists w, In (calyx_Cell name p w) cells.
Proof.
  intros name p cells. induction cells as [| c rest IH]; intros H; simpl in H.
  - discriminate.
  - destruct c as [n p' w0 | n p' ws0]. simpl in H.
    + destruct (String.eqb name n) eqn:E.
      * injection H as Hp. apply String.eqb_eq in E. subst n. subst p.
        exists w0. left. reflexivity.
      * destruct (IH H) as [w Hw]. exists w. right. exact Hw.
    + apply IH in H. destruct H as [w Hw]. exists w. right. exact Hw.
Qed.


Lemma cell_prim_comm4w : forall name A B C D,
  (forall a, cell_prim a B <> None -> cell_prim a C = None \/ cell_prim a B = cell_prim a C) ->
  cell_prim name (List.app A (List.app B (List.app C D))) = cell_prim name (List.app A (List.app C (List.app B D))).
Proof.
  intros name A B C D H.
  rewrite (cell_prim_app name A (List.app B (List.app C D))), (cell_prim_app name A (List.app C (List.app B D))).
  destruct (cell_prim name A) as [pa|] eqn:Ea; [reflexivity |].
  simpl. rewrite (cell_prim_app name B (List.app C D)), (cell_prim_app name C (List.app B D)).
  destruct (cell_prim name B) as [pb|] eqn:Eb.
  - assert (cell_prim name B <> None) as Hne by (intro H0; rewrite Eb in H0; discriminate).
    destruct (H name Hne) as [Hc_none | Hc_eq].
    + rewrite Hc_none. simpl. rewrite (cell_prim_app name B D), Eb. simpl. reflexivity.
    + rewrite Eb in Hc_eq.
      destruct (cell_prim name C) as [pc|] eqn:Ec.
      * injection Hc_eq as Hpc. simpl. rewrite Hpc. reflexivity.
      * discriminate Hc_eq.
  - simpl. rewrite (cell_prim_app name C D).
    destruct (cell_prim name C) as [pc|] eqn:Ec; [reflexivity |].
    simpl. rewrite (cell_prim_app name B D), Eb. simpl. reflexivity.
Qed.

Lemma wire_lookup_comm4w : forall port A B C D,
  (forall p, wire_lookup p B <> None -> wire_lookup p C = None \/ wire_lookup p B = wire_lookup p C) ->
  wire_lookup port (List.app A (List.app B (List.app C D))) = wire_lookup port (List.app A (List.app C (List.app B D))).
Proof.
  intros port A B C D H.
  rewrite (wire_lookup_app port A (List.app B (List.app C D))), (wire_lookup_app port A (List.app C (List.app B D))).
  destruct (wire_lookup port A) as [ra|] eqn:Ea; [reflexivity |].
  simpl. rewrite (wire_lookup_app port B (List.app C D)), (wire_lookup_app port C (List.app B D)).
  destruct (wire_lookup port B) as [rb|] eqn:Eb.
  - assert (wire_lookup port B <> None) as Hne by (intro H0; rewrite Eb in H0; discriminate).
    destruct (H port Hne) as [Hc_none | Hc_eq].
    + rewrite Hc_none. simpl. rewrite (wire_lookup_app port B D), Eb. simpl. reflexivity.
    + rewrite Eb in Hc_eq.
      destruct (wire_lookup port C) as [rc|] eqn:Ec.
      * injection Hc_eq as Hrc. simpl. rewrite Hrc. reflexivity.
      * discriminate Hc_eq.
  - simpl. rewrite (wire_lookup_app port C D).
    destruct (wire_lookup port C) as [rc|] eqn:Ec; [reflexivity |].
    simpl. rewrite (wire_lookup_app port B D), Eb. simpl. reflexivity.
Qed.

Lemma fresh_rhs_swap_mid_w : forall fuel,
  (forall width regs A B C D wA wB wC wD cells2 wires2 rhs,
    (forall a, cell_prim a B <> None -> cell_prim a C = None \/ cell_prim a B = cell_prim a C) ->
    (forall p, wire_lookup p wB <> None -> wire_lookup p wC = None \/ wire_lookup p wB = wire_lookup p wC) ->
    fresh_rhs fuel width regs (A ++ B ++ C ++ D) (wA ++ wB ++ wC ++ wD) cells2 wires2 rhs ->
    fresh_rhs fuel width regs (A ++ C ++ B ++ D) (wA ++ wC ++ wB ++ wD) cells2 wires2 rhs) /\
  (forall width regs A B C D wA wB wC wD cells2 wires2 port,
    (forall a, cell_prim a B <> None -> cell_prim a C = None \/ cell_prim a B = cell_prim a C) ->
    (forall p, wire_lookup p wB <> None -> wire_lookup p wC = None \/ wire_lookup p wB = wire_lookup p wC) ->
    fresh_port fuel width regs (A ++ B ++ C ++ D) (wA ++ wB ++ wC ++ wD) cells2 wires2 port ->
    fresh_port fuel width regs (A ++ C ++ B ++ D) (wA ++ wC ++ wB ++ wD) cells2 wires2 port).
Proof.
  induction fuel as [|f [IHr IHp]].
  - split; intros; simpl; exact I.
  - split.
    + intros width regs A B C D wA wB wC wD cells2 wires2 rhs Hc Hw H.
      destruct rhs as [s | w v]; simpl in *.
      * apply (IHp width regs A B C D wA wB wC wD cells2 wires2 s Hc Hw H).
      * exact I.
    + intros width regs A B C D wA wB wC wD cells2 wires2 port Hc Hw H.
      simpl in H. simpl.
      rewrite (cell_prim_comm4w (strip_out port) A B C D Hc) in H.
      destruct (cell_prim (strip_out port) (A ++ C ++ B ++ D)) as [prim|] eqn:E.
      * destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
        destruct (String.eqb prim "std_add"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_sub"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_and"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_or"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_xor"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_eq"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_lsh"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_rsh"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_lt"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_le"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_gt"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_ge"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_neq"); [split; [apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".left") Hc Hw (proj1 H)) | apply (IHp width regs A B C D wA wB wC wD cells2 wires2 (strip_out port ++ ".right") Hc Hw (proj2 H))] |].
        destruct (String.eqb prim "std_not"); [ rewrite (wire_lookup_comm4w (strip_out port ++ ".in") wA wB wC wD Hw) in H; destruct (wire_lookup (strip_out port ++ ".in") (wA ++ wC ++ wB ++ wD)) as [r|] eqn:Esw; [ apply (IHr width regs A B C D wA wB wC wD cells2 wires2 r Hc Hw H) | exact H ] |].
        destruct (String.eqb prim "std_wire"); [ rewrite (wire_lookup_comm4w (strip_out port ++ ".in") wA wB wC wD Hw) in H; destruct (wire_lookup (strip_out port ++ ".in") (wA ++ wC ++ wB ++ wD)) as [r|] eqn:Esw; [ apply (IHr width regs A B C D wA wB wC wD cells2 wires2 r Hc Hw H) | exact H ] | exact I ].
      * destruct H as [Hcp Hw2]. split; [exact Hcp |].
        rewrite (wire_lookup_comm4w port wA wB wC wD Hw) in Hw2.
        destruct (wire_lookup port (wA ++ wC ++ wB ++ wD)) as [r|] eqn:Ew.
        -- apply (IHr width regs A B C D wA wB wC wD cells2 wires2 r Hc Hw Hw2).
        -- destruct Hw2 as [Hw2a Hw2b]. split; [exact Hw2a |].
           rewrite (wire_lookup_comm4w (strip_out port ++ ".in") wA wB wC wD Hw) in Hw2b.
           destruct (wire_lookup (strip_out port ++ ".in") (wA ++ wC ++ wB ++ wD)) as [r2|] eqn:Ew2.
           ++ apply (IHr width regs A B C D wA wB wC wD cells2 wires2 r2 Hc Hw Hw2b).
           ++ exact Hw2b.
Qed.


Lemma lower_cells_prim_char : forall width base e,
  gen_names_not_vars e ->
  forall a p w, In (calyx_Cell a p w) (lower_cells_at width base e) ->
  (exists op m, a = binop_name op ++ nat_suffix m /\ p = binop_prim op) \/
  (exists m, a = "inv" ++ nat_suffix m /\ p = "std_not") \/
  (exists what, a = "__UNSUPPORTED__" ++ what /\ p = "std_wire") \/
  (exists v, a = v /\ In v (expr_vars e) /\ p = "std_wire").
Proof.
  intros width base e. revert base.
  induction e as [v | vv | r | op0 l IHl r IHr | op0 e IHe | what]; intros base Hgn a p w Hin; simpl in *.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. simpl in Hin.
    destruct Hin as [Hin | []]. injection Hin as Ha Hp _. subst a. subst p.
    right; right; right. exists vv. split; [reflexivity | split; [left; reflexivity | reflexivity]].
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hl | Hr].
      * specialize (IHl (S base) (gen_vars_left op0 l r Hgn) a p w). unfold lower_cells_at in IHl. rewrite El in IHl. cbn [snd] in IHl. specialize (IHl Hl).
        destruct IHl as [H | [H | [H | [v0 [H1 [H2 H3]]]]]].
        -- left. exact H.
        -- right; left. exact H.
        -- right; right; left. exact H.
        -- right; right; right. exists v0. split; [exact H1 | split; [apply in_or_app; left; exact H2 | exact H3]].
      * specialize (IHr n1 (gen_vars_right op0 l r Hgn) a p w). unfold lower_cells_at in IHr. rewrite Er in IHr. cbn [snd] in IHr. specialize (IHr Hr).
        destruct IHr as [H | [H | [H | [v0 [H1 [H2 H3]]]]]].
        -- left. exact H.
        -- right; left. exact H.
        -- right; right; left. exact H.
        -- right; right; right. exists v0. split; [exact H1 | split; [apply in_or_app; right; exact H2 | exact H3]].
    + simpl in Hin. destruct Hin as [Hin | []].
      injection Hin as Ha Hp _. subst a. subst p. left. exists op0, base. split; [reflexivity | reflexivity].
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + specialize (IHe (S base) (gen_vars_unop op0 e Hgn) a p w). unfold lower_cells_at in IHe. rewrite Ee in IHe. cbn [snd] in IHe. specialize (IHe Hin).
      destruct IHe as [H | [H | [H | [v0 [H1 [H2 H3]]]]]].
      -- left. exact H.
      -- right; left. exact H.
      -- right; right; left. exact H.
      -- right; right; right. exists v0. split; [exact H1 | split; [exact H2 | exact H3]].
    + simpl in Hin. destruct Hin as [Hin | []].
      injection Hin as Ha Hp _. subst a. subst p. right; left. exists base. split; [reflexivity | reflexivity].
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. simpl in Hin.
    destruct Hin as [Hin | []].
    injection Hin as Ha Hp _. subst a. subst p. right; right; left. exists what. split; [reflexivity | reflexivity].
Qed.


Lemma cell_prim_unop_not_in_lt : forall width base e a,
  gen_names_not_vars e ->
  (forall m, a = "inv" ++ nat_suffix m -> fst (lower_expr width base e) <= m) ->
  (forall op m, a <> binop_name op ++ nat_suffix m) ->
  (forall what, a <> "__UNSUPPORTED__" ++ what) ->
  (forall v, In v (expr_vars e) -> a <> v) ->
  cell_prim a (lower_cells_at width base e) = None.
Proof.
  intros width base e. revert base.
  induction e as [v | vv | r | op0 l IHl r IHr | op0 e IHe | what]; intros base a Hgn Hu Hb Hsu Hvar.
  - unfold lower_cells_at. cbn [lower_expr]. reflexivity.
  - unfold lower_cells_at. cbn [lower_expr]. simpl.
    change ((if String.eqb a vv then Some "std_wire" else None) = None).
    rewrite (String_eqb_neq a vv) by (apply (Hvar vv (or_introl eq_refl))). simpl. reflexivity.
  - unfold lower_cells_at. cbn [lower_expr]. reflexivity.
  - unfold lower_cells_at. cbn [lower_expr].
    destruct (lower_expr width (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd]. cbn [lower_expr] in Hu. rewrite El in Hu. rewrite Er in Hu. cbn [fst snd] in Hu.
    assert (n1 <= n2) as Hle.
    { pose proof (lower_expr_counter_ge width n1 r) as Hcg. rewrite Er in Hcg. cbn [fst] in Hcg. exact Hcg. }
    rewrite (cell_prim_app a (List.app ccl ccr) (cons (calyx_Cell (binop_name op0 ++ nat_suffix base) (binop_prim op0) width) nil)).
    rewrite (cell_prim_app a ccl ccr).
    assert (forall m, a = "inv" ++ nat_suffix m -> fst (lower_expr width (S base) l) <= m) as Hu_l.
    { intros m Heq. rewrite El. cbn [fst]. apply (Nat.le_trans n1 n2 m Hle). exact (Hu m Heq). }
    specialize (IHl (S base) a (gen_vars_left op0 l r Hgn) Hu_l Hb Hsu (fun v0 Hv0 => Hvar v0 (in_or_app (expr_vars l) (expr_vars r) v0 (or_introl Hv0)))) as Hcl.
    unfold lower_cells_at in Hcl. rewrite El in Hcl. cbn [snd] in Hcl.
    rewrite Hcl. simpl.
    assert (forall m, a = "inv" ++ nat_suffix m -> fst (lower_expr width n1 r) <= m) as Hu_r.
    { intros m Heq. rewrite Er. cbn [fst]. exact (Hu m Heq). }
    specialize (IHr n1 a (gen_vars_right op0 l r Hgn) Hu_r Hb Hsu (fun v0 Hv0 => Hvar v0 (in_or_app (expr_vars l) (expr_vars r) v0 (or_intror Hv0)))) as Hcr.
    unfold lower_cells_at in Hcr. rewrite Er in Hcr. cbn [snd] in Hcr.
    rewrite Hcr. simpl.
    change ((if String.eqb a (binop_name op0 ++ nat_suffix base) then Some (binop_prim op0) else None) = None).
    rewrite (String_eqb_neq a (binop_name op0 ++ nat_suffix base)) by (apply (Hb op0 base)). simpl. reflexivity.
  - unfold lower_cells_at. cbn [lower_expr].
    destruct (lower_expr width (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd]. cbn [lower_expr] in Hu. rewrite Ee in Hu. cbn [fst snd] in Hu.
    rewrite (cell_prim_app a ccs (cons (calyx_Cell ("inv" ++ nat_suffix base) "std_not" width) nil)).
    assert (forall m, a = "inv" ++ nat_suffix m -> fst (lower_expr width (S base) e) <= m) as Hu_e.
    { intros m Heq. rewrite Ee. cbn [fst]. exact (Hu m Heq). }
    specialize (IHe (S base) a (gen_vars_unop op0 e Hgn) Hu_e Hb Hsu (fun v0 Hv0 => Hvar v0 Hv0)) as Hcs.
    unfold lower_cells_at in Hcs. rewrite Ee in Hcs. cbn [snd] in Hcs.
    rewrite Hcs. simpl.
    change ((if String.eqb a ("inv" ++ nat_suffix base) then Some "std_not" else None) = None).
    rewrite (String_eqb_neq a ("inv" ++ nat_suffix base)) by (intro Heq; pose proof (Hu base Heq) as Hbad; pose proof (lower_expr_counter_ge width (S base) e) as Hcg; rewrite Ee in Hcg; cbn [fst] in Hcg; lia).
    simpl. reflexivity.
  - unfold lower_cells_at. cbn [lower_expr]. simpl.
    change ((if String.eqb a ("__UNSUPPORTED__" ++ what) then Some "std_wire" else None) = None).
    rewrite (String_eqb_neq a ("__UNSUPPORTED__" ++ what)) by (apply (Hsu what)). simpl. reflexivity.
Qed.


Lemma unop_unsup_neq : forall m what, "inv" ++ nat_suffix m <> "__UNSUPPORTED__" ++ what.
Proof.
  intros m what H.
  assert (String.substring 0 1 ("inv" ++ nat_suffix m) = String.substring 0 1 ("__UNSUPPORTED__" ++ what)) as Hc.
  { f_equal. exact H. }
  rewrite (substring_head_app "inv" (nat_suffix m)) in Hc by discriminate.
  rewrite (substring_head_app "__UNSUPPORTED__" what) in Hc by discriminate.
  simpl in Hc. discriminate.
Qed.

Lemma lower_cells_unop_ge : forall width base e,
  gen_names_not_vars e ->
  forall m p w, In (calyx_Cell ("inv" ++ nat_suffix m) p w) (lower_cells_at width base e) ->
  base <= m.
Proof.
  intros width base e. revert base.
  induction e as [v | vv | r | op0 l IHl r IHr | op0 e IHe | what]; intros base Hgn m p w Hin; simpl in *.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. simpl in Hin.
    destruct Hin as [Hin | []]. injection Hin as Heq _ _.
    destruct Hgn as [Hb [Hi Hu]]. exfalso. apply (Hi m vv (or_introl eq_refl)). symmetry. exact Heq.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hl | Hr].
      * assert (S base <= m) as Hm.
        { apply (IHl (S base) (gen_vars_left op0 l r Hgn) m p w). unfold lower_cells_at. rewrite El. cbn [snd]. exact Hl. }
        lia.
      * assert (n1 <= m) as Hm.
        { apply (IHr n1 (gen_vars_right op0 l r Hgn) m p w). unfold lower_cells_at. rewrite Er. cbn [snd]. exact Hr. }
        assert (base <= n1) by (pose proof (lower_expr_counter_ge width (S base) l) as Hcg; rewrite El in Hcg; cbn [fst] in Hcg; lia).
        lia.
    + simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Heq _ _. exfalso. apply (binop_unop_neq op0 base m). exact Heq.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + assert (S base <= m) as Hm.
      { apply (IHe (S base) (gen_vars_unop op0 e Hgn) m p w). unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin. }
      lia.
    + simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Heq _ _.
      apply (nat_suffix_inj base m) in Heq. subst m. lia.
  - unfold lower_cells_at in Hin. cbn [lower_expr] in Hin.
    destruct Hin as [Hin | []]. congruence.
Qed.


Lemma cell_prim_std_wire : forall width base e a p,
  gen_names_not_vars e ->
  cell_prim a (lower_cells_at width base e) = Some p ->
  (exists what, a = "__UNSUPPORTED__" ++ what) \/ (exists v, a = v /\ In v (expr_vars e)) ->
  p = "std_wire".
Proof.
  intros width base e a p Hgn E Hsw.
  destruct (cell_prim_some_in a p (lower_cells_at width base e) E) as [w Hin].
  destruct (lower_cells_prim_char width base e Hgn a p w Hin) as [H | [H | [H | H]]].
  - destruct H as [op [m [Heq _]]]. subst a.
    destruct Hsw as [Hsw | Hsw].
    + destruct Hsw as [what Hsw']. exfalso. apply (binop_unsup_neq op m what). exact Hsw'.
    + destruct Hsw as [v [Hsw' Hv]]. exfalso. apply (proj1 Hgn op m v Hv). exact Hsw'.
  - destruct H as [m [Heq _]]. subst a.
    destruct Hsw as [Hsw | Hsw].
    + destruct Hsw as [what Hsw']. exfalso. apply (unop_unsup_neq m what). exact Hsw'.
    + destruct Hsw as [v [Hsw' Hv]]. exfalso. apply (proj1 (proj2 Hgn) m v Hv). exact Hsw'.
  - destruct H as [what [Heq Hp]]. exact Hp.
  - destruct H as [v [Heq [Hv Hp]]]. exact Hp.
Qed.

Lemma cell_prim_weak_disjoint : forall width n n1 l r a,
  gen_names_not_vars l ->
  gen_names_not_vars r ->
  fst (lower_expr width n l) = n1 ->
  cell_prim a (lower_cells_at width n1 r) <> None ->
  cell_prim a (lower_cells_at width n l) = None \/ cell_prim a (lower_cells_at width n1 r) = cell_prim a (lower_cells_at width n l).
Proof.
  intros width n n1 l r a Hgl Hgr Hlr Hccr.
  destruct (cell_prim a (lower_cells_at width n1 r)) as [pr|] eqn:Ecr; [| contradiction].
  destruct (cell_prim_some_in a pr (lower_cells_at width n1 r) Ecr) as [w_r Hcr_in].
  destruct (lower_cells_prim_char width n1 r Hgr a pr w_r Hcr_in) as [Hr | [Hr | [Hr | Hr]]].
  - destruct Hr as [op [m [Heq Hp]]]. subst a. subst pr.
    left. apply (cell_prim_not_in_lt width n l (binop_name op ++ nat_suffix m) Hgl).
    + intros op' m' Heq'. apply (binop_name_suffix_inj op op' m m') in Heq'. subst m'. rewrite Hlr. exact (lower_cells_binop_ge width n1 r Hgr op m (binop_prim op) w_r Hcr_in).
    + intros m'. apply (binop_unop_neq op m m').
    + intros what. apply (binop_unsup_neq op m what).
    + intros v Hv. apply (proj1 Hgl op m v Hv).
  - destruct Hr as [m [Heq Hp]]. subst a. subst pr.
    left. apply (cell_prim_unop_not_in_lt width n l ("inv" ++ nat_suffix m) Hgl).
    + intros m' Heq'. apply (append_inj_r "inv" (nat_suffix m) (nat_suffix m')) in Heq'. apply (nat_suffix_inj m m') in Heq'. subst m'. rewrite Hlr. exact (lower_cells_unop_ge width n1 r Hgr m "std_not" w_r Hcr_in).
    + intros op m'. intro H. exfalso. apply (binop_unop_neq op m' m). symmetry. exact H.
    + intros what. apply (unop_unsup_neq m what).
    + intros v Hv. apply (proj1 (proj2 Hgl) m v Hv).
  - destruct Hr as [what [Heq Hp]]. subst a. subst pr.
    destruct (cell_prim ("__UNSUPPORTED__" ++ what) (lower_cells_at width n l)) as [pl|] eqn:Ecl.
    + right. f_equal. symmetry. apply (cell_prim_std_wire width n l ("__UNSUPPORTED__" ++ what) pl Hgl Ecl). left. exists what. reflexivity.
    + left. reflexivity.
  - destruct Hr as [v [Heq [Hv Hp]]]. subst a. subst pr.
    destruct (cell_prim v (lower_cells_at width n l)) as [pl|] eqn:Ecl.
    + right. f_equal. symmetry.
      destruct (cell_prim_some_in v pl (lower_cells_at width n l) Ecl) as [w_l Hcl_in].
      destruct (lower_cells_prim_char width n l Hgl v pl w_l Hcl_in) as [Hl | [Hl | [Hl | Hl]]].
      * destruct Hl as [op [m [Heq' _]]]. exfalso. apply (proj1 Hgr op m v Hv). symmetry. exact Heq'.
      * destruct Hl as [m [Heq' _]]. exfalso. apply (proj1 (proj2 Hgr) m v Hv). symmetry. exact Heq'.
      * destruct Hl as [what [Heq' _]]. exfalso. apply (proj2 (proj2 Hgr) what v Hv). symmetry. exact Heq'.
      * destruct Hl as [v' [Heq' [Hv' Hp']]]. exact Hp'.
    + left. reflexivity.
Qed.


Lemma wire_lookup_some_in : forall p r wires, wire_lookup p wires = Some r -> In (calyx_Conn p r) wires.
Proof.
  intros p r wires. induction wires as [| c rest IH]; intros H; simpl in H.
  - discriminate.
  - destruct c as [lhs rhs]. simpl in H.
    destruct (String.eqb lhs p) eqn:E.
    + injection H as Hr. apply String.eqb_eq in E. subst lhs. subst r. left. reflexivity.
    + right. exact (IH H).
Qed.

Lemma lower_conns_port_char : forall width base e,
  gen_names_not_vars e ->
  forall p rh, In (calyx_Conn p rh) (lower_conns_at width base e) ->
  (exists op m, p = (binop_name op ++ nat_suffix m) ++ ".left" \/ p = (binop_name op ++ nat_suffix m) ++ ".right") \/
  (exists m, p = ("inv" ++ nat_suffix m) ++ ".in").
Proof.
  intros width base e. revert base.
  induction e as [v | vv | r0 | op0 l IHl r IHr | op0 e IHe | what]; intros base Hgn p rh Hin; simpl in *.
  - unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_conns_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hl | Hr].
      * specialize (IHl (S base) (gen_vars_left op0 l r Hgn) p rh). unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl. specialize (IHl Hl). exact IHl.
      * specialize (IHr n1 (gen_vars_right op0 l r Hgn) p rh). unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr. specialize (IHr Hr). exact IHr.
    + simpl in Hin. destruct Hin as [Hin | [Hin | []]].
      * injection Hin as Hp Hr'. subst p. left. exists op0, base. left. reflexivity.
      * injection Hin as Hp Hr'. subst p. left. exists op0, base. right. reflexivity.
  - unfold lower_conns_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + specialize (IHe (S base) (gen_vars_unop op0 e Hgn) p rh). unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe. specialize (IHe Hin). exact IHe.
    + simpl in Hin. destruct Hin as [Hin | []].
      injection Hin as Hp Hr'. subst p. right. exists base. reflexivity.
  - unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. contradiction.
Qed.


Lemma lower_conns_dot_left_fresh_lt : forall name width base e,
  (forall op m, name = binop_name op ++ nat_suffix m -> fst (lower_expr width base e) <= m) ->
  wire_lookup (name ++ ".left") (lower_conns_at width base e) = None.
Proof.
  intros name w base e0 Hname. generalize dependent base. generalize dependent w.
  induction e0 as [v0 | vv | r0 | op l IHl r IHr | op e IHe | what]; intros w base Hname; simpl in *.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd]. simpl in Hname.
    assert (n1 <= n2) as Hle.
    { pose proof (lower_expr_counter_ge w n1 r) as Hcg. rewrite Er in Hcg. cbn [fst] in Hcg. exact Hcg. }
    rewrite (wire_lookup_app (name ++ ".left")), (wire_lookup_app (name ++ ".left")).
    assert (forall op m, name = binop_name op ++ nat_suffix m -> fst (lower_expr w (S base) l) <= m) as Hname_l.
    { intros op' m Heq. rewrite El. cbn [fst]. apply (Nat.le_trans n1 n2 m Hle). exact (Hname op' m Heq). }
    specialize (IHl w (S base) Hname_l).
    unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
    assert (forall op m, name = binop_name op ++ nat_suffix m -> fst (lower_expr w n1 r) <= m) as Hname_r.
    { intros op' m Heq. rewrite Er. cbn [fst]. exact (Hname op' m Heq). }
    specialize (IHr w n1 Hname_r).
    unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
    rewrite IHl. simpl. rewrite IHr. simpl.
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".left") (name ++ ".left"))
      by (intro H; apply (append_left_neq name (binop_name op ++ nat_suffix base)); [intro Hn; exfalso; pose proof (Hname op base Hn) as Hbad; assert (S base <= n2) by (pose proof (lower_expr_counter_ge w (S base) l) as Hc1; rewrite El in Hc1; cbn [fst] in Hc1; pose proof (lower_expr_counter_ge w n1 r) as Hc2; rewrite Er in Hc2; cbn [fst] in Hc2; lia); lia | symmetry; exact H]).
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".right") (name ++ ".left"))
      by (intro H; apply (dot_left_neq_dot_right name (binop_name op ++ nat_suffix base)); symmetry; exact H).
    reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd]. simpl in Hname.
    rewrite (wire_lookup_app (name ++ ".left")).
    assert (forall op m, name = binop_name op ++ nat_suffix m -> fst (lower_expr w (S base) e) <= m) as Hname_e.
    { intros op' m Heq. rewrite Ee. cbn [fst]. exact (Hname op' m Heq). }
    specialize (IHe w (S base) Hname_e).
    unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    rewrite IHe. cbn [wire_lookup].
    rewrite (String_eqb_neq (("inv" ++ nat_suffix base) ++ ".in") (name ++ ".left"))
      by (intro H; apply (dot_left_neq_dot_in name ("inv" ++ nat_suffix base)); symmetry; exact H).
    reflexivity.
  - reflexivity.
Qed.


Lemma lower_conns_dot_right_fresh_lt : forall name width base e,
  (forall op m, name = binop_name op ++ nat_suffix m -> fst (lower_expr width base e) <= m) ->
  wire_lookup (name ++ ".right") (lower_conns_at width base e) = None.
Proof.
  intros name w base e0 Hname. generalize dependent base. generalize dependent w.
  induction e0 as [v0 | vv | r0 | op l IHl r IHr | op e IHe | what]; intros w base Hname; simpl in *.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd]. simpl in Hname.
    assert (n1 <= n2) as Hle.
    { pose proof (lower_expr_counter_ge w n1 r) as Hcg. rewrite Er in Hcg. cbn [fst] in Hcg. exact Hcg. }
    rewrite (wire_lookup_app (name ++ ".right")), (wire_lookup_app (name ++ ".right")).
    assert (forall op m, name = binop_name op ++ nat_suffix m -> fst (lower_expr w (S base) l) <= m) as Hname_l.
    { intros op' m Heq. rewrite El. cbn [fst]. apply (Nat.le_trans n1 n2 m Hle). exact (Hname op' m Heq). }
    specialize (IHl w (S base) Hname_l).
    unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
    assert (forall op m, name = binop_name op ++ nat_suffix m -> fst (lower_expr w n1 r) <= m) as Hname_r.
    { intros op' m Heq. rewrite Er. cbn [fst]. exact (Hname op' m Heq). }
    specialize (IHr w n1 Hname_r).
    unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
    rewrite IHl. simpl. rewrite IHr. simpl.
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".left") (name ++ ".right"))
      by (intro H; apply (dot_right_neq_dot_left name (binop_name op ++ nat_suffix base)); symmetry; exact H).
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".right") (name ++ ".right"))
      by (intro H; apply (append_right_neq name (binop_name op ++ nat_suffix base)); [intro Hn; exfalso; pose proof (Hname op base Hn) as Hbad; assert (S base <= n2) by (pose proof (lower_expr_counter_ge w (S base) l) as Hc1; rewrite El in Hc1; cbn [fst] in Hc1; pose proof (lower_expr_counter_ge w n1 r) as Hc2; rewrite Er in Hc2; cbn [fst] in Hc2; lia); lia | symmetry; exact H]).
    reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd]. simpl in Hname.
    rewrite (wire_lookup_app (name ++ ".right")).
    assert (forall op m, name = binop_name op ++ nat_suffix m -> fst (lower_expr w (S base) e) <= m) as Hname_e.
    { intros op' m Heq. rewrite Ee. cbn [fst]. exact (Hname op' m Heq). }
    specialize (IHe w (S base) Hname_e).
    unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    rewrite IHe. cbn [wire_lookup].
    rewrite (String_eqb_neq (("inv" ++ nat_suffix base) ++ ".in") (name ++ ".right"))
      by (intro H; apply (dot_right_neq_dot_in name ("inv" ++ nat_suffix base)); symmetry; exact H).
    reflexivity.
  - reflexivity.
Qed.


Lemma append_in_neq : forall s1 s2, s1 <> s2 -> s1 ++ ".in" <> s2 ++ ".in".
Proof.
  intros s1 s2 H H'. apply H. apply (append_inj_l s1 s2 ".in"). exact H'.
Qed.

Lemma lower_conns_wire_fresh_lt : forall name width base e,
  (forall m, name = "inv" ++ nat_suffix m -> fst (lower_expr width base e) <= m) ->
  wire_lookup (name ++ ".in") (lower_conns_at width base e) = None.
Proof.
  intros name w base e0 Hname. generalize dependent base. generalize dependent w.
  induction e0 as [v0 | vv | r0 | op l IHl r IHr | op e IHe | what]; intros w base Hname; simpl in *.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd]. simpl in Hname.
    assert (n1 <= n2) as Hle.
    { pose proof (lower_expr_counter_ge w n1 r) as Hcg. rewrite Er in Hcg. cbn [fst] in Hcg. exact Hcg. }
    rewrite (wire_lookup_app (name ++ ".in")), (wire_lookup_app (name ++ ".in")).
    assert (forall m, name = "inv" ++ nat_suffix m -> fst (lower_expr w (S base) l) <= m) as Hname_l.
    { intros m Heq. rewrite El. cbn [fst]. apply (Nat.le_trans n1 n2 m Hle). exact (Hname m Heq). }
    specialize (IHl w (S base) Hname_l).
    unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
    assert (forall m, name = "inv" ++ nat_suffix m -> fst (lower_expr w n1 r) <= m) as Hname_r.
    { intros m Heq. rewrite Er. cbn [fst]. exact (Hname m Heq). }
    specialize (IHr w n1 Hname_r).
    unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
    rewrite IHl. simpl. rewrite IHr. simpl.
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".left") (name ++ ".in"))
      by (intro H; apply (dot_in_neq_dot_left name (binop_name op ++ nat_suffix base)); symmetry; exact H).
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".right") (name ++ ".in"))
      by (intro H; apply (dot_in_neq_dot_right name (binop_name op ++ nat_suffix base)); symmetry; exact H).
    reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd]. simpl in Hname.
    rewrite (wire_lookup_app (name ++ ".in")).
    assert (forall m, name = "inv" ++ nat_suffix m -> fst (lower_expr w (S base) e) <= m) as Hname_e.
    { intros m Heq. rewrite Ee. cbn [fst]. exact (Hname m Heq). }
    specialize (IHe w (S base) Hname_e).
    unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    rewrite IHe. cbn [wire_lookup].
    rewrite (String_eqb_neq (("inv" ++ nat_suffix base) ++ ".in") (name ++ ".in"))
      by (intro H; apply (append_in_neq name ("inv" ++ nat_suffix base)); [intro Hn; exfalso; pose proof (Hname base Hn) as Hbad; assert (S base <= n1) by (pose proof (lower_expr_counter_ge w (S base) e) as Hcg; rewrite Ee in Hcg; cbn [fst] in Hcg; lia); lia | symmetry; exact H]).
    reflexivity.
  - reflexivity.
Qed.


Lemma lower_conns_counter_ge : forall width base e,
  gen_names_not_vars e ->
  forall p rh, In (calyx_Conn p rh) (lower_conns_at width base e) ->
  (exists op m, (p = (binop_name op ++ nat_suffix m) ++ ".left" \/ p = (binop_name op ++ nat_suffix m) ++ ".right") /\ base <= m) \/
  (exists m, p = ("inv" ++ nat_suffix m) ++ ".in" /\ base <= m).
Proof.
  intros width base e. revert base.
  induction e as [v | vv | r0 | op0 l IHl r IHr | op0 e IHe | what]; intros base Hgn p rh Hin; simpl in *.
  - unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. contradiction.
  - unfold lower_conns_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hl | Hr].
      * specialize (IHl (S base) (gen_vars_left op0 l r Hgn) p rh). unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl. specialize (IHl Hl).
        destruct IHl as [Hb | Hu].
        -- destruct Hb as [op [m [Hp Hm]]]. left. exists op, m. split; [exact Hp | lia].
        -- destruct Hu as [m [Hp Hm]]. right. exists m. split; [exact Hp | lia].
      * specialize (IHr n1 (gen_vars_right op0 l r Hgn) p rh). unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr. specialize (IHr Hr).
        assert (base <= n1) by (pose proof (lower_expr_counter_ge width (S base) l) as Hcg; rewrite El in Hcg; cbn [fst] in Hcg; lia).
        destruct IHr as [Hb2 | Hu2].
        -- destruct Hb2 as [op [m [Hp Hm]]]. left. exists op, m. split; [exact Hp | lia].
        -- destruct Hu2 as [m [Hp Hm]]. right. exists m. split; [exact Hp | lia].
    + simpl in Hin. destruct Hin as [Hin | [Hin | []]].
      * injection Hin as Hp Hrh. subst p. left. exists op0, base. split; [left; reflexivity | lia].
      * injection Hin as Hp Hrh. subst p. left. exists op0, base. split; [right; reflexivity | lia].
  - unfold lower_conns_at in Hin. cbn [lower_expr] in Hin.
    destruct (lower_expr width (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + specialize (IHe (S base) (gen_vars_unop op0 e Hgn) p rh). unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe. specialize (IHe Hin).
      destruct IHe as [Hb3 | Hu3].
      -- destruct Hb3 as [op [m [Hp Hm]]]. left. exists op, m. split; [exact Hp | lia].
      -- destruct Hu3 as [m [Hp Hm]]. right. exists m. split; [exact Hp | lia].
    + simpl in Hin. destruct Hin as [Hin | []].
      injection Hin as Hp Hrh. subst p. right. exists base. split; [reflexivity | lia].
  - unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. contradiction.
Qed.


Lemma wire_lookup_disjoint : forall width n n1 l r p,
  gen_names_not_vars l ->
  gen_names_not_vars r ->
  fst (lower_expr width n l) = n1 ->
  wire_lookup p (lower_conns_at width n1 r) <> None ->
  wire_lookup p (lower_conns_at width n l) = None.
Proof.
  intros width n n1 l r p Hgl Hgr Hlr Hccr.
  destruct (wire_lookup p (lower_conns_at width n1 r)) as [rh|] eqn:Ecr; [| contradiction].
  pose proof (wire_lookup_some_in p rh (lower_conns_at width n1 r) Ecr) as Hin.
  destruct (lower_conns_counter_ge width n1 r Hgr p rh Hin) as [H | H].
  - destruct H as [op [m [Hp Hm]]]. destruct Hp as [Hp | Hp]; subst p.
    + apply (lower_conns_dot_left_fresh_lt (binop_name op ++ nat_suffix m) width n l).
      intros op' m' Heq. apply (binop_name_suffix_inj op op' m m') in Heq. subst m'. rewrite Hlr. exact Hm.
    + apply (lower_conns_dot_right_fresh_lt (binop_name op ++ nat_suffix m) width n l).
      intros op' m' Heq. apply (binop_name_suffix_inj op op' m m') in Heq. subst m'. rewrite Hlr. exact Hm.
  - destruct H as [m [Hp Hm]]. subst p.
    apply (lower_conns_wire_fresh_lt ("inv" ++ nat_suffix m) width n l).
    intros m' Heq. apply (append_inj_r "inv" (nat_suffix m) (nat_suffix m')) in Heq. apply (nat_suffix_inj m m') in Heq. subst m'. rewrite Hlr. exact Hm.
Qed.


Lemma unop_cell_fresh : forall (n width : nat) (reg_list : list string) (cells : list calyx_cell),
  (forall r, In r reg_list -> "inv" ++ nat_suffix n <> r) ->
  (forall n' p w, In (calyx_Cell n' p w) cells -> "inv" ++ nat_suffix n <> n') ->
  cell_prim ("inv" ++ nat_suffix n) (reg_cells width reg_list ++ cells) = None.
Proof.
  intros n width reg_list cells Hreg Hcells.
  apply cell_prim_none. intros n' p w Hin.
  apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
  - apply reg_cells_in in Hin. destruct Hin as [Hr _]. apply (Hreg n' Hr).
  - apply (Hcells n' p w Hin).
Qed.

Lemma unop_cell_prim : forall (n width : nat) (reg_list : list string) (cells : list calyx_cell),
  (forall r, In r reg_list -> "inv" ++ nat_suffix n <> r) ->
  (forall n' p w, In (calyx_Cell n' p w) cells -> "inv" ++ nat_suffix n <> n') ->
  cell_prim ("inv" ++ nat_suffix n) (reg_cells width reg_list ++ cells ++ cons (calyx_Cell ("inv" ++ nat_suffix n) "std_not" width) nil) = Some "std_not".
Proof.
  intros n width reg_list cells Hreg Hcells.
  rewrite app_assoc. rewrite cell_prim_app, (unop_cell_fresh n width reg_list cells Hreg Hcells). simpl. rewrite string_eqb_refl. reflexivity.
Qed.


Lemma fresh_port_unop : forall f width regs cells wires cells2 wires2 base,
  cell_prim base cells = Some "std_not" ->
  fresh_port (S f) width regs cells wires cells2 wires2 (base ++ ".out") =
  match wire_lookup (base ++ ".in") wires with
  | Some r => fresh_rhs f width regs cells wires cells2 wires2 r
  | None => wire_lookup (base ++ ".in") wires2 = None
  end.
Proof.
  intros f width regs cells wires cells2 wires2 base Hcp.
  cbn [fresh_port]. rewrite strip_out_app.
  replace (cell_prim base cells) with (Some "std_not") by (rewrite Hcp; reflexivity).
  simpl. reflexivity.
Qed.


Lemma cell_prim_None_in : forall name cells, cell_prim name cells = None -> forall n p w, In (calyx_Cell n p w) cells -> name <> n.
Proof.
  intros name cells. induction cells as [| c rest IH]; intros H n p w Hin; simpl in H.
  - destruct Hin.
  - destruct c as [n0 p0 w0 | n0 p0 ws0]. simpl in H.
    + destruct (String.eqb name n0) eqn:E.
      * discriminate H.
      * destruct Hin as [Hin | Hin].
        -- inversion Hin. subst. apply String.eqb_neq. exact E.
        -- apply (IH H n p w Hin).
    + destruct Hin as [Hin | Hin].
      * inversion Hin.
      * apply (IH H n p w Hin).
Qed.



Definition names_not_regs (reg_list : list string) : Prop :=
  (forall op' m, ~ In (binop_name op' ++ nat_suffix m) reg_list) /\
  (forall m, ~ In ("inv" ++ nat_suffix m) reg_list) /\
  (forall what, ~ In ("__UNSUPPORTED__" ++ what) reg_list) /\
  forallb dot_free reg_list = true.

Definition expr_wf (e : k_expr) (reg_list : list string) (wires2 : list calyx_connection) (cells2 : list calyx_cell) : Prop :=
  expr_dot_free e = true /\
  cells_dot_free cells2 = true /\
  (forall v, In v (expr_vars e) -> not_unop_name v) /\
  (forall v, In v (expr_vars e) -> ~ In v reg_list) /\
  (forall v, In v (expr_vars e) -> wire_lookup (v ++ ".in") wires2 = None) /\
  (forall r, In r (expr_regs e) -> In r reg_list).

Lemma lower_expr_fresh : forall (e : k_expr) (fuel width n : nat) (regs : string -> nat) (reg_list : list string)
    (cells2 : list calyx_cell) (wires2 : list calyx_connection),
  names_not_regs reg_list ->
  gen_names_not_vars e ->
  expr_wf e reg_list wires2 cells2 ->
  fresh_rhs fuel width regs (reg_cells width reg_list ++ lower_cells_at width n e) (lower_conns_at width n e) cells2 wires2 (lower_rhs_at width n e).
Proof.
  intros e. induction e as [v0 | vv | r0 | op l IHl r IHr | op e IHe | what];
    intros fuel width n regs reg_list cells2 wires2 Hnr Hgn Hwf.
  - destruct fuel; simpl; exact I.
  - destruct fuel as [|f]; [simpl; exact I |].
    destruct f as [|f']; [simpl; exact I |].
    destruct Hwf as [Hdot [Hcd [Hnu [Hnr2 [Hw Hreg]]]]].
    simpl. unfold lower_conns_at, lower_rhs_at, lower_cells_at. cbn [lower_expr]. cbn [fst snd].
    simpl. rewrite strip_out_app.
    rewrite (kvar_cell_prim vv width reg_list (Hnr2 vv (or_introl eq_refl))).
    simpl. exact (Hw vv (or_introl eq_refl)).
  - destruct fuel as [|f]; [simpl; exact I |].
    destruct f as [|f']; [simpl; exact I |].
    destruct Hwf as [Hdot [Hcd [Hnu [Hnr2 [Hw Hreg]]]]].
    simpl. unfold lower_conns_at, lower_rhs_at, lower_cells_at. cbn [lower_expr]. cbn [fst snd].
    simpl. rewrite strip_out_app, app_nil_r.
    rewrite (reg_cell_prim width r0 reg_list (Hreg r0 (or_introl eq_refl))). simpl. exact I.
  - (* KBinop op l r *)
    destruct Hwf as [Hdot [Hcd [Hnu [Hnr2 [Hw Hreg]]]]].
    simpl in Hdot. apply andb_true_iff in Hdot. destruct Hdot as [Hdotl Hdotr].
    unfold lower_conns_at, lower_rhs_at, lower_cells_at. cbn [lower_expr].
    destruct (lower_expr width (S n) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd].
    destruct fuel as [|f]; [simpl; exact I |].
    destruct f as [|f']; [simpl; exact I |].
    assert (S n <= n1) as Hle_n1.
    { specialize (lower_expr_counter_ge width (S n) l). rewrite El in *. cbn [fst snd] in *. lia. }
    assert (cells_dot_free ccl = true) as Hdotl_cells.
    { pose proof (expr_cells_dot_free width (S n) l Hdotl) as H. unfold lower_cells_at in H. rewrite El in H. cbn [snd] in H. exact H. }
    assert (cells_dot_free ccr = true) as Hdotr_cells.
    { pose proof (expr_cells_dot_free width n1 r Hdotr) as H. unfold lower_cells_at in H. rewrite Er in H. cbn [snd] in H. exact H. }
    assert (forall n' p w, In (calyx_Cell n' p w) (ccl ++ ccr) -> binop_name op ++ nat_suffix n <> n') as Hcells.
    { intros n' p w Hin. apply in_app_iff in Hin. destruct Hin as [Hl' | Hr'].
      - specialize (lower_cells_name_neq (binop_name op ++ nat_suffix n) width (S n) l
          (fun op' m Hm => binop_name_neq op op' n m (S_n_le_m_neq n m Hm))
          (fun m => binop_unop_neq op n m)
          (fun what => binop_unsup_neq op n what)
          (fun v Hv => proj1 Hgn op n v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))) as Hc.
        unfold lower_cells_at in Hc. rewrite El in Hc. cbn [snd] in Hc.
        exact (Hc n' p w Hl').
      - specialize (lower_cells_name_neq (binop_name op ++ nat_suffix n) width n1 r
          (fun op' m Hm => binop_name_neq op op' n m (S_n_le_n1_le_m_neq n m n1 Hle_n1 Hm))
          (fun m => binop_unop_neq op n m)
          (fun what => binop_unsup_neq op n what)
          (fun v Hv => proj1 Hgn op n v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))) as Hc.
        unfold lower_cells_at in Hc. rewrite Er in Hc. cbn [snd] in Hc.
        exact (Hc n' p w Hr'). }
    assert (forall r0, In r0 reg_list -> binop_name op ++ nat_suffix n <> r0) as Hregc.
    { intros r0 Hr. intro Heq. apply (proj1 Hnr op n). rewrite Heq. exact Hr. }
    assert (cells_dot_free (reg_cells width reg_list ++ (ccl ++ ccr) ++ (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil)) = true) as Hdots.
    { rewrite !cells_dot_free_app. rewrite (reg_cells_dot_free width reg_list). rewrite (proj2 (proj2 (proj2 Hnr))). simpl.
      rewrite Hdotl_cells, Hdotr_cells. unfold cells_dot_free. simpl. rewrite (binop_cell_dot_free op n). simpl. reflexivity. }
    destruct f' as [|f'']; [ cbn [fresh_rhs]; rewrite (fresh_port_binop op 0 width regs (reg_cells width reg_list ++ (ccl ++ ccr) ++ (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil)) ((cl ++ cr) ++ (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".left") rl) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".right") rr) nil))) cells2 wires2 (binop_name op ++ nat_suffix n)) by (rewrite (binop_cell_prim op n width reg_list (ccl ++ ccr) Hregc Hcells); reflexivity); simpl; tauto | idtac ].
    cbn [fresh_rhs].
    rewrite (fresh_port_binop op (S f'') width regs (reg_cells width reg_list ++ (ccl ++ ccr) ++ (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil)) ((cl ++ cr) ++ (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".left") rl) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".right") rr) nil))) cells2 wires2 (binop_name op ++ nat_suffix n)) by (rewrite (binop_cell_prim op n width reg_list (ccl ++ ccr) Hregc Hcells); reflexivity).
    split.
    + (* c.left *)
      simpl. rewrite strip_out_left.
      rewrite (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".") (reg_cells width reg_list ++ (ccl ++ ccr) ++ (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil)) (dot_free_with_dot (binop_name op ++ nat_suffix n)) Hdots). simpl.
      split.
      * apply (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".") cells2 (dot_free_with_dot (binop_name op ++ nat_suffix n)) Hcd).
      * rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".left") (cl ++ cr) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".left") rl) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".right") rr) nil))).
        rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".left") cl cr).
        specialize (lower_conns_dot_left_fresh (binop_name op ++ nat_suffix n) width (S n) l (fun op' m Hm => binop_name_neq op op' n m (S_n_le_m_neq n m Hm))) as Hfresl.
        unfold lower_conns_at in Hfresl. rewrite El in Hfresl. cbn [fst snd] in Hfresl.
        rewrite Hfresl. simpl.
        specialize (lower_conns_dot_left_fresh (binop_name op ++ nat_suffix n) width n1 r (fun op' m Hm => binop_name_neq op op' n m (S_n_le_n1_le_m_neq n m n1 Hle_n1 Hm))) as Hfresr.
        unfold lower_conns_at in Hfresr. rewrite Er in Hfresr. cbn [fst snd] in Hfresr.
        rewrite Hfresr. simpl. rewrite string_eqb_refl. simpl.
        destruct (fresh_rhs_app f'') as [Fr _].
        rewrite <- (app_assoc ccl ccr (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil)).
        rewrite (app_assoc (reg_cells width reg_list) ccl (List.app ccr (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil))).
        rewrite <- (app_assoc cl cr (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".left") rl) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".right") rr) nil))).
        refine (Fr width regs (List.app (reg_cells width reg_list) ccl) cl rl cells2 wires2 (List.app ccr (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil)) (List.app cr (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".left") rl) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".right") rr) nil))) _ _).
        -- specialize (IHl f'' width (S n) regs reg_list cells2 wires2 Hnr (gen_vars_left op l r Hgn)) as Htmp.
             unfold lower_cells_at, lower_conns_at, lower_rhs_at in Htmp. rewrite El in Htmp. cbn [fst snd] in Htmp.
             apply Htmp.
           split; [|split; [|split; [|split; [|split]]]].
           ++ exact Hdotl. ++ exact Hcd.
           ++ intros v Hv. apply Hnu. apply in_or_app. left. exact Hv.
           ++ intros v Hv. apply Hnr2. apply in_or_app. left. exact Hv.
           ++ intros v Hv. apply Hw. apply in_or_app. left. exact Hv.
           ++ intros rr0 Hr0. apply Hreg. apply in_or_app. left. exact Hr0.
        -- specialize (IHl f'' width (S n) regs reg_list (List.app ccr (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil)) (List.app cr (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".left") rl) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".right") rr) nil))) Hnr (gen_vars_left op l r Hgn)) as Htmp.
             unfold lower_cells_at, lower_conns_at, lower_rhs_at in Htmp. rewrite El in Htmp. cbn [fst snd] in Htmp.
             apply Htmp.
           split; [|split; [|split; [|split; [|split]]]].
           ++ exact Hdotl.
           ++ rewrite cells_dot_free_app, Hdotr_cells. unfold cells_dot_free. simpl. rewrite binop_cell_dot_free. simpl. reflexivity.
           ++ intros v Hv. apply Hnu. apply in_or_app. left. exact Hv.
           ++ intros v Hv. apply Hnr2. apply in_or_app. left. exact Hv.
           ++ intros v Hv.
              rewrite (wire_lookup_app (v ++ ".in")).
              specialize (lower_conns_wire_fresh v width n1 r (Hnu v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))) as Hwl.
              unfold lower_conns_at in Hwl. rewrite Er in Hwl. cbn [fst snd] in Hwl.
              rewrite Hwl. simpl.
              rewrite (String_eqb_neq ((binop_name op ++ nat_suffix n) ++ ".left") (v ++ ".in"))
                by (intro H; apply (dot_in_neq_dot_left v (binop_name op ++ nat_suffix n)); symmetry; exact H).
              rewrite (String_eqb_neq ((binop_name op ++ nat_suffix n) ++ ".right") (v ++ ".in"))
                by (intro H; apply (dot_in_neq_dot_right v (binop_name op ++ nat_suffix n)); symmetry; exact H).
              reflexivity.
           ++ intros rr0 Hr0. apply Hreg. apply in_or_app. left. exact Hr0.
    + (* c.right *)
      simpl. rewrite strip_out_right.
      rewrite (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") (reg_cells width reg_list ++ (ccl ++ ccr) ++ (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil)) (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdots). simpl.
      split.
      * apply (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells2 (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hcd).
      * rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".right") (cl ++ cr) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".left") rl) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".right") rr) nil))).
        rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".right") cl cr).
        specialize (lower_conns_dot_right_fresh (binop_name op ++ nat_suffix n) width (S n) l (fun op' m Hm => binop_name_neq op op' n m (S_n_le_m_neq n m Hm))) as Hfresl.
        unfold lower_conns_at in Hfresl. rewrite El in Hfresl. cbn [fst snd] in Hfresl.
        rewrite Hfresl. simpl.
        specialize (lower_conns_dot_right_fresh (binop_name op ++ nat_suffix n) width n1 r (fun op' m Hm => binop_name_neq op op' n m (S_n_le_n1_le_m_neq n m n1 Hle_n1 Hm))) as Hfresr.
        unfold lower_conns_at in Hfresr. rewrite Er in Hfresr. cbn [fst snd] in Hfresr.
        rewrite Hfresr. simpl.
        rewrite (String_eqb_neq ((binop_name op ++ nat_suffix n) ++ ".left") ((binop_name op ++ nat_suffix n) ++ ".right"))
          by (intro H; apply (dot_left_neq_dot_right (binop_name op ++ nat_suffix n) (binop_name op ++ nat_suffix n)); exact H).
        rewrite string_eqb_refl. simpl.
        destruct (fresh_rhs_swap_mid_w f'') as [Swr _].
        rewrite <- (app_assoc ccl ccr).
        rewrite <- (app_assoc cl cr).
        rewrite <- (app_nil_l (cl ++ cr ++ (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".left") rl) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".right") rr) nil)))).
        refine (Swr width regs (reg_cells width reg_list) ccr ccl (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil) nil cr cl (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".left") rl) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".right") rr) nil)) cells2 wires2 rr _ _ _).
        -- intros a.
           assert (lower_cells_at width n1 r = ccr) as Hccr_eq by (unfold lower_cells_at; rewrite Er; cbn [snd]; reflexivity).
           assert (lower_cells_at width (S n) l = ccl) as Hccl_eq by (unfold lower_cells_at; rewrite El; cbn [snd]; reflexivity).
           rewrite <- Hccr_eq, <- Hccl_eq.
           apply (cell_prim_weak_disjoint width (S n) n1 l r a (gen_vars_left op l r Hgn) (gen_vars_right op l r Hgn)). rewrite El. reflexivity.
        -- intros p H.
           assert (lower_conns_at width n1 r = cr) as Hcr_eq by (unfold lower_conns_at; rewrite Er; cbn [fst snd]; reflexivity).
           assert (lower_conns_at width (S n) l = cl) as Hcl_eq by (unfold lower_conns_at; rewrite El; cbn [fst snd]; reflexivity).
           rewrite <- Hcr_eq in H. rewrite <- Hcl_eq.
           left. apply (wire_lookup_disjoint width (S n) n1 l r p (gen_vars_left op l r Hgn) (gen_vars_right op l r Hgn)). rewrite El. reflexivity. exact H.
        -- destruct (fresh_rhs_app f'') as [Fr _].
           simpl.
           rewrite (app_assoc (reg_cells width reg_list) ccr (List.app ccl (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil))).
           refine (Fr width regs (List.app (reg_cells width reg_list) ccr) cr rr cells2 wires2 (List.app ccl (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil)) (List.app cl (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".left") rl) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".right") rr) nil))) _ _).
           --- specialize (IHr f'' width n1 regs reg_list cells2 wires2 Hnr (gen_vars_right op l r Hgn)) as Htmp.
                unfold lower_cells_at, lower_conns_at, lower_rhs_at in Htmp. rewrite Er in Htmp. cbn [fst snd] in Htmp.
                apply Htmp.
              split; [|split; [|split; [|split; [|split]]]].
              ++ exact Hdotr. ++ exact Hcd.
              ++ intros v Hv. apply Hnu. apply in_or_app. right. exact Hv.
              ++ intros v Hv. apply Hnr2. apply in_or_app. right. exact Hv.
              ++ intros v Hv. apply Hw. apply in_or_app. right. exact Hv.
              ++ intros rr0 Hr0. apply Hreg. apply in_or_app. right. exact Hr0.
           --- specialize (IHr f'' width n1 regs reg_list (List.app ccl (cons (calyx_Cell ((binop_name op ++ nat_suffix n)%string) (binop_prim op) width) nil)) (List.app cl (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".left") rl) (cons (calyx_Conn (((binop_name op ++ nat_suffix n)%string) ++ ".right") rr) nil))) Hnr (gen_vars_right op l r Hgn)) as Htmp.
                unfold lower_cells_at, lower_conns_at, lower_rhs_at in Htmp. rewrite Er in Htmp. cbn [fst snd] in Htmp.
                apply Htmp.
              split; [|split; [|split; [|split; [|split]]]].
              ++ exact Hdotr.
              ++ rewrite cells_dot_free_app, Hdotl_cells. unfold cells_dot_free. simpl. rewrite binop_cell_dot_free. simpl. reflexivity.
              ++ intros v Hv. apply Hnu. apply in_or_app. right. exact Hv.
              ++ intros v Hv. apply Hnr2. apply in_or_app. right. exact Hv.
              ++ intros v Hv.
                 rewrite (wire_lookup_app (v ++ ".in")).
                 specialize (lower_conns_wire_fresh v width (S n) l (Hnu v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))) as Hwl.
                 unfold lower_conns_at in Hwl. rewrite El in Hwl. cbn [fst snd] in Hwl.
                 rewrite Hwl. simpl.
                 rewrite (String_eqb_neq ((binop_name op ++ nat_suffix n) ++ ".left") (v ++ ".in"))
                   by (intro H; apply (dot_in_neq_dot_left v (binop_name op ++ nat_suffix n)); symmetry; exact H).
                 rewrite (String_eqb_neq ((binop_name op ++ nat_suffix n) ++ ".right") (v ++ ".in"))
                   by (intro H; apply (dot_in_neq_dot_right v (binop_name op ++ nat_suffix n)); symmetry; exact H).
                 reflexivity.
              ++ intros rr0 Hr0. apply Hreg. apply in_or_app. right. exact Hr0.
  - (* KUnop op e *)
    destruct Hwf as [Hdot [Hcd [Hnu [Hnr2 [Hw Hreg]]]]].
    simpl in Hdot, Hnu, Hnr2, Hw, Hreg.
    unfold lower_conns_at, lower_rhs_at, lower_cells_at. cbn [lower_expr].
    destruct (lower_expr width (S n) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd].
    destruct fuel as [|f]; [simpl; exact I |].
    destruct f as [|f']; [simpl; exact I |].
    assert (forall r0, In r0 reg_list -> "inv" ++ nat_suffix n <> r0) as Hregc.
    { intros r0 Hr. intro Heq. apply (proj1 (proj2 Hnr) n). rewrite Heq. exact Hr. }
    assert (forall n' p w, In (calyx_Cell n' p w) ccs -> "inv" ++ nat_suffix n <> n') as Hcells.
    { intros n' p w Hin.
      assert (In (calyx_Cell n' p w) (lower_cells_at width (S n) e)) as Hin0.
      { unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin. }
      destruct (lower_cells_char width (S n) e (gen_vars_unop op e Hgn) n' p w Hin0) as [H | [H | [H | H]]].
      - destruct H as [op' [m Heq]]. subst n'. intro H0. apply (binop_unop_neq op' m n). symmetry. exact H0.
      - destruct H as [m Heq]. subst n'. intro H0. apply (unop_cell_neq n m).
        apply (Nat.lt_neq n m). apply (Nat.lt_le_trans n (S n) m (Nat.lt_succ_diag_r n)).
        apply (lower_cells_unop_ge width (S n) e (gen_vars_unop op e Hgn) m p w). exact Hin0. exact H0.
      - destruct H as [what Heq]. subst n'. intro H0. apply (unop_unsup_neq n what). exact H0.
      - destruct H as [v [Heq Hv]]. subst n'. intro H0. apply (proj1 (proj2 Hgn) n v Hv). exact H0. }
    assert (wire_lookup (("inv" ++ nat_suffix n) ++ ".in") cs = None) as Hfres.
    { destruct (wire_lookup (("inv" ++ nat_suffix n) ++ ".in") cs) as [r|] eqn:E; [| reflexivity].
      exfalso.
      apply (wire_lookup_some_in (("inv" ++ nat_suffix n) ++ ".in") r cs) in E.
      assert (In (calyx_Conn (("inv" ++ nat_suffix n) ++ ".in") r) (lower_conns_at width (S n) e)) as Hin0.
      { unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact E. }
      destruct (lower_conns_counter_ge width (S n) e (gen_vars_unop op e Hgn) (("inv" ++ nat_suffix n) ++ ".in") r Hin0) as [H | H].
      - destruct H as [op' [m [[Hp | Hp] Hle]]].
        + apply (dot_in_neq_dot_left ("inv" ++ nat_suffix n) (binop_name op' ++ nat_suffix m)). exact Hp.
        + apply (dot_in_neq_dot_right ("inv" ++ nat_suffix n) (binop_name op' ++ nat_suffix m)). exact Hp.
      - destruct H as [m [Hp Hle]].
        apply (append_inj_r "inv" (nat_suffix n ++ ".in") (nat_suffix m ++ ".in")) in Hp.
        apply (append_inj_l (nat_suffix n) (nat_suffix m) ".in") in Hp.
        apply (nat_suffix_inj n m) in Hp. subst m. lia. }
    destruct f' as [|f'']; [ cbn [fresh_rhs]; rewrite (fresh_port_unop 0 width regs (reg_cells width reg_list ++ ccs ++ (cons (calyx_Cell ("inv" ++ nat_suffix n) "std_not" width) nil)) (cs ++ (cons (calyx_Conn (("inv" ++ nat_suffix n) ++ ".in") rhs) nil)) cells2 wires2 ("inv" ++ nat_suffix n)) by (rewrite (unop_cell_prim n width reg_list ccs Hregc Hcells); reflexivity); rewrite (wire_lookup_app (("inv" ++ nat_suffix n) ++ ".in") cs (cons (calyx_Conn (("inv" ++ nat_suffix n) ++ ".in") rhs) nil)); rewrite Hfres; simpl; rewrite string_eqb_refl; simpl; exact I | idtac ].
    change (fresh_port (S (S f'')) width regs (reg_cells width reg_list ++ ccs ++ (cons (calyx_Cell ("inv" ++ nat_suffix n) "std_not" width) nil)) (cs ++ (cons (calyx_Conn (("inv" ++ nat_suffix n) ++ ".in") rhs) nil)) cells2 wires2 (("inv" ++ nat_suffix n) ++ ".out")).
    rewrite (fresh_port_unop (S f'') width regs (reg_cells width reg_list ++ ccs ++ (cons (calyx_Cell ("inv" ++ nat_suffix n) "std_not" width) nil)) (cs ++ (cons (calyx_Conn (("inv" ++ nat_suffix n) ++ ".in") rhs) nil)) cells2 wires2 ("inv" ++ nat_suffix n)) by (rewrite (unop_cell_prim n width reg_list ccs Hregc Hcells); reflexivity).
    rewrite (wire_lookup_app (("inv" ++ nat_suffix n) ++ ".in") cs (cons (calyx_Conn (("inv" ++ nat_suffix n) ++ ".in") rhs) nil)). rewrite Hfres. simpl. rewrite string_eqb_refl. simpl.
    destruct (fresh_rhs_app (S f'')) as [Fr _].
    rewrite (app_assoc (reg_cells width reg_list) ccs).
    refine (Fr width regs (List.app (reg_cells width reg_list) ccs) cs rhs cells2 wires2 (cons (calyx_Cell ("inv" ++ nat_suffix n) "std_not" width) nil) (cons (calyx_Conn (("inv" ++ nat_suffix n) ++ ".in") rhs) nil) _ _).
    -- specialize (IHe (S f'') width (S n) regs reg_list cells2 wires2 Hnr (gen_vars_unop op e Hgn)) as Htmp.
       unfold lower_cells_at, lower_conns_at, lower_rhs_at in Htmp. rewrite Ee in Htmp. cbn [fst snd] in Htmp.
       apply Htmp.
       split; [exact Hdot | split; [exact Hcd | split; [exact Hnu | split; [exact Hnr2 | split; [exact Hw | exact Hreg]]]]].
    -- specialize (IHe (S f'') width (S n) regs reg_list (cons (calyx_Cell ("inv" ++ nat_suffix n) "std_not" width) nil) (cons (calyx_Conn (("inv" ++ nat_suffix n) ++ ".in") rhs) nil) Hnr (gen_vars_unop op e Hgn)) as Htmp.
       unfold lower_cells_at, lower_conns_at, lower_rhs_at in Htmp. rewrite Ee in Htmp. cbn [fst snd] in Htmp.
       apply Htmp.
       split; [exact Hdot | split; [ unfold cells_dot_free; simpl; rewrite (dot_free_nat_suffix n); reflexivity | split; [exact Hnu | split; [exact Hnr2 | split; [ intros v Hv; cbn [wire_lookup]; rewrite (String_eqb_neq (("inv" ++ nat_suffix n) ++ ".in") (v ++ ".in")) by (apply (append_in_neq ("inv" ++ nat_suffix n) v); intro H'; apply (Hnu v Hv n); symmetry; exact H'); reflexivity | exact Hreg]]]]].
  - destruct fuel as [|f]; [simpl; exact I |].
    destruct f as [|f']; [simpl; exact I |].
    simpl. unfold lower_conns_at, lower_rhs_at, lower_cells_at. cbn [lower_expr]. cbn [fst snd].
    simpl. exact I.
Qed.

Lemma eval_mono : forall f,
  (forall width regs cells wires rhs, closed_rhs (S f) width regs cells wires rhs -> eval_rhs (S f) width regs (fun _ => 0) cells wires rhs = eval_rhs (S (S f)) width regs (fun _ => 0) cells wires rhs) /\
  (forall width regs cells wires port, closed_port (S f) width regs cells wires port -> eval_port (S f) width regs (fun _ => 0) cells wires port = eval_port (S (S f)) width regs (fun _ => 0) cells wires port).
Proof.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs cells wires rhs H. simpl in H. destruct rhs as [s | w v]; simpl in H; [exfalso; exact H | reflexivity].
    + intros width regs cells wires port H. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * simpl in *.
        destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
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
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [exfalso; exact H | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [exfalso; exact H | exfalso; exact H] |].
        reflexivity.
      * simpl in *. destruct (wire_lookup port wires) as [r|] eqn:Hw; simpl in H; [exfalso; exact H | destruct (wire_lookup (strip_out port ++ ".in") wires) as [r2|] eqn:Hw2; simpl in H; [exfalso; exact H | exfalso; exact H]].
  - split.
    + intros width regs cells wires rhs H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| reflexivity].
      simpl. apply (IHp width regs cells wires s H).
    + intros width regs cells wires port H. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * simpl in *.
        destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_add"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_sub"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_and"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_or"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_xor"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_eq"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_lsh"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_rsh"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_lt"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_le"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_gt"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_ge"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_neq"); [destruct H as [Hl Hr]; rewrite (IHp width regs cells wires (strip_out port ++ ".left") Hl), (IHp width regs cells wires (strip_out port ++ ".right") Hr); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [rewrite (IHr width regs cells wires r H); reflexivity | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [rewrite (IHr width regs cells wires r H); reflexivity | exfalso; exact H] |].
        reflexivity.
      * simpl in *. destruct (wire_lookup port wires) as [r|] eqn:Hw; simpl in H; [rewrite (IHr width regs cells wires r H); reflexivity | destruct (wire_lookup (strip_out port ++ ".in") wires) as [r2|] eqn:Hw2; simpl in H; [rewrite (IHr width regs cells wires r2 H); reflexivity | exfalso; exact H]].
Qed.

Lemma closed_mono : forall f,
  (forall width regs cells wires rhs, closed_rhs f width regs cells wires rhs -> closed_rhs (S f) width regs cells wires rhs) /\
  (forall width regs cells wires port, closed_port f width regs cells wires port -> closed_port (S f) width regs cells wires port).
Proof.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs cells wires rhs H. exfalso; exact H.
    + intros width regs cells wires port H. exfalso; exact H.
  - split.
    + intros width regs cells wires rhs H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| exact H].
      simpl. apply (IHp width regs cells wires s H).
    + intros width regs cells wires port H. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * simpl in *.
        destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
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
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [apply (IHr width regs cells wires r H) | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [apply (IHr width regs cells wires r H) | exfalso; exact H] |].
        exact H.
      * simpl in *. destruct (wire_lookup port wires) as [r|] eqn:Hw; simpl in H; [apply (IHr width regs cells wires r H) | destruct (wire_lookup (strip_out port ++ ".in") wires) as [r2|] eqn:Hw2; simpl in H; [apply (IHr width regs cells wires r2 H) | exfalso; exact H]].
Qed.

Lemma eval_port_mono2 : forall f width regs cells wires port,
  closed_port f width regs cells wires port ->
  eval_port f width regs (fun _ => 0) cells wires port = eval_port (S (S f)) width regs (fun _ => 0) cells wires port.
Proof.
  intros f width regs cells wires port H. destruct f as [|f']; [exfalso; exact H |].
  destruct (eval_mono f') as [_ E1]. destruct (eval_mono (S f')) as [_ E2]. destruct (closed_mono (S f')) as [_ C1].
  transitivity (eval_port (S (S f')) width regs (fun _ => 0) cells wires port).
  - apply (E1 width regs cells wires port H).
  - apply (E2 width regs cells wires port (C1 width regs cells wires port H)).
Qed.

Lemma eval_rhs_mono2 : forall f width regs cells wires rhs,
  closed_rhs f width regs cells wires rhs ->
  eval_rhs f width regs (fun _ => 0) cells wires rhs = eval_rhs (S (S f)) width regs (fun _ => 0) cells wires rhs.
Proof.
  intros f width regs cells wires rhs H. destruct f as [|f']; [exfalso; exact H |].
  simpl in H. destruct rhs as [s | w v]; simpl in H; [| reflexivity].
  simpl. apply (eval_port_mono2 f' width regs cells wires s H).
Qed.

Lemma closed_port_binop_lt_false : forall op n width regs cells wires,
  closed_port 1 width regs cells wires (binop_name op ++ nat_suffix n ++ ".out") ->
  cell_prim (binop_name op ++ nat_suffix n) cells = Some (binop_prim op) ->
  False.
Proof.
  intros op n width regs cells wires H Hcp. cbn in H.
  rewrite <- (string_app_assoc (binop_name op) (nat_suffix n) ".out") in H.
  rewrite (strip_out_app (binop_name op ++ nat_suffix n)) in H.
  rewrite Hcp in H. cbn in H.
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
  cbn in H. destruct H as [Hl Hr]; exact Hl.
Qed.

Lemma closed_port_unop_lt_false : forall n width regs cells wires,
  closed_port 1 width regs cells wires ("inv" ++ nat_suffix n ++ ".out") ->
  cell_prim ("inv" ++ nat_suffix n) cells = Some "std_not" ->
  False.
Proof.
  intros n width regs cells wires H Hcp. unfold closed_port in H.
  rewrite <- (string_app_assoc "inv" (nat_suffix n) ".out") in H.
  rewrite (strip_out_app ("inv" ++ nat_suffix n)) in H.
  rewrite Hcp in H. simpl in H.
  destruct (wire_lookup (String "i" (String "n" (String "v" (nat_suffix n ++ ".in")))) wires) as [r|] eqn:Hw; simpl in H; [exfalso; exact H | exfalso; exact H].
Qed.

Lemma closed_port_1_conn_false : forall width regs cells wires c,
  cell_prim (c ++ ".") cells = None ->
  closed_port 1 width regs cells wires (c ++ ".left") -> False.
Proof.
  intros. unfold closed_port in H0. rewrite (strip_out_left c) in H0. rewrite H in H0. cbn in H0.
  destruct (wire_lookup (c ++ ".left") wires) as [r|] eqn:Hw; cbn in H0; [exact H0 |].
  destruct (wire_lookup ((c ++ ".") ++ ".in") wires) as [r2|] eqn:Hw2; cbn in H0; [exact H0 | exact H0].
Qed.

Lemma closed_port_1_none_false : forall width regs cells wires port,
  cell_prim (strip_out port) cells = None ->
  closed_port 1 width regs cells wires port -> False.
Proof.
  intros. unfold closed_port in H0. rewrite H in H0. cbn in H0.
  destruct (wire_lookup port wires) as [r|] eqn:Hw; cbn in H0; [exact H0 |].
  destruct (wire_lookup (strip_out port ++ ".in") wires) as [r2|] eqn:Hw2; cbn in H0; [exact H0 | exact H0].
Qed.

Lemma lower_conns_in_fresh_lt : forall n width base e,
  S n <= base ->
  wire_lookup (("inv" ++ nat_suffix n) ++ ".in") (lower_conns_at width base e) = None.
Proof.
  intros n w base e0 Hle. generalize dependent n. generalize dependent base. generalize dependent w.
  induction e0 as [v0 | vv | r0 | op l IHl r IHr | op e IHe | what]; intros w base n Hle.
  - unfold lower_conns_at. cbn [lower_expr]. reflexivity.
  - unfold lower_conns_at. cbn [lower_expr]. reflexivity.
  - unfold lower_conns_at. cbn [lower_expr]. reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd].
    rewrite (wire_lookup_app (("inv" ++ nat_suffix n) ++ ".in")), (wire_lookup_app (("inv" ++ nat_suffix n) ++ ".in")).
    assert (S n <= S base) as Hle_l by lia.
    specialize (IHl w (S base) n Hle_l).
    unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
    assert (S base <= n1) as Hge_l by (pose proof (lower_expr_counter_ge w (S base) l) as Hcg; rewrite El in Hcg; cbn [fst] in Hcg; exact Hcg).
    assert (S n <= n1) as Hle_r by lia.
    specialize (IHr w n1 n Hle_r).
    unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
    rewrite IHl. cbn [fst snd]. rewrite IHr. cbn [fst snd].
    change ((if ((binop_name op ++ nat_suffix base) ++ ".left") =? (("inv" ++ nat_suffix n) ++ ".in") then Some rl
             else if ((binop_name op ++ nat_suffix base) ++ ".right") =? (("inv" ++ nat_suffix n) ++ ".in") then Some rr else None) = None).
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".left") (("inv" ++ nat_suffix n) ++ ".in"))
      by (intro H; apply (dot_in_neq_dot_left ("inv" ++ nat_suffix n) (binop_name op ++ nat_suffix base)); symmetry; exact H).
    change ((if ((binop_name op ++ nat_suffix base) ++ ".right") =? (("inv" ++ nat_suffix n) ++ ".in") then Some rr else None) = None).
    rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".right") (("inv" ++ nat_suffix n) ++ ".in"))
      by (intro H; apply (dot_in_neq_dot_right ("inv" ++ nat_suffix n) (binop_name op ++ nat_suffix base)); symmetry; exact H).
    reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd].
    rewrite (wire_lookup_app (("inv" ++ nat_suffix n) ++ ".in")).
    assert (S n <= S base) as Hle_e by lia.
    specialize (IHe w (S base) n Hle_e).
    unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    rewrite IHe. cbn [fst snd].
    change ((if (("inv" ++ nat_suffix base) ++ ".in") =? (("inv" ++ nat_suffix n) ++ ".in") then Some rhs else None) = None).
    rewrite (String_eqb_neq (("inv" ++ nat_suffix base) ++ ".in") (("inv" ++ nat_suffix n) ++ ".in"))
      by (intro H; apply (append_in_neq ("inv" ++ nat_suffix base) ("inv" ++ nat_suffix n));
          [ intro Hn; pose proof (nat_suffix_inj base n (append_inj_r "inv" (nat_suffix base) (nat_suffix n) Hn)) as Hbn; lia
          | exact H ]).
    reflexivity.
  - unfold lower_conns_at. cbn [lower_expr]. reflexivity.
Qed.

Lemma unop_in_lookup : forall n width e n1 cs rhs ccs,
  lower_expr width (S n) e = (n1, (cs, rhs, ccs)) ->
  wire_lookup (String.append (String.append "inv" (nat_suffix n)) ".in")
    (List.app cs (cons (calyx_Conn (String.append (String.append "inv" (nat_suffix n)) ".in") rhs) nil)) = Some rhs.
Proof.
  intros n width e n1 cs rhs ccs Ee.
  assert (Hcs : cs = lower_conns_at width (S n) e) by (unfold lower_conns_at; rewrite Ee; reflexivity).
  rewrite wire_lookup_app. rewrite Hcs.
  rewrite (lower_conns_in_fresh_lt n width (S n) e (le_n (S n))).
  simpl. rewrite String.eqb_refl. reflexivity.
Qed.

Lemma binop_left_lookup : forall op n width l r n1 cl rl ccl n2 cr rr ccr,
  S n <= n1 ->
  lower_expr width (S n) l = (n1, (cl, rl, ccl)) ->
  lower_expr width n1 r = (n2, (cr, rr, ccr)) ->
  wire_lookup (String.append (String.append (binop_name op) (nat_suffix n)) ".left")
    (List.app (List.app cl cr)
       (cons (calyx_Conn (String.append (String.append (binop_name op) (nat_suffix n)) ".left") rl)
             (cons (calyx_Conn (String.append (String.append (binop_name op) (nat_suffix n)) ".right") rr) nil))) = Some rl.
Proof.
  intros op n width l r n1 cl rl ccl n2 cr rr ccr Hle El Er.
  assert (Hcl : cl = lower_conns_at width (S n) l) by (unfold lower_conns_at; rewrite El; reflexivity).
  assert (Hcr : cr = lower_conns_at width n1 r) by (unfold lower_conns_at; rewrite Er; reflexivity).
  rewrite wire_lookup_app. rewrite (wire_lookup_app (String.append (String.append (binop_name op) (nat_suffix n)) ".left") cl cr).
  rewrite Hcl, Hcr.
  rewrite (lower_conns_dot_left_fresh (binop_name op ++ nat_suffix n) width (S n) l (fun op' m Hm => binop_name_neq op op' n m (S_n_le_m_neq n m Hm))).
  rewrite (lower_conns_dot_left_fresh (binop_name op ++ nat_suffix n) width n1 r (fun op' m Hm => binop_name_neq op op' n m (S_n_le_n1_le_m_neq n m n1 Hle Hm))).
  simpl. rewrite String.eqb_refl. reflexivity.
Qed.

Lemma binop_right_lookup : forall op n width l r n1 cl rl ccl n2 cr rr ccr,
  S n <= n1 ->
  lower_expr width (S n) l = (n1, (cl, rl, ccl)) ->
  lower_expr width n1 r = (n2, (cr, rr, ccr)) ->
  wire_lookup (String.append (String.append (binop_name op) (nat_suffix n)) ".right")
    (List.app (List.app cl cr)
       (cons (calyx_Conn (String.append (String.append (binop_name op) (nat_suffix n)) ".left") rl)
             (cons (calyx_Conn (String.append (String.append (binop_name op) (nat_suffix n)) ".right") rr) nil))) = Some rr.
Proof.
  intros op n width l r n1 cl rl ccl n2 cr rr ccr Hle El Er.
  assert (Hcl : cl = lower_conns_at width (S n) l) by (unfold lower_conns_at; rewrite El; reflexivity).
  assert (Hcr : cr = lower_conns_at width n1 r) by (unfold lower_conns_at; rewrite Er; reflexivity).
  rewrite wire_lookup_app. rewrite (wire_lookup_app (String.append (String.append (binop_name op) (nat_suffix n)) ".right") cl cr).
  rewrite Hcl, Hcr.
  rewrite (lower_conns_dot_right_fresh (binop_name op ++ nat_suffix n) width (S n) l (fun op' m Hm => binop_name_neq op op' n m (S_n_le_m_neq n m Hm))).
  rewrite (lower_conns_dot_right_fresh (binop_name op ++ nat_suffix n) width n1 r (fun op' m Hm => binop_name_neq op op' n m (S_n_le_n1_le_m_neq n m n1 Hle Hm))).
  simpl.
  destruct (String.eqb (String.append (String.append (binop_name op) (nat_suffix n)) ".left") (String.append (String.append (binop_name op) (nat_suffix n)) ".right")) eqn:E.
  - exfalso. apply String.eqb_eq in E. apply (dot_left_neq_dot_right (String.append (binop_name op) (nat_suffix n)) (String.append (binop_name op) (nat_suffix n))). exact E.
  - simpl. rewrite String.eqb_refl. reflexivity.
Qed.

Lemma eval_port_binop_char : forall f width regs cells wires c,
  eval_port (S f) width regs (fun _ => 0) cells wires (c ++ ".out") =
  match cell_prim c cells with
  | Some prim =>
      if String.eqb prim "std_reg" then regs c
      else if String.eqb prim "std_mult_pipe" then (fun _ => 0) (c ++ "._internal_2")
      else if String.eqb prim "std_add" then Nat.modulo (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left") + eval_port f width regs (fun _ => 0) cells wires (c ++ ".right")) (Nat.pow 2 width)
      else if String.eqb prim "std_sub" then Nat.modulo (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left") + Nat.pow 2 width - eval_port f width regs (fun _ => 0) cells wires (c ++ ".right")) (Nat.pow 2 width)
      else if String.eqb prim "std_and" then Nat.land (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left")) (eval_port f width regs (fun _ => 0) cells wires (c ++ ".right"))
      else if String.eqb prim "std_or" then Nat.lor (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left")) (eval_port f width regs (fun _ => 0) cells wires (c ++ ".right"))
      else if String.eqb prim "std_xor" then Nat.lxor (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left")) (eval_port f width regs (fun _ => 0) cells wires (c ++ ".right"))
      else if String.eqb prim "std_eq" then (if Nat.eqb (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left")) (eval_port f width regs (fun _ => 0) cells wires (c ++ ".right")) then 1 else 0)
      else if String.eqb prim "std_lsh" then Nat.modulo (Nat.shiftl (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left")) (eval_port f width regs (fun _ => 0) cells wires (c ++ ".right"))) (Nat.pow 2 width)
      else if String.eqb prim "std_rsh" then Nat.shiftr (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left")) (eval_port f width regs (fun _ => 0) cells wires (c ++ ".right"))
      else if String.eqb prim "std_lt" then (if Nat.ltb (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left")) (eval_port f width regs (fun _ => 0) cells wires (c ++ ".right")) then 1 else 0)
      else if String.eqb prim "std_le" then (if Nat.leb (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left")) (eval_port f width regs (fun _ => 0) cells wires (c ++ ".right")) then 1 else 0)
      else if String.eqb prim "std_gt" then (if Nat.ltb (eval_port f width regs (fun _ => 0) cells wires (c ++ ".right")) (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left")) then 1 else 0)
      else if String.eqb prim "std_ge" then (if Nat.leb (eval_port f width regs (fun _ => 0) cells wires (c ++ ".right")) (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left")) then 1 else 0)
      else if String.eqb prim "std_neq" then (if Nat.eqb (eval_port f width regs (fun _ => 0) cells wires (c ++ ".left")) (eval_port f width regs (fun _ => 0) cells wires (c ++ ".right")) then 0 else 1)
      else if String.eqb prim "std_not" then match wire_lookup (c ++ ".in") wires with Some r => (Nat.pow 2 width - 1) - eval_rhs f width regs (fun _ => 0) cells wires r | None => (Nat.pow 2 width - 1) end
      else if String.eqb prim "std_wire" then match wire_lookup (c ++ ".in") wires with Some r => eval_rhs f width regs (fun _ => 0) cells wires r | None => 0 end
      else 0
  | None =>
      match wire_lookup (c ++ ".out") wires with
      | Some r => eval_rhs f width regs (fun _ => 0) cells wires r
      | None => match wire_lookup (c ++ ".in") wires with Some r => eval_rhs f width regs (fun _ => 0) cells wires r | None => 0 end
      end
  end.
Proof.
  intros. unfold eval_port. rewrite (strip_out_app c). fold eval_port. reflexivity.
Qed.

Lemma eval_port_conn_left : forall f width regs cells wires c rl,
  cell_prim (c ++ ".") cells = None ->
  wire_lookup (c ++ ".left") wires = Some rl ->
  eval_port (S f) width regs (fun _ => 0) cells wires (c ++ ".left") = eval_rhs f width regs (fun _ => 0) cells wires rl.
Proof.
  intros. unfold eval_port. rewrite (strip_out_left c). rewrite H. cbn. rewrite H0.
  fold eval_rhs. reflexivity.
Qed.

Lemma eval_port_conn_right : forall f width regs cells wires c rr,
  cell_prim (c ++ ".r") cells = None ->
  wire_lookup (c ++ ".right") wires = Some rr ->
  eval_port (S f) width regs (fun _ => 0) cells wires (c ++ ".right") = eval_rhs f width regs (fun _ => 0) cells wires rr.
Proof.
  intros. unfold eval_port. rewrite (strip_out_right c). rewrite H. cbn. rewrite H0.
  fold eval_rhs. reflexivity.
Qed.

Lemma eval_port_conn_in : forall f width regs cells wires c rhs,
  cell_prim c cells = Some "std_not" ->
  wire_lookup (c ++ ".in") wires = Some rhs ->
  eval_port (S f) width regs (fun _ => 0) cells wires (c ++ ".out") = (Nat.pow 2 width - 1) - eval_rhs f width regs (fun _ => 0) cells wires rhs.
Proof.
  intros. unfold eval_port. rewrite (strip_out_app c). rewrite H. cbn. rewrite H0.
  fold eval_rhs. reflexivity.
Qed.

Lemma closed_port_binop_char : forall f width regs cells wires c,
  closed_port (S f) width regs cells wires (c ++ ".out") ->
  (match cell_prim c cells with
   | Some prim =>
       if String.eqb prim "std_reg" then True
       else if String.eqb prim "std_mult_pipe" then True
       else if String.eqb prim "std_add" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_sub" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_and" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_or" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_xor" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_eq" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_lsh" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_rsh" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_lt" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_le" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_gt" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_ge" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_neq" then closed_port f width regs cells wires (c ++ ".left") /\ closed_port f width regs cells wires (c ++ ".right")
       else if String.eqb prim "std_not" then match wire_lookup (c ++ ".in") wires with Some r => closed_rhs f width regs cells wires r | None => False end
       else if String.eqb prim "std_wire" then match wire_lookup (c ++ ".in") wires with Some r => closed_rhs f width regs cells wires r | None => False end
       else True
   | None =>
       match wire_lookup (c ++ ".out") wires with
       | Some r => closed_rhs f width regs cells wires r
       | None => match wire_lookup (c ++ ".in") wires with Some r => closed_rhs f width regs cells wires r | None => False end
       end
   end).
Proof.
  intros. unfold closed_port in H.
  rewrite (strip_out_app c) in H.
  fold closed_port in H.
  exact H.
Qed.

Lemma closed_port_conn_left : forall f width regs cells wires c,
  cell_prim (c ++ ".") cells = None ->
  closed_port (S f) width regs cells wires (c ++ ".left") ->
  match wire_lookup (c ++ ".left") wires with
  | Some r => closed_rhs f width regs cells wires r
  | None =>
      match wire_lookup ((c ++ ".") ++ ".in") wires with
      | Some r => closed_rhs f width regs cells wires r
      | None => False
      end
  end.
Proof.
  intros. unfold closed_port in H0.
  rewrite (strip_out_left c) in H0. rewrite H in H0.
  fold closed_rhs in H0. fold closed_port in H0.
  exact H0.
Qed.

Lemma closed_port_conn_right : forall f width regs cells wires c,
  cell_prim (c ++ ".r") cells = None ->
  closed_port (S f) width regs cells wires (c ++ ".right") ->
  match wire_lookup (c ++ ".right") wires with
  | Some r => closed_rhs f width regs cells wires r
  | None =>
      match wire_lookup ((c ++ ".r") ++ ".in") wires with
      | Some r => closed_rhs f width regs cells wires r
      | None => False
      end
  end.
Proof.
  intros. unfold closed_port in H0.
  rewrite (strip_out_right c) in H0. rewrite H in H0.
  fold closed_rhs in H0. fold closed_port in H0.
  exact H0.
Qed.

Lemma closed_port_conn_in : forall f width regs cells wires c,
  cell_prim c cells = Some "std_not" ->
  closed_port (S f) width regs cells wires (c ++ ".out") ->
  match wire_lookup (c ++ ".in") wires with
  | Some r => closed_rhs f width regs cells wires r
  | None => False
  end.
Proof.
  intros. unfold closed_port in H0.
  rewrite (strip_out_app c) in H0. rewrite H in H0.
  fold closed_rhs in H0. fold closed_port in H0.
  exact H0.
Qed.

Definition binop_supported (op : string) : Prop :=
  op = "add" \/ op = "sub" \/ op = "and" \/ op = "or" \/ op = "xor" \/ op = "eq"
  \/ op = "lsl" \/ op = "lsr" \/ op = "lt" \/ op = "le" \/ op = "gt" \/ op = "ge"
  \/ op = "neq".

Definition unop_supported (op : string) : Prop := op = "not".

(* Scoped operator collections, so the semantic lemmas need only assume the
   *actual* operators in an expression/action are supported (rather than the
   unsatisfiable "forall op, binop_supported op"). *)
Fixpoint expr_binops (e : k_expr) : list string :=
  match e with
  | KBinop op l r => op :: List.app (expr_binops l) (expr_binops r)
  | KUnop _ e' => expr_binops e'
  | _ => nil
  end.

Fixpoint expr_unops (e : k_expr) : list string :=
  match e with
  | KUnop op e' => op :: expr_unops e'
  | KBinop _ l r => List.app (expr_unops l) (expr_unops r)
  | _ => nil
  end.

Fixpoint action_binops (a : k_action) : list string :=
  match a with
  | KWrite _ e | KAssign _ e => expr_binops e
  | KSeq a1 a2 => List.app (action_binops a1) (action_binops a2)
  | KIf c tb fb => List.app (expr_binops c) (List.app (action_binops tb) (action_binops fb))
  | _ => nil
  end.

Fixpoint action_unops (a : k_action) : list string :=
  match a with
  | KWrite _ e | KAssign _ e => expr_unops e
  | KSeq a1 a2 => List.app (action_unops a1) (action_unops a2)
  | KIf c tb fb => List.app (expr_unops c) (List.app (action_unops tb) (action_unops fb))
  | _ => nil
  end.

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

Lemma in_expr_binops_unop : forall op0 op e, In op (expr_binops e) -> In op (expr_binops (KUnop op0 e)).
Proof. intros. cbn [expr_binops]. exact H. Qed.

Lemma in_expr_unops_unop : forall op0 op e, In op (expr_unops e) -> In op (expr_unops (KUnop op0 e)).
Proof. intros. cbn [expr_unops]. right. exact H. Qed.

Lemma lower_expr_binop_neq_const : forall width n o l0 r0 n1 cl ccl w v,
  lower_expr width n (KBinop o l0 r0) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof.
  intros.
  assert (Hrhs : lower_rhs_at width n (KBinop o l0 r0) = calyx_Const w v).
  { unfold lower_rhs_at. rewrite H. cbn [fst snd]. reflexivity. }
  assert (Hsig : lower_rhs_at width n (KBinop o l0 r0) = calyx_Sig ((binop_name o ++ nat_suffix n) ++ ".out")).
  { unfold lower_rhs_at. cbn [lower_expr]. destruct (lower_expr width (S n) l0) as [m1 [[cl1 rl1] ccl1]]. destruct (lower_expr width m1 r0) as [m2 [[cr1 rr1] ccr1]]. cbn [fst snd]. reflexivity. }
  rewrite Hsig in Hrhs. discriminate.
Qed.

Lemma lower_expr_unop_neq_const : forall width n o e0 n1 cl ccl w v,
  lower_expr width n (KUnop o e0) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof.
  intros.
  assert (Hrhs : lower_rhs_at width n (KUnop o e0) = calyx_Const w v).
  { unfold lower_rhs_at. rewrite H. cbn [fst snd]. reflexivity. }
  assert (Hsig : lower_rhs_at width n (KUnop o e0) = calyx_Sig (("inv" ++ nat_suffix n) ++ ".out")).
  { unfold lower_rhs_at. cbn [lower_expr]. destruct (lower_expr width (S n) e0) as [m1 [[cs1 rhs1] ccs1]]. cbn [fst snd]. reflexivity. }
  rewrite Hsig in Hrhs. discriminate.
Qed.

Lemma lower_rhs_at_Ee : forall width n e n1 cs rhs ccs,
  lower_expr width n e = (n1, (cs, rhs, ccs)) -> lower_rhs_at width n e = rhs.
Proof. intros. unfold lower_rhs_at. rewrite H. cbn [fst snd]. reflexivity. Qed.

Lemma lower_rhs_at_const_inv_spec : forall wd n value w v,
  lower_rhs_at wd n (KConst value) = calyx_Const w v -> value = v.
Proof.
  intros. unfold lower_rhs_at in H. change (calyx_Const wd value = calyx_Const w v) in H. inversion H. subst. reflexivity.
Qed.

Lemma closed_rhs_1_sig_false : forall width regs cells wires s, closed_rhs 1 width regs cells wires (calyx_Sig s) = False.
Proof. intros. simpl. reflexivity. Qed.

Lemma lower_expr_var_neq_const : forall width n v0 n1 cl ccl w v,
  lower_expr width n (KVar v0) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof. intros. cbn in H. congruence. Qed.

Lemma lower_expr_read_neq_const : forall width n r0 n1 cl ccl w v,
  lower_expr width n (KRead r0) = (n1, (cl, calyx_Const w v, ccl)) -> False.
Proof. intros. cbn in H. congruence. Qed.

Lemma lower_expr_unsup_const : forall width n what n1 cl ccl w v,
  lower_expr width n (KUnsupportedE what) = (n1, (cl, calyx_Const w v, ccl)) -> v = 0.
Proof. intros. cbn in H. congruence. Qed.

Lemma lower_expr_const_eval : forall width n e n1 cl ccl w v regs env,
  lower_expr width n e = (n1, (cl, calyx_Const w v, ccl)) ->
  eval_expr width regs env e = v.
Proof.
  intros width n e n1 cl ccl w v regs env H.
  destruct e as [v0 | n0 | r0 | o l0 r0' | o' e0 | w0]; simpl.
  - assert (Hconst : lower_rhs_at width n (KConst v0) = calyx_Const w v) by (unfold lower_rhs_at; rewrite H; cbn [fst snd]; reflexivity).
    apply (lower_rhs_at_const_inv_spec width n v0 w v) in Hconst. rewrite Hconst. reflexivity.
  - exfalso. apply (lower_expr_var_neq_const width n n0 n1 cl ccl w v). exact H.
  - exfalso. apply (lower_expr_read_neq_const width n r0 n1 cl ccl w v). exact H.
  - exfalso. apply (lower_expr_binop_neq_const width n o l0 r0' n1 cl ccl w v). exact H.
  - exfalso. apply (lower_expr_unop_neq_const width n o' e0 n1 cl ccl w v). exact H.
  - apply (lower_expr_unsup_const width n w0 n1 cl ccl w v) in H. simpl in H. rewrite <- H. reflexivity.
Qed.


Lemma expr_vars_unop : forall op e, expr_vars (KUnop op e) = expr_vars e.
Proof. intros. reflexivity. Qed.

Lemma expr_regs_unop : forall op e, expr_regs (KUnop op e) = expr_regs e.
Proof. intros. reflexivity. Qed.

Lemma closed_port_1_not_false : forall width regs cells wires c rhs,
  cell_prim c cells = Some "std_not" ->
  wire_lookup (c ++ ".in") wires = Some rhs ->
  closed_port 1 width regs cells wires (c ++ ".out") = False.
Proof.
  intros. unfold closed_port. simpl. rewrite (strip_out_app c). rewrite H. simpl. rewrite H0. simpl. reflexivity.
Qed.

Lemma closed_rhs_3_unop_in : forall width regs cells wires c,
  cell_prim c cells = Some "std_not" ->
  closed_rhs 3 width regs cells wires (calyx_Sig (c ++ ".out")) =
  match wire_lookup (c ++ ".in") wires with
  | Some r => closed_rhs 1 width regs cells wires r
  | None => False
  end.
Proof.
  intros. unfold closed_rhs. simpl. rewrite (strip_out_app c). rewrite H. simpl. reflexivity.
Qed.

Lemma closed_rhs_2_unop_false : forall width regs cells wires c rhs,
  cell_prim c cells = Some "std_not" ->
  wire_lookup (c ++ ".in") wires = Some rhs ->
  closed_rhs 2 width regs cells wires (calyx_Sig (c ++ ".out")) = False.
Proof.
  intros. change (closed_port 1 width regs cells wires (c ++ ".out") = False). apply (closed_port_1_not_false width regs cells wires c rhs H H0).
Qed.


Lemma binop_prim_supported_neq_false : forall op prim,
  binop_supported op -> prim = binop_prim op ->
  String.eqb prim "std_add" = false -> String.eqb prim "std_sub" = false ->
  String.eqb prim "std_and" = false -> String.eqb prim "std_or" = false ->
  String.eqb prim "std_xor" = false -> String.eqb prim "std_eq" = false ->
  String.eqb prim "std_lsh" = false -> String.eqb prim "std_rsh" = false ->
  String.eqb prim "std_lt" = false -> String.eqb prim "std_le" = false ->
  String.eqb prim "std_gt" = false -> String.eqb prim "std_ge" = false ->
  String.eqb prim "std_neq" = false -> False.
Proof.
  intros op prim Hb Hp H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13.
  destruct Hb as [H | [H | [H | [H | [H | [H | [H | [H | [H | [H | [H | [H | H]]]]]]]]]]]]; rewrite H in *; simpl in *; rewrite Hp in *; simpl in *; congruence.
Qed.

Lemma binop_prim_std_add : forall op, binop_supported op -> String.eqb (binop_prim op) "std_add" = true -> String.eqb op "add" = true.
Proof.
  intros op Hb Hp. apply String.eqb_eq in Hp.
  destruct Hb as [Hadd | [Hsub | [Hand | [Hor | [Hxor | [Heq | [Hlsl | [Hlsr | [Hlt | [Hle | [Hgt | [Hge | Hneq]]]]]]]]]]]]; subst op; cbn in *; [reflexivity | discriminate | discriminate | discriminate | discriminate | discriminate | discriminate | discriminate | discriminate | discriminate | discriminate | discriminate | discriminate].
Qed.

Lemma eval_expr_binop_prim : forall op width regs env l r,
  binop_supported op ->
  eval_expr width regs env (KBinop op l r) =
  (if String.eqb (binop_prim op) "std_add" then Nat.modulo (eval_expr width regs env l + eval_expr width regs env r) (Nat.pow 2 width)
   else if String.eqb (binop_prim op) "std_sub" then Nat.modulo (eval_expr width regs env l + Nat.pow 2 width - eval_expr width regs env r) (Nat.pow 2 width)
   else if String.eqb (binop_prim op) "std_and" then Nat.land (eval_expr width regs env l) (eval_expr width regs env r)
   else if String.eqb (binop_prim op) "std_or" then Nat.lor (eval_expr width regs env l) (eval_expr width regs env r)
   else if String.eqb (binop_prim op) "std_xor" then Nat.lxor (eval_expr width regs env l) (eval_expr width regs env r)
   else if String.eqb (binop_prim op) "std_eq" then (if Nat.eqb (eval_expr width regs env l) (eval_expr width regs env r) then 1 else 0)
   else if String.eqb (binop_prim op) "std_lsh" then Nat.modulo (Nat.shiftl (eval_expr width regs env l) (eval_expr width regs env r)) (Nat.pow 2 width)
   else if String.eqb (binop_prim op) "std_rsh" then Nat.shiftr (eval_expr width regs env l) (eval_expr width regs env r)
   else if String.eqb (binop_prim op) "std_lt" then (if Nat.ltb (eval_expr width regs env l) (eval_expr width regs env r) then 1 else 0)
   else if String.eqb (binop_prim op) "std_le" then (if Nat.leb (eval_expr width regs env l) (eval_expr width regs env r) then 1 else 0)
   else if String.eqb (binop_prim op) "std_gt" then (if Nat.ltb (eval_expr width regs env r) (eval_expr width regs env l) then 1 else 0)
   else if String.eqb (binop_prim op) "std_ge" then (if Nat.leb (eval_expr width regs env r) (eval_expr width regs env l) then 1 else 0)
   else if String.eqb (binop_prim op) "std_neq" then (if Nat.eqb (eval_expr width regs env l) (eval_expr width regs env r) then 0 else 1)
   else 0).
Proof.
  intros op width regs env l r Hb. destruct Hb as [Hadd | [Hsub | [Hand | [Hor | [Hxor | [Heq | [Hlsl | [Hlsr | [Hlt | [Hle | [Hgt | [Hge | Hneq]]]]]]]]]]]]; subst op; cbn; reflexivity.
Qed.

(* ---- pipeline-state helpers (exec_steps/exec_control now return a pair) ---- *)

Lemma find_group_In : forall gname groups conns,
  find_group gname groups = Some conns -> In (calyx_Group gname conns) groups.
Proof.
  induction groups as [|g rest IH]; intros conns H; cbn [find_group] in H.
  - discriminate.
  - destruct g as [n c | n c]; cbn [find_group] in H.
    + destruct (String.eqb n gname) eqn:E.
      * apply String.eqb_eq in E. subst. injection H as Hc. subst. left. reflexivity.
      * right. apply (IH conns H).
    + right. apply (IH conns H).
Qed.

Lemma exec_steps_control_snd : forall f,
  (forall width regs pipe cells wires groups steps,
    (forall g0 conns, In (calyx_Group g0 conns) groups -> find_pipe_in conns = None) ->
    snd (exec_steps f width regs pipe cells wires groups steps) = pipe) /\
  (forall width regs pipe cells wires groups c,
    (forall g0 conns, In (calyx_Group g0 conns) groups -> find_pipe_in conns = None) ->
    snd (exec_control f width regs pipe cells wires groups c) = pipe).
Proof.
  induction f as [| f' [IHsteps IHctrl]]; split.
  - intros. destruct steps; cbn [exec_steps]; reflexivity.
  - intros. cbn [exec_control]. reflexivity.
  - intros width regs pipe cells wires groups steps Hnopipe. destruct steps as [| s rest].
    + cbn [exec_steps]. reflexivity.
    + cbn [exec_steps].
      destruct (exec_control f' width regs pipe cells wires groups s) as [r p] eqn:E.
      cbn [snd].
      assert (Hp : p = pipe).
      { transitivity (snd (exec_control f' width regs pipe cells wires groups s)).
        - symmetry. exact (f_equal snd E).
        - exact (IHctrl width regs pipe cells wires groups s Hnopipe). }
      subst p.
      rewrite (IHsteps width r pipe cells wires groups rest Hnopipe).
      reflexivity.
  - intros width regs pipe cells wires groups c Hnopipe. cbn [exec_control]. destruct c as [steps | g | cond tb fb].
    + apply (IHsteps width regs pipe cells wires groups steps Hnopipe).
    + destruct (group_r_in f' width regs pipe cells wires groups g) as [[reg v] | ].
      * reflexivity.
      * destruct (find_group g groups) as [conns | ] eqn:Efg.
        -- destruct (find_pipe_in conns) as [y | ] eqn:Efp.
           ++ specialize (Hnopipe g conns (find_group_In g groups conns Efg)). rewrite Efp in Hnopipe. discriminate.
           ++ reflexivity.
        -- reflexivity.
    + destruct (Nat.eqb (eval_rhs f' width regs pipe cells wires cond) 0);
        [ apply (IHctrl width regs pipe cells wires groups fb Hnopipe)
        | apply (IHctrl width regs pipe cells wires groups tb Hnopipe) ].
Qed.

Lemma exec_control_snd : forall f width regs pipe cells wires groups c,
  (forall g0 conns, In (calyx_Group g0 conns) groups -> find_pipe_in conns = None) ->
  snd (exec_control f width regs pipe cells wires groups c) = pipe.
Proof. intros. apply (proj2 (exec_steps_control_snd f) width regs pipe cells wires groups c H). Qed.

Lemma exec_steps_snd : forall f width regs pipe cells wires groups steps,
  (forall g0 conns, In (calyx_Group g0 conns) groups -> find_pipe_in conns = None) ->
  snd (exec_steps f width regs pipe cells wires groups steps) = pipe.
Proof. intros. apply (proj1 (exec_steps_control_snd f) width regs pipe cells wires groups steps H). Qed.

Lemma exec_control_enable_fst : forall f width regs pipe cells wires groups g,
  fst (exec_control (S f) width regs pipe cells wires groups (calyx_Enable g)) =
  match group_r_in f width regs pipe cells wires groups g with
  | Some (reg, v) => reg_update regs reg v
  | None => regs
  end.
Proof.
  intros. cbn [exec_control fst].
  destruct (group_r_in f width regs pipe cells wires groups g) as [x | ].
  - destruct x as [reg v]. reflexivity.
  - destruct (find_group g groups) as [conns | ].
    + destruct (find_pipe_in conns) as [y | ].
      * destruct y as [baserhs rrhs]. destruct baserhs as [base lrhs]. reflexivity.
      * reflexivity.
    + reflexivity.
Qed.

Lemma exec_steps_cons_fst_pipe : forall f width regs pipe cells wires groups s rest,
  (forall g0 conns, In (calyx_Group g0 conns) groups -> find_pipe_in conns = None) ->
  fst (exec_steps (S f) width regs pipe cells wires groups (s :: rest)) =
  fst (exec_steps f width (fst (exec_control f width regs pipe cells wires groups s)) pipe cells wires groups rest).
Proof.
  intros f width regs pipe cells wires groups s rest Hnopipe.
  cbn [exec_steps].
  destruct (exec_control f width regs pipe cells wires groups s) as [r p] eqn:E.
  cbn [fst].
  pose proof (f_equal snd E) as Hp. cbn [snd] in Hp.
  rewrite (exec_control_snd f width regs pipe cells wires groups s Hnopipe) in Hp.
  subst p.
  reflexivity.
Qed.

Lemma exec_steps_nil : forall fuel width regs pipe cells wires groups,
  fst (exec_steps fuel width regs pipe cells wires groups nil) = regs.
Proof. intros. destruct fuel; cbn [exec_steps]; reflexivity. Qed.

Lemma exec_control_seq_nil : forall fuel width regs pipe cells wires groups,
  fst (exec_control (S fuel) width regs pipe cells wires groups (calyx_Seq nil)) = regs.
Proof. intros. cbn [exec_control]. apply exec_steps_nil. Qed.

Lemma strip_in_app : forall s, strip_in (s ++ ".in") = s.
Proof.
  intros s. unfold strip_in. rewrite length_app. simpl. rewrite Nat.add_sub. rewrite (substring_prefix s ".in"). reflexivity.
Qed.

Lemma find_in_cons_in : forall reg rhs rest,
  find_in (cons (calyx_Conn (String.append reg ".in") rhs) rest) = Some (reg, rhs).
Proof.
  intros reg rhs rest. unfold find_in. rewrite length_app. simpl. rewrite Nat.add_sub.
  rewrite <- (Nat.add_0_r (String.length reg)).
  rewrite (substring_app reg ".in" 0 3 (Nat.le_refl 3)). simpl. rewrite strip_in_app. reflexivity.
Qed.


Lemma group_r_in_single : forall fuel width regs cells wires reg rhs gname rest,
  group_r_in fuel width regs (fun _ => 0) cells wires (cons (calyx_Group gname (cons (calyx_Conn (String.append reg ".in") rhs) rest)) nil) gname =
  Some (reg, eval_rhs fuel width regs (fun _ => 0) cells wires rhs).
Proof.
  intros. cbn [group_r_in]. rewrite (String.eqb_refl gname). rewrite find_in_cons_in. cbn. reflexivity.
Qed.

Lemma exec_steps_single : forall fuel width regs pipe cells wires groups c,
  fst (exec_steps (S fuel) width regs pipe cells wires groups (cons c nil)) = fst (exec_control fuel width regs pipe cells wires groups c).
Proof.
  intros. cbn [exec_steps].
  destruct (exec_control fuel width regs pipe cells wires groups c) as [r p].
  cbn [fst]. rewrite exec_steps_nil. reflexivity.
Qed.

Lemma exec_control_seq_single : forall fuel width regs pipe cells wires groups c,
  fst (exec_control (S (S fuel)) width regs pipe cells wires groups (calyx_Seq (cons c nil))) = fst (exec_control fuel width regs pipe cells wires groups c).
Proof.
  intros. cbn [exec_control]. apply exec_steps_single.
Qed.

Lemma eval_port_wire_in : forall f width regs cells wires lhs rhs,
  cell_prim lhs cells = Some "std_wire" ->
  wire_lookup (lhs ++ ".in") wires = Some rhs ->
  eval_port (S f) width regs (fun _ => 0) cells wires (lhs ++ ".out") = eval_rhs f width regs (fun _ => 0) cells wires rhs.
Proof.
  intros. unfold eval_port. rewrite (strip_out_app lhs). rewrite H. cbn. rewrite H0. fold eval_rhs. reflexivity.
Qed.



(* Cell facts for lower_expr_correct, scoped to the specific sub-expressions. *)
Fixpoint cells_ok (width : nat) (e : k_expr) (n : nat) (cells : list calyx_cell) : Prop :=
  match e with
  | KBinop op l r => cell_prim (binop_name op ++ nat_suffix n) cells = Some (binop_prim op) /\ cells_ok width l (S n) cells /\ cells_ok width r (fst (lower_expr width (S n) l)) cells
  | KUnop _ e => cell_prim ("inv" ++ nat_suffix n) cells = Some "std_not" /\ cells_ok width e (S n) cells
  | _ => True
  end.

(* Connection facts for lower_expr_correct, scoped to the specific sub-expressions
   (NOT universally quantified over the counter `m`, which would be unsatisfiable:
   a finite wire list only holds finitely many binop cells).  `conns_ok width e n wires`
   asserts that `wires` carries the .left/.right/.in connections for every binop/inv
   sub-expression of `e`, threaded through the same counter discipline as lower_expr. *)
Fixpoint conns_ok (width : nat) (e : k_expr) (n : nat) (wires : list calyx_connection) : Prop :=
  match e with
  | KBinop op l r =>
      wire_lookup ((binop_name op ++ nat_suffix n) ++ ".left") wires = Some (lower_rhs_at width (S n) l) /\
      wire_lookup ((binop_name op ++ nat_suffix n) ++ ".right") wires = Some (lower_rhs_at width (fst (lower_expr width (S n) l)) r) /\
      conns_ok width l (S n) wires /\ conns_ok width r (fst (lower_expr width (S n) l)) wires
  | KUnop _ e => wire_lookup (("inv" ++ nat_suffix n) ++ ".in") wires = Some (lower_rhs_at width (S n) e) /\ conns_ok width e (S n) wires
  | _ => True
  end.

(* Action-level scoped cell/connection facts, threaded through k_action exactly like
   lower_action (so the counter `n` advances the same way for KSeq/KIf sub-actions).
   These are the satisfiable replacements for the universal `forall op m, ...` premises. *)
Fixpoint action_cells_ok (width : nat) (a : k_action) (n : nat) (gname : string) (cells : list calyx_cell) : Prop :=
  match a with
  | KWrite _ e => cells_ok width e n cells
  | KAssign _ e => cells_ok width e n cells
  | KSeq a1 a2 => action_cells_ok width a1 n (gname ++ "a") cells /\ action_cells_ok width a2 (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") cells
  | KIf c tb fb => cells_ok width c n cells /\ action_cells_ok width tb (fst (lower_expr width n c)) (gname ++ "t") cells /\ action_cells_ok width fb (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") cells
  | _ => True
  end.

Fixpoint action_conns_ok (width : nat) (a : k_action) (n : nat) (gname : string) (wires : list calyx_connection) : Prop :=
  match a with
  | KWrite _ e => conns_ok width e n wires
  | KAssign _ e => conns_ok width e n wires
  | KSeq a1 a2 => action_conns_ok width a1 n (gname ++ "a") wires /\ action_conns_ok width a2 (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") wires
  | KIf c tb fb => conns_ok width c n wires /\ action_conns_ok width tb (fst (lower_expr width n c)) (gname ++ "t") wires /\ action_conns_ok width fb (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") wires
  | _ => True
  end.

Lemma lower_expr_correct : forall (e : k_expr), (forall fuel width n regs env cells wires,
  (forall op, In op (expr_binops e) -> binop_supported op) ->
  cells_dot_free cells = true ->
  cells_ok width e n cells ->
  (forall op, In op (expr_unops e) -> unop_supported op) ->
  closed_rhs (S fuel) width regs cells wires (lower_rhs_at width n e) ->
  conns_ok width e n wires ->
  (forall v, In v (expr_vars e) -> (forall f, f >= 2 -> closed_port f width regs cells wires (v ++ ".out"))) ->
  (forall r, In r (expr_regs e) -> (forall f, f >= 2 -> closed_port f width regs cells wires (r ++ ".out"))) ->
  (forall v, In v (expr_vars e) -> eval_port fuel width regs (fun _ => 0) cells wires (v ++ ".out") = env v) ->
  (forall r, In r (expr_regs e) -> eval_port fuel width regs (fun _ => 0) cells wires (r ++ ".out") = regs r) ->
  eval_rhs (S fuel) width regs (fun _ => 0) cells wires (lower_rhs_at width n e) = eval_expr width regs env e).
Proof.
  induction e as [v | v | r | op l IHl r IHr | op e IHe | what]; intros fuel width n regs env cells wires Hb Hdot Hcells Hus Hcl Hconns Hclvar Hregvar Hev Hreg.
  - simpl. reflexivity.
  - simpl. apply (Hev v). simpl. left. reflexivity.
  - simpl. apply (Hreg r). simpl. left. reflexivity.
  - cbn [lower_expr]. destruct (lower_expr width (S n) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd].
    destruct Hconns as [Hwl [Hwr [Hconn_l Hconn_r]]].
    unfold lower_rhs_at in Hwl. rewrite El in Hwl. cbn [fst snd] in Hwl.
    unfold lower_rhs_at in Hwr. rewrite El in Hwr. cbn [fst] in Hwr. rewrite Er in Hwr. cbn [fst snd] in Hwr.
    rewrite El in Hconn_r. cbn [fst] in Hconn_r.
    simpl in Hcells. destruct Hcells as [Hcell_n [Hcells_l Hcells_r]].
    rewrite El in Hcells_r. cbn [fst] in Hcells_r.
    pose proof Hcl as Htmp.
    unfold lower_rhs_at in Htmp. cbn [lower_expr] in Htmp.
    rewrite El, Er in Htmp. cbn [fst snd] in Htmp.
    case fuel as [|f]; [simpl in Htmp; exfalso; exact Htmp |].
    case f as [|f']; [simpl in Htmp; rewrite (string_app_assoc (binop_name op) (nat_suffix n) ".out") in Htmp; exfalso; apply (closed_port_binop_lt_false op n width regs cells wires Htmp Hcell_n) |].
    unfold lower_rhs_at. cbn [lower_expr]. rewrite El, Er. cbn [fst snd].
    change (eval_port (S (S f')) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".out") = eval_expr width regs env (KBinop op l r)).
    rewrite (eval_port_binop_char (S f') width regs cells wires (binop_name op ++ nat_suffix n)).
    specialize (closed_port_binop_char (S f') width regs cells wires (binop_name op ++ nat_suffix n) Htmp) as Hcl_char.
    destruct (cell_prim (binop_name op ++ nat_suffix n) cells) as [prim|] eqn:Hcp.
    * injection Hcell_n as Hprim. symmetry in Hprim.
destruct (String.eqb prim "std_add") eqn:Eadd.
+ rewrite <- Hprim in Eadd.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Eadd; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Eadd; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
++ rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  change (Nat.modulo (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left") + eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) (Nat.pow 2 width) = Nat.modulo (eval_expr width regs env l + eval_expr width regs env r) (Nat.pow 2 width)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
++ rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  change (Nat.modulo (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left") + eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) (Nat.pow 2 width) = Nat.modulo (eval_expr width regs env l + eval_expr width regs env r) (Nat.pow 2 width)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
+ destruct (String.eqb prim "std_sub") eqn:Esub.
++ rewrite <- Hprim in Esub.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Esub; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Esub; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
+++ rewrite <- Hprim in Eadd.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd. rewrite Esub.
  change (Nat.modulo (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left") + Nat.pow 2 width - eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) (Nat.pow 2 width) = Nat.modulo (eval_expr width regs env l + Nat.pow 2 width - eval_expr width regs env r) (Nat.pow 2 width)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
+++ rewrite <- Hprim in Eadd.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  rewrite Esub.
  change (Nat.modulo (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left") + Nat.pow 2 width - eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) (Nat.pow 2 width) = Nat.modulo (eval_expr width regs env l + Nat.pow 2 width - eval_expr width regs env r) (Nat.pow 2 width)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
++ destruct (String.eqb prim "std_and") eqn:Eand.
+++ rewrite <- Hprim in Eand.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Eand; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Eand; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
++++ rewrite <- Hprim in Eadd. rewrite <- Hprim in Esub.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd. rewrite Esub. rewrite Eand.
  change (Nat.land (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) = Nat.land (eval_expr width regs env l) (eval_expr width regs env r)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
++++ rewrite <- Hprim in Eadd.
  rewrite <- Hprim in Esub.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  rewrite Esub.
  rewrite Eand.
  change (Nat.land (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) = Nat.land (eval_expr width regs env l) (eval_expr width regs env r)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
+++ destruct (String.eqb prim "std_or") eqn:Eor.
++++ rewrite <- Hprim in Eor.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Eor; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Eor; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
+++++ rewrite <- Hprim in Eadd. rewrite <- Hprim in Esub. rewrite <- Hprim in Eand.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd. rewrite Esub. rewrite Eand. rewrite Eor.
  change (Nat.lor (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) = Nat.lor (eval_expr width regs env l) (eval_expr width regs env r)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
+++++ rewrite <- Hprim in Eadd.
  rewrite <- Hprim in Esub.
  rewrite <- Hprim in Eand.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  rewrite Esub.
  rewrite Eand.
  rewrite Eor.
  change (Nat.lor (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) = Nat.lor (eval_expr width regs env l) (eval_expr width regs env r)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
++++ destruct (String.eqb prim "std_xor") eqn:Exor.
+++++ rewrite <- Hprim in Exor.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Exor; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Exor; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
++++++ rewrite <- Hprim in Eadd. rewrite <- Hprim in Esub. rewrite <- Hprim in Eand. rewrite <- Hprim in Eor.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd. rewrite Esub. rewrite Eand. rewrite Eor. rewrite Exor.
  change (Nat.lxor (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) = Nat.lxor (eval_expr width regs env l) (eval_expr width regs env r)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
++++++ rewrite <- Hprim in Eadd.
  rewrite <- Hprim in Esub.
  rewrite <- Hprim in Eand.
  rewrite <- Hprim in Eor.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  rewrite Esub.
  rewrite Eand.
  rewrite Eor.
  rewrite Exor.
  change (Nat.lxor (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) = Nat.lxor (eval_expr width regs env l) (eval_expr width regs env r)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
+++++ destruct (String.eqb prim "std_eq") eqn:Eeq.
++++++ rewrite <- Hprim in Eeq.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Eeq; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Eeq; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
+++++++ rewrite <- Hprim in Eadd. rewrite <- Hprim in Esub. rewrite <- Hprim in Eand. rewrite <- Hprim in Eor. rewrite <- Hprim in Exor.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd. rewrite Esub. rewrite Eand. rewrite Eor. rewrite Exor. rewrite Eeq.
  change ((if Nat.eqb (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) then 1 else 0) = (if Nat.eqb (eval_expr width regs env l) (eval_expr width regs env r) then 1 else 0)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
+++++++ rewrite <- Hprim in Eadd.
  rewrite <- Hprim in Esub.
  rewrite <- Hprim in Eand.
  rewrite <- Hprim in Eor.
  rewrite <- Hprim in Exor.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  rewrite Esub.
  rewrite Eand.
  rewrite Eor.
  rewrite Exor.
  rewrite Eeq.
  change ((if Nat.eqb (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) then 1 else 0) = (if Nat.eqb (eval_expr width regs env l) (eval_expr width regs env r) then 1 else 0)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
++++++ destruct (String.eqb prim "std_lsh") eqn:Elsh.
+++++++ rewrite <- Hprim in Elsh.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Elsh; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Elsh; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
++++++++ rewrite <- Hprim in Eadd. rewrite <- Hprim in Esub. rewrite <- Hprim in Eand. rewrite <- Hprim in Eor. rewrite <- Hprim in Exor. rewrite <- Hprim in Eeq.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd. rewrite Esub. rewrite Eand. rewrite Eor. rewrite Exor. rewrite Eeq. rewrite Elsh.
  change (Nat.modulo (Nat.shiftl (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right"))) (Nat.pow 2 width) = Nat.modulo (Nat.shiftl (eval_expr width regs env l) (eval_expr width regs env r)) (Nat.pow 2 width)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
++++++++ rewrite <- Hprim in Eadd.
  rewrite <- Hprim in Esub.
  rewrite <- Hprim in Eand.
  rewrite <- Hprim in Eor.
  rewrite <- Hprim in Exor.
  rewrite <- Hprim in Eeq.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  rewrite Esub.
  rewrite Eand.
  rewrite Eor.
  rewrite Exor.
  rewrite Eeq.
  rewrite Elsh.
  change (Nat.modulo (Nat.shiftl (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right"))) (Nat.pow 2 width) = Nat.modulo (Nat.shiftl (eval_expr width regs env l) (eval_expr width regs env r)) (Nat.pow 2 width)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
+++++++ destruct (String.eqb prim "std_rsh") eqn:Ersh.
++++++++ rewrite <- Hprim in Ersh.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Ersh; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Ersh; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
+++++++++ rewrite <- Hprim in Eadd. rewrite <- Hprim in Esub. rewrite <- Hprim in Eand. rewrite <- Hprim in Eor. rewrite <- Hprim in Exor. rewrite <- Hprim in Eeq. rewrite <- Hprim in Elsh.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd. rewrite Esub. rewrite Eand. rewrite Eor. rewrite Exor. rewrite Eeq. rewrite Elsh. rewrite Ersh.
  change (Nat.shiftr (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) = Nat.shiftr (eval_expr width regs env l) (eval_expr width regs env r)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
+++++++++ rewrite <- Hprim in Eadd.
  rewrite <- Hprim in Esub.
  rewrite <- Hprim in Eand.
  rewrite <- Hprim in Eor.
  rewrite <- Hprim in Exor.
  rewrite <- Hprim in Eeq.
  rewrite <- Hprim in Elsh.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  rewrite Esub.
  rewrite Eand.
  rewrite Eor.
  rewrite Exor.
  rewrite Eeq.
  rewrite Elsh.
  rewrite Ersh.
  change (Nat.shiftr (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) = Nat.shiftr (eval_expr width regs env l) (eval_expr width regs env r)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
++++++++ destruct (String.eqb prim "std_lt") eqn:Elt.
+++++++++ rewrite <- Hprim in Elt.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Elt; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Elt; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
++++++++++ rewrite <- Hprim in Eadd. rewrite <- Hprim in Esub. rewrite <- Hprim in Eand. rewrite <- Hprim in Eor. rewrite <- Hprim in Exor. rewrite <- Hprim in Eeq. rewrite <- Hprim in Elsh. rewrite <- Hprim in Ersh.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd. rewrite Esub. rewrite Eand. rewrite Eor. rewrite Exor. rewrite Eeq. rewrite Elsh. rewrite Ersh. rewrite Elt.
  change ((if Nat.ltb (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) then 1 else 0) = (if Nat.ltb (eval_expr width regs env l) (eval_expr width regs env r) then 1 else 0)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
++++++++++ rewrite <- Hprim in Eadd.
  rewrite <- Hprim in Esub.
  rewrite <- Hprim in Eand.
  rewrite <- Hprim in Eor.
  rewrite <- Hprim in Exor.
  rewrite <- Hprim in Eeq.
  rewrite <- Hprim in Elsh.
  rewrite <- Hprim in Ersh.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  rewrite Esub.
  rewrite Eand.
  rewrite Eor.
  rewrite Exor.
  rewrite Eeq.
  rewrite Elsh.
  rewrite Ersh.
  rewrite Elt.
  change ((if Nat.ltb (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) then 1 else 0) = (if Nat.ltb (eval_expr width regs env l) (eval_expr width regs env r) then 1 else 0)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
+++++++++ destruct (String.eqb prim "std_le") eqn:Ele.
++++++++++ rewrite <- Hprim in Ele.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Ele; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Ele; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
+++++++++++ rewrite <- Hprim in Eadd. rewrite <- Hprim in Esub. rewrite <- Hprim in Eand. rewrite <- Hprim in Eor. rewrite <- Hprim in Exor. rewrite <- Hprim in Eeq. rewrite <- Hprim in Elsh. rewrite <- Hprim in Ersh. rewrite <- Hprim in Elt.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd. rewrite Esub. rewrite Eand. rewrite Eor. rewrite Exor. rewrite Eeq. rewrite Elsh. rewrite Ersh. rewrite Elt. rewrite Ele.
  change ((if Nat.leb (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) then 1 else 0) = (if Nat.leb (eval_expr width regs env l) (eval_expr width regs env r) then 1 else 0)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
+++++++++++ rewrite <- Hprim in Eadd.
  rewrite <- Hprim in Esub.
  rewrite <- Hprim in Eand.
  rewrite <- Hprim in Eor.
  rewrite <- Hprim in Exor.
  rewrite <- Hprim in Eeq.
  rewrite <- Hprim in Elsh.
  rewrite <- Hprim in Ersh.
  rewrite <- Hprim in Elt.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  rewrite Esub.
  rewrite Eand.
  rewrite Eor.
  rewrite Exor.
  rewrite Eeq.
  rewrite Elsh.
  rewrite Ersh.
  rewrite Elt.
  rewrite Ele.
  change ((if Nat.leb (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) then 1 else 0) = (if Nat.leb (eval_expr width regs env l) (eval_expr width regs env r) then 1 else 0)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
++++++++++ destruct (String.eqb prim "std_gt") eqn:Egt.
+++++++++++ rewrite <- Hprim in Egt.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Egt; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Egt; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
++++++++++++ rewrite <- Hprim in Eadd. rewrite <- Hprim in Esub. rewrite <- Hprim in Eand. rewrite <- Hprim in Eor. rewrite <- Hprim in Exor. rewrite <- Hprim in Eeq. rewrite <- Hprim in Elsh. rewrite <- Hprim in Ersh. rewrite <- Hprim in Elt. rewrite <- Hprim in Ele.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd. rewrite Esub. rewrite Eand. rewrite Eor. rewrite Exor. rewrite Eeq. rewrite Elsh. rewrite Ersh. rewrite Elt. rewrite Ele. rewrite Egt.
  change ((if Nat.ltb (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) then 1 else 0) = (if Nat.ltb (eval_expr width regs env r) (eval_expr width regs env l) then 1 else 0)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
++++++++++++ rewrite <- Hprim in Eadd.
  rewrite <- Hprim in Esub.
  rewrite <- Hprim in Eand.
  rewrite <- Hprim in Eor.
  rewrite <- Hprim in Exor.
  rewrite <- Hprim in Eeq.
  rewrite <- Hprim in Elsh.
  rewrite <- Hprim in Ersh.
  rewrite <- Hprim in Elt. rewrite <- Hprim in Ele.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  rewrite Esub.
  rewrite Eand.
  rewrite Eor.
  rewrite Exor.
  rewrite Eeq.
  rewrite Elsh.
  rewrite Ersh.
  rewrite Elt.
  rewrite Ele.
  rewrite Egt.
  change ((if Nat.ltb (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) then 1 else 0) = (if Nat.ltb (eval_expr width regs env r) (eval_expr width regs env l) then 1 else 0)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
+++++++++++ destruct (String.eqb prim "std_ge") eqn:Ege.
++++++++++++ rewrite <- Hprim in Ege.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Ege; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Ege; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
+++++++++++++ rewrite <- Hprim in Eadd. rewrite <- Hprim in Esub. rewrite <- Hprim in Eand. rewrite <- Hprim in Eor. rewrite <- Hprim in Exor. rewrite <- Hprim in Eeq. rewrite <- Hprim in Elsh. rewrite <- Hprim in Ersh. rewrite <- Hprim in Elt. rewrite <- Hprim in Ele. rewrite <- Hprim in Egt.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd. rewrite Esub. rewrite Eand. rewrite Eor. rewrite Exor. rewrite Eeq. rewrite Elsh. rewrite Ersh. rewrite Elt. rewrite Ele. rewrite Egt. rewrite Ege.
  change ((if Nat.leb (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) then 1 else 0) = (if Nat.leb (eval_expr width regs env r) (eval_expr width regs env l) then 1 else 0)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
+++++++++++++ rewrite <- Hprim in Eadd.
  rewrite <- Hprim in Esub.
  rewrite <- Hprim in Eand.
  rewrite <- Hprim in Eor.
  rewrite <- Hprim in Exor.
  rewrite <- Hprim in Eeq.
  rewrite <- Hprim in Elsh.
  rewrite <- Hprim in Ersh.
  rewrite <- Hprim in Elt. rewrite <- Hprim in Ele. rewrite <- Hprim in Egt.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  rewrite Esub.
  rewrite Eand.
  rewrite Eor.
  rewrite Exor.
  rewrite Eeq.
  rewrite Elsh.
  rewrite Ersh.
  rewrite Elt.
  rewrite Ele.
  rewrite Egt.
  rewrite Ege.
  change ((if Nat.leb (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) then 1 else 0) = (if Nat.leb (eval_expr width regs env r) (eval_expr width regs env l) then 1 else 0)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
++++++++++++ destruct (String.eqb prim "std_neq") eqn:Eneq.
+++++++++++++ rewrite <- Hprim in Eneq.
destruct (String.eqb prim "std_reg") eqn:Ereg; [exfalso; apply String.eqb_eq in Ereg; apply String.eqb_eq in Eneq; congruence | destruct (String.eqb prim "std_mult_pipe") eqn:Epipe; [exfalso; apply String.eqb_eq in Epipe; apply String.eqb_eq in Eneq; congruence | destruct Hcl_char as [Hlcl Hrcl]]].
case f' as [|f'']; [exfalso; apply (closed_port_1_conn_false width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) |].
case f'' as [|f'''].
++++++++++++++ rewrite <- Hprim in Eadd. rewrite <- Hprim in Esub. rewrite <- Hprim in Eand. rewrite <- Hprim in Eor. rewrite <- Hprim in Exor. rewrite <- Hprim in Eeq. rewrite <- Hprim in Elsh. rewrite <- Hprim in Ersh. rewrite <- Hprim in Elt. rewrite <- Hprim in Ele. rewrite <- Hprim in Egt. rewrite <- Hprim in Ege.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd. rewrite Esub. rewrite Eand. rewrite Eor. rewrite Exor. rewrite Eeq. rewrite Elsh. rewrite Ersh. rewrite Elt. rewrite Ele. rewrite Egt. rewrite Ege. rewrite Eneq.
  change ((if Nat.eqb (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port 2 width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) then 0 else 1) = (if Nat.eqb (eval_expr width regs env l) (eval_expr width regs env r) then 0 else 1)).
  rewrite (eval_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right 1 width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct rl as [s | w v]; destruct rr as [s' | w' v']; [exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s) in Hlconn; exact Hlconn | exfalso; rewrite (closed_rhs_1_sig_false width regs cells wires s') in Hrconn; exact Hrconn | simpl; rewrite (lower_expr_const_eval width (S n) l n1 cl ccl w v regs env El); rewrite (lower_expr_const_eval width n1 r n2 cr ccr w' v' regs env Er); reflexivity].
++++++++++++++ rewrite <- Hprim in Eadd.
  rewrite <- Hprim in Esub.
  rewrite <- Hprim in Eand.
  rewrite <- Hprim in Eor.
  rewrite <- Hprim in Exor.
  rewrite <- Hprim in Eeq.
  rewrite <- Hprim in Elsh.
  rewrite <- Hprim in Ersh.
  rewrite <- Hprim in Elt. rewrite <- Hprim in Ele. rewrite <- Hprim in Egt. rewrite <- Hprim in Ege.
  rewrite (eval_expr_binop_prim op width regs env l r (Hb op (in_expr_binops_self op l r))).
  rewrite Eadd.
  rewrite Esub.
  rewrite Eand.
  rewrite Eor.
  rewrite Exor.
  rewrite Eeq.
  rewrite Elsh.
  rewrite Ersh.
  rewrite Elt.
  rewrite Ele.
  rewrite Egt.
  rewrite Ege.
  rewrite Eneq.
  change ((if Nat.eqb (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".left")) (eval_port (S (S (S f'''))) width regs (fun _ => 0) cells wires ((binop_name op ++ nat_suffix n) ++ ".right")) then 0 else 1) = (if Nat.eqb (eval_expr width regs env l) (eval_expr width regs env r) then 0 else 1)).
  rewrite (eval_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rl (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hwl).
  rewrite (eval_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) rr (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hwr).
  pose proof (closed_port_conn_left (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot) Hlcl) as Hlconn.
  pose proof (closed_port_conn_right (S (S f''')) width regs cells wires (binop_name op ++ nat_suffix n) (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot) Hrcl) as Hrconn.
  rewrite Hwl in Hlconn. rewrite Hwr in Hrconn. cbn [wire_lookup] in Hlconn, Hrconn.
  destruct (eval_mono (S f''')) as [Em_rhs Em_port].
  rewrite (Em_rhs width regs cells wires rl Hlconn).
  rewrite (Em_rhs width regs cells wires rr Hrconn).
  destruct (closed_mono (S (S f'''))) as [Cm_rhs Cm_port].
  specialize (IHl (S (S f''')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_l op op0 l r Hin)) Hdot Hcells_l (fun op0 Hin => Hus op0 (in_expr_unops_l op op0 l r Hin))) as IHl_spec.
  unfold lower_rhs_at in IHl_spec. rewrite El in IHl_spec. cbn [fst snd] in IHl_spec.
  specialize (IHr (S (S f''')) width n1 regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_r op op0 l r Hin)) Hdot Hcells_r (fun op0 Hin => Hus op0 (in_expr_unops_r op op0 l r Hin))) as IHr_spec.
  unfold lower_rhs_at in IHr_spec. rewrite Er in IHr_spec. cbn [fst snd] in IHr_spec.
  rewrite (IHl_spec (Cm_rhs width regs cells wires rl Hlconn) Hconn_l
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_introl Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl Hr))))).
  rewrite (IHr_spec (Cm_rhs width regs cells wires rr Hrconn) Hconn_r
    (fun v Hv => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)))
    (fun r0 Hr => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)))
    (fun v Hv => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (v ++ ".out") (Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hev v (in_or_app (expr_vars l) (expr_vars r) v (or_intror Hv))))
    (fun r0 Hr => eq_trans (eval_port_mono2 (S (S f''')) width regs cells wires (r0 ++ ".out") (Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr)) (S (S f''')) (le_n_S (S 0) (S f''') (le_n_S 0 f''' (Nat.le_0_l f'''))))) (Hreg r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror Hr))))).
  reflexivity.
+++++++++++++ exfalso. symmetry in Hprim. apply (binop_prim_supported_neq_false op prim (Hb op (in_expr_binops_self op l r)) Hprim Eadd Esub Eand Eor Exor Eeq Elsh Ersh Elt Ele Egt Ege Eneq).
    * discriminate.
  - cbn [lower_expr]. destruct (lower_expr width (S n) e) as [n1 [[cs rhs] ccs]] eqn:Ee. cbn [fst snd].
    assert (Hlra : lower_rhs_at width (S n) e = rhs) by (apply (lower_rhs_at_Ee width (S n) e n1 cs rhs ccs Ee)).
    destruct Hconns as [Hconn_in_n Hconn_e]. rewrite Hlra in Hconn_in_n.
    simpl in Hcells. destruct Hcells as [Hunop_n Hcells_e].
    pose proof Hcl as Htmp.
    unfold lower_rhs_at in Htmp. cbn [lower_expr] in Htmp. rewrite Ee in Htmp. cbn [fst snd] in Htmp.
    case fuel as [|f]; [simpl in Htmp; exfalso; exact Htmp |].
    case f as [|f']; [exfalso; rewrite (closed_rhs_2_unop_false width regs cells wires ("inv" ++ nat_suffix n) rhs Hunop_n Hconn_in_n) in Htmp; exact Htmp |].
    unfold lower_rhs_at. cbn [lower_expr]. rewrite Ee. cbn [fst snd].
    destruct (String.eqb op "not") eqn:Enot; [ | exfalso; unfold unop_supported in Hus; specialize (Hus op (in_expr_unops_self op e)) as Hnot; rewrite Hnot in Enot; simpl in Enot; congruence ].
    case f' as [|f'']; [change (eval_port 2 width regs (fun _ => 0) cells wires (("inv" ++ nat_suffix n) ++ ".out") = eval_expr width regs env (KUnop op e)); rewrite (eval_port_conn_in 1 width regs cells wires ("inv" ++ nat_suffix n) rhs Hunop_n Hconn_in_n); cbn [eval_expr]; rewrite Enot; rewrite (closed_rhs_3_unop_in width regs cells wires ("inv" ++ nat_suffix n) Hunop_n) in Htmp; rewrite Hconn_in_n in Htmp; simpl in Htmp; destruct rhs as [s | w v]; [exfalso; exact Htmp | simpl; rewrite (lower_expr_const_eval width (S n) e n1 cs ccs w v regs env Ee); reflexivity] | change (eval_port (S (S (S f''))) width regs (fun _ => 0) cells wires (("inv" ++ nat_suffix n) ++ ".out") = eval_expr width regs env (KUnop op e))].
    cbn [eval_expr]. rewrite Enot.
    rewrite (eval_port_conn_in (S (S f'')) width regs cells wires ("inv" ++ nat_suffix n) rhs Hunop_n Hconn_in_n).
    pose proof (closed_port_conn_in (S (S f'')) width regs cells wires ("inv" ++ nat_suffix n) Hunop_n Htmp) as Hconn.
    rewrite Hconn_in_n in Hconn. simpl in Hconn.
    destruct (eval_mono (S f'')) as [Em_rhs Em_port].
    rewrite (Em_rhs width regs cells wires rhs Hconn).
    destruct (closed_mono (S (S f''))) as [Cm_rhs Cm_port].
    specialize (IHe (S (S f'')) width (S n) regs env cells wires (fun op0 Hin => Hb op0 (in_expr_binops_unop op op0 e Hin)) Hdot Hcells_e (fun op0 Hin => Hus op0 (in_expr_unops_unop op op0 e Hin))) as IHe_spec.
    unfold lower_rhs_at in IHe_spec. rewrite Ee in IHe_spec. cbn [fst snd] in IHe_spec.
    rewrite (expr_vars_unop op e) in Hclvar, Hev. rewrite (expr_regs_unop op e) in Hregvar, Hreg.
    rewrite (IHe_spec (Cm_rhs width regs cells wires rhs Hconn) Hconn_e
      (fun v Hv => Hclvar v Hv)
      (fun r0 Hr => Hregvar r0 Hr)
      (fun v Hv => eq_trans (Em_port width regs cells wires (v ++ ".out") (Hclvar v Hv (S (S f'')) (le_n_S (S 0) (S f'') (le_n_S 0 f'' (Nat.le_0_l f''))))) (Hev v Hv))
      (fun r0 Hr => eq_trans (Em_port width regs cells wires (r0 ++ ".out") (Hregvar r0 Hr (S (S f'')) (le_n_S (S 0) (S f'') (le_n_S 0 f'' (Nat.le_0_l f''))))) (Hreg r0 Hr))).
    reflexivity.
  - simpl. reflexivity.
Qed.

Lemma lower_expr_correct_hi : forall fuel width n regs env cells wires e,
  (4 <= fuel) ->
  cells_dot_free cells = true ->
  (forall op, In op (expr_binops e) -> binop_supported op) ->
  cells_ok width e n cells ->
  (forall op, In op (expr_unops e) -> unop_supported op) ->
  conns_ok width e n wires ->
  closed_rhs (S (fuel - 2)) width regs cells wires (lower_rhs_at width n e) ->
  (forall v, In v (expr_vars e) -> forall f, f >= 2 -> closed_port f width regs cells wires (v ++ ".out")) ->
  (forall r, In r (expr_regs e) -> forall f, f >= 2 -> closed_port f width regs cells wires (r ++ ".out")) ->
  (forall v, In v (expr_vars e) -> eval_port (fuel - 2) width regs (fun _ => 0) cells wires (v ++ ".out") = env v) ->
  (forall r, In r (expr_regs e) -> eval_port (fuel - 2) width regs (fun _ => 0) cells wires (r ++ ".out") = regs r) ->
  eval_rhs (S fuel) width regs (fun _ => 0) cells wires (lower_rhs_at width n e) = eval_expr width regs env e.
Proof.
  intros fuel width n regs env cells wires e Hge Hdot Hb Hcells Hus Hconns Hcl Hclvar Hregvar Hev Hreg.
  replace (S (fuel - 2)) with (fuel - 1) in Hcl by lia.
  apply (lower_expr_correct e fuel width n regs env cells wires Hb Hdot Hcells Hus).
  - destruct (closed_mono (fuel - 1)) as [Cm1 _]. destruct (closed_mono fuel) as [Cm2 _].
    assert (Hmid : closed_rhs fuel width regs cells wires (lower_rhs_at width n e)).
    { replace fuel with (S (fuel - 1)) by lia. exact (Cm1 width regs cells wires (lower_rhs_at width n e) Hcl). }
    exact (Cm2 width regs cells wires (lower_rhs_at width n e) Hmid).
  - exact Hconns.
  - exact Hclvar.
  - exact Hregvar.
  - intros v Hv. transitivity (eval_port (fuel - 2) width regs (fun _ => 0) cells wires (v ++ ".out")).
    + symmetry.
      replace (eval_port fuel width regs (fun _ => 0) cells wires (v ++ ".out")) with (eval_port (S (S (fuel - 2))) width regs (fun _ => 0) cells wires (v ++ ".out")).
      * apply (eval_port_mono2 (fuel - 2) width regs cells wires (v ++ ".out") (Hclvar v Hv (fuel - 2) ltac:(lia))).
      * f_equal. lia.
    + exact (Hev v Hv).
  - intros r Hr. transitivity (eval_port (fuel - 2) width regs (fun _ => 0) cells wires (r ++ ".out")).
    + symmetry.
      replace (eval_port fuel width regs (fun _ => 0) cells wires (r ++ ".out")) with (eval_port (S (S (fuel - 2))) width regs (fun _ => 0) cells wires (r ++ ".out")).
      * apply (eval_port_mono2 (fuel - 2) width regs cells wires (r ++ ".out") (Hregvar r Hr (fuel - 2) ltac:(lia))).
      * f_equal. lia.
    + exact (Hreg r Hr).
Qed.

Fixpoint groups_closed (f width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (groups : list calyx_group) : Prop :=
  match groups with
  | nil => True
  | cons (calyx_Group _ conns) rest =>
      (match find_in conns with Some (_, rhs) => closed_rhs f width regs cells wires rhs | None => True end) /\ groups_closed f width regs cells wires rest
  | cons (calyx_CombGroup _ _) rest => groups_closed f width regs cells wires rest
  end.

Lemma group_r_in_mono : forall f width regs cells wires groups gname,
  (1 <= f) ->
  groups_closed f width regs cells wires groups ->
  group_r_in f width regs (fun _ => 0) cells wires groups gname = group_r_in (S f) width regs (fun _ => 0) cells wires groups gname.
Proof.
  intros f width regs cells wires groups. induction groups as [|g rest IH]; intros gname Hf Hcl.
  - reflexivity.
  - destruct g as [n conns | g'].
    + simpl in Hcl. destruct Hcl as [Hr Hclr].
      simpl. destruct (String.eqb n gname) eqn:En.
      * simpl. destruct (find_in conns) as [[reg rhs]|] eqn:F.
        -- simpl in Hr. destruct (eval_mono (f - 1)) as [Er _].
           replace f with (S (f - 1)) in Hr by lia.
           replace f with (S (f - 1)) by lia.
           f_equal. f_equal. apply (Er width regs cells wires rhs Hr).
        -- reflexivity.
      * apply (IH gname Hf Hclr).
    + simpl in Hcl. simpl. apply (IH gname Hf Hcl).
Qed.

Fixpoint control_closed_depth (d f width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (groups : list calyx_group) (c : calyx_control) : Prop :=
  match d with
  | 0 => True
  | S d' => match c with
    | calyx_Seq steps => List.Forall (control_closed_depth d' f width regs cells wires groups) steps
    | calyx_Enable _ => groups_closed f width regs cells wires groups
    | calyx_If cond tb fb => closed_rhs f width regs cells wires cond /\ control_closed_depth d' f width regs cells wires groups tb /\ control_closed_depth d' f width regs cells wires groups fb
    end
  end.

Fixpoint control_closed_depth2 (d f width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (groups : list calyx_group) (c : calyx_control) : Prop :=
  match d with
  | 0 => match c with
      | calyx_Enable _ => groups_closed f width regs cells wires groups
      | _ => False
    end
  | S d' => match c with
      | calyx_Seq steps => List.Forall (control_closed_depth2 d' f width regs cells wires groups) steps
      | calyx_Enable _ => groups_closed f width regs cells wires groups
      | calyx_If cond tb fb => closed_rhs f width regs cells wires cond /\ control_closed_depth2 d' f width regs cells wires groups tb /\ control_closed_depth2 d' f width regs cells wires groups fb
    end
  end.

Fixpoint control_len (c : calyx_control) : nat :=
  match c with
  | calyx_Seq steps => (fix go (l : list calyx_control) : nat := match l with nil => 0 | cons c' rest => control_len c' + go rest end) steps
  | calyx_Enable _ => 1
  | calyx_If _ tb fb => 1 + control_len tb + control_len fb
  end.

Fixpoint steps_len (steps : list calyx_control) : nat :=
  match steps with
  | nil => 0
  | cons c rest => control_len c + steps_len rest
  end.

Section CtlRec.
Variable P : calyx_control -> Prop.
Hypothesis HSeq : forall steps, (forall s, In s steps -> P s) -> P (calyx_Seq steps).
Hypothesis HEn : forall g, P (calyx_Enable g).
Hypothesis HIf : forall cond tb fb, P tb -> P fb -> P (calyx_If cond tb fb).
Fixpoint ctl_rec (c : calyx_control) : P c :=
  match c with
  | calyx_Seq steps => HSeq steps ((fix list_rec (l : list calyx_control) : forall s, In s l -> P s :=
      match l as l' return (forall s, In s l' -> P s) with
      | nil => fun s Hs => match Hs with end
      | cons c' rest => fun s Hs => match Hs with
          | or_introl H => eq_rect c' (fun x => P x) (ctl_rec c') s H
          | or_intror H => list_rec rest s H
          end
      end) steps)
  | calyx_Enable g => HEn g
  | calyx_If cond tb fb => HIf cond tb fb (ctl_rec tb) (ctl_rec fb)
  end.
End CtlRec.

Lemma calyx_control_rec : forall (P : calyx_control -> Prop),
  (forall steps, (forall s, In s steps -> P s) -> P (calyx_Seq steps)) ->
  (forall g, P (calyx_Enable g)) ->
  (forall cond tb fb, P tb -> P fb -> P (calyx_If cond tb fb)) ->
  forall c, P c.
Proof. intros. apply (ctl_rec P H H0 H1 c). Qed.

Fixpoint fuel_depth (c : calyx_control) : nat :=
  match c with
  | calyx_Seq steps => 1 + (fix go (l : list calyx_control) : nat :=
      match l with nil => 0 | cons c' rest => 1 + Nat.max (fuel_depth c') (go rest) end) steps
  | calyx_Enable _ => 1
  | calyx_If _ tb fb => 1 + Nat.max (fuel_depth tb) (fuel_depth fb)
  end.

Fixpoint list_fuel (steps : list calyx_control) : nat :=
  match steps with
  | nil => 0
  | cons c rest => 1 + Nat.max (fuel_depth c) (list_fuel rest)
  end.

Lemma fuel_depth_in_list_fuel : forall steps s, In s steps -> fuel_depth s <= list_fuel steps.
Proof.
  induction steps as [|c rest IH]; intros s Hs; cbn [list_fuel].
  - inversion Hs.
  - destruct Hs as [Hs | Hs]; [subst s; lia | specialize (IH s Hs); lia].
Qed.

Lemma fuel_depth_seq : forall steps, fuel_depth (calyx_Seq steps) = 1 + list_fuel steps.
Proof.
  intros steps. reflexivity.
Qed.


Lemma eval_regs_congr : forall f,
  (forall width R1 R2 cells wires rhs, (forall r, cell_prim r cells = Some "std_reg" -> R1 r = R2 r) -> eval_rhs f width R1 (fun _ => 0) cells wires rhs = eval_rhs f width R2 (fun _ => 0) cells wires rhs) /\
  (forall width R1 R2 cells wires port, (forall r, cell_prim r cells = Some "std_reg" -> R1 r = R2 r) -> eval_port f width R1 (fun _ => 0) cells wires port = eval_port f width R2 (fun _ => 0) cells wires port).
Proof.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl; reflexivity.
  - split.
    + intros width R1 R2 cells wires rhs Hn. simpl. destruct rhs as [s | w v]; simpl; [| reflexivity].
      apply (IHp width R1 R2 cells wires s Hn).
    + intros width R1 R2 cells wires port Hn. simpl.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * destruct (String.eqb prim "std_reg") eqn:E; [apply String.eqb_eq in E; subst prim; apply (Hn (strip_out port) Hcp) |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_add"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_sub"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_and"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_or"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_xor"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_eq"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_lsh"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_rsh"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_lt"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_le"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_gt"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_ge"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_neq"); [rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") Hn); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") Hn); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [rewrite (IHr width R1 R2 cells wires r Hn); reflexivity | reflexivity] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [rewrite (IHr width R1 R2 cells wires r Hn); reflexivity | reflexivity] |].
        reflexivity.
      * destruct (wire_lookup port wires) as [r|] eqn:Hw; [rewrite (IHr width R1 R2 cells wires r Hn); reflexivity |].
        destruct (wire_lookup (strip_out port ++ ".in") wires) as [r2|] eqn:Hw2; [rewrite (IHr width R1 R2 cells wires r2 Hn); reflexivity | reflexivity].
Qed.


Lemma closed_regs_irr : forall f,
  (forall width regs regs' cells wires rhs, closed_rhs f width regs cells wires rhs -> closed_rhs f width regs' cells wires rhs) /\
  (forall width regs regs' cells wires port, closed_port f width regs cells wires port -> closed_port f width regs' cells wires port).
Proof.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl in H; [exfalso; exact H | exfalso; exact H].
  - split.
    + intros width regs regs' cells wires rhs H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| exact H].
      simpl. apply (IHp width regs regs' cells wires s H).
    + intros width regs regs' cells wires port H. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in H.
      * destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
        destruct (String.eqb prim "std_add"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_sub"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_and"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_or"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_xor"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_eq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_lsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_rsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_lt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_le"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_gt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_ge"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_neq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [apply (IHr width regs regs' cells wires r H) | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; simpl in H; [apply (IHr width regs regs' cells wires r H) | exfalso; exact H] |].
        exact H.
      * destruct (wire_lookup port wires) as [r|] eqn:Hw; simpl in H; [apply (IHr width regs regs' cells wires r H) |].
        destruct (wire_lookup (strip_out port ++ ".in") wires) as [r2|] eqn:Hw2; simpl in H; [apply (IHr width regs regs' cells wires r2 H) | exfalso; exact H].
Qed.

Lemma groups_closed_regs_irr : forall f width regs regs' cells wires groups,
  groups_closed f width regs cells wires groups -> groups_closed f width regs' cells wires groups.
Proof.
  intros f width regs regs' cells wires groups. induction groups as [|g rest IH]; intros H; [exact H |].
  destruct g as [n conns | g'].
  - simpl in H. destruct H as [Hr Hrest]. simpl. split; [| apply IH; exact Hrest].
    destruct (find_in conns) as [[reg0 rhs]|] eqn:F; [simpl in Hr; destruct (closed_regs_irr f) as [Crhs Cport]; exact (Crhs width regs regs' cells wires rhs Hr) | exact Hr].
  - simpl in H. simpl. apply IH; exact H.
Qed.

Lemma ccd_regs_irr : forall d f width regs regs' cells wires groups c,
  control_closed_depth2 d f width regs cells wires groups c -> control_closed_depth2 d f width regs' cells wires groups c.
Proof.
  induction d as [|d' IH]; intros f width regs regs' cells wires groups c H.
  - simpl in H. destruct c as [steps | g | cond tb fb]; simpl; [exfalso; exact H | apply (groups_closed_regs_irr f width regs regs' cells wires groups H) | exfalso; exact H].
  - simpl in H. destruct c as [steps | g | cond tb fb]; simpl.
    + apply Forall_forall. intros x Hx. apply Forall_forall with (x := x) in H; [exact (IH f width regs regs' cells wires groups x H) | exact Hx].
    + apply (groups_closed_regs_irr f width regs regs' cells wires groups H).
    + destruct H as [Hc [Ht Hf]]. destruct (closed_regs_irr f) as [Crhs Cport]. split; [exact (Crhs width regs regs' cells wires cond Hc) | split; [exact (IH f width regs regs' cells wires groups tb Ht) | exact (IH f width regs regs' cells wires groups fb Hf)]].
Qed.

Lemma groups_closed_mono1 : forall f width regs cells wires groups, groups_closed f width regs cells wires groups -> groups_closed (S f) width regs cells wires groups.
Proof.
  intros f width regs cells wires groups. induction groups as [|g rest IH]; intros H; [exact H |].
  destruct g as [n conns | g'].
  - simpl in H. destruct H as [Hr Hrest]. simpl. split; [| apply IH; exact Hrest].
    destruct (find_in conns) as [[reg0 rhs]|] eqn:F; [simpl in Hr; destruct (closed_mono f) as [Crhs Cport]; exact (Crhs width regs cells wires rhs Hr) | exact Hr].
  - simpl in H. simpl. apply IH; exact H.
Qed.

Lemma groups_closed_mono : forall b f' width regs cells wires groups, b <= f' -> groups_closed b width regs cells wires groups -> groups_closed f' width regs cells wires groups.
Proof.
  intros b f'. induction f' as [|f'' IH]; intros width regs cells wires groups Hle H.
  - assert (b = 0) by lia. subst. exact H.
  - destruct (Nat.eq_dec b (S f'')) as [Hb | Hb]; [subst; exact H |].
    apply (groups_closed_mono1 f'' width regs cells wires groups (IH width regs cells wires groups ltac:(lia) H)).
Qed.

Lemma closed_rhs_mono : forall b f' width regs cells wires rhs, b <= f' -> closed_rhs b width regs cells wires rhs -> closed_rhs f' width regs cells wires rhs.
Proof.
  intros b f'. induction f' as [|f'' IH]; intros width regs cells wires rhs Hle H.
  - assert (b = 0) by lia. subst. exact H.
  - destruct (Nat.eq_dec b (S f'')) as [Hb | Hb]; [subst; exact H |].
    destruct (closed_mono f'') as [Crhs Cport]. exact (Crhs width regs cells wires rhs (IH width regs cells wires rhs ltac:(lia) H)).
Qed.

Lemma ccd_enable : forall d f width regs cells wires groups g, control_closed_depth2 d f width regs cells wires groups (calyx_Enable g) = groups_closed f width regs cells wires groups.
Proof. intros. destruct d; reflexivity. Qed.

Lemma exec_steps_mono : forall steps, forall (d b width : nat) (cells : list calyx_cell) (wires : list calyx_connection) (groups : list calyx_group),
  (forall g0 conns, In (calyx_Group g0 conns) groups -> find_pipe_in conns = None) ->
  (forall s, In s steps -> forall regs' f', b + d + 2 + fuel_depth s <= f' -> fst (exec_control f' width regs' (fun _ => 0) cells wires groups s) = fst (exec_control (S f') width regs' (fun _ => 0) cells wires groups s)) ->
  forall regs f, b + d + 2 + list_fuel steps <= f ->
  fst (exec_steps f width regs (fun _ => 0) cells wires groups steps) = fst (exec_steps (S f) width regs (fun _ => 0) cells wires groups steps).
Proof.
  induction steps as [|s rest IH]; intros d b width cells wires groups Hnopipe Hstep regs f Hf.
  - rewrite (exec_steps_nil f width regs (fun _ => 0) cells wires groups). rewrite (exec_steps_nil (S f) width regs (fun _ => 0) cells wires groups). reflexivity.
  - simpl in Hf. destruct f as [|f']; [lia |].
    rewrite (exec_steps_cons_fst_pipe f' width regs (fun _ => 0) cells wires groups s rest Hnopipe).
    rewrite (exec_steps_cons_fst_pipe (S f') width regs (fun _ => 0) cells wires groups s rest Hnopipe).
    rewrite (Hstep s (or_introl eq_refl) regs f' ltac:(lia)).
    rewrite (IH d b width cells wires groups Hnopipe (fun s0 Hs0 => Hstep s0 (or_intror Hs0)) (fst (exec_control (S f') width regs (fun _ => 0) cells wires groups s)) f' ltac:(lia)).
    reflexivity.
Qed.

Lemma exec_control_mono : forall c, forall (d b f width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (groups : list calyx_group),
  (forall g0 conns, In (calyx_Group g0 conns) groups -> find_pipe_in conns = None) ->
  b + d + 2 + fuel_depth c <= f -> control_closed_depth2 d b width regs cells wires groups c ->
  fst (exec_control f width regs (fun _ => 0) cells wires groups c) = fst (exec_control (S f) width regs (fun _ => 0) cells wires groups c).
Proof.
  induction c as [steps IHsteps | g | cond tb fb IHtb IHfb] using calyx_control_rec.
  - (* Seq steps *)
    intros d b f width regs cells wires groups Hnopipe Hf Hcl.
    destruct d as [|d']; [simpl in Hcl; exfalso; exact Hcl |].
    simpl in Hcl. destruct f as [|f']; [lia |]. simpl. rewrite fuel_depth_seq in Hf.
    rewrite Forall_forall in Hcl.
    rewrite (exec_steps_mono steps d' b width cells wires groups Hnopipe
      (fun s Hs regs' f'' Hf'' => IHsteps s Hs d' b f'' width regs' cells wires groups Hnopipe Hf'' (ccd_regs_irr d' b width regs regs' cells wires groups s (Hcl s Hs))) regs f' ltac:(lia)).
    reflexivity.
  - (* Enable g *)
    intros d b f width regs cells wires groups Hnopipe Hf Hcl. rewrite (ccd_enable d b width regs cells wires groups g) in Hcl.
    destruct f as [|f']; [lia |].
    rewrite (exec_control_enable_fst f' width regs (fun _ => 0) cells wires groups g).
    rewrite (exec_control_enable_fst (S f') width regs (fun _ => 0) cells wires groups g).
    rewrite (group_r_in_mono f' width regs cells wires groups g ltac:(lia) (groups_closed_mono b f' width regs cells wires groups ltac:(lia) Hcl)).
    reflexivity.
  - (* If cond tb fb *)
    intros d b f width regs cells wires groups Hnopipe Hf Hcl.
    destruct d as [|d']; [simpl in Hcl; exfalso; exact Hcl |].
    simpl in Hcl. destruct Hcl as [Hcond [Htb Hfb]].
    destruct f as [|f']; [lia |]. cbn [fuel_depth] in Hf.
    change (fst (if Nat.eqb (eval_rhs f' width regs (fun _ => 0) cells wires cond) 0 then exec_control f' width regs (fun _ => 0) cells wires groups fb else exec_control f' width regs (fun _ => 0) cells wires groups tb) =
            fst (if Nat.eqb (eval_rhs (S f') width regs (fun _ => 0) cells wires cond) 0 then exec_control (S f') width regs (fun _ => 0) cells wires groups fb else exec_control (S f') width regs (fun _ => 0) cells wires groups tb)).
    replace f' with (S (f' - 1)) by lia.
    destruct (eval_mono (f' - 1)) as [Er _].
    rewrite (Er width regs cells wires cond (closed_rhs_mono b (S (f' - 1)) width regs cells wires cond ltac:(lia) Hcond)).
    destruct (Nat.eqb (eval_rhs (S (S (f' - 1))) width regs (fun _ => 0) cells wires cond) 0);
      [rewrite (IHfb d' b (S (f' - 1)) width regs cells wires groups Hnopipe ltac:(lia) Hfb)
      | rewrite (IHtb d' b (S (f' - 1)) width regs cells wires groups Hnopipe ltac:(lia) Htb)].
    all: reflexivity.
Qed.

Lemma exec_control_mono_multi : forall c d b f width regs cells wires groups,
  (forall g0 conns, In (calyx_Group g0 conns) groups -> find_pipe_in conns = None) ->
  b + d + 2 + fuel_depth c <= f -> control_closed_depth2 d b width regs cells wires groups c -> forall f', f <= f' -> fst (exec_control f width regs (fun _ => 0) cells wires groups c) = fst (exec_control f' width regs (fun _ => 0) cells wires groups c).
Proof.
  intros c d b f width regs cells wires groups Hnopipe Hf Hcl f' Hle.
  induction f' as [|f'' IH]; [lia |].
  destruct (Nat.eq_dec f (S f'')) as [He | He].
  - subst. reflexivity.
  - transitivity (fst (exec_control f'' width regs (fun _ => 0) cells wires groups c)).
    + apply (IH ltac:(lia)).
    + apply (exec_control_mono c d b f'' width regs cells wires groups Hnopipe ltac:(lia) Hcl).
Qed.

Lemma exec_steps_app : forall steps1, forall d b steps2 f width regs cells wires groups,
  (forall g0 conns, In (calyx_Group g0 conns) groups -> find_pipe_in conns = None) ->
  b + d + 2 + list_fuel steps1 <= length steps1 ->
  (forall s, In s steps1 -> control_closed_depth2 d b width regs cells wires groups s) ->
  fst (exec_steps (length steps1 + f) width regs (fun _ => 0) cells wires groups (steps1 ++ steps2)) =
  fst (exec_steps f width (fst (exec_steps (length steps1) width regs (fun _ => 0) cells wires groups steps1)) (fun _ => 0) cells wires groups steps2).
Proof.
  induction steps1 as [|s rest IH]; intros d b steps2 f width regs cells wires groups Hnopipe Hbound Hcl.
  - simpl. reflexivity.
  - simpl in Hbound. cbn [length app Nat.add].
    rewrite (exec_steps_cons_fst_pipe (length rest + f) width regs (fun _ => 0) cells wires groups s (rest ++ steps2) Hnopipe).
    rewrite (exec_steps_cons_fst_pipe (length rest) width regs (fun _ => 0) cells wires groups s rest Hnopipe).
    rewrite (IH d b steps2 f width (fst (exec_control (length rest + f) width regs (fun _ => 0) cells wires groups s)) cells wires groups Hnopipe
      ltac:(lia) (fun s' Hs' => ccd_regs_irr d b width regs (fst (exec_control (length rest + f) width regs (fun _ => 0) cells wires groups s)) cells wires groups s' (Hcl s' (or_intror Hs')))).
    f_equal. f_equal. f_equal. f_equal. symmetry.
    apply (exec_control_mono_multi s d b (length rest) width regs cells wires groups Hnopipe ltac:(lia) (Hcl s (or_introl eq_refl)) (length rest + f) ltac:(lia)).
Qed.

Lemma group_r_in_mono_multi : forall f width regs cells wires groups gname,
  1 <= f -> groups_closed f width regs cells wires groups -> forall f', f <= f' -> group_r_in f width regs (fun _ => 0) cells wires groups gname = group_r_in f' width regs (fun _ => 0) cells wires groups gname.
Proof.
  intros f width regs cells wires groups gname Hf1 Hcl f' Hle.
  induction f' as [|f'' IH]; [assert (f = 0) by lia; subst; reflexivity |].
  destruct (Nat.eq_dec f (S f'')) as [He | He].
  - subst. reflexivity.
  - transitivity (group_r_in f'' width regs (fun _ => 0) cells wires groups gname).
    + apply (IH ltac:(lia)).
    + apply (group_r_in_mono f'' width regs cells wires groups gname ltac:(lia) (groups_closed_mono f f'' width regs cells wires groups ltac:(lia) Hcl)).
Qed.

Lemma eval_rhs_mono_multi : forall f width regs cells wires rhs,
  closed_rhs f width regs cells wires rhs -> forall f', f <= f' -> eval_rhs f width regs (fun _ => 0) cells wires rhs = eval_rhs f' width regs (fun _ => 0) cells wires rhs.
Proof.
  intros f width regs cells wires rhs Hcl f' Hle.
  induction f' as [|f'' IH]; [assert (f = 0) by lia; subst; reflexivity |].
  destruct (Nat.eq_dec f (S f'')) as [He | He].
  - subst. reflexivity.
  - destruct f'' as [|f''']; [exfalso; assert (f = 0) by lia; subst; simpl in Hcl; exact Hcl |].
    transitivity (eval_rhs (S f''') width regs (fun _ => 0) cells wires rhs).
    + apply (IH ltac:(lia)).
    + destruct (eval_mono f''') as [Er _]. apply (Er width regs cells wires rhs (closed_rhs_mono f (S f''') width regs cells wires rhs ltac:(lia) Hcl)).
Qed.

Lemma exec_control_seq_steps : forall c, forall d b f width regs cells wires groups,
  (forall g0 conns, In (calyx_Group g0 conns) groups -> find_pipe_in conns = None) ->
  b + d + 2 + fuel_depth c <= f -> control_closed_depth2 d b width regs cells wires groups c ->
  fst (exec_control (S (S f)) width regs (fun _ => 0) cells wires groups c) = fst (exec_steps (S f) width regs (fun _ => 0) cells wires groups (seq_steps c)).
Proof.
  induction c as [steps IHsteps | g | cond tb fb IHtb IHfb] using calyx_control_rec.
  - (* Seq steps *)
    intros d b f width regs cells wires groups Hnopipe Hf Hcl. simpl. reflexivity.
  - (* Enable g *)
    intros d b f width regs cells wires groups Hnopipe Hf Hcl. rewrite (ccd_enable d b width regs cells wires groups g) in Hcl.
    destruct f as [|f']; [lia |].
    rewrite (exec_control_enable_fst (S (S f')) width regs (fun _ => 0) cells wires groups g).
    cbn [seq_steps].
    rewrite (exec_steps_single (S f') width regs (fun _ => 0) cells wires groups (calyx_Enable g)).
    rewrite (exec_control_enable_fst f' width regs (fun _ => 0) cells wires groups g).
    rewrite (group_r_in_mono_multi f' width regs cells wires groups g ltac:(lia) (groups_closed_mono b f' width regs cells wires groups ltac:(lia) Hcl) (S (S f')) ltac:(lia)).
    reflexivity.
  - (* If cond tb fb *)
    intros d b f width regs cells wires groups Hnopipe Hf Hcl.
    destruct d as [|d']; [simpl in Hcl; exfalso; exact Hcl |].
    simpl in Hcl. destruct Hcl as [Hcond [Htb Hfb]].
    destruct f as [|f']; [lia |]. cbn [fuel_depth] in Hf.
    cbn [seq_steps].
    rewrite (exec_steps_single (S f') width regs (fun _ => 0) cells wires groups (calyx_If cond tb fb)).
    change (fst (if Nat.eqb (eval_rhs (S (S f')) width regs (fun _ => 0) cells wires cond) 0 then exec_control (S (S f')) width regs (fun _ => 0) cells wires groups fb else exec_control (S (S f')) width regs (fun _ => 0) cells wires groups tb) =
            fst (if Nat.eqb (eval_rhs f' width regs (fun _ => 0) cells wires cond) 0 then exec_control f' width regs (fun _ => 0) cells wires groups fb else exec_control f' width regs (fun _ => 0) cells wires groups tb)).
    rewrite (eval_rhs_mono_multi f' width regs cells wires cond (closed_rhs_mono b f' width regs cells wires cond ltac:(lia) Hcond) (S (S f')) ltac:(lia)).
    destruct (Nat.eqb (eval_rhs (S (S f')) width regs (fun _ => 0) cells wires cond) 0);
      [rewrite (exec_control_mono_multi fb d' b f' width regs cells wires groups Hnopipe ltac:(lia) Hfb (S (S f')) ltac:(lia))
      | rewrite (exec_control_mono_multi tb d' b f' width regs cells wires groups Hnopipe ltac:(lia) Htb (S (S f')) ltac:(lia))].
    all: reflexivity.
Qed.

Lemma wire_lookup_app_left : forall port w1 w2 r, wire_lookup port w2 = None -> wire_lookup port (w1 ++ w2) = Some r -> wire_lookup port w1 = Some r.
Proof.
  intros. rewrite wire_lookup_app in H0. rewrite H in H0.
  destruct (wire_lookup port w1) as [r'|] eqn:Hw1; [exact H0 | discriminate].
Qed.

Lemma wire_lookup_app_left_none : forall port w1 w2, wire_lookup port w2 = None -> wire_lookup port (w1 ++ w2) = None -> wire_lookup port w1 = None.
Proof.
  intros. rewrite wire_lookup_app in H0. rewrite H in H0. destruct (wire_lookup port w1); [discriminate | reflexivity].
Qed.

Lemma closed_wires_app_left : forall f,
  (forall width regs cells w1 w2 rhs, (forall port, wire_lookup port w2 = None) -> closed_rhs f width regs cells (w1 ++ w2) rhs -> closed_rhs f width regs cells w1 rhs) /\
  (forall width regs cells w1 w2 port, (forall p, wire_lookup p w2 = None) -> closed_port f width regs cells (w1 ++ w2) port -> closed_port f width regs cells w1 port).
Proof.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl in H0; [exfalso; exact H0 | exfalso; exact H0].
  - split.
    + intros width regs cells w1 w2 rhs Hmiss H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| exact H].
      simpl. apply (IHp width regs cells w1 w2 s Hmiss H).
    + intros width regs cells w1 w2 port Hmiss H. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in H.
      * destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
        destruct (String.eqb prim "std_add"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_sub"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_and"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_or"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_xor"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_eq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_lsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_rsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_lt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_le"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_gt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_ge"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_neq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw1; simpl in H; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in")) Hw1); apply (IHr width regs cells w1 w2 r Hmiss H) | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw2; simpl in H; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in")) Hw2); apply (IHr width regs cells w1 w2 r Hmiss H) | exfalso; exact H] |].
        exact H.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw3; simpl in H; [rewrite (wire_lookup_app_left port w1 w2 r (Hmiss port) Hw3); apply (IHr width regs cells w1 w2 r Hmiss H) |].
        rewrite (wire_lookup_app_left_none port w1 w2 (Hmiss port) Hw3).
        destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw4; simpl in H; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r2 (Hmiss (strip_out port ++ ".in")) Hw4); apply (IHr width regs cells w1 w2 r2 Hmiss H) | exfalso; exact H].
Qed.

Lemma eval_wires_app_left : forall f,
  (forall width regs cells w1 w2 rhs, (forall port, wire_lookup port w2 = None) -> eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) rhs = eval_rhs f width regs (fun _ => 0) cells w1 rhs) /\
  (forall width regs cells w1 w2 port, (forall p, wire_lookup p w2 = None) -> eval_port f width regs (fun _ => 0) cells (w1 ++ w2) port = eval_port f width regs (fun _ => 0) cells w1 port).
Proof.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl; reflexivity.
  - split.
    + intros width regs cells w1 w2 rhs Hmiss. destruct rhs as [s | w v]; simpl; [apply (IHp width regs cells w1 w2 s Hmiss) | reflexivity].
    + intros width regs cells w1 w2 port Hmiss. simpl.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_add"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_sub"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_and"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_or"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_xor"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_eq"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_lsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_rsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_lt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_le"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_gt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_ge"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_neq"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in")) Hw); f_equal; apply (IHr width regs cells w1 w2 r Hmiss) | rewrite (wire_lookup_app_left_none (strip_out port ++ ".in") w1 w2 (Hmiss (strip_out port ++ ".in")) Hw); reflexivity] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in")) Hw); apply (IHr width regs cells w1 w2 r Hmiss) | rewrite (wire_lookup_app_left_none (strip_out port ++ ".in") w1 w2 (Hmiss (strip_out port ++ ".in")) Hw); reflexivity] |].
        reflexivity.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_left port w1 w2 r (Hmiss port) Hw); apply (IHr width regs cells w1 w2 r Hmiss) |].
        rewrite (wire_lookup_app_left_none port w1 w2 (Hmiss port) Hw).
        destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw2; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r2 (Hmiss (strip_out port ++ ".in")) Hw2); apply (IHr width regs cells w1 w2 r2 Hmiss) | rewrite (wire_lookup_app_left_none (strip_out port ++ ".in") w1 w2 (Hmiss (strip_out port ++ ".in")) Hw2); reflexivity].
Qed.


Lemma groups_closed_wires_app_left : forall f width regs cells w1 w2 groups,
  (forall port, wire_lookup port w2 = None) -> groups_closed f width regs cells (w1 ++ w2) groups -> groups_closed f width regs cells w1 groups.
Proof.
  intros f width regs cells w1 w2 groups. induction groups as [|g rest IH]; intros Hmiss H; [exact H |].
  destruct g as [n conns | g'].
  - simpl in H. destruct H as [Hr Hrest]. simpl. split; [| apply (IH Hmiss Hrest)].
    destruct (find_in conns) as [[reg0 rhs]|] eqn:F; [simpl in Hr; destruct (closed_wires_app_left f) as [Crhs Cport]; exact (Crhs width regs cells w1 w2 rhs Hmiss Hr) | exact Hr].
  - simpl in H. simpl. apply (IH Hmiss H).
Qed.

Lemma ccd_wires_app_left : forall d f width regs cells w1 w2 groups c,
  (forall port, wire_lookup port w2 = None) -> control_closed_depth2 d f width regs cells (w1 ++ w2) groups c -> control_closed_depth2 d f width regs cells w1 groups c.
Proof.
  induction d as [|d' IH]; intros f width regs cells w1 w2 groups c Hmiss H.
  - simpl in H. destruct c as [steps | g | cond tb fb]; simpl; [exfalso; exact H | apply (groups_closed_wires_app_left f width regs cells w1 w2 groups Hmiss H) | exfalso; exact H].
  - simpl in H. destruct c as [steps | g | cond tb fb]; simpl.
    + apply Forall_forall. intros x Hx. apply Forall_forall with (x := x) in H; [exact (IH f width regs cells w1 w2 groups x Hmiss H) | exact Hx].
    + apply (groups_closed_wires_app_left f width regs cells w1 w2 groups Hmiss H).
    + destruct H as [Hc [Ht Hf]]. destruct (closed_wires_app_left f) as [Crhs Cport]. split; [exact (Crhs width regs cells w1 w2 cond Hmiss Hc) | split; [exact (IH f width regs cells w1 w2 groups tb Hmiss Ht) | exact (IH f width regs cells w1 w2 groups fb Hmiss Hf)]].
Qed.



Lemma lower_conns_at_Ee : forall width n e n1 cs rhs ccs,
  lower_expr width n e = (n1, (cs, rhs, ccs)) -> lower_conns_at width n e = cs.
Proof. intros. unfold lower_conns_at. rewrite H. cbn [fst snd]. reflexivity. Qed.

Lemma lower_action_counter_ge : forall width n gname a, n <= fst (lower_action width n gname a).
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros width n gname; cbn [lower_action].
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst]. pose proof (lower_expr_counter_ge width n e) as Hge; rewrite Ee in Hge; cbn [fst] in Hge; exact Hge.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst]. pose proof (lower_expr_counter_ge width n e) as Hge; rewrite Ee in Hge; cbn [fst] in Hge; exact Hge.
  - destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst].
    specialize (IHa1 width n (gname ++ "a")). rewrite Ea1 in IHa1. cbn [fst] in IHa1.
    specialize (IHa2 width n1 (gname ++ "b")). rewrite Ea2 in IHa2. cbn [fst] in IHa2. lia.
  - destruct (lower_expr width n c) as [n1 [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width n1 (gname ++ "t") tb) as [n2 [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width n2 (gname ++ "f") fb) as [n3 [[w2 g2] c2]] eqn:Ef. cbn [fst].
    specialize (IHtb width n1 (gname ++ "t")). rewrite Et in IHtb. cbn [fst] in IHtb.
    specialize (IHfb width n2 (gname ++ "f")). rewrite Ef in IHfb. cbn [fst] in IHfb.
    assert (n <= n1) as Hn1 by (pose proof (lower_expr_counter_ge width n c) as Hge; rewrite Ec in Hge; cbn [fst] in Hge; exact Hge).
    exact (Nat.le_trans n n1 n3 Hn1 (Nat.le_trans n1 n2 n3 IHtb IHfb)).
  - cbn [fst]. reflexivity.
  - cbn [fst]. reflexivity.
Qed.

Definition lower_wires2 (width base : nat) (gname : string) (a : k_action) := fst (fst (snd (lower_action width base gname a))).

Lemma lower_action_wires_dot_left_fresh : forall name width base gname a,
  (forall op' m, base <= m -> name <> binop_name op' ++ nat_suffix m) ->
  wire_lookup (name ++ ".left") (lower_wires2 width base gname a) = None.
Proof.
  intros name width base gname a. revert name width base gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros name width base gname Hname.
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). apply (lower_conns_dot_left_fresh name width base e Hname).
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). rewrite <- (lower_rhs_at_Ee width base e n1 cs rhs ccl Ee).
    rewrite (wire_lookup_app (name ++ ".left")).
    rewrite (lower_conns_dot_left_fresh name width base e Hname). simpl.
    rewrite (String_eqb_neq (lhs ++ ".in") (name ++ ".left")) by (intro H; apply (dot_left_neq_dot_in name lhs); symmetry; exact H).
    reflexivity.
  - unfold lower_wires2. cbn [lower_action].
    destruct (lower_action width base (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ha1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ha2. cbn [fst snd].
    rewrite (wire_lookup_app (name ++ ".left")).
    specialize (IHa1 name width base (gname ++ "a") Hname). unfold lower_wires2 in IHa1. rewrite Ha1 in IHa1. cbn [fst snd] in IHa1. rewrite IHa1. simpl.
    assert (base <= n1) as Hn1 by (specialize (lower_action_counter_ge width base (gname ++ "a") a1); rewrite Ha1; cbn [fst]; lia).
    specialize (IHa2 name width n1 (gname ++ "b") (fun op' m Hm => Hname op' m (Nat.le_trans base n1 m Hn1 Hm))). unfold lower_wires2 in IHa2. rewrite Ha2 in IHa2. cbn [fst snd] in IHa2. rewrite IHa2. reflexivity.
  - unfold lower_wires2. cbn [lower_action].
    destruct (lower_expr width base c) as [n1 [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width n1 (gname ++ "t") tb) as [n2 [[w1 g1] c1]] eqn:Htb.
    destruct (lower_action width n2 (gname ++ "f") fb) as [n3 [[w2 g2] c2]] eqn:Hfb. cbn [fst snd].
    rewrite (wire_lookup_app (name ++ ".left")). rewrite (wire_lookup_app (name ++ ".left")).
    rewrite <- (lower_conns_at_Ee width base c n1 gcond crhs ccells Ec). rewrite (lower_conns_dot_left_fresh name width base c Hname). simpl.
    assert (base <= n1) as Hn1 by (specialize (lower_expr_counter_ge width base c); rewrite Ec; cbn [fst]; lia).
    assert (n1 <= n2) as Hn2 by (specialize (lower_action_counter_ge width n1 (gname ++ "t") tb); rewrite Htb; cbn [fst]; lia).
    assert (n2 <= n3) as Hn3 by (specialize (lower_action_counter_ge width n2 (gname ++ "f") fb); rewrite Hfb; cbn [fst]; lia).
    specialize (IHtb name width n1 (gname ++ "t") (fun op' m Hm => Hname op' m (Nat.le_trans base n1 m Hn1 Hm))). unfold lower_wires2 in IHtb. rewrite Htb in IHtb. cbn [fst snd] in IHtb. rewrite IHtb. simpl.
    specialize (IHfb name width n2 (gname ++ "f") (fun op' m Hm => Hname op' m (Nat.le_trans base n2 m (Nat.le_trans base n1 n2 Hn1 Hn2) Hm))). unfold lower_wires2 in IHfb. rewrite Hfb in IHfb. cbn [fst snd] in IHfb. rewrite IHfb. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma lower_action_wires_dot_right_fresh : forall name width base gname a,
  (forall op' m, base <= m -> name <> binop_name op' ++ nat_suffix m) ->
  wire_lookup (name ++ ".right") (lower_wires2 width base gname a) = None.
Proof.
  intros name width base gname a. revert name width base gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros name width base gname Hname.
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). apply (lower_conns_dot_right_fresh name width base e Hname).
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). rewrite <- (lower_rhs_at_Ee width base e n1 cs rhs ccl Ee).
    rewrite (wire_lookup_app (name ++ ".right")).
    rewrite (lower_conns_dot_right_fresh name width base e Hname). simpl.
    rewrite (String_eqb_neq (lhs ++ ".in") (name ++ ".right")) by (intro H; apply (dot_right_neq_dot_in name lhs); symmetry; exact H).
    reflexivity.
  - unfold lower_wires2. cbn [lower_action].
    destruct (lower_action width base (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ha1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ha2. cbn [fst snd].
    rewrite (wire_lookup_app (name ++ ".right")).
    specialize (IHa1 name width base (gname ++ "a") Hname). unfold lower_wires2 in IHa1. rewrite Ha1 in IHa1. cbn [fst snd] in IHa1. rewrite IHa1. simpl.
    assert (base <= n1) as Hn1 by (specialize (lower_action_counter_ge width base (gname ++ "a") a1); rewrite Ha1; cbn [fst]; lia).
    specialize (IHa2 name width n1 (gname ++ "b") (fun op' m Hm => Hname op' m (Nat.le_trans base n1 m Hn1 Hm))). unfold lower_wires2 in IHa2. rewrite Ha2 in IHa2. cbn [fst snd] in IHa2. rewrite IHa2. reflexivity.
  - unfold lower_wires2. cbn [lower_action].
    destruct (lower_expr width base c) as [n1 [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width n1 (gname ++ "t") tb) as [n2 [[w1 g1] c1]] eqn:Htb.
    destruct (lower_action width n2 (gname ++ "f") fb) as [n3 [[w2 g2] c2]] eqn:Hfb. cbn [fst snd].
    rewrite (wire_lookup_app (name ++ ".right")). rewrite (wire_lookup_app (name ++ ".right")).
    rewrite <- (lower_conns_at_Ee width base c n1 gcond crhs ccells Ec). rewrite (lower_conns_dot_right_fresh name width base c Hname). simpl.
    assert (base <= n1) as Hn1 by (specialize (lower_expr_counter_ge width base c); rewrite Ec; cbn [fst]; lia).
    assert (n1 <= n2) as Hn2 by (specialize (lower_action_counter_ge width n1 (gname ++ "t") tb); rewrite Htb; cbn [fst]; lia).
    assert (n2 <= n3) as Hn3 by (specialize (lower_action_counter_ge width n2 (gname ++ "f") fb); rewrite Hfb; cbn [fst]; lia).
    specialize (IHtb name width n1 (gname ++ "t") (fun op' m Hm => Hname op' m (Nat.le_trans base n1 m Hn1 Hm))). unfold lower_wires2 in IHtb. rewrite Htb in IHtb. cbn [fst snd] in IHtb. rewrite IHtb. simpl.
    specialize (IHfb name width n2 (gname ++ "f") (fun op' m Hm => Hname op' m (Nat.le_trans base n2 m (Nat.le_trans base n1 n2 Hn1 Hn2) Hm))). unfold lower_wires2 in IHfb. rewrite Hfb in IHfb. cbn [fst snd] in IHfb. rewrite IHfb. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma lower_conns_inv_in_fresh : forall m width base e,
  m < base ->
  wire_lookup ("inv" ++ nat_suffix m ++ ".in") (lower_conns_at width base e) = None.
Proof.
  intros m w base e0 Hm. generalize dependent base. generalize dependent w.
  induction e0 as [v0 | vv | r0 | op l IHl r IHr | op e IHe | what]; intros w base Hm; simpl in *.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr w n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    cbn [fst snd].
    rewrite (wire_lookup_app ("inv" ++ nat_suffix m ++ ".in")), (wire_lookup_app ("inv" ++ nat_suffix m ++ ".in")).
    specialize (IHl w (S base) ltac:(lia)). unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
    assert (base <= n1) as Hbase_n1 by (specialize (lower_expr_counter_ge w (S base) l); rewrite El; cbn [fst snd]; lia).
    specialize (IHr w n1 ltac:(lia)). unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
    setoid_rewrite IHl. simpl. setoid_rewrite IHr. simpl.
    setoid_rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".left") ("inv" ++ nat_suffix m ++ ".in") ltac:(intro H; symmetry in H; exact (dot_in_neq_dot_left ("inv" ++ nat_suffix m) (binop_name op ++ nat_suffix base) H))).
    setoid_rewrite (String_eqb_neq ((binop_name op ++ nat_suffix base) ++ ".right") ("inv" ++ nat_suffix m ++ ".in") ltac:(intro H; symmetry in H; exact (dot_in_neq_dot_right ("inv" ++ nat_suffix m) (binop_name op ++ nat_suffix base) H))).
    reflexivity.
  - unfold lower_conns_at. cbn [lower_expr].
    destruct (lower_expr w (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd].
    rewrite (wire_lookup_app ("inv" ++ nat_suffix m ++ ".in")).
    specialize (IHe w (S base) ltac:(lia)). unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    setoid_rewrite IHe. cbn [wire_lookup].
    rewrite (String_eqb_neq (("inv" ++ nat_suffix base) ++ ".in") ("inv" ++ nat_suffix m ++ ".in"))
      by (intro H; apply (append_inj_l ("inv" ++ nat_suffix base) ("inv" ++ nat_suffix m) ".in") in H; apply (append_inj_r "inv" (nat_suffix base) (nat_suffix m)) in H; apply (nat_suffix_inj base m) in H; lia).
    reflexivity.
  - reflexivity.
Qed.

Lemma cell_prim_inj : forall name1 name2 cells p q,
  cell_prim name1 cells = Some p -> cell_prim name2 cells = Some q -> p <> q -> name1 <> name2.
Proof. intros. intro Heq. subst. congruence. Qed.

Lemma lower_action_wires_inv_in_fresh : forall m width base gname a,
  m < base -> (forall lhs, In lhs (action_names a) -> not_unop_name lhs) ->
  wire_lookup ("inv" ++ nat_suffix m ++ ".in") (lower_wires2 width base gname a) = None.
Proof.
  intros m width base gname a. revert m width base gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros m width base gname Hm Hnf.
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). apply (lower_conns_inv_in_fresh m width base e Hm).
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). rewrite <- (lower_rhs_at_Ee width base e n1 cs rhs ccl Ee).
    rewrite (wire_lookup_app ("inv" ++ nat_suffix m ++ ".in")).
    rewrite (lower_conns_inv_in_fresh m width base e Hm). simpl.
    setoid_rewrite (String_eqb_neq (lhs ++ ".in") ("inv" ++ nat_suffix m ++ ".in") ltac:(intro H; apply (Hnf lhs (or_introl eq_refl) m); exact (append_inj_l lhs ("inv" ++ nat_suffix m) ".in" H))).
    reflexivity.
  - unfold lower_wires2. cbn [lower_action].
    destruct (lower_action width base (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ha1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ha2. cbn [fst snd].
    rewrite (wire_lookup_app ("inv" ++ nat_suffix m ++ ".in")).
    assert (base <= n1) as Hn1 by (specialize (lower_action_counter_ge width base (gname ++ "a") a1); rewrite Ha1; cbn [fst]; lia).
    specialize (IHa2 m width n1 (gname ++ "b") (ltac:(lia)) (fun lhs Hl => Hnf lhs (action_names_seq_r a1 a2 lhs Hl))). unfold lower_wires2 in IHa2. rewrite Ha2 in IHa2. cbn [fst snd] in IHa2. setoid_rewrite IHa2. simpl.
    specialize (IHa1 m width base (gname ++ "a") Hm (fun lhs Hl => Hnf lhs (action_names_seq_l a1 a2 lhs Hl))). unfold lower_wires2 in IHa1. rewrite Ha1 in IHa1. cbn [fst snd] in IHa1. setoid_rewrite IHa1. reflexivity.
  - unfold lower_wires2. cbn [lower_action].
    destruct (lower_expr width base c) as [n1 [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width n1 (gname ++ "t") tb) as [n2 [[w1 g1] c1]] eqn:Htb.
    destruct (lower_action width n2 (gname ++ "f") fb) as [n3 [[w2 g2] c2]] eqn:Hfb. cbn [fst snd].
    rewrite (wire_lookup_app ("inv" ++ nat_suffix m ++ ".in")). rewrite (wire_lookup_app ("inv" ++ nat_suffix m ++ ".in")).
    rewrite <- (lower_conns_at_Ee width base c n1 gcond crhs ccells Ec). rewrite (lower_conns_inv_in_fresh m width base c Hm). simpl.
    assert (base <= n1) as Hn1 by (specialize (lower_expr_counter_ge width base c); rewrite Ec; cbn [fst]; lia).
    assert (n1 <= n2) as Hn2 by (specialize (lower_action_counter_ge width n1 (gname ++ "t") tb); rewrite Htb; cbn [fst]; lia).
    assert (n2 <= n3) as Hn3 by (specialize (lower_action_counter_ge width n2 (gname ++ "f") fb); rewrite Hfb; cbn [fst]; lia).
    specialize (IHtb m width n1 (gname ++ "t") (ltac:(lia)) (fun lhs Hl => Hnf lhs (action_names_if_t c tb fb lhs Hl))). unfold lower_wires2 in IHtb. rewrite Htb in IHtb. cbn [fst snd] in IHtb. setoid_rewrite IHtb. simpl.
    specialize (IHfb m width n2 (gname ++ "f") (ltac:(lia)) (fun lhs Hl => Hnf lhs (action_names_if_f c tb fb lhs Hl))). unfold lower_wires2 in IHfb. rewrite Hfb in IHfb. cbn [fst snd] in IHfb. setoid_rewrite IHfb. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma lower_action_wires_lhs_in_fresh : forall name width base gname a,
  not_unop_name name -> (forall lhs, name <> lhs) ->
  wire_lookup (name ++ ".in") (lower_wires2 width base gname a) = None.
Proof.
  intros name width base gname a. revert name width base gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros name width base gname Hnw Hlh.
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). apply (lower_conns_wire_fresh name width base e Hnw).
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). rewrite <- (lower_rhs_at_Ee width base e n1 cs rhs ccl Ee).
    rewrite (wire_lookup_app (name ++ ".in")).
    rewrite (lower_conns_wire_fresh name width base e Hnw). simpl.
    setoid_rewrite (String_eqb_neq (lhs ++ ".in") (name ++ ".in") ltac:(intro H; apply (Hlh lhs); symmetry; exact (append_inj_l lhs name ".in" H))).
    reflexivity.
  - unfold lower_wires2. cbn [lower_action].
    destruct (lower_action width base (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ha1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ha2. cbn [fst snd].
    rewrite (wire_lookup_app (name ++ ".in")).
    specialize (IHa2 name width n1 (gname ++ "b") Hnw Hlh). unfold lower_wires2 in IHa2. rewrite Ha2 in IHa2. cbn [fst snd] in IHa2. setoid_rewrite IHa2. simpl.
    specialize (IHa1 name width base (gname ++ "a") Hnw Hlh). unfold lower_wires2 in IHa1. rewrite Ha1 in IHa1. cbn [fst snd] in IHa1. setoid_rewrite IHa1. reflexivity.
  - unfold lower_wires2. cbn [lower_action].
    destruct (lower_expr width base c) as [n1 [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width n1 (gname ++ "t") tb) as [n2 [[w1 g1] c1]] eqn:Htb.
    destruct (lower_action width n2 (gname ++ "f") fb) as [n3 [[w2 g2] c2]] eqn:Hfb. cbn [fst snd].
    rewrite (wire_lookup_app (name ++ ".in")). rewrite (wire_lookup_app (name ++ ".in")).
    rewrite <- (lower_conns_at_Ee width base c n1 gcond crhs ccells Ec). rewrite (lower_conns_wire_fresh name width base c Hnw). simpl.
    specialize (IHtb name width n1 (gname ++ "t") Hnw Hlh). unfold lower_wires2 in IHtb. rewrite Htb in IHtb. cbn [fst snd] in IHtb. setoid_rewrite IHtb. simpl.
    specialize (IHfb name width n2 (gname ++ "f") Hnw Hlh). unfold lower_wires2 in IHfb. rewrite Hfb in IHfb. cbn [fst snd] in IHfb. setoid_rewrite IHfb. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Definition rhs_port (r : calyx_rhs) : string := match r with calyx_Sig s => s | calyx_Const _ _ => "" end.

Lemma closed_wires_app_left_P : forall f (P : string -> Prop),
  (forall port, P port -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> P (strip_out port ++ ".right")) ->
  (forall port, P port -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall width regs cells w1 w2 rhs, (forall port, P port -> wire_lookup port w2 = None) -> P (rhs_port rhs) -> closed_rhs f width regs cells (w1 ++ w2) rhs -> closed_rhs f width regs cells w1 rhs) /\
  (forall width regs cells w1 w2 port, (forall p, P p -> wire_lookup p w2 = None) -> P port -> closed_port f width regs cells (w1 ++ w2) port -> closed_port f width regs cells w1 port).
Proof.
  intros f P Pd_l Pd_r Pd_i Pd_w.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs cells w1 w2 rhs Hmiss Prh H. simpl in H. exfalso. exact H.
    + intros width regs cells w1 w2 port Hmiss Hp H. simpl in H. exfalso. exact H.
  - split.
    + intros width regs cells w1 w2 rhs Hmiss Prh H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| exact H].
      simpl. apply (IHp width regs cells w1 w2 s Hmiss Prh H).
    + intros width regs cells w1 w2 port Hmiss Hp H. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in H.
      * destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
        destruct (String.eqb prim "std_add"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_sub"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_and"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_or"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_xor"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_eq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_lsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_rsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_lt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_le"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_gt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_ge"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_neq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; simpl in H; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw); apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w1 w2 (strip_out port ++ ".in") r (Pd_i port Hp) Hw) H) | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; simpl in H; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw); apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w1 w2 (strip_out port ++ ".in") r (Pd_i port Hp) Hw) H) | exfalso; exact H] |].
        exact H.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw; simpl in H; [rewrite (wire_lookup_app_left port w1 w2 r (Hmiss port Hp) Hw); apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w1 w2 port r Hp Hw) H) |].
        rewrite (wire_lookup_app_left_none port w1 w2 (Hmiss port Hp) Hw).
        destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw2; simpl in H; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r2 (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw2); apply (IHr width regs cells w1 w2 r2 Hmiss (Pd_w w1 w2 (strip_out port ++ ".in") r2 (Pd_i port Hp) Hw2) H) | exfalso; exact H].
Qed.

Lemma eval_wires_app_left_P : forall f (P : string -> Prop),
  (forall port, P port -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> P (strip_out port ++ ".right")) ->
  (forall port, P port -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall width regs cells w1 w2 rhs, (forall port, P port -> wire_lookup port w2 = None) -> P (rhs_port rhs) -> eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) rhs = eval_rhs f width regs (fun _ => 0) cells w1 rhs) /\
  (forall width regs cells w1 w2 port, (forall p, P p -> wire_lookup p w2 = None) -> P port -> eval_port f width regs (fun _ => 0) cells (w1 ++ w2) port = eval_port f width regs (fun _ => 0) cells w1 port).
Proof.
  intros f P Pd_l Pd_r Pd_i Pd_w.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs cells w1 w2 rhs Hmiss Prh. simpl. reflexivity.
    + intros width regs cells w1 w2 port Hmiss Hp. simpl. reflexivity.
  - split.
    + intros width regs cells w1 w2 rhs Hmiss Prh. destruct rhs as [s | w v]; simpl; [apply (IHp width regs cells w1 w2 s Hmiss Prh) | reflexivity].
    + intros width regs cells w1 w2 port Hmiss Hp. simpl.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_add"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_sub"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_and"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_or"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_xor"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_eq"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_lsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_rsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_lt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_le"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_gt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_ge"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_neq"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw); f_equal; apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w1 w2 (strip_out port ++ ".in") r (Pd_i port Hp) Hw)) | rewrite (wire_lookup_app_left_none (strip_out port ++ ".in") w1 w2 (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw); reflexivity] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw); apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w1 w2 (strip_out port ++ ".in") r (Pd_i port Hp) Hw)) | rewrite (wire_lookup_app_left_none (strip_out port ++ ".in") w1 w2 (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw); reflexivity] |].
        reflexivity.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_left port w1 w2 r (Hmiss port Hp) Hw); apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w1 w2 port r Hp Hw)) |].
        rewrite (wire_lookup_app_left_none port w1 w2 (Hmiss port Hp) Hw).
        destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw2; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r2 (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw2); apply (IHr width regs cells w1 w2 r2 Hmiss (Pd_w w1 w2 (strip_out port ++ ".in") r2 (Pd_i port Hp) Hw2)) | rewrite (wire_lookup_app_left_none (strip_out port ++ ".in") w1 w2 (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw2); reflexivity].
Qed.

Lemma groups_closed_wires_app_left_P : forall f (P : string -> Prop),
  (forall port, P port -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> P (strip_out port ++ ".right")) ->
  (forall port, P port -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  forall width regs cells w1 w2 groups,
  (forall port, P port -> wire_lookup port w2 = None) ->
  (forall rhs, P (rhs_port rhs)) ->
  groups_closed f width regs cells (w1 ++ w2) groups -> groups_closed f width regs cells w1 groups.
Proof.
  intros f P Pd_l Pd_r Pd_i Pd_w width regs cells w1 w2 groups. induction groups as [|g rest IH]; intros Hmiss Prh H.
  - exact H.
  - destruct g as [n conns | g'].
    + simpl in H. destruct H as [Hr Hrest]. simpl. split; [| apply (IH Hmiss Prh Hrest)].
      destruct (find_in conns) as [[reg0 rhs]|] eqn:F; [simpl in Hr; destruct (closed_wires_app_left_P f P Pd_l Pd_r Pd_i Pd_w) as [Crhs Cport]; exact (Crhs width regs cells w1 w2 rhs Hmiss (Prh rhs) Hr) | exact Hr].
    + simpl in H. simpl. apply (IH Hmiss Prh H).
Qed.

Lemma ccd_wires_app_left_P : forall d f (P : string -> Prop),
  (forall port, P port -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> P (strip_out port ++ ".right")) ->
  (forall port, P port -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  forall width regs cells w1 w2 groups c,
  (forall port, P port -> wire_lookup port w2 = None) ->
  (forall rhs, P (rhs_port rhs)) ->
  control_closed_depth2 d f width regs cells (w1 ++ w2) groups c -> control_closed_depth2 d f width regs cells w1 groups c.
Proof.
  intros d f P Pd_l Pd_r Pd_i Pd_w. induction d as [|d' IH]; intros width regs cells w1 w2 groups c Hmiss Prh H.
  - simpl in H. destruct c as [steps | g | cond tb fb]; simpl; [exfalso; exact H | apply (groups_closed_wires_app_left_P f P Pd_l Pd_r Pd_i Pd_w width regs cells w1 w2 groups Hmiss Prh H) | exfalso; exact H].
  - simpl in H. destruct c as [steps | g | cond tb fb]; simpl.
    + apply Forall_forall. intros x Hx. apply Forall_forall with (x := x) in H; [exact (IH width regs cells w1 w2 groups x Hmiss Prh H) | exact Hx].
    + apply (groups_closed_wires_app_left_P f P Pd_l Pd_r Pd_i Pd_w width regs cells w1 w2 groups Hmiss Prh H).
    + destruct H as [Hc [Ht Hf]]. destruct (closed_wires_app_left_P f P Pd_l Pd_r Pd_i Pd_w) as [Crhs Cport]. split; [exact (Crhs width regs cells w1 w2 cond Hmiss (Prh cond) Hc) | split; [exact (IH width regs cells w1 w2 groups tb Hmiss Prh Ht) | exact (IH width regs cells w1 w2 groups fb Hmiss Prh Hf)]].
Qed.

Lemma closed_wires_app_left_P2 : forall f (P Q : string -> Prop),
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".left")) ->
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".right")) ->
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> Q port) ->
  (forall width regs cells w1 w2 rhs, (forall port, P port -> wire_lookup port w2 = None) -> (forall port, Q port -> wire_lookup port w1 <> None) -> P (rhs_port rhs) -> closed_rhs f width regs cells (w1 ++ w2) rhs -> closed_rhs f width regs cells w1 rhs) /\
  (forall width regs cells w1 w2 port, (forall p, P p -> wire_lookup p w2 = None) -> (forall p, Q p -> wire_lookup p w1 <> None) -> P port -> closed_port f width regs cells (w1 ++ w2) port -> closed_port f width regs cells w1 port).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_w PtoQ.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs cells w1 w2 rhs Hmiss Hn Prh H. simpl in H. exfalso. exact H.
    + intros width regs cells w1 w2 port Hmiss Hn Hp H. simpl in H. exfalso. exact H.
  - split.
    + intros width regs cells w1 w2 rhs Hmiss Hn Prh H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| exact H].
      simpl. apply (IHp width regs cells w1 w2 s Hmiss Hn Prh H).
    + intros width regs cells w1 w2 port Hmiss Hn Hp H. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in H.
      * destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
        destruct (String.eqb prim "std_add"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_sub"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_and"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_or"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_xor"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_eq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_lsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_rsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_lt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_le"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_gt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_ge"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_neq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; simpl in H; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in") (Pd_i cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))) Hw); apply (IHr width regs cells w1 w2 r Hmiss Hn (Pd_w w1 w2 (strip_out port ++ ".in") r (Pd_i cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hw) H) | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; simpl in H; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in") (Pd_i cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))) Hw); apply (IHr width regs cells w1 w2 r Hmiss Hn (Pd_w w1 w2 (strip_out port ++ ".in") r (Pd_i cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hw) H) | exfalso; exact H] |].
        exact H.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw; simpl in H; [rewrite (wire_lookup_app_left port w1 w2 r (Hmiss port Hp) Hw); apply (IHr width regs cells w1 w2 r Hmiss Hn (Pd_w w1 w2 port r Hp Hw) H) |].
        exfalso. apply (Hn port (PtoQ port Hp)). exact (wire_lookup_app_left_none port w1 w2 (Hmiss port Hp) Hw).
Qed.




Lemma wire_lookup_app_right : forall port w1 w2 r, wire_lookup port w1 = None -> wire_lookup port (w1 ++ w2) = Some r -> wire_lookup port w2 = Some r.
Proof. intros port w1 w2 r Hn H. rewrite (wire_lookup_app port w1 w2) in H. rewrite Hn in H. simpl in H. exact H. Qed.

Lemma wire_lookup_app_right_none : forall port w1 w2, wire_lookup port w1 = None -> wire_lookup port (w1 ++ w2) = None -> wire_lookup port w2 = None.
Proof. intros port w1 w2 Hn H. rewrite (wire_lookup_app port w1 w2) in H. rewrite Hn in H. simpl in H. exact H. Qed.

Lemma eval_wires_app_right_P : forall f (P : string -> Prop),
  (forall port, P port -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> P (strip_out port ++ ".right")) ->
  (forall port, P port -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall width regs cells w1 w2 rhs, (forall port, P port -> wire_lookup port w1 = None) -> P (rhs_port rhs) -> eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) rhs = eval_rhs f width regs (fun _ => 0) cells w2 rhs) /\
  (forall width regs cells w1 w2 port, (forall p, P p -> wire_lookup p w1 = None) -> P port -> eval_port f width regs (fun _ => 0) cells (w1 ++ w2) port = eval_port f width regs (fun _ => 0) cells w2 port).
Proof.
  intros f P Pd_l Pd_r Pd_i Pd_w.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs cells w1 w2 rhs Hmiss Prh. simpl. reflexivity.
    + intros width regs cells w1 w2 port Hmiss Hp. simpl. reflexivity.
  - split.
    + intros width regs cells w1 w2 rhs Hmiss Prh. destruct rhs as [s | w v]; simpl; [apply (IHp width regs cells w1 w2 s Hmiss Prh) | reflexivity].
    + intros width regs cells w1 w2 port Hmiss Hp. simpl.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_add"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_sub"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_and"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_or"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_xor"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_eq"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_lsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_rsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_lt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_le"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_gt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_ge"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_neq"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp)); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp)); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw); f_equal; apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w1 w2 (strip_out port ++ ".in") r (Pd_i port Hp) Hw)) | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw); reflexivity] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw); apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w1 w2 (strip_out port ++ ".in") r (Pd_i port Hp) Hw)) | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw); reflexivity] |].
        reflexivity.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right port w1 w2 r (Hmiss port Hp) Hw); apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w1 w2 port r Hp Hw)) |].
        rewrite (wire_lookup_app_right_none port w1 w2 (Hmiss port Hp) Hw).
        destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw2; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r2 (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw2); apply (IHr width regs cells w1 w2 r2 Hmiss (Pd_w w1 w2 (strip_out port ++ ".in") r2 (Pd_i port Hp) Hw2)) | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) Hw2); reflexivity].
Qed.



Lemma eval_wires_app_left_P2 : forall f (P Q : string -> Prop),
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".left")) ->
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".right")) ->
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> Q port) ->
  (forall width regs cells w1 w2 rhs, (forall port, P port -> wire_lookup port w2 = None) -> (forall port, Q port -> wire_lookup port w1 <> None) -> P (rhs_port rhs) -> eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) rhs = eval_rhs f width regs (fun _ => 0) cells w1 rhs) /\
  (forall width regs cells w1 w2 port, (forall p, P p -> wire_lookup p w2 = None) -> (forall p, Q p -> wire_lookup p w1 <> None) -> P port -> eval_port f width regs (fun _ => 0) cells (w1 ++ w2) port = eval_port f width regs (fun _ => 0) cells w1 port).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_w PtoQ.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs cells w1 w2 rhs Hmiss Prh. simpl. reflexivity.
    + intros width regs cells w1 w2 port Hmiss Hn Hp. simpl. reflexivity.
  - split.
    + intros width regs cells w1 w2 rhs Hmiss Hn Prh. destruct rhs as [s | w v]; simpl; [apply (IHp width regs cells w1 w2 s Hmiss Hn Prh) | reflexivity].
    + intros width regs cells w1 w2 port Hmiss Hn Hp. simpl.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_add"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_sub"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_and"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_or"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_xor"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_eq"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_lsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_rsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_lt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_le"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_gt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_ge"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_neq"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in") (Pd_i cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))) Hw); f_equal; apply (IHr width regs cells w1 w2 r Hmiss Hn (Pd_w w1 w2 (strip_out port ++ ".in") r (Pd_i cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hw)) | rewrite (wire_lookup_app_left_none (strip_out port ++ ".in") w1 w2 (Hmiss (strip_out port ++ ".in") (Pd_i cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))) Hw); reflexivity] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_left (strip_out port ++ ".in") w1 w2 r (Hmiss (strip_out port ++ ".in") (Pd_i cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))) Hw); apply (IHr width regs cells w1 w2 r Hmiss Hn (Pd_w w1 w2 (strip_out port ++ ".in") r (Pd_i cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate)) Hw)) | rewrite (wire_lookup_app_left_none (strip_out port ++ ".in") w1 w2 (Hmiss (strip_out port ++ ".in") (Pd_i cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))) Hw); reflexivity] |].
        reflexivity.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_left port w1 w2 r (Hmiss port Hp) Hw); apply (IHr width regs cells w1 w2 r Hmiss Hn (Pd_w w1 w2 port r Hp Hw)) |].
        exfalso. apply (Hn port (PtoQ port Hp)). exact (wire_lookup_app_left_none port w1 w2 (Hmiss port Hp) Hw).
Qed.


Lemma groups_closed_wires_app_left_P2 : forall f (P Q : string -> Prop),
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".left")) ->
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".right")) ->
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> Q port) ->
  forall width regs cells w1 w2 groups,
  (forall port, P port -> wire_lookup port w2 = None) ->
  (forall port, Q port -> wire_lookup port w1 <> None) ->
  (forall rhs, P (rhs_port rhs)) ->
  groups_closed f width regs cells (w1 ++ w2) groups -> groups_closed f width regs cells w1 groups.
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_w PtoQ width regs cells w1 w2 groups. induction groups as [|g rest IH]; intros Hmiss Hn Prh H.
  - exact H.
  - destruct g as [n conns | g'].
    + simpl in H. destruct H as [Hr Hrest]. simpl. split; [| apply (IH Hmiss Hn Prh Hrest)].
      destruct (find_in conns) as [[reg0 rhs]|] eqn:F; [simpl in Hr; destruct (closed_wires_app_left_P2 f P Q Pd_l Pd_r Pd_i Pd_w PtoQ) as [Crhs Cport]; exact (Crhs width regs cells w1 w2 rhs Hmiss Hn (Prh rhs) Hr) | exact Hr].
    + simpl in H. simpl. apply (IH Hmiss Hn Prh H).
Qed.

Lemma ccd_wires_app_left_P2 : forall d f (P Q : string -> Prop),
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".left")) ->
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".right")) ->
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> Q port) ->
  forall width regs cells w1 w2 groups c,
  (forall port, P port -> wire_lookup port w2 = None) ->
  (forall port, Q port -> wire_lookup port w1 <> None) ->
  (forall rhs, P (rhs_port rhs)) ->
  control_closed_depth2 d f width regs cells (w1 ++ w2) groups c -> control_closed_depth2 d f width regs cells w1 groups c.
Proof.
  intros d f P Q Pd_l Pd_r Pd_i Pd_w PtoQ. induction d as [|d' IH]; intros width regs cells w1 w2 groups c Hmiss Hn Prh H.
  - simpl in H. destruct c as [steps | g | cond tb fb]; simpl; [exfalso; exact H | apply (groups_closed_wires_app_left_P2 f P Q Pd_l Pd_r Pd_i Pd_w PtoQ width regs cells w1 w2 groups Hmiss Hn Prh H) | exfalso; exact H].
  - simpl in H. destruct c as [steps | g | cond tb fb]; simpl.
    + apply Forall_forall. intros x Hx. apply Forall_forall with (x := x) in H; [exact (IH width regs cells w1 w2 groups x Hmiss Hn Prh H) | exact Hx].
    + apply (groups_closed_wires_app_left_P2 f P Q Pd_l Pd_r Pd_i Pd_w PtoQ width regs cells w1 w2 groups Hmiss Hn Prh H).
    + destruct H as [Hc [Ht Hf]]. destruct (closed_wires_app_left_P2 f P Q Pd_l Pd_r Pd_i Pd_w PtoQ) as [Crhs Cport]. split; [exact (Crhs width regs cells w1 w2 cond Hmiss Hn (Prh cond) Hc) | split; [exact (IH width regs cells w1 w2 groups tb Hmiss Hn Prh Ht) | exact (IH width regs cells w1 w2 groups fb Hmiss Hn Prh Hf)]].
Qed.

Lemma nat_suffix_length : forall n, String.length (nat_suffix n) = n.
Proof. induction n; simpl; lia. Qed.

Lemma nat_suffix_comm_x : forall m, nat_suffix m ++ "x" = "x" ++ nat_suffix m.
Proof. induction m; simpl; f_equal; auto. Qed.

Lemma strip_out_binop_in : forall op m, 1 <= m -> strip_out (binop_name op ++ nat_suffix m ++ ".in") = binop_name op ++ nat_suffix (m - 1).
Proof.
  intros op m Hm. unfold strip_out. rewrite !length_app. rewrite (nat_suffix_length m). simpl.
  destruct m as [|m']; [lia |]. cbn [nat_suffix].
  replace (String.length (binop_name op) + (S m' + 3) - 4) with (String.length (binop_name op) + m') by lia.
  replace (String.length (binop_name op) + m') with (String.length (binop_name op) + String.length (nat_suffix m')) by (rewrite nat_suffix_length; reflexivity).
  rewrite <- length_app.
  rewrite <- (nat_suffix_comm_x m').
  rewrite string_app_assoc.
  rewrite <- string_app_assoc.
  replace (S m' - 1) with m' by lia.
  exact (substring_prefix (binop_name op ++ nat_suffix m') ("x" ++ ".in")).
Qed.

Lemma strip_out_inv_in : forall m, 1 <= m -> strip_out ("inv" ++ nat_suffix m ++ ".in") = "inv" ++ nat_suffix (m - 1).
Proof.
  intros m Hm. unfold strip_out. rewrite !length_app. rewrite (nat_suffix_length m).
  destruct m as [|m']; [lia |]. cbn [nat_suffix].
  replace (String.length "inv" + (S m' + String.length ".in") - 4) with (String.length "inv" + m') by (simpl; lia).
  replace (String.length "inv" + m') with (String.length "inv" + String.length (nat_suffix m')) by (rewrite nat_suffix_length; reflexivity).
  rewrite <- (nat_suffix_comm_x m').
  rewrite string_app_assoc.
  rewrite <- string_app_assoc.
  replace (S m' - 1) with m' by lia.
  exact (substring_prefix ("inv" ++ nat_suffix m') ("x" ++ ".in")).
Qed.

Lemma substring_length_le : forall s n, n <= String.length s -> String.length (String.substring 0 n s) = n.
Proof.
  intros s. induction s as [|c s IH]; simpl; intros n Hn.
  - destruct n as [|n']; simpl; [reflexivity | lia].
  - destruct n as [|n']; simpl; [reflexivity | f_equal; apply IH; lia].
Qed.
Lemma strip_out_in_neq_self : forall c, 1 <= String.length c -> strip_out (c ++ ".in") <> c.
Proof.
  intros c Hlen H. unfold strip_out in H. rewrite length_app in H. simpl in H.
  replace (String.length c + 3 - 4) with (String.length c - 1) in H by lia.
  pose proof (f_equal String.length H) as Hl.
  rewrite (substring_length_le (c ++ ".in") (String.length c - 1) ltac:(rewrite length_app; simpl; lia)) in Hl. lia.
Qed.
Lemma strip_out_in_neq_suffix : forall c m, 1 <= String.length c -> strip_out (c ++ ".in") <> c ++ nat_suffix m.
Proof.
  intros c m Hlen H. unfold strip_out in H. rewrite length_app in H. simpl in H.
  replace (String.length c + 3 - 4) with (String.length c - 1) in H by lia.
  pose proof (f_equal String.length H) as Hl.
  rewrite (substring_length_le (c ++ ".in") (String.length c - 1) ltac:(rewrite length_app; simpl; lia)) in Hl.
  rewrite length_app in Hl. rewrite (nat_suffix_length m) in Hl. lia.
Qed.

Lemma binop_name_spec : forall x, binop_name x = "sub" \/ binop_name x = "and0" \/ binop_name x = "or0" \/ binop_name x = "xor0" \/ binop_name x = "eq" \/ binop_name x = "add" \/ binop_name x = "lsh" \/ binop_name x = "rsh" \/ binop_name x = "lt" \/ binop_name x = "le" \/ binop_name x = "gt" \/ binop_name x = "ge" \/ binop_name x = "neq".
Proof.
  intro x. unfold binop_name.
  destruct (String.eqb x "sub") eqn:E1; [left; reflexivity |].
  destruct (String.eqb x "and") eqn:E2; [right; left; reflexivity |].
  destruct (String.eqb x "or") eqn:E3; [right; right; left; reflexivity |].
  destruct (String.eqb x "xor") eqn:E4; [right; right; right; left; reflexivity |].
  destruct (String.eqb x "eq") eqn:E5; [right; right; right; right; left; reflexivity |].
  destruct (String.eqb x "lsl") eqn:E6; [right; right; right; right; right; right; left; reflexivity |].
  destruct (String.eqb x "lsr") eqn:E7; [right; right; right; right; right; right; right; left; reflexivity |].
  destruct (String.eqb x "lt") eqn:E8; [right; right; right; right; right; right; right; right; left; reflexivity |].
  destruct (String.eqb x "le") eqn:E9; [right; right; right; right; right; right; right; right; right; left; reflexivity |].
  destruct (String.eqb x "gt") eqn:E10; [right; right; right; right; right; right; right; right; right; right; left; reflexivity |].
  destruct (String.eqb x "ge") eqn:E11; [right; right; right; right; right; right; right; right; right; right; right; left; reflexivity |].
  destruct (String.eqb x "neq") eqn:E12; [right; right; right; right; right; right; right; right; right; right; right; right; reflexivity |].
  right; right; right; right; right; left; reflexivity.
Qed.
Lemma strip_out_in_neq_binop : forall op op' m, 1 <= String.length (binop_name op) -> strip_out (binop_name op ++ ".in") <> binop_name op' ++ nat_suffix m.
Proof.
  intros op op' m Hlen. destruct (binop_name_spec op) as [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | Ho]]]]]]]]]]]];
  destruct (binop_name_spec op') as [Ho' | [Ho' | [Ho' | [Ho' | [Ho' | [Ho' | [Ho' | [Ho' | [Ho' | [Ho' | [Ho' | [Ho' | Ho']]]]]]]]]]]];
  rewrite Ho, Ho'; simpl;
  intro H; simpl in H; try discriminate; try (pose proof (f_equal String.length H) as Hl; simpl in Hl; rewrite (nat_suffix_length m) in Hl; lia); try (injection H; intros; discriminate).
Qed.
Lemma strip_out_in_neq_inv : forall op m, strip_out (binop_name op ++ ".in") <> "inv" ++ nat_suffix m.
Proof.
  intros op m. destruct (binop_name_spec op) as [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | Ho]]]]]]]]]]]];
  rewrite Ho; simpl; intro H; simpl in H; discriminate.
Qed.
Lemma strip_out_in_neq_lhs : forall op, strip_out (binop_name op ++ ".in") <> "lhs".
Proof.
  intros op. destruct (binop_name_spec op) as [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | Ho]]]]]]]]]]]];
  rewrite Ho; simpl; intro H; simpl in H; discriminate.
Qed.

Definition a1_binop_port (n1 : nat) (port : string) : Prop :=
  exists op m s, port = binop_name op ++ nat_suffix m ++ s /\ m < n1 /\ (s = ".out" \/ s = ".left" \/ s = ".right").
Definition a1_inv_port (n1 : nat) (port : string) : Prop :=
  exists m s, port = "inv" ++ nat_suffix m ++ s /\ m < n1 /\ (s = ".out" \/ s = ".in").
Lemma a1_binop_port_left : forall n1 cells port, cells_dot_free cells = true -> a1_binop_port n1 port -> cell_prim (strip_out port) cells <> None -> a1_binop_port n1 (strip_out port ++ ".left").
Proof.
  intros n1 cells port Hdot Hp Hc. destruct Hp as [op [m [s [Hport [Hm Hsuf]]]]].
  destruct Hsuf as [Hout | [Hleft | Hright]].
  - subst s. rewrite Hport. rewrite <- (string_app_assoc (binop_name op) (nat_suffix m) ".out"). rewrite (strip_out_app (binop_name op ++ nat_suffix m)). rewrite (string_app_assoc (binop_name op) (nat_suffix m) ".left"). exists op, m, ".left". split; [reflexivity | split; [exact Hm | right; left; reflexivity]].
  - subst s. rewrite Hport in Hc. rewrite <- (string_app_assoc (binop_name op) (nat_suffix m) ".left") in Hc. rewrite (strip_out_left (binop_name op ++ nat_suffix m)) in Hc. exfalso. apply Hc. apply (cell_prim_dot_neq (binop_name op ++ nat_suffix m) cells Hdot).
  - subst s. rewrite Hport in Hc. rewrite <- (string_app_assoc (binop_name op) (nat_suffix m) ".right") in Hc. rewrite (strip_out_right (binop_name op ++ nat_suffix m)) in Hc. exfalso. apply Hc. apply (cell_prim_dot_any ((binop_name op ++ nat_suffix m) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix m)) Hdot).
Qed.
Lemma a1_binop_port_right : forall n1 cells port, cells_dot_free cells = true -> a1_binop_port n1 port -> cell_prim (strip_out port) cells <> None -> a1_binop_port n1 (strip_out port ++ ".right").
Proof.
  intros n1 cells port Hdot Hp Hc. destruct Hp as [op [m [s [Hport [Hm Hsuf]]]]].
  destruct Hsuf as [Hout | [Hleft | Hright]].
  - subst s. rewrite Hport. rewrite <- (string_app_assoc (binop_name op) (nat_suffix m) ".out"). rewrite (strip_out_app (binop_name op ++ nat_suffix m)). rewrite (string_app_assoc (binop_name op) (nat_suffix m) ".right"). exists op, m, ".right". split; [reflexivity | split; [exact Hm | right; right; reflexivity]].
  - subst s. rewrite Hport in Hc. rewrite <- (string_app_assoc (binop_name op) (nat_suffix m) ".left") in Hc. rewrite (strip_out_left (binop_name op ++ nat_suffix m)) in Hc. exfalso. apply Hc. apply (cell_prim_dot_neq (binop_name op ++ nat_suffix m) cells Hdot).
  - subst s. rewrite Hport in Hc. rewrite <- (string_app_assoc (binop_name op) (nat_suffix m) ".right") in Hc. rewrite (strip_out_right (binop_name op ++ nat_suffix m)) in Hc. exfalso. apply Hc. apply (cell_prim_dot_any ((binop_name op ++ nat_suffix m) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix m)) Hdot).
Qed.
Lemma strip_in_neq_binop : forall op m, "in" <> binop_name op ++ nat_suffix m.
Proof.
  intros op m. destruct (binop_name_spec op) as [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | [Ho | Ho]]]]]]]]]]]];
  rewrite Ho; simpl; intro H; simpl in H; discriminate.
Qed.
Lemma strip_in_neq_inv : forall m, "in" <> "inv" ++ nat_suffix m.
Proof.
  intros m. intro H. simpl in H. injection H. intros. discriminate.
Qed.
Lemma strip_in_neq_lhs : "in" <> "lhs".
Proof. intro H. simpl in H. discriminate. Qed.
Lemma a1_inv_port_in : forall n1 cells port, cells_dot_free cells = true -> (forall r, In r (map (fun c => match c with calyx_Cell n _ _ => n | calyx_CellW n _ _ => n end) cells) -> "in" <> r) -> a1_inv_port n1 port -> cell_prim (strip_out port) cells <> None -> a1_inv_port n1 (strip_out port ++ ".in").
Proof.
  intros n1 cells port Hdot Hn Hp Hc. destruct Hp as [m [s [Hport [Hm Hsuf]]]].
  destruct Hsuf as [Hout | Hin].
  - subst s. rewrite Hport. rewrite <- (string_app_assoc "inv" (nat_suffix m) ".out"). rewrite (strip_out_app ("inv" ++ nat_suffix m)). rewrite (string_app_assoc "inv" (nat_suffix m) ".in"). exists m, ".in". split; [reflexivity | split; [exact Hm | right; reflexivity]].
  - subst s. rewrite Hport. destruct m as [|m'].
    + exfalso. simpl in Hport. rewrite Hport in Hc. cbn in Hc. apply Hc. apply cell_prim_none. intros n p w Hin'. apply Hn. exact (in_map (fun c => match c with calyx_Cell n _ _ => n | calyx_CellW n _ _ => n end) cells (calyx_Cell n p w) Hin').
    + rewrite (strip_out_inv_in (S m') ltac:(lia)). replace (S m' - 1) with m' by lia. rewrite (string_app_assoc "inv" (nat_suffix m') ".in"). exists m', ".in". split; [reflexivity | split; [lia | right; reflexivity]].
Qed.

Definition a1_inv_port_out (n1 : nat) (port : string) : Prop :=
  exists m, port = "inv" ++ nat_suffix m ++ ".out" /\ m < n1.
Definition a1_inv_port_conn (n1 : nat) (port : string) : Prop :=
  exists m, port = "inv" ++ nat_suffix m ++ ".in" /\ m < n1.
Lemma a1_inv_port_out_in : forall n1 cells port, cells_dot_free cells = true -> a1_inv_port_out n1 port -> cell_prim (strip_out port) cells <> None -> a1_inv_port_conn n1 (strip_out port ++ ".in").
Proof.
  intros n1 cells port Hdot Hp Hc. destruct Hp as [m [Hport Hm]].
  rewrite Hport. rewrite <- (string_app_assoc "inv" (nat_suffix m) ".out"). rewrite (strip_out_app ("inv" ++ nat_suffix m)). rewrite (string_app_assoc "inv" (nat_suffix m) ".in"). exists m. split; [reflexivity | exact Hm].
Qed.

Lemma cell_prim_strip_in_none : forall c cells,
  (forall n, In n (map (fun c => match c with calyx_Cell n _ _ => n | calyx_CellW n _ _ => n end) cells) -> strip_out (c ++ ".in") <> n) ->
  cell_prim (strip_out (c ++ ".in")) cells = None.
Proof.
  intros c cells Hn. apply cell_prim_none. intros n p w Hin. apply Hn.
  exact (in_map (fun c => match c with calyx_Cell n _ _ => n | calyx_CellW n _ _ => n end) cells (calyx_Cell n p w) Hin).
Qed.
Lemma cell_prim_strip_in_none_inv : forall cells,
  (forall n, In n (map (fun c => match c with calyx_Cell n _ _ => n | calyx_CellW n _ _ => n end) cells) -> "in" <> n) ->
  cell_prim "in" cells = None.
Proof.
  intros cells Hn. apply cell_prim_none. intros n p w Hin. apply Hn.
  exact (in_map (fun c => match c with calyx_Cell n _ _ => n | calyx_CellW n _ _ => n end) cells (calyx_Cell n p w) Hin).
Qed.

Definition a1_lower_port (n1 : nat) (port : string) : Prop :=
  exists c, port = c ++ ".out" /\ ((exists op m, m < n1 /\ c = binop_name op ++ nat_suffix m) \/ (exists m, m < n1 /\ c = "inv" ++ nat_suffix m)).
Definition a1_rhs_port (a : k_action) (n1 : nat) (port : string) : Prop :=
  port = "" \/ a1_lower_port n1 port \/ (exists v, port = v ++ ".out" /\ In v (action_vars a) /\ In v (read_names a) /\ not_binop_name v /\ not_unop_name v) \/ (exists r, port = r ++ ".out" /\ In r (action_regs a)).
Lemma a1_rhs_port_mono_action : forall a a' n1 port,
  (forall v, In v (action_vars a) -> In v (action_vars a')) ->
  (forall v, In v (read_names a) -> In v (read_names a')) ->
  (forall r, In r (action_regs a) -> In r (action_regs a')) ->
  a1_rhs_port a n1 port -> a1_rhs_port a' n1 port.
Proof.
  intros a a' n1 port Hv Hr Hreg Hp. destruct Hp as [Hempty | [Hlp | [Hvar | Hregp]]].
  - left. exact Hempty.
  - right. left. exact Hlp.
  - right. right. left. destruct Hvar as [v [Hport [Hv' [Hr' [Hnb Hnu]]]]]. exists v. split; [exact Hport | split; [apply (Hv v Hv') | split; [apply (Hr v Hr') | split; [exact Hnb | exact Hnu]]]].
  - right. right. right. destruct Hregp as [r [Hport Hr']]. exists r. split; [exact Hport | apply (Hreg r Hr')].
Qed.
Lemma lower_rhs_Prh : forall width n n1 a e,
  (forall v, In v (expr_names e) -> not_binop_name v) ->
  (forall v, In v (expr_names e) -> not_unop_name v) ->
  (forall v, In v (expr_vars e) -> In v (action_vars a)) ->
  (forall v, In v (expr_vars e) -> In v (read_names a)) ->
  (forall r, In r (expr_regs e) -> In r (action_regs a)) ->
  fst (lower_expr width n e) <= n1 -> a1_rhs_port a n1 (rhs_port (lower_rhs_at width n e)).
Proof.
  intros width n n1 a e Hnbinop Hnunop Hmemv Hmemr_read Hmemr Hn1. unfold lower_rhs_at. cbn [fst snd].
  destruct e as [v | vv | r | op l r | op e | what]; cbn [lower_expr fst snd rhs_port].
  - left. reflexivity.
  - right. right. left. exists vv. split; [reflexivity | split; [apply (Hmemv vv); simpl; left; reflexivity | split; [apply (Hmemr_read vv); simpl; left; reflexivity | split; [apply (Hnbinop vv); simpl; left; reflexivity | apply (Hnunop vv); simpl; left; reflexivity]]]].
  - right. right. right. exists r. split; [reflexivity | apply (Hmemr r); simpl; left; reflexivity].
  - right. left. destruct (lower_expr width (S n) l) as [n1' [[cl rl] ccl]] eqn:El. destruct (lower_expr width n1' r) as [n2' [[cr rr] ccr]] eqn:Er. cbn [fst snd rhs_port]. unfold a1_lower_port. exists (binop_name op ++ nat_suffix n). split; [reflexivity | left; exists op; exists n; split; [| reflexivity]].
    assert (n < n1) as Hnlt. { pose proof (lower_expr_counter_ge width (S n) l) as Hcg1. rewrite El in Hcg1. cbn [fst] in Hcg1. pose proof (lower_expr_counter_ge width n1' r) as Hcg2. rewrite Er in Hcg2. cbn [fst] in Hcg2. cbn [lower_expr] in Hn1. rewrite El, Er in Hn1. cbn [fst] in Hn1. lia. }
    exact Hnlt.
  - right. left. destruct (lower_expr width (S n) e) as [n1' [[cs rhs] ccs]] eqn:Ee. cbn [fst snd rhs_port]. unfold a1_lower_port. exists ("inv" ++ nat_suffix n). split; [reflexivity | right; exists n; split; [| reflexivity]].
    assert (n < n1) as Hnlt. { pose proof (lower_expr_counter_ge width (S n) e) as Hcg1. rewrite Ee in Hcg1. cbn [fst] in Hcg1. cbn [lower_expr] in Hn1. rewrite Ee in Hn1. cbn [fst] in Hn1. lia. }
    exact Hnlt.
  - left. reflexivity.
Qed.

Lemma lower_conns_Pd_w : forall width n n1 a e port r,
  (forall v, In v (expr_names e) -> not_binop_name v) ->
  (forall v, In v (expr_names e) -> not_unop_name v) ->
  (forall v, In v (expr_vars e) -> In v (action_vars a)) ->
  (forall v, In v (expr_vars e) -> In v (read_names a)) ->
  (forall r, In r (expr_regs e) -> In r (action_regs a)) ->
  fst (lower_expr width n e) <= n1 ->
  wire_lookup port (lower_conns_at width n e) = Some r ->
  a1_rhs_port a n1 (rhs_port r).
Proof.
  intros width n n1 a e port r Hnbinop Hnunop Hmemv Hmemvr Hmemr. revert n n1 a port r Hnbinop Hnunop Hmemv Hmemvr Hmemr.
  induction e as [v | vv | rr | op l IHl rr IHrr | op e IHe | what]; intros n n1 a port r Hnbinop Hnunop Hmemv Hmemvr Hmemr Hn1 Hw; unfold lower_conns_at; cbn [lower_expr fst snd].
  - simpl in Hw. congruence.
  - simpl in Hw. congruence.
  - simpl in Hw. congruence.
  - destruct (lower_expr width (S n) l) as [nl [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width nl rr) as [nr [[cr rrr] ccr]] eqn:Er.
    unfold lower_conns_at in Hw. cbn [lower_expr] in Hw. rewrite El, Er in Hw. cbn [fst snd] in Hw.
    rewrite (wire_lookup_app port (cl ++ cr)) in Hw.
    destruct (wire_lookup port (cl ++ cr)) as [r1|] eqn:Hw1; [|].
    + injection Hw as Hw'. subst r.
      rewrite (wire_lookup_app port cl) in Hw1.
      destruct (wire_lookup port cl) as [r2|] eqn:Hw2.
      * injection Hw1 as Hw1'. subst r1. apply (IHl (S n) n1 a port r2 (fun v Hv => Hnbinop v (expr_names_binop_l op l rr v Hv)) (fun v Hv => Hnunop v (expr_names_binop_l op l rr v Hv)) (fun v Hv => Hmemv v (expr_vars_binop_l op l rr v Hv)) (fun v Hv => Hmemvr v (expr_vars_binop_l op l rr v Hv)) (fun v Hv => Hmemr v (expr_regs_binop_l op l rr v Hv))).
        -- rewrite El. cbn [fst]. cbn [lower_expr] in Hn1. rewrite El, Er in Hn1. cbn [fst] in Hn1. pose proof (lower_expr_counter_ge width nl rr). rewrite Er in H. cbn [fst] in H. lia.
        -- unfold lower_conns_at. rewrite El. cbn [fst snd]. exact Hw2.
      * simpl in Hw1. apply (IHrr nl n1 a port r1 (fun v Hv => Hnbinop v (expr_names_binop_r op l rr v Hv)) (fun v Hv => Hnunop v (expr_names_binop_r op l rr v Hv)) (fun v Hv => Hmemv v (expr_vars_binop_r op l rr v Hv)) (fun v Hv => Hmemvr v (expr_vars_binop_r op l rr v Hv)) (fun v Hv => Hmemr v (expr_regs_binop_r op l rr v Hv))).
        -- rewrite Er. cbn [fst]. cbn [lower_expr] in Hn1. rewrite El, Er in Hn1. cbn [fst] in Hn1. exact Hn1.
        -- unfold lower_conns_at. rewrite Er. cbn [fst snd]. exact Hw1.
    + destruct (String.eqb port ((binop_name op ++ nat_suffix n) ++ ".left")) eqn:E1.
      * apply String.eqb_eq in E1. subst port. cbn [wire_lookup] in Hw. rewrite (string_eqb_refl ((binop_name op ++ nat_suffix n) ++ ".left")) in Hw. simpl in Hw. injection Hw as Hw'. subst r. simpl.
        rewrite <- (lower_rhs_at_Ee width (S n) l nl cl rl ccl El). apply (lower_rhs_Prh width (S n) n1 a l (fun v Hv => Hnbinop v (expr_names_binop_l op l rr v Hv)) (fun v Hv => Hnunop v (expr_names_binop_l op l rr v Hv)) (fun v Hv => Hmemv v (expr_vars_binop_l op l rr v Hv)) (fun v Hv => Hmemvr v (expr_vars_binop_l op l rr v Hv)) (fun v Hv => Hmemr v (expr_regs_binop_l op l rr v Hv))). rewrite El. cbn [fst]. cbn [lower_expr] in Hn1. rewrite El, Er in Hn1. cbn [fst] in Hn1. pose proof (lower_expr_counter_ge width nl rr) as H. rewrite Er in H. cbn [fst] in H. transitivity nr; [exact H | exact Hn1].
      * destruct (String.eqb port ((binop_name op ++ nat_suffix n) ++ ".right")) eqn:E2.
        { apply String.eqb_eq in E2. subst port. cbn [wire_lookup] in Hw. rewrite (String_eqb_neq ((binop_name op ++ nat_suffix n) ++ ".left") ((binop_name op ++ nat_suffix n) ++ ".right") (dot_left_neq_dot_right (binop_name op ++ nat_suffix n) (binop_name op ++ nat_suffix n))) in Hw. rewrite (string_eqb_refl ((binop_name op ++ nat_suffix n) ++ ".right")) in Hw. simpl in Hw. injection Hw as Hw'. subst r. simpl.
          rewrite <- (lower_rhs_at_Ee width nl rr nr cr rrr ccr Er). apply (lower_rhs_Prh width nl n1 a rr (fun v Hv => Hnbinop v (expr_names_binop_r op l rr v Hv)) (fun v Hv => Hnunop v (expr_names_binop_r op l rr v Hv)) (fun v Hv => Hmemv v (expr_vars_binop_r op l rr v Hv)) (fun v Hv => Hmemvr v (expr_vars_binop_r op l rr v Hv)) (fun v Hv => Hmemr v (expr_regs_binop_r op l rr v Hv))). rewrite Er. cbn [fst]. cbn [lower_expr] in Hn1. rewrite El, Er in Hn1. cbn [fst] in Hn1. exact Hn1. }
        cbn [wire_lookup] in Hw. rewrite (String.eqb_sym ((binop_name op ++ nat_suffix n) ++ ".left") port) in Hw. rewrite E1 in Hw. rewrite (String.eqb_sym ((binop_name op ++ nat_suffix n) ++ ".right") port) in Hw. rewrite E2 in Hw. simpl in Hw. congruence.
  - destruct (lower_expr width (S n) e) as [ne [[cs rhs] ccs]] eqn:Ee.
    unfold lower_conns_at in Hw. cbn [lower_expr] in Hw. rewrite Ee in Hw. cbn [fst snd] in Hw.
    rewrite (wire_lookup_app port cs) in Hw.
    destruct (wire_lookup port cs) as [r1|] eqn:Hw1; [|].
    + injection Hw as Hw'. subst r. apply (IHe (S n) n1 a port r1 Hnbinop Hnunop Hmemv Hmemvr Hmemr).
      * rewrite Ee. cbn [fst]. cbn [lower_expr] in Hn1. rewrite Ee in Hn1. cbn [fst] in Hn1. exact Hn1.
      * unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hw1.
    + destruct (String.eqb port (("inv" ++ nat_suffix n) ++ ".in")) eqn:E1.
      * apply String.eqb_eq in E1. subst port. cbn [wire_lookup] in Hw. rewrite (string_eqb_refl (("inv" ++ nat_suffix n) ++ ".in")) in Hw. simpl in Hw. injection Hw as Hw'. subst r. simpl.
        rewrite <- (lower_rhs_at_Ee width (S n) e ne cs rhs ccs Ee). apply (lower_rhs_Prh width (S n) n1 a e Hnbinop Hnunop Hmemv Hmemvr Hmemr). rewrite Ee. cbn [fst]. cbn [lower_expr] in Hn1. rewrite Ee in Hn1. cbn [fst] in Hn1. exact Hn1.
      * cbn [wire_lookup] in Hw. rewrite (String.eqb_sym (("inv" ++ nat_suffix n) ++ ".in") port) in Hw. rewrite E1 in Hw. simpl in Hw. congruence.
  - simpl in Hw. congruence.
Qed.

Lemma inv_name_neq_binop : forall m op' m', "inv" ++ nat_suffix m <> binop_name op' ++ nat_suffix m'.
Proof.
  intros m op' m'. destruct (binop_name_spec op') as [H | [H | [H | [H | [H | [H | [H | [H | [H | [H | [H | [H | H]]]]]]]]]]]]; rewrite H; simpl; intro H'; discriminate.
Qed.


Lemma substring_out : forall s, String.substring (String.length s) 3 (s ++ ".out") = ".ou".
Proof.
  intros s. replace (String.length s) with (String.length s + 0) by lia. rewrite (substring_app s ".out" 0 3 ltac:(simpl; lia)). reflexivity.
Qed.


Lemma dot_out_neq_dot_left : forall s t, s ++ ".out" <> t ++ ".left".
Proof.
  intros s t H.
  assert (String.length s = String.length t + 1) as Hs.
  { apply (f_equal String.length) in H. rewrite !length_app in H. simpl in H. lia. }
  apply (f_equal (fun x => String.substring (String.length s) 3 x)) in H.
  rewrite substring_out in H. rewrite Hs in H. rewrite (substring_app t ".left" 1 3 ltac:(simpl; lia)) in H. simpl in H. discriminate.
Qed.


Lemma dot_out_neq_dot_right : forall s t, s ++ ".out" <> t ++ ".right".
Proof.
  intros s t H.
  assert (String.length s = String.length t + 2) as Hs.
  { apply (f_equal String.length) in H. rewrite !length_app in H. simpl in H. lia. }
  apply (f_equal (fun x => String.substring (String.length s) 3 x)) in H.
  rewrite substring_out in H. rewrite Hs in H. rewrite (substring_app t ".right" 2 3 ltac:(simpl; lia)) in H. simpl in H. discriminate.
Qed.


Lemma dot_out_neq_dot_in : forall s t, s ++ ".out" <> t ++ ".in".
Proof.
  intros s t H.
  assert (String.length t = String.length s + 1) as Ht.
  { apply (f_equal String.length) in H. rewrite !length_app in H. simpl in H. lia. }
  apply (f_equal (fun x => String.substring (String.length t) 3 x)) in H.
  rewrite (substring_in t) in H. rewrite Ht in H. rewrite (substring_app s ".out" 1 3 ltac:(simpl; lia)) in H. simpl in H. discriminate.
Qed.


Lemma wire_lookup_none : forall port wires,
  (forall lhs rhs, In (calyx_Conn lhs rhs) wires -> lhs <> port) ->
  wire_lookup port wires = None.
Proof.
  intros port wires H. induction wires as [|[lhs rhs] rest IH]; simpl.
  - reflexivity.
  - assert (lhs <> port) as Hlp by (apply (H lhs rhs); left; reflexivity). rewrite (String_eqb_neq lhs port Hlp). simpl. apply IH. intros l r Hlr. apply (H l r). right. exact Hlr.
Qed.

Lemma lower_conns_at_lhs_suffix : forall width base e lhs rhs,
  In (calyx_Conn lhs rhs) (lower_conns_at width base e) ->
  (exists s, lhs = s ++ ".left") \/ (exists s, lhs = s ++ ".right") \/ (exists s, lhs = s ++ ".in").
Proof.
  intros width base e. revert base. induction e as [v | vv | rr | op l IHl rr IHrr | op e IHe | what]; intros base lhs rhs Hin; unfold lower_conns_at; cbn [lower_expr fst snd].
  - simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
  - destruct (lower_expr width (S base) l) as [nl [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width nl rr) as [nr [[cr rrr] ccr]] eqn:Er.
    unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. rewrite El, Er in Hin. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * apply (IHl (S base) lhs rhs). unfold lower_conns_at. rewrite El. cbn [fst snd]. exact Hin.
      * apply (IHrr nl lhs rhs). unfold lower_conns_at. rewrite Er. cbn [fst snd]. exact Hin.
    + destruct Hin as [Hin | [Hin | Hin]].
      * injection Hin as Hl Hr. subst lhs rhs. left. exists (binop_name op ++ nat_suffix base). reflexivity.
      * injection Hin as Hl Hr. subst lhs rhs. right. left. exists (binop_name op ++ nat_suffix base). reflexivity.
      * simpl in Hin. contradiction.
  - destruct (lower_expr width (S base) e) as [ne [[cs rrhs] ccs]] eqn:Ee.
    unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (IHe (S base) lhs rhs). unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hin.
    + destruct Hin as [Hin | Hin].
      * injection Hin as Hl Hr. subst lhs rhs. right. right. exists ("inv" ++ nat_suffix base). reflexivity.
      * simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
Qed.


Lemma lower_wires2_lhs_suffix : forall width base gname a lhs rhs,
  In (calyx_Conn lhs rhs) (lower_wires2 width base gname a) ->
  (exists s, lhs = s ++ ".left") \/ (exists s, lhs = s ++ ".right") \/ (exists s, lhs = s ++ ".in").
Proof.
  intros width base gname a. revert base gname. induction a as [reg e | lhs0 e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros base gname lhs rhs Hin; unfold lower_wires2; cbn [fst snd].
  - destruct (lower_expr width base e) as [n1 [[cs rrhs] ccs]] eqn:Ee. unfold lower_wires2 in Hin. cbn [lower_action lower_expr fst snd] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin. eapply lower_conns_at_lhs_suffix. unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hin.
  - destruct (lower_expr width base e) as [n1 [[cs rrhs] ccs]] eqn:Ee. unfold lower_wires2 in Hin. cbn [lower_action lower_expr fst snd] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + eapply lower_conns_at_lhs_suffix. unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hin.
    + destruct Hin as [Hin | Hin]. injection Hin as Hl Hr. subst lhs rhs. right. right. exists lhs0. reflexivity. simpl in Hin. contradiction.
  - destruct (lower_action width base (gname++"a") a1) as [n1 [[w1 g1] c1]] eqn:Ha1. destruct (lower_action width n1 (gname++"b") a2) as [n2 [[w2 g2] c2]] eqn:Ha2. unfold lower_wires2 in Hin. cbn [lower_action fst snd] in Hin. rewrite Ha1, Ha2 in Hin. cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (IHa2 n1 (gname++"b") lhs rhs). unfold lower_wires2. rewrite Ha2. cbn [fst snd]. exact Hin.
    + apply (IHa1 base (gname++"a") lhs rhs). unfold lower_wires2. rewrite Ha1. cbn [fst snd]. exact Hin.
  - destruct (lower_expr width base c) as [n1 [[gcond crhs] ccells]] eqn:Ec. destruct (lower_action width n1 (gname++"t") tb) as [n2 [[w1 g1] c1]] eqn:Htb. destruct (lower_action width n2 (gname++"f") fb) as [n3 [[w2 g2] c2]] eqn:Hfb. unfold lower_wires2 in Hin. cbn [lower_action fst snd] in Hin. rewrite Ec, Htb, Hfb in Hin. cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + eapply lower_conns_at_lhs_suffix. unfold lower_conns_at. rewrite Ec. cbn [fst snd]. exact Hin.
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * apply (IHtb n1 (gname++"t") lhs rhs). unfold lower_wires2. rewrite Htb. cbn [fst snd]. exact Hin.
      * apply (IHfb n2 (gname++"f") lhs rhs). unfold lower_wires2. rewrite Hfb. cbn [fst snd]. exact Hin.
  - simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
Qed.

Lemma lower_conns_at_in_inv : forall width base e s rhs,
  In (calyx_Conn (s ++ ".in") rhs) (lower_conns_at width base e) ->
  exists m, s = "inv" ++ nat_suffix m.
Proof.
  intros width base e. revert base. induction e as [v | vv | rr | op l IHl rr IHrr | op e IHe | what]; intros base s rhs Hin; unfold lower_conns_at; cbn [lower_expr fst snd].
  - simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
  - destruct (lower_expr width (S base) l) as [nl [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width nl rr) as [nr [[cr rrr] ccr]] eqn:Er.
    unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. rewrite El, Er in Hin. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * apply (IHl (S base) s rhs). unfold lower_conns_at. rewrite El. cbn [fst snd]. exact Hin.
      * apply (IHrr nl s rhs). unfold lower_conns_at. rewrite Er. cbn [fst snd]. exact Hin.
    + destruct Hin as [Hin | [Hin | Hin]].
      * injection Hin as Hl Hr. symmetry in Hl. exfalso. apply (dot_in_neq_dot_left s (binop_name op ++ nat_suffix base)). exact Hl.
      * injection Hin as Hl Hr. symmetry in Hl. exfalso. apply (dot_in_neq_dot_right s (binop_name op ++ nat_suffix base)). exact Hl.
      * simpl in Hin. contradiction.
  - destruct (lower_expr width (S base) e) as [ne [[cs rrhs] ccs]] eqn:Ee.
    unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (IHe (S base) s rhs). unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hin.
    + destruct Hin as [Hin | Hin].
      * injection Hin as Hl Hr. symmetry in Hl. apply (append_inj_l s ("inv" ++ nat_suffix base) ".in") in Hl. subst s. exists base. reflexivity.
      * simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
Qed.

Lemma action_cells_counter_eq : forall width n gname a, fst (action_cells width n a) = fst (lower_action width n gname a).
Proof.
  intros width n gname a. revert n gname. induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros n gname; cbn [action_cells lower_action fst snd].
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccs]]. reflexivity.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccs]]. reflexivity.
  - destruct (action_cells width n a1) as [n1' c1'] eqn:Ec1. destruct (action_cells width n1' a2) as [n2' c2'] eqn:Ec2.
    destruct (lower_action width n (gname++"a") a1) as [nl1 [[wl1 gl1] cl1]] eqn:El1. destruct (lower_action width nl1 (gname++"b") a2) as [nl2 [[wl2 gl2] cl2]] eqn:El2.
    cbn [action_cells lower_action fst snd].
    specialize (IHa1 n (gname++"a")). rewrite Ec1, El1 in IHa1. cbn [fst] in IHa1.
    specialize (IHa2 n1' (gname++"b")). rewrite Ec2 in IHa2. rewrite IHa1 in IHa2. rewrite El2 in IHa2. cbn [fst] in IHa2. exact IHa2.
  - destruct (lower_expr width n c) as [n1 [[cs rhs] ccs]] eqn:Ec.
    destruct (action_cells width n1 tb) as [n2' ctb] eqn:Ectb. destruct (action_cells width n2' fb) as [n3' cfb] eqn:Ecfb.
    destruct (lower_action width n1 (gname++"t") tb) as [nl2 [[wl2 gl2] cl2]] eqn:Eltb. destruct (lower_action width nl2 (gname++"f") fb) as [nl3 [[wl3 gl3] cl3]] eqn:Elfb.
    cbn [action_cells lower_action fst snd].
    specialize (IHtb n1 (gname++"t")). rewrite Ectb, Eltb in IHtb. cbn [fst] in IHtb.
    specialize (IHfb n2' (gname++"f")). rewrite Ecfb in IHfb. rewrite IHtb in IHfb. rewrite Elfb in IHfb. cbn [fst] in IHfb. exact IHfb.
  - reflexivity.
  - reflexivity.
Qed.

Lemma lower_wires2_in_cell : forall width base gname a s rhs,
  In (calyx_Conn (s ++ ".in") rhs) (lower_wires2 width base gname a) ->
  (exists m, s = "inv" ++ nat_suffix m) \/ In (calyx_Cell s "std_wire" width) (snd (action_cells width base a)).
Proof.
  intros width base gname a. revert base gname. induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros base gname s rhs Hin; unfold lower_wires2; cbn [fst snd].
  - destruct (lower_expr width base e) as [n1 [[cs rrhs] ccs]] eqn:Ee. unfold lower_wires2 in Hin. cbn [lower_action lower_expr fst snd] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin. left. apply (lower_conns_at_in_inv width base e s rhs). unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hin.
  - destruct (lower_expr width base e) as [n1 [[cs rrhs] ccs]] eqn:Ee. unfold lower_wires2 in Hin. cbn [lower_action lower_expr fst snd] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + left. apply (lower_conns_at_in_inv width base e s rhs). unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hin.
    + destruct Hin as [Hin | Hin].
      * injection Hin as Hl Hr. symmetry in Hl. apply (append_inj_l s lhs ".in") in Hl. subst s. right. unfold action_cells. cbn [action_cells]. rewrite Ee. cbn [fst snd]. simpl. left. reflexivity.
      * simpl in Hin. contradiction.
  - destruct (lower_action width base (gname++"a") a1) as [n1 [[w1 g1] c1]] eqn:Ha1. destruct (lower_action width n1 (gname++"b") a2) as [n2 [[w2 g2] c2]] eqn:Ha2. unfold lower_wires2 in Hin. cbn [lower_action fst snd] in Hin. rewrite Ha1, Ha2 in Hin. cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + pose proof (IHa2 n1 (gname++"b") s rhs ltac:(unfold lower_wires2; rewrite Ha2; cbn [fst snd]; exact Hin)) as H1. destruct H1 as [Hl | Hr].
      * left. exact Hl.
      * right. destruct (action_cells width base a1) as [n1' c1'] eqn:Ec1. destruct (action_cells width n1' a2) as [n2' c2'] eqn:Ec2. cbn [action_cells fst snd]. rewrite Ec1, Ec2. cbn [fst snd]. apply in_app_iff. right. assert (n1' = n1) as Hn by (pose proof (action_cells_counter_eq width base (gname++"a") a1) as H; rewrite Ec1, Ha1 in H; cbn [fst] in H; exact H). rewrite <- Hn in Hr. rewrite Ec2 in Hr. simpl in Hr. exact Hr.
    + pose proof (IHa1 base (gname++"a") s rhs ltac:(unfold lower_wires2; rewrite Ha1; cbn [fst snd]; exact Hin)) as H2. destruct H2 as [Hl | Hr].
      * left. exact Hl.
      * right. destruct (action_cells width base a1) as [n1' c1'] eqn:Ec1. destruct (action_cells width n1' a2) as [n2' c2'] eqn:Ec2. cbn [action_cells fst snd]. rewrite Ec1, Ec2. cbn [fst snd]. apply in_app_iff. left. simpl in Hr. exact Hr.
  - destruct (lower_expr width base c) as [n1 [[gcond crhs] ccells]] eqn:Ec. destruct (lower_action width n1 (gname++"t") tb) as [n2 [[w1 g1] c1]] eqn:Htb. destruct (lower_action width n2 (gname++"f") fb) as [n3 [[w2 g2] c2]] eqn:Hfb. unfold lower_wires2 in Hin. cbn [lower_action fst snd] in Hin. rewrite Ec, Htb, Hfb in Hin. cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + left. apply (lower_conns_at_in_inv width base c s rhs). unfold lower_conns_at. rewrite Ec. cbn [fst snd]. exact Hin.
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * pose proof (IHtb n1 (gname++"t") s rhs ltac:(unfold lower_wires2; rewrite Htb; cbn [fst snd]; exact Hin)) as H1. destruct H1 as [Hl | Hr].
        -- left. exact Hl.
        -- right. destruct (action_cells width n1 tb) as [n2' cc2] eqn:Ect. destruct (action_cells width n2' fb) as [n3' cc3] eqn:Ecf. cbn [action_cells fst snd]. rewrite Ec, Ect, Ecf. cbn [fst snd]. apply in_app_iff. right. apply in_app_iff. left. simpl in Hr. exact Hr.
    * pose proof (IHfb n2 (gname++"f") s rhs ltac:(unfold lower_wires2; rewrite Hfb; cbn [fst snd]; exact Hin)) as H2. destruct H2 as [Hl | Hr].
      -- left. exact Hl.
      -- right. destruct (action_cells width n1 tb) as [n2' cc2] eqn:Ect. destruct (action_cells width n2' fb) as [n3' cc3] eqn:Ecf. cbn [action_cells fst snd]. rewrite Ec, Ect, Ecf. cbn [fst snd]. apply in_app_iff. right. apply in_app_iff. right. assert (n2' = n2) as Hn by (pose proof (action_cells_counter_eq width n1 (gname++"t") tb) as H; rewrite Ect, Htb in H; cbn [fst] in H; exact H). rewrite <- Hn in Hr. rewrite Ecf in Hr. simpl in Hr. exact Hr.
  - simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
Qed.

(* For an inv `.in` connection, `cells_ok` pins down the inv cell prim. *)
Lemma lower_conns_at_in_cells_ok : forall width base e s rhs cells,
  In (calyx_Conn (s ++ ".in") rhs) (lower_conns_at width base e) ->
  cells_ok width e base cells ->
  cell_prim s cells = Some "std_not".
Proof.
  intros width base e. revert base. induction e as [v | vv | rr | op l IHl rr IHrr | op e IHe | what]; intros base s rhs cells Hin Hcok; unfold lower_conns_at; cbn [lower_expr fst snd].
  - simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
  - destruct (lower_expr width (S base) l) as [nl [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width nl rr) as [nr [[cr rrr] ccr]] eqn:Er.
    unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. rewrite El, Er in Hin. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * apply (IHl (S base) s rhs cells). unfold lower_conns_at. rewrite El. cbn [fst snd]. exact Hin.
        simpl in Hcok. destruct Hcok as [_ [Hcok_l _]]. exact Hcok_l.
      * apply (IHrr nl s rhs cells). unfold lower_conns_at. rewrite Er. cbn [fst snd]. exact Hin.
        simpl in Hcok. destruct Hcok as [_ [_ Hcok_r]]. rewrite El in Hcok_r. cbn [fst] in Hcok_r. exact Hcok_r.
    + destruct Hin as [Hin | [Hin | Hin]].
      * injection Hin as Hl Hr. symmetry in Hl. exfalso. apply (dot_in_neq_dot_left s (binop_name op ++ nat_suffix base)). exact Hl.
      * injection Hin as Hl Hr. symmetry in Hl. exfalso. apply (dot_in_neq_dot_right s (binop_name op ++ nat_suffix base)). exact Hl.
      * simpl in Hin. contradiction.
  - destruct (lower_expr width (S base) e) as [ne [[cs rrhs] ccs]] eqn:Ee.
    unfold lower_conns_at in Hin. cbn [lower_expr] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (IHe (S base) s rhs cells). unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hin.
      simpl in Hcok. destruct Hcok as [_ Hcok_e]. exact Hcok_e.
    + destruct Hin as [Hin | Hin].
      * injection Hin as Hl Hr. symmetry in Hl. apply (append_inj_l s ("inv" ++ nat_suffix base) ".in") in Hl. subst s.
        simpl in Hcok. destruct Hcok as [Hcp _]. exact Hcp.
      * simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
Qed.

(* For an inv-named `.in` connection in `lower_wires2`, `action_cells_ok` pins down the
   inv cell prim.  `Hnu` rules out the assign-lhs (wire) `.in` case. *)
Lemma lower_wires2_inv_in_cell_prim : forall width n gname a m cells r,
  (forall v, In v (action_names a) -> not_unop_name v) ->
  action_cells_ok width a n gname cells ->
  wire_lookup (("inv" ++ nat_suffix m) ++ ".in") (lower_wires2 width n gname a) = Some r ->
  cell_prim ("inv" ++ nat_suffix m) cells = Some "std_not".
Proof.
  intros width n gname a m cells r Hnu Hcok Hw.
  apply (wire_lookup_some_in (("inv" ++ nat_suffix m) ++ ".in") r (lower_wires2 width n gname a)) in Hw.
  revert n gname m cells r Hnu Hcok Hw.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros n gname m cells r Hnu Hcok Hin; unfold lower_wires2; cbn [action_cells_ok fst snd].
  - (* KWrite reg e *)
    destruct (lower_expr width n e) as [n1 [[cs rrhs] ccs]] eqn:Ee. unfold lower_wires2 in Hin. cbn [lower_action lower_expr fst snd] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin.
    apply (lower_conns_at_in_cells_ok width n e ("inv" ++ nat_suffix m) r cells). unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hin. exact Hcok.
  - (* KAssign lhs e *)
    destruct (lower_expr width n e) as [n1 [[cs rrhs] ccs]] eqn:Ee. unfold lower_wires2 in Hin. cbn [lower_action lower_expr fst snd] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (lower_conns_at_in_cells_ok width n e ("inv" ++ nat_suffix m) r cells). unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hin. exact Hcok.
    + destruct Hin as [Hin | Hin].
      * injection Hin as Hl Hr. symmetry in Hl. apply (append_inj_l ("inv" ++ nat_suffix m) lhs ".in") in Hl. subst lhs. exfalso. apply (Hnu ("inv" ++ nat_suffix m) ltac:(simpl; left; reflexivity) m). reflexivity.
      * simpl in Hin. contradiction.
  - (* KSeq a1 a2 *)
    destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. unfold lower_wires2 in Hin. cbn [lower_action fst snd] in Hin. rewrite Ea1, Ea2 in Hin. cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (IHa2 n1 (gname ++ "b") m cells r (fun v Hv => Hnu v (action_names_seq_r a1 a2 v Hv)) ltac:(simpl in Hcok; destruct Hcok as [_ Hcok2]; pose proof (f_equal fst Ea1) as Hf; cbn [fst] in Hf; rewrite Hf in Hcok2; exact Hcok2) ltac:(unfold lower_wires2; rewrite Ea2; cbn [fst snd]; exact Hin)).
    + apply (IHa1 n (gname ++ "a") m cells r (fun v Hv => Hnu v (action_names_seq_l a1 a2 v Hv)) ltac:(simpl in Hcok; destruct Hcok as [Hcok1 _]; exact Hcok1) ltac:(unfold lower_wires2; rewrite Ea1; cbn [fst snd]; exact Hin)).
  - (* KIf c tb fb *)
    destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. unfold lower_wires2 in Hin. cbn [lower_action fst snd] in Hin. rewrite Ec, Et, Ef in Hin. cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (lower_conns_at_in_cells_ok width n c ("inv" ++ nat_suffix m) r cells). unfold lower_conns_at. rewrite Ec. cbn [fst snd]. exact Hin. simpl in Hcok. destruct Hcok as [Hcok_c _]. exact Hcok_c.
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * apply (IHtb nc (gname ++ "t") m cells r (fun v Hv => Hnu v (action_names_if_t c tb fb v Hv)) ltac:(simpl in Hcok; destruct Hcok as [_ [Hcok_t _]]; pose proof (f_equal fst Ec) as Hf; cbn [fst] in Hf; rewrite Hf in Hcok_t; exact Hcok_t) ltac:(unfold lower_wires2; rewrite Et; cbn [fst snd]; exact Hin)).
      * apply (IHfb nt (gname ++ "f") m cells r (fun v Hv => Hnu v (action_names_if_f c tb fb v Hv)) ltac:(simpl in Hcok; destruct Hcok as [_ [_ Hcok_f]]; pose proof (f_equal fst Ec) as Hfc; cbn [fst] in Hfc; rewrite Hfc in Hcok_f; pose proof (f_equal fst Et) as Hft; cbn [fst] in Hft; rewrite Hft in Hcok_f; exact Hcok_f) ltac:(unfold lower_wires2; rewrite Ef; cbn [fst snd]; exact Hin)).
  - (* KSkip *) simpl in Hin. contradiction.
  - (* KUnsupported *) simpl in Hin. contradiction.
Qed.

Lemma lower_wires2_in_cell_neq_binop : forall width n1 gname a s rhs op m,
  In (calyx_Conn (s ++ ".in") rhs) (lower_wires2 width n1 gname a) ->
  (forall name, In (calyx_Cell name "std_wire" width) (snd (action_cells width n1 a)) -> forall op m, name <> binop_name op ++ nat_suffix m) ->
  s = binop_name op ++ nat_suffix m -> False.
Proof.
  intros width n1 gname a s rhs op m Hin Hcells Hs.
  pose proof (lower_wires2_in_cell width n1 gname a s rhs Hin) as Hcell.
  destruct Hcell as [[m' Hm'] | Hwire].
  - exact (inv_name_neq_binop m' op m (eq_trans (eq_sym Hm') Hs)).
  - exact (Hcells s Hwire op m Hs).
Qed.

Lemma dot_in_neq_binop_in : forall width n1 gname a s rhs op m,
  In (calyx_Conn (s ++ ".in") rhs) (lower_wires2 width n1 gname a) ->
  (forall name, In (calyx_Cell name "std_wire" width) (snd (action_cells width n1 a)) -> forall op m, name <> binop_name op ++ nat_suffix m) ->
  (s ++ ".in") <> (binop_name op ++ nat_suffix m) ++ ".in".
Proof.
  intros width n1 gname a s rhs op m Hin Hcells H.
  apply (append_inj_l s (binop_name op ++ nat_suffix m) ".in") in H.
  exact (lower_wires2_in_cell_neq_binop width n1 gname a s rhs op m Hin Hcells H).
Qed.

Lemma lower_wires2_lhs_neq_binop_in : forall width n1 gname a lhs rhs op m,
  In (calyx_Conn lhs rhs) (lower_wires2 width n1 gname a) ->
  (forall name, In (calyx_Cell name "std_wire" width) (snd (action_cells width n1 a)) -> forall op m, name <> binop_name op ++ nat_suffix m) ->
  lhs <> (binop_name op ++ nat_suffix m) ++ ".in".
Proof.
  intros width n1 gname a lhs rhs op m Hin Hcells.
  pose proof (lower_wires2_lhs_suffix width n1 gname a lhs rhs Hin) as Hs.
  destruct Hs as [Hl | [Hr | Hi]]; [destruct Hl as [s0 Hs0]; subst lhs; apply (dot_left_neq_dot_in s0 (binop_name op ++ nat_suffix m)) | destruct Hr as [s0 Hs0]; subst lhs; apply (dot_right_neq_dot_in s0 (binop_name op ++ nat_suffix m)) | destruct Hi as [s0 Hs0]; subst lhs; apply (dot_in_neq_binop_in width n1 gname a s0 rhs op m Hin Hcells)].
Qed.

Lemma dot_left_neq_dot_out : forall s t, s ++ ".left" <> t ++ ".out". Proof. intros. symmetry. apply (dot_out_neq_dot_left t s). Qed.
Lemma dot_right_neq_dot_out : forall s t, s ++ ".right" <> t ++ ".out". Proof. intros. symmetry. apply (dot_out_neq_dot_right t s). Qed.
Lemma dot_in_neq_dot_out : forall s t, s ++ ".in" <> t ++ ".out". Proof. intros. symmetry. apply (dot_out_neq_dot_in t s). Qed.
Lemma lower_wires_Hmiss : forall width n1 gname a a' port,
  (forall name, In (calyx_Cell name "std_wire" width) (snd (action_cells width n1 a)) -> forall op m, name <> binop_name op ++ nat_suffix m) ->
  (forall lhs, In lhs (action_names a) -> not_unop_name lhs) ->
  a1_rhs_port a' n1 port ->
  wire_lookup port (lower_wires2 width n1 gname a) = None.
Proof.
  intros width n1 gname a a' port Hcells Hnot_unop Hp. destruct Hp as [Hempty | Hrest].
  - subst port. apply (wire_lookup_none "" (lower_wires2 width n1 gname a)). intros lhs rhs Hin. pose proof (lower_wires2_lhs_suffix width n1 gname a lhs rhs Hin) as Hs. destruct Hs as [Hl | [Hr | Hi]]; [destruct Hl as [s Hs] | destruct Hr as [s Hs] | destruct Hi as [s Hs]]; subst lhs; destruct s; simpl; intro H; discriminate.
  - destruct Hrest as [Hlp | Hrest2].
    + destruct Hlp as [c [Hport Hcell]]. subst port.
      apply (wire_lookup_none (c ++ ".out") (lower_wires2 width n1 gname a)). intros lhs rhs Hin2. pose proof (lower_wires2_lhs_suffix width n1 gname a lhs rhs Hin2) as Hs2. destruct Hs2 as [Hl | [Hr | Hi]]; [destruct Hl as [s0 Hs0] | destruct Hr as [s0 Hs0] | destruct Hi as [s0 Hs0]]; subst lhs; [apply (dot_left_neq_dot_out s0 c) | apply (dot_right_neq_dot_out s0 c) | apply (dot_in_neq_dot_out s0 c)].
    + destruct Hrest2 as [Hvar | Hreg].
      * destruct Hvar as [v [Hport [Hv [Hrn [Hnbinop Hnunop]]]]]. subst port. apply (wire_lookup_none (v ++ ".out") (lower_wires2 width n1 gname a)). intros lhs rhs Hin. pose proof (lower_wires2_lhs_suffix width n1 gname a lhs rhs Hin) as Hs. destruct Hs as [Hl | [Hr | Hi]]; [destruct Hl as [s Hs] | destruct Hr as [s Hs] | destruct Hi as [s Hs]]; subst lhs; [apply (dot_left_neq_dot_out s v) | apply (dot_right_neq_dot_out s v) | apply (dot_in_neq_dot_out s v)].
      * destruct Hreg as [r [Hport Hrm]]. subst port. apply (wire_lookup_none (r ++ ".out") (lower_wires2 width n1 gname a)). intros lhs rhs Hin. pose proof (lower_wires2_lhs_suffix width n1 gname a lhs rhs Hin) as Hs. destruct Hs as [Hl | [Hrr | Hi]]; [destruct Hl as [s Hs] | destruct Hrr as [s Hs] | destruct Hi as [s Hs]]; subst lhs; [apply (dot_left_neq_dot_out s r) | apply (dot_right_neq_dot_out s r) | apply (dot_in_neq_dot_out s r)].
Qed.




Definition a1_conn_port (n1 : nat) (port : string) : Prop :=
  (exists op m, m < n1 /\ port = (binop_name op ++ nat_suffix m) ++ ".left") \/
  (exists op m, m < n1 /\ port = (binop_name op ++ nat_suffix m) ++ ".right") \/
  (exists m, m < n1 /\ port = ("inv" ++ nat_suffix m) ++ ".in") \/
  (exists lhs, port = lhs ++ ".in" /\ not_unop_name lhs).

Definition a1_conn_port_arith (n1 : nat) (port : string) : Prop :=
  (exists op m, m < n1 /\ port = (binop_name op ++ nat_suffix m) ++ ".left") \/
  (exists op m, m < n1 /\ port = (binop_name op ++ nat_suffix m) ++ ".right").

(* The ".in" port of a binary-operator cell's own output is dot-containing
   (`add0..in` / `add0.r.in`), so it is *not* a source-level `a1_conn_port`.
   These ports can never occur in `lower_wires2` (see
   `lower_wires_binop_dot_in_none` / `lower_wires_binop_dot_r_in_none`). *)
Definition a1_conn_port_binop (n1 : nat) (port : string) : Prop :=
  exists op m, m < n1 /\
    (port = ((binop_name op ++ nat_suffix m) ++ ".") ++ ".in" \/ port = ((binop_name op ++ nat_suffix m) ++ ".r") ++ ".in").

Lemma a1_conn_port_arith_conn : forall n1 port, a1_conn_port_arith n1 port -> a1_conn_port n1 port.
Proof.
  intros n1 port [Hl | Hr]; [left; exact Hl | right; left; exact Hr].
Qed.

Lemma a1_conn_port_arith_cell_none : forall n1 cells port, cells_dot_free cells = true -> a1_conn_port_arith n1 port -> cell_prim (strip_out port) cells = None.
Proof.
  intros n1 cells port Hdot [[op [m [Hm Hp]]] | [op [m [Hm Hp]]]]; subst port.
  - rewrite (strip_out_left (binop_name op ++ nat_suffix m)). apply (cell_prim_dot_neq (binop_name op ++ nat_suffix m) cells Hdot).
  - rewrite (strip_out_right (binop_name op ++ nat_suffix m)). apply (cell_prim_dot_any ((binop_name op ++ nat_suffix m) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix m)) Hdot).
Qed.
Lemma lower_wires_Hn : forall width n gname a,
  (forall op m e', wire_lookup ((binop_name op ++ nat_suffix m) ++ ".left") (lower_wires2 width n gname a) = Some (lower_rhs_at width (S m) e')) ->
  (forall op m l' r', wire_lookup ((binop_name op ++ nat_suffix m) ++ ".right") (lower_wires2 width n gname a) = Some (lower_rhs_at width (fst (lower_expr width (S m) l')) r')) ->
  (forall m e', wire_lookup (("inv" ++ nat_suffix m) ++ ".in") (lower_wires2 width n gname a) = Some (lower_rhs_at width (S m) e')) ->
  (forall lhs e', wire_lookup (lhs ++ ".in") (lower_wires2 width n gname a) = Some (lower_rhs_at width n e')) ->
  forall n1 port, a1_conn_port n1 port ->
  wire_lookup port (lower_wires2 width n gname a) <> None.
Proof.
  intros width n gname a Hl Hr Hi Hwi n1 port Hp.
  destruct Hp as [Hp | [Hp | [Hp | Hp]]].
  - destruct Hp as [op [m [Hm Hc]]]. subst port. intro Hnone. specialize (Hl op m (KConst 0)). unfold lower_rhs_at in Hl. rewrite Hl in Hnone. discriminate.
  - destruct Hp as [op [m [Hm Hc]]]. subst port. intro Hnone. specialize (Hr op m (KConst 0) (KConst 0)). unfold lower_rhs_at in Hr. rewrite Hr in Hnone. discriminate.
  - destruct Hp as [m [Hm Hc]]. subst port. intro Hnone. specialize (Hi m (KConst 0)). unfold lower_rhs_at in Hi. rewrite Hi in Hnone. discriminate.
  - destruct Hp as [lhs [Hc Hnu]]. subst port. intro Hnone. specialize (Hwi lhs (KConst 0)). unfold lower_rhs_at in Hwi. rewrite Hwi in Hnone. discriminate.
Qed.















Lemma lower_wires_Pd_w : forall width n gname a,
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  forall n1 port r, fst (lower_action width n gname a) <= n1 ->
  
  wire_lookup port (lower_wires2 width n gname a) = Some r ->
  a1_rhs_port a n1 (rhs_port r).
Proof.
  intros width n gname a Hnbinop Hnunop. revert n gname Hnbinop Hnunop.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros n gname Hnbinop Hnunop n1 port r Hn1 Hw; unfold lower_wires2; cbn [lower_action].
  - destruct (lower_expr width n e) as [ne [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. unfold lower_wires2 in Hw. cbn [lower_action] in Hw. rewrite Ee in Hw. cbn [fst snd] in Hw. apply (lower_conns_Pd_w width n n1 (KWrite reg e) e port r Hnbinop Hnunop (fun v Hv => Hv) (fun v Hv => expr_vars_in_expr_names e v Hv) (fun r0 Hr0 => Hr0) ltac:(unfold lower_action in Hn1; rewrite Ee in Hn1; cbn [fst] in Hn1; rewrite (f_equal fst Ee); exact Hn1)). unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hw.
  - destruct (lower_expr width n e) as [ne [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. unfold lower_wires2 in Hw. cbn [lower_action] in Hw. rewrite Ee in Hw. cbn [fst snd] in Hw.
    set (Hnbe := fun v Hv => Hnbinop v (or_intror Hv)).
    set (Hnue := fun v Hv => Hnunop v (or_intror Hv)).
    rewrite (wire_lookup_app port cs) in Hw.
    destruct (wire_lookup port cs) as [r1|] eqn:Hw1.
    + injection Hw as Hw'. subst r. apply (lower_conns_Pd_w width n n1 (KAssign lhs e) e port r1 Hnbe Hnue (fun v Hv => or_intror Hv) (fun v Hv => expr_vars_in_expr_names e v Hv) (fun r0 Hr0 => Hr0) ltac:(unfold lower_action in Hn1; rewrite Ee in Hn1; cbn [fst] in Hn1; rewrite (f_equal fst Ee); exact Hn1)). unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hw1.
    + simpl in Hw. destruct (String.eqb (lhs ++ ".in") port) eqn:E.
      * simpl in Hw. injection Hw as Hw'. subst r. simpl.
        rewrite <- (lower_rhs_at_Ee width n e ne cs rhs ccl Ee). apply (lower_rhs_Prh width n n1 (KAssign lhs e) e Hnbe Hnue (fun v Hv => or_intror Hv) (fun v Hv => expr_vars_in_expr_names e v Hv) (fun r0 Hr0 => Hr0)). unfold lower_action in Hn1. rewrite Ee in Hn1. cbn [fst] in Hn1. rewrite (f_equal fst Ee). exact Hn1.
      * simpl in Hw. discriminate.
  - destruct (lower_action width n (gname ++ "a") a1) as [na [[w1 g1] c1]] eqn:Ea1. destruct (lower_action width na (gname ++ "b") a2) as [nb [[w2 g2] c2]] eqn:Ea2. cbn [fst snd]. unfold lower_wires2 in Hw. cbn [lower_action] in Hw. rewrite Ea1, Ea2 in Hw. cbn [fst snd] in Hw.
    rewrite (wire_lookup_app port w2) in Hw. destruct (wire_lookup port w2) as [r1|] eqn:Hw1.
    + injection Hw as Hw'. subst r. apply (a1_rhs_port_mono_action a2 (KSeq a1 a2) n1 (rhs_port r1) (action_vars_seq_r a1 a2) (read_names_seq_r a1 a2) (action_regs_seq_r a1 a2)). apply (IHa2 na (gname ++ "b") (fun v Hv => Hnbinop v (action_names_seq_r a1 a2 v Hv)) (fun v Hv => Hnunop v (action_names_seq_r a1 a2 v Hv)) n1 port r1 ltac:(cbn [lower_action] in Hn1; rewrite Ea1, Ea2 in Hn1; cbn [fst snd] in Hn1; rewrite (f_equal fst Ea2); exact Hn1)). unfold lower_wires2. cbn [lower_action]. rewrite Ea2. cbn [fst snd]. exact Hw1.
    + simpl in Hw. apply (a1_rhs_port_mono_action a1 (KSeq a1 a2) n1 (rhs_port r) (action_vars_seq_l a1 a2) (read_names_seq_l a1 a2) (action_regs_seq_l a1 a2)). apply (IHa1 n (gname ++ "a") (fun v Hv => Hnbinop v (action_names_seq_l a1 a2 v Hv)) (fun v Hv => Hnunop v (action_names_seq_l a1 a2 v Hv)) n1 port r ltac:(cbn [lower_action] in Hn1; rewrite Ea1, Ea2 in Hn1; cbn [fst snd] in Hn1; rewrite (f_equal fst Ea1); pose proof (lower_action_counter_ge width na (gname ++ "b") a2) as Hge2; rewrite Ea2 in Hge2; cbn [fst] in Hge2; exact (@Nat.le_trans na nb n1 Hge2 Hn1))). unfold lower_wires2. cbn [lower_action]. rewrite Ea1. cbn [fst snd]. exact Hw.
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec. destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et. destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd]. unfold lower_wires2 in Hw. cbn [lower_action] in Hw. rewrite Ec, Et, Ef in Hw. cbn [fst snd] in Hw.
    rewrite (wire_lookup_app port gcond) in Hw. destruct (wire_lookup port gcond) as [r1|] eqn:Hw1.
    + injection Hw as Hw'. subst r. apply (lower_conns_Pd_w width n n1 (KIf c tb fb) c port r1 (fun v Hv => Hnbinop v (action_names_if_c c tb fb v Hv)) (fun v Hv => Hnunop v (action_names_if_c c tb fb v Hv)) (fun v Hv => action_vars_if_c c tb fb v Hv) (fun v Hv => read_names_if_c c tb fb v (expr_vars_in_expr_names c v Hv)) (fun r0 Hr0 => action_regs_if_c c tb fb r0 Hr0) ltac:(cbn [lower_action] in Hn1; rewrite Ec in Hn1; cbn [fst snd] in Hn1; rewrite Et, Ef in Hn1; cbn [fst snd] in Hn1; rewrite (f_equal fst Ec); pose proof (lower_action_counter_ge width nc (gname ++ "t") tb) as Hget; rewrite Et in Hget; cbn [fst] in Hget; pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hgef; rewrite Ef in Hgef; cbn [fst] in Hgef; exact (@Nat.le_trans nc nf n1 (@Nat.le_trans nc nt nf Hget Hgef) Hn1))). unfold lower_conns_at. rewrite Ec. cbn [fst snd]. exact Hw1.
    + simpl in Hw. rewrite (wire_lookup_app port w1) in Hw. destruct (wire_lookup port w1) as [r2|] eqn:Hw2.
      * injection Hw as Hw'. subst r. apply (a1_rhs_port_mono_action tb (KIf c tb fb) n1 (rhs_port r2) (action_vars_if_t c tb fb) (read_names_if_t c tb fb) (action_regs_if_t c tb fb)). apply (IHtb nc (gname ++ "t") (fun v Hv => Hnbinop v (action_names_if_t c tb fb v Hv)) (fun v Hv => Hnunop v (action_names_if_t c tb fb v Hv)) n1 port r2 ltac:(cbn [lower_action] in Hn1; rewrite Ec in Hn1; cbn [fst snd] in Hn1; rewrite Et, Ef in Hn1; cbn [fst snd] in Hn1; rewrite (f_equal fst Et); pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hgef; rewrite Ef in Hgef; cbn [fst] in Hgef; exact (@Nat.le_trans nt nf n1 Hgef Hn1))). unfold lower_wires2. cbn [lower_action]. rewrite Et. cbn [fst snd]. exact Hw2.
      * simpl in Hw. apply (a1_rhs_port_mono_action fb (KIf c tb fb) n1 (rhs_port r) (action_vars_if_f c tb fb) (read_names_if_f c tb fb) (action_regs_if_f c tb fb)). apply (IHfb nt (gname ++ "f") (fun v Hv => Hnbinop v (action_names_if_f c tb fb v Hv)) (fun v Hv => Hnunop v (action_names_if_f c tb fb v Hv)) n1 port r ltac:(cbn [lower_action] in Hn1; rewrite Ec in Hn1; cbn [fst snd] in Hn1; rewrite Et, Ef in Hn1; cbn [fst snd] in Hn1; rewrite (f_equal fst Ef); exact Hn1)). unfold lower_wires2. cbn [lower_action]. rewrite Ef. cbn [fst snd]. exact Hw.
  - simpl in Hw. congruence.
  - simpl in Hw. congruence.
Qed.



Lemma a1_conn_port_in_rhs : forall width n gname a,
  (forall op m e', wire_lookup ((binop_name op ++ nat_suffix m) ++ ".left") (lower_wires2 width n gname a) = Some (lower_rhs_at width (S m) e')) ->
  (forall op m l' r', wire_lookup ((binop_name op ++ nat_suffix m) ++ ".right") (lower_wires2 width n gname a) = Some (lower_rhs_at width (fst (lower_expr width (S m) l')) r')) ->
  (forall m e', wire_lookup (("inv" ++ nat_suffix m) ++ ".in") (lower_wires2 width n gname a) = Some (lower_rhs_at width (S m) e')) ->
  (forall lhs e', wire_lookup (lhs ++ ".in") (lower_wires2 width n gname a) = Some (lower_rhs_at width n e')) ->
  forall n1 port r, a1_conn_port n1 port ->
  n <= n1 ->
  wire_lookup port (lower_wires2 width n gname a) = Some r ->
  a1_rhs_port a n1 (rhs_port r).
Proof.
  intros width n gname a Hl Hr Hi Hwi n1 port r Hp Hn Hw.
  destruct Hp as [Hp | [Hp | [Hp | [lhs [Hp Hnu]]]]].
  - destruct Hp as [op [m [Hm Hp]]]. subst port. rewrite (Hl op m (KConst 0)) in Hw. injection Hw as Hw'. subst r. simpl.
    apply (lower_rhs_Prh width (S m) n1 a (KConst 0) not_binop_name_nil not_unop_name_nil (fun v Hv => match Hv with end) (fun v Hv => match Hv with end) (fun r0 Hr0 => match Hr0 with end)). cbn [lower_expr fst]. lia.
  - destruct Hp as [op [m [Hm Hp]]]. subst port. rewrite (Hr op m (KConst 0) (KConst 0)) in Hw. injection Hw as Hw'. subst r. simpl.
    apply (lower_rhs_Prh width (fst (lower_expr width (S m) (KConst 0))) n1 a (KConst 0) not_binop_name_nil not_unop_name_nil (fun v Hv => match Hv with end) (fun v Hv => match Hv with end) (fun r0 Hr0 => match Hr0 with end)). cbn [lower_expr fst]. lia.
  - destruct Hp as [m [Hm Hp]]. subst port. rewrite (Hi m (KConst 0)) in Hw. injection Hw as Hw'. subst r. simpl.
    apply (lower_rhs_Prh width (S m) n1 a (KConst 0) not_binop_name_nil not_unop_name_nil (fun v Hv => match Hv with end) (fun v Hv => match Hv with end) (fun r0 Hr0 => match Hr0 with end)). cbn [lower_expr fst]. lia.
  - subst port. rewrite (Hwi lhs (KConst 0)) in Hw. injection Hw as Hw'. subst r. simpl.
    apply (lower_rhs_Prh width n n1 a (KConst 0) not_binop_name_nil not_unop_name_nil (fun v Hv => match Hv with end) (fun v Hv => match Hv with end) (fun r0 Hr0 => match Hr0 with end)). cbn [lower_expr fst]. lia.
Qed.



Lemma a1_rhs_port_conn_nonempty : forall width n gname a,
  (forall name, In (calyx_Cell name "std_wire" width) (snd (action_cells width n a)) -> forall op m, name <> binop_name op ++ nat_suffix m) ->
  forall n1 port, a1_rhs_port a n1 port ->
  wire_lookup port (lower_wires2 width n gname a) <> None ->
  a1_conn_port n1 port.
Proof.
  intros width n gname a Hcells n1 port Hp Hne.
  destruct Hp as [Hempty | Hrest].
  - subst port. exfalso. apply Hne. apply (wire_lookup_none "" (lower_wires2 width n gname a)). intros lhs rhs Hin. pose proof (lower_wires2_lhs_suffix width n gname a lhs rhs Hin) as Hs. destruct Hs as [Hl | [Hr | Hi]]; [destruct Hl as [s0 Hs0] | destruct Hr as [s0 Hs0] | destruct Hi as [s0 Hs0]]; subst lhs; intro H; destruct s0; simpl in H; discriminate.
  - destruct Hrest as [Hlp | Hrest2].
    + destruct Hlp as [c [Hport Hcell]]. subst port. exfalso. apply Hne. apply (wire_lookup_none (c ++ ".out") (lower_wires2 width n gname a)). intros lhs rhs Hin2. pose proof (lower_wires2_lhs_suffix width n gname a lhs rhs Hin2) as Hs2. destruct Hs2 as [Hl | [Hr | Hi]]; [destruct Hl as [s0 Hs0] | destruct Hr as [s0 Hs0] | destruct Hi as [s0 Hs0]]; subst lhs; [apply (dot_left_neq_dot_out s0 c) | apply (dot_right_neq_dot_out s0 c) | apply (dot_in_neq_dot_out s0 c)].
    + destruct Hrest2 as [Hvar | Hreg].
      * destruct Hvar as [v [Hport [Hv [Hrn [Hnbinop Hnunop]]]]]. subst port. exfalso. apply Hne. apply (wire_lookup_none (v ++ ".out") (lower_wires2 width n gname a)). intros lhs rhs Hin. pose proof (lower_wires2_lhs_suffix width n gname a lhs rhs Hin) as Hs. destruct Hs as [Hl | [Hr | Hi]]; [destruct Hl as [s0 Hs0] | destruct Hr as [s0 Hs0] | destruct Hi as [s0 Hs0]]; subst lhs; [apply (dot_left_neq_dot_out s0 v) | apply (dot_right_neq_dot_out s0 v) | apply (dot_in_neq_dot_out s0 v)].
      * destruct Hreg as [r [Hport Hrm]]. subst port. exfalso. apply Hne. apply (wire_lookup_none (r ++ ".out") (lower_wires2 width n gname a)). intros lhs rhs Hin. pose proof (lower_wires2_lhs_suffix width n gname a lhs rhs Hin) as Hs. destruct Hs as [Hl | [Hrr | Hi]]; [destruct Hl as [s0 Hs0] | destruct Hrr as [s0 Hs0] | destruct Hi as [s0 Hs0]]; subst lhs; [apply (dot_left_neq_dot_out s0 r) | apply (dot_right_neq_dot_out s0 r) | apply (dot_in_neq_dot_out s0 r)].
Qed.


Lemma wire_lookup_app_some_w1 : forall port w1 w2 r,
  wire_lookup port (w1 ++ w2) = Some r ->
  (wire_lookup port w1 = Some r) \/ (wire_lookup port w1 = None /\ wire_lookup port w2 = Some r).
Proof.
  intros port w1 w2 r H. rewrite (wire_lookup_app port w1 w2) in H.
  destruct (wire_lookup port w1) as [r1|] eqn:Hw1; simpl in H.
  - left. congruence.
  - right. split; [reflexivity | exact H].
Qed.

Lemma closed_wires_app_left_P3 : forall f (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall width regs cells w1 w2 rhs n, (forall p, P n p -> wire_lookup p w2 = None) -> (forall p, Q n p -> wire_lookup p w1 <> None) -> P n (rhs_port rhs) -> closed_rhs f width regs cells (w1 ++ w2) rhs -> closed_rhs f width regs cells w1 rhs) /\
  (forall width regs cells w1 w2 port n, (forall p, P n p -> wire_lookup p w2 = None) -> (forall p, Q n p -> wire_lookup p w1 <> None) -> P n port -> closed_port f width regs cells (w1 ++ w2) port -> closed_port f width regs cells w1 port).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs cells w1 w2 rhs n Hmiss Hn Prh H. simpl in H. exfalso. exact H.
    + intros width regs cells w1 w2 port n Hmiss Hn Hp H. simpl in H. exfalso. exact H.
  - split.
    + intros width regs cells w1 w2 rhs n Hmiss Hn Prh H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| exact H].
      simpl. apply (IHp width regs cells w1 w2 s n Hmiss Hn Prh H).
    + intros width regs cells w1 w2 port n Hmiss Hn Hp H. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in H.
      * destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
        destruct (String.eqb prim "std_add") eqn:Eadd; [apply String.eqb_eq in Eadd; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_sub") eqn:Esub; [apply String.eqb_eq in Esub; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_and") eqn:Eand; [apply String.eqb_eq in Eand; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_or") eqn:Eor; [apply String.eqb_eq in Eor; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_xor") eqn:Exor; [apply String.eqb_eq in Exor; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_eq") eqn:Eeq; [apply String.eqb_eq in Eeq; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_lsh") eqn:Elsh; [apply String.eqb_eq in Elsh; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_rsh") eqn:Ersh; [apply String.eqb_eq in Ersh; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_lt") eqn:Elt; [apply String.eqb_eq in Elt; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_le") eqn:Ele; [apply String.eqb_eq in Ele; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_gt") eqn:Egt; [apply String.eqb_eq in Egt; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_ge") eqn:Ege; [apply String.eqb_eq in Ege; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_neq") eqn:Eneq; [apply String.eqb_eq in Eneq; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; simpl in H; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [simpl; rewrite Hw1; apply (IHr width regs cells w1 w2 r n Hmiss Hn (Pd_i n w1 w2 port r Hp Hw) H) | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq n port Hp)); exact Hw1n] | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; simpl in H; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [simpl; rewrite Hw1; apply (IHr width regs cells w1 w2 r n Hmiss Hn (Pd_i n w1 w2 port r Hp Hw) H) | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq n port Hp)); exact Hw1n] | exfalso; exact H] |].
        exact H.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw; simpl in H; [destruct (wire_lookup_app_some_w1 port w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [simpl; rewrite Hw1; apply (IHr width regs cells w1 w2 r n Hmiss Hn (Pd_w n w1 w2 port r Hp Hw) H) | exfalso; rewrite (Hmiss port Hp) in Hw2; discriminate] |].
        rewrite (wire_lookup_app_left_none port w1 w2 (Hmiss port Hp) Hw).
        destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw2; simpl in H; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r2 Hw2) as [Hw21 | [Hw21n Hw22]]; [simpl; rewrite Hw21; apply (IHr width regs cells w1 w2 r2 n Hmiss Hn (Pd_i n w1 w2 port r2 Hp Hw2) H) | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq n port Hp)); exact Hw21n] | exfalso; exact H].
Qed.

Lemma closed_rhs_S_sig : forall f width regs cells wires s, closed_rhs (S f) width regs cells wires (calyx_Sig s) = closed_port f width regs cells wires s.
Proof. intros. reflexivity. Qed.

Lemma closed_rhs_S_const : forall f width regs cells wires (ww vv : nat), closed_rhs (S f) width regs cells wires (calyx_Const ww vv) = True.
Proof. intros. reflexivity. Qed.

Lemma closed_rhs_sig_wires_app_left : forall (f : nat) (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  forall width regs cells w1 w2 v n,
  (forall p, P n p -> wire_lookup p w2 = None) -> (forall p, Q n p -> wire_lookup p w1 <> None) ->
  P n (v ++ ".out") ->
  closed_rhs f width regs cells (w1 ++ w2) (calyx_Sig (v ++ ".out")) -> closed_rhs f width regs cells w1 (calyx_Sig (v ++ ".out")).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 v n Hmiss Hn Hp H.
  destruct f as [|f'].
  - simpl in H. exfalso. exact H.
  - rewrite (closed_rhs_S_sig f' width regs cells (w1 ++ w2) (v ++ ".out")) in H. rewrite (closed_rhs_S_sig f' width regs cells w1 (v ++ ".out")). destruct (closed_wires_app_left_P3 f' P Q Pd_l Pd_r Pd_i Pd_iq Pd_w) as [Crhs Cport]. exact (Cport width regs cells w1 w2 (v ++ ".out") n Hmiss Hn Hp H).
Qed.

Lemma closed_rhs_const_wires_app_left : forall (f : nat) (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  forall width regs cells w1 w2 (ww vv : nat) n,
  (forall p, P n p -> wire_lookup p w2 = None) -> (forall p, Q n p -> wire_lookup p w1 <> None) ->
  closed_rhs f width regs cells (w1 ++ w2) (calyx_Const ww vv) -> closed_rhs f width regs cells w1 (calyx_Const ww vv).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 ww vv n Hmiss Hn H.
  destruct f as [|f'].
  - simpl in H. exfalso. exact H.
  - rewrite (closed_rhs_S_const f' width regs cells (w1 ++ w2) ww vv) in H. rewrite (closed_rhs_S_const f' width regs cells w1 ww vv). exact H.
Qed.

Lemma eval_wires_app_left_P3 : forall f (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall width regs cells w1 w2 rhs n, (forall p, P n p -> wire_lookup p w2 = None) -> (forall p, Q n p -> wire_lookup p w1 <> None) -> P n (rhs_port rhs) -> eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) rhs = eval_rhs f width regs (fun _ => 0) cells w1 rhs) /\
  (forall width regs cells w1 w2 port n, (forall p, P n p -> wire_lookup p w2 = None) -> (forall p, Q n p -> wire_lookup p w1 <> None) -> P n port -> eval_port f width regs (fun _ => 0) cells (w1 ++ w2) port = eval_port f width regs (fun _ => 0) cells w1 port).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs cells w1 w2 rhs n Hmiss Hn Prh. simpl. reflexivity.
    + intros width regs cells w1 w2 port n Hmiss Hn Hp. simpl. reflexivity.
  - split.
    + intros width regs cells w1 w2 rhs n Hmiss Hn Prh. simpl. destruct rhs as [s | w v]; simpl; [| reflexivity].
      apply (IHp width regs cells w1 w2 s n Hmiss Hn Prh).
    + intros width regs cells w1 w2 port n Hmiss Hn Hp. simpl.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl.
      * destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_add") eqn:Eadd; [apply String.eqb_eq in Eadd; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_sub") eqn:Esub; [apply String.eqb_eq in Esub; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_and") eqn:Eand; [apply String.eqb_eq in Eand; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_or") eqn:Eor; [apply String.eqb_eq in Eor; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_xor") eqn:Exor; [apply String.eqb_eq in Exor; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_eq") eqn:Eeq; [apply String.eqb_eq in Eeq; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_lsh") eqn:Elsh; [apply String.eqb_eq in Elsh; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_rsh") eqn:Ersh; [apply String.eqb_eq in Ersh; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_lt") eqn:Elt; [apply String.eqb_eq in Elt; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_le") eqn:Ele; [apply String.eqb_eq in Ele; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_gt") eqn:Egt; [apply String.eqb_eq in Egt; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_ge") eqn:Ege; [apply String.eqb_eq in Ege; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_neq") eqn:Eneq; [apply String.eqb_eq in Eneq; subst prim; rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") n Hmiss Hn (Pd_l cells n port Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") n Hmiss Hn (Pd_r cells n port Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; simpl; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [simpl; rewrite Hw1; rewrite (IHr width regs cells w1 w2 r n Hmiss Hn (Pd_i n w1 w2 port r Hp Hw)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq n port Hp)); exact Hw1n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r1|] eqn:Hw1'; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r1) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1'; reflexivity); rewrite Hw in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq n port Hp)); exact Hw1']] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; simpl; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [simpl; rewrite Hw1; rewrite (IHr width regs cells w1 w2 r n Hmiss Hn (Pd_i n w1 w2 port r Hp Hw)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq n port Hp)); exact Hw1n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r1|] eqn:Hw1'; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r1) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1'; reflexivity); rewrite Hw in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq n port Hp)); exact Hw1']] |].
        reflexivity.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw; simpl; [destruct (wire_lookup_app_some_w1 port w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [simpl; rewrite Hw1; rewrite (IHr width regs cells w1 w2 r n Hmiss Hn (Pd_w n w1 w2 port r Hp Hw)); reflexivity | exfalso; rewrite (Hmiss port Hp) in Hw2; discriminate] |].
        rewrite (wire_lookup_app_left_none port w1 w2 (Hmiss port Hp) Hw).
        destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw2; simpl; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r2 Hw2) as [Hw3 | [Hw3n Hw4]]; [simpl; rewrite Hw3; rewrite (IHr width regs cells w1 w2 r2 n Hmiss Hn (Pd_i n w1 w2 port r2 Hp Hw2)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq n port Hp)); exact Hw3n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r3|] eqn:Hw5; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r3) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw5; reflexivity); rewrite Hw2 in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq n port Hp)); exact Hw5]].
Qed.



Lemma eval_rhs_S_sig : forall f width regs cells wires s, eval_rhs (S f) width regs (fun _ => 0) cells wires (calyx_Sig s) = eval_port f width regs (fun _ => 0) cells wires s.
Proof. intros. reflexivity. Qed.

Lemma eval_rhs_S_const : forall f width regs cells wires (ww vv : nat), eval_rhs (S f) width regs (fun _ => 0) cells wires (calyx_Const ww vv) = vv.
Proof. intros. reflexivity. Qed.

Lemma eval_rhs_sig_wires_app_left : forall (f : nat) (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  forall width regs cells w1 w2 v n,
  (forall p, P n p -> wire_lookup p w2 = None) -> (forall p, Q n p -> wire_lookup p w1 <> None) ->
  P n (v ++ ".out") ->
  eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) (calyx_Sig (v ++ ".out")) = eval_rhs f width regs (fun _ => 0) cells w1 (calyx_Sig (v ++ ".out")).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 v n Hmiss Hn Hp.
  destruct f as [|f'].
  - simpl. reflexivity.
  - rewrite (eval_rhs_S_sig f' width regs cells (w1 ++ w2) (v ++ ".out")). rewrite (eval_rhs_S_sig f' width regs cells w1 (v ++ ".out")). destruct (eval_wires_app_left_P3 f' P Q Pd_l Pd_r Pd_i Pd_iq Pd_w) as [Erh Eport]. exact (Eport width regs cells w1 w2 (v ++ ".out") n Hmiss Hn Hp).
Qed.

Lemma eval_rhs_const_wires_app_left : forall (f : nat) (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  forall width regs cells w1 w2 (ww vv : nat) n,
  (forall p, P n p -> wire_lookup p w2 = None) -> (forall p, Q n p -> wire_lookup p w1 <> None) ->
  eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) (calyx_Const ww vv) = eval_rhs f width regs (fun _ => 0) cells w1 (calyx_Const ww vv).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 ww vv n Hmiss Hn.
  destruct f as [|f'].
  - simpl. reflexivity.
  - rewrite (eval_rhs_S_const f' width regs cells (w1 ++ w2) ww vv). rewrite (eval_rhs_S_const f' width regs cells w1 ww vv). reflexivity.
Qed.


Lemma groups_closed_wires_app_left_P5 : forall f (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  forall width regs cells w1 w2 groups n,
  (forall p, P n p -> wire_lookup p w2 = None) ->
  (forall p, Q n p -> wire_lookup p w1 <> None) ->
  (forall v, P n (v ++ ".out")) ->
  (forall rhs, (exists v, rhs = calyx_Sig (v ++ ".out")) \/ (exists w v, rhs = calyx_Const w v)) ->
  groups_closed f width regs cells (w1 ++ w2) groups -> groups_closed f width regs cells w1 groups.
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 groups n. induction groups as [|g rest IH]; intros Hmiss Hn Prh Hshape H.
  - exact H.
  - destruct g as [n0 conns | g'].
    + simpl in H. destruct H as [Hr Hrest]. simpl. split; [| apply (IH Hmiss Hn Prh Hshape Hrest)].
      destruct (find_in conns) as [[reg0 rhs]|] eqn:F; [simpl in Hr | exact Hr].
      destruct rhs as [s | w v].
      * destruct (Hshape (calyx_Sig s)) as [Hs | Hc].
        -- destruct Hs as [v0 Hs0]. injection Hs0 as Hs1. subst s. exact (closed_rhs_sig_wires_app_left f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 v0 n Hmiss Hn (Prh v0) Hr).
        -- destruct Hc as [w0 [v0 Hc0]]. discriminate Hc0.
      * exact (closed_rhs_const_wires_app_left f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 w v n Hmiss Hn Hr).
    + simpl in H. simpl. apply (IH Hmiss Hn Prh Hshape H).
Qed.

Lemma ccd_wires_app_left_P5 : forall d f (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  forall width regs cells w1 w2 groups c n,
  (forall p, P n p -> wire_lookup p w2 = None) ->
  (forall p, Q n p -> wire_lookup p w1 <> None) ->
  (forall v, P n (v ++ ".out")) ->
  (forall rhs, (exists v, rhs = calyx_Sig (v ++ ".out")) \/ (exists w v, rhs = calyx_Const w v)) ->
  control_closed_depth2 d f width regs cells (w1 ++ w2) groups c -> control_closed_depth2 d f width regs cells w1 groups c.
Proof.
  intros d f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w. induction d as [|d' IH]; intros width regs cells w1 w2 groups c n Hmiss Hn Prh Hshape H.
  - simpl in H. destruct c as [steps | g | cond tb fb]; simpl; [exfalso; exact H | apply (groups_closed_wires_app_left_P5 f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 groups n Hmiss Hn Prh Hshape H) | exfalso; exact H].
  - simpl in H. destruct c as [steps | g | cond tb fb]; simpl.
    + apply Forall_forall. intros x Hx. apply Forall_forall with (x := x) in H; [exact (IH width regs cells w1 w2 groups x n Hmiss Hn Prh Hshape H) | exact Hx].
    + apply (groups_closed_wires_app_left_P5 f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 groups n Hmiss Hn Prh Hshape H).
    + destruct H as [Hc [Ht Hf]]. destruct cond as [s | w v].
      * destruct (Hshape (calyx_Sig s)) as [Hs | Hc'].
        -- destruct Hs as [v0 Hs0]. injection Hs0 as Hs1. subst s. split; [exact (closed_rhs_sig_wires_app_left f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 v0 n Hmiss Hn (Prh v0) Hc) | split; [exact (IH width regs cells w1 w2 groups tb n Hmiss Hn Prh Hshape Ht) | exact (IH width regs cells w1 w2 groups fb n Hmiss Hn Prh Hshape Hf)]].
        -- destruct Hc' as [w0 [v0 Hc0]]. discriminate Hc0.
      * split; [exact (closed_rhs_const_wires_app_left f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 w v n Hmiss Hn Hc) | split; [exact (IH width regs cells w1 w2 groups tb n Hmiss Hn Prh Hshape Ht) | exact (IH width regs cells w1 w2 groups fb n Hmiss Hn Prh Hshape Hf)]].
Qed.


Lemma groups_closed_wires_app_left_P3 : forall f (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  forall width regs cells w1 w2 groups n,
  (forall p, P n p -> wire_lookup p w2 = None) ->
  (forall p, Q n p -> wire_lookup p w1 <> None) ->
  (forall rhs, P n (rhs_port rhs)) ->
  groups_closed f width regs cells (w1 ++ w2) groups -> groups_closed f width regs cells w1 groups.
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 groups n. induction groups as [|g rest IH]; intros Hmiss Hn Prh H.
  - exact H.
  - destruct g as [n0 conns | g'].
    + simpl in H. destruct H as [Hr Hrest]. simpl. split; [| apply (IH Hmiss Hn Prh Hrest)].
      destruct (find_in conns) as [[reg0 rhs]|] eqn:F; [simpl in Hr; destruct (closed_wires_app_left_P3 f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w) as [Crhs Cport]; exact (Crhs width regs cells w1 w2 rhs n Hmiss Hn (Prh rhs) Hr) | exact Hr].
    + simpl in H. simpl. apply (IH Hmiss Hn Prh H).
Qed.
Lemma ccd_wires_app_left_P3 : forall d f (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  forall width regs cells w1 w2 groups c n,
  (forall p, P n p -> wire_lookup p w2 = None) ->
  (forall p, Q n p -> wire_lookup p w1 <> None) ->
  (forall rhs, P n (rhs_port rhs)) ->
  control_closed_depth2 d f width regs cells (w1 ++ w2) groups c -> control_closed_depth2 d f width regs cells w1 groups c.
Proof.
  intros d f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w. induction d as [|d' IH]; intros width regs cells w1 w2 groups c n Hmiss Hn Prh H.
  - simpl in H. destruct c as [steps | g | cond tb fb]; simpl; [exfalso; exact H | apply (groups_closed_wires_app_left_P3 f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 groups n Hmiss Hn Prh H) | exfalso; exact H].
  - simpl in H. destruct c as [steps | g | cond tb fb]; simpl.
    + apply Forall_forall. intros x Hx. apply Forall_forall with (x := x) in H; [exact (IH width regs cells w1 w2 groups x n Hmiss Hn Prh H) | exact Hx].
    + apply (groups_closed_wires_app_left_P3 f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 groups n Hmiss Hn Prh H).
    + destruct H as [Hc [Ht Hf]]. destruct (closed_wires_app_left_P3 f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w) as [Crhs Cport]. split; [exact (Crhs width regs cells w1 w2 cond n Hmiss Hn (Prh cond) Hc) | split; [exact (IH width regs cells w1 w2 groups tb n Hmiss Hn Prh Ht) | exact (IH width regs cells w1 w2 groups fb n Hmiss Hn Prh Hf)]].
Qed.

Lemma string_length_app : forall s1 s2, String.length (String.append s1 s2) = String.length s1 + String.length s2.
Proof.
  induction s1 as [|c s1 IH]; intros s2; simpl; [reflexivity |].
  rewrite IH. reflexivity.
Qed.

Lemma strip_out_out : forall c, strip_out (c ++ ".out") = c.
Proof.
  intros c. unfold strip_out. rewrite (string_length_app c ".out"). simpl. replace (String.length c + 4 - 4) with (String.length c) by lia. apply (substring_prefix c ".out").
Qed.

Lemma binop_prim_neq_std_not : forall op, binop_prim op <> "std_not".
Proof.
  intros op. unfold binop_prim.
  destruct (String.eqb op "sub"); destruct (String.eqb op "and"); destruct (String.eqb op "or"); destruct (String.eqb op "xor"); destruct (String.eqb op "eq"); destruct (String.eqb op "lsl"); destruct (String.eqb op "lsr"); destruct (String.eqb op "lt"); destruct (String.eqb op "le"); destruct (String.eqb op "gt"); destruct (String.eqb op "ge"); destruct (String.eqb op "neq"); simpl; discriminate.
Qed.

Lemma binop_prim_neq_std_wire : forall op, binop_prim op <> "std_wire".
Proof.
  intros op. unfold binop_prim.
  destruct (String.eqb op "sub"); destruct (String.eqb op "and"); destruct (String.eqb op "or"); destruct (String.eqb op "xor"); destruct (String.eqb op "eq"); destruct (String.eqb op "lsl"); destruct (String.eqb op "lsr"); destruct (String.eqb op "lt"); destruct (String.eqb op "le"); destruct (String.eqb op "gt"); destruct (String.eqb op "ge"); destruct (String.eqb op "neq"); simpl; discriminate.
Qed.

Lemma binop_prim_neq_std_reg : forall op, binop_prim op <> "std_reg".
Proof.
  intros op. unfold binop_prim.
  destruct (String.eqb op "sub"); destruct (String.eqb op "and"); destruct (String.eqb op "or"); destruct (String.eqb op "xor"); destruct (String.eqb op "eq"); destruct (String.eqb op "lsl"); destruct (String.eqb op "lsr"); destruct (String.eqb op "lt"); destruct (String.eqb op "le"); destruct (String.eqb op "gt"); destruct (String.eqb op "ge"); destruct (String.eqb op "neq"); simpl; discriminate.
Qed.

Lemma cell_prim_empty_not_binop : forall cells,
  (forall n p w, In (calyx_Cell n p w) cells -> (exists op m, n = binop_name op ++ nat_suffix m) \/ (exists m, n = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  forall op, cell_prim "" cells <> Some (binop_prim op).
Proof.
  intros cells Hnames op Hcp.
  destruct (cell_prim_some_in "" (binop_prim op) cells Hcp) as [w Hin].
  pose proof (Hnames "" (binop_prim op) w Hin) as Hn.
  destruct Hn as [Hb | [Hi | [Hw | Hr]]].
  - destruct Hb as [op' [m Hm]]. pose proof (binop_name_spec op') as Hs. destruct Hs as [H | [H | [H | [H | [H | [H | [H | [H | [H | [H | [H | [H | H]]]]]]]]]]]]; rewrite H in Hm; simpl in Hm; discriminate.
  - destruct Hi as [m Hm]. simpl in Hm. discriminate.
  - apply (binop_prim_neq_std_wire op). exact Hw.
  - apply (binop_prim_neq_std_reg op). exact Hr.
Qed.

Lemma cell_prim_binop_implies_name : forall v cells op,
  (forall n p w, In (calyx_Cell n p w) cells -> (exists op m, n = binop_name op ++ nat_suffix m) \/ (exists m, n = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  not_unop_name v ->
  cell_prim v cells = Some (binop_prim op) ->
  exists op' m, v = binop_name op' ++ nat_suffix m.
Proof.
  intros v cells op Hnames Hnu Hcp.
  destruct (cell_prim_some_in v (binop_prim op) cells Hcp) as [w Hin].
  pose proof (Hnames v (binop_prim op) w Hin) as Hn.
  destruct Hn as [Hb | [Hi | [Hw | Hr]]].
  - exact Hb.
  - destruct Hi as [m Hm]. exfalso. exact (Hnu m Hm).
  - exfalso. apply (binop_prim_neq_std_wire op). exact Hw.
  - exfalso. apply (binop_prim_neq_std_reg op). exact Hr.
Qed.

Lemma a1_rhs_port_left : forall a n cells port,
  cells_dot_free cells = true ->
  (forall n' p w, In (calyx_Cell n' p w) cells -> (exists op m, n' = binop_name op ++ nat_suffix m) \/ (exists m, n' = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  a1_rhs_port a n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> a1_conn_port_arith n (strip_out port ++ ".left").
Proof.
  intros a n cells port Hdot Hnames Hunop Hnb Hnu Hp Harith.
  destruct Hp as [Hempty | Hrest].
  - subst port. exfalso. destruct Harith as [op Hcp]. unfold strip_out in Hcp. simpl in Hcp. apply (cell_prim_empty_not_binop cells Hnames op). exact Hcp.
  - destruct Hrest as [Hlp | Hrest2].
    + destruct Hlp as [c [Hport' Hcell]]. subst port. rewrite (strip_out_app c). unfold a1_conn_port_arith. left. destruct Hcell as [Hb | Hi].
      * destruct Hb as [op [m [Hm Hc]]]. subst c. exists op. exists m. split; [exact Hm | reflexivity].
      * destruct Hi as [m [Hm Hc]]. subst c. exfalso. destruct Harith as [op Hcp]. rewrite (strip_out_app ("inv" ++ nat_suffix m)) in Hcp. exact (Hunop m op Hcp).
    + destruct Hrest2 as [Hvar | Hreg].
      * destruct Hvar as [v [Hport [Hv [Hrn [Hnbinop Hnunop]]]]]. subst port. rewrite strip_out_out. exfalso. destruct Harith as [op Hcp]. rewrite strip_out_out in Hcp.
        pose proof (cell_prim_binop_implies_name v cells op Hnames Hnunop Hcp) as [op' [m Hm]].
        apply (Hnbinop op' m). exact Hm.
      * destruct Hreg as [r [Hport Hrm]]. subst port. rewrite strip_out_out. exfalso. destruct Harith as [op Hcp]. rewrite strip_out_out in Hcp.
        pose proof (cell_prim_binop_implies_name r cells op Hnames (Hnu r (action_regs_in_action_names a r Hrm)) Hcp) as [op' [m Hm]].
        apply (Hnb r (action_regs_in_action_names a r Hrm) op' m). exact Hm.
Qed.

Lemma a1_rhs_port_right : forall a n cells port,
  cells_dot_free cells = true ->
  (forall n' p w, In (calyx_Cell n' p w) cells -> (exists op m, n' = binop_name op ++ nat_suffix m) \/ (exists m, n' = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  a1_rhs_port a n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> a1_conn_port_arith n (strip_out port ++ ".right").
Proof.
  intros a n cells port Hdot Hnames Hunop Hnb Hnu Hp Harith.
  destruct Hp as [Hempty | Hrest].
  - subst port. exfalso. destruct Harith as [op Hcp]. unfold strip_out in Hcp. simpl in Hcp. apply (cell_prim_empty_not_binop cells Hnames op). exact Hcp.
  - destruct Hrest as [Hlp | Hrest2].
    + destruct Hlp as [c [Hport' Hcell]]. subst port. rewrite (strip_out_app c). unfold a1_conn_port_arith. right. destruct Hcell as [Hb | Hi].
      * destruct Hb as [op [m [Hm Hc]]]. subst c. exists op. exists m. split; [exact Hm | reflexivity].
      * destruct Hi as [m [Hm Hc]]. subst c. exfalso. destruct Harith as [op Hcp]. rewrite (strip_out_app ("inv" ++ nat_suffix m)) in Hcp. exact (Hunop m op Hcp).
    + destruct Hrest2 as [Hvar | Hreg].
      * destruct Hvar as [v [Hport [Hv [Hrn [Hnbinop Hnunop]]]]]. subst port. rewrite strip_out_out. exfalso. destruct Harith as [op Hcp]. rewrite strip_out_out in Hcp.
        pose proof (cell_prim_binop_implies_name v cells op Hnames Hnunop Hcp) as [op' [m Hm]].
        apply (Hnbinop op' m). exact Hm.
      * destruct Hreg as [r [Hport Hrm]]. subst port. rewrite strip_out_out. exfalso. destruct Harith as [op Hcp]. rewrite strip_out_out in Hcp.
        pose proof (cell_prim_binop_implies_name r cells op Hnames (Hnu r (action_regs_in_action_names a r Hrm)) Hcp) as [op' [m Hm]].
        apply (Hnb r (action_regs_in_action_names a r Hrm) op' m). exact Hm.
Qed.

Lemma a1_rhs_port_mono : forall a n n' port, n <= n' -> a1_rhs_port a n port -> a1_rhs_port a n' port.
Proof.
  intros a n n' port Hle Hp. destruct Hp as [Hempty | Hrest].
  - subst port. left. reflexivity.
  - destruct Hrest as [Hlp | Hrest2].
    + destruct Hlp as [c [Hport Hcell]]. subst port. right. left. unfold a1_lower_port. exists c. split; [reflexivity | destruct Hcell as [Hbin | Hinv]; [destruct Hbin as [op [m [Hm Hc]]]; left; exists op; exists m; split; [lia | exact Hc] | destruct Hinv as [m [Hm Hc]]; right; exists m; split; [lia | exact Hc]]].
    + destruct Hrest2 as [Hvar | Hreg].
      * destruct Hvar as [v [Hport [Hv [Hrn [Hnbinop Hnunop]]]]]. subst port. right. right. left. exists v. split; [reflexivity | split; [exact Hv | split; [exact Hrn | split; [exact Hnbinop | exact Hnunop]]]].
      * destruct Hreg as [r [Hport Hrm]]. subst port. right. right. right. exists r. split; [reflexivity | exact Hrm].
Qed.
Lemma a1_conn_port_mono : forall n n' port, n <= n' -> a1_conn_port n port -> a1_conn_port n' port.
Proof.
  intros n n' port Hle Hp. destruct Hp as [Hp | [Hp | [Hp | Hp]]].
  - destruct Hp as [op [m [Hm Hc]]]. subst port. left. exists op. exists m. split; [lia | reflexivity].
  - destruct Hp as [op [m [Hm Hc]]]. subst port. right. left. exists op. exists m. split; [lia | reflexivity].
  - destruct Hp as [m [Hm Hc]]. subst port. right. right. left. exists m. split; [lia | reflexivity].
  - destruct Hp as [lhs [Hc Hnu]]. subst port. right. right. right. exists lhs. split; [reflexivity | exact Hnu].
Qed.

Lemma lower_wires_Pd_i : forall width n gname a,
  (forall m e', wire_lookup (("inv" ++ nat_suffix m) ++ ".in") (lower_wires2 width n gname a) = Some (lower_rhs_at width (S m) e')) ->
  (forall lhs e', wire_lookup (lhs ++ ".in") (lower_wires2 width n gname a) = Some (lower_rhs_at width n e')) ->
  forall n1 port r, a1_rhs_port a n1 port ->
  (forall m e', fst (lower_expr width (S m) e') <= n1) ->
  (forall e', fst (lower_expr width n e') <= n1) ->
  wire_lookup (strip_out port ++ ".in") (lower_wires2 width n gname a) = Some r ->
  a1_rhs_port a n1 (rhs_port r).
Proof.
  intros width n gname a Hconn_in Hwire_in n1 port r Hp Hn1a Hn1b Hw.
  pose proof (wire_lookup_some_in (strip_out port ++ ".in") r (lower_wires2 width n gname a) Hw) as Hin.
  pose proof (lower_wires2_in_cell width n gname a (strip_out port) r Hin) as Hcell.
  destruct Hcell as [Hinv | Hstd].
  - destruct Hinv as [m Hm]. rewrite Hm in Hw.
    rewrite (Hconn_in m (KConst 0)) in Hw. injection Hw as Hw'. rewrite <- Hw'.
    apply (lower_rhs_Prh width (S m) n1 a (KConst 0) not_binop_name_nil not_unop_name_nil (fun v Hv => match Hv with end) (fun v Hv => match Hv with end) (fun r0 Hr0 => match Hr0 with end) (Hn1a m (KConst 0))).
  - rewrite (Hwire_in (strip_out port) (KConst 0)) in Hw. injection Hw as Hw'. rewrite <- Hw'.
    apply (lower_rhs_Prh width n n1 a (KConst 0) not_binop_name_nil not_unop_name_nil (fun v Hv => match Hv with end) (fun v Hv => match Hv with end) (fun r0 Hr0 => match Hr0 with end) (Hn1b (KConst 0))).
Qed.

Lemma group_r_in_app_left : forall f width regs cells wires groups1 groups2 g,
  (forall n conns, In (calyx_Group n conns) groups1 -> n <> g) ->
  group_r_in f width regs (fun _ => 0) cells wires (groups1 ++ groups2) g = group_r_in f width regs (fun _ => 0) cells wires groups2 g.
Proof.
  intros f width regs cells wires groups1 groups2 g Hng.
  induction groups1 as [|gr rest IH]; simpl.
  - reflexivity.
  - destruct gr as [n conns | n conns]; simpl.
    + destruct (String.eqb n g) eqn:E.
      * exfalso. apply (Hng n conns (or_introl eq_refl)). apply String.eqb_eq in E. exact E.
      * apply IH. intros n' conns' Hn'. apply (Hng n' conns' (or_intror Hn')).
    + apply IH. intros n' conns' Hn'. apply (Hng n' conns' (or_intror Hn')).
Qed.
Lemma group_r_in_none : forall f width regs cells wires groups g,
  (forall n conns, In (calyx_Group n conns) groups -> n <> g) ->
  group_r_in f width regs (fun _ => 0) cells wires groups g = None.
Proof.
  intros f width regs cells wires groups g Hng.
  induction groups as [|gr rest IH]; simpl.
  - reflexivity.
  - destruct gr as [n conns | n conns]; simpl.
    + destruct (String.eqb n g) eqn:E.
      * exfalso. apply (Hng n conns (or_introl eq_refl)). apply String.eqb_eq in E. exact E.
      * apply IH. intros n' conns' Hn'. apply (Hng n' conns' (or_intror Hn')).
    + apply IH. intros n' conns' Hn'. apply (Hng n' conns' (or_intror Hn')).
Qed.
Lemma group_r_in_app_right : forall f width regs cells wires groups1 groups2 g,
  (forall n conns, In (calyx_Group n conns) groups2 -> n <> g) ->
  group_r_in f width regs (fun _ => 0) cells wires (groups1 ++ groups2) g = group_r_in f width regs (fun _ => 0) cells wires groups1 g.
Proof.
  intros f width regs cells wires groups1 groups2 g Hng.
  induction groups1 as [|gr rest IH]; simpl.
  - apply (group_r_in_none f width regs cells wires groups2 g Hng).
  - destruct gr as [n conns | n conns]; simpl.
    + destruct (String.eqb n g) eqn:E.
      * reflexivity.
      * apply IH.
    + apply IH.
Qed.
Lemma group_r_in_wires_app : forall f width regs cells w1 w2 groups g (P Q : nat -> string -> Prop) N,
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall port, P N port -> wire_lookup port w2 = None) ->
  (forall port, Q N port -> wire_lookup port w1 <> None) ->
  (forall rhs, P N (rhs_port rhs)) ->
  group_r_in f width regs (fun _ => 0) cells (w1 ++ w2) groups g = group_r_in f width regs (fun _ => 0) cells w1 groups g.
Proof.
  intros f width regs cells w1 w2 groups g P Q N Pd_l Pd_r Pd_i Pd_iq Pd_w Hmiss Hn Prh.
  induction groups as [|gr rest IH]; simpl.
  - reflexivity.
  - destruct gr as [n conns | n conns]; simpl.
    + destruct (String.eqb n g) eqn:E.
      * destruct (find_in conns) as [[reg rhs]|] eqn:F.
        -- destruct (eval_wires_app_left_P3 f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w) as [Erh Eport]. rewrite (Erh width regs cells w1 w2 rhs N Hmiss Hn (Prh rhs)). reflexivity.
        -- reflexivity.
      * apply IH.
    + apply IH.
Qed.

Lemma group_r_in_wires_app_P5 : forall f width regs cells w1 w2 groups g (P Q : nat -> string -> Prop) N,
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall port, P N port -> wire_lookup port w2 = None) ->
  (forall port, Q N port -> wire_lookup port w1 <> None) ->
  (forall v, P N (v ++ ".out")) ->
  (forall rhs, (exists v, rhs = calyx_Sig (v ++ ".out")) \/ (exists w v, rhs = calyx_Const w v)) ->
  group_r_in f width regs (fun _ => 0) cells (w1 ++ w2) groups g = group_r_in f width regs (fun _ => 0) cells w1 groups g.
Proof.
  intros f width regs cells w1 w2 groups g P Q N Pd_l Pd_r Pd_i Pd_iq Pd_w Hmiss Hn Prh Hshape.
  induction groups as [|gr rest IH]; simpl.
  - reflexivity.
  - destruct gr as [n conns | n conns]; simpl.
    + destruct (String.eqb n g) eqn:E.
      * destruct (find_in conns) as [[reg rhs]|] eqn:F.
        -- destruct rhs as [s | w v].
          ++ destruct (Hshape (calyx_Sig s)) as [Hs | Hc].
             ** destruct Hs as [v0 Hs0]. injection Hs0 as Hs1. subst s. rewrite (eval_rhs_sig_wires_app_left f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 v0 N Hmiss Hn (Prh v0)). reflexivity.
             ** destruct Hc as [w0 [v0 Hc0]]. discriminate Hc0.
          ++ rewrite (eval_rhs_const_wires_app_left f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 w v N Hmiss Hn). reflexivity.
        -- reflexivity.
      * apply IH.
    + apply IH.
Qed.



Lemma lower_rhs_at_shape : forall width n e rhs, rhs = lower_rhs_at width n e -> (exists v, rhs = calyx_Sig (v ++ ".out")) \/ (exists w v, rhs = calyx_Const w v).
Proof.
  intros width n e rhs H. subst rhs. unfold lower_rhs_at. destruct e as [v | v | r | op l r | _op e | what].
  - right. exists width, v. reflexivity.
  - left. exists v. reflexivity.
  - left. exists r. reflexivity.
  - destruct (lower_expr width (S n) l) as [n1 [[cl rl] ccl]] eqn:El. destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er. cbn [lower_expr fst snd]. rewrite El, Er. cbn [fst snd]. left. exists (binop_name op ++ nat_suffix n). reflexivity.
  - destruct (lower_expr width (S n) e) as [n1 [[cs rhs0] ccs]] eqn:Ee. cbn [lower_expr fst snd]. rewrite Ee. cbn [fst snd]. left. exists ("inv" ++ nat_suffix n). reflexivity.
  - right. exists 0, 0. reflexivity.
Qed.

Fixpoint control_group_names_fuel (fuel : nat) (c : calyx_control) : list string :=
  match fuel with
  | 0 => nil
  | S f => match c with
      | calyx_Seq steps => steps_group_names_fuel f steps
      | calyx_Enable g => cons g nil
      | calyx_If _ tb fb => control_group_names_fuel f tb ++ control_group_names_fuel f fb
      end
  end
with steps_group_names_fuel (fuel : nat) (steps : list calyx_control) : list string :=
  match fuel with
  | 0 => nil
  | S f => match steps with
      | nil => nil
      | cons s rest => control_group_names_fuel f s ++ steps_group_names_fuel f rest
      end
  end.

Inductive steps_enables (g : string) : list calyx_control -> Prop :=
| steps_enables_head : forall s rest, control_enables g s -> steps_enables g (cons s rest)
| steps_enables_tail : forall s rest, steps_enables g rest -> steps_enables g (cons s rest)
with control_enables (g : string) : calyx_control -> Prop :=
| control_enables_seq : forall steps, steps_enables g steps -> control_enables g (calyx_Seq steps)
| control_enables_enable : forall g', g' = g -> control_enables g (calyx_Enable g')
| control_enables_if_l : forall cond tb fb, control_enables g tb -> control_enables g (calyx_If cond tb fb)
| control_enables_if_r : forall cond tb fb, control_enables g fb -> control_enables g (calyx_If cond tb fb).

Lemma exec_control_groups_app_left2 : forall c, forall f width regs cells wires g1 g2,
  (forall g0 conns, In (calyx_Group g0 conns) (g1 ++ g2) -> find_pipe_in conns = None) ->
  (forall g, control_enables g c -> (forall n conns, In (calyx_Group n conns) g1 -> n <> g)) ->
  fst (exec_control f width regs (fun _ => 0) cells wires (g1 ++ g2) c) = fst (exec_control f width regs (fun _ => 0) cells wires g2 c).
Proof.
  intros c f width regs cells wires g1 g2 Hnopipe Hskip.
  refine ((fix IHc (f : nat) (c : calyx_control) {struct f} : _ := _
           with IHs (f : nat) (steps : list calyx_control) {struct f} : (forall width0 regs0 cells0 wires0 g10 g20, (forall g0 conns, In (calyx_Group g0 conns) (g10 ++ g20) -> find_pipe_in conns = None) -> (forall g, steps_enables g steps -> forall n conns, In (calyx_Group n conns) g10 -> n <> g) -> fst (exec_steps f width0 regs0 (fun _ => 0) cells0 wires0 (g10 ++ g20) steps) = fst (exec_steps f width0 regs0 (fun _ => 0) cells0 wires0 g20 steps)) := _
           for IHc) f c width regs cells wires g1 g2 Hnopipe Hskip).
  - intros width0 regs0 cells0 wires0 g10 g20 Hnopipe0 Hskip0.
    destruct f as [|f']; [cbn [exec_control]; reflexivity |].
    destruct c as [steps | g | cond tb fb].
    + cbn [exec_control]. apply (IHs f' steps width0 regs0 cells0 wires0 g10 g20 Hnopipe0); intros g0 Hg0; apply Hskip0; apply (control_enables_seq g0 steps); exact Hg0.
    + rewrite (exec_control_enable_fst f' width0 regs0 (fun _ => 0) cells0 wires0 (g10 ++ g20) g).
      rewrite (exec_control_enable_fst f' width0 regs0 (fun _ => 0) cells0 wires0 g20 g).
      rewrite (group_r_in_app_left f' width0 regs0 cells0 wires0 g10 g20 g (fun n conns Hn => Hskip0 g (control_enables_enable g g eq_refl) n conns Hn)). reflexivity.
    + cbn [exec_control]. destruct (Nat.eqb (eval_rhs f' width0 regs0 (fun _ => 0) cells0 wires0 cond) 0).
      * exact (IHc f' fb width0 regs0 cells0 wires0 g10 g20 Hnopipe0 (fun g0 Hg0 => Hskip0 g0 (control_enables_if_r g0 cond tb fb Hg0))).
      * exact (IHc f' tb width0 regs0 cells0 wires0 g10 g20 Hnopipe0 (fun g0 Hg0 => Hskip0 g0 (control_enables_if_l g0 cond tb fb Hg0))).
  - intros width0 regs0 cells0 wires0 g10 g20 Hnopipe0 Hskip0.
    assert (Hnopipe0g20 : forall g0 conns, In (calyx_Group g0 conns) g20 -> find_pipe_in conns = None).
    { intros g0 conns H. apply (Hnopipe0 g0 conns). apply List.in_app_iff. right. exact H. }
    destruct f as [|f']; [cbn [exec_steps]; reflexivity |].
    destruct steps as [|s rest].
    + cbn [exec_steps]. reflexivity.
    + rewrite (exec_steps_cons_fst_pipe f' width0 regs0 (fun _ => 0) cells0 wires0 (g10 ++ g20) s rest Hnopipe0).
      rewrite (exec_steps_cons_fst_pipe f' width0 regs0 (fun _ => 0) cells0 wires0 g20 s rest Hnopipe0g20).
      rewrite (IHc f' s width0 regs0 cells0 wires0 g10 g20 Hnopipe0 (fun g0 Hg0 => Hskip0 g0 (steps_enables_head g0 s rest Hg0))).
      apply (IHs f' rest width0 (fst (exec_control f' width0 regs0 (fun _ => 0) cells0 wires0 g20 s)) cells0 wires0 g10 g20 Hnopipe0).
      intros g0 Hg0. apply Hskip0. apply (steps_enables_tail g0 s rest). exact Hg0.
Qed.
Lemma append_nil_r_str : forall s : string, s ++ "" = s.
Proof. induction s as [|c s' IH]; [reflexivity |]. cbn. f_equal. exact IH. Qed.

Lemma append_assoc_str : forall s1 s2 s3 : string, (s1 ++ s2) ++ s3 = s1 ++ (s2 ++ s3).
Proof. intros s1 s2 s3. induction s1 as [|c s1' IH]; [reflexivity |]. cbn. f_equal. exact IH. Qed.

Lemma steps_enables_app : forall g steps1 steps2, steps_enables g (steps1 ++ steps2) -> steps_enables g steps1 \/ steps_enables g steps2.
Proof.
  intros g steps1 steps2. revert steps2.
  induction steps1 as [|s rest IH]; intros steps2 Hse; simpl in Hse.
  - right. exact Hse.
  - inversion Hse as [s' rest' Hce | s' rest' Hse2]; subst.
    + left. constructor. exact Hce.
    + destruct (IH steps2 Hse2) as [Hl | Hr].
      * left. constructor 2. exact Hl.
      * right. exact Hr.
Qed.


Definition lower_groups (width n : nat) (gname : string) (a : k_action) := snd (fst (snd (lower_action width n gname a))).
Definition lower_control (width n : nat) (gname : string) (a : k_action) := snd (snd (lower_action width n gname a)).

(* ---- STEP 3: lower_groups never emits a `.left`/`.right` connection, so
   find_pipe_in is always None on the emitted groups. ---- *)

Lemma get_none_out : forall s n, String.length s <= n -> String.get n s = None.
Proof. induction s as [|c s' IH]; intros n H; simpl. reflexivity. destruct n; simpl in *; [lia | apply IH; lia]. Qed.

Lemma substring_last5_in_not_left : forall s,
  String.substring (String.length (s ++ ".in") - 5) 5 (s ++ ".in") <> ".left".
Proof.
  intros s H.
  apply (f_equal (String.get 4)) in H.
  rewrite (String.substring_correct1 (s ++ ".in") (String.length (s ++ ".in") - 5) 5 4 ltac:(simpl; lia)) in H.
  rewrite length_app in H. simpl in H.
  assert (Hcase : String.length s < 2 \/ 2 <= String.length s) by lia.
  destruct Hcase as [Hlt | Hge].
  - assert (Hidx : S (S (S (S (String.length s + 3 - 5)))) = 4) by lia.
    rewrite Hidx in H.
    rewrite (get_none_out (s ++ ".in") 4) in H. 2: { rewrite length_app. simpl. lia. }
    simpl in H. discriminate.
  - assert (Hidx : S (S (S (S (String.length s + 3 - 5)))) = 2 + String.length s) by lia.
    rewrite Hidx in H.
    rewrite <- (String.append_correct2 s ".in" 2) in H.
    simpl in H. discriminate.
Qed.

Lemma substring_last5_write_en_not_left : forall s,
  String.substring (String.length (s ++ ".write_en") - 5) 5 (s ++ ".write_en") <> ".left".
Proof.
  intros s H.
  apply (f_equal (String.get 4)) in H.
  rewrite (String.substring_correct1 (s ++ ".write_en") (String.length (s ++ ".write_en") - 5) 5 4 ltac:(simpl; lia)) in H.
  rewrite length_app in H. simpl in H.
  assert (Hidx : S (S (S (S (String.length s + 9 - 5)))) = 8 + String.length s) by lia.
  rewrite Hidx in H.
  rewrite <- (String.append_correct2 s ".write_en" 8) in H.
  simpl in H. discriminate.
Qed.

Lemma substring_last5_done_not_left : forall s,
  String.substring (String.length (s ++ "[done]") - 5) 5 (s ++ "[done]") <> ".left".
Proof.
  intros s H.
  apply (f_equal (String.get 4)) in H.
  rewrite (String.substring_correct1 (s ++ "[done]") (String.length (s ++ "[done]") - 5) 5 4 ltac:(simpl; lia)) in H.
  rewrite length_app in H. simpl in H.
  assert (Hidx : S (S (S (S (String.length s + 6 - 5)))) = 5 + String.length s) by lia.
  rewrite Hidx in H.
  rewrite <- (String.append_correct2 s "[done]" 5) in H.
  simpl in H. discriminate.
Qed.

Lemma find_pipe_in_skip : forall lhs rhs rest,
  String.substring (String.length lhs - 5) 5 lhs <> ".left" ->
  find_pipe_in (calyx_Conn lhs rhs :: rest) = find_pipe_in rest.
Proof.
  intros lhs rhs rest H. cbn [find_pipe_in].
  destruct (String.eqb (String.substring (String.length lhs - 5) 5 lhs) ".left") eqn:E.
  - apply String.eqb_eq in E. exfalso. apply H. exact E.
  - reflexivity.
Qed.

Lemma find_pipe_in_write : forall reg gname rhs,
  find_pipe_in (calyx_Conn (String.append reg ".in") rhs
                :: calyx_Conn (String.append reg ".write_en") (calyx_Const 1 1)
                :: calyx_Conn (String.append gname "[done]") (calyx_Sig (String.append reg ".done"))
                :: nil) = None.
Proof.
  intros.
  rewrite (find_pipe_in_skip (String.append reg ".in") rhs (calyx_Conn (String.append reg ".write_en") (calyx_Const 1 1) :: calyx_Conn (String.append gname "[done]") (calyx_Sig (String.append reg ".done")) :: nil) (substring_last5_in_not_left reg)).
  rewrite (find_pipe_in_skip (String.append reg ".write_en") (calyx_Const 1 1) (calyx_Conn (String.append gname "[done]") (calyx_Sig (String.append reg ".done")) :: nil) (substring_last5_write_en_not_left reg)).
  rewrite (find_pipe_in_skip (String.append gname "[done]") (calyx_Sig (String.append reg ".done")) nil (substring_last5_done_not_left gname)).
  reflexivity.
Qed.

Lemma lower_groups_find_pipe_in_none : forall width n gname a g0 conns,
  In (calyx_Group g0 conns) (lower_groups width n gname a) -> find_pipe_in conns = None.
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros width n gname g0 conns HIn.
  - unfold lower_groups in HIn. cbn [lower_action] in HIn.
    set (X := lower_expr width n e) in HIn. destruct X as [n1 [[cs rhs] ccl]] eqn:Ee. subst X. cbn [fst snd] in HIn.
    simpl in HIn. destruct HIn as [H0 | []].
    injection H0 as Hg Hc. subst g0. subst conns.
    apply (find_pipe_in_write reg gname rhs).
  - unfold lower_groups in HIn. cbn [lower_action] in HIn.
    set (X := lower_expr width n e) in HIn. destruct X as [n1 [[cs rhs] ccl]] eqn:Ee. subst X. cbn [fst snd] in HIn.
    contradiction.
  - unfold lower_groups in HIn. cbn [lower_action] in HIn.
    set (Y := lower_action width n (gname ++ "a") a1) in HIn. destruct Y as [n1 [[w1 g1] c1]] eqn:Ea1. subst Y. cbn [fst snd] in HIn.
    set (Z := lower_action width n1 (gname ++ "b") a2) in HIn. destruct Z as [n2 [[w2 g2] c2]] eqn:Ea2. subst Z. cbn [fst snd] in HIn.
    apply in_app_or in HIn. destruct HIn as [H1 | H2].
    + assert (H1' : In (calyx_Group g0 conns) (lower_groups width n (gname ++ "a") a1)) by (unfold lower_groups; cbn [lower_action fst snd]; rewrite Ea1; cbn [fst snd]; exact H1).
      apply (IHa1 width n (gname ++ "a") g0 conns H1').
    + assert (H2' : In (calyx_Group g0 conns) (lower_groups width n1 (gname ++ "b") a2)) by (unfold lower_groups; cbn [lower_action fst snd]; rewrite Ea2; cbn [fst snd]; exact H2).
      apply (IHa2 width n1 (gname ++ "b") g0 conns H2').
  - unfold lower_groups in HIn.
    cbn [lower_action] in HIn.
    set (X := lower_expr width n c) in HIn. destruct X as [nc [[gcond crhs] ccells]] eqn:Ec. subst X. cbn [fst snd] in HIn.
    set (Y := lower_action width nc (gname ++ "t") tb) in HIn. destruct Y as [n1 [[w1 g1] c1]] eqn:Et. subst Y. cbn [fst snd] in HIn.
    set (Z := lower_action width n1 (gname ++ "f") fb) in HIn. destruct Z as [n2 [[w2 g2] c2]] eqn:Ef. subst Z. cbn [fst snd] in HIn.
    apply in_app_or in HIn. destruct HIn as [H1 | H2].
    + assert (H1' : In (calyx_Group g0 conns) (lower_groups width nc (gname ++ "t") tb)) by (unfold lower_groups; cbn [lower_action fst snd]; rewrite Et; cbn [fst snd]; exact H1).
      apply (IHtb width nc (gname ++ "t") g0 conns H1').
    + assert (H2' : In (calyx_Group g0 conns) (lower_groups width n1 (gname ++ "f") fb)) by (unfold lower_groups; cbn [lower_action fst snd]; rewrite Ef; cbn [fst snd]; exact H2).
      apply (IHfb width n1 (gname ++ "f") g0 conns H2').
  - unfold lower_groups in HIn. cbn [lower_action] in HIn. contradiction.
  - unfold lower_groups in HIn. cbn [lower_action] in HIn. contradiction.
Qed.

Lemma steps_enables_seq_control : forall g c, steps_enables g (seq_steps c) -> control_enables g c.
Proof.
  intros g c Hse. destruct c as [steps | g' | cond tb fb]; simpl in Hse.
  - constructor. exact Hse.
  - inversion Hse as [s' rest' Hce | s' rest' Hse']; subst; [| inversion Hse'].
    inversion Hce as [| g'' Hg'' | |]; subst. constructor. reflexivity.
  - inversion Hse as [s' rest' Hce | s' rest' Hse']; subst; [| inversion Hse'].
    inversion Hce as [| | cond0 tb0 fb0 Ht0 | cond0 tb0 fb0 Ht0]; subst. constructor 3. exact Ht0. constructor 4. exact Ht0.
Qed.

Lemma control_enables_lower_control_prefix : forall width n gname a g,
  control_enables g (lower_control width n gname a) -> exists s, g = gname ++ s.
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | cond tb IHtb fb IHfb | | what]; intros width n gname g Hce.
  - unfold lower_control in Hce. cbn [lower_action] in Hce.
    set (X := lower_expr width n e) in Hce. destruct X as [n1 [[cs rhs] ccl]] eqn:Ee. subst X. cbn [fst snd] in Hce.
    inversion Hce as [steps Hse | | |]; subst.
    inversion Hse as [s' rest' Hce' | s' rest' Hse']; subst; [| inversion Hse'].
    inversion Hce' as [| g'' Hg'' | |]; subst.
    exists "". rewrite append_nil_r_str. reflexivity.
  - unfold lower_control in Hce. cbn [lower_action] in Hce.
    set (X := lower_expr width n e) in Hce. destruct X as [n1 [[cs rhs] ccl]] eqn:Ee. subst X. cbn [fst snd] in Hce.
    inversion Hce as [steps Hse | | |]; subst. inversion Hse.
  - unfold lower_control in Hce. cbn [lower_action] in Hce.
    set (Y := lower_action width n (gname ++ "a") a1) in Hce. destruct Y as [n1 [[w1 g1] c1]] eqn:Ea1. subst Y. cbn [fst snd] in Hce.
    set (Z := lower_action width n1 (gname ++ "b") a2) in Hce. destruct Z as [n2 [[w2 g2] c2]] eqn:Ea2. subst Z. cbn [fst snd] in Hce.
    inversion Hce as [steps Hse | | |]; subst.
    apply steps_enables_app in Hse. destruct Hse as [Hse1 | Hse2].
      + assert (Hc1 : control_enables g c1) by (apply steps_enables_seq_control; exact Hse1). assert (Hc1' : control_enables g (lower_control width n (gname ++ "a") a1)) by (unfold lower_control; rewrite Ea1; cbn [fst snd]; exact Hc1). destruct (IHa1 width n (gname ++ "a") g Hc1') as [s Hs]. exists ("a" ++ s). rewrite Hs. rewrite append_assoc_str. reflexivity.
      + assert (Hc2 : control_enables g c2) by (apply steps_enables_seq_control; exact Hse2). assert (Hc2' : control_enables g (lower_control width n1 (gname ++ "b") a2)) by (unfold lower_control; rewrite Ea2; cbn [fst snd]; exact Hc2). destruct (IHa2 width n1 (gname ++ "b") g Hc2') as [s Hs]. exists ("b" ++ s). rewrite Hs. rewrite append_assoc_str. reflexivity.
  - unfold lower_control in Hce. cbn [lower_action] in Hce.
    set (X := lower_expr width n cond) in Hce. destruct X as [n0 [[gc crh] ccl]] eqn:Ec. subst X. cbn [fst snd] in Hce.
    set (Y := lower_action width n0 (gname ++ "t") tb) in Hce. destruct Y as [n1 [[w1 g1] c1]] eqn:Eb. subst Y. cbn [fst snd] in Hce.
    set (Z := lower_action width n1 (gname ++ "f") fb) in Hce. destruct Z as [n2 [[w2 g2] c2]] eqn:Ef. subst Z. cbn [fst snd] in Hce.
    inversion Hce as [| | cond0 tb0 fb0 Ht | cond0 tb0 fb0 Ht]; subst.
    + assert (Hc1 : control_enables g c1) by exact Ht. assert (Hc1' : control_enables g (lower_control width n0 (gname ++ "t") tb)) by (unfold lower_control; rewrite Eb; cbn [fst snd]; exact Hc1). destruct (IHtb width n0 (gname ++ "t") g Hc1') as [s Hs]. exists ("t" ++ s). rewrite Hs. rewrite append_assoc_str. reflexivity.
    + assert (Hc2 : control_enables g c2) by exact Ht. assert (Hc2' : control_enables g (lower_control width n1 (gname ++ "f") fb)) by (unfold lower_control; rewrite Ef; cbn [fst snd]; exact Hc2). destruct (IHfb width n1 (gname ++ "f") g Hc2') as [s Hs]. exists ("f" ++ s). rewrite Hs. rewrite append_assoc_str. reflexivity.
  - unfold lower_control in Hce. cbn [lower_action] in Hce. inversion Hce as [steps Hse | | |]; subst. inversion Hse.
  - unfold lower_control in Hce. cbn [lower_action] in Hce. inversion Hce as [steps Hse | | |]; subst. inversion Hse.
Qed.
Lemma lower_groups_group_names_prefix : forall width n gname a n0 conns,
  In (calyx_Group n0 conns) (lower_groups width n gname a) ->
  exists s, n0 = gname ++ s.
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | cond tb IHtb fb IHfb | | what]; intros width n gname n0 conns HIn.
  - unfold lower_groups in HIn. cbn [lower_action] in HIn.
    set (X := lower_expr width n e) in HIn. destruct X as [n1 [[cs rhs] ccl]] eqn:Ee. subst X. cbn [fst snd] in HIn.
    simpl in HIn. destruct HIn as [H0 | []]. injection H0 as Hn Hc. subst n0. exists "". rewrite append_nil_r_str. reflexivity.
  - unfold lower_groups in HIn. cbn [lower_action] in HIn.
    set (X := lower_expr width n e) in HIn. destruct X as [n1 [[cs rhs] ccl]] eqn:Ee. subst X. cbn [fst snd] in HIn.
    contradiction.
  - unfold lower_groups in HIn. cbn [lower_action] in HIn.
    set (Y := lower_action width n (gname ++ "a") a1) in HIn. destruct Y as [n1 [[w1 g1] c1]] eqn:Ea1. subst Y. cbn [fst snd] in HIn.
    set (Z := lower_action width n1 (gname ++ "b") a2) in HIn. destruct Z as [n2 [[w2 g2] c2]] eqn:Ea2. subst Z. cbn [fst snd] in HIn. simpl in HIn.
    apply in_app_or in HIn. destruct HIn as [H1 | H2].
    + assert (H1' : In (calyx_Group n0 conns) (lower_groups width n (gname ++ "a") a1)) by (unfold lower_groups; rewrite Ea1; cbn [fst snd]; exact H1). destruct (IHa1 width n (gname ++ "a") n0 conns H1') as [s Hs]; exists ("a" ++ s); rewrite Hs; rewrite append_assoc_str; reflexivity.
    + assert (H2' : In (calyx_Group n0 conns) (lower_groups width n1 (gname ++ "b") a2)) by (unfold lower_groups; rewrite Ea2; cbn [fst snd]; exact H2). destruct (IHa2 width n1 (gname ++ "b") n0 conns H2') as [s Hs]; exists ("b" ++ s); rewrite Hs; rewrite append_assoc_str; reflexivity.
  - unfold lower_groups in HIn.
    set (A := lower_action width n gname (KIf cond tb fb)) in HIn. destruct A as [n3 [[w3 g3] c3]] eqn:Ea. subst A. cbn [fst snd] in HIn.
    cbn [lower_action] in Ea.
    set (X := lower_expr width n cond) in Ea. destruct X as [nx [[gcond crhs] ccl]] eqn:Ec. subst X. cbn [fst snd] in Ea.
    set (Y := lower_action width nx (gname ++ "t") tb) in Ea. destruct Y as [n1 [[w1 g1] c1]] eqn:Eb. subst Y. cbn [fst snd] in Ea.
    set (Z := lower_action width n1 (gname ++ "f") fb) in Ea. destruct Z as [n2 [[w2 g2] c2]] eqn:Ef. subst Z. cbn [fst snd] in Ea.
    injection Ea as En3 Ew3 Eg3 Ec3. subst g3.
    apply in_app_or in HIn. destruct HIn as [H1 | H2].
    + assert (H1' : In (calyx_Group n0 conns) (lower_groups width nx (gname ++ "t") tb)) by (unfold lower_groups; rewrite Eb; cbn [fst snd]; exact H1). destruct (IHtb width nx (gname ++ "t") n0 conns H1') as [s Hs]; exists ("t" ++ s); rewrite Hs; rewrite append_assoc_str; reflexivity.
    + assert (H2' : In (calyx_Group n0 conns) (lower_groups width n1 (gname ++ "f") fb)) by (unfold lower_groups; rewrite Ef; cbn [fst snd]; exact H2). destruct (IHfb width n1 (gname ++ "f") n0 conns H2') as [s Hs]; exists ("f" ++ s); rewrite Hs; rewrite append_assoc_str; reflexivity.
  - unfold lower_groups in HIn. cbn [lower_action] in HIn. contradiction.
  - unfold lower_groups in HIn. cbn [lower_action] in HIn. contradiction.
Qed.
Lemma append_inj : forall gname a b, gname ++ a = gname ++ b -> a = b.
Proof. induction gname as [|c gname' IH]; intros a b H; [exact H |]. cbn in H. inversion H. apply IH. exact H1. Qed.

Lemma string_prefix_ft_neq : forall gname s t, gname ++ "f" ++ s <> gname ++ "t" ++ t.
Proof. intros gname s t H. apply (append_inj gname ("f" ++ s) ("t" ++ t)) in H. simpl in H. discriminate. Qed.

Lemma control_enables_lower_groups_disjoint : forall width n0 n1 gname tb fb g,
  control_enables g (lower_control width n1 (gname ++ "f") fb) ->
  forall n conns, In (calyx_Group n conns) (lower_groups width n0 (gname ++ "t") tb) -> n <> g.
Proof.
  intros width n0 n1 gname tb fb g Hce n conns Hin.
  destruct (control_enables_lower_control_prefix width n1 (gname ++ "f") fb g Hce) as [s Hs].
  destruct (lower_groups_group_names_prefix width n0 (gname ++ "t") tb n conns Hin) as [t Ht].
  subst g n. intro H. symmetry in H. repeat rewrite append_assoc_str in H. apply (append_inj gname ("f" ++ s) ("t" ++ t)) in H. simpl in H. discriminate.
Qed.
Lemma exec_control_groups_app_right : forall c, forall f width regs cells wires g1 g2,
  (forall g0 conns, In (calyx_Group g0 conns) (g1 ++ g2) -> find_pipe_in conns = None) ->
  (forall g, control_enables g c -> (forall n conns, In (calyx_Group n conns) g2 -> n <> g)) ->
  fst (exec_control f width regs (fun _ => 0) cells wires (g1 ++ g2) c) = fst (exec_control f width regs (fun _ => 0) cells wires g1 c).
Proof.
  intros c f width regs cells wires g1 g2 Hnopipe Hskip.
  refine ((fix IHc (f : nat) (c : calyx_control) {struct f} : _ := _
           with IHs (f : nat) (steps : list calyx_control) {struct f} : (forall width0 regs0 cells0 wires0 g10 g20, (forall g0 conns, In (calyx_Group g0 conns) (g10 ++ g20) -> find_pipe_in conns = None) -> (forall g, steps_enables g steps -> forall n conns, In (calyx_Group n conns) g20 -> n <> g) -> fst (exec_steps f width0 regs0 (fun _ => 0) cells0 wires0 (g10 ++ g20) steps) = fst (exec_steps f width0 regs0 (fun _ => 0) cells0 wires0 g10 steps)) := _
           for IHc) f c width regs cells wires g1 g2 Hnopipe Hskip).
  - intros width0 regs0 cells0 wires0 g10 g20 Hnopipe0 Hskip0.
    destruct f as [|f']; [cbn [exec_control]; reflexivity |].
    destruct c as [steps | g | cond tb fb].
    + cbn [exec_control]. apply (IHs f' steps width0 regs0 cells0 wires0 g10 g20 Hnopipe0); intros g0 Hg0; apply Hskip0; apply (control_enables_seq g0 steps); exact Hg0.
    + rewrite (exec_control_enable_fst f' width0 regs0 (fun _ => 0) cells0 wires0 (g10 ++ g20) g).
      rewrite (exec_control_enable_fst f' width0 regs0 (fun _ => 0) cells0 wires0 g10 g).
      rewrite (group_r_in_app_right f' width0 regs0 cells0 wires0 g10 g20 g (fun n conns Hn => Hskip0 g (control_enables_enable g g eq_refl) n conns Hn)). reflexivity.
    + cbn [exec_control]. destruct (Nat.eqb (eval_rhs f' width0 regs0 (fun _ => 0) cells0 wires0 cond) 0).
      * exact (IHc f' fb width0 regs0 cells0 wires0 g10 g20 Hnopipe0 (fun g0 Hg0 => Hskip0 g0 (control_enables_if_r g0 cond tb fb Hg0))).
      * exact (IHc f' tb width0 regs0 cells0 wires0 g10 g20 Hnopipe0 (fun g0 Hg0 => Hskip0 g0 (control_enables_if_l g0 cond tb fb Hg0))).
  - intros width0 regs0 cells0 wires0 g10 g20 Hnopipe0 Hskip0.
    assert (Hnopipe0g10 : forall g0 conns, In (calyx_Group g0 conns) g10 -> find_pipe_in conns = None).
    { intros g0 conns H. apply (Hnopipe0 g0 conns). apply List.in_app_iff. left. exact H. }
    destruct f as [|f']; [cbn [exec_steps]; reflexivity |].
    destruct steps as [|s rest].
    + cbn [exec_steps]. reflexivity.
    + rewrite (exec_steps_cons_fst_pipe f' width0 regs0 (fun _ => 0) cells0 wires0 (g10 ++ g20) s rest Hnopipe0).
      rewrite (exec_steps_cons_fst_pipe f' width0 regs0 (fun _ => 0) cells0 wires0 g10 s rest Hnopipe0g10).
      rewrite (IHc f' s width0 regs0 cells0 wires0 g10 g20 Hnopipe0 (fun g0 Hg0 => Hskip0 g0 (steps_enables_head g0 s rest Hg0))).
      apply (IHs f' rest width0 (fst (exec_control f' width0 regs0 (fun _ => 0) cells0 wires0 g10 s)) cells0 wires0 g10 g20 Hnopipe0).
      intros g0 Hg0. apply Hskip0. apply (steps_enables_tail g0 s rest). exact Hg0.
Qed.
Lemma control_enables_lower_groups_disjoint_tf : forall width n0 n1 gname tb fb g,
  control_enables g (lower_control width n0 (gname ++ "t") tb) ->
  forall n conns, In (calyx_Group n conns) (lower_groups width n1 (gname ++ "f") fb) -> n <> g.
Proof.
  intros width n0 n1 gname tb fb g Hce n conns Hin.
  destruct (control_enables_lower_control_prefix width n0 (gname ++ "t") tb g Hce) as [s Hs].
  destruct (lower_groups_group_names_prefix width n1 (gname ++ "f") fb n conns Hin) as [t Ht].
  subst g n. intro H. symmetry in H. repeat rewrite append_assoc_str in H. apply (append_inj gname ("t" ++ s) ("f" ++ t)) in H. simpl in H. discriminate.
Qed.

Lemma string_prefix_ab_neq : forall gname s t, gname ++ "a" ++ s <> gname ++ "b" ++ t.
Proof. intros gname s t H. repeat rewrite append_assoc_str in H. apply (append_inj gname ("a" ++ s) ("b" ++ t)) in H. simpl in H. discriminate. Qed.

Lemma control_enables_lower_groups_disjoint_ab : forall width n0 n1 gname a1 a2 g,
  control_enables g (lower_control width n1 (gname ++ "b") a2) ->
  forall n conns, In (calyx_Group n conns) (lower_groups width n0 (gname ++ "a") a1) -> n <> g.
Proof.
  intros width n0 n1 gname a1 a2 g Hce n conns Hin.
  destruct (control_enables_lower_control_prefix width n1 (gname ++ "b") a2 g Hce) as [s Hs].
  destruct (lower_groups_group_names_prefix width n0 (gname ++ "a") a1 n conns Hin) as [t Ht].
  subst g n. intro H. repeat rewrite append_assoc_str in H. apply (append_inj gname ("a" ++ t) ("b" ++ s)) in H. simpl in H. discriminate.
Qed.
Lemma ccd_mono_up : forall d d' f width regs cells wires groups c,
  d <= d' -> control_closed_depth2 d f width regs cells wires groups c -> control_closed_depth2 d' f width regs cells wires groups c.
Proof.
  intros d d' f width regs cells wires groups c Hle. revert d d' Hle.
  induction c as [steps IHsteps | g | cond tb fb IHtb IHfb] using calyx_control_rec; intros d d' Hle Hccd.
  - destruct d as [|d0]; [cbn [control_closed_depth2] in Hccd; exfalso; exact Hccd |]. destruct d' as [|d'']; [lia |].
    cbn [control_closed_depth2] in Hccd. cbn [control_closed_depth2].
    apply Forall_forall. intros s Hs. apply (IHsteps s Hs d0 d''); [lia | apply (proj1 (List.Forall_forall (fun x => control_closed_depth2 d0 f width regs cells wires groups x) steps) Hccd); exact Hs].
  - rewrite (ccd_enable d f width regs cells wires groups g) in Hccd. rewrite (ccd_enable d' f width regs cells wires groups g). exact Hccd.
  - destruct d as [|d0]; [cbn [control_closed_depth2] in Hccd; exfalso; exact Hccd |]. destruct d' as [|d'']; [lia |].
    cbn [control_closed_depth2] in Hccd. cbn [control_closed_depth2]. destruct Hccd as [Hc [Htb Hfb]]. split; [exact Hc | split; [apply (IHtb d0 d''); [lia | exact Htb] | apply (IHfb d0 d''); [lia | exact Hfb]]].
Qed.
Lemma list_fuel_app : forall steps1 steps2, list_fuel steps1 <= list_fuel (steps1 ++ steps2).
Proof.
  induction steps1 as [|s rest IH]; intros steps2; simpl.
  - lia.
  - assert (list_fuel rest <= list_fuel (rest ++ steps2)) by (apply IH). lia.
Qed.
Lemma wire_lookup_app_none : forall port w1 w2, wire_lookup port w1 = None -> wire_lookup port w2 = None -> wire_lookup port (w1 ++ w2) = None.
Proof. intros. rewrite wire_lookup_app. rewrite H. exact H0. Qed.
(* All sub-actions of an action, including the action itself, for threading
   closedness/valuation hypotheses through KSeq/KIf. *)
Fixpoint sub_actions (a : k_action) : list k_action :=
  match a with
  | KSeq a1 a2 => cons a (List.app (sub_actions a1) (sub_actions a2))
  | KIf _ tb fb => cons a (List.app (sub_actions tb) (sub_actions fb))
  | _ => cons a nil
  end.

Lemma in_action_names_assign : forall a lhs e, In (KAssign lhs e) (sub_actions a) -> In lhs (action_names a).
Proof.
  induction a as [reg e0 | lhs0 e0 | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; cbn [sub_actions action_names].
  - intros lhs e [Heq | []]; inversion Heq.
  - intros lhs e [Heq | []]; injection Heq; intros; subst. cbn. left. reflexivity.
  - intros lhs e [Heq | Hin]; [inversion Heq |]. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff. left. apply (IHa1 lhs e Hin).
    + apply in_app_iff. right. apply (IHa2 lhs e Hin).
  - intros lhs e [Heq | Hin]; [inversion Heq |]. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff. right. apply in_app_iff. left. apply (IHtb lhs e Hin).
    + apply in_app_iff. right. apply in_app_iff. right. apply (IHfb lhs e Hin).
  - intros lhs e [Heq | []]; inversion Heq.
  - intros lhs e [Heq | []]; inversion Heq.
Qed.

Lemma in_action_vars_assign : forall a lhs e, In (KAssign lhs e) (sub_actions a) -> In lhs (action_vars a).
Proof.
  induction a as [reg e0 | lhs0 e0 | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; cbn [sub_actions action_vars].
  - intros lhs e [Heq | []]; inversion Heq.
  - intros lhs e [Heq | []]; injection Heq; intros; subst. cbn. left. reflexivity.
  - intros lhs e [Heq | Hin]; [inversion Heq |]. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff. left. apply (IHa1 lhs e Hin).
    + apply in_app_iff. right. apply (IHa2 lhs e Hin).
  - intros lhs e [Heq | Hin]; [inversion Heq |]. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff. right. apply in_app_iff. left. apply (IHtb lhs e Hin).
    + apply in_app_iff. right. apply in_app_iff. right. apply (IHfb lhs e Hin).
  - intros lhs e [Heq | []]; inversion Heq.
  - intros lhs e [Heq | []]; inversion Heq.
Qed.

(* From `action_vars a ∩ action_regs a = ∅`: a register read by `a` is never an
   assign left-hand side of `a`.  Used to close the register `.out` case in the
   closure lemmas (a register has no `.in` wire in `lower_wires2`). *)
Lemma action_regs_not_assign_lhs : forall a r,
  In r (action_regs a) ->
  (forall v, In v (action_regs a) -> ~ In v (action_vars a)) ->
  forall lhs e, In (KAssign lhs e) (sub_actions a) -> lhs <> r.
Proof.
  intros a r Hr Hdisj lhs e Hassign Heq. subst lhs.
  apply (Hdisj r Hr). apply (in_action_vars_assign a r e Hassign).
Qed.




Lemma lower_conns_at_in_fresh : forall width n e v s rhs,
  (forall m, v <> "inv" ++ nat_suffix m) ->
  In (calyx_Conn (s ++ ".in") rhs) (lower_conns_at width n e) ->
  s <> v.
Proof.
  intros width n e v s rhs Hinv Hin. pose proof (lower_conns_at_in_inv width n e s rhs Hin) as [m Hm]. subst s. intro H. apply (Hinv m). symmetry. exact H.
Qed.

Lemma lhs_suffix_neq_in : forall l v,
  (forall s, l = s ++ ".in" -> s <> v) ->
  ((exists s, l = s ++ ".left") \/ (exists s, l = s ++ ".right") \/ (exists s, l = s ++ ".in")) ->
  l <> v ++ ".in".
Proof.
  intros l v Hs Hsup. destruct Hsup as [Hl | [Hr | Hi]].
  - destruct Hl as [s Hs']. subst l. apply (dot_left_neq_dot_in s v).
  - destruct Hr as [s Hs']. subst l. apply (dot_right_neq_dot_in s v).
  - destruct Hi as [s Hs']. subst l. intro H. apply (Hs s eq_refl). apply (append_inj_l s v ".in" H).
Qed.

Lemma wire_lookup_free_var_in_none : forall v width n gname a,
  (forall lhs e, In (KAssign lhs e) (sub_actions a) -> lhs <> v) ->
  (forall m, v <> "inv" ++ nat_suffix m) ->
  wire_lookup (v ++ ".in") (lower_wires2 width n gname a) = None.
Proof.
  intros v width n gname a Hn Hinv. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros width n gname.
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. apply wire_lookup_none. intros l r Hl. apply (lhs_suffix_neq_in l v ltac:(intros s Hle; exact (lower_conns_at_in_fresh width n e v s r Hinv ltac:(unfold lower_conns_at; rewrite Ee; cbn [fst snd]; rewrite <- Hle; exact Hl)))) . apply (lower_conns_at_lhs_suffix width n e l r ltac:(unfold lower_conns_at; rewrite Ee; cbn [fst snd]; exact Hl)).
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. apply wire_lookup_none. intros l r Hl. apply in_app_iff in Hl. destruct Hl as [Hl | Hl].
    + apply (lhs_suffix_neq_in l v ltac:(intros s Hle; exact (lower_conns_at_in_fresh width n e v s r Hinv ltac:(unfold lower_conns_at; rewrite Ee; cbn [fst snd]; rewrite <- Hle; exact Hl)))). apply (lower_conns_at_lhs_suffix width n e l r ltac:(unfold lower_conns_at; rewrite Ee; cbn [fst snd]; exact Hl)).
    + destruct Hl as [Hl | Hl]. injection Hl as Hl' Hr'. subst l r. intro H. apply (Hn lhs e ltac:(unfold sub_actions; cbn; auto)). apply (append_inj_l lhs v ".in" H). simpl in Hl. contradiction.
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1. destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd].
    apply (wire_lookup_app_none (v ++ ".in") w2 w1).
    + assert (Hw2 : lower_wires2 width n1 (gname ++ "b") a2 = w2) by (unfold lower_wires2; cbn [lower_action]; rewrite Ea2; cbn [fst snd]; reflexivity). rewrite <- Hw2. apply (IHa2 (fun lhs' e' Hina' => Hn lhs' e' ltac:(unfold sub_actions; apply in_cons; apply in_or_app; right; exact Hina')) width n1 (gname ++ "b")).
    + assert (Hw1 : lower_wires2 width n (gname ++ "a") a1 = w1) by (unfold lower_wires2; cbn [lower_action]; rewrite Ea1; cbn [fst snd]; reflexivity). rewrite <- Hw1. apply (IHa1 (fun lhs' e' Hina' => Hn lhs' e' ltac:(unfold sub_actions; apply in_cons; apply in_or_app; left; exact Hina')) width n (gname ++ "a")).
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width n c) as [n1 [[gcond crhs] ccells]] eqn:Ec. destruct (lower_action width n1 (gname ++ "t") tb) as [n2 [[w1 g1] c1]] eqn:Et. destruct (lower_action width n2 (gname ++ "f") fb) as [n3 [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    apply (wire_lookup_app_none (v ++ ".in") gcond (w1 ++ w2)).
    + apply wire_lookup_none. intros l r Hl. apply (lhs_suffix_neq_in l v ltac:(intros s Hle; exact (lower_conns_at_in_fresh width n c v s r Hinv ltac:(unfold lower_conns_at; rewrite Ec; cbn [fst snd]; rewrite <- Hle; exact Hl)))). apply (lower_conns_at_lhs_suffix width n c l r ltac:(unfold lower_conns_at; rewrite Ec; cbn [fst snd]; exact Hl)).
    + apply (wire_lookup_app_none (v ++ ".in") w1 w2).
      * assert (Hw1 : lower_wires2 width n1 (gname ++ "t") tb = w1) by (unfold lower_wires2; cbn [lower_action]; rewrite Et; cbn [fst snd]; reflexivity). rewrite <- Hw1. apply (IHtb (fun lhs' e' Hina' => Hn lhs' e' ltac:(unfold sub_actions; apply in_cons; apply in_or_app; left; exact Hina')) width n1 (gname ++ "t")).
      * assert (Hw2 : lower_wires2 width n2 (gname ++ "f") fb = w2) by (unfold lower_wires2; cbn [lower_action]; rewrite Ef; cbn [fst snd]; reflexivity). rewrite <- Hw2. apply (IHfb (fun lhs' e' Hina' => Hn lhs' e' ltac:(unfold sub_actions; apply in_cons; apply in_or_app; right; exact Hina')) width n2 (gname ++ "f")).
  - unfold lower_wires2. cbn [lower_action]. apply wire_lookup_none. intros l r Hl. simpl in Hl. contradiction.
  - unfold lower_wires2. cbn [lower_action]. apply wire_lookup_none. intros l r Hl. simpl in Hl. contradiction.
Qed.



Lemma wire_lookup_app_none2 : forall port w1 w2, wire_lookup port (w1 ++ w2) = None -> wire_lookup port w1 = None /\ wire_lookup port w2 = None.
Proof. intros port w1 w2 H. rewrite (wire_lookup_app port w1 w2) in H. destruct (wire_lookup port w1) as [r|] eqn:Hw1; [discriminate |]. split; [reflexivity | exact H]. Qed.
Lemma closed_wires_ext_P : forall f (P : string -> Prop),
  (forall port, P port -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> P (strip_out port ++ ".right")) ->
  (forall port, P port -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall width regs cells w1 w2 rhs, (forall port, P port -> wire_lookup port w2 = None) -> P (rhs_port rhs) -> closed_rhs f width regs cells w1 rhs -> closed_rhs f width regs cells (w1 ++ w2) rhs) /\
  (forall width regs cells w1 w2 port, (forall p, P p -> wire_lookup p w2 = None) -> P port -> closed_port f width regs cells w1 port -> closed_port f width regs cells (w1 ++ w2) port).
Proof.
  intros f P Pd_l Pd_r Pd_i Pd_w.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl in H1; [exfalso; exact H1 | exfalso; exact H1].
  - split.
    + intros width regs cells w1 w2 rhs Hmiss Prh H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| exact H].
      simpl. apply (IHp width regs cells w1 w2 s Hmiss Prh H).
    + intros width regs cells w1 w2 port Hmiss Hp H. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in H.
      * destruct (String.eqb prim "std_reg"); [exact H | idtac].
        destruct (String.eqb prim "std_mult_pipe"); [exact H | idtac].
        destruct (String.eqb prim "std_add"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_sub"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_and"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_or"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_xor"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_eq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_lsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_rsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_lt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_le"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_gt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_ge"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_neq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1; simpl in H; [rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1; apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w1 w2 (strip_out port ++ ".in") r (Pd_i port Hp) ltac:(rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1; reflexivity)) H) | exfalso; exact H] | idtac].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw2; simpl in H; [rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw2; apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w1 w2 (strip_out port ++ ".in") r (Pd_i port Hp) ltac:(rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw2; reflexivity)) H) | exfalso; exact H] | idtac].
        exact H.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw3; simpl in H.
        -- destruct (wire_lookup_app_some_w1 port w1 w2 r Hw3) as [Hs | [Hn Hs2]].
           ++ rewrite Hs in H. apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w1 w2 port r Hp Hw3) H).
           ++ exfalso. rewrite (Hmiss port Hp) in Hs2. discriminate.
        -- destruct (wire_lookup port w1) as [r'|] eqn:Hw1; simpl in H.
           ++ exfalso. assert (Hc : wire_lookup port (w1 ++ w2) = Some r') by (rewrite (wire_lookup_app port w1 w2); rewrite Hw1; reflexivity). rewrite Hc in Hw3. discriminate.
           ++ destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw4; simpl in H.
              ** destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r2 Hw4) as [Hs3 | [Hn3 Hs4]].
                 --- rewrite Hs3 in H. apply (IHr width regs cells w1 w2 r2 Hmiss (Pd_w w1 w2 (strip_out port ++ ".in") r2 (Pd_i port Hp) Hw4) H).
                 --- exfalso. rewrite (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) in Hs4. discriminate.
              ** destruct (wire_lookup (strip_out port ++ ".in") w1) as [r2'|] eqn:Hw5; simpl in H.
                 --- exfalso. assert (Hc2 : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r2') by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw5; reflexivity). rewrite Hc2 in Hw4. discriminate.
                 --- exfalso; exact H.
Qed.
Lemma groups_closed_wires_ext_P : forall f (P : string -> Prop),
  (forall port, P port -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> P (strip_out port ++ ".right")) ->
  (forall port, P port -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  forall width regs cells w1 w2 groups,
  (forall port, P port -> wire_lookup port w2 = None) ->
  (forall rhs, P (rhs_port rhs)) ->
  groups_closed f width regs cells w1 groups -> groups_closed f width regs cells (w1 ++ w2) groups.
Proof.
  intros f P Pd_l Pd_r Pd_i Pd_w width regs cells w1 w2 groups Hmiss Prh H.
  destruct (closed_wires_ext_P f P Pd_l Pd_r Pd_i Pd_w) as [Crhs Cport].
  induction groups as [|gr rest IH]; simpl in *.
  - auto.
  - destruct gr as [n conns | a b]; simpl in H.
    + destruct (find_in conns) as [[reg rhs]|] eqn:F; simpl.
      * destruct H as [Hr Hg]. split; [apply (Crhs width regs cells w1 w2 rhs Hmiss (Prh rhs) Hr) | apply IH; exact Hg].
      * destruct H as [Hr Hg]. split; [exact Hr | apply IH; exact Hg].
    + apply IH. exact H.
Qed.
Lemma groups_closed_app : forall f width regs cells wires g1 g2,
  groups_closed f width regs cells wires (g1 ++ g2) <-> (groups_closed f width regs cells wires g1 /\ groups_closed f width regs cells wires g2).
Proof.
  intros f width regs cells wires g1. induction g1 as [|gr rest IH]; intros g2; simpl.
  - split; [intro H; split; [constructor | exact H] | intros [_ H]; exact H].
  - destruct gr as [n conns | a b]; simpl.
    + destruct (find_in conns) as [[reg rhs]|] eqn:F; simpl.
      * split; [intros [Hr Hg]; destruct (proj1 (IH g2) Hg) as [H1 H2]; split; [split; [exact Hr | exact H1] | exact H2] | intros [[Hr H1] H2]; split; [exact Hr | apply (proj2 (IH g2)); split; [exact H1 | exact H2]]].
      * split; [intros [Hr Hg]; destruct (proj1 (IH g2) Hg) as [H1 H2]; split; [split; [exact Hr | exact H1] | exact H2] | intros [[Hr H1] H2]; split; [exact Hr | apply (proj2 (IH g2)); split; [exact H1 | exact H2]]].
    + split; [intros Hg; destruct (proj1 (IH g2) Hg) as [H1 H2]; split; [exact H1 | exact H2] | intros [H1 H2]; apply (proj2 (IH g2)); split; [exact H1 | exact H2]].
Qed.
Lemma closed_wires_prepend_P : forall f (P : string -> Prop),
  (forall port, P port -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> P (strip_out port ++ ".right")) ->
  (forall port, P port -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall width regs cells w1 w2 rhs, (forall port, P port -> wire_lookup port w2 = None) -> P (rhs_port rhs) -> closed_rhs f width regs cells w1 rhs -> closed_rhs f width regs cells (w2 ++ w1) rhs) /\
  (forall width regs cells w1 w2 port, (forall p, P p -> wire_lookup p w2 = None) -> P port -> closed_port f width regs cells w1 port -> closed_port f width regs cells (w2 ++ w1) port).
Proof.
  intros f P Pd_l Pd_r Pd_i Pd_w.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl in H1; [exfalso; exact H1 | exfalso; exact H1].
  - split.
    + intros width regs cells w1 w2 rhs Hmiss Prh H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| exact H].
      simpl. apply (IHp width regs cells w1 w2 s Hmiss Prh H).
    + intros width regs cells w1 w2 port Hmiss Hp H. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in H.
      * destruct (String.eqb prim "std_reg"); [exact H | idtac].
        destruct (String.eqb prim "std_mult_pipe"); [exact H | idtac].
        destruct (String.eqb prim "std_add"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_sub"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_and"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_or"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_xor"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_eq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_lsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_rsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_lt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_le"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_gt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_ge"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_neq"); [destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") Hmiss (Pd_l port Hp) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") Hmiss (Pd_r port Hp) Hr)] | idtac].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1; simpl in H; [destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw2; [exfalso; rewrite (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) in Hw2; discriminate | rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw2; rewrite Hw1; apply (IHr width regs cells w1 w2 r Hmiss ltac:(apply (Pd_w w2 w1 (strip_out port ++ ".in") r); [exact (Pd_i port Hp) | rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw2; rewrite Hw1; reflexivity]) H)] | exfalso; exact H] | idtac].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw2a; simpl in H; [destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw2b; [exfalso; rewrite (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) in Hw2b; discriminate | rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw2b; rewrite Hw2a; apply (IHr width regs cells w1 w2 r Hmiss ltac:(apply (Pd_w w2 w1 (strip_out port ++ ".in") r); [exact (Pd_i port Hp) | rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw2b; rewrite Hw2a; reflexivity]) H)] | exfalso; exact H] | idtac].
        exact H.
      * destruct (wire_lookup port w2) as [r0|] eqn:Hw3; [exfalso; rewrite (Hmiss port Hp) in Hw3; discriminate | idtac].
        destruct (wire_lookup port w1) as [r|] eqn:Hw1; simpl in H.
        -- rewrite (wire_lookup_app port w2 w1); rewrite Hw3; rewrite Hw1. apply (IHr width regs cells w1 w2 r Hmiss (Pd_w w2 w1 port r Hp ltac:(rewrite (wire_lookup_app port w2 w1); rewrite Hw3; rewrite Hw1; reflexivity)) H).
        -- rewrite (wire_lookup_app port w2 w1); rewrite Hw3; rewrite Hw1. cbn [wire_lookup].
           destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw4; [exfalso; rewrite (Hmiss (strip_out port ++ ".in") (Pd_i port Hp)) in Hw4; discriminate | idtac].
           destruct (wire_lookup (strip_out port ++ ".in") w1) as [r2'|] eqn:Hw5; simpl in H.
           ++ rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw4; rewrite Hw5. apply (IHr width regs cells w1 w2 r2' Hmiss (Pd_w w2 w1 (strip_out port ++ ".in") r2' (Pd_i port Hp) ltac:(rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw4; rewrite Hw5; reflexivity)) H).
           ++ exfalso; exact H.
Qed.

Lemma groups_closed_wires_prepend_P : forall f (P : string -> Prop),
  (forall port, P port -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> P (strip_out port ++ ".right")) ->
  (forall port, P port -> P (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  forall width regs cells w1 w2 groups,
  (forall port, P port -> wire_lookup port w2 = None) ->
  (forall rhs, P (rhs_port rhs)) ->
  groups_closed f width regs cells w1 groups -> groups_closed f width regs cells (w2 ++ w1) groups.
Proof.
  intros f P Pd_l Pd_r Pd_i Pd_w width regs cells w1 w2 groups Hmiss Prh H.
  destruct (closed_wires_prepend_P f P Pd_l Pd_r Pd_i Pd_w) as [Crhs Cport].
  induction groups as [|gr rest IH]; simpl in *.
  - auto.
  - destruct gr as [n conns | a b]; simpl in H.
    + destruct (find_in conns) as [[reg rhs]|] eqn:F; simpl.
      * destruct H as [Hr Hg]. split; [apply (Crhs width regs cells w1 w2 rhs Hmiss (Prh rhs) Hr) | apply IH; exact Hg].
      * destruct H as [Hr Hg]. split; [exact Hr | apply IH; exact Hg].
    + apply IH. exact H.
Qed.
Definition lower_wires (width n : nat) (gname : string) (a : k_action) := fst (fst (snd (lower_action width n gname a))).




Fixpoint conds_of (c : calyx_control) : list calyx_rhs :=
  match c with
  | calyx_Seq steps => flat_map conds_of steps
  | calyx_Enable _ => nil
  | calyx_If cond tb fb => cond :: (conds_of tb ++ conds_of fb)
  end.

Lemma conds_of_seq_steps : forall c, conds_of c = flat_map conds_of (seq_steps c).
Proof. intros c. destruct c; simpl; [reflexivity | reflexivity | f_equal; symmetry; apply app_nil_r]. Qed.





Lemma eval_rhs_lower_rhs_at_wires_app_left : forall f (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  forall width n regs cells w1 w2 e,
  (forall v, P n (v ++ ".out")) ->
  (forall p, P n p -> wire_lookup p w2 = None) -> (forall p, Q n p -> wire_lookup p w1 <> None) ->
  eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) (lower_rhs_at width n e) = eval_rhs f width regs (fun _ => 0) cells w1 (lower_rhs_at width n e).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width n regs cells w1 w2 e Prh Hmiss Hn.
  destruct (lower_rhs_at_shape width n e (lower_rhs_at width n e) eq_refl) as [Hs | Hc].
  - destruct Hs as [v Hv]. rewrite Hv. apply (eval_rhs_sig_wires_app_left f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 v n Hmiss Hn (Prh v)).
  - destruct Hc as [w [v Hv]]. rewrite Hv. apply (eval_rhs_const_wires_app_left f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 w v n Hmiss Hn).
Qed.

Lemma closed_rhs_lower_rhs_at_wires_app_left : forall f (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  forall width n regs cells w1 w2 e,
  (forall v, P n (v ++ ".out")) ->
  (forall p, P n p -> wire_lookup p w2 = None) -> (forall p, Q n p -> wire_lookup p w1 <> None) ->
  closed_rhs f width regs cells (w1 ++ w2) (lower_rhs_at width n e) -> closed_rhs f width regs cells w1 (lower_rhs_at width n e).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width n regs cells w1 w2 e Prh Hmiss Hn.
  destruct (lower_rhs_at_shape width n e (lower_rhs_at width n e) eq_refl) as [Hs | Hc].
  - destruct Hs as [v Hv]. rewrite Hv. apply (closed_rhs_sig_wires_app_left f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 v n Hmiss Hn (Prh v)).
  - destruct Hc as [w [v Hv]]. rewrite Hv. apply (closed_rhs_const_wires_app_left f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width regs cells w1 w2 w v n Hmiss Hn).
Qed.
Lemma group_r_in_lower_rhs_at_wires_app_left : forall f (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 w2 port r, P n port -> wire_lookup port (w1 ++ w2) = Some r -> P n (rhs_port r)) ->
  forall width n regs cells w1 w2 groups g e,
  (forall v, P n (v ++ ".out")) ->
  (forall n0 conns reg0 rhs0, In (calyx_Group n0 conns) groups -> find_in conns = Some (reg0, rhs0) -> rhs0 = lower_rhs_at width n e) ->
  (forall p, P n p -> wire_lookup p w2 = None) ->
  (forall p, Q n p -> wire_lookup p w1 <> None) ->
  group_r_in f width regs (fun _ => 0) cells (w1 ++ w2) groups g = group_r_in f width regs (fun _ => 0) cells w1 groups g.
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width n regs cells w1 w2 groups g e Prh Hfind Hmiss Hn.
  induction groups as [|gr rest IH]; simpl.
  - reflexivity.
  - destruct gr as [n0 conns | a b]; simpl.
    + destruct (String.eqb n0 g) eqn:E.
      * destruct (find_in conns) as [[reg0 rhs0]|] eqn:F.
        -- rewrite (Hfind n0 conns reg0 rhs0 (or_introl eq_refl) F). f_equal. f_equal. try reflexivity. rewrite (eval_rhs_lower_rhs_at_wires_app_left f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w width n regs cells w1 w2 e Prh Hmiss Hn); reflexivity.
        -- reflexivity.
      * apply (IH (fun n0' conns' reg0' rhs0' Hin' F' => Hfind n0' conns' reg0' rhs0' (or_intror Hin') F')).
    + apply (IH (fun n0' conns' reg0' rhs0' Hin' F' => Hfind n0' conns' reg0' rhs0' (or_intror Hin') F')).
Qed.



Lemma binop_prim_neq_wire : forall op, binop_prim op <> "std_wire".
Proof.
  intro op. unfold binop_prim.
  destruct (String.eqb op "sub"); [intro H; discriminate |].
  destruct (String.eqb op "and"); [intro H; discriminate |].
  destruct (String.eqb op "or"); [intro H; discriminate |].
  destruct (String.eqb op "xor"); [intro H; discriminate |].
  destruct (String.eqb op "eq"); [intro H; discriminate |].
  destruct (String.eqb op "lsl"); [intro H; discriminate |].
  destruct (String.eqb op "lsr"); [intro H; discriminate |].
  destruct (String.eqb op "lt"); [intro H; discriminate |].
  destruct (String.eqb op "le"); [intro H; discriminate |].
  destruct (String.eqb op "gt"); [intro H; discriminate |].
  destruct (String.eqb op "ge"); [intro H; discriminate |].
  destruct (String.eqb op "neq"); [intro H; discriminate |].
  intro H; discriminate.
Qed.

Lemma lower_rhs_at_out : forall width n e s, lower_rhs_at width n e = calyx_Sig s -> s = strip_out s ++ ".out".
Proof.
  intros width n e s H. unfold lower_rhs_at in H.
  induction e as [v | v | r | op l IHl r IHr | op e IHe | what].
  - cbn [lower_expr fst snd] in H. discriminate.
  - cbn [lower_expr fst snd] in H. injection H as Hs. subst s. rewrite strip_out_app. reflexivity.
  - cbn [lower_expr fst snd] in H. injection H as Hs. subst s. rewrite strip_out_app. reflexivity.
  - destruct (lower_expr width (S n) l) as [n1' [[cl rl] ccl]] eqn:El. destruct (lower_expr width n1' r) as [n2' [[cr rr] ccr]] eqn:Er. unfold lower_rhs_at in H. cbn [lower_expr] in H. rewrite El, Er in H. cbn [fst snd] in H. injection H as Hs. subst s. rewrite (strip_out_app (binop_name op ++ nat_suffix n)). reflexivity.
  - destruct (lower_expr width (S n) e) as [n1' [[cs rhs] ccs]] eqn:Ee. unfold lower_rhs_at in H. cbn [lower_expr] in H. rewrite Ee in H. cbn [fst snd] in H. injection H as Hs. subst s. change (("inv" ++ nat_suffix n) ++ ".out" = strip_out (("inv" ++ nat_suffix n) ++ ".out") ++ ".out"). rewrite (strip_out_app ("inv" ++ nat_suffix n)). reflexivity.
  - cbn [lower_expr fst snd] in H. discriminate.
Qed.
Lemma a1_rhs_port_cell_some : forall cells port,
  (forall lhs, cell_prim lhs cells = Some "std_wire") ->
  cell_prim (strip_out port) cells <> None.
Proof.
  intros cells port Hwire. rewrite (Hwire (strip_out port)). discriminate.
Qed.

Lemma closed_wires_prepend_P4 : forall f (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 port r, P n port -> wire_lookup (strip_out port ++ ".in") w1 = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 port r, P n port -> wire_lookup port w1 = Some r -> P n (rhs_port r)) ->
  (forall width regs cells w1 w2 rhs n,
     (forall p, P n p -> wire_lookup p w2 = None) ->
     (forall p, Q n p -> wire_lookup p w2 = None) ->
     P n (rhs_port rhs) ->
     closed_rhs f width regs cells w1 rhs -> closed_rhs f width regs cells (w2 ++ w1) rhs) /\
  (forall width regs cells w1 w2 port n,
     (forall p, P n p -> wire_lookup p w2 = None) ->
     (forall p, Q n p -> wire_lookup p w2 = None) ->
     P n port ->
     closed_port f width regs cells w1 port -> closed_port f width regs cells (w2 ++ w1) port).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs cells w1 w2 rhs n HmissP HmissQ Prh H. simpl in H. exfalso. exact H.
    + intros width regs cells w1 w2 port n HmissP HmissQ Hp H. simpl in H. exfalso. exact H.
  - split.
    + intros width regs cells w1 w2 rhs n HmissP HmissQ Prh H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| exact H].
      simpl. apply (IHp width regs cells w1 w2 s n HmissP HmissQ Prh H).
    + intros width regs cells w1 w2 port n HmissP HmissQ Hp H. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in H.
      * destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
        destruct (String.eqb prim "std_add") eqn:Eadd; [apply String.eqb_eq in Eadd; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_sub") eqn:Esub; [apply String.eqb_eq in Esub; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_and") eqn:Eand; [apply String.eqb_eq in Eand; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_or") eqn:Eor; [apply String.eqb_eq in Eor; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_xor") eqn:Exor; [apply String.eqb_eq in Exor; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_eq") eqn:Eeq; [apply String.eqb_eq in Eeq; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_lsh") eqn:Elsh; [apply String.eqb_eq in Elsh; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_rsh") eqn:Ersh; [apply String.eqb_eq in Ersh; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_lt") eqn:Elt; [apply String.eqb_eq in Elt; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_le") eqn:Ele; [apply String.eqb_eq in Ele; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_gt") eqn:Egt; [apply String.eqb_eq in Egt; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_ge") eqn:Ege; [apply String.eqb_eq in Ege; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_neq") eqn:Eneq; [apply String.eqb_eq in Eneq; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1; simpl in H; [destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw2; [exfalso; rewrite (HmissQ (strip_out port ++ ".in") (Pd_iq n port Hp)) in Hw2; discriminate | rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw2; rewrite Hw1; apply (IHr width regs cells w1 w2 r n HmissP HmissQ (Pd_i n w1 port r Hp Hw1) H)] | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1b; simpl in H; [destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw2b; [exfalso; rewrite (HmissQ (strip_out port ++ ".in") (Pd_iq n port Hp)) in Hw2b; discriminate | rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw2b; rewrite Hw1b; apply (IHr width regs cells w1 w2 r n HmissP HmissQ (Pd_i n w1 port r Hp Hw1b) H)] | exfalso; exact H] |].
        exact H.
      * destruct (wire_lookup port w2) as [r0|] eqn:Hw3; [exfalso; rewrite (HmissP port Hp) in Hw3; discriminate | idtac].
        destruct (wire_lookup port w1) as [r|] eqn:Hw1; simpl in H.
        -- rewrite (wire_lookup_app port w2 w1); rewrite Hw3; rewrite Hw1. apply (IHr width regs cells w1 w2 r n HmissP HmissQ (Pd_w n w1 port r Hp Hw1) H).
        -- rewrite (wire_lookup_app port w2 w1); rewrite Hw3; rewrite Hw1. cbn [wire_lookup].
           destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw4; [exfalso; rewrite (HmissQ (strip_out port ++ ".in") (Pd_iq n port Hp)) in Hw4; discriminate | idtac].
           destruct (wire_lookup (strip_out port ++ ".in") w1) as [r2'|] eqn:Hw5; simpl in H.
           ++ rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw4; rewrite Hw5. apply (IHr width regs cells w1 w2 r2' n HmissP HmissQ (Pd_i n w1 port r2' Hp Hw5) H).
           ++ exfalso; exact H.
Qed.

Lemma closed_wires_ext_P4 : forall f (P Q : nat -> string -> Prop),
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".left")) ->
  (forall cells n port, P n port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P n (strip_out port ++ ".right")) ->
  (forall n w1 port r, P n port -> wire_lookup (strip_out port ++ ".in") w1 = Some r -> P n (rhs_port r)) ->
  (forall n port, P n port -> Q n (strip_out port ++ ".in")) ->
  (forall n w1 port r, P n port -> wire_lookup port w1 = Some r -> P n (rhs_port r)) ->
  (forall width regs cells w1 w2 rhs n,
     (forall p, P n p -> wire_lookup p w2 = None) ->
     (forall p, Q n p -> wire_lookup p w2 = None) ->
     P n (rhs_port rhs) ->
     closed_rhs f width regs cells w1 rhs -> closed_rhs f width regs cells (w1 ++ w2) rhs) /\
  (forall width regs cells w1 w2 port n,
     (forall p, P n p -> wire_lookup p w2 = None) ->
     (forall p, Q n p -> wire_lookup p w2 = None) ->
     P n port ->
     closed_port f width regs cells w1 port -> closed_port f width regs cells (w1 ++ w2) port).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w.
  induction f as [|f' [IHr IHp]].
  - split.
    + intros width regs cells w1 w2 rhs n HmissP HmissQ Prh H. simpl in H. exfalso. exact H.
    + intros width regs cells w1 w2 port n HmissP HmissQ Hp H. simpl in H. exfalso. exact H.
  - split.
    + intros width regs cells w1 w2 rhs n HmissP HmissQ Prh H. simpl in H. destruct rhs as [s | w v]; simpl in H; [| exact H].
      simpl. apply (IHp width regs cells w1 w2 s n HmissP HmissQ Prh H).
    + intros width regs cells w1 w2 port n HmissP HmissQ Hp H. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in H.
      * destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
        destruct (String.eqb prim "std_add") eqn:Eadd; [apply String.eqb_eq in Eadd; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_sub") eqn:Esub; [apply String.eqb_eq in Esub; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_and") eqn:Eand; [apply String.eqb_eq in Eand; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_or") eqn:Eor; [apply String.eqb_eq in Eor; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_xor") eqn:Exor; [apply String.eqb_eq in Exor; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_eq") eqn:Eeq; [apply String.eqb_eq in Eeq; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_lsh") eqn:Elsh; [apply String.eqb_eq in Elsh; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_rsh") eqn:Ersh; [apply String.eqb_eq in Ersh; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_lt") eqn:Elt; [apply String.eqb_eq in Elt; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_le") eqn:Ele; [apply String.eqb_eq in Ele; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_gt") eqn:Egt; [apply String.eqb_eq in Egt; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_ge") eqn:Ege; [apply String.eqb_eq in Ege; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_neq") eqn:Eneq; [apply String.eqb_eq in Eneq; subst prim; simpl in H; destruct H as [Hl Hr]; split; [apply (IHp width regs cells w1 w2 (strip_out port ++ ".left") n HmissP HmissQ (Pd_l cells n port Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp)) Hl) | apply (IHp width regs cells w1 w2 (strip_out port ++ ".right") n HmissP HmissQ (Pd_r cells n port Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp)) Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1; simpl in H; [rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1; apply (IHr width regs cells w1 w2 r n HmissP HmissQ (Pd_i n w1 port r Hp Hw1) H) | exfalso; exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1b; simpl in H; [rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1b; apply (IHr width regs cells w1 w2 r n HmissP HmissQ (Pd_i n w1 port r Hp Hw1b) H) | exfalso; exact H] |].
        exact H.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw3; simpl in H.
        -- destruct (wire_lookup_app_some_w1 port w1 w2 r Hw3) as [Hs | [Hn Hs2]].
           ++ rewrite Hs in H. apply (IHr width regs cells w1 w2 r n HmissP HmissQ (Pd_w n w1 port r Hp Hs) H).
           ++ exfalso. rewrite (HmissP port Hp) in Hs2. discriminate.
        -- destruct (wire_lookup port w1) as [r'|] eqn:Hw1; simpl in H.
           ++ exfalso. assert (Hc : wire_lookup port (w1 ++ w2) = Some r') by (rewrite (wire_lookup_app port w1 w2); rewrite Hw1; reflexivity). rewrite Hc in Hw3. discriminate.
           ++ destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw4; simpl in H.
              ** destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r2 Hw4) as [Hs3 | [Hn3 Hs4]].
                 --- rewrite Hs3 in H. apply (IHr width regs cells w1 w2 r2 n HmissP HmissQ (Pd_i n w1 port r2 Hp Hs3) H).
                 --- exfalso. rewrite (HmissQ (strip_out port ++ ".in") (Pd_iq n port Hp)) in Hs4. discriminate.
              ** destruct (wire_lookup (strip_out port ++ ".in") w1) as [r2'|] eqn:Hw5; simpl in H.
                 --- exfalso. assert (Hc2 : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r2') by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw5; reflexivity). rewrite Hc2 in Hw4. discriminate.
                 --- exfalso; exact H.
Qed.


Lemma lower_wires2_assign_in_rhs : forall width n gname a,
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  forall N x r, not_unop_name x ->
  fst (lower_action width n gname a) <= N ->
  wire_lookup (x ++ ".in") (lower_wires2 width n gname a) = Some r ->
  a1_rhs_port a N (rhs_port r).
Proof.
  intros width n gname a Hnbinop Hnunop. revert n gname Hnbinop Hnunop.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros n gname Hnbinop Hnunop N x r Hnx Hn1 Hw.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. unfold lower_wires2 in Hw. cbn [lower_action] in Hw. rewrite Ee in Hw. cbn [fst snd] in Hw.
    exfalso. pose proof (wire_lookup_some_in (x ++ ".in") r cs Hw) as Hin.
    pose proof (lower_conns_at_lhs_suffix width n e (x ++ ".in") r ltac:(unfold lower_conns_at; rewrite Ee; cbn [fst snd]; exact Hin)) as Hs.
    destruct Hs as [Hl | [Hr | Hi]].
    + destruct Hl as [s Hs']. exact (dot_in_neq_dot_left x s Hs').
    + destruct Hr as [s Hs']. exact (dot_in_neq_dot_right x s Hs').
    + destruct Hi as [s Hs']. apply (append_inj_l x s ".in") in Hs'. subst s.
      destruct (lower_conns_at_in_inv width n e x r ltac:(unfold lower_conns_at; rewrite Ee; cbn [fst snd]; exact Hin)) as [m Hm].
      exact (Hnx m Hm).
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. unfold lower_wires2 in Hw. cbn [lower_action] in Hw. rewrite Ee in Hw. cbn [fst snd] in Hw.
    set (Hnbe := fun v Hv => Hnbinop v (or_intror Hv)).
    set (Hnue := fun v Hv => Hnunop v (or_intror Hv)).
    rewrite (wire_lookup_app (x ++ ".in") cs (cons (calyx_Conn (lhs ++ ".in") rhs) nil)) in Hw.
    destruct (wire_lookup (x ++ ".in") cs) as [r1|] eqn:Hw1.
    + injection Hw as Hw'. subst r. exfalso.
      pose proof (wire_lookup_some_in (x ++ ".in") r1 cs Hw1) as Hin.
      pose proof (lower_conns_at_lhs_suffix width n e (x ++ ".in") r1 ltac:(unfold lower_conns_at; rewrite Ee; cbn [fst snd]; exact Hin)) as Hs.
      destruct Hs as [Hl | [Hr | Hi]].
      * destruct Hl as [s Hs']. exact (dot_in_neq_dot_left x s Hs').
      * destruct Hr as [s Hs']. exact (dot_in_neq_dot_right x s Hs').
      * destruct Hi as [s Hs']. apply (append_inj_l x s ".in") in Hs'. subst s.
        destruct (lower_conns_at_in_inv width n e x r1 ltac:(unfold lower_conns_at; rewrite Ee; cbn [fst snd]; exact Hin)) as [m Hm].
        exact (Hnx m Hm).
    + simpl in Hw. destruct (String.eqb (lhs ++ ".in") (x ++ ".in")) eqn:E.
      * apply String.eqb_eq in E. apply (append_inj_l lhs x ".in") in E. subst x. simpl in Hw. injection Hw as Hw'. subst r. simpl.
        rewrite <- (lower_rhs_at_Ee width n e n1 cs rhs ccl Ee). apply (lower_rhs_Prh width n N (KAssign lhs e) e Hnbe Hnue (fun v Hv => or_intror Hv) (fun v Hv => expr_vars_in_expr_names e v Hv) (fun r0 Hr0 => Hr0)).
        cbn [lower_action] in Hn1. rewrite Ee in Hn1. cbn [fst] in Hn1. rewrite (f_equal fst Ee). exact Hn1.
      * simpl in Hw. discriminate.
  - destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd]. unfold lower_wires2 in Hw. cbn [lower_action] in Hw. rewrite Ea1, Ea2 in Hw. cbn [fst snd] in Hw.
    rewrite (wire_lookup_app (x ++ ".in") w2 w1) in Hw.
    destruct (wire_lookup (x ++ ".in") w2) as [r2|] eqn:Hw2.
    + injection Hw as Hw'. subst r. apply (a1_rhs_port_mono_action a2 (KSeq a1 a2) N (rhs_port r2) (action_vars_seq_r a1 a2) (read_names_seq_r a1 a2) (action_regs_seq_r a1 a2)). apply (IHa2 n1 (gname ++ "b") (fun v Hv => Hnbinop v (action_names_seq_r a1 a2 v Hv)) (fun v Hv => Hnunop v (action_names_seq_r a1 a2 v Hv)) N x r2 Hnx).
      * cbn [lower_action] in Hn1. rewrite Ea1, Ea2 in Hn1. cbn [fst snd] in Hn1. rewrite (f_equal fst Ea2). exact Hn1.
      * unfold lower_wires2. cbn [lower_action]. rewrite Ea2. cbn [fst snd]. exact Hw2.
    + apply (a1_rhs_port_mono_action a1 (KSeq a1 a2) N (rhs_port r) (action_vars_seq_l a1 a2) (read_names_seq_l a1 a2) (action_regs_seq_l a1 a2)). apply (IHa1 n (gname ++ "a") (fun v Hv => Hnbinop v (action_names_seq_l a1 a2 v Hv)) (fun v Hv => Hnunop v (action_names_seq_l a1 a2 v Hv)) N x r Hnx).
      * cbn [lower_action] in Hn1. rewrite Ea1, Ea2 in Hn1. cbn [fst snd] in Hn1. rewrite (f_equal fst Ea1). pose proof (lower_action_counter_ge width n1 (gname ++ "b") a2) as Hg. rewrite Ea2 in Hg. cbn [fst] in Hg. exact (@Nat.le_trans n1 n2 N Hg Hn1).
      * unfold lower_wires2. cbn [lower_action]. rewrite Ea1. cbn [fst snd]. exact Hw.
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd]. unfold lower_wires2 in Hw. cbn [lower_action] in Hw. rewrite Ec, Et, Ef in Hw. cbn [fst snd] in Hw.
    rewrite (wire_lookup_app (x ++ ".in") gcond (w1 ++ w2)) in Hw.
    destruct (wire_lookup (x ++ ".in") gcond) as [rg|] eqn:Hwg.
    + injection Hw as Hw'. subst r. exfalso.
      pose proof (wire_lookup_some_in (x ++ ".in") rg gcond Hwg) as Hin.
      pose proof (lower_conns_at_lhs_suffix width n c (x ++ ".in") rg ltac:(unfold lower_conns_at; rewrite Ec; cbn [fst snd]; exact Hin)) as Hs.
      destruct Hs as [Hl | [Hr | Hi]].
      * destruct Hl as [s Hs']. exact (dot_in_neq_dot_left x s Hs').
      * destruct Hr as [s Hs']. exact (dot_in_neq_dot_right x s Hs').
      * destruct Hi as [s Hs']. apply (append_inj_l x s ".in") in Hs'. subst s.
        destruct (lower_conns_at_in_inv width n c x rg ltac:(unfold lower_conns_at; rewrite Ec; cbn [fst snd]; exact Hin)) as [m Hm].
        exact (Hnx m Hm).
    + rewrite (wire_lookup_app (x ++ ".in") w1 w2) in Hw.
      destruct (wire_lookup (x ++ ".in") w1) as [r1|] eqn:Hw1.
      * injection Hw as Hw'. subst r. apply (a1_rhs_port_mono_action tb (KIf c tb fb) N (rhs_port r1) (action_vars_if_t c tb fb) (read_names_if_t c tb fb) (action_regs_if_t c tb fb)). apply (IHtb nc (gname ++ "t") (fun v Hv => Hnbinop v (action_names_if_t c tb fb v Hv)) (fun v Hv => Hnunop v (action_names_if_t c tb fb v Hv)) N x r1 Hnx).
        -- cbn [lower_action] in Hn1. rewrite Ec in Hn1. cbn [fst snd] in Hn1. rewrite Et, Ef in Hn1. cbn [fst snd] in Hn1. rewrite (f_equal fst Et). pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hg. rewrite Ef in Hg. cbn [fst] in Hg. exact (@Nat.le_trans nt nf N Hg Hn1).
        -- unfold lower_wires2. cbn [lower_action]. rewrite Et. cbn [fst snd]. exact Hw1.
      * apply (a1_rhs_port_mono_action fb (KIf c tb fb) N (rhs_port r) (action_vars_if_f c tb fb) (read_names_if_f c tb fb) (action_regs_if_f c tb fb)). apply (IHfb nt (gname ++ "f") (fun v Hv => Hnbinop v (action_names_if_f c tb fb v Hv)) (fun v Hv => Hnunop v (action_names_if_f c tb fb v Hv)) N x r Hnx).
        -- cbn [lower_action] in Hn1. rewrite Ec in Hn1. cbn [fst snd] in Hn1. rewrite Et, Ef in Hn1. cbn [fst snd] in Hn1. rewrite (f_equal fst Ef). exact Hn1.
        -- unfold lower_wires2. cbn [lower_action]. rewrite Ef. cbn [fst snd]. exact Hw.
  - simpl in Hw. discriminate.
  - simpl in Hw. discriminate.
Qed.
Lemma lower_cells_std_wire_fresh_unop : forall width n e,
  (forall v, In v (expr_names e) -> not_unop_name v) ->
  forall s, In (calyx_Cell s "std_wire" width) (lower_cells_at width n e) -> not_unop_name s.
Proof.
  intros width n e. revert n. induction e as [vv | v | r | op l IHl rr IHrr | op e IHe | what]; intros n H s Hin; unfold lower_cells_at in Hin; cbn [lower_expr fst snd] in Hin.
  - simpl in Hin. contradiction.
  - simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs. subst s. apply (H v). simpl. left. reflexivity.
  - simpl in Hin. contradiction.
  - destruct (lower_expr width (S n) l) as [nl [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width nl rr) as [nr [[cr rrr] ccr]] eqn:Er.
    cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * apply (IHl (S n) (fun v Hv => H v (expr_names_binop_l op l rr v Hv)) s). unfold lower_cells_at. rewrite El. cbn [snd]. exact Hin.
      * apply (IHrr nl (fun v Hv => H v (expr_names_binop_r op l rr v Hv)) s). unfold lower_cells_at. rewrite Er. cbn [snd]. exact Hin.
    + simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs Hp. subst s. exfalso. exact (binop_prim_neq_wire op Hp).
  - destruct (lower_expr width (S n) e) as [ne [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (IHe (S n) (fun v Hv => H v Hv) s). unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin.
    + simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs Hp. subst s. discriminate Hp.
  - simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs Hw. subst s. intro k. symmetry. apply (unop_unsup_neq k what).
Qed.

Lemma action_cells_std_wire_fresh_unop : forall width n a,
  (forall v, In v (action_names a) -> not_unop_name v) ->
  forall s, In (calyx_Cell s "std_wire" width) (snd (action_cells width n a)) -> not_unop_name s.
Proof.
  intros width n a. revert n. induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros n H s Hin.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] cells]] eqn:Ee.
    cbn [action_cells fst snd] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin.
    apply (lower_cells_std_wire_fresh_unop width n e (fun v Hv => H v Hv) s). unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] cells]] eqn:Ee.
    cbn [action_cells fst snd] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin.
    simpl in Hin. destruct Hin as [Hin | Hin].
    + injection Hin as Hs. subst s. apply (H lhs). simpl. left. reflexivity.
    + apply (lower_cells_std_wire_fresh_unop width n e (fun v Hv => H v (or_intror Hv)) s). unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin.
  - destruct (action_cells width n a1) as [n1 c1] eqn:E1. destruct (action_cells width n1 a2) as [n2 c2] eqn:E2.
    cbn [action_cells fst snd] in Hin. rewrite E1, E2 in Hin. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (IHa1 n (fun v Hv => H v (action_names_seq_l a1 a2 v Hv)) s). rewrite E1. cbn [snd]. exact Hin.
    + apply (IHa2 n1 (fun v Hv => H v (action_names_seq_r a1 a2 v Hv)) s). rewrite E2. cbn [snd]. exact Hin.
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (action_cells width nc tb) as [nt ct] eqn:Et. destruct (action_cells width nt fb) as [nf cf] eqn:Ef.
    cbn [action_cells fst snd] in Hin. rewrite Ec, Et, Ef in Hin. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (lower_cells_std_wire_fresh_unop width n c (fun v Hv => H v (action_names_if_c c tb fb v Hv)) s). unfold lower_cells_at. rewrite Ec. cbn [snd]. exact Hin.
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * apply (IHtb nc (fun v Hv => H v (action_names_if_t c tb fb v Hv)) s). rewrite Et. cbn [snd]. exact Hin.
      * apply (IHfb nt (fun v Hv => H v (action_names_if_f c tb fb v Hv)) s). rewrite Ef. cbn [snd]. exact Hin.
  - simpl in Hin. contradiction.
  - simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs Hw. subst s. intro k. symmetry. apply (unop_unsup_neq k what).
Qed.

Lemma lower_cells_std_wire_fresh_binop : forall width n e,
  (forall v, In v (expr_names e) -> not_binop_name v) ->
  forall s, In (calyx_Cell s "std_wire" width) (lower_cells_at width n e) -> not_binop_name s.
Proof.
  intros width n e. revert n. induction e as [vv | v | r | op l IHl rr IHrr | op e IHe | what]; intros n H s Hin; unfold lower_cells_at in Hin; cbn [lower_expr fst snd] in Hin.
  - simpl in Hin. contradiction.
  - simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs. subst s. apply (H v). simpl. left. reflexivity.
  - simpl in Hin. contradiction.
  - destruct (lower_expr width (S n) l) as [nl [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width nl rr) as [nr [[cr rrr] ccr]] eqn:Er.
    cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * apply (IHl (S n) (fun v Hv => H v (expr_names_binop_l op l rr v Hv)) s). unfold lower_cells_at. rewrite El. cbn [snd]. exact Hin.
      * apply (IHrr nl (fun v Hv => H v (expr_names_binop_r op l rr v Hv)) s). unfold lower_cells_at. rewrite Er. cbn [snd]. exact Hin.
    + simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs Hp. subst s. exfalso. exact (binop_prim_neq_wire op Hp).
  - destruct (lower_expr width (S n) e) as [ne [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (IHe (S n) (fun v Hv => H v Hv) s). unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin.
    + simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs Hp. subst s. discriminate Hp.
  - simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs Hw. subst s. intros op m. symmetry. apply (binop_unsup_neq op m what).
Qed.

Lemma action_cells_std_wire_fresh_binop : forall width n a,
  (forall v, In v (action_names a) -> not_binop_name v) ->
  forall s, In (calyx_Cell s "std_wire" width) (snd (action_cells width n a)) -> not_binop_name s.
Proof.
  intros width n a. revert n. induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros n H s Hin.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] cells]] eqn:Ee.
    cbn [action_cells fst snd] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin.
    apply (lower_cells_std_wire_fresh_binop width n e (fun v Hv => H v Hv) s). unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] cells]] eqn:Ee.
    cbn [action_cells fst snd] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin.
    simpl in Hin. destruct Hin as [Hin | Hin].
    + injection Hin as Hs. subst s. apply (H lhs). simpl. left. reflexivity.
    + apply (lower_cells_std_wire_fresh_binop width n e (fun v Hv => H v (or_intror Hv)) s). unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin.
  - destruct (action_cells width n a1) as [n1 c1] eqn:E1. destruct (action_cells width n1 a2) as [n2 c2] eqn:E2.
    cbn [action_cells fst snd] in Hin. rewrite E1, E2 in Hin. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (IHa1 n (fun v Hv => H v (action_names_seq_l a1 a2 v Hv)) s). rewrite E1. cbn [snd]. exact Hin.
    + apply (IHa2 n1 (fun v Hv => H v (action_names_seq_r a1 a2 v Hv)) s). rewrite E2. cbn [snd]. exact Hin.
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (action_cells width nc tb) as [nt ct] eqn:Et. destruct (action_cells width nt fb) as [nf cf] eqn:Ef.
    cbn [action_cells fst snd] in Hin. rewrite Ec, Et, Ef in Hin. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (lower_cells_std_wire_fresh_binop width n c (fun v Hv => H v (action_names_if_c c tb fb v Hv)) s). unfold lower_cells_at. rewrite Ec. cbn [snd]. exact Hin.
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * apply (IHtb nc (fun v Hv => H v (action_names_if_t c tb fb v Hv)) s). rewrite Et. cbn [snd]. exact Hin.
      * apply (IHfb nt (fun v Hv => H v (action_names_if_f c tb fb v Hv)) s). rewrite Ef. cbn [snd]. exact Hin.
  - simpl in Hin. contradiction.
  - simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs Hw. subst s. intros op m. symmetry. apply (binop_unsup_neq op m what).
Qed.

Lemma lower_cells_std_wire_in_names : forall width n e s,
  0 < width -> In (calyx_Cell s "std_wire" width) (lower_cells_at width n e) -> In s (expr_names e).
Proof.
  intros width n e s Hgt. revert n. induction e as [vv | v | r | op l IHl rr IHrr | op e IHe | what]; intros n Hin; unfold lower_cells_at in Hin; cbn in Hin.
  - simpl in Hin. contradiction.
  - simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs. subst s. simpl. left. reflexivity.
  - simpl in Hin. contradiction.
  - destruct (lower_expr width (S n) l) as [nl [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width nl rr) as [nr [[cr rrr] ccr]] eqn:Er.
    cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * apply (expr_names_binop_l op l rr s). apply (IHl (S n)). unfold lower_cells_at. rewrite El. cbn [snd]. exact Hin.
      * apply (expr_names_binop_r op l rr s). apply (IHrr nl). unfold lower_cells_at. rewrite Er. cbn [snd]. exact Hin.
    + simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs Hp. subst s. exfalso. exact (binop_prim_neq_std_wire op Hp).
  - destruct (lower_expr width (S n) e) as [ne [[cs rhs] ccs]] eqn:Ee.
    cbn [fst snd] in Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (IHe (S n)). unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin.
    + simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs Hp. subst s. cbn in Hp. discriminate.
  - simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs Hw; subst s; simpl; lia.
Qed.

Lemma in_action_names_std_wire : forall width n a s,
  0 < width -> In (calyx_Cell s "std_wire" width) (snd (action_cells width n a)) -> In s (action_names a).
Proof.
  intros width n a s Hgt. revert n. induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros n Hin.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] cells]] eqn:Ee.
    cbn [action_cells fst snd] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin.
    apply (lower_cells_std_wire_in_names width n e s Hgt). unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] cells]] eqn:Ee.
    cbn [action_cells fst snd] in Hin. rewrite Ee in Hin. cbn [fst snd] in Hin.
    simpl in Hin. destruct Hin as [Hin | Hin].
    + injection Hin as Hs. subst s. simpl. left. reflexivity.
    + apply in_cons. apply (lower_cells_std_wire_in_names width n e s Hgt). unfold lower_cells_at. rewrite Ee. cbn [snd]. exact Hin.
  - destruct (action_cells width n a1) as [n1 c1] eqn:E1. destruct (action_cells width n1 a2) as [n2 c2] eqn:E2.
    cbn [action_cells fst snd] in Hin. rewrite E1, E2 in Hin. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply action_names_seq_l. apply (IHa1 n). rewrite E1. cbn [snd]. exact Hin.
    + apply action_names_seq_r. apply (IHa2 n1). rewrite E2. cbn [snd]. exact Hin.
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (action_cells width nc tb) as [nt ct] eqn:Et. destruct (action_cells width nt fb) as [nf cf] eqn:Ef.
    cbn [action_cells fst snd] in Hin. rewrite Ec, Et, Ef in Hin. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply action_names_if_c. apply (lower_cells_std_wire_in_names width n c s Hgt). unfold lower_cells_at. rewrite Ec. cbn [snd]. exact Hin.
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * apply action_names_if_t. apply (IHtb nc). rewrite Et. cbn [snd]. exact Hin.
      * apply action_names_if_f. apply (IHfb nt). rewrite Ef. cbn [snd]. exact Hin.
  - simpl in Hin. contradiction.
  - simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hs Hw. subst s. simpl. lia.
Qed.

Lemma dot_free_neq : forall s t, dot_free s = false -> dot_free t = true -> s <> t.
Proof.
  intros s t Hs Ht H. rewrite H in Hs. rewrite Ht in Hs. discriminate.
Qed.

(* The binop-dot ".in" ports (`add0..in` / `add0.r.in`) can never occur in the
   lowered wires: a `.in` connection's base is either `"inv" ++ nat_suffix k` or a
   (dot-free) source-level std_wire name, so the dot-containing base cannot match. *)
Lemma lower_wires_binop_dot_in_none : forall width n gname a,
  0 < width ->
  (forall v, In v (action_names a) -> dot_free v = true) ->
  forall op m,
  wire_lookup (((binop_name op ++ nat_suffix m) ++ ".") ++ ".in") (lower_wires2 width n gname a) = None.
Proof.
  intros width n gname a Hgt Hdot op m.
  apply wire_lookup_none. intros lhs rhs Hin.
  pose proof (lower_wires2_lhs_suffix width n gname a lhs rhs Hin) as Hs.
  destruct Hs as [Hl | [Hr | Hi]].
  - destruct Hl as [s Hs']. subst lhs. apply (dot_left_neq_dot_in s ((binop_name op ++ nat_suffix m) ++ ".")).
  - destruct Hr as [s Hs']. subst lhs. apply (dot_right_neq_dot_in s ((binop_name op ++ nat_suffix m) ++ ".")).
  - destruct Hi as [s Hs']. subst lhs.
    intro H. apply (append_inj_l s ((binop_name op ++ nat_suffix m) ++ ".") ".in") in H.
    pose proof (lower_wires2_in_cell width n gname a s rhs Hin) as Hcell.
    destruct Hcell as [Hinv | Hstd].
    + destruct Hinv as [k Hk]. rewrite Hk in H. symmetry in H.
      exact (dot_free_neq ((binop_name op ++ nat_suffix m) ++ ".") ("inv" ++ nat_suffix k) (dot_free_with_dot (binop_name op ++ nat_suffix m)) (dot_free_inv k) H).
    + symmetry in H.
      exact (dot_free_neq ((binop_name op ++ nat_suffix m) ++ ".") s (dot_free_with_dot (binop_name op ++ nat_suffix m)) (Hdot s (in_action_names_std_wire width n a s Hgt Hstd)) H).
Qed.

Lemma lower_wires_binop_dot_r_in_none : forall width n gname a,
  0 < width ->
  (forall v, In v (action_names a) -> dot_free v = true) ->
  forall op m,
  wire_lookup (((binop_name op ++ nat_suffix m) ++ ".r") ++ ".in") (lower_wires2 width n gname a) = None.
Proof.
  intros width n gname a Hgt Hdot op m.
  apply wire_lookup_none. intros lhs rhs Hin.
  pose proof (lower_wires2_lhs_suffix width n gname a lhs rhs Hin) as Hs.
  destruct Hs as [Hl | [Hr | Hi]].
  - destruct Hl as [s Hs']. subst lhs. apply (dot_left_neq_dot_in s ((binop_name op ++ nat_suffix m) ++ ".r")).
  - destruct Hr as [s Hs']. subst lhs. apply (dot_right_neq_dot_in s ((binop_name op ++ nat_suffix m) ++ ".r")).
  - destruct Hi as [s Hs']. subst lhs.
    intro H. apply (append_inj_l s ((binop_name op ++ nat_suffix m) ++ ".r") ".in") in H.
    pose proof (lower_wires2_in_cell width n gname a s rhs Hin) as Hcell.
    destruct Hcell as [Hinv | Hstd].
    + destruct Hinv as [k Hk]. rewrite Hk in H. symmetry in H.
      exact (dot_free_neq ((binop_name op ++ nat_suffix m) ++ ".r") ("inv" ++ nat_suffix k) (dot_free_dot_r (binop_name op ++ nat_suffix m)) (dot_free_inv k) H).
    + symmetry in H.
      exact (dot_free_neq ((binop_name op ++ nat_suffix m) ++ ".r") s (dot_free_dot_r (binop_name op ++ nat_suffix m)) (Hdot s (in_action_names_std_wire width n a s Hgt Hstd)) H).
Qed.

Lemma a1_conn_port_binop_lower_wires_none : forall width n gname a,
  0 < width ->
  (forall v, In v (action_names a) -> dot_free v = true) ->
  forall n1 port, a1_conn_port_binop n1 port ->
  wire_lookup port (lower_wires2 width n gname a) = None.
Proof.
  intros width n gname a Hgt Hdot n1 port Hp.
  destruct Hp as [op [m [Hm [Hp | Hp]]]]; subst port.
  - apply (lower_wires_binop_dot_in_none width n gname a Hgt Hdot op m).
  - apply (lower_wires_binop_dot_r_in_none width n gname a Hgt Hdot op m).
Qed.

Definition a1_conn_port_rd (a1 : k_action) (n1 : nat) (port : string) : Prop :=
  a1_conn_port_arith n1 port \/
  (exists m, m < n1 /\ port = ("inv" ++ nat_suffix m) ++ ".in") \/
  a1_conn_port_binop n1 port \/
  (exists lhs, port = lhs ++ ".in" /\ In lhs (read_names a1) /\ not_unop_name lhs) \/
  (exists op m, m < n1 /\ port = (binop_name op ++ nat_suffix m) ++ ".in") \/
  port = ".in".

Lemma a1_conn_port_arith_rd : forall a1 n port, a1_conn_port_arith n port -> a1_conn_port_rd a1 n port.
Proof. intros. left. exact H. Qed.

Lemma a1_conn_port_binop_rd : forall a1 n port, a1_conn_port_binop n port -> a1_conn_port_rd a1 n port.
Proof. intros. right. right. left. exact H. Qed.

Lemma a1_rhs_port_conn_in_rd : forall a n port,
  (forall v, In v (action_names a) -> not_unop_name v) ->
  a1_rhs_port a n port -> a1_conn_port_rd a n (strip_out port ++ ".in").
Proof.
  intros a n port Hnu Hp. destruct Hp as [He | [Hlp | [Hvar | Hreg]]].
  - subst port. cbn [strip_out]. unfold a1_conn_port_rd. right. right. right. right. right. reflexivity.
  - destruct Hlp as [c [Hps Hcell]]. subst port. rewrite (strip_out_app c). destruct Hcell as [Hb | Hi].
    + destruct Hb as [op [m [Hm Hc]]]. subst c. unfold a1_conn_port_rd. right. right. right. right. left. exists op, m. split; [exact Hm | reflexivity].
    + destruct Hi as [m [Hm Hc]]. subst c. unfold a1_conn_port_rd. right. left. exists m. split; [exact Hm | reflexivity].
  - destruct Hvar as [v [Hport [Hv [Hrn [Hnb Hnu']]]]]. subst port. rewrite (strip_out_app v). unfold a1_conn_port_rd. right. right. right. left. exists v. split; [reflexivity | split; [exact Hrn | exact Hnu']].
  - destruct Hreg as [r [Hport Hrm]]. subst port. rewrite (strip_out_app r). unfold a1_conn_port_rd. right. right. right. left. exists r. split; [reflexivity | split; [apply (action_regs_in_read_names a r Hrm) | exact (Hnu r (action_regs_in_action_names a r Hrm))]].
Qed.

Lemma a1_conn_port_binop_conn_in_rd : forall a n port,
  a1_conn_port_arith n port -> a1_conn_port_rd a n (strip_out port ++ ".in").
Proof.
  intros a n port Hp. destruct Hp as [[op [m [Hm Hp]]] | [op [m [Hm Hp]]]]; subst port.
  - rewrite (strip_out_left (binop_name op ++ nat_suffix m)). unfold a1_conn_port_rd. right. right. left. unfold a1_conn_port_binop. exists op, m. split; [exact Hm | left; reflexivity].
  - rewrite (strip_out_right (binop_name op ++ nat_suffix m)). unfold a1_conn_port_rd. right. right. left. unfold a1_conn_port_binop. exists op, m. split; [exact Hm | right; reflexivity].
Qed.

Lemma a1_conn_port_lower_wires_none : forall width N gname a1 a2,
  0 < width ->
  (forall v, In v (action_names a2) -> not_binop_name v) ->
  (forall v, In v (action_names a2) -> not_unop_name v) ->
  (forall v, In v (action_names a2) -> dot_free v = true) ->
  (forall v, In v (action_names a2) -> v <> "") ->
  (forall v lhs e, In v (read_names a1) -> In (KAssign lhs e) (sub_actions a2) -> lhs <> v) ->
  forall port, a1_conn_port_rd a1 N port -> wire_lookup port (lower_wires2 width N gname a2) = None.
Proof.
  intros width N gname a1 a2 Hgt Hnb Hnu Hdot Hnn Hdisj port Hp.
  destruct Hp as [Harith | [Hi | [Hb | [Hrd | [Hbin | Hemp]]]]].
  - destruct Harith as [Hl | Hr]; [destruct Hl as [op [m [Hm Hp]]] | destruct Hr as [op [m [Hm Hp]]]]; subst port; [apply (lower_action_wires_dot_left_fresh (binop_name op ++ nat_suffix m) width N gname a2); intros op' m' Hle; apply (binop_name_neq op op' m m' ltac:(lia)) | apply (lower_action_wires_dot_right_fresh (binop_name op ++ nat_suffix m) width N gname a2); intros op' m' Hle; apply (binop_name_neq op op' m m' ltac:(lia))].
  - destruct Hi as [m [Hm Hp]]. subst port. apply (lower_action_wires_inv_in_fresh m width N gname a2 Hm Hnu).
  - apply (a1_conn_port_binop_lower_wires_none width N gname a2 Hgt Hdot N port Hb).
  - destruct Hrd as [lhs [Hw [Hrn Hnu_lhs]]]. subst port. apply (wire_lookup_free_var_in_none lhs width N gname a2 (fun lhs' e' => Hdisj lhs lhs' e' Hrn) Hnu_lhs).
  - destruct Hbin as [op [m [Hm Hp]]]. subst port. apply (wire_lookup_free_var_in_none (binop_name op ++ nat_suffix m) width N gname a2).
    + intros lhs e Hin Heq. subst lhs. pose proof (in_action_names_assign a2 (binop_name op ++ nat_suffix m) e Hin) as Hn'. apply (Hnb (binop_name op ++ nat_suffix m) Hn' op m). reflexivity.
    + intros m0 H. apply (binop_unop_neq op m m0). exact H.
  - subst port. apply (wire_lookup_free_var_in_none "" width N gname a2).
    + intros lhs e Hin Heq. subst lhs. pose proof (in_action_names_assign a2 "" e Hin) as Hn'. apply (Hnn "" Hn'). reflexivity.
    + intros m H. apply (f_equal String.length) in H. rewrite !length_app in H. simpl in H. lia.
Qed.
Lemma nat_suffix_char_all_x : forall m i, i < m -> String.substring i 1 (nat_suffix m) = "x".
Proof.
  induction m as [|m' IH]; intros i Hi; simpl.
  - lia.
  - destruct i.
    + rewrite (substring_0_0 (nat_suffix m')). reflexivity.
    + simpl. apply IH. lia.
Qed.

Lemma inv_suffix_last_char : forall m, String.substring (2 + m) 1 ("inv" ++ nat_suffix m) = "v" \/ String.substring (2 + m) 1 ("inv" ++ nat_suffix m) = "x".
Proof.
  destruct m.
  - simpl. left. reflexivity.
  - right. change (String.substring (String.length "inv" + m) 1 ("inv" ++ nat_suffix (S m)) = "x").
    rewrite (substring_app "inv" (nat_suffix (S m)) m 1 ltac:(rewrite nat_suffix_length; simpl; lia)).
    change (String.substring m 1 (nat_suffix (S m)) = "x").
    rewrite (nat_suffix_char_all_x (S m) m ltac:(lia)). reflexivity.
Qed.

Lemma substring_last_dot : forall c, String.substring (String.length c) 1 (c ++ ".") = ".".
Proof.
  intros c. replace (String.length c) with (String.length c + 0) by lia.
  rewrite (substring_app c "." 0 1 ltac:(simpl; lia)). simpl. reflexivity.
Qed.

Lemma substring_last_dotr : forall c, String.substring (String.length c + 1) 1 (c ++ ".r") = "r".
Proof.
  intros c. rewrite (substring_app c ".r" 1 1 ltac:(simpl; lia)). simpl. reflexivity.
Qed.

Lemma strip_out_left_neq_inv : forall c m, c ++ "." <> "inv" ++ nat_suffix m.
Proof.
  intros c m H.
  assert (Hlen : String.length c = 2 + m) by (apply (f_equal String.length) in H; rewrite !length_app in H; rewrite (nat_suffix_length m) in H; simpl in H; lia).
  apply (f_equal (fun s => String.substring (String.length c) 1 s)) in H.
  rewrite (substring_last_dot c) in H. rewrite Hlen in H.
  destruct (inv_suffix_last_char m) as [Hv | Hx]; [rewrite Hv in H; discriminate | rewrite Hx in H; discriminate].
Qed.

Lemma strip_out_right_neq_inv : forall c m, c ++ ".r" <> "inv" ++ nat_suffix m.
Proof.
  intros c m H.
  assert (Hlen : String.length c + 1 = 2 + m) by (apply (f_equal String.length) in H; rewrite !length_app in H; rewrite (nat_suffix_length m) in H; simpl in H; lia).
  apply (f_equal (fun s => String.substring (String.length c + 1) 1 s)) in H.
  rewrite (substring_last_dotr c) in H. rewrite Hlen in H.
  destruct (inv_suffix_last_char m) as [Hv | Hx]; [rewrite Hv in H; discriminate | rewrite Hx in H; discriminate].
Qed.

Lemma strip_out_inv0_in_neq_inv : forall m, strip_out ("inv" ++ ".in") <> "inv" ++ nat_suffix m.
Proof.
  intros m H. unfold strip_out in H. rewrite length_app in H. simpl in H.
  change ("in" = "inv" ++ nat_suffix m) in H.
  apply (f_equal String.length) in H. rewrite length_app in H. simpl in H. rewrite (nat_suffix_length m) in H. lia.
Qed.

Lemma strip_out_inv_in_left : forall m, 1 <= m -> strip_out (("inv" ++ nat_suffix m) ++ ".in") = "inv" ++ nat_suffix (m - 1).
Proof.
  intros m Hm. rewrite (string_app_assoc "inv" (nat_suffix m) ".in"). exact (strip_out_inv_in m Hm).
Qed.

Lemma a1_rhs_port_strip_inv_lt : forall a N port m,
  (forall v, In v (action_names a) -> not_unop_name v) ->
  a1_rhs_port a N port -> strip_out port = "inv" ++ nat_suffix m -> m < N.
Proof.
  intros a N port m Hnu Hp Hs.
  destruct Hp as [Hempty | Hrest].
  - subst port. unfold strip_out in Hs. simpl in Hs. discriminate.
  - destruct Hrest as [Hlp | Hrest2].
    + destruct Hlp as [c [Hport' Hcell]]. subst port. rewrite strip_out_app in Hs.
      destruct Hcell as [Hbin | Hinv].
      * destruct Hbin as [op [m0 [Hm0 Hc]]]. subst c. exfalso. apply (inv_name_neq_binop m op m0). symmetry. exact Hs.
      * destruct Hinv as [m0 [Hm0 Hc]]. subst c. apply (append_inj "inv" (nat_suffix m0) (nat_suffix m)) in Hs. apply (nat_suffix_inj m0 m) in Hs. lia.
    + destruct Hrest2 as [Hvar | Hreg].
      * destruct Hvar as [v [Hport [Hv [Hrn [Hnb Hnu']]]]]. subst port. rewrite strip_out_out in Hs. exfalso. apply (Hnu' m). rewrite <- Hs. reflexivity.
      * destruct Hreg as [r [Hport Hrm]]. subst port. rewrite strip_out_out in Hs. exfalso. apply (Hnu r (action_regs_in_action_names a r Hrm) m). rewrite <- Hs. reflexivity.
Qed.
Lemma a1_rhs_port_strip_inv_in : forall a N port m,
  (forall v, In v (action_names a) -> not_unop_name v) ->
  a1_rhs_port a N port -> strip_out port = "inv" ++ nat_suffix m ->
  a1_conn_port N (strip_out port ++ ".in").
Proof.
  intros a N port m Hnu Hp Hs.
  rewrite Hs. unfold a1_conn_port. right. right. left. exists m. split; [exact (a1_rhs_port_strip_inv_lt a N port m Hnu Hp Hs) | reflexivity].
Qed.

Lemma lower_wires2_strip_in_rhs : forall width n gname a,
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  forall N port r,
  fst (lower_action width n gname a) <= N ->
  wire_lookup (strip_out port ++ ".in") (lower_wires2 width n gname a) = Some r ->
  a1_rhs_port a N (rhs_port r).
Proof.
  intros width n gname a Hnbinop Hnunop N port r Hn1 Hw.
  apply (lower_wires_Pd_w width n gname a Hnbinop Hnunop N (strip_out port ++ ".in") r Hn1 Hw).
Qed.

Lemma not_unop_dot_suffix : forall c suf, not_unop_name (c ++ "." ++ suf).
Proof.
  intros c suf k H.
  apply (f_equal dot_free) in H.
  assert (Hl : dot_free (c ++ "." ++ suf) = false).
  { rewrite (dot_free_app c ("." ++ suf)). simpl. destruct (dot_free c); reflexivity. }
  assert (Hr : dot_free ("inv" ++ nat_suffix k) = true).
  { apply dot_free_inv. }
  rewrite Hl in H. rewrite Hr in H. discriminate.
Qed.

Lemma a1_rhs_port_strip_out_fresh_unop : forall a n port,
  (forall v, In v (action_names a) -> not_unop_name v) ->
  a1_rhs_port a n port -> (exists m, strip_out port = "inv" ++ nat_suffix m) \/ not_unop_name (strip_out port).
Proof.
  intros a n port Hnu Hp. destruct Hp as [He | Hrest].
  - subst port. right. intros k H. apply (f_equal String.length) in H. rewrite !length_app in H. simpl in H. lia.
  - destruct Hrest as [Hl | Hrest2].
    + destruct Hl as [c [Hs Hcell]]. subst port. rewrite (strip_out_app c). destruct Hcell as [Hb | Hi2].
      * destruct Hb as [op [m [Hm Hc]]]. subst c. right. intros k H. exact (binop_unop_neq op m k H).
      * destruct Hi2 as [m [Hm Hc]]. subst c. left. exists m. reflexivity.
    + destruct Hrest2 as [Hvar | Hreg].
      * destruct Hvar as [v [Hport [Hv [Hrn [Hnb Hnu']]]]]. subst port. rewrite (strip_out_app v). right. exact Hnu'.
      * destruct Hreg as [r [Hport Hrm]]. subst port. rewrite (strip_out_app r). right. exact (Hnu r (action_regs_in_action_names a r Hrm)).
Qed.

Lemma a1_rhs_port_conn_in : forall a n port,
  (forall v, In v (action_names a) -> not_unop_name v) ->
  a1_rhs_port a n port -> a1_conn_port n (strip_out port ++ ".in").
Proof.
  intros a n port Hnu Hp. destruct (a1_rhs_port_strip_out_fresh_unop a n port Hnu Hp) as [Hinv | Hnux].
  - destruct Hinv as [m Hm]. rewrite Hm. unfold a1_conn_port. right. right. left. exists m. split; [| reflexivity]. apply (a1_rhs_port_strip_inv_lt a n port m Hnu Hp Hm).
  - unfold a1_conn_port. right. right. right. exists (strip_out port). split; [reflexivity | exact Hnux].
Qed.

Lemma a1_conn_port_binop_conn_in : forall n port,
  a1_conn_port_arith n port ->
  a1_conn_port n (strip_out port ++ ".in").
Proof.
  intros n port Hp. destruct Hp as [[op [m [Hm Hp]]] | [op [m [Hm Hp]]]]; subst port.
  - rewrite (strip_out_left (binop_name op ++ nat_suffix m)). unfold a1_conn_port. right. right. right. exists ((binop_name op ++ nat_suffix m) ++ "."). split; [reflexivity | apply (not_unop_dot_suffix (binop_name op ++ nat_suffix m) "")].
  - rewrite (strip_out_right (binop_name op ++ nat_suffix m)). unfold a1_conn_port. right. right. right. exists ((binop_name op ++ nat_suffix m) ++ ".r"). split; [reflexivity | apply (not_unop_dot_suffix (binop_name op ++ nat_suffix m) "r")].
Qed.

Lemma lower_wires2_out_fresh : forall name width n gname a,
  wire_lookup (name ++ ".out") (lower_wires2 width n gname a) = None.
Proof.
  intros name width n gname a. apply wire_lookup_none. intros lhs rhs Hin.
  pose proof (lower_wires2_lhs_suffix width n gname a lhs rhs Hin) as Hs.
  destruct Hs as [Hl | [Hr | Hi]].
  - destruct Hl as [s Hs']. subst lhs. apply (dot_left_neq_dot_out s name).
  - destruct Hr as [s Hs']. subst lhs. apply (dot_right_neq_dot_out s name).
  - destruct Hi as [s Hs']. subst lhs. apply (dot_in_neq_dot_out s name).
Qed.

Lemma lower_wires2_empty_fresh : forall width n gname a, wire_lookup "" (lower_wires2 width n gname a) = None.
Proof.
  intros width n gname a. apply wire_lookup_none. intros lhs rhs Hin.
  pose proof (lower_wires2_lhs_suffix width n gname a lhs rhs Hin) as Hs.
  destruct Hs as [Hl | [Hr | Hi]].
  - destruct Hl as [s Hs']. subst lhs. intro H. destruct s; simpl in H; discriminate.
  - destruct Hr as [s Hs']. subst lhs. intro H. destruct s; simpl in H; discriminate.
  - destruct Hi as [s Hs']. subst lhs. intro H. destruct s; simpl in H; discriminate.
Qed.

Lemma empty_neq_inv : forall m, "" <> "inv" ++ nat_suffix m.
Proof. intros m H. simpl in H. discriminate. Qed.

Lemma lower_wires2_empty_in_fresh : forall width n gname a,
  (forall v, In v (action_names a) -> v <> "") ->
  wire_lookup ("" ++ ".in") (lower_wires2 width n gname a) = None.
Proof.
  intros width n gname a Hnn.
  apply (wire_lookup_free_var_in_none "" width n gname a
    (fun lhs e Hin => Hnn lhs (in_action_names_assign a lhs e Hin))
    empty_neq_inv).
Qed.

Lemma strip_out_empty : strip_out "" = "".
Proof. reflexivity. Qed.

Lemma closed_port_none_false : forall f width regs cells wires port,
  cell_prim (strip_out port) cells = None ->
  wire_lookup port wires = None ->
  wire_lookup (strip_out port ++ ".in") wires = None ->
  closed_port (S f) width regs cells wires port = False.
Proof.
  intros f width regs cells wires port Hc Hp Hin.
  simpl. rewrite Hc. simpl. rewrite Hp. simpl. rewrite Hin. reflexivity.
Qed.

Lemma closed_rhs_a1_ext : forall f width regs cells a1 a2 n gname,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a1 n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a1) -> not_binop_name v) ->
  (forall v, In v (action_names a1) -> not_unop_name v) ->
  (forall v, In v (action_names a2) -> not_binop_name v) ->
  (forall v, In v (action_names a2) -> not_unop_name v) ->
  0 < width ->
  (forall v, In v (action_names a2) -> dot_free v = true) ->
  (forall v, In v (action_names a2) -> v <> "") ->
  (forall v lhs e, In v (read_names a1) -> In (KAssign lhs e) (sub_actions a2) -> lhs <> v) ->
  (forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) ->
  (forall v, In v (action_names a1) -> v <> "") ->
  (forall rhs, a1_rhs_port a1 (fst (lower_action width n gname a1)) (rhs_port rhs) ->
    closed_rhs f width regs cells (lower_wires width n gname a1) rhs ->
    closed_rhs f width regs cells (lower_wires width (fst (lower_action width n gname a1)) gname a2 ++ lower_wires width n gname a1) rhs) /\
  (forall port, (a1_rhs_port a1 (fst (lower_action width n gname a1)) port \/ a1_conn_port_arith (fst (lower_action width n gname a1)) port) ->
    closed_port f width regs cells (lower_wires width n gname a1) port ->
    closed_port f width regs cells (lower_wires width (fst (lower_action width n gname a1)) gname a2 ++ lower_wires width n gname a1) port).
Proof.
  intros f width regs cells a1 a2 n gname Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdot2 Hnn2 Hdisj Hdisjvr Hnn.
  set (N := fst (lower_action width n gname a1)).
  set (w1 := lower_wires width n gname a1).
  set (w2 := lower_wires width N gname a2).
  assert (Hn1 : fst (lower_action width n gname a1) <= N) by (subst N; reflexivity).
  assert (HmissP : forall p, a1_rhs_port a2 N p -> wire_lookup p w2 = None).
  { intros p Hp. subst w2. apply (lower_wires_Hmiss width N gname a2 a2 p (action_cells_std_wire_fresh_binop width N a2 Hnb2) Hnu2 Hp). }
  assert (HmissQ : forall p, a1_conn_port_rd a1 N p -> wire_lookup p w2 = None).
  { intros p Hp. subst w2. apply (a1_conn_port_lower_wires_none width N gname a1 a2 Hgt Hnb2 Hnu2 Hdot2 Hnn2 Hdisj p Hp). }
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl in H0; exfalso; exact H0.
  - split.
    + intros rhs Hrhs Hcl. simpl in Hcl. destruct rhs as [s | w v]; simpl in Hcl; [| exact Hcl].
      simpl. apply (IHp s (or_introl Hrhs) Hcl).
    + intros port Hp Hcl. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in Hcl.
      * destruct Hp as [Hp | Hpc]; [| exfalso; rewrite (a1_conn_port_arith_cell_none N cells port Hdot Hpc) in Hcp; discriminate].
        destruct (String.eqb prim "std_reg"); [exact Hcl |].
        destruct (String.eqb prim "std_mult_pipe"); [exact Hcl |].
        destruct (String.eqb prim "std_add") eqn:Eadd; [apply String.eqb_eq in Eadd; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_sub") eqn:Esub; [apply String.eqb_eq in Esub; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_and") eqn:Eand; [apply String.eqb_eq in Eand; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_or") eqn:Eor; [apply String.eqb_eq in Eor; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_xor") eqn:Exor; [apply String.eqb_eq in Exor; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_eq") eqn:Eeq; [apply String.eqb_eq in Eeq; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_lsh") eqn:Elsh; [apply String.eqb_eq in Elsh; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_rsh") eqn:Ersh; [apply String.eqb_eq in Ersh; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_lt") eqn:Elt; [apply String.eqb_eq in Elt; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_le") eqn:Ele; [apply String.eqb_eq in Ele; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_gt") eqn:Egt; [apply String.eqb_eq in Egt; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_ge") eqn:Ege; [apply String.eqb_eq in Ege; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_neq") eqn:Eneq; [apply String.eqb_eq in Eneq; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1; simpl in Hcl; [destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw2; [exfalso; rewrite (HmissQ (strip_out port ++ ".in") (a1_rhs_port_conn_in_rd a1 N port Hnu1 Hp)) in Hw2; discriminate | rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw2; rewrite Hw1; apply (IHr r (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r Hn1 Hw1) Hcl)] | exfalso; exact Hcl] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1b; simpl in Hcl; [destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw2b; [exfalso; rewrite (HmissQ (strip_out port ++ ".in") (a1_rhs_port_conn_in_rd a1 N port Hnu1 Hp)) in Hw2b; discriminate | rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw2b; rewrite Hw1b; apply (IHr r (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r Hn1 Hw1b) Hcl)] | exfalso; exact Hcl] |].
        exact Hcl.
      * destruct Hp as [Hp | Hpc].
        -- destruct Hp as [Hempty | Hrest].
           ++ subst port; exfalso.
              destruct (wire_lookup "" w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup "" w1 = None) by (subst w1; apply (lower_wires2_empty_fresh width n gname a1)); rewrite Hw0 in Hf; discriminate |].
              destruct (wire_lookup (strip_out "" ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup (strip_out "" ++ ".in") w1 = None) by (subst w1; rewrite strip_out_empty; apply (lower_wires2_empty_in_fresh width n gname a1 Hnn)); rewrite Hw1 in Hf; discriminate |].
              exact Hcl.
           ++ destruct Hrest as [Hlp | Hrest2].
              ** destruct Hlp as [c [Hport' Hlpinfo]]; subst port; exfalso;
rewrite (strip_out_app c) in Hcp. rewrite (strip_out_app c) in Hcl.
                 destruct Hlpinfo as [Hb | Hi];
                 [destruct Hb as [op [m [Hm Hc]]]; subst c;
                  destruct (wire_lookup ((binop_name op ++ nat_suffix m) ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup ((binop_name op ++ nat_suffix m) ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh (binop_name op ++ nat_suffix m) width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                  destruct (wire_lookup ((binop_name op ++ nat_suffix m) ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup ((binop_name op ++ nat_suffix m) ++ ".in") w1 = None) by (subst w1; apply (wire_lookup_free_var_in_none (binop_name op ++ nat_suffix m) width n gname a1 (fun lhs e Hin => Hnb1 lhs (in_action_names_assign a1 lhs e Hin) op m) (binop_unop_neq op m))); rewrite Hw1 in Hf; discriminate |];
                  exact Hcl
                 | destruct Hi as [m [Hm Hc]]; subst c;
                  destruct (wire_lookup (("inv" ++ nat_suffix m) ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup (("inv" ++ nat_suffix m) ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh ("inv" ++ nat_suffix m) width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                  destruct (wire_lookup (("inv" ++ nat_suffix m) ++ ".in") w1) as [r1|] eqn:Hw1; [exfalso; subst w1; pose proof (lower_wires2_inv_in_cell_prim width n gname a1 m cells r1 Hnu1 Hcok Hw1) as Hprim; rewrite Hprim in Hcp; discriminate |];
                  exact Hcl].
              ** destruct Hrest2 as [Hvar | Hreg];
                 [destruct Hvar as [v [Hport [Hv [Hrn [Hnb Hnu]]]]]; subst port; rewrite (strip_out_app v) in Hcp; rewrite (Hwire v Hv) in Hcp; discriminate
                 | destruct Hreg as [r [Hport Hrm]]; subst port; exfalso;
                   rewrite (strip_out_app r) in Hcl;
                   destruct (wire_lookup (r ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup (r ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh r width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                   destruct (wire_lookup (r ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup (r ++ ".in") w1 = None) by (subst w1; apply (wire_lookup_free_var_in_none r width n gname a1 (action_regs_not_assign_lhs a1 r Hrm Hdisjvr) (Hnu1 r (action_regs_in_action_names a1 r Hrm)))); rewrite Hw1 in Hf; discriminate |];
                   exact Hcl].
        -- destruct (wire_lookup port w2) as [r0|] eqn:Hw3; [exfalso; rewrite (HmissQ port (a1_conn_port_arith_rd a1 N port Hpc)) in Hw3; discriminate | idtac].
           destruct (wire_lookup port w1) as [r|] eqn:Hw1; simpl in Hcl.
           ++ rewrite (wire_lookup_app port w2 w1); rewrite Hw3; rewrite Hw1. apply (IHr r (lower_wires_Pd_w width n gname a1 Hnb1 Hnu1 N port r Hn1 Hw1) Hcl).
           ++ rewrite (wire_lookup_app port w2 w1); rewrite Hw3; rewrite Hw1. cbn [wire_lookup].
              destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw4; [exfalso; rewrite (HmissQ (strip_out port ++ ".in") (a1_conn_port_binop_conn_in_rd a1 N port Hpc)) in Hw4; discriminate | idtac].
              destruct (wire_lookup (strip_out port ++ ".in") w1) as [r2'|] eqn:Hw5; simpl in Hcl.
              ** rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw4; rewrite Hw5. apply (IHr r2' (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r2' Hn1 Hw5) Hcl).
              ** exfalso; exact Hcl.
Qed.

Lemma closed_rhs_a1_prepend : forall f width regs cells a1 a2 n gname,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a1 n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a1) -> not_binop_name v) ->
  (forall v, In v (action_names a1) -> not_unop_name v) ->
  (forall v, In v (action_names a2) -> not_binop_name v) ->
  (forall v, In v (action_names a2) -> not_unop_name v) ->
  0 < width ->
  (forall v, In v (action_names a2) -> dot_free v = true) ->
  (forall v, In v (action_names a2) -> v <> "") ->
  (forall v lhs e, In v (read_names a1) -> In (KAssign lhs e) (sub_actions a2) -> lhs <> v) ->
  (forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) ->
  (forall v, In v (action_names a1) -> v <> "") ->
  (forall rhs, a1_rhs_port a1 (fst (lower_action width n gname a1)) (rhs_port rhs) ->
    closed_rhs f width regs cells (lower_wires width n gname a1) rhs ->
    closed_rhs f width regs cells (lower_wires width n gname a1 ++ lower_wires width (fst (lower_action width n gname a1)) gname a2) rhs) /\
  (forall port, (a1_rhs_port a1 (fst (lower_action width n gname a1)) port \/ a1_conn_port_arith (fst (lower_action width n gname a1)) port) ->
    closed_port f width regs cells (lower_wires width n gname a1) port ->
    closed_port f width regs cells (lower_wires width n gname a1 ++ lower_wires width (fst (lower_action width n gname a1)) gname a2) port).
Proof.
  intros f width regs cells a1 a2 n gname Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdot2 Hnn2 Hdisj Hdisjvr Hnn.
  set (N := fst (lower_action width n gname a1)).
  set (w1 := lower_wires width n gname a1).
  set (w2 := lower_wires width N gname a2).
  assert (Hn1 : fst (lower_action width n gname a1) <= N) by (subst N; reflexivity).
  assert (HmissP : forall p, a1_rhs_port a2 N p -> wire_lookup p w2 = None).
  { intros p Hp. subst w2. apply (lower_wires_Hmiss width N gname a2 a2 p (action_cells_std_wire_fresh_binop width N a2 Hnb2) Hnu2 Hp). }
  assert (HmissQ : forall p, a1_conn_port_rd a1 N p -> wire_lookup p w2 = None).
  { intros p Hp. subst w2. apply (a1_conn_port_lower_wires_none width N gname a1 a2 Hgt Hnb2 Hnu2 Hdot2 Hnn2 Hdisj p Hp). }
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl in H0; exfalso; exact H0.
  - split.
    + intros rhs Hrhs Hcl. simpl in Hcl. destruct rhs as [s | w v]; simpl in Hcl; [| exact Hcl].
      simpl. apply (IHp s (or_introl Hrhs) Hcl).
    + intros port Hp Hcl. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in Hcl.
      * destruct Hp as [Hp | Hpc]; [| exfalso; rewrite (a1_conn_port_arith_cell_none N cells port Hdot Hpc) in Hcp; discriminate].
        destruct (String.eqb prim "std_reg"); [exact Hcl |].
        destruct (String.eqb prim "std_mult_pipe"); [exact Hcl |].
        destruct (String.eqb prim "std_add") eqn:Eadd; [apply String.eqb_eq in Eadd; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_sub") eqn:Esub; [apply String.eqb_eq in Esub; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_and") eqn:Eand; [apply String.eqb_eq in Eand; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_or") eqn:Eor; [apply String.eqb_eq in Eor; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_xor") eqn:Exor; [apply String.eqb_eq in Exor; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_eq") eqn:Eeq; [apply String.eqb_eq in Eeq; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_lsh") eqn:Elsh; [apply String.eqb_eq in Elsh; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_rsh") eqn:Ersh; [apply String.eqb_eq in Ersh; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_lt") eqn:Elt; [apply String.eqb_eq in Elt; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_le") eqn:Ele; [apply String.eqb_eq in Ele; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_gt") eqn:Egt; [apply String.eqb_eq in Egt; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_ge") eqn:Ege; [apply String.eqb_eq in Ege; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_neq") eqn:Eneq; [apply String.eqb_eq in Eneq; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1; simpl in Hcl; [rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1; apply (IHr r (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r Hn1 Hw1) Hcl) | exfalso; exact Hcl] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1b; simpl in Hcl; [rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1b; apply (IHr r (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r Hn1 Hw1b) Hcl) | exfalso; exact Hcl] |].
        exact Hcl.
      * destruct Hp as [Hp | Hpc].
        -- destruct Hp as [Hempty | Hrest].
           ++ subst port; exfalso.
              destruct (wire_lookup "" w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup "" w1 = None) by (subst w1; apply (lower_wires2_empty_fresh width n gname a1)); rewrite Hw0 in Hf; discriminate |].
              destruct (wire_lookup (strip_out "" ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup (strip_out "" ++ ".in") w1 = None) by (subst w1; rewrite strip_out_empty; apply (lower_wires2_empty_in_fresh width n gname a1 Hnn)); rewrite Hw1 in Hf; discriminate |].
              exact Hcl.
           ++ destruct Hrest as [Hlp | Hrest2].
              ** destruct Hlp as [c [Hport' Hlpinfo]]; subst port; exfalso;
rewrite (strip_out_app c) in Hcp. rewrite (strip_out_app c) in Hcl.
                 destruct Hlpinfo as [Hb | Hi];
                 [destruct Hb as [op [m [Hm Hc]]]; subst c;
                  destruct (wire_lookup ((binop_name op ++ nat_suffix m) ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup ((binop_name op ++ nat_suffix m) ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh (binop_name op ++ nat_suffix m) width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                  destruct (wire_lookup ((binop_name op ++ nat_suffix m) ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup ((binop_name op ++ nat_suffix m) ++ ".in") w1 = None) by (subst w1; apply (wire_lookup_free_var_in_none (binop_name op ++ nat_suffix m) width n gname a1 (fun lhs e Hin => Hnb1 lhs (in_action_names_assign a1 lhs e Hin) op m) (binop_unop_neq op m))); rewrite Hw1 in Hf; discriminate |];
                  exact Hcl
                 | destruct Hi as [m [Hm Hc]]; subst c;
                  destruct (wire_lookup (("inv" ++ nat_suffix m) ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup (("inv" ++ nat_suffix m) ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh ("inv" ++ nat_suffix m) width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                  destruct (wire_lookup (("inv" ++ nat_suffix m) ++ ".in") w1) as [r1|] eqn:Hw1; [exfalso; subst w1; pose proof (lower_wires2_inv_in_cell_prim width n gname a1 m cells r1 Hnu1 Hcok Hw1) as Hprim; rewrite Hprim in Hcp; discriminate |];
                  exact Hcl].
              ** destruct Hrest2 as [Hvar | Hreg];
                 [destruct Hvar as [v [Hport [Hv [Hrn [Hnb Hnu]]]]]; subst port; rewrite (strip_out_app v) in Hcp; rewrite (Hwire v Hv) in Hcp; discriminate
                 | destruct Hreg as [r [Hport Hrm]]; subst port; exfalso;
                   rewrite (strip_out_app r) in Hcl;
                   destruct (wire_lookup (r ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup (r ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh r width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                   destruct (wire_lookup (r ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup (r ++ ".in") w1 = None) by (subst w1; apply (wire_lookup_free_var_in_none r width n gname a1 (action_regs_not_assign_lhs a1 r Hrm Hdisjvr) (Hnu1 r (action_regs_in_action_names a1 r Hrm)))); rewrite Hw1 in Hf; discriminate |];
                   exact Hcl].
        -- destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw3; simpl in Hcl.
        ++ destruct (wire_lookup_app_some_w1 port w1 w2 r Hw3) as [Hs | [Hn Hs2]].
           ** rewrite Hs in Hcl. apply (IHr r (lower_wires_Pd_w width n gname a1 Hnb1 Hnu1 N port r Hn1 Hs) Hcl).
           ** exfalso. rewrite (HmissQ port (a1_conn_port_arith_rd a1 N port Hpc)) in Hs2. discriminate.
        ++ destruct (wire_lookup port w1) as [r'|] eqn:Hw1; simpl in Hcl.
           ** exfalso. assert (Hc : wire_lookup port (w1 ++ w2) = Some r') by (rewrite (wire_lookup_app port w1 w2); rewrite Hw1; reflexivity). rewrite Hc in Hw3. discriminate.
           ** destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw4; simpl in Hcl.
              --- destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r2 Hw4) as [Hs3 | [Hn3 Hs4]].
                 +++ rewrite Hs3 in Hcl. apply (IHr r2 (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r2 Hn1 Hs3) Hcl).
                 +++ exfalso. rewrite (HmissQ (strip_out port ++ ".in") (a1_conn_port_binop_conn_in_rd a1 N port Hpc)) in Hs4. discriminate.
              --- destruct (wire_lookup (strip_out port ++ ".in") w1) as [r2'|] eqn:Hw5; simpl in Hcl.
                 +++ exfalso. assert (Hc2 : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r2') by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw5; reflexivity). rewrite Hc2 in Hw4. discriminate.
                 +++ exfalso; exact Hcl.
Qed.


(* ==== TASK 2: lower_* closure lemmas ==== *)

Lemma closed_rhs_a1_ext_arb : forall f width regs cells a1 n gname w2 N,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a1 n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a1) -> not_binop_name v) ->
  (forall v, In v (action_names a1) -> not_unop_name v) ->
  fst (lower_action width n gname a1) <= N ->
  (forall p, a1_rhs_port a1 N p -> wire_lookup p w2 = None) ->
  (forall p, a1_conn_port_rd a1 N p -> wire_lookup p w2 = None) ->
  (forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) ->
  (forall v, In v (action_names a1) -> v <> "") ->
  (forall rhs, a1_rhs_port a1 N (rhs_port rhs) ->
    closed_rhs f width regs cells (lower_wires width n gname a1) rhs ->
    closed_rhs f width regs cells (w2 ++ lower_wires width n gname a1) rhs) /\
  (forall port, (a1_rhs_port a1 N port \/ a1_conn_port_arith N port) ->
    closed_port f width regs cells (lower_wires width n gname a1) port ->
    closed_port f width regs cells (w2 ++ lower_wires width n gname a1) port).
Proof.
  intros f width regs cells a1 n gname w2 N Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hn1 HmissP HmissQ Hdisjvr Hnn.
  set (w1 := lower_wires width n gname a1).
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl in H0; exfalso; exact H0.
  - split.
    + intros rhs Hrhs Hcl. simpl in Hcl. destruct rhs as [s | w v]; simpl in Hcl; [| exact Hcl].
      simpl. apply (IHp s (or_introl Hrhs) Hcl).
    + intros port Hp Hcl. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in Hcl.
      * destruct Hp as [Hp | Hpc]; [| exfalso; rewrite (a1_conn_port_arith_cell_none N cells port Hdot Hpc) in Hcp; discriminate].
        destruct (String.eqb prim "std_reg"); [exact Hcl |].
        destruct (String.eqb prim "std_mult_pipe"); [exact Hcl |].
        destruct (String.eqb prim "std_add") eqn:Eadd; [apply String.eqb_eq in Eadd; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_sub") eqn:Esub; [apply String.eqb_eq in Esub; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_and") eqn:Eand; [apply String.eqb_eq in Eand; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_or") eqn:Eor; [apply String.eqb_eq in Eor; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_xor") eqn:Exor; [apply String.eqb_eq in Exor; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_eq") eqn:Eeq; [apply String.eqb_eq in Eeq; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_lsh") eqn:Elsh; [apply String.eqb_eq in Elsh; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_rsh") eqn:Ersh; [apply String.eqb_eq in Ersh; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_lt") eqn:Elt; [apply String.eqb_eq in Elt; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_le") eqn:Ele; [apply String.eqb_eq in Ele; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_gt") eqn:Egt; [apply String.eqb_eq in Egt; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_ge") eqn:Ege; [apply String.eqb_eq in Ege; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_neq") eqn:Eneq; [apply String.eqb_eq in Eneq; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1; simpl in Hcl; [destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw2; [exfalso; rewrite (HmissQ (strip_out port ++ ".in") (a1_rhs_port_conn_in_rd a1 N port Hnu1 Hp)) in Hw2; discriminate | rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw2; rewrite Hw1; apply (IHr r (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r  Hn1 Hw1) Hcl)] | exfalso; exact Hcl] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1b; simpl in Hcl; [destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw2b; [exfalso; rewrite (HmissQ (strip_out port ++ ".in") (a1_rhs_port_conn_in_rd a1 N port Hnu1 Hp)) in Hw2b; discriminate | rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw2b; rewrite Hw1b; apply (IHr r (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r  Hn1 Hw1b) Hcl)] | exfalso; exact Hcl] |].
        exact Hcl.
      * destruct Hp as [Hp | Hpc].
        -- destruct Hp as [Hempty | Hrest].
           ++ subst port; exfalso.
              destruct (wire_lookup "" w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup "" w1 = None) by (subst w1; apply (lower_wires2_empty_fresh width n gname a1)); rewrite Hw0 in Hf; discriminate |].
              destruct (wire_lookup (strip_out "" ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup (strip_out "" ++ ".in") w1 = None) by (subst w1; rewrite strip_out_empty; apply (lower_wires2_empty_in_fresh width n gname a1 Hnn)); rewrite Hw1 in Hf; discriminate |].
              exact Hcl.
           ++ destruct Hrest as [Hlp | Hrest2].
              ** destruct Hlp as [c [Hport' Hlpinfo]]; subst port; exfalso;
rewrite (strip_out_app c) in Hcp. rewrite (strip_out_app c) in Hcl.
                 destruct Hlpinfo as [Hb | Hi];
                 [destruct Hb as [op [m [Hm Hc]]]; subst c;
                  destruct (wire_lookup ((binop_name op ++ nat_suffix m) ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup ((binop_name op ++ nat_suffix m) ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh (binop_name op ++ nat_suffix m) width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                  destruct (wire_lookup ((binop_name op ++ nat_suffix m) ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup ((binop_name op ++ nat_suffix m) ++ ".in") w1 = None) by (subst w1; apply (wire_lookup_free_var_in_none (binop_name op ++ nat_suffix m) width n gname a1 (fun lhs e Hin => Hnb1 lhs (in_action_names_assign a1 lhs e Hin) op m) (binop_unop_neq op m))); rewrite Hw1 in Hf; discriminate |];
                  exact Hcl
                 | destruct Hi as [m [Hm Hc]]; subst c;
                  destruct (wire_lookup (("inv" ++ nat_suffix m) ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup (("inv" ++ nat_suffix m) ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh ("inv" ++ nat_suffix m) width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                  destruct (wire_lookup (("inv" ++ nat_suffix m) ++ ".in") w1) as [r1|] eqn:Hw1; [exfalso; subst w1; pose proof (lower_wires2_inv_in_cell_prim width n gname a1 m cells r1 Hnu1 Hcok Hw1) as Hprim; rewrite Hprim in Hcp; discriminate |];
                  exact Hcl].
              ** destruct Hrest2 as [Hvar | Hreg];
                 [destruct Hvar as [v [Hport [Hv [Hrn [Hnb Hnu]]]]]; subst port; rewrite (strip_out_app v) in Hcp; rewrite (Hwire v Hv) in Hcp; discriminate
                 | destruct Hreg as [r [Hport Hrm]]; subst port; exfalso;
                   rewrite (strip_out_app r) in Hcl;
                   destruct (wire_lookup (r ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup (r ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh r width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                   destruct (wire_lookup (r ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup (r ++ ".in") w1 = None) by (subst w1; apply (wire_lookup_free_var_in_none r width n gname a1 (action_regs_not_assign_lhs a1 r Hrm Hdisjvr) (Hnu1 r (action_regs_in_action_names a1 r Hrm)))); rewrite Hw1 in Hf; discriminate |];
                   exact Hcl].
        -- destruct (wire_lookup port w2) as [r0|] eqn:Hw3; [exfalso; rewrite (HmissQ port (a1_conn_port_arith_rd a1 N port Hpc)) in Hw3; discriminate | idtac].
        destruct (wire_lookup port w1) as [r|] eqn:Hw1; simpl in Hcl.
        ++ rewrite (wire_lookup_app port w2 w1); rewrite Hw3; rewrite Hw1. apply (IHr r (lower_wires_Pd_w width n gname a1 Hnb1 Hnu1 N port r Hn1  Hw1) Hcl).
        ++ rewrite (wire_lookup_app port w2 w1); rewrite Hw3; rewrite Hw1. cbn [wire_lookup].
           destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw4; [exfalso; rewrite (HmissQ (strip_out port ++ ".in") (a1_conn_port_binop_conn_in_rd a1 N port Hpc)) in Hw4; discriminate | idtac].
           destruct (wire_lookup (strip_out port ++ ".in") w1) as [r2'|] eqn:Hw5; simpl in Hcl.
           ** rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw4; rewrite Hw5. apply (IHr r2' (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r2'  Hn1 Hw5) Hcl).
           ** exfalso; exact Hcl.
Qed.

Lemma closed_rhs_a1_prepend_arb : forall f width regs cells a1 n gname w2 N,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a1 n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a1) -> not_binop_name v) ->
  (forall v, In v (action_names a1) -> not_unop_name v) ->
  fst (lower_action width n gname a1) <= N ->
  (forall p, a1_rhs_port a1 N p -> wire_lookup p w2 = None) ->
  (forall p, a1_conn_port_rd a1 N p -> wire_lookup p w2 = None) ->
  (forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) ->
  (forall v, In v (action_names a1) -> v <> "") ->
  (forall rhs, a1_rhs_port a1 N (rhs_port rhs) ->
    closed_rhs f width regs cells (lower_wires width n gname a1) rhs ->
    closed_rhs f width regs cells (lower_wires width n gname a1 ++ w2) rhs) /\
  (forall port, (a1_rhs_port a1 N port \/ a1_conn_port_arith N port) ->
    closed_port f width regs cells (lower_wires width n gname a1) port ->
    closed_port f width regs cells (lower_wires width n gname a1 ++ w2) port).
Proof.
  intros f width regs cells a1 n gname w2 N Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hn1 HmissP HmissQ Hdisjvr Hnn.
  set (w1 := lower_wires width n gname a1).
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl in H0; exfalso; exact H0.
  - split.
    + intros rhs Hrhs Hcl. simpl in Hcl. destruct rhs as [s | w v]; simpl in Hcl; [| exact Hcl].
      simpl. apply (IHp s (or_introl Hrhs) Hcl).
    + intros port Hp Hcl. simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in Hcl.
      * destruct Hp as [Hp | Hpc]; [| exfalso; rewrite (a1_conn_port_arith_cell_none N cells port Hdot Hpc) in Hcp; discriminate].
        destruct (String.eqb prim "std_reg"); [exact Hcl |].
        destruct (String.eqb prim "std_mult_pipe"); [exact Hcl |].
        destruct (String.eqb prim "std_add") eqn:Eadd; [apply String.eqb_eq in Eadd; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_sub") eqn:Esub; [apply String.eqb_eq in Esub; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_and") eqn:Eand; [apply String.eqb_eq in Eand; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_or") eqn:Eor; [apply String.eqb_eq in Eor; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_xor") eqn:Exor; [apply String.eqb_eq in Exor; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_eq") eqn:Eeq; [apply String.eqb_eq in Eeq; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_lsh") eqn:Elsh; [apply String.eqb_eq in Elsh; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_rsh") eqn:Ersh; [apply String.eqb_eq in Ersh; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_lt") eqn:Elt; [apply String.eqb_eq in Elt; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_le") eqn:Ele; [apply String.eqb_eq in Ele; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_gt") eqn:Egt; [apply String.eqb_eq in Egt; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_ge") eqn:Ege; [apply String.eqb_eq in Ege; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_neq") eqn:Eneq; [apply String.eqb_eq in Eneq; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a1_rhs_port_left a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a1_rhs_port_right a1 N cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1; simpl in Hcl; [rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1; apply (IHr r (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r  Hn1 Hw1) Hcl) | exfalso; exact Hcl] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1b; simpl in Hcl; [rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1b; apply (IHr r (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r  Hn1 Hw1b) Hcl) | exfalso; exact Hcl] |].
        exact Hcl.
      * destruct Hp as [Hp | Hpc].
        -- destruct Hp as [Hempty | Hrest].
           ++ subst port; exfalso.
              destruct (wire_lookup "" w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup "" w1 = None) by (subst w1; apply (lower_wires2_empty_fresh width n gname a1)); rewrite Hw0 in Hf; discriminate |].
              destruct (wire_lookup (strip_out "" ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup (strip_out "" ++ ".in") w1 = None) by (subst w1; rewrite strip_out_empty; apply (lower_wires2_empty_in_fresh width n gname a1 Hnn)); rewrite Hw1 in Hf; discriminate |].
              exact Hcl.
           ++ destruct Hrest as [Hlp | Hrest2].
              ** destruct Hlp as [c [Hport' Hlpinfo]]; subst port; exfalso;
rewrite (strip_out_app c) in Hcp. rewrite (strip_out_app c) in Hcl.
                 destruct Hlpinfo as [Hb | Hi];
                 [destruct Hb as [op [m [Hm Hc]]]; subst c;
                  destruct (wire_lookup ((binop_name op ++ nat_suffix m) ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup ((binop_name op ++ nat_suffix m) ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh (binop_name op ++ nat_suffix m) width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                  destruct (wire_lookup ((binop_name op ++ nat_suffix m) ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup ((binop_name op ++ nat_suffix m) ++ ".in") w1 = None) by (subst w1; apply (wire_lookup_free_var_in_none (binop_name op ++ nat_suffix m) width n gname a1 (fun lhs e Hin => Hnb1 lhs (in_action_names_assign a1 lhs e Hin) op m) (binop_unop_neq op m))); rewrite Hw1 in Hf; discriminate |];
                  exact Hcl
                 | destruct Hi as [m [Hm Hc]]; subst c;
                  destruct (wire_lookup (("inv" ++ nat_suffix m) ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup (("inv" ++ nat_suffix m) ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh ("inv" ++ nat_suffix m) width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                  destruct (wire_lookup (("inv" ++ nat_suffix m) ++ ".in") w1) as [r1|] eqn:Hw1; [exfalso; subst w1; pose proof (lower_wires2_inv_in_cell_prim width n gname a1 m cells r1 Hnu1 Hcok Hw1) as Hprim; rewrite Hprim in Hcp; discriminate |];
                  exact Hcl].
              ** destruct Hrest2 as [Hvar | Hreg];
                 [destruct Hvar as [v [Hport [Hv [Hrn [Hnb Hnu]]]]]; subst port; rewrite (strip_out_app v) in Hcp; rewrite (Hwire v Hv) in Hcp; discriminate
                 | destruct Hreg as [r [Hport Hrm]]; subst port; exfalso;
                   rewrite (strip_out_app r) in Hcl;
                   destruct (wire_lookup (r ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup (r ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh r width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                   destruct (wire_lookup (r ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup (r ++ ".in") w1 = None) by (subst w1; apply (wire_lookup_free_var_in_none r width n gname a1 (action_regs_not_assign_lhs a1 r Hrm Hdisjvr) (Hnu1 r (action_regs_in_action_names a1 r Hrm)))); rewrite Hw1 in Hf; discriminate |];
                   exact Hcl].
        -- destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw3; simpl in Hcl.
        ++ destruct (wire_lookup_app_some_w1 port w1 w2 r Hw3) as [Hs | [Hn Hs2]].
           ** rewrite Hs in Hcl. apply (IHr r (lower_wires_Pd_w width n gname a1 Hnb1 Hnu1 N port r Hn1  Hs) Hcl).
           ** exfalso. rewrite (HmissQ port (a1_conn_port_arith_rd a1 N port Hpc)) in Hs2. discriminate.
        ++ destruct (wire_lookup port w1) as [r'|] eqn:Hw1; simpl in Hcl.
           ** exfalso. assert (Hc : wire_lookup port (w1 ++ w2) = Some r') by (rewrite (wire_lookup_app port w1 w2); rewrite Hw1; reflexivity). rewrite Hc in Hw3. discriminate.
           ** destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw4; simpl in Hcl.
              --- destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r2 Hw4) as [Hs3 | [Hn3 Hs4]].
                 +++ rewrite Hs3 in Hcl. apply (IHr r2 (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r2  Hn1 Hs3) Hcl).
                 +++ exfalso. rewrite (HmissQ (strip_out port ++ ".in") (a1_conn_port_binop_conn_in_rd a1 N port Hpc)) in Hs4. discriminate.
              --- destruct (wire_lookup (strip_out port ++ ".in") w1) as [r2'|] eqn:Hw5; simpl in Hcl.
                 +++ exfalso. assert (Hc2 : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r2') by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw5; reflexivity). rewrite Hc2 in Hw4. discriminate.
                 +++ exfalso; exact Hcl.
Qed.



Lemma lower_action_fst_gname_irr : forall width n g1 g2 a, fst (lower_action width n g1 a) = fst (lower_action width n g2 a).
Proof.
  intros width n g1 g2 a. revert n g1 g2.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros n g1 g2; cbn [lower_action].
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. reflexivity.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. reflexivity.
  - destruct (lower_action width n (g1 ++ "a") a1) as [n1 [[w1 g1'] c1]] eqn:Ea1.
    destruct (lower_action width n1 (g1 ++ "b") a2) as [n2 [[w2 g2'] c2]] eqn:Ea2.
    destruct (lower_action width n (g2 ++ "a") a1) as [n1' [[w1' g1''] c1']] eqn:Eb1.
    destruct (lower_action width n1' (g2 ++ "b") a2) as [n2' [[w2' g2''] c2']] eqn:Eb2.
    specialize (IHa1 n (g1 ++ "a") (g2 ++ "a")). rewrite Ea1, Eb1 in IHa1. cbn [fst] in IHa1.
    rewrite <- IHa1 in Eb2.
    specialize (IHa2 n1 (g1 ++ "b") (g2 ++ "b")). rewrite Ea2, Eb2 in IHa2. cbn [fst] in IHa2.
    exact IHa2.
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (g1 ++ "t") tb) as [nt [[w1 g1'] c1]] eqn:Et.
    destruct (lower_action width nt (g1 ++ "f") fb) as [nf [[w2 g2'] c2]] eqn:Ef.
    destruct (lower_action width nc (g2 ++ "t") tb) as [nt' [[w1' g1''] c1']] eqn:Et2.
    destruct (lower_action width nt' (g2 ++ "f") fb) as [nf' [[w2' g2''] c2']] eqn:Ef2.
    specialize (IHtb nc (g1 ++ "t") (g2 ++ "t")). rewrite Et, Et2 in IHtb. cbn [fst] in IHtb.
    rewrite <- IHtb in Ef2.
    specialize (IHfb nt (g1 ++ "f") (g2 ++ "f")). rewrite Ef, Ef2 in IHfb. cbn [fst] in IHfb.
    exact IHfb.
  - reflexivity.
  - reflexivity.
Qed.

(* action_cells_ok is invariant under the group-name prefix (the prefix only threads
   through sub-actions; the cell facts themselves are gname-independent). *)
Lemma action_cells_ok_gname_irr : forall width a n g1 g2 cells,
  action_cells_ok width a n g1 cells -> action_cells_ok width a n g2 cells.
Proof.
  intros width a. induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros n g1 g2 cells H; simpl in *.
  - exact H.
  - exact H.
  - destruct H as [H1 H2]. split.
    + apply (IHa1 n (g1 ++ "a") (g2 ++ "a") cells H1).
    + apply (IHa2 (fst (lower_action width n (g2 ++ "a") a1)) (g1 ++ "b") (g2 ++ "b") cells).
      rewrite <- (lower_action_fst_gname_irr width n (g2 ++ "a") (g1 ++ "a") a1) in H2. exact H2.
  - destruct H as [Hc [Ht Hf]]. split; [exact Hc | split].
    + apply (IHtb (fst (lower_expr width n c)) (g1 ++ "t") (g2 ++ "t") cells Ht).
    + apply (IHfb (fst (lower_action width (fst (lower_expr width n c)) (g2 ++ "t") tb)) (g1 ++ "f") (g2 ++ "f") cells).
      rewrite <- (lower_action_fst_gname_irr width (fst (lower_expr width n c)) (g2 ++ "t") (g1 ++ "t") tb) in Hf. exact Hf.
  - exact H.
  - exact H.
Qed.

(* groups-lift of closed_rhs_a1_ext *)
Lemma lower_wires2_gname_irr : forall width n g1 g2 a, lower_wires2 width n g1 a = lower_wires2 width n g2 a.
Proof.
  intros width n g1 g2 a. revert n g1 g2.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros n g1 g2; unfold lower_wires2; cbn [lower_action fst snd].
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. reflexivity.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. reflexivity.
  - destruct (lower_action width n (g1 ++ "a") a1) as [n1 [[w1 g1'] c1]] eqn:Ea1.
    destruct (lower_action width n1 (g1 ++ "b") a2) as [n2 [[w2 g2'] c2]] eqn:Ea2.
    destruct (lower_action width n (g2 ++ "a") a1) as [n1' [[w1' g1''] c1']] eqn:Eb1.
    destruct (lower_action width n1' (g2 ++ "b") a2) as [n2' [[w2' g2''] c2']] eqn:Eb2.
    pose proof (lower_action_fst_gname_irr width n (g1 ++ "a") (g2 ++ "a") a1) as Hn1.
    rewrite Ea1, Eb1 in Hn1. cbn [fst] in Hn1.
    rewrite <- Hn1 in Eb2.
    specialize (IHa2 n1 (g1 ++ "b") (g2 ++ "b")). unfold lower_wires2 in IHa2. rewrite Ea2, Eb2 in IHa2. cbn [fst snd] in IHa2.
    specialize (IHa1 n (g1 ++ "a") (g2 ++ "a")). unfold lower_wires2 in IHa1. rewrite Ea1, Eb1 in IHa1. cbn [fst snd] in IHa1.
    cbn [fst snd]. rewrite IHa2, IHa1. reflexivity.
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (g1 ++ "t") tb) as [nt [[w1 g1'] c1]] eqn:Et.
    destruct (lower_action width nt (g1 ++ "f") fb) as [nf [[w2 g2'] c2]] eqn:Ef.
    destruct (lower_action width nc (g2 ++ "t") tb) as [nt' [[w1' g1''] c1']] eqn:Et2.
    destruct (lower_action width nt' (g2 ++ "f") fb) as [nf' [[w2' g2''] c2']] eqn:Ef2.
    pose proof (lower_action_fst_gname_irr width nc (g1 ++ "t") (g2 ++ "t") tb) as Hnt.
    rewrite Et, Et2 in Hnt. cbn [fst] in Hnt.
    rewrite <- Hnt in Ef2.
    specialize (IHtb nc (g1 ++ "t") (g2 ++ "t")). unfold lower_wires2 in IHtb. rewrite Et, Et2 in IHtb. cbn [fst snd] in IHtb.
    specialize (IHfb nt (g1 ++ "f") (g2 ++ "f")). unfold lower_wires2 in IHfb. rewrite Ef, Ef2 in IHfb. cbn [fst snd] in IHfb.
    cbn [fst snd]. rewrite IHtb, IHfb. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma lower_wires_gname_irr : forall width n g1 g2 a, lower_wires width n g1 a = lower_wires width n g2 a.
Proof. intros. exact (lower_wires2_gname_irr width n g1 g2 a). Qed.


Lemma groups_closed_wires_ext_a1 : forall f width regs cells a1 n gname w2 N,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a1 n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a1) -> not_binop_name v) ->
  (forall v, In v (action_names a1) -> not_unop_name v) ->
  fst (lower_action width n gname a1) <= N ->
  (forall p, a1_rhs_port a1 N p -> wire_lookup p w2 = None) ->
  (forall p, a1_conn_port_rd a1 N p -> wire_lookup p w2 = None) ->
  (forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) ->
  (forall v, In v (action_names a1) -> v <> "") ->
  forall groups,
    (forall rhs, (exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a1)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a1)) /\ (forall v, In v (expr_vars e) -> In v (read_names a1)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a1)) /\ n <= n' /\ fst (lower_expr width n' e) <= N) -> a1_rhs_port a1 N (rhs_port rhs)) ->
    (forall g conns reg rhs, In (calyx_Group g conns) groups -> find_in conns = Some (reg, rhs) -> exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a1)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a1)) /\ (forall v, In v (expr_vars e) -> In v (read_names a1)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a1)) /\ n <= n' /\ fst (lower_expr width n' e) <= N) ->
  groups_closed f width regs cells (lower_wires width n gname a1) groups ->
  groups_closed f width regs cells (lower_wires width n gname a1 ++ w2) groups.
Proof.
  intros f width regs cells a1 n gname w2 N Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hn1 HmissP HmissQ Hdisjvr Hnn.
  destruct (closed_rhs_a1_prepend_arb f width regs cells a1 n gname w2 N Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hn1 HmissP HmissQ Hdisjvr Hnn) as [Crhs Cport].
  induction groups as [|g rest IH]; intros Prh Hwit H; simpl in *.
  - constructor.
  - destruct g as [n0 conns | a b]; simpl in H.
    + destruct (find_in conns) as [[reg rhs]|] eqn:F; simpl in H.
      * destruct H as [Hr Hg]. split; [apply (Crhs rhs (Prh rhs (Hwit n0 conns reg rhs (or_introl eq_refl) F)) Hr) | apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact Hg]].
      * destruct H as [Hr Hg]. split; [exact Hr | apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact Hg]].
    + apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact H].
Qed.

Lemma groups_closed_wires_prepend_a1 : forall f width regs cells a1 n gname w2 N,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a1 n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a1) -> not_binop_name v) ->
  (forall v, In v (action_names a1) -> not_unop_name v) ->
  fst (lower_action width n gname a1) <= N ->
  (forall p, a1_rhs_port a1 N p -> wire_lookup p w2 = None) ->
  (forall p, a1_conn_port_rd a1 N p -> wire_lookup p w2 = None) ->
  (forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) ->
  (forall v, In v (action_names a1) -> v <> "") ->
  forall groups,
    (forall rhs, (exists n' e, rhs = lower_rhs_at width n' e) -> a1_rhs_port a1 N (rhs_port rhs)) ->
    (forall g conns reg rhs, In (calyx_Group g conns) groups -> find_in conns = Some (reg, rhs) -> exists n' e, rhs = lower_rhs_at width n' e) ->
  groups_closed f width regs cells (lower_wires width n gname a1) groups ->
  groups_closed f width regs cells (w2 ++ lower_wires width n gname a1) groups.
Proof.
  intros f width regs cells a1 n gname w2 N Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hn1 HmissP HmissQ Hdisjvr Hnn.
  destruct (closed_rhs_a1_ext_arb f width regs cells a1 n gname w2 N Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hn1 HmissP HmissQ Hdisjvr Hnn) as [Crhs Cport].
  induction groups as [|g rest IH]; intros Prh Hwit H; simpl in *.
  - constructor.
  - destruct g as [n0 conns | a b]; simpl in H.
    + destruct (find_in conns) as [[reg rhs]|] eqn:F; simpl in H.
      * destruct H as [Hr Hg]. split; [apply (Crhs rhs (Prh rhs (Hwit n0 conns reg rhs (or_introl eq_refl) F)) Hr) | apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact Hg]].
      * destruct H as [Hr Hg]. split; [exact Hr | apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact Hg]].
    + apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact H].
Qed.

Lemma lower_groups_find_in_lower_rhs_at : forall width n gname a g conns reg rhs,
  In (calyx_Group g conns) (lower_groups width n gname a) ->
  find_in conns = Some (reg, rhs) ->
  exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a)) /\ (forall v, In v (expr_vars e) -> In v (read_names a)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a)) /\ n <= n' /\ fst (lower_expr width n' e) <= fst (lower_action width n gname a).
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros width n gname g conns reg0 rhs Hin F; unfold lower_groups in Hin; cbn [lower_action] in Hin.
  - destruct (lower_expr width n e) as [n1 [[cs rhs'] ccl]] eqn:Ee. cbn [fst snd] in Hin.
    simpl in Hin. destruct Hin as [Hin | []].
    injection Hin as Hg Hc. subst g conns.
    rewrite (find_in_cons_in reg rhs' (cons (calyx_Conn (reg ++ ".write_en") (calyx_Const 1 1)) (cons (calyx_Conn (gname ++ "[done]") (calyx_Sig (reg ++ ".done"))) nil))) in F.
    injection F as Freg Frhs. subst reg0 rhs.
    exists n, e. split; [unfold lower_rhs_at; rewrite Ee; reflexivity | split; [simpl; auto | split; [simpl; auto | split; [intros v Hv; apply (expr_vars_in_expr_names e v Hv) | split; [simpl; auto | split; [lia | cbn [lower_action fst snd]; rewrite Ee; reflexivity]]]]]].
  - destruct (lower_expr width n e) as [n1 [[cs rhs'] ccl]] eqn:Ee. cbn [fst snd] in Hin. simpl in Hin. contradiction.
  - destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + destruct (IHa1 width n (gname ++ "a") g conns reg0 rhs) as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]].
      * unfold lower_groups. rewrite Ea1. cbn [fst snd]. exact Hin.
      * exact F.
      * exists n', e. split; [exact Heq | split; [intros v Hv; apply (action_names_seq_l a1 a2 v (Hmem v Hv)) | split; [intros v Hv; apply (action_vars_seq_l a1 a2 v (Hmemv v Hv)) | split; [intros v Hv; apply (read_names_seq_l a1 a2 v (Hmemvr v Hv)) | split; [intros r Hr; apply (action_regs_seq_l a1 a2 r (Hmemr r Hr)) | split; [exact Hlb | cbn [lower_action fst snd]; rewrite Ea1, Ea2; cbn [fst]; rewrite (f_equal fst Ea1) in Hctr; pose proof (lower_action_counter_ge width n1 (gname ++ "b") a2) as Hc; rewrite (f_equal fst Ea2) in Hc; cbn [fst] in Hc; exact (@Nat.le_trans (fst (lower_expr width n' e)) n1 n2 Hctr Hc)]]]]]].
    + destruct (IHa2 width n1 (gname ++ "b") g conns reg0 rhs) as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]].
      * unfold lower_groups. rewrite Ea2. cbn [fst snd]. exact Hin.
      * exact F.
      * exists n', e. split; [exact Heq | split; [intros v Hv; apply (action_names_seq_r a1 a2 v (Hmem v Hv)) | split; [intros v Hv; apply (action_vars_seq_r a1 a2 v (Hmemv v Hv)) | split; [intros v Hv; apply (read_names_seq_r a1 a2 v (Hmemvr v Hv)) | split; [intros r Hr; apply (action_regs_seq_r a1 a2 r (Hmemr r Hr)) | split; [pose proof (lower_action_counter_ge width n (gname ++ "a") a1) as Hn1; rewrite (f_equal fst Ea1) in Hn1; cbn [fst] in Hn1; exact (@Nat.le_trans n n1 n' Hn1 Hlb) | cbn [lower_action fst snd]; rewrite Ea1, Ea2; cbn [fst snd]; rewrite (f_equal fst Ea2) in Hctr; cbn [fst] in Hctr; exact Hctr]]]]]].
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + destruct (IHtb width nc (gname ++ "t") g conns reg0 rhs) as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]].
      * unfold lower_groups. rewrite Et. cbn [fst snd]. exact Hin.
      * exact F.
      * exists n', e. split; [exact Heq | split; [intros v Hv; apply (action_names_if_t c tb fb v (Hmem v Hv)) | split; [intros v Hv; apply (action_vars_if_t c tb fb v (Hmemv v Hv)) | split; [intros v Hv; apply (read_names_if_t c tb fb v (Hmemvr v Hv)) | split; [intros r Hr; apply (action_regs_if_t c tb fb r (Hmemr r Hr)) | split; [pose proof (lower_expr_counter_ge width n c) as Hnc; rewrite (f_equal fst Ec) in Hnc; cbn [fst] in Hnc; exact (@Nat.le_trans n nc n' Hnc Hlb) | cbn [lower_action fst snd]; rewrite Ec, Et, Ef; cbn [fst]; rewrite (f_equal fst Et) in Hctr; pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hc; rewrite (f_equal fst Ef) in Hc; cbn [fst] in Hc; exact (@Nat.le_trans (fst (lower_expr width n' e)) nt nf Hctr Hc)]]]]]].
    + destruct (IHfb width nt (gname ++ "f") g conns reg0 rhs) as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]].
      * unfold lower_groups. rewrite Ef. cbn [fst snd]. exact Hin.
      * exact F.
      * exists n', e. split; [exact Heq | split; [intros v Hv; apply (action_names_if_f c tb fb v (Hmem v Hv)) | split; [intros v Hv; apply (action_vars_if_f c tb fb v (Hmemv v Hv)) | split; [intros v Hv; apply (read_names_if_f c tb fb v (Hmemvr v Hv)) | split; [intros r Hr; apply (action_regs_if_f c tb fb r (Hmemr r Hr)) | split; [pose proof (lower_expr_counter_ge width n c) as Hnc; rewrite (f_equal fst Ec) in Hnc; cbn [fst] in Hnc; pose proof (lower_action_counter_ge width nc (gname ++ "t") tb) as Hnt; rewrite (f_equal fst Et) in Hnt; cbn [fst] in Hnt; exact (@Nat.le_trans n nt n' (@Nat.le_trans n nc nt Hnc Hnt) Hlb) | cbn [lower_action fst snd]; rewrite Ec, Et, Ef; cbn [fst snd]; rewrite (f_equal fst Ef) in Hctr; cbn [fst] in Hctr; exact Hctr]]]]]].
  - simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
Qed.

Lemma groups_closed_a1_ext : forall f width regs cells a1 a2 n gname,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a1 n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a1) -> not_binop_name v) ->
  (forall v, In v (action_names a1) -> not_unop_name v) ->
  (forall v, In v (action_names a2) -> not_binop_name v) ->
  (forall v, In v (action_names a2) -> not_unop_name v) ->
  0 < width ->
  (forall v, In v (action_names a2) -> dot_free v = true) ->
  (forall v, In v (action_names a2) -> v <> "") ->
  (forall v lhs e, In v (read_names a1) -> In (KAssign lhs e) (sub_actions a2) -> lhs <> v) ->
  (forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) ->
  (forall v, In v (action_names a1) -> v <> "") ->
  forall groups,
    (forall rhs, (exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a1)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a1)) /\ (forall v, In v (expr_vars e) -> In v (read_names a1)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a1)) /\ n <= n' /\ fst (lower_expr width n' e) <= fst (lower_action width n gname a1)) -> a1_rhs_port a1 (fst (lower_action width n gname a1)) (rhs_port rhs)) ->
    (forall g conns reg rhs, In (calyx_Group g conns) groups -> find_in conns = Some (reg, rhs) -> exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a1)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a1)) /\ (forall v, In v (expr_vars e) -> In v (read_names a1)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a1)) /\ n <= n' /\ fst (lower_expr width n' e) <= fst (lower_action width n gname a1)) ->
  groups_closed f width regs cells (lower_wires width n gname a1) groups ->
  groups_closed f width regs cells (lower_wires width (fst (lower_action width n gname a1)) gname a2 ++ lower_wires width n gname a1) groups.
Proof.
  intros f width regs cells a1 a2 n gname Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdot2 Hnn2 Hdisj Hdisjvr Hnn.
  destruct (closed_rhs_a1_ext f width regs cells a1 a2 n gname Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdot2 Hnn2 Hdisj Hdisjvr Hnn) as [Crhs Cport].
  induction groups as [|g rest IH]; intros Prh Hwit H; simpl in *.
  - constructor.
  - destruct g as [n0 conns | a b]; simpl in H.
    + destruct (find_in conns) as [[reg rhs]|] eqn:F; simpl in H.
      * destruct H as [Hr Hg]. split; [apply (Crhs rhs (Prh rhs (Hwit n0 conns reg rhs (or_introl eq_refl) F)) Hr) | apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact Hg]].
      * destruct H as [Hr Hg]. split; [exact Hr | apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact Hg]].
    + apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact H].
Qed.

Lemma groups_closed_a1_prepend : forall f width regs cells a1 a2 n gname,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a1 n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a1) -> not_binop_name v) ->
  (forall v, In v (action_names a1) -> not_unop_name v) ->
  (forall v, In v (action_names a2) -> not_binop_name v) ->
  (forall v, In v (action_names a2) -> not_unop_name v) ->
  0 < width ->
  (forall v, In v (action_names a2) -> dot_free v = true) ->
  (forall v, In v (action_names a2) -> v <> "") ->
  (forall v lhs e, In v (read_names a1) -> In (KAssign lhs e) (sub_actions a2) -> lhs <> v) ->
  (forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) ->
  (forall v, In v (action_names a1) -> v <> "") ->
  forall groups,
    (forall rhs, (exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a1)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a1)) /\ (forall v, In v (expr_vars e) -> In v (read_names a1)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a1)) /\ n <= n' /\ fst (lower_expr width n' e) <= fst (lower_action width n gname a1)) -> a1_rhs_port a1 (fst (lower_action width n gname a1)) (rhs_port rhs)) ->
    (forall g conns reg rhs, In (calyx_Group g conns) groups -> find_in conns = Some (reg, rhs) -> exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a1)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a1)) /\ (forall v, In v (expr_vars e) -> In v (read_names a1)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a1)) /\ n <= n' /\ fst (lower_expr width n' e) <= fst (lower_action width n gname a1)) ->
  groups_closed f width regs cells (lower_wires width n gname a1) groups ->
  groups_closed f width regs cells (lower_wires width n gname a1 ++ lower_wires width (fst (lower_action width n gname a1)) gname a2) groups.
Proof.
  intros f width regs cells a1 a2 n gname Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdot2 Hnn2 Hdisj Hdisjvr Hnn.
  destruct (closed_rhs_a1_prepend f width regs cells a1 a2 n gname Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdot2 Hnn2 Hdisj Hdisjvr Hnn) as [Crhs Cport].
  induction groups as [|g rest IH]; intros Prh Hwit H; simpl in *.
  - constructor.
  - destruct g as [n0 conns | a b]; simpl in H.
    + destruct (find_in conns) as [[reg rhs]|] eqn:F; simpl in H.
      * destruct H as [Hr Hg]. split; [apply (Crhs rhs (Prh rhs (Hwit n0 conns reg rhs (or_introl eq_refl) F)) Hr) | apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact Hg]].
      * destruct H as [Hr Hg]. split; [exact Hr | apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact Hg]].
    + apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact H].
Qed.

Lemma lower_rhs_at_a1_rhs_port : forall width n N a e,
  (forall v, In v (expr_names e) -> not_binop_name v) ->
  (forall v, In v (expr_names e) -> not_unop_name v) ->
  (forall v, In v (expr_vars e) -> In v (action_vars a)) ->
  (forall v, In v (expr_vars e) -> In v (read_names a)) ->
  (forall r, In r (expr_regs e) -> In r (action_regs a)) ->
  fst (lower_expr width n e) <= N ->
  a1_rhs_port a N (rhs_port (lower_rhs_at width n e)).
Proof.
  intros width n N a e Hnb Hnu Hmemv Hmemvr Hmemr Hle. apply (lower_rhs_Prh width n N a e Hnb Hnu Hmemv Hmemvr Hmemr Hle).
Qed.


Lemma lower_rhs_at_a1_rhs_port' : forall width N a rhs,
  (forall n' e, rhs = lower_rhs_at width n' e -> forall v, In v (expr_names e) -> not_binop_name v) ->
  (forall n' e, rhs = lower_rhs_at width n' e -> forall v, In v (expr_names e) -> not_unop_name v) ->
  (forall n' e, rhs = lower_rhs_at width n' e -> forall v, In v (expr_vars e) -> In v (action_vars a)) ->
  (forall n' e, rhs = lower_rhs_at width n' e -> forall v, In v (expr_vars e) -> In v (read_names a)) ->
  (forall n' e, rhs = lower_rhs_at width n' e -> forall r, In r (expr_regs e) -> In r (action_regs a)) ->
  (forall n' e, rhs = lower_rhs_at width n' e -> fst (lower_expr width n' e) <= N) ->
  (exists n' e, rhs = lower_rhs_at width n' e) -> a1_rhs_port a N (rhs_port rhs).
Proof.
  intros width N a rhs Hnb Hnu Hmemv Hmemvr Hmemr Hle [n' [e Heq]]. subst rhs. apply (lower_rhs_at_a1_rhs_port width n' N a e (Hnb n' e eq_refl) (Hnu n' e eq_refl) (Hmemv n' e eq_refl) (Hmemvr n' e eq_refl) (Hmemr n' e eq_refl) (Hle n' e eq_refl)).
Qed.

Lemma sub_actions_in_seq_l : forall a1 a2 a', In a' (sub_actions a1) -> In a' (sub_actions (KSeq a1 a2)).
Proof. intros. unfold sub_actions. apply in_cons. apply in_or_app. left. exact H. Qed.
Lemma sub_actions_in_seq_r : forall a1 a2 a', In a' (sub_actions a2) -> In a' (sub_actions (KSeq a1 a2)).
Proof. intros. unfold sub_actions. apply in_cons. apply in_or_app. right. exact H. Qed.
Lemma in_sub_actions_self : forall a, In a (sub_actions a).
Proof. destruct a; unfold sub_actions; simpl; left; reflexivity. Qed.
Lemma in_sub_actions_seq_r : forall a1 a2, In a2 (sub_actions (KSeq a1 a2)).
Proof. intros. unfold sub_actions. apply in_cons. apply in_or_app. right. apply in_sub_actions_self. Qed.
Lemma in_sub_actions_seq_l : forall a1 a2, In a1 (sub_actions (KSeq a1 a2)).
Proof. intros. unfold sub_actions. apply in_cons. apply in_or_app. left. apply in_sub_actions_self. Qed.
Lemma sub_actions_in_if_l : forall c tb fb a', In a' (sub_actions tb) -> In a' (sub_actions (KIf c tb fb)).
Proof. intros. unfold sub_actions. apply in_cons. apply in_or_app. left. exact H. Qed.
Lemma sub_actions_in_if_r : forall c tb fb a', In a' (sub_actions fb) -> In a' (sub_actions (KIf c tb fb)).
Proof. intros. unfold sub_actions. apply in_cons. apply in_or_app. right. exact H. Qed.
Lemma in_sub_actions_if_l : forall c tb fb, In tb (sub_actions (KIf c tb fb)).
Proof. intros. unfold sub_actions. apply in_cons. apply in_or_app. left. apply in_sub_actions_self. Qed.
Lemma in_sub_actions_if_r : forall c tb fb, In fb (sub_actions (KIf c tb fb)).
Proof. intros. unfold sub_actions. apply in_cons. apply in_or_app. right. apply in_sub_actions_self. Qed.


Lemma lower_conns_dot_left_fresh_ge : forall op m width base e,
  fst (lower_expr width base e) <= m ->
  wire_lookup ((binop_name op ++ nat_suffix m) ++ ".left") (lower_conns_at width base e) = None.
Proof.
  intros op m width base e. revert op m width base.
  induction e as [v | vv | r | op0 l IHl r IHr | op0 e IHe | what]; intros op m width base Hge; unfold lower_conns_at; cbn [lower_expr fst snd].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - destruct (lower_expr width (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er. cbn [fst snd].
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".left")), (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".left")).
    pose proof (lower_expr_counter_ge width (S base) l) as Hcg1. rewrite El in Hcg1. cbn [fst] in Hcg1.
    pose proof (lower_expr_counter_ge width n1 r) as Hcg2. rewrite Er in Hcg2. cbn [fst] in Hcg2.
    cbn [lower_expr] in Hge. rewrite El, Er in Hge. cbn [fst] in Hge.
    assert (Hge_l : fst (lower_expr width (S base) l) <= m) by (rewrite El; cbn [fst]; lia).
    assert (Hge_r : fst (lower_expr width n1 r) <= m) by (rewrite Er; cbn [fst]; lia).
    specialize (IHl op m width (S base) Hge_l). unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
    specialize (IHr op m width n1 Hge_r). unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
    rewrite IHl. simpl. rewrite IHr. simpl.
    rewrite (String_eqb_neq ((binop_name op0 ++ nat_suffix base) ++ ".left") ((binop_name op ++ nat_suffix m) ++ ".left"))
      by (intro H; apply (append_left_neq (binop_name op ++ nat_suffix m) (binop_name op0 ++ nat_suffix base)); [apply (binop_name_neq op op0 m base); lia | symmetry; exact H]).
    rewrite (String_eqb_neq ((binop_name op0 ++ nat_suffix base) ++ ".right") ((binop_name op ++ nat_suffix m) ++ ".left"))
      by (intro H; apply (dot_left_neq_dot_right (binop_name op ++ nat_suffix m) (binop_name op0 ++ nat_suffix base)); symmetry; exact H).
    reflexivity.
  - destruct (lower_expr width (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee. cbn [fst snd].
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".left")).
    cbn [lower_expr] in Hge. rewrite Ee in Hge. cbn [fst] in Hge.
    assert (Hge_e : fst (lower_expr width (S base) e) <= m) by (rewrite Ee; cbn [fst]; exact Hge).
    specialize (IHe op m width (S base) Hge_e). unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    rewrite IHe. cbn [wire_lookup].
    rewrite (String_eqb_neq (("inv" ++ nat_suffix base) ++ ".in") ((binop_name op ++ nat_suffix m) ++ ".left"))
      by (intro H; apply (dot_left_neq_dot_in (binop_name op ++ nat_suffix m) ("inv" ++ nat_suffix base)); symmetry; exact H).
    reflexivity.
  - reflexivity.
Qed.

Lemma lower_conns_dot_right_fresh_ge : forall op m width base e,
  fst (lower_expr width base e) <= m ->
  wire_lookup ((binop_name op ++ nat_suffix m) ++ ".right") (lower_conns_at width base e) = None.
Proof.
  intros op m width base e. revert op m width base.
  induction e as [v | vv | r | op0 l IHl r IHr | op0 e IHe | what]; intros op m width base Hge; unfold lower_conns_at; cbn [lower_expr fst snd].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - destruct (lower_expr width (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er. cbn [fst snd].
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".right")), (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".right")).
    pose proof (lower_expr_counter_ge width (S base) l) as Hcg1. rewrite El in Hcg1. cbn [fst] in Hcg1.
    pose proof (lower_expr_counter_ge width n1 r) as Hcg2. rewrite Er in Hcg2. cbn [fst] in Hcg2.
    cbn [lower_expr] in Hge. rewrite El, Er in Hge. cbn [fst] in Hge.
    assert (Hge_l : fst (lower_expr width (S base) l) <= m) by (rewrite El; cbn [fst]; lia).
    assert (Hge_r : fst (lower_expr width n1 r) <= m) by (rewrite Er; cbn [fst]; lia).
    specialize (IHl op m width (S base) Hge_l). unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
    specialize (IHr op m width n1 Hge_r). unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
    rewrite IHl. simpl. rewrite IHr. simpl.
    rewrite (String_eqb_neq ((binop_name op0 ++ nat_suffix base) ++ ".left") ((binop_name op ++ nat_suffix m) ++ ".right"))
      by (intro H; apply (dot_right_neq_dot_left (binop_name op ++ nat_suffix m) (binop_name op0 ++ nat_suffix base)); symmetry; exact H).
    rewrite (String_eqb_neq ((binop_name op0 ++ nat_suffix base) ++ ".right") ((binop_name op ++ nat_suffix m) ++ ".right"))
      by (intro H; apply (append_right_neq (binop_name op ++ nat_suffix m) (binop_name op0 ++ nat_suffix base)); [apply (binop_name_neq op op0 m base); lia | symmetry; exact H]).
    reflexivity.
  - destruct (lower_expr width (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee. cbn [fst snd].
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".right")).
    cbn [lower_expr] in Hge. rewrite Ee in Hge. cbn [fst] in Hge.
    assert (Hge_e : fst (lower_expr width (S base) e) <= m) by (rewrite Ee; cbn [fst]; exact Hge).
    specialize (IHe op m width (S base) Hge_e). unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    rewrite IHe. cbn [wire_lookup].
    rewrite (String_eqb_neq (("inv" ++ nat_suffix base) ++ ".in") ((binop_name op ++ nat_suffix m) ++ ".right"))
      by (intro H; apply (dot_right_neq_dot_in (binop_name op ++ nat_suffix m) ("inv" ++ nat_suffix base)); symmetry; exact H).
    reflexivity.
  - reflexivity.
Qed.

Lemma lower_conns_inv_in_fresh_ge : forall m width base e,
  fst (lower_expr width base e) <= m ->
  wire_lookup (("inv" ++ nat_suffix m) ++ ".in") (lower_conns_at width base e) = None.
Proof.
  intros m width base e. revert m width base.
  induction e as [v | vv | r | op0 l IHl r IHr | op0 e IHe | what]; intros m width base Hge; unfold lower_conns_at; cbn [lower_expr fst snd].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - destruct (lower_expr width (S base) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er. cbn [fst snd].
    rewrite (wire_lookup_app (("inv" ++ nat_suffix m) ++ ".in")), (wire_lookup_app (("inv" ++ nat_suffix m) ++ ".in")).
    pose proof (lower_expr_counter_ge width (S base) l) as Hcg1. rewrite El in Hcg1. cbn [fst] in Hcg1.
    pose proof (lower_expr_counter_ge width n1 r) as Hcg2. rewrite Er in Hcg2. cbn [fst] in Hcg2.
    cbn [lower_expr] in Hge. rewrite El, Er in Hge. cbn [fst] in Hge.
    assert (Hge_l : fst (lower_expr width (S base) l) <= m) by (rewrite El; cbn [fst]; lia).
    assert (Hge_r : fst (lower_expr width n1 r) <= m) by (rewrite Er; cbn [fst]; lia).
    specialize (IHl m width (S base) Hge_l). unfold lower_conns_at in IHl. rewrite El in IHl. cbn [fst snd] in IHl.
    specialize (IHr m width n1 Hge_r). unfold lower_conns_at in IHr. rewrite Er in IHr. cbn [fst snd] in IHr.
    setoid_rewrite IHl. simpl. setoid_rewrite IHr. simpl.
    setoid_rewrite (String_eqb_neq ((binop_name op0 ++ nat_suffix base) ++ ".left") (("inv" ++ nat_suffix m) ++ ".in") ltac:(intro H; symmetry in H; exact (dot_in_neq_dot_left ("inv" ++ nat_suffix m) (binop_name op0 ++ nat_suffix base) H))).
    setoid_rewrite (String_eqb_neq ((binop_name op0 ++ nat_suffix base) ++ ".right") (("inv" ++ nat_suffix m) ++ ".in") ltac:(intro H; symmetry in H; exact (dot_in_neq_dot_right ("inv" ++ nat_suffix m) (binop_name op0 ++ nat_suffix base) H))).
    reflexivity.
  - destruct (lower_expr width (S base) e) as [n1 [[cs rhs] ccs]] eqn:Ee. cbn [fst snd].
    rewrite (wire_lookup_app (("inv" ++ nat_suffix m) ++ ".in")).
    cbn [lower_expr] in Hge. rewrite Ee in Hge. cbn [fst] in Hge.
    pose proof (lower_expr_counter_ge width (S base) e) as Hcg. rewrite Ee in Hcg. cbn [fst] in Hcg.
    assert (Hge_e : fst (lower_expr width (S base) e) <= m) by (rewrite Ee; cbn [fst]; exact Hge).
    specialize (IHe m width (S base) Hge_e). unfold lower_conns_at in IHe. rewrite Ee in IHe. cbn [fst snd] in IHe.
    rewrite IHe. cbn [wire_lookup].
    setoid_rewrite (String_eqb_neq (("inv" ++ nat_suffix base) ++ ".in") (("inv" ++ nat_suffix m) ++ ".in") ltac:(intro H; apply (append_inj_l ("inv" ++ nat_suffix base) ("inv" ++ nat_suffix m) ".in") in H; apply (append_inj_r "inv" (nat_suffix base) (nat_suffix m)) in H; apply (nat_suffix_inj base m) in H; lia)).
    reflexivity.
  - reflexivity.
Qed.

Lemma lower_wires2_op_fresh_left : forall op m width n gname a,
  fst (lower_action width n gname a) <= m ->
  wire_lookup ((binop_name op ++ nat_suffix m) ++ ".left") (lower_wires2 width n gname a) = None.
Proof.
  intros op m width n gname a. revert op m width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros op m width n gname Hge; unfold lower_wires2; cbn [lower_action fst snd].
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hcs : cs = lower_conns_at width n e) by (unfold lower_conns_at; rewrite Ee; cbn [fst snd]; reflexivity).
    rewrite Hcs.
    apply (lower_conns_dot_left_fresh_ge op m width n e). rewrite Ee. cbn [fst]. cbn [lower_action] in Hge. rewrite Ee in Hge. cbn [fst] in Hge. exact Hge.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hcs : cs = lower_conns_at width n e) by (unfold lower_conns_at; rewrite Ee; cbn [fst snd]; reflexivity).
    rewrite Hcs.
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".left") (lower_conns_at width n e) (cons (calyx_Conn (lhs ++ ".in") rhs) nil)).
    rewrite (lower_conns_dot_left_fresh_ge op m width n e ltac:(cbn [lower_action] in Hge; rewrite Ee in Hge; cbn [fst] in Hge; rewrite Ee; cbn [fst]; exact Hge)). simpl.
    rewrite (String_eqb_neq (lhs ++ ".in") ((binop_name op ++ nat_suffix m) ++ ".left")) by (intro H; apply (dot_left_neq_dot_in (binop_name op ++ nat_suffix m) lhs); symmetry; exact H).
    reflexivity.
  - destruct (lower_action width n (gname++"a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname++"b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd].
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".left") w2 w1).
    cbn [lower_action] in Hge. rewrite Ea1, Ea2 in Hge. cbn [fst] in Hge.
    pose proof (lower_action_counter_ge width n1 (gname++"b") a2) as Hcg2. rewrite Ea2 in Hcg2. cbn [fst] in Hcg2.
    assert (Hge2 : fst (lower_action width n1 (gname++"b") a2) <= m) by (rewrite Ea2; cbn [fst]; exact Hge).
    assert (Hge1 : fst (lower_action width n (gname++"a") a1) <= m) by (rewrite Ea1; cbn [fst]; lia).
    specialize (IHa2 op m width n1 (gname++"b") Hge2). unfold lower_wires2 in IHa2. rewrite Ea2 in IHa2. cbn [fst snd] in IHa2.
    specialize (IHa1 op m width n (gname++"a") Hge1). unfold lower_wires2 in IHa1. rewrite Ea1 in IHa1. cbn [fst snd] in IHa1.
    setoid_rewrite IHa2. simpl. setoid_rewrite IHa1. reflexivity.
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname++"t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname++"f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    assert (Hgc : gcond = lower_conns_at width n c) by (unfold lower_conns_at; rewrite Ec; cbn [fst snd]; reflexivity).
    rewrite Hgc.
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".left") (lower_conns_at width n c) (w1 ++ w2)).
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".left") w1 w2).
    cbn [lower_action] in Hge. rewrite Ec, Et, Ef in Hge. cbn [fst] in Hge.
    pose proof (lower_expr_counter_ge width n c) as Hcgc. rewrite Ec in Hcgc. cbn [fst] in Hcgc.
    pose proof (lower_action_counter_ge width nc (gname++"t") tb) as Hcgt. rewrite Et in Hcgt. cbn [fst] in Hcgt.
    pose proof (lower_action_counter_ge width nt (gname++"f") fb) as Hcgf. rewrite Ef in Hcgf. cbn [fst] in Hcgf.
    assert (Hgec : fst (lower_expr width n c) <= m) by (rewrite Ec; cbn [fst]; lia).
    assert (Hget : fst (lower_action width nc (gname++"t") tb) <= m) by (rewrite Et; cbn [fst]; lia).
    assert (Hgef : fst (lower_action width nt (gname++"f") fb) <= m) by (rewrite Ef; cbn [fst]; exact Hge).
    specialize (IHtb op m width nc (gname++"t") Hget). unfold lower_wires2 in IHtb. rewrite Et in IHtb. cbn [fst snd] in IHtb.
    specialize (IHfb op m width nt (gname++"f") Hgef). unfold lower_wires2 in IHfb. rewrite Ef in IHfb. cbn [fst snd] in IHfb.
    rewrite (lower_conns_dot_left_fresh_ge op m width n c Hgec). simpl. rewrite IHtb. simpl. rewrite IHfb. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma lower_wires2_op_fresh_right : forall op m width n gname a,
  fst (lower_action width n gname a) <= m ->
  wire_lookup ((binop_name op ++ nat_suffix m) ++ ".right") (lower_wires2 width n gname a) = None.
Proof.
  intros op m width n gname a. revert op m width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros op m width n gname Hge; unfold lower_wires2; cbn [lower_action fst snd].
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hcs : cs = lower_conns_at width n e) by (unfold lower_conns_at; rewrite Ee; cbn [fst snd]; reflexivity).
    rewrite Hcs.
    apply (lower_conns_dot_right_fresh_ge op m width n e). rewrite Ee. cbn [fst]. cbn [lower_action] in Hge. rewrite Ee in Hge. cbn [fst] in Hge. exact Hge.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hcs : cs = lower_conns_at width n e) by (unfold lower_conns_at; rewrite Ee; cbn [fst snd]; reflexivity).
    rewrite Hcs.
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".right") (lower_conns_at width n e) (cons (calyx_Conn (lhs ++ ".in") rhs) nil)).
    rewrite (lower_conns_dot_right_fresh_ge op m width n e ltac:(cbn [lower_action] in Hge; rewrite Ee in Hge; cbn [fst] in Hge; rewrite Ee; cbn [fst]; exact Hge)). simpl.
    rewrite (String_eqb_neq (lhs ++ ".in") ((binop_name op ++ nat_suffix m) ++ ".right")) by (intro H; apply (dot_right_neq_dot_in (binop_name op ++ nat_suffix m) lhs); symmetry; exact H).
    reflexivity.
  - destruct (lower_action width n (gname++"a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname++"b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd].
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".right") w2 w1).
    cbn [lower_action] in Hge. rewrite Ea1, Ea2 in Hge. cbn [fst] in Hge.
    pose proof (lower_action_counter_ge width n1 (gname++"b") a2) as Hcg2. rewrite Ea2 in Hcg2. cbn [fst] in Hcg2.
    assert (Hge2 : fst (lower_action width n1 (gname++"b") a2) <= m) by (rewrite Ea2; cbn [fst]; exact Hge).
    assert (Hge1 : fst (lower_action width n (gname++"a") a1) <= m) by (rewrite Ea1; cbn [fst]; lia).
    specialize (IHa2 op m width n1 (gname++"b") Hge2). unfold lower_wires2 in IHa2. rewrite Ea2 in IHa2. cbn [fst snd] in IHa2.
    specialize (IHa1 op m width n (gname++"a") Hge1). unfold lower_wires2 in IHa1. rewrite Ea1 in IHa1. cbn [fst snd] in IHa1.
    setoid_rewrite IHa2. simpl. setoid_rewrite IHa1. reflexivity.
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname++"t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname++"f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    assert (Hgc : gcond = lower_conns_at width n c) by (unfold lower_conns_at; rewrite Ec; cbn [fst snd]; reflexivity).
    rewrite Hgc.
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".right") (lower_conns_at width n c) (w1 ++ w2)).
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".right") w1 w2).
    cbn [lower_action] in Hge. rewrite Ec, Et, Ef in Hge. cbn [fst] in Hge.
    pose proof (lower_expr_counter_ge width n c) as Hcgc. rewrite Ec in Hcgc. cbn [fst] in Hcgc.
    pose proof (lower_action_counter_ge width nc (gname++"t") tb) as Hcgt. rewrite Et in Hcgt. cbn [fst] in Hcgt.
    pose proof (lower_action_counter_ge width nt (gname++"f") fb) as Hcgf. rewrite Ef in Hcgf. cbn [fst] in Hcgf.
    assert (Hgec : fst (lower_expr width n c) <= m) by (rewrite Ec; cbn [fst]; lia).
    assert (Hget : fst (lower_action width nc (gname++"t") tb) <= m) by (rewrite Et; cbn [fst]; lia).
    assert (Hgef : fst (lower_action width nt (gname++"f") fb) <= m) by (rewrite Ef; cbn [fst]; exact Hge).
    specialize (IHtb op m width nc (gname++"t") Hget). unfold lower_wires2 in IHtb. rewrite Et in IHtb. cbn [fst snd] in IHtb.
    specialize (IHfb op m width nt (gname++"f") Hgef). unfold lower_wires2 in IHfb. rewrite Ef in IHfb. cbn [fst snd] in IHfb.
    rewrite (lower_conns_dot_right_fresh_ge op m width n c Hgec). simpl. rewrite IHtb. simpl. rewrite IHfb. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Lemma lower_wires2_op_fresh_in : forall m width n gname a,
  (forall v, In v (action_names a) -> not_unop_name v) ->
  fst (lower_action width n gname a) <= m ->
  wire_lookup (("inv" ++ nat_suffix m) ++ ".in") (lower_wires2 width n gname a) = None.
Proof.
  intros m width n gname a. revert m width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros m width n gname Hnunop Hge; unfold lower_wires2; cbn [lower_action fst snd].
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hcs : cs = lower_conns_at width n e) by (unfold lower_conns_at; rewrite Ee; cbn [fst snd]; reflexivity).
    rewrite Hcs.
    apply (lower_conns_inv_in_fresh_ge m width n e). rewrite Ee. cbn [fst]. cbn [lower_action] in Hge. rewrite Ee in Hge. cbn [fst] in Hge. exact Hge.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hcs : cs = lower_conns_at width n e) by (unfold lower_conns_at; rewrite Ee; cbn [fst snd]; reflexivity).
    rewrite Hcs.
    rewrite (wire_lookup_app (("inv" ++ nat_suffix m) ++ ".in") (lower_conns_at width n e) (cons (calyx_Conn (lhs ++ ".in") rhs) nil)).
    rewrite (lower_conns_inv_in_fresh_ge m width n e ltac:(cbn [lower_action] in Hge; rewrite Ee in Hge; cbn [fst] in Hge; rewrite Ee; cbn [fst]; exact Hge)). simpl.
    setoid_rewrite (String_eqb_neq (lhs ++ ".in") (("inv" ++ nat_suffix m) ++ ".in") ltac:(intro H; apply (append_inj_l lhs ("inv" ++ nat_suffix m) ".in") in H; exact (Hnunop lhs ltac:(simpl; left; reflexivity) m H))).
    reflexivity.
  - destruct (lower_action width n (gname++"a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname++"b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd].
    rewrite (wire_lookup_app (("inv" ++ nat_suffix m) ++ ".in") w2 w1).
    cbn [lower_action] in Hge. rewrite Ea1, Ea2 in Hge. cbn [fst] in Hge.
    pose proof (lower_action_counter_ge width n1 (gname++"b") a2) as Hcg2. rewrite Ea2 in Hcg2. cbn [fst] in Hcg2.
    assert (Hge2 : fst (lower_action width n1 (gname++"b") a2) <= m) by (rewrite Ea2; cbn [fst]; exact Hge).
    assert (Hge1 : fst (lower_action width n (gname++"a") a1) <= m) by (rewrite Ea1; cbn [fst]; lia).
    specialize (IHa2 m width n1 (gname++"b") (fun v Hv => Hnunop v (action_names_seq_r a1 a2 v Hv)) Hge2). unfold lower_wires2 in IHa2. rewrite Ea2 in IHa2. cbn [fst snd] in IHa2.
    specialize (IHa1 m width n (gname++"a") (fun v Hv => Hnunop v (action_names_seq_l a1 a2 v Hv)) Hge1). unfold lower_wires2 in IHa1. rewrite Ea1 in IHa1. cbn [fst snd] in IHa1.
    setoid_rewrite IHa2. simpl. setoid_rewrite IHa1. reflexivity.
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname++"t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname++"f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    assert (Hgc : gcond = lower_conns_at width n c) by (unfold lower_conns_at; rewrite Ec; cbn [fst snd]; reflexivity).
    rewrite Hgc.
    rewrite (wire_lookup_app (("inv" ++ nat_suffix m) ++ ".in") (lower_conns_at width n c) (w1 ++ w2)).
    rewrite (wire_lookup_app (("inv" ++ nat_suffix m) ++ ".in") w1 w2).
    cbn [lower_action] in Hge. rewrite Ec, Et, Ef in Hge. cbn [fst] in Hge.
    pose proof (lower_expr_counter_ge width n c) as Hcgc. rewrite Ec in Hcgc. cbn [fst] in Hcgc.
    pose proof (lower_action_counter_ge width nc (gname++"t") tb) as Hcgt. rewrite Et in Hcgt. cbn [fst] in Hcgt.
    pose proof (lower_action_counter_ge width nt (gname++"f") fb) as Hcgf. rewrite Ef in Hcgf. cbn [fst] in Hcgf.
    assert (Hgec : fst (lower_expr width n c) <= m) by (rewrite Ec; cbn [fst]; lia).
    assert (Hget : fst (lower_action width nc (gname++"t") tb) <= m) by (rewrite Et; cbn [fst]; lia).
    assert (Hgef : fst (lower_action width nt (gname++"f") fb) <= m) by (rewrite Ef; cbn [fst]; exact Hge).
    specialize (IHtb m width nc (gname++"t") (fun v Hv => Hnunop v (action_names_if_t c tb fb v Hv)) Hget). unfold lower_wires2 in IHtb. rewrite Et in IHtb. cbn [fst snd] in IHtb.
    specialize (IHfb m width nt (gname++"f") (fun v Hv => Hnunop v (action_names_if_f c tb fb v Hv)) Hgef). unfold lower_wires2 in IHfb. rewrite Ef in IHfb. cbn [fst snd] in IHfb.
    setoid_rewrite (lower_conns_inv_in_fresh_ge m width n c Hgec). simpl. setoid_rewrite IHtb. simpl. setoid_rewrite IHfb. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.


Lemma a2_ports_fresh_in_a1 : forall width n gname a a' n2 p,
  fst (lower_action width n gname a) <= n2 ->
  a1_rhs_port a' n2 p ->
  ~ a1_lower_port (fst (lower_action width n gname a)) p ->
  wire_lookup p (lower_wires2 width n gname a) = None.
Proof.
  intros width n gname a a' n2 p Hge Hp Hnot.
  destruct Hp as [Hp0 | Hrest].
  - subst p. apply (lower_wires2_empty_fresh width n gname a).
  - destruct Hrest as [Hpl | Hrest2].
    + destruct Hpl as [c [Hps [Hb | Hi]]].
      * subst p. destruct Hb as [op [m [Hm Hc]]]. subst c. apply (lower_wires2_out_fresh (binop_name op ++ nat_suffix m) width n gname a).
      * subst p. destruct Hi as [m [Hm Hc]]. subst c. apply (lower_wires2_out_fresh ("inv" ++ nat_suffix m) width n gname a).
    + destruct Hrest2 as [Hvar | Hreg].
      * destruct Hvar as [v [Hport [Hv [Hrn [Hnb Hnu]]]]]. subst p. apply (lower_wires2_out_fresh v width n gname a).
      * destruct Hreg as [r [Hport Hrm]]. subst p. apply (lower_wires2_out_fresh r width n gname a).
Qed.

Lemma a2_rhs_port_not_lower : forall width n1 n'' e,
  n1 <= n'' ->
  (forall v, In v (expr_names e) -> not_binop_name v) ->
  (forall v, In v (expr_names e) -> not_unop_name v) ->
  ~ a1_lower_port n1 (rhs_port (lower_rhs_at width n'' e)).
Proof.
  intros width n1 n'' e Hle Hnb Hnu Hlower. unfold lower_rhs_at in Hlower.
  destruct e as [v | vv | r | op l rr | op e | what].
  - cbn [lower_expr fst snd rhs_port] in Hlower. unfold a1_lower_port in Hlower. destruct Hlower as [c [Hps _]]. destruct c; simpl in Hps; discriminate.
  - cbn [lower_expr fst snd rhs_port] in Hlower. unfold a1_lower_port in Hlower. destruct Hlower as [c [Hps Hcell]]. apply (append_inj_l vv c ".out") in Hps. subst c. destruct Hcell as [Hb | Hi].
    * destruct Hb as [op [m [Hm Hc]]]. exact (Hnb vv (or_introl eq_refl) op m Hc).
    * destruct Hi as [m [Hm Hc]]. exact (Hnu vv (or_introl eq_refl) m Hc).
  - cbn [lower_expr fst snd rhs_port] in Hlower. unfold a1_lower_port in Hlower. destruct Hlower as [c [Hps Hcell]]. apply (append_inj_l r c ".out") in Hps. subst c. destruct Hcell as [Hb | Hi].
    * destruct Hb as [op [m [Hm Hc]]]. exact (Hnb r (or_introl eq_refl) op m Hc).
    * destruct Hi as [m [Hm Hc]]. exact (Hnu r (or_introl eq_refl) m Hc).
  - destruct (lower_expr width (S n'') l) as [nl [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width nl rr) as [nr [[cr rrr] ccr]] eqn:Er.
    cbn [lower_expr fst snd rhs_port] in Hlower. rewrite El, Er in Hlower. cbn [fst snd rhs_port] in Hlower.
    unfold a1_lower_port in Hlower. destruct Hlower as [c [Hps Hcell]]. apply (append_inj_l (binop_name op ++ nat_suffix n'') c ".out") in Hps. subst c. destruct Hcell as [Hb | Hi].
    * destruct Hb as [op' [m [Hm Hc]]]. apply (binop_name_suffix_inj op op' n'' m) in Hc. lia.
    * destruct Hi as [m [Hm Hc]]. exact (binop_unop_neq op n'' m Hc).
  - destruct (lower_expr width (S n'') e) as [ne [[cs rhs] ccs]] eqn:Ee.
    cbn [lower_expr fst snd rhs_port] in Hlower. rewrite Ee in Hlower. cbn [fst snd rhs_port] in Hlower.
    unfold a1_lower_port in Hlower. destruct Hlower as [c [Hps Hcell]]. apply (append_inj_l ("inv" ++ nat_suffix n'') c ".out") in Hps. subst c. destruct Hcell as [Hb | Hi].
    * destruct Hb as [op' [m [Hm Hc]]]. exfalso. apply (binop_unop_neq op' m n''). symmetry. exact Hc.
    * destruct Hi as [m [Hm Hc]]. apply (append_inj "inv" (nat_suffix n'') (nat_suffix m)) in Hc. apply (nat_suffix_inj n'' m) in Hc. lia.
  - unfold a1_lower_port in Hlower. destruct Hlower as [c [Hps _]]. destruct c; simpl in Hps; discriminate.
Qed.



Definition a2_conn_port (lo hi : nat) (port : string) : Prop :=
  (exists op m, lo <= m /\ m < hi /\ port = (binop_name op ++ nat_suffix m) ++ ".left") \/
  (exists op m, lo <= m /\ m < hi /\ port = (binop_name op ++ nat_suffix m) ++ ".right") \/
  (exists m, lo <= m /\ m < hi /\ port = ("inv" ++ nat_suffix m) ++ ".in") \/
  (exists lhs, port = lhs ++ ".in" /\ not_unop_name lhs).

Definition a2_conn_port_arith (lo hi : nat) (port : string) : Prop :=
  (exists op m, lo <= m /\ m < hi /\ port = (binop_name op ++ nat_suffix m) ++ ".left") \/
  (exists op m, lo <= m /\ m < hi /\ port = (binop_name op ++ nat_suffix m) ++ ".right").

Lemma a2_conn_port_arith_conn : forall lo hi port, a2_conn_port_arith lo hi port -> a2_conn_port lo hi port.
Proof.
  intros lo hi port [Hl | Hr]; [left; exact Hl | right; left; exact Hr].
Qed.

Lemma a1_rhs_port_conn_a2 : forall a n N port,
  (forall v, In v (action_names a) -> not_unop_name v) ->
  a1_rhs_port a N port -> ~ a1_lower_port n port ->
  a2_conn_port n N (strip_out port ++ ".in").
Proof.
  intros a n N port Hnu Hp Hnl. destruct Hp as [He | [Hl | [Hvar | Hreg]]].
  - subst port. simpl. unfold a2_conn_port. right. right. right. exists "". split; [reflexivity | intros k H; apply (f_equal String.length) in H; simpl in H; lia].
  - destruct Hl as [c [Hps Hcell]]. subst port. rewrite (strip_out_app c). destruct Hcell as [Hb | Hi].
    + destruct Hb as [op [m [Hm Hc]]]. subst c. unfold a2_conn_port. right. right. right. exists (binop_name op ++ nat_suffix m). split; [reflexivity | intros k H; exact (binop_unop_neq op m k H)].
    + destruct Hi as [m [Hm Hc]]. subst c. unfold a2_conn_port. right. right. left. exists m. split; [apply (Nat.nlt_ge m n); intro Hm_lt; apply Hnl; unfold a1_lower_port; exists ("inv" ++ nat_suffix m); split; [reflexivity | right; exists m; split; [exact Hm_lt | reflexivity]] | split; [exact Hm | reflexivity]].
  - destruct Hvar as [v [Hport [Hv [Hrn [Hnb Hnu']]]]]. subst port. rewrite (strip_out_app v). unfold a2_conn_port. right. right. right. exists v. split; [reflexivity | exact Hnu'].
  - destruct Hreg as [r [Hport Hrm]]. subst port. rewrite (strip_out_app r). unfold a2_conn_port. right. right. right. exists r. split; [reflexivity | exact (Hnu r (action_regs_in_action_names a r Hrm))].
Qed.

Definition a2_conn_port_binop (lo hi : nat) (port : string) : Prop :=
  exists op m, lo <= m /\ m < hi /\ (port = ((binop_name op ++ nat_suffix m) ++ ".") ++ ".in" \/ port = ((binop_name op ++ nat_suffix m) ++ ".r") ++ ".in").

Definition a2_conn_port_rd (a2 : k_action) (lo hi : nat) (port : string) : Prop :=
  a2_conn_port_arith lo hi port \/
  (exists m, lo <= m /\ m < hi /\ port = ("inv" ++ nat_suffix m) ++ ".in") \/
  a2_conn_port_binop lo hi port \/
  (exists lhs, port = lhs ++ ".in" /\ In lhs (read_names a2) /\ not_unop_name lhs) \/
  (exists op m, lo <= m /\ m < hi /\ port = (binop_name op ++ nat_suffix m) ++ ".in") \/
  port = ".in".

Lemma a2_conn_port_arith_rd : forall a2 lo hi port, a2_conn_port_arith lo hi port -> a2_conn_port_rd a2 lo hi port.
Proof. intros. left. exact H. Qed.

Lemma a2_conn_port_binop_rd : forall a2 lo hi port, a2_conn_port_binop lo hi port -> a2_conn_port_rd a2 lo hi port.
Proof. intros. right. right. left. exact H. Qed.

Lemma a2_conn_port_binop_lower_wires_none : forall width n gname a,
  0 < width ->
  (forall v, In v (action_names a) -> dot_free v = true) ->
  forall lo hi port, a2_conn_port_binop lo hi port -> wire_lookup port (lower_wires2 width n gname a) = None.
Proof.
  intros width n gname a Hgt Hdot lo hi port Hp.
  destruct Hp as [op [m [Hle [Hlt [Hp | Hp]]]]]; subst port.
  - apply (lower_wires_binop_dot_in_none width n gname a Hgt Hdot op m).
  - apply (lower_wires_binop_dot_r_in_none width n gname a Hgt Hdot op m).
Qed.

Lemma a1_rhs_port_conn_a2_rd : forall a n N port,
  (forall v, In v (action_names a) -> not_unop_name v) ->
  a1_rhs_port a N port -> ~ a1_lower_port n port ->
  a2_conn_port_rd a n N (strip_out port ++ ".in").
Proof.
  intros a n N port Hnu Hp Hnl. destruct Hp as [He | [Hl | [Hvar | Hreg]]].
  - subst port. cbn [strip_out]. unfold a2_conn_port_rd. right. right. right. right. right. reflexivity.
  - destruct Hl as [c [Hps Hcell]]. subst port. rewrite (strip_out_app c). destruct Hcell as [Hb | Hi].
    + destruct Hb as [op [m [Hm Hc]]]. subst c. unfold a2_conn_port_rd. right. right. right. right. left. exists op, m. split; [apply (Nat.nlt_ge m n); intro Hm_lt; apply Hnl; unfold a1_lower_port; exists (binop_name op ++ nat_suffix m); split; [reflexivity | left; exists op; exists m; split; [exact Hm_lt | reflexivity]] | split; [exact Hm | reflexivity]].
    + destruct Hi as [m [Hm Hc]]. subst c. unfold a2_conn_port_rd. right. left. exists m. split; [apply (Nat.nlt_ge m n); intro Hm_lt; apply Hnl; unfold a1_lower_port; exists ("inv" ++ nat_suffix m); split; [reflexivity | right; exists m; split; [exact Hm_lt | reflexivity]] | split; [exact Hm | reflexivity]].
  - destruct Hvar as [v [Hport [Hv [Hrn [Hnb Hnu']]]]]. subst port. rewrite (strip_out_app v). unfold a2_conn_port_rd. right. right. right. left. exists v. split; [reflexivity | split; [exact Hrn | exact Hnu']].
  - destruct Hreg as [r [Hport Hrm]]. subst port. rewrite (strip_out_app r). unfold a2_conn_port_rd. right. right. right. left. exists r. split; [reflexivity | split; [apply (action_regs_in_read_names a r Hrm) | exact (Hnu r (action_regs_in_action_names a r Hrm))]].
Qed.

Lemma a2_conn_port_fresh : forall width n gname a a' hi,
  0 < width ->
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  (forall v, In v (action_names a) -> dot_free v = true) ->
  (forall v, In v (action_names a) -> v <> "") ->
  (forall v lhs e, In v (read_names a') -> In (KAssign lhs e) (sub_actions a) -> lhs <> v) ->
  forall p, a2_conn_port_rd a' (fst (lower_action width n gname a)) hi p ->
  wire_lookup p (lower_wires2 width n gname a) = None.
Proof.
  intros width n gname a a' hi Hgt Hnb Hnunop Hdot Hnn Hdisj p Hp.
  destruct Hp as [Harith | [Hi | [Hb | [Hrd | [Hbin | Hemp]]]]].
  - destruct Harith as [Hl | Hr]; [destruct Hl as [op [m [Hle [Hm Hp]]]] | destruct Hr as [op [m [Hle [Hm Hp]]]]]; subst p; [apply (lower_wires2_op_fresh_left op m width n gname a Hle) | apply (lower_wires2_op_fresh_right op m width n gname a Hle)].
  - destruct Hi as [m [Hle [Hm Hp]]]. subst p. apply (lower_wires2_op_fresh_in m width n gname a Hnunop Hle).
  - apply (a2_conn_port_binop_lower_wires_none width n gname a Hgt Hdot (fst (lower_action width n gname a)) hi p Hb).
  - destruct Hrd as [lhs [Hw [Hrn Hnu]]]. subst p. apply (wire_lookup_free_var_in_none lhs width n gname a (fun lhs' e' => Hdisj lhs lhs' e' Hrn) Hnu).
  - destruct Hbin as [op [m [Hle [Hm Hp]]]]. subst p. apply (wire_lookup_free_var_in_none (binop_name op ++ nat_suffix m) width n gname a).
    + intros lhs e Hin Heq. subst lhs. pose proof (in_action_names_assign a (binop_name op ++ nat_suffix m) e Hin) as Hn'. apply (Hnb (binop_name op ++ nat_suffix m) Hn' op m). reflexivity.
    + intros m0 H. apply (binop_unop_neq op m m0). exact H.
  - subst p. apply (wire_lookup_free_var_in_none "" width n gname a).
    + intros lhs e Hin Heq. subst lhs. pose proof (in_action_names_assign a "" e Hin) as Hn'. apply (Hnn "" Hn'). reflexivity.
    + intros m H. apply (f_equal String.length) in H. rewrite !length_app in H. simpl in H. lia.
Qed.

Lemma a2_ports_left : forall a N n1 cells port,
  cells_dot_free cells = true ->
  (forall n' p w, In (calyx_Cell n' p w) cells -> (exists op m, n' = binop_name op ++ nat_suffix m) \/ (exists m, n' = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  a1_rhs_port a N port -> ~ a1_lower_port n1 port ->
  (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) ->
  a2_conn_port_arith n1 N (strip_out port ++ ".left") /\ ~ a1_lower_port n1 (strip_out port ++ ".left").
Proof.
  intros a N n1 cells port Hdot Hnames Hunop Hnb Hnu Hp Hnl Harith.
  split.
  - destruct Hp as [Hempty | [Hlp | [Hvar | Hreg]]].
    + subst port. exfalso. destruct Harith as [op Hcp]. unfold strip_out in Hcp. simpl in Hcp. apply (cell_prim_empty_not_binop cells Hnames op). exact Hcp.
    + destruct Hlp as [c [Hps Hcell]]. subst port. destruct Hcell as [Hb | Hi].
      * destruct Hb as [op [m [Hm Hc]]]. subst c. rewrite (strip_out_app (binop_name op ++ nat_suffix m)). unfold a2_conn_port_arith. left. exists op. exists m. split; [apply (Nat.nlt_ge m n1); intro Hm_lt; apply Hnl; unfold a1_lower_port; exists (binop_name op ++ nat_suffix m); split; [reflexivity | left; exists op; exists m; split; [exact Hm_lt | reflexivity]] | split; [exact Hm | reflexivity]].
      * destruct Hi as [m [Hm Hc]]. subst c. exfalso. destruct Harith as [op Hcp]. rewrite (strip_out_app ("inv" ++ nat_suffix m)) in Hcp. exact (Hunop m op Hcp).
    + destruct Hvar as [v [Hport [Hv [Hrn [Hnb' Hnu']]]]]. subst port. rewrite strip_out_out. exfalso. destruct Harith as [op Hcp]. rewrite strip_out_out in Hcp. pose proof (cell_prim_binop_implies_name v cells op Hnames Hnu' Hcp) as [op' [m Hm]]. apply (Hnb' op' m). exact Hm.
    + destruct Hreg as [r [Hport Hrm]]. subst port. rewrite strip_out_out. exfalso. destruct Harith as [op Hcp]. rewrite strip_out_out in Hcp. pose proof (cell_prim_binop_implies_name r cells op Hnames (Hnu r (action_regs_in_action_names a r Hrm)) Hcp) as [op' [m Hm]]. apply (Hnb r (action_regs_in_action_names a r Hrm) op' m). exact Hm.
  - intro Hleft. unfold a1_lower_port in Hleft. destruct Hleft as [c [Hps _]]. exact (dot_left_neq_dot_out (strip_out port) c Hps).
Qed.

Lemma a2_ports_right : forall a N n1 cells port,
  cells_dot_free cells = true ->
  (forall n' p w, In (calyx_Cell n' p w) cells -> (exists op m, n' = binop_name op ++ nat_suffix m) \/ (exists m, n' = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  a1_rhs_port a N port -> ~ a1_lower_port n1 port ->
  (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) ->
  a2_conn_port_arith n1 N (strip_out port ++ ".right") /\ ~ a1_lower_port n1 (strip_out port ++ ".right").
Proof.
  intros a N n1 cells port Hdot Hnames Hunop Hnb Hnu Hp Hnl Harith.
  split.
  - destruct Hp as [Hempty | [Hlp | [Hvar | Hreg]]].
    + subst port. exfalso. destruct Harith as [op Hcp]. unfold strip_out in Hcp. simpl in Hcp. apply (cell_prim_empty_not_binop cells Hnames op). exact Hcp.
    + destruct Hlp as [c [Hps Hcell]]. subst port. destruct Hcell as [Hb | Hi].
      * destruct Hb as [op [m [Hm Hc]]]. subst c. rewrite (strip_out_app (binop_name op ++ nat_suffix m)). unfold a2_conn_port_arith. right. exists op. exists m. split; [apply (Nat.nlt_ge m n1); intro Hm_lt; apply Hnl; unfold a1_lower_port; exists (binop_name op ++ nat_suffix m); split; [reflexivity | left; exists op; exists m; split; [exact Hm_lt | reflexivity]] | split; [exact Hm | reflexivity]].
      * destruct Hi as [m [Hm Hc]]. subst c. exfalso. destruct Harith as [op Hcp]. rewrite (strip_out_app ("inv" ++ nat_suffix m)) in Hcp. exact (Hunop m op Hcp).
    + destruct Hvar as [v [Hport [Hv [Hrn [Hnb' Hnu']]]]]. subst port. rewrite strip_out_out. exfalso. destruct Harith as [op Hcp]. rewrite strip_out_out in Hcp. pose proof (cell_prim_binop_implies_name v cells op Hnames Hnu' Hcp) as [op' [m Hm]]. apply (Hnb' op' m). exact Hm.
    + destruct Hreg as [r [Hport Hrm]]. subst port. rewrite strip_out_out. exfalso. destruct Harith as [op Hcp]. rewrite strip_out_out in Hcp. pose proof (cell_prim_binop_implies_name r cells op Hnames (Hnu r (action_regs_in_action_names a r Hrm)) Hcp) as [op' [m Hm]]. apply (Hnb r (action_regs_in_action_names a r Hrm) op' m). exact Hm.
  - intro Hright. unfold a1_lower_port in Hright. destruct Hright as [c [Hps _]]. exact (dot_right_neq_dot_out (strip_out port) c Hps).
Qed.

Lemma a2_conn_port_binop_conn_in : forall lo hi port,
  a2_conn_port_arith lo hi port ->
  a2_conn_port lo hi (strip_out port ++ ".in").
Proof.
  intros lo hi port Hp. destruct Hp as [[op [m [Hle [Hm Hp]]]] | [op [m [Hle [Hm Hp]]]]]; subst port.
  - rewrite (strip_out_left (binop_name op ++ nat_suffix m)). unfold a2_conn_port. right. right. right. exists ((binop_name op ++ nat_suffix m) ++ "."). split; [reflexivity | apply (not_unop_dot_suffix (binop_name op ++ nat_suffix m) "")].
  - rewrite (strip_out_right (binop_name op ++ nat_suffix m)). unfold a2_conn_port. right. right. right. exists ((binop_name op ++ nat_suffix m) ++ ".r"). split; [reflexivity | apply (not_unop_dot_suffix (binop_name op ++ nat_suffix m) "r")].
Qed.

Lemma a2_conn_port_binop_conn_in_rd : forall a lo hi port,
  a2_conn_port_arith lo hi port ->
  a2_conn_port_rd a lo hi (strip_out port ++ ".in").
Proof.
  intros a lo hi port Hp. destruct Hp as [[op [m [Hle [Hm Hp]]]] | [op [m [Hle [Hm Hp]]]]]; subst port.
  - rewrite (strip_out_left (binop_name op ++ nat_suffix m)). unfold a2_conn_port_rd. right. right. left. unfold a2_conn_port_binop. exists op, m. split; [exact Hle | split; [exact Hm | left; reflexivity]].
  - rewrite (strip_out_right (binop_name op ++ nat_suffix m)). unfold a2_conn_port_rd. right. right. left. unfold a2_conn_port_binop. exists op, m. split; [exact Hle | split; [exact Hm | right; reflexivity]].
Qed.

Lemma a1_lower_port_mono : forall n1 n1' p, n1 <= n1' -> a1_lower_port n1 p -> a1_lower_port n1' p.
Proof.
  intros n1 n1' p Hle H. unfold a1_lower_port in *. destruct H as [c [Hps Hcell]].
  destruct Hcell as [Hb | Hi].
  - destruct Hb as [op [m [Hm Hc]]]. exists c. split; [exact Hps | left; exists op, m; split; [lia | exact Hc]].
  - destruct Hi as [m [Hm Hc]]. exists c. split; [exact Hps | right; exists m; split; [lia | exact Hc]].
Qed.

Lemma lower_conns_rhs_not_lower : forall width n1 e port r,
  (forall v, In v (expr_names e) -> not_binop_name v) ->
  (forall v, In v (expr_names e) -> not_unop_name v) ->
  In (calyx_Conn port r) (lower_conns_at width n1 e) ->
  ~ a1_lower_port n1 (rhs_port r).
Proof.
  intros width n1 e port r Hnbinop Hnunop. revert n1 port r Hnbinop Hnunop.
  induction e as [v | vv | k0 | op0 l IHl r0 IHr | op1 e0 IHe | what]; intros n1 port r Hnbinop Hnunop Hin; unfold lower_conns_at in Hin; cbn [lower_expr fst snd] in Hin.
  - simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
  - destruct (lower_expr width (S n1) l) as [nl [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width nl r0) as [nr [[cr rr] ccr]] eqn:Er. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hl | Hr].
      * intro Hn1'. apply (IHl (S n1) port r (fun v Hv => Hnbinop v (expr_names_binop_l op0 l r0 v Hv)) (fun v Hv => Hnunop v (expr_names_binop_l op0 l r0 v Hv))).
        { unfold lower_conns_at. rewrite El. cbn [fst snd]. exact Hl. }
        { apply (a1_lower_port_mono n1 (S n1) (rhs_port r) (Nat.le_succ_diag_r n1) Hn1'). }
      * intro Hn1'. apply (IHr nl port r (fun v Hv => Hnbinop v (expr_names_binop_r op0 l r0 v Hv)) (fun v Hv => Hnunop v (expr_names_binop_r op0 l r0 v Hv))).
        { unfold lower_conns_at. rewrite Er. cbn [fst snd]. exact Hr. }
        { apply (a1_lower_port_mono n1 nl (rhs_port r) ltac:(pose proof (lower_expr_counter_ge width (S n1) l) as Hcg; rewrite El in Hcg; cbn [fst] in Hcg; lia) Hn1'). }
    + simpl in Hin. destruct Hin as [Hin | [Hin | []]].
      * injection Hin as Hp Hr'. subst port r. assert (Hrl : rl = lower_rhs_at width (S n1) l) by (unfold lower_rhs_at; rewrite El; cbn [fst snd]; reflexivity). rewrite Hrl. apply (a2_rhs_port_not_lower width n1 (S n1) l (Nat.le_succ_diag_r n1) (fun v Hv => Hnbinop v (expr_names_binop_l op0 l r0 v Hv)) (fun v Hv => Hnunop v (expr_names_binop_l op0 l r0 v Hv))).
      * injection Hin as Hp Hr'. subst port r. assert (Hrr : rr = lower_rhs_at width nl r0) by (unfold lower_rhs_at; rewrite Er; cbn [fst snd]; reflexivity). rewrite Hrr. apply (a2_rhs_port_not_lower width n1 nl r0 ltac:(pose proof (lower_expr_counter_ge width (S n1) l) as Hcg; rewrite El in Hcg; cbn [fst] in Hcg; lia) (fun v Hv => Hnbinop v (expr_names_binop_r op0 l r0 v Hv)) (fun v Hv => Hnunop v (expr_names_binop_r op0 l r0 v Hv))).
  - destruct (lower_expr width (S n1) e0) as [ne [[cs rhs] ccs]] eqn:Ee. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + intro Hn1'. apply (IHe (S n1) port r Hnbinop Hnunop).
      { unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hin. }
      { apply (a1_lower_port_mono n1 (S n1) (rhs_port r) (Nat.le_succ_diag_r n1) Hn1'). }
    + simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hp Hr'. subst port r. assert (Hrhs : rhs = lower_rhs_at width (S n1) e0) by (unfold lower_rhs_at; rewrite Ee; cbn [fst snd]; reflexivity). rewrite Hrhs. apply (a2_rhs_port_not_lower width n1 (S n1) e0 (Nat.le_succ_diag_r n1) Hnbinop Hnunop).
  - simpl in Hin. contradiction.
Qed.

Lemma lower_wires2_rhs_not_lower : forall width n1 gname a port r,
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  wire_lookup port (lower_wires2 width n1 gname a) = Some r ->
  ~ a1_lower_port n1 (rhs_port r).
Proof.
  intros width n1 gname a port r Hnbinop Hnunop Hw.
  pose proof (wire_lookup_some_in port r (lower_wires2 width n1 gname a) Hw) as Hin.
  clear Hw. revert port r Hin. revert n1 gname Hnbinop Hnunop.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros n1 gname Hnbinop Hnunop port r Hin; unfold lower_wires2 in Hin; cbn [lower_action fst snd] in Hin.
  - destruct (lower_expr width n1 e) as [n1' [[cs rhs] ccl]] eqn:Ee. cbn [fst snd] in Hin.
    apply (lower_conns_rhs_not_lower width n1 e port r Hnbinop Hnunop). unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hin.
  - destruct (lower_expr width n1 e) as [n1' [[cs rhs] ccl]] eqn:Ee. cbn [fst snd] in Hin.
    set (Hnbe := fun v Hv => Hnbinop v (or_intror Hv)).
    set (Hnue := fun v Hv => Hnunop v (or_intror Hv)).
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (lower_conns_rhs_not_lower width n1 e port r Hnbe Hnue). unfold lower_conns_at. rewrite Ee. cbn [fst snd]. exact Hin.
    + simpl in Hin. destruct Hin as [Hin | []]. injection Hin as Hp Hr'. subst port r. assert (Hrhs : rhs = lower_rhs_at width n1 e) by (unfold lower_rhs_at; rewrite Ee; cbn [fst snd]; reflexivity). rewrite Hrhs. apply (a2_rhs_port_not_lower width n1 n1 e (Nat.le_refl n1) Hnbe Hnue).
  - destruct (lower_action width n1 (gname++"a") a1) as [n2 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n2 (gname++"b") a2) as [n3 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + intro Hn1'. apply (IHa2 n2 (gname++"b") (fun v Hv => Hnbinop v (action_names_seq_r a1 a2 v Hv)) (fun v Hv => Hnunop v (action_names_seq_r a1 a2 v Hv)) port r).
      { unfold lower_wires2. rewrite Ea2. cbn [fst snd]. exact Hin. }
      { apply (a1_lower_port_mono n1 n2 (rhs_port r) ltac:(pose proof (lower_action_counter_ge width n1 (gname++"a") a1) as Hcg; rewrite Ea1 in Hcg; cbn [fst] in Hcg; exact Hcg) Hn1'). }
    + apply (IHa1 n1 (gname++"a") (fun v Hv => Hnbinop v (action_names_seq_l a1 a2 v Hv)) (fun v Hv => Hnunop v (action_names_seq_l a1 a2 v Hv)) port r). unfold lower_wires2. rewrite Ea1. cbn [fst snd]. exact Hin.
  - destruct (lower_expr width n1 c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname++"t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname++"f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd] in Hin.
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply (lower_conns_rhs_not_lower width n1 c port r (fun v Hv => Hnbinop v (action_names_if_c c tb fb v Hv)) (fun v Hv => Hnunop v (action_names_if_c c tb fb v Hv))). unfold lower_conns_at. rewrite Ec. cbn [fst snd]. exact Hin.
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * intro Hn1'. apply (IHtb nc (gname++"t") (fun v Hv => Hnbinop v (action_names_if_t c tb fb v Hv)) (fun v Hv => Hnunop v (action_names_if_t c tb fb v Hv)) port r).
        { unfold lower_wires2. rewrite Et. cbn [fst snd]. exact Hin. }
        { apply (a1_lower_port_mono n1 nc (rhs_port r) ltac:(pose proof (lower_expr_counter_ge width n1 c) as Hcg; rewrite Ec in Hcg; cbn [fst] in Hcg; exact Hcg) Hn1'). }
      * intro Hn1'. apply (IHfb nt (gname++"f") (fun v Hv => Hnbinop v (action_names_if_f c tb fb v Hv)) (fun v Hv => Hnunop v (action_names_if_f c tb fb v Hv)) port r).
        { unfold lower_wires2. rewrite Ef. cbn [fst snd]. exact Hin. }
        { apply (a1_lower_port_mono n1 nt (rhs_port r) ltac:(pose proof (lower_expr_counter_ge width n1 c) as Hcgc; rewrite Ec in Hcgc; cbn [fst] in Hcgc; pose proof (lower_action_counter_ge width nc (gname++"t") tb) as Hcgt; rewrite Et in Hcgt; cbn [fst] in Hcgt; lia) Hn1'). }
  - simpl in Hin. contradiction.
  - simpl in Hin. contradiction.
Qed.

Lemma a1_conn_port_fresh_in_a1 : forall width n gname a n1 p,
  (forall v, In v (action_names a) -> not_unop_name v) ->
  fst (lower_action width n gname a) <= n1 ->
  a1_conn_port n1 p -> ~ a1_conn_port (fst (lower_action width n gname a)) p ->
  wire_lookup p (lower_wires2 width n gname a) = None.
Proof.
  intros width n gname a n1 p Hnunop Hge Hp Hnot.
  unfold a1_conn_port in *. destruct Hp as [Hl | [Hr | [Hi | [lhs [Hw Hnu]]]]].
  - destruct Hl as [op [m [Hm Hp']]]. subst p.
    apply (lower_wires2_op_fresh_left op m width n gname a).
    apply (Nat.nlt_ge m (fst (lower_action width n gname a))). intro Hm_lt. apply Hnot. left. exists op, m. split; [exact Hm_lt | reflexivity].
  - destruct Hr as [op [m [Hm Hp']]]. subst p.
    apply (lower_wires2_op_fresh_right op m width n gname a).
    apply (Nat.nlt_ge m (fst (lower_action width n gname a))). intro Hm_lt. apply Hnot. right. left. exists op, m. split; [exact Hm_lt | reflexivity].
  - destruct Hi as [m [Hm Hp']]. subst p.
    apply (lower_wires2_op_fresh_in m width n gname a Hnunop).
    apply (Nat.nlt_ge m (fst (lower_action width n gname a))). intro Hm_lt. apply Hnot. right. right. left. exists m. split; [exact Hm_lt | reflexivity].
  - subst p. exfalso. apply Hnot. right. right. right. exists lhs. split; [reflexivity | exact Hnu].
Qed.

Lemma closed_rhs_a2_append : forall f width regs cells a1 a2 n gname N,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a2 (fst (lower_action width n gname a1)) gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a2) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a1) -> not_binop_name v) ->
  (forall v, In v (action_names a1) -> not_unop_name v) ->
  (forall v, In v (action_names a2) -> not_binop_name v) ->
  (forall v, In v (action_names a2) -> not_unop_name v) ->
  0 < width ->
  (forall v, In v (action_names a1) -> dot_free v = true) ->
  (forall v, In v (action_names a1) -> v <> "") ->
  (forall v lhs e, In v (read_names a2) -> In (KAssign lhs e) (sub_actions a1) -> lhs <> v) ->
  (forall v, In v (action_regs a2) -> ~ In v (action_vars a2)) ->
  (forall v, In v (action_names a2) -> v <> "") ->
  fst (lower_action width (fst (lower_action width n gname a1)) gname a2) <= N ->
  (forall rhs, (a1_rhs_port a2 N (rhs_port rhs) /\ ~ a1_lower_port (fst (lower_action width n gname a1)) (rhs_port rhs)) ->
    closed_rhs f width regs cells (lower_wires2 width (fst (lower_action width n gname a1)) gname a2) rhs ->
    closed_rhs f width regs cells (lower_wires2 width (fst (lower_action width n gname a1)) gname a2 ++ lower_wires2 width n gname a1) rhs) /\
  (forall port, ((a1_rhs_port a2 N port /\ ~ a1_lower_port (fst (lower_action width n gname a1)) port) \/ (a2_conn_port_arith (fst (lower_action width n gname a1)) N port /\ ~ a1_lower_port (fst (lower_action width n gname a1)) port)) ->
    closed_port f width regs cells (lower_wires2 width (fst (lower_action width n gname a1)) gname a2) port ->
    closed_port f width regs cells (lower_wires2 width (fst (lower_action width n gname a1)) gname a2 ++ lower_wires2 width n gname a1) port).
Proof.
  intros f width regs cells a1 a2 n gname N Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdot1 Hnn1 Hdisj Hdisjvr Hnn Hn2.
  set (n1 := fst (lower_action width n gname a1)).
  set (w1 := lower_wires2 width n1 gname a2).
  set (w2 := lower_wires2 width n gname a1).
  assert (Hn_a2 : fst (lower_action width n1 gname a2) <= N) by (subst n1; exact Hn2).
  assert (Hn_a1_N : fst (lower_action width n gname a1) <= N).
  { subst n1. pose proof (lower_action_counter_ge width (fst (lower_action width n gname a1)) gname a2) as Hg. exact (@Nat.le_trans (fst (lower_action width n gname a1)) (fst (lower_action width (fst (lower_action width n gname a1)) gname a2)) N Hg Hn2). }
  assert (HmissQ : forall p, a2_conn_port_rd a2 n1 N p -> wire_lookup p w2 = None).
  { intros p Hp. subst w2. apply (a2_conn_port_fresh width n gname a1 a2 N Hgt Hnb1 Hnu1 Hdot1 Hnn1 Hdisj p). unfold n1 in Hp. exact Hp. }
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl in H0; exfalso; exact H0.
  - split.
    + intros rhs [Hrhs1 Hrhs2] Hcl. simpl in Hcl. destruct rhs as [s | w v]; simpl in Hcl; [| exact Hcl].
      simpl. apply (IHp s (or_introl (conj Hrhs1 Hrhs2)) Hcl).
    + intros port [Hp | Hpc] Hcl. simpl in *.
      * destruct Hp as [Hp1 Hp2].
        destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in Hcl.
        -- destruct (String.eqb prim "std_reg"); [exact Hcl |].
          destruct (String.eqb prim "std_mult_pipe"); [exact Hcl |].
          destruct (String.eqb prim "std_add") eqn:Eadd; [apply String.eqb_eq in Eadd; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_sub") eqn:Esub; [apply String.eqb_eq in Esub; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_and") eqn:Eand; [apply String.eqb_eq in Eand; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_or") eqn:Eor; [apply String.eqb_eq in Eor; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_xor") eqn:Exor; [apply String.eqb_eq in Exor; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_eq") eqn:Eeq; [apply String.eqb_eq in Eeq; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_lsh") eqn:Elsh; [apply String.eqb_eq in Elsh; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_rsh") eqn:Ersh; [apply String.eqb_eq in Ersh; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_lt") eqn:Elt; [apply String.eqb_eq in Elt; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_le") eqn:Ele; [apply String.eqb_eq in Ele; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_gt") eqn:Egt; [apply String.eqb_eq in Egt; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_ge") eqn:Ege; [apply String.eqb_eq in Ege; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_neq") eqn:Eneq; [apply String.eqb_eq in Eneq; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a2 N n1 cells port Hdot Hnames Hunop Hnb2 Hnu2 Hp1 Hp2 ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1; simpl in Hcl; [rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1; apply (IHr r (conj (lower_wires2_strip_in_rhs width n1 gname a2 Hnb2 Hnu2 N port r  Hn_a2 Hw1) (lower_wires2_rhs_not_lower width n1 gname a2 (strip_out port ++ ".in") r Hnb2 Hnu2 Hw1)) Hcl) | exfalso; exact Hcl] |].
          destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1b; simpl in Hcl; [rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1b; apply (IHr r (conj (lower_wires2_strip_in_rhs width n1 gname a2 Hnb2 Hnu2 N port r  Hn_a2 Hw1b) (lower_wires2_rhs_not_lower width n1 gname a2 (strip_out port ++ ".in") r Hnb2 Hnu2 Hw1b)) Hcl) | exfalso; exact Hcl] |].
          exact Hcl.
        -- destruct Hp1 as [Hempty | Hrest].
           ++ subst port; exfalso.
              destruct (wire_lookup "" w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup "" w1 = None) by (subst w1; apply (lower_wires2_empty_fresh width n1 gname a2)); rewrite Hw0 in Hf; discriminate |].
              destruct (wire_lookup (strip_out "" ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup (strip_out "" ++ ".in") w1 = None) by (subst w1; rewrite strip_out_empty; apply (lower_wires2_empty_in_fresh width n1 gname a2 Hnn)); rewrite Hw1 in Hf; discriminate |].
              exact Hcl.
           ++ destruct Hrest as [Hlp | Hrest2].
              ** destruct Hlp as [c [Hport' Hlpinfo]]; subst port; exfalso;
rewrite (strip_out_app c) in Hcp. rewrite (strip_out_app c) in Hcl.
                 destruct Hlpinfo as [Hb | Hi];
                 [destruct Hb as [op [m [Hm Hc]]]; subst c;
                  destruct (wire_lookup ((binop_name op ++ nat_suffix m) ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup ((binop_name op ++ nat_suffix m) ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh (binop_name op ++ nat_suffix m) width n1 gname a2)); rewrite Hw0 in Hf; discriminate |];
                  destruct (wire_lookup ((binop_name op ++ nat_suffix m) ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup ((binop_name op ++ nat_suffix m) ++ ".in") w1 = None) by (subst w1; apply (wire_lookup_free_var_in_none (binop_name op ++ nat_suffix m) width n1 gname a2 (fun lhs e Hin => Hnb2 lhs (in_action_names_assign a2 lhs e Hin) op m) (binop_unop_neq op m))); rewrite Hw1 in Hf; discriminate |];
                  exact Hcl
                 | destruct Hi as [m [Hm Hc]]; subst c;
                  destruct (wire_lookup (("inv" ++ nat_suffix m) ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup (("inv" ++ nat_suffix m) ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh ("inv" ++ nat_suffix m) width n1 gname a2)); rewrite Hw0 in Hf; discriminate |];
                  destruct (wire_lookup (("inv" ++ nat_suffix m) ++ ".in") w1) as [r1|] eqn:Hw1; [exfalso; subst w1; pose proof (lower_wires2_inv_in_cell_prim width n1 gname a2 m cells r1 Hnu2 Hcok Hw1) as Hprim; rewrite Hprim in Hcp; discriminate |];
                  exact Hcl].
              ** destruct Hrest2 as [Hvar | Hreg];
                 [destruct Hvar as [v [Hport [Hv [Hrn [Hnb Hnu]]]]]; subst port; rewrite (strip_out_app v) in Hcp; rewrite (Hwire v Hv) in Hcp; discriminate
                 | destruct Hreg as [r [Hport Hrm]]; subst port; exfalso;
                   rewrite (strip_out_app r) in Hcl;
                   destruct (wire_lookup (r ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup (r ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh r width n1 gname a2)); rewrite Hw0 in Hf; discriminate |];
                   destruct (wire_lookup (r ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup (r ++ ".in") w1 = None) by (subst w1; apply (wire_lookup_free_var_in_none r width n1 gname a2 (action_regs_not_assign_lhs a2 r Hrm Hdisjvr) (Hnu2 r (action_regs_in_action_names a2 r Hrm)))); rewrite Hw1 in Hf; discriminate |];
                   exact Hcl].
      * destruct Hpc as [Hpc1 Hpc2].
        destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in *.
        ** exfalso.
           destruct Hpc1 as [Hl | Hr];
           [destruct Hl as [op [m [Hle [Hm Hp]]]]; subst port; rewrite (strip_out_left (binop_name op ++ nat_suffix m)) in Hcp; rewrite (cell_prim_dot_neq (binop_name op ++ nat_suffix m) cells Hdot) in Hcp; discriminate
           | destruct Hr as [op [m [Hle [Hm Hp]]]]; subst port; rewrite (strip_out_right (binop_name op ++ nat_suffix m)) in Hcp; rewrite (cell_prim_dot_any ((binop_name op ++ nat_suffix m) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix m)) Hdot) in Hcp; discriminate].
        ** rewrite Hcp in Hcl. rewrite Hcp. simpl in *.
           destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw3; simpl in Hcl.
           *** destruct (wire_lookup_app_some_w1 port w1 w2 r Hw3) as [Hs | [Hn Hs2]].
               **** rewrite Hs in Hcl. apply (IHr r (conj (lower_wires_Pd_w width n1 gname a2 Hnb2 Hnu2 N port r Hn_a2 Hs) (lower_wires2_rhs_not_lower width n1 gname a2 port r Hnb2 Hnu2 Hs)) Hcl).
               **** exfalso. rewrite (HmissQ port (a2_conn_port_arith_rd a2 n1 N port Hpc1)) in Hs2. discriminate.
           *** destruct (wire_lookup port w1) as [r'|] eqn:Hw1; simpl in Hcl.
               **** exfalso. assert (Hc : wire_lookup port (w1 ++ w2) = Some r') by (rewrite (wire_lookup_app port w1 w2); rewrite Hw1; reflexivity). rewrite Hc in Hw3. discriminate.
               **** destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw4; simpl in Hcl.
                    ***** destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r2 Hw4) as [Hs3 | [Hn3 Hs4]].
                          ****** rewrite Hs3 in Hcl. apply (IHr r2 (conj (lower_wires2_strip_in_rhs width n1 gname a2 Hnb2 Hnu2 N port r2  Hn_a2 Hs3) (lower_wires2_rhs_not_lower width n1 gname a2 (strip_out port ++ ".in") r2 Hnb2 Hnu2 Hs3)) Hcl).
                          ****** exfalso. rewrite (HmissQ (strip_out port ++ ".in") (a2_conn_port_binop_conn_in_rd a2 n1 N port Hpc1)) in Hs4. discriminate.
                    ***** destruct (wire_lookup (strip_out port ++ ".in") w1) as [r2'|] eqn:Hw5; simpl in Hcl.
                          ****** exfalso. assert (Hc2 : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r2') by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw5; reflexivity). rewrite Hc2 in Hw4. discriminate.
                          ****** exfalso; exact Hcl.
Qed.

Lemma groups_closed_a2_append : forall f width regs cells a1 a2 n gname N,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a2 (fst (lower_action width n gname a1)) gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a2) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a1) -> not_binop_name v) ->
  (forall v, In v (action_names a1) -> not_unop_name v) ->
  (forall v, In v (action_names a2) -> not_binop_name v) ->
  (forall v, In v (action_names a2) -> not_unop_name v) ->
  0 < width ->
  (forall v, In v (action_names a1) -> dot_free v = true) ->
  (forall v, In v (action_names a1) -> v <> "") ->
  (forall v lhs e, In v (read_names a2) -> In (KAssign lhs e) (sub_actions a1) -> lhs <> v) ->
  (forall v, In v (action_regs a2) -> ~ In v (action_vars a2)) ->
  (forall v, In v (action_names a2) -> v <> "") ->
  fst (lower_action width (fst (lower_action width n gname a1)) gname a2) <= N ->
  forall groups,
    (forall rhs, (exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a2)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a2)) /\ (forall v, In v (expr_vars e) -> In v (read_names a2)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a2)) /\ fst (lower_action width n gname a1) <= n' /\ fst (lower_expr width n' e) <= N) -> (a1_rhs_port a2 N (rhs_port rhs) /\ ~ a1_lower_port (fst (lower_action width n gname a1)) (rhs_port rhs))) ->
    (forall g conns reg rhs, In (calyx_Group g conns) groups -> find_in conns = Some (reg, rhs) -> exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a2)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a2)) /\ (forall v, In v (expr_vars e) -> In v (read_names a2)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a2)) /\ fst (lower_action width n gname a1) <= n' /\ fst (lower_expr width n' e) <= N) ->
  groups_closed f width regs cells (lower_wires2 width (fst (lower_action width n gname a1)) gname a2) groups ->
  groups_closed f width regs cells (lower_wires2 width (fst (lower_action width n gname a1)) gname a2 ++ lower_wires2 width n gname a1) groups.
Proof.
  intros f width regs cells a1 a2 n gname N Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdot1 Hnn1 Hdisj Hdisjvr Hnn Hn2.
  destruct (closed_rhs_a2_append f width regs cells a1 a2 n gname N Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdot1 Hnn1 Hdisj Hdisjvr Hnn Hn2) as [Crhs Cport].
  induction groups as [|g rest IH]; intros Prh Hwit H; simpl in *.
  - constructor.
  - destruct g as [n0 conns | a b]; simpl in H.
    + destruct (find_in conns) as [[reg rhs]|] eqn:F; simpl in H.
      * destruct H as [Hr Hg]. split; [apply (Crhs rhs (Prh rhs (Hwit n0 conns reg rhs (or_introl eq_refl) F)) Hr) | apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact Hg]].
      * destruct H as [Hr Hg]. split; [exact Hr | apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact Hg]].
    + apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact H].
Qed.

Lemma a2_rhs_port_not_lower' : forall width n1 rhs,
  (forall n' e, rhs = lower_rhs_at width n' e -> n1 <= n') ->
  (forall n' e, rhs = lower_rhs_at width n' e -> forall v, In v (expr_names e) -> not_binop_name v) ->
  (forall n' e, rhs = lower_rhs_at width n' e -> forall v, In v (expr_names e) -> not_unop_name v) ->
  (exists n' e, rhs = lower_rhs_at width n' e) -> ~ a1_lower_port n1 (rhs_port rhs).
Proof.
  intros width n1 rhs Hle Hnb Hnu [n' [e Heq]]. subst rhs. apply (a2_rhs_port_not_lower width n1 n' e (Hle n' e eq_refl) (Hnb n' e eq_refl) (Hnu n' e eq_refl)).
Qed.

Lemma closed_rhs_a1_ext_two_sided : forall f width regs cells a1 n gname w2 N,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a1 n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a1) -> not_binop_name v) ->
  (forall v, In v (action_names a1) -> not_unop_name v) ->
  fst (lower_action width n gname a1) <= N ->
  (forall p, a1_rhs_port a1 N p -> ~ a1_lower_port n p -> wire_lookup p w2 = None) ->
  (forall p, a2_conn_port_rd a1 n N p -> wire_lookup p w2 = None) ->
  (forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) ->
  (forall v, In v (action_names a1) -> v <> "") ->
  (forall rhs, (a1_rhs_port a1 N (rhs_port rhs) /\ ~ a1_lower_port n (rhs_port rhs)) ->
    closed_rhs f width regs cells (lower_wires width n gname a1) rhs ->
    closed_rhs f width regs cells (w2 ++ lower_wires width n gname a1) rhs) /\
  (forall port, ((a1_rhs_port a1 N port /\ ~ a1_lower_port n port) \/ (a2_conn_port_arith n N port /\ ~ a1_lower_port n port)) ->
    closed_port f width regs cells (lower_wires width n gname a1) port ->
    closed_port f width regs cells (w2 ++ lower_wires width n gname a1) port).
Proof.
  intros f width regs cells a1 n gname w2 N Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hn1 HmissP HmissQ Hdisjvr Hnn.
  set (w1 := lower_wires width n gname a1).
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl in H0; exfalso; exact H0.
  - split.
    + intros rhs [Hrhs1 Hrhs2] Hcl. simpl in Hcl. destruct rhs as [s | w v]; simpl in Hcl; [| exact Hcl].
      simpl. apply (IHp s (or_introl (conj Hrhs1 Hrhs2)) Hcl).
    + intros port [Hp | Hpc] Hcl. simpl in *.
      * destruct Hp as [Hp1 Hp2].
        destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in Hcl.
        -- destruct (String.eqb prim "std_reg"); [exact Hcl |].
          destruct (String.eqb prim "std_mult_pipe"); [exact Hcl |].
          destruct (String.eqb prim "std_add") eqn:Eadd; [apply String.eqb_eq in Eadd; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_sub") eqn:Esub; [apply String.eqb_eq in Esub; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_and") eqn:Eand; [apply String.eqb_eq in Eand; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_or") eqn:Eor; [apply String.eqb_eq in Eor; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_xor") eqn:Exor; [apply String.eqb_eq in Exor; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_eq") eqn:Eeq; [apply String.eqb_eq in Eeq; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_lsh") eqn:Elsh; [apply String.eqb_eq in Elsh; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_rsh") eqn:Ersh; [apply String.eqb_eq in Ersh; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_lt") eqn:Elt; [apply String.eqb_eq in Elt; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_le") eqn:Ele; [apply String.eqb_eq in Ele; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_gt") eqn:Egt; [apply String.eqb_eq in Egt; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_ge") eqn:Ege; [apply String.eqb_eq in Ege; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_neq") eqn:Eneq; [apply String.eqb_eq in Eneq; subst prim; simpl in Hcl; destruct Hcl as [Hl Hr]; split; [apply (IHp (strip_out port ++ ".left") (or_intror (a2_ports_left a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))) Hl) | apply (IHp (strip_out port ++ ".right") (or_intror (a2_ports_right a1 N n cells port Hdot Hnames Hunop Hnb1 Hnu1 Hp1 Hp2 ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))) Hr)] |].
          destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1; simpl in Hcl; [destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw2; [exfalso; rewrite (HmissQ (strip_out port ++ ".in") (a1_rhs_port_conn_a2_rd a1 n N port Hnu1 Hp1 Hp2)) in Hw2; discriminate | rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw2; rewrite Hw1; apply (IHr r (conj (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r  Hn1 Hw1) (lower_wires2_rhs_not_lower width n gname a1 (strip_out port ++ ".in") r Hnb1 Hnu1 Hw1)) Hcl)] | exfalso; exact Hcl] |].
          destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") w1) as [r|] eqn:Hw1b; simpl in Hcl; [destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw2b; [exfalso; rewrite (HmissQ (strip_out port ++ ".in") (a1_rhs_port_conn_a2_rd a1 n N port Hnu1 Hp1 Hp2)) in Hw2b; discriminate | rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw2b; rewrite Hw1b; apply (IHr r (conj (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r  Hn1 Hw1b) (lower_wires2_rhs_not_lower width n gname a1 (strip_out port ++ ".in") r Hnb1 Hnu1 Hw1b)) Hcl)] | exfalso; exact Hcl] |].
          exact Hcl.
        -- destruct Hp1 as [Hempty | Hrest].
           ++ subst port; exfalso.
              destruct (wire_lookup "" w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup "" w1 = None) by (subst w1; apply (lower_wires2_empty_fresh width n gname a1)); rewrite Hw0 in Hf; discriminate |].
              destruct (wire_lookup (strip_out "" ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup (strip_out "" ++ ".in") w1 = None) by (subst w1; rewrite strip_out_empty; apply (lower_wires2_empty_in_fresh width n gname a1 Hnn)); rewrite Hw1 in Hf; discriminate |].
              exact Hcl.
           ++ destruct Hrest as [Hlp | Hrest2].
              ** destruct Hlp as [c [Hport' Hlpinfo]]; subst port; exfalso;
rewrite (strip_out_app c) in Hcp. rewrite (strip_out_app c) in Hcl.
                 destruct Hlpinfo as [Hb | Hi];
                 [destruct Hb as [op [m [Hm Hc]]]; subst c;
                  destruct (wire_lookup ((binop_name op ++ nat_suffix m) ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup ((binop_name op ++ nat_suffix m) ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh (binop_name op ++ nat_suffix m) width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                  destruct (wire_lookup ((binop_name op ++ nat_suffix m) ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup ((binop_name op ++ nat_suffix m) ++ ".in") w1 = None) by (subst w1; apply (wire_lookup_free_var_in_none (binop_name op ++ nat_suffix m) width n gname a1 (fun lhs e Hin => Hnb1 lhs (in_action_names_assign a1 lhs e Hin) op m) (binop_unop_neq op m))); rewrite Hw1 in Hf; discriminate |];
                  exact Hcl
                 | destruct Hi as [m [Hm Hc]]; subst c;
                  destruct (wire_lookup (("inv" ++ nat_suffix m) ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup (("inv" ++ nat_suffix m) ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh ("inv" ++ nat_suffix m) width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                  destruct (wire_lookup (("inv" ++ nat_suffix m) ++ ".in") w1) as [r1|] eqn:Hw1; [exfalso; subst w1; pose proof (lower_wires2_inv_in_cell_prim width n gname a1 m cells r1 Hnu1 Hcok Hw1) as Hprim; rewrite Hprim in Hcp; discriminate |];
                  exact Hcl].
              ** destruct Hrest2 as [Hvar | Hreg];
                 [destruct Hvar as [v [Hport [Hv [Hrn [Hnb Hnu]]]]]; subst port; rewrite (strip_out_app v) in Hcp; rewrite (Hwire v Hv) in Hcp; discriminate
                 | destruct Hreg as [r [Hport Hrm]]; subst port; exfalso;
                   rewrite (strip_out_app r) in Hcl;
                   destruct (wire_lookup (r ++ ".out") w1) as [r0|] eqn:Hw0; [assert (Hf : wire_lookup (r ++ ".out") w1 = None) by (subst w1; apply (lower_wires2_out_fresh r width n gname a1)); rewrite Hw0 in Hf; discriminate |];
                   destruct (wire_lookup (r ++ ".in") w1) as [r1|] eqn:Hw1; [assert (Hf : wire_lookup (r ++ ".in") w1 = None) by (subst w1; apply (wire_lookup_free_var_in_none r width n gname a1 (action_regs_not_assign_lhs a1 r Hrm Hdisjvr) (Hnu1 r (action_regs_in_action_names a1 r Hrm)))); rewrite Hw1 in Hf; discriminate |];
                   exact Hcl].
      * destruct Hpc as [Hpc1 Hpc2].
        destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp; simpl in *.
        ** exfalso.
           destruct Hpc1 as [Hl | Hr];
           [destruct Hl as [op [m [Hle [Hm Hp]]]]; subst port; rewrite (strip_out_left (binop_name op ++ nat_suffix m)) in Hcp; rewrite (cell_prim_dot_neq (binop_name op ++ nat_suffix m) cells Hdot) in Hcp; discriminate
           | destruct Hr as [op [m [Hle [Hm Hp]]]]; subst port; rewrite (strip_out_right (binop_name op ++ nat_suffix m)) in Hcp; rewrite (cell_prim_dot_any ((binop_name op ++ nat_suffix m) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix m)) Hdot) in Hcp; discriminate].
        ** rewrite Hcp in Hcl. rewrite Hcp. simpl in *.
           destruct (wire_lookup port w2) as [r0|] eqn:Hw3; [exfalso; rewrite (HmissQ port (a2_conn_port_arith_rd a1 n N port Hpc1)) in Hw3; discriminate | idtac].
           destruct (wire_lookup port w1) as [r|] eqn:Hw1; simpl in Hcl.
           *** rewrite (wire_lookup_app port w2 w1); rewrite Hw3; rewrite Hw1. apply (IHr r (conj (lower_wires_Pd_w width n gname a1 Hnb1 Hnu1 N port r Hn1 Hw1) (lower_wires2_rhs_not_lower width n gname a1 port r Hnb1 Hnu1 Hw1)) Hcl).
           *** rewrite (wire_lookup_app port w2 w1); rewrite Hw3; rewrite Hw1. cbn [wire_lookup].
               destruct (wire_lookup (strip_out port ++ ".in") w2) as [r2|] eqn:Hw4; [exfalso; rewrite (HmissQ (strip_out port ++ ".in") (a2_conn_port_binop_conn_in_rd a1 n N port Hpc1)) in Hw4; discriminate | idtac].
               destruct (wire_lookup (strip_out port ++ ".in") w1) as [r2'|] eqn:Hw5; simpl in Hcl.
               **** rewrite (wire_lookup_app (strip_out port ++ ".in") w2 w1); rewrite Hw4; rewrite Hw5. apply (IHr r2' (conj (lower_wires2_strip_in_rhs width n gname a1 Hnb1 Hnu1 N port r2'  Hn1 Hw5) (lower_wires2_rhs_not_lower width n gname a1 (strip_out port ++ ".in") r2' Hnb1 Hnu1 Hw5)) Hcl).
               **** exfalso; exact Hcl.
Qed.

Lemma groups_closed_a1_ext_two_sided : forall f width regs cells a1 n gname w2 N,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a1 n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a1) -> not_binop_name v) ->
  (forall v, In v (action_names a1) -> not_unop_name v) ->
  fst (lower_action width n gname a1) <= N ->
  (forall p, a1_rhs_port a1 N p -> ~ a1_lower_port n p -> wire_lookup p w2 = None) ->
  (forall p, a2_conn_port_rd a1 n N p -> wire_lookup p w2 = None) ->
  (forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) ->
  (forall v, In v (action_names a1) -> v <> "") ->
  forall groups,
    (forall rhs, (exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a1)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a1)) /\ (forall v, In v (expr_vars e) -> In v (read_names a1)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a1)) /\ n <= n' /\ fst (lower_expr width n' e) <= N) -> (a1_rhs_port a1 N (rhs_port rhs) /\ ~ a1_lower_port n (rhs_port rhs))) ->
    (forall g conns reg rhs, In (calyx_Group g conns) groups -> find_in conns = Some (reg, rhs) -> exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a1)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a1)) /\ (forall v, In v (expr_vars e) -> In v (read_names a1)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a1)) /\ n <= n' /\ fst (lower_expr width n' e) <= N) ->
  groups_closed f width regs cells (lower_wires2 width n gname a1) groups ->
  groups_closed f width regs cells (w2 ++ lower_wires2 width n gname a1) groups.
Proof.
  intros f width regs cells a1 n gname w2 N Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hn1 HmissP HmissQ Hdisjvr Hnn.
  destruct (closed_rhs_a1_ext_two_sided f width regs cells a1 n gname w2 N Hdot Hnames Hcok Hunop Hwire Hnb1 Hnu1 Hn1 HmissP HmissQ Hdisjvr Hnn) as [Crhs Cport].
  induction groups as [|g rest IH]; intros Prh Hwit H; simpl in *.
  - constructor.
  - destruct g as [n0 conns | a b]; simpl in H.
    + destruct (find_in conns) as [[reg rhs]|] eqn:F; simpl in H.
      * destruct H as [Hr Hg]. split; [apply (Crhs rhs (Prh rhs (Hwit n0 conns reg rhs (or_introl eq_refl) F)) Hr) | apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact Hg]].
      * destruct H as [Hr Hg]. split; [exact Hr | apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact Hg]].
    + apply IH; [exact Prh | intros g0 c0 r0 r0' Hin0 F0; apply (Hwit g0 c0 r0 r0'); [right; exact Hin0 | exact F0] | exact H].
Qed.


Lemma in_KAssign_KWrite_false : forall reg c lhs e, In (KAssign lhs e) (sub_actions (KWrite reg c)) -> False.
Proof. intros reg c lhs e Hin. unfold sub_actions in Hin. simpl in Hin. destruct Hin as [H | []]. discriminate. Qed.

Lemma in_KAssign_KIf_KSkip_lt : forall c tb lhs e, In (KAssign lhs e) (sub_actions (KIf c tb KSkip)) -> In (KAssign lhs e) (sub_actions tb).
Proof.
  intros c tb lhs e Hin. unfold sub_actions in Hin. simpl in Hin.
  destruct Hin as [H | Hin'].
  - discriminate.
  - apply in_app_iff in Hin'. destruct Hin' as [Hin_tb | Hin_skip].
    + exact Hin_tb.
    + destruct Hin_skip as [Hskip | []]. discriminate.
Qed.

Lemma a1_rhs_port_of_strong : forall width N rhs a n' e,
  rhs = lower_rhs_at width n' e ->
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  (forall v, In v (expr_names e) -> In v (action_names a)) ->
  (forall v, In v (expr_vars e) -> In v (action_vars a)) ->
  (forall v, In v (expr_vars e) -> In v (read_names a)) ->
  (forall r, In r (expr_regs e) -> In r (action_regs a)) ->
  fst (lower_expr width n' e) <= N ->
  a1_rhs_port a N (rhs_port rhs).
Proof.
  intros width N rhs a n' e Heq Hnb Hnu Hmem Hmemv Hmemvr Hmemr Hctr. subst rhs.
  apply (lower_rhs_at_a1_rhs_port width n' N a e (fun v Hv => Hnb v (Hmem v Hv)) (fun v Hv => Hnu v (Hmem v Hv)) Hmemv Hmemvr Hmemr Hctr).
Qed.

Lemma a2_rhs_port_not_lower_of_strong : forall width n1 rhs a n' e,
  rhs = lower_rhs_at width n' e ->
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  (forall v, In v (expr_names e) -> In v (action_names a)) ->
  n1 <= n' ->
  ~ a1_lower_port n1 (rhs_port rhs).
Proof.
  intros width n1 rhs a n' e Heq Hnb Hnu Hmem Hlb. subst rhs.
  apply (a2_rhs_port_not_lower width n1 n' e Hlb (fun v Hv => Hnb v (Hmem v Hv)) (fun v Hv => Hnu v (Hmem v Hv))).
Qed.
Lemma a1_rhs_port_of_strong4 : forall width rhs a n0 gname0,
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  (exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a)) /\ (forall v, In v (expr_vars e) -> In v (read_names a)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a)) /\ n0 <= n' /\ fst (lower_expr width n' e) <= fst (lower_action width n0 gname0 a)) ->
  a1_rhs_port a (fst (lower_action width n0 gname0 a)) (rhs_port rhs).
Proof.
  intros width rhs a n0 gname0 Hnb Hnu [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. subst rhs.
  apply (lower_rhs_at_a1_rhs_port width n' (fst (lower_action width n0 gname0 a)) a e (fun v Hv => Hnb v (Hmem v Hv)) (fun v Hv => Hnu v (Hmem v Hv)) Hmemv Hmemvr Hmemr Hctr).
Qed.

Lemma a2_rhs_port_not_lower_of_strong4 : forall width n1 rhs a n0 gname0,
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  (exists n' e, rhs = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a)) /\ (forall v, In v (expr_vars e) -> In v (read_names a)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a)) /\ n1 <= n' /\ fst (lower_expr width n' e) <= fst (lower_action width n0 gname0 a)) ->
  ~ a1_lower_port n1 (rhs_port rhs).
Proof.
  intros width n1 rhs a n0 gname0 Hnb Hnu [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. subst rhs.
  apply (a2_rhs_port_not_lower width n1 n' e Hlb (fun v Hv => Hnb v (Hmem v Hv)) (fun v Hv => Hnu v (Hmem v Hv))).
Qed.


Lemma action_names_KIf_Skip_mono : forall c tb fb v, In v (action_names (KIf c tb KSkip)) -> In v (action_names (KIf c tb fb)).
Proof.
  intros c tb fb v Hv. unfold action_names in *. cbn [action_names] in *. rewrite app_nil_r in Hv. apply in_app_iff in Hv. destruct Hv as [Hv | Hv].
  - apply in_or_app. left. exact Hv.
  - apply in_or_app. right. apply in_or_app. left. exact Hv.
Qed.

Lemma action_names_t_KIf_Skip : forall c tb v, In v (action_names tb) -> In v (action_names (KIf c tb KSkip)).
Proof.
  intros c tb v Hv. unfold action_names. cbn [action_names]. rewrite app_nil_r. apply in_or_app. right. exact Hv.
Qed.

Lemma action_vars_KIf_Skip_mono : forall c tb fb v, In v (action_vars (KIf c tb KSkip)) -> In v (action_vars (KIf c tb fb)).
Proof.
  intros c tb fb v Hv. unfold action_vars in *. cbn [action_vars] in *. rewrite app_nil_r in Hv. apply in_app_iff in Hv. destruct Hv as [Hv | Hv].
  - apply in_or_app. left. exact Hv.
  - apply in_or_app. right. apply in_or_app. left. exact Hv.
Qed.

Lemma action_regs_KIf_Skip_mono : forall c tb fb v, In v (action_regs (KIf c tb KSkip)) -> In v (action_regs (KIf c tb fb)).
Proof.
  intros c tb fb v Hv. unfold action_regs in *. cbn [action_regs] in *. rewrite app_nil_r in Hv. apply in_app_iff in Hv. destruct Hv as [Hv | Hv].
  - apply in_or_app. left. exact Hv.
  - apply in_or_app. right. apply in_or_app. left. exact Hv.
Qed.

Lemma action_vars_t_KIf_Skip : forall c tb v, In v (action_vars tb) -> In v (action_vars (KIf c tb KSkip)).
Proof.
  intros c tb v Hv. unfold action_vars. cbn [action_vars]. rewrite app_nil_r. apply in_or_app. right. exact Hv.
Qed.

Lemma action_regs_t_KIf_Skip : forall c tb v, In v (action_regs tb) -> In v (action_regs (KIf c tb KSkip)).
Proof.
  intros c tb v Hv. unfold action_regs. cbn [action_regs]. rewrite app_nil_r. apply in_or_app. right. exact Hv.
Qed.

(* Cross-freshness: any `a1_rhs_port` (empty or `*.out`) is absent as a LHS
   port of *any* action's wires, since wire LHS ports always end in `.left`,
   `.right`, or `.in`. *)
Lemma a1_rhs_port_lower_wires2_none : forall width n gname a a' N port,
  a1_rhs_port a' N port ->
  wire_lookup port (lower_wires2 width n gname a) = None.
Proof.
  intros width n gname a a' N port Hp. destruct Hp as [Hempty | Hrest].
  - subst port. apply (wire_lookup_none "" (lower_wires2 width n gname a)). intros lhs rhs Hin. pose proof (lower_wires2_lhs_suffix width n gname a lhs rhs Hin) as Hs. destruct Hs as [Hl | [Hr | Hi]]; [destruct Hl as [s Hs] | destruct Hr as [s Hs] | destruct Hi as [s Hs]]; subst lhs; destruct s; simpl; intro H; discriminate.
  - destruct Hrest as [Hlp | Hrest2].
    + destruct Hlp as [c [Hport Hcell]]. subst port.
      apply (wire_lookup_none (c ++ ".out") (lower_wires2 width n gname a)). intros lhs rhs Hin2. pose proof (lower_wires2_lhs_suffix width n gname a lhs rhs Hin2) as Hs2. destruct Hs2 as [Hl | [Hr | Hi]]; [destruct Hl as [s0 Hs0] | destruct Hr as [s0 Hs0] | destruct Hi as [s0 Hs0]]; subst lhs; [apply (dot_left_neq_dot_out s0 c) | apply (dot_right_neq_dot_out s0 c) | apply (dot_in_neq_dot_out s0 c)].
    + destruct Hrest2 as [Hvar | Hreg].
      * destruct Hvar as [v [Hport [Hv [Hrn [Hnbinop Hnunop]]]]]. subst port. apply (wire_lookup_none (v ++ ".out") (lower_wires2 width n gname a)). intros lhs rhs Hin. pose proof (lower_wires2_lhs_suffix width n gname a lhs rhs Hin) as Hs. destruct Hs as [Hl | [Hr | Hi]]; [destruct Hl as [s Hs] | destruct Hr as [s Hs] | destruct Hi as [s Hs]]; subst lhs; [apply (dot_left_neq_dot_out s v) | apply (dot_right_neq_dot_out s v) | apply (dot_in_neq_dot_out s v)].
      * destruct Hreg as [r [Hport Hrm]]. subst port. apply (wire_lookup_none (r ++ ".out") (lower_wires2 width n gname a)). intros lhs rhs Hin. pose proof (lower_wires2_lhs_suffix width n gname a lhs rhs Hin) as Hs. destruct Hs as [Hl | [Hrr | Hi]]; [destruct Hl as [s Hs] | destruct Hrr as [s Hs] | destruct Hi as [s Hs]]; subst lhs; [apply (dot_left_neq_dot_out s r) | apply (dot_right_neq_dot_out s r) | apply (dot_in_neq_dot_out s r)].
Qed.


Lemma lower_groups_closed : forall width a n gname f regs cells,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  0 < width ->
  (forall v, In v (action_names a) -> dot_free v = true) ->
  (forall v lhs e, In v (read_names a) -> In (KAssign lhs e) (sub_actions a) -> lhs <> v) ->
  (forall v, In v (action_regs a) -> ~ In v (action_vars a)) ->
  (forall v, In v (action_names a) -> v <> "") ->
  (forall a' n' gname', In a' (sub_actions a) -> forall e, closed_rhs f width regs cells (lower_wires width n' gname' a') (lower_rhs_at width n' e)) ->
  groups_closed f width regs cells (lower_wires width n gname a) (lower_groups width n gname a).
Proof.
  intros width a. revert width.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros width n gname f regs cells Hdot Hnames Hcok Hunop Hwire Hnbinop Hnunop Hgt Hdf Hdisj Hdisjvr Hnn Hcl.
  - (* KWrite *) unfold lower_groups, lower_wires. cbn [lower_action].
    set (X := lower_expr width n e) in *. destruct X as [n1 [[cs rhs] ccl]] eqn:Ee. subst X. cbn [fst snd].
    unfold groups_closed. rewrite (find_in_cons_in reg rhs (cons (calyx_Conn (reg ++ ".write_en") (calyx_Const 1 1)) (cons (calyx_Conn (gname ++ "[done]") (calyx_Sig (reg ++ ".done"))) nil))). cbn.
    split; [| constructor].
    assert (Hrhs : rhs = lower_rhs_at width n e) by (unfold lower_rhs_at; rewrite Ee; reflexivity). rewrite Hrhs.
    assert (Hclw : closed_rhs f width regs cells (lower_wires width n gname (KWrite reg e)) (lower_rhs_at width n e)).
    { apply (Hcl (KWrite reg e) n gname ltac:(unfold sub_actions; cbn; auto) e). }
    unfold lower_wires in Hclw. cbn [lower_action] in Hclw. rewrite Ee in Hclw. cbn [fst snd] in Hclw. exact Hclw.
  - (* KAssign *) unfold lower_groups, lower_wires. cbn [lower_action].
    set (X := lower_expr width n e) in *. destruct X as [n1 [[cs rhs] ccl]] eqn:Ee. subst X. cbn [fst snd]. constructor.
  - (* KSeq *) unfold lower_groups, lower_wires. cbn [lower_action].
    set (Y := lower_action width n (gname ++ "a") a1) in *. destruct Y as [n1 [[w1 g1] c1]] eqn:Ea1. subst Y. cbn [fst snd].
    set (Z := lower_action width n1 (gname ++ "b") a2) in *. destruct Z as [n2 [[w2 g2] c2]] eqn:Ea2. subst Z. cbn [fst snd].
    simpl in Hcok. destruct Hcok as [Hcok1 Hcok2].
    assert (Hnb1 : forall v, In v (action_names a1) -> not_binop_name v) by (intros v Hv; apply (Hnbinop v (action_names_seq_l a1 a2 v Hv))).
    assert (Hnu1 : forall v, In v (action_names a1) -> not_unop_name v) by (intros v Hv; apply (Hnunop v (action_names_seq_l a1 a2 v Hv))).
    assert (Hnb2 : forall v, In v (action_names a2) -> not_binop_name v) by (intros v Hv; apply (Hnbinop v (action_names_seq_r a1 a2 v Hv))).
    assert (Hnu2 : forall v, In v (action_names a2) -> not_unop_name v) by (intros v Hv; apply (Hnunop v (action_names_seq_r a1 a2 v Hv))).
    assert (Hwire1 : forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") by (intros v Hv; apply (Hwire v (action_vars_seq_l a1 a2 v Hv))).
    assert (Hwire2 : forall v, In v (action_vars a2) -> cell_prim v cells = Some "std_wire") by (intros v Hv; apply (Hwire v (action_vars_seq_r a1 a2 v Hv))).
    assert (Hdisjvr1 : forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) by (intros v Hv Hv'; apply (Hdisjvr v (action_regs_seq_l a1 a2 v Hv)); apply (action_vars_seq_l a1 a2 v Hv')).
    assert (Hdisjvr2 : forall v, In v (action_regs a2) -> ~ In v (action_vars a2)) by (intros v Hv Hv'; apply (Hdisjvr v (action_regs_seq_r a1 a2 v Hv)); apply (action_vars_seq_r a1 a2 v Hv')).
    assert (Hnn1 : forall v, In v (action_names a1) -> v <> "") by (intros v Hv; apply (Hnn v (action_names_seq_l a1 a2 v Hv))).
    assert (Hnn2 : forall v, In v (action_names a2) -> v <> "") by (intros v Hv; apply (Hnn v (action_names_seq_r a1 a2 v Hv))).
    assert (Hdf1 : forall v, In v (action_names a1) -> dot_free v = true) by (intros v Hv; apply (Hdf v (action_names_seq_l a1 a2 v Hv))).
    assert (Hdf2 : forall v, In v (action_names a2) -> dot_free v = true) by (intros v Hv; apply (Hdf v (action_names_seq_r a1 a2 v Hv))).
    apply (proj2 (groups_closed_app f width regs cells (w2 ++ w1) g1 g2)). split.
    + assert (Hw1e : lower_wires width n (gname ++ "a") a1 = w1) by (unfold lower_wires; cbn [lower_action]; rewrite Ea1; reflexivity).
      assert (Hw2e : lower_wires width n1 (gname ++ "b") a2 = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ea2; reflexivity).
      assert (Hg1e : lower_groups width n (gname ++ "a") a1 = g1) by (unfold lower_groups; cbn [lower_action]; rewrite Ea1; reflexivity).
      rewrite <- Hw2e, <- Hw1e. rewrite (lower_wires_gname_irr width n1 (gname ++ "b") (gname ++ "a") a2). pose proof (f_equal fst Ea1) as Hfst. cbn [fst] in Hfst. rewrite <- Hfst. rewrite <- Hg1e.
      apply (groups_closed_a1_ext f width regs cells a1 a2 n (gname ++ "a") Hdot Hnames Hcok1 Hunop Hwire1 Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdf2 Hnn2 (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_seq_l a1 a2 v Hv) (sub_actions_in_seq_r a1 a2 (KAssign lhs0 e0) Hin)) Hdisjvr1 Hnn1 (lower_groups width n (gname ++ "a") a1) (fun rhs H => match H with ex_intro _ n' (ex_intro _ e (conj Heq (conj Hmem (conj Hmemv (conj Hmemvr (conj Hmemr (conj Hlb Hctr))))))) => a1_rhs_port_of_strong width (fst (lower_action width n (gname ++ "a") a1)) rhs a1 n' e Heq Hnb1 Hnu1 Hmem Hmemv Hmemvr Hmemr Hctr end) (lower_groups_find_in_lower_rhs_at width n (gname ++ "a") a1)).
      apply (IHa1 width n (gname ++ "a") f regs cells Hdot Hnames Hcok1 Hunop Hwire1 Hnb1 Hnu1 Hgt Hdf1 (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_seq_l a1 a2 v Hv) (sub_actions_in_seq_l a1 a2 (KAssign lhs0 e0) Hin)) Hdisjvr1 Hnn1 (fun a' n' gname' Hina' e0 => Hcl a' n' gname' (sub_actions_in_seq_l a1 a2 a' Hina') e0)).
    + assert (Hw2e : lower_wires width n1 (gname ++ "b") a2 = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ea2; reflexivity).
      assert (Hw1e2 : lower_wires width n (gname ++ "a") a1 = w1) by (unfold lower_wires; cbn [lower_action]; rewrite Ea1; reflexivity).
      assert (Hg2e : lower_groups width n1 (gname ++ "b") a2 = g2) by (unfold lower_groups; cbn [lower_action]; rewrite Ea2; reflexivity).
      rewrite <- Hw2e, <- Hw1e2.
      rewrite (lower_wires_gname_irr width n1 (gname ++ "b") (gname ++ "a") a2).
      pose proof (f_equal fst Ea1) as Hfst1. cbn [fst] in Hfst1. rewrite <- Hfst1.
      apply (groups_closed_a2_append f width regs cells a1 a2 n (gname ++ "a") n2 Hdot Hnames (action_cells_ok_gname_irr width a2 (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") (gname ++ "a") cells Hcok2) Hunop Hwire2 Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdf1 Hnn1 (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_seq_r a1 a2 v Hv) (sub_actions_in_seq_l a1 a2 (KAssign lhs0 e0) Hin)) Hdisjvr2 Hnn2).
      * rewrite Hfst1. pose proof (f_equal fst Ea2) as Hfst2. cbn [fst] in Hfst2. rewrite (lower_action_fst_gname_irr width n1 (gname ++ "a") (gname ++ "b") a2). rewrite Hfst2. reflexivity.
      * intros rhs [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. rewrite Hfst1 in *. split; [apply (a1_rhs_port_of_strong width n2 rhs a2 n' e Heq Hnb2 Hnu2 Hmem Hmemv Hmemvr Hmemr Hctr) | apply (a2_rhs_port_not_lower_of_strong width n1 rhs a2 n' e Heq Hnb2 Hnu2 Hmem Hlb)].
      * intros g0 conns reg rhs Hin F. rewrite <- Hg2e in Hin. pose proof (lower_groups_find_in_lower_rhs_at width n1 (gname ++ "b") a2 g0 conns reg rhs Hin F) as Hr. destruct Hr as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. rewrite <- Hfst1 in Hlb. rewrite (f_equal fst Ea2) in Hctr. cbn [fst] in Hctr. exists n', e. split; [exact Heq | split; [exact Hmem | split; [exact Hmemv | split; [exact Hmemvr | split; [exact Hmemr | split; [exact Hlb | exact Hctr]]]]]].
      * rewrite Hfst1. rewrite (lower_wires2_gname_irr width n1 (gname ++ "a") (gname ++ "b") a2). rewrite <- Hg2e.
        apply (IHa2 width n1 (gname ++ "b") f regs cells Hdot Hnames ltac:(pose proof (f_equal fst Ea1) as Hfst_cok2; cbn [fst] in Hfst_cok2; rewrite Hfst_cok2 in Hcok2; exact Hcok2) Hunop Hwire2 Hnb2 Hnu2 Hgt Hdf2 (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_seq_r a1 a2 v Hv) (sub_actions_in_seq_r a1 a2 (KAssign lhs0 e0) Hin)) Hdisjvr2 Hnn2 (fun a' n' gname' Hina' e0 => Hcl a' n' gname' (sub_actions_in_seq_r a1 a2 a' Hina') e0)).
  - (* KIf *) unfold lower_groups, lower_wires. cbn [lower_action].
    destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    simpl in Hcok. destruct Hcok as [Hcok_c [Hcok_t Hcok_f]].
    assert (Hnbc : forall v, In v (expr_names c) -> not_binop_name v) by (intros v Hv; apply (Hnbinop v (action_names_if_c c tb fb v Hv))).
    assert (Hnuc : forall v, In v (expr_names c) -> not_unop_name v) by (intros v Hv; apply (Hnunop v (action_names_if_c c tb fb v Hv))).
    assert (Hnbt : forall v, In v (action_names tb) -> not_binop_name v) by (intros v Hv; apply (Hnbinop v (action_names_if_t c tb fb v Hv))).
    assert (Hnut : forall v, In v (action_names tb) -> not_unop_name v) by (intros v Hv; apply (Hnunop v (action_names_if_t c tb fb v Hv))).
    assert (Hnbf : forall v, In v (action_names fb) -> not_binop_name v) by (intros v Hv; apply (Hnbinop v (action_names_if_f c tb fb v Hv))).
    assert (Hnuf : forall v, In v (action_names fb) -> not_unop_name v) by (intros v Hv; apply (Hnunop v (action_names_if_f c tb fb v Hv))).
    assert (Hnb_skip : forall v, In v (action_names (KIf c tb KSkip)) -> not_binop_name v) by (intros v Hv; apply (Hnbinop v (action_names_KIf_Skip_mono c tb fb v Hv))).
    assert (Hnu_skip : forall v, In v (action_names (KIf c tb KSkip)) -> not_unop_name v) by (intros v Hv; apply (Hnunop v (action_names_KIf_Skip_mono c tb fb v Hv))).
    assert (Hwire_t : forall v, In v (action_vars tb) -> cell_prim v cells = Some "std_wire") by (intros v Hv; apply (Hwire v (action_vars_if_t c tb fb v Hv))).
    assert (Hwire_f : forall v, In v (action_vars fb) -> cell_prim v cells = Some "std_wire") by (intros v Hv; apply (Hwire v (action_vars_if_f c tb fb v Hv))).
    assert (Hwire_skip : forall v, In v (action_vars (KIf c tb KSkip)) -> cell_prim v cells = Some "std_wire") by (intros v Hv; apply (Hwire v (action_vars_KIf_Skip_mono c tb fb v Hv))).
    assert (Hdisjvr_t : forall v, In v (action_regs tb) -> ~ In v (action_vars tb)) by (intros v Hv Hv'; apply (Hdisjvr v (action_regs_if_t c tb fb v Hv)); apply (action_vars_if_t c tb fb v Hv')).
    assert (Hdisjvr_f : forall v, In v (action_regs fb) -> ~ In v (action_vars fb)) by (intros v Hv Hv'; apply (Hdisjvr v (action_regs_if_f c tb fb v Hv)); apply (action_vars_if_f c tb fb v Hv')).
    assert (Hdisjvr_skip : forall v, In v (action_regs (KIf c tb KSkip)) -> ~ In v (action_vars (KIf c tb KSkip))) by (intros v Hv Hv'; apply (Hdisjvr v (action_regs_KIf_Skip_mono c tb fb v Hv)); apply (action_vars_KIf_Skip_mono c tb fb v Hv')).
    assert (Hnn_t : forall v, In v (action_names tb) -> v <> "") by (intros v Hv; apply (Hnn v (action_names_if_t c tb fb v Hv))).
    assert (Hnn_f : forall v, In v (action_names fb) -> v <> "") by (intros v Hv; apply (Hnn v (action_names_if_f c tb fb v Hv))).
    assert (Hnn_skip : forall v, In v (action_names (KIf c tb KSkip)) -> v <> "") by (intros v Hv; apply (Hnn v (action_names_KIf_Skip_mono c tb fb v Hv))).
    assert (Hdf_t : forall v, In v (action_names tb) -> dot_free v = true) by (intros v Hv; apply (Hdf v (action_names_if_t c tb fb v Hv))).
    assert (Hdf_f : forall v, In v (action_names fb) -> dot_free v = true) by (intros v Hv; apply (Hdf v (action_names_if_f c tb fb v Hv))).
    assert (Hdf_skip : forall v, In v (action_names (KIf c tb KSkip)) -> dot_free v = true) by (intros v Hv; apply (Hdf v (action_names_KIf_Skip_mono c tb fb v Hv))).
    assert (Hdf_c : forall v, In v (expr_names c) -> dot_free v = true) by (intros v Hv; apply (Hdf v (action_names_if_c c tb fb v Hv))).
    assert (Hnn_c : forall v, In v (expr_names c) -> v <> "") by (intros v Hv; apply (Hnn v (action_names_if_c c tb fb v Hv))).
    apply (proj2 (groups_closed_app f width regs cells (gcond ++ (w1 ++ w2))%list g1 g2)). split.
    + assert (Hg1e : lower_groups width nc (gname ++ "t") tb = g1) by (unfold lower_groups; cbn [lower_action]; rewrite Et; reflexivity).
      assert (Hw1e : lower_wires width nc (gname ++ "t") tb = w1) by (unfold lower_wires; cbn [lower_action]; rewrite Et; reflexivity).
      assert (Hgc : gcond = lower_wires width n gname (KWrite "reg" c)) by (unfold lower_wires, lower_conns_at; cbn [lower_action]; rewrite Ec; reflexivity).
      assert (Hprep : groups_closed f width regs cells (gcond ++ w1) g1).
      { rewrite <- Hg1e, <- Hw1e.
        apply (groups_closed_a1_ext_two_sided f width regs cells tb nc (gname ++ "t") gcond nf Hdot Hnames ltac:(pose proof (f_equal fst Ec) as Hfst_cokt; cbn [fst] in Hfst_cokt; rewrite Hfst_cokt in Hcok_t; exact Hcok_t) Hunop Hwire_t Hnbt Hnut).
        - pose proof (f_equal fst Et) as Hft. cbn [fst] in Hft. rewrite Hft. pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hg. rewrite Ef in Hg. cbn [fst] in Hg. exact Hg.
        - intros p Hp Hnl. rewrite Hgc. apply (a2_ports_fresh_in_a1 width n gname (KWrite "reg" c) tb nf p).
          + cbn [lower_action]. rewrite Ec. cbn [fst]. pose proof (lower_action_counter_ge width nc (gname ++ "t") tb) as Hg1. rewrite Et in Hg1. cbn [fst] in Hg1. pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hg2. rewrite Ef in Hg2. cbn [fst] in Hg2. lia.
          + exact Hp.
          + cbn [lower_action fst snd]. rewrite Ec. cbn [fst]. exact Hnl.
        - intros p Hq. rewrite Hgc. apply (a2_conn_port_fresh width n gname (KWrite "reg" c) tb nf Hgt Hnbc Hnuc Hdf_c Hnn_c (fun v lhs0 e0 Hv Hin => match in_KAssign_KWrite_false "reg" c lhs0 e0 Hin with end) p). cbn [lower_action fst snd]. rewrite Ec. cbn [fst]. exact Hq.
        - exact Hdisjvr_t.
        - exact Hnn_t.
        - intros rhs [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. split; [apply (a1_rhs_port_of_strong width nf rhs tb n' e Heq Hnbt Hnut Hmem Hmemv Hmemvr Hmemr Hctr) | apply (a2_rhs_port_not_lower_of_strong width nc rhs tb n' e Heq Hnbt Hnut Hmem Hlb)].
        - intros g0 conns reg rhs Hin F. pose proof (lower_groups_find_in_lower_rhs_at width nc (gname ++ "t") tb g0 conns reg rhs Hin F) as Hr. destruct Hr as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. rewrite (f_equal fst Et) in Hctr. cbn [fst] in Hctr. pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hc. rewrite (f_equal fst Ef) in Hc. cbn [fst] in Hc. exists n', e. split; [exact Heq | split; [exact Hmem | split; [exact Hmemv | split; [exact Hmemvr | split; [exact Hmemr | split; [exact Hlb | exact (@Nat.le_trans (fst (lower_expr width n' e)) nt nf Hctr Hc)]]]]]].
        - apply (IHtb width nc (gname ++ "t") f regs cells Hdot Hnames ltac:(pose proof (f_equal fst Ec) as Hfst_cokt; cbn [fst] in Hfst_cokt; rewrite Hfst_cokt in Hcok_t; exact Hcok_t) Hunop Hwire_t Hnbt Hnut Hgt Hdf_t (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_if_t c tb fb v Hv) (sub_actions_in_if_l c tb fb (KAssign lhs0 e0) Hin)) Hdisjvr_t Hnn_t (fun a' n' gname' Hina' e0 => Hcl a' n' gname' (sub_actions_in_if_l c tb fb a' Hina') e0)).
      }
      assert (Hg1e2 : lower_groups width nc (gname ++ "t") tb = g1) by (unfold lower_groups; cbn [lower_action]; rewrite Et; reflexivity).
      rewrite <- Hg1e2.
      rewrite (app_assoc gcond w1 w2).
      assert (Hkif : lower_wires width n gname (KIf c tb KSkip) = (gcond ++ w1)%list) by (unfold lower_wires; cbn [lower_action]; rewrite Ec, Et; cbn [fst snd]; rewrite (app_nil_r w1); reflexivity).
      rewrite <- Hkif.
      assert (Hw2e2 : lower_wires width nt (gname ++ "f") fb = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ef; reflexivity).
      apply (groups_closed_wires_ext_a1 f width regs cells (KIf c tb KSkip) n gname w2 nt Hdot Hnames (conj Hcok_c (conj Hcok_t I)) Hunop Hwire_skip Hnb_skip Hnu_skip).
      * cbn [lower_action]. rewrite Ec, Et. cbn [fst]. reflexivity.
      * intros p Hp. rewrite <- Hw2e2. apply (lower_wires_Hmiss width nt (gname ++ "f") fb (KIf c tb KSkip) p (action_cells_std_wire_fresh_binop width nt fb Hnbf) Hnuf Hp).
      * intros p Hq. rewrite <- Hw2e2. apply (a1_conn_port_lower_wires_none width nt (gname ++ "f") (KIf c tb KSkip) fb Hgt Hnbf Hnuf Hdf_f Hnn_f (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_KIf_Skip_mono c tb fb v Hv) (sub_actions_in_if_r c tb fb (KAssign lhs0 e0) Hin)) p Hq).
      * exact Hdisjvr_skip.
      * exact Hnn_skip.
      * intros rhs [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. apply (a1_rhs_port_of_strong width nt rhs (KIf c tb KSkip) n' e Heq Hnb_skip Hnu_skip Hmem Hmemv Hmemvr Hmemr Hctr).
      * intros g0 conns reg rhs Hin F. pose proof (lower_groups_find_in_lower_rhs_at width nc (gname ++ "t") tb g0 conns reg rhs Hin F) as Hr. destruct Hr as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. rewrite (f_equal fst Et) in Hctr. cbn [fst] in Hctr. pose proof (lower_expr_counter_ge width n c) as Hnc. rewrite (f_equal fst Ec) in Hnc. cbn [fst] in Hnc. exists n', e. split; [exact Heq | split; [intros v Hv; apply (action_names_t_KIf_Skip c tb v (Hmem v Hv)) | split; [intros v Hv; apply (action_vars_t_KIf_Skip c tb v (Hmemv v Hv)) | split; [intros v Hv; apply (read_names_if_t c tb KSkip v (Hmemvr v Hv)) | split; [intros r Hr; apply (action_regs_t_KIf_Skip c tb r (Hmemr r Hr)) | split; [exact (@Nat.le_trans n nc n' Hnc Hlb) | exact Hctr]]]]]].
      * unfold lower_wires. cbn [lower_action]. rewrite Ec, Et. cbn [fst snd]. rewrite (app_nil_r w1). rewrite Hg1e2. exact Hprep.
    + assert (Hg2e : lower_groups width nt (gname ++ "f") fb = g2) by (unfold lower_groups; cbn [lower_action]; rewrite Ef; reflexivity).
      assert (Hw2e : lower_wires width nt (gname ++ "f") fb = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ef; reflexivity).
      assert (Hgcw1 : (gcond ++ w1)%list = lower_wires width n gname (KIf c tb KSkip)) by (unfold lower_wires; cbn [lower_action]; rewrite Ec, Et; cbn [fst snd]; rewrite (app_nil_r w1); reflexivity).
      rewrite <- Hg2e.
      rewrite (app_assoc gcond w1 w2).
      rewrite <- Hw2e.
      apply (groups_closed_a1_ext_two_sided f width regs cells fb nt (gname ++ "f") (gcond ++ w1)%list nf Hdot Hnames ltac:(pose proof (f_equal fst Ec) as Hfst_cokf; cbn [fst] in Hfst_cokf; rewrite Hfst_cokf in Hcok_f; pose proof (f_equal fst Et) as Hfst_cokf2; cbn [fst] in Hfst_cokf2; rewrite Hfst_cokf2 in Hcok_f; exact Hcok_f) Hunop Hwire_f Hnbf Hnuf).
      * pose proof (f_equal fst Ef) as Hff. cbn [fst] in Hff. rewrite Hff. reflexivity.
      * intros p Hp Hnl. rewrite Hgcw1. apply (a2_ports_fresh_in_a1 width n gname (KIf c tb KSkip) fb nf p).
        { cbn [lower_action]; rewrite Ec, Et; cbn [fst]. pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hg. rewrite Ef in Hg. cbn [fst] in Hg. lia. }
        { exact Hp. }
        { cbn [lower_action fst snd]. rewrite Ec, Et. cbn [fst snd]. exact Hnl. }
      * intros p Hq. rewrite Hgcw1. apply (a2_conn_port_fresh width n gname (KIf c tb KSkip) fb nf Hgt Hnb_skip Hnu_skip Hdf_skip Hnn_skip (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_if_f c tb fb v Hv) (sub_actions_in_if_l c tb fb (KAssign lhs0 e0) (in_KAssign_KIf_KSkip_lt c tb lhs0 e0 Hin))) p). cbn [lower_action fst snd]. rewrite Ec, Et. cbn [fst]. exact Hq.
      * exact Hdisjvr_f.
      * exact Hnn_f.
      * intros rhs [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. split; [apply (a1_rhs_port_of_strong width nf rhs fb n' e Heq Hnbf Hnuf Hmem Hmemv Hmemvr Hmemr Hctr) | apply (a2_rhs_port_not_lower_of_strong width nt rhs fb n' e Heq Hnbf Hnuf Hmem Hlb)].
      * intros g0 conns reg rhs Hin F. pose proof (lower_groups_find_in_lower_rhs_at width nt (gname ++ "f") fb g0 conns reg rhs Hin F) as Hr. destruct Hr as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. rewrite (f_equal fst Ef) in Hctr. cbn [fst] in Hctr. exists n', e. split; [exact Heq | split; [exact Hmem | split; [exact Hmemv | split; [exact Hmemvr | split; [exact Hmemr | split; [exact Hlb | exact Hctr]]]]]].
      * apply (IHfb width nt (gname ++ "f") f regs cells Hdot Hnames ltac:(pose proof (f_equal fst Ec) as Hfst_cokf; cbn [fst] in Hfst_cokf; rewrite Hfst_cokf in Hcok_f; pose proof (f_equal fst Et) as Hfst_cokf2; cbn [fst] in Hfst_cokf2; rewrite Hfst_cokf2 in Hcok_f; exact Hcok_f) Hunop Hwire_f Hnbf Hnuf Hgt Hdf_f (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_if_f c tb fb v Hv) (sub_actions_in_if_r c tb fb (KAssign lhs0 e0) Hin)) Hdisjvr_f Hnn_f (fun a' n' gname' Hina' e0 => Hcl a' n' gname' (sub_actions_in_if_r c tb fb a' Hina') e0)).

  - (* KSkip *) unfold lower_groups, lower_wires. cbn [lower_action]. constructor.
  - (* KUnsupported *) unfold lower_groups, lower_wires. cbn [lower_action]. constructor.
Qed.

Lemma conds_of_lower_control_lower_rhs_at : forall width a n gname cond,
  In cond (conds_of (lower_control width n gname a)) ->
  exists n' e, cond = lower_rhs_at width n' e /\ (forall v, In v (expr_names e) -> In v (action_names a)) /\ (forall v, In v (expr_vars e) -> In v (action_vars a)) /\ (forall v, In v (expr_vars e) -> In v (read_names a)) /\ (forall r, In r (expr_regs e) -> In r (action_regs a)) /\ n <= n' /\ fst (lower_expr width n' e) <= fst (lower_action width n gname a).
Proof.
  intros width a. induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros n gname cond Hc.
  - unfold lower_control in Hc. cbn [lower_action] in Hc. set (X := lower_expr width n e) in Hc. destruct X as [n1 [[cs rhs] ccl]] eqn:Ee. subst X. cbn [conds_of flat_map] in Hc. exfalso; exact Hc.
  - unfold lower_control in Hc. cbn [lower_action] in Hc. set (X := lower_expr width n e) in Hc. destruct X as [n1 [[cs rhs] ccl]] eqn:Ee. subst X. cbn [conds_of flat_map] in Hc. exfalso; exact Hc.
  - unfold lower_control in Hc. cbn [lower_action] in Hc. set (Y := lower_action width n (gname ++ "a") a1) in Hc. destruct Y as [n1 [[w1 g1] c1]] eqn:Ea1. subst Y. set (Z := lower_action width n1 (gname ++ "b") a2) in Hc. destruct Z as [n2 [[w2 g2] c2]] eqn:Ea2. subst Z. cbn [conds_of fst snd flat_map seq_steps] in Hc. rewrite (flat_map_app conds_of (seq_steps c1) (seq_steps c2)) in Hc. apply in_app_or in Hc. destruct Hc as [Hc | Hc].
    + assert (Hc1 : lower_control width n (gname ++ "a") a1 = c1) by (unfold lower_control; cbn [lower_action]; rewrite Ea1; reflexivity). rewrite <- (conds_of_seq_steps c1) in Hc. rewrite <- Hc1 in Hc. destruct (IHa1 n (gname ++ "a") cond Hc) as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. exists n', e. split; [exact Heq | split; [intros v Hv; apply (action_names_seq_l a1 a2 v (Hmem v Hv)) | split; [intros v Hv; apply (action_vars_seq_l a1 a2 v (Hmemv v Hv)) | split; [intros v Hv; apply (read_names_seq_l a1 a2 v (Hmemvr v Hv)) | split; [intros r Hr; apply (action_regs_seq_l a1 a2 r (Hmemr r Hr)) | split; [exact Hlb | cbn [lower_action fst snd]; rewrite Ea1, Ea2; cbn [fst]; rewrite (f_equal fst Ea1) in Hctr; cbn [fst] in Hctr; pose proof (lower_action_counter_ge width n1 (gname ++ "b") a2) as Hc2; rewrite (f_equal fst Ea2) in Hc2; cbn [fst] in Hc2; exact (@Nat.le_trans (fst (lower_expr width n' e)) n1 n2 Hctr Hc2)]]]]]].
    + assert (Hc2 : lower_control width n1 (gname ++ "b") a2 = c2) by (unfold lower_control; cbn [lower_action]; rewrite Ea2; reflexivity). rewrite <- (conds_of_seq_steps c2) in Hc. rewrite <- Hc2 in Hc. destruct (IHa2 n1 (gname ++ "b") cond Hc) as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. exists n', e. split; [exact Heq | split; [intros v Hv; apply (action_names_seq_r a1 a2 v (Hmem v Hv)) | split; [intros v Hv; apply (action_vars_seq_r a1 a2 v (Hmemv v Hv)) | split; [intros v Hv; apply (read_names_seq_r a1 a2 v (Hmemvr v Hv)) | split; [intros r Hr; apply (action_regs_seq_r a1 a2 r (Hmemr r Hr)) | split; [pose proof (lower_action_counter_ge width n (gname ++ "a") a1) as Hn1; rewrite (f_equal fst Ea1) in Hn1; cbn [fst] in Hn1; exact (@Nat.le_trans n n1 n' Hn1 Hlb) | cbn [lower_action fst snd]; rewrite Ea1, Ea2; cbn [fst snd]; rewrite (f_equal fst Ea2) in Hctr; cbn [fst] in Hctr; exact Hctr]]]]]].
  - unfold lower_control in Hc. cbn [lower_action] in Hc. set (Xc := lower_expr width n c) in Hc. destruct Xc as [nc [[gcond crhs] ccells]] eqn:Ec. subst Xc. set (Yt := lower_action width nc (gname ++ "t") tb) in Hc. destruct Yt as [nt [[w1 g1] c1]] eqn:Et. subst Yt. set (Yf := lower_action width nt (gname ++ "f") fb) in Hc. destruct Yf as [nf [[w2 g2] c2]] eqn:Ef. subst Yf. cbn [conds_of fst snd flat_map seq_steps] in Hc. destruct Hc as [Hc | Hc].
    + subst cond. assert (Hcrhs : crhs = lower_rhs_at width n c) by (unfold lower_rhs_at; rewrite Ec; reflexivity). rewrite Hcrhs. exists n, c. split; [reflexivity | split; [intros v Hv; apply (action_names_if_c c tb fb v Hv) | split; [intros v Hv; apply (action_vars_if_c c tb fb v Hv) | split; [intros v Hv; apply (read_names_if_c c tb fb v (expr_vars_in_expr_names c v Hv)) | split; [intros r Hr; apply (action_regs_if_c c tb fb r Hr) | split; [lia | cbn [lower_action fst snd]; rewrite Ec, Et, Ef; cbn [fst]; pose proof (lower_action_counter_ge width nc (gname ++ "t") tb) as Ht; rewrite (f_equal fst Et) in Ht; cbn [fst] in Ht; pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hf; rewrite (f_equal fst Ef) in Hf; cbn [fst] in Hf; exact (@Nat.le_trans nc nt nf Ht Hf)]]]]]].
    + apply in_app_or in Hc. destruct Hc as [Hc | Hc].
      * assert (Hct : lower_control width nc (gname ++ "t") tb = c1) by (unfold lower_control; cbn [lower_action]; rewrite Et; reflexivity). rewrite <- Hct in Hc. destruct (IHtb nc (gname ++ "t") cond Hc) as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. exists n', e. split; [exact Heq | split; [intros v Hv; apply (action_names_if_t c tb fb v (Hmem v Hv)) | split; [intros v Hv; apply (action_vars_if_t c tb fb v (Hmemv v Hv)) | split; [intros v Hv; apply (read_names_if_t c tb fb v (Hmemvr v Hv)) | split; [intros r Hr; apply (action_regs_if_t c tb fb r (Hmemr r Hr)) | split; [pose proof (lower_expr_counter_ge width n c) as Hnc; rewrite (f_equal fst Ec) in Hnc; cbn [fst] in Hnc; exact (@Nat.le_trans n nc n' Hnc Hlb) | cbn [lower_action fst snd]; rewrite Ec, Et, Ef; cbn [fst]; rewrite (f_equal fst Et) in Hctr; cbn [fst] in Hctr; pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hf2; rewrite (f_equal fst Ef) in Hf2; cbn [fst] in Hf2; exact (@Nat.le_trans (fst (lower_expr width n' e)) nt nf Hctr Hf2)]]]]]].
      * assert (Hcf : lower_control width nt (gname ++ "f") fb = c2) by (unfold lower_control; cbn [lower_action]; rewrite Ef; reflexivity). rewrite <- Hcf in Hc. destruct (IHfb nt (gname ++ "f") cond Hc) as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. exists n', e. split; [exact Heq | split; [intros v Hv; apply (action_names_if_f c tb fb v (Hmem v Hv)) | split; [intros v Hv; apply (action_vars_if_f c tb fb v (Hmemv v Hv)) | split; [intros v Hv; apply (read_names_if_f c tb fb v (Hmemvr v Hv)) | split; [intros r Hr; apply (action_regs_if_f c tb fb r (Hmemr r Hr)) | split; [pose proof (lower_expr_counter_ge width n c) as Hnc; rewrite (f_equal fst Ec) in Hnc; cbn [fst] in Hnc; pose proof (lower_action_counter_ge width nc (gname ++ "t") tb) as Hnt; rewrite (f_equal fst Et) in Hnt; cbn [fst] in Hnt; exact (@Nat.le_trans n nt n' (@Nat.le_trans n nc nt Hnc Hnt) Hlb) | cbn [lower_action fst snd]; rewrite Ec, Et, Ef; cbn [fst snd]; rewrite (f_equal fst Ef) in Hctr; cbn [fst] in Hctr; exact Hctr]]]]]].
  - unfold lower_control in Hc. cbn [conds_of flat_map] in Hc. exfalso; exact Hc.
  - unfold lower_control in Hc. cbn [conds_of flat_map] in Hc. exfalso; exact Hc.
Qed.

Lemma lower_control_conds_closed : forall width a n gname f regs cells,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  0 < width ->
  (forall v, In v (action_names a) -> dot_free v = true) ->
  (forall v lhs e, In v (read_names a) -> In (KAssign lhs e) (sub_actions a) -> lhs <> v) ->
  (forall v, In v (action_regs a) -> ~ In v (action_vars a)) ->
  (forall v, In v (action_names a) -> v <> "") ->
  (forall a' n' gname', In a' (sub_actions a) -> forall e, closed_rhs f width regs cells (lower_wires width n' gname' a') (lower_rhs_at width n' e)) ->
  forall cond, In cond (conds_of (lower_control width n gname a)) -> closed_rhs f width regs cells (lower_wires width n gname a) cond.
Proof.
  intros width a. revert width.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros width n gname f regs cells Hdot Hnames Hcok Hunop Hwire Hnbinop Hnunop Hgt Hdf Hdisj Hdisjvr Hnn Hcl.
  - unfold lower_control in *. cbn [lower_action] in *. set (X := lower_expr width n e) in *. destruct X as [n1 [[cs rhs] ccl]] eqn:Ee. subst X. cbn [conds_of flat_map] in *. intros cond Hc. exfalso; exact Hc.
  - unfold lower_control in *. cbn [lower_action] in *. set (X := lower_expr width n e) in *. destruct X as [n1 [[cs rhs] ccl]] eqn:Ee. subst X. cbn [conds_of flat_map] in *. intros cond Hc. exfalso; exact Hc.
  - set (Y := lower_action width n (gname ++ "a") a1) in *. destruct Y as [n1 [[w1 g1] c1]] eqn:Ea1. subst Y. cbn [fst snd].
    set (Z := lower_action width n1 (gname ++ "b") a2) in *. destruct Z as [n2 [[w2 g2] c2]] eqn:Ea2. subst Z. cbn [fst snd].
    simpl in Hcok. destruct Hcok as [Hcok1 Hcok2].
    assert (Hnb1 : forall v, In v (action_names a1) -> not_binop_name v) by (intros v Hv; apply (Hnbinop v (action_names_seq_l a1 a2 v Hv))).
    assert (Hnu1 : forall v, In v (action_names a1) -> not_unop_name v) by (intros v Hv; apply (Hnunop v (action_names_seq_l a1 a2 v Hv))).
    assert (Hnb2 : forall v, In v (action_names a2) -> not_binop_name v) by (intros v Hv; apply (Hnbinop v (action_names_seq_r a1 a2 v Hv))).
    assert (Hnu2 : forall v, In v (action_names a2) -> not_unop_name v) by (intros v Hv; apply (Hnunop v (action_names_seq_r a1 a2 v Hv))).
    assert (Hwire1 : forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") by (intros v Hv; apply (Hwire v (action_vars_seq_l a1 a2 v Hv))).
    assert (Hwire2 : forall v, In v (action_vars a2) -> cell_prim v cells = Some "std_wire") by (intros v Hv; apply (Hwire v (action_vars_seq_r a1 a2 v Hv))).
    assert (Hdisjvr1 : forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) by (intros v Hv Hv'; apply (Hdisjvr v (action_regs_seq_l a1 a2 v Hv)); apply (action_vars_seq_l a1 a2 v Hv')).
    assert (Hdisjvr2 : forall v, In v (action_regs a2) -> ~ In v (action_vars a2)) by (intros v Hv Hv'; apply (Hdisjvr v (action_regs_seq_r a1 a2 v Hv)); apply (action_vars_seq_r a1 a2 v Hv')).
    assert (Hnn1 : forall v, In v (action_names a1) -> v <> "") by (intros v Hv; apply (Hnn v (action_names_seq_l a1 a2 v Hv))).
    assert (Hnn2 : forall v, In v (action_names a2) -> v <> "") by (intros v Hv; apply (Hnn v (action_names_seq_r a1 a2 v Hv))).
    assert (Hdf1 : forall v, In v (action_names a1) -> dot_free v = true) by (intros v Hv; apply (Hdf v (action_names_seq_l a1 a2 v Hv))).
    assert (Hdf2 : forall v, In v (action_names a2) -> dot_free v = true) by (intros v Hv; apply (Hdf v (action_names_seq_r a1 a2 v Hv))).
    intros cond Hc. unfold lower_control in Hc. cbn [lower_action] in Hc. rewrite Ea1, Ea2 in Hc. cbn [conds_of fst snd flat_map seq_steps] in Hc.
    assert (Hwk : lower_wires width n gname (KSeq a1 a2) = (w2 ++ w1)%list) by (unfold lower_wires; cbn [lower_action]; rewrite Ea1, Ea2; reflexivity). rewrite Hwk.
    rewrite (flat_map_app conds_of (seq_steps c1) (seq_steps c2)) in Hc. apply in_app_or in Hc. destruct Hc as [Hc | Hc].
    + rewrite <- (conds_of_seq_steps c1) in Hc.
      assert (Hc1 : lower_control width n (gname ++ "a") a1 = c1) by (unfold lower_control; cbn [lower_action]; rewrite Ea1; reflexivity).
      rewrite <- Hc1 in Hc.
      specialize (IHa1 width n (gname ++ "a") f regs cells Hdot Hnames Hcok1 Hunop Hwire1 Hnb1 Hnu1 Hgt Hdf1 (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_seq_l a1 a2 v Hv) (sub_actions_in_seq_l a1 a2 (KAssign lhs0 e0) Hin)) Hdisjvr1 Hnn1 (fun a' n' gname' Hina' e0 => Hcl a' n' gname' (sub_actions_in_seq_l a1 a2 a' Hina') e0) cond Hc).
      assert (Hw1e : lower_wires width n (gname ++ "a") a1 = w1) by (unfold lower_wires; cbn [lower_action]; rewrite Ea1; reflexivity).
      assert (Hw2e : lower_wires width n1 (gname ++ "b") a2 = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ea2; reflexivity).
      rewrite <- Hw1e. rewrite <- Hw2e.
      rewrite (lower_wires_gname_irr width n1 (gname ++ "b") (gname ++ "a") a2).
      pose proof (f_equal fst Ea1) as Hfst. cbn [fst] in Hfst. rewrite <- Hfst.
      apply (proj1 (closed_rhs_a1_ext f width regs cells a1 a2 n (gname ++ "a") Hdot Hnames Hcok1 Hunop Hwire1 Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdf2 Hnn2 (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_seq_l a1 a2 v Hv) (sub_actions_in_seq_r a1 a2 (KAssign lhs0 e0) Hin)) Hdisjvr1 Hnn1) cond (a1_rhs_port_of_strong4 width cond a1 n (gname ++ "a") Hnb1 Hnu1 (conds_of_lower_control_lower_rhs_at width a1 n (gname ++ "a") cond Hc)) IHa1).
    + rewrite <- (conds_of_seq_steps c2) in Hc.
      assert (Hc2 : lower_control width n1 (gname ++ "b") a2 = c2) by (unfold lower_control; cbn [lower_action]; rewrite Ea2; reflexivity).
      rewrite <- Hc2 in Hc.
      specialize (IHa2 width n1 (gname ++ "b") f regs cells Hdot Hnames ltac:(pose proof (f_equal fst Ea1) as Hfst_cok2; cbn [fst] in Hfst_cok2; rewrite Hfst_cok2 in Hcok2; exact Hcok2) Hunop Hwire2 Hnb2 Hnu2 Hgt Hdf2 (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_seq_r a1 a2 v Hv) (sub_actions_in_seq_r a1 a2 (KAssign lhs0 e0) Hin)) Hdisjvr2 Hnn2 (fun a' n' gname' Hina' e0 => Hcl a' n' gname' (sub_actions_in_seq_r a1 a2 a' Hina') e0) cond Hc).
      assert (Hw2e : lower_wires width n1 (gname ++ "b") a2 = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ea2; reflexivity).
      assert (Hw1e2 : lower_wires width n (gname ++ "a") a1 = w1) by (unfold lower_wires; cbn [lower_action]; rewrite Ea1; reflexivity).
      rewrite <- Hw2e. rewrite <- Hw1e2.
      rewrite (lower_wires_gname_irr width n1 (gname ++ "b") (gname ++ "a") a2).
      pose proof (f_equal fst Ea1) as Hfst1. cbn [fst] in Hfst1. rewrite <- Hfst1.
      assert (Prh2 : a1_rhs_port a2 n2 (rhs_port cond) /\ ~ a1_lower_port (fst (lower_action width n (gname ++ "a") a1)) (rhs_port cond)).
      { destruct (conds_of_lower_control_lower_rhs_at width a2 n1 (gname ++ "b") cond Hc) as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. rewrite (f_equal fst Ea2) in Hctr. cbn [fst] in Hctr. split; [apply (a1_rhs_port_of_strong width n2 cond a2 n' e Heq Hnb2 Hnu2 Hmem Hmemv Hmemvr Hmemr Hctr) | rewrite Hfst1; apply (a2_rhs_port_not_lower_of_strong width n1 cond a2 n' e Heq Hnb2 Hnu2 Hmem Hlb)]. }
      apply (proj1 (closed_rhs_a2_append f width regs cells a1 a2 n (gname ++ "a") n2 Hdot Hnames (action_cells_ok_gname_irr width a2 (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") (gname ++ "a") cells Hcok2) Hunop Hwire2 Hnb1 Hnu1 Hnb2 Hnu2 Hgt Hdf1 Hnn1 (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_seq_r a1 a2 v Hv) (sub_actions_in_seq_l a1 a2 (KAssign lhs0 e0) Hin)) Hdisjvr2 Hnn2 ltac:(rewrite Hfst1; pose proof (f_equal fst Ea2) as Hfst2; cbn [fst] in Hfst2; rewrite (lower_action_fst_gname_irr width n1 (gname ++ "a") (gname ++ "b") a2); rewrite Hfst2; reflexivity)) cond Prh2).
      rewrite Hfst1. rewrite (lower_wires2_gname_irr width n1 (gname ++ "a") (gname ++ "b") a2). exact IHa2.
  - set (Xc := lower_expr width n c) in *. destruct Xc as [nc [[gcond crhs] ccells]] eqn:Ec. subst Xc. cbn [fst snd].
    set (Yt := lower_action width nc (gname ++ "t") tb) in *. destruct Yt as [nt [[w1 g1] c1]] eqn:Et. subst Yt. cbn [fst snd].
    set (Yf := lower_action width nt (gname ++ "f") fb) in *. destruct Yf as [nf [[w2 g2] c2]] eqn:Ef. subst Yf. cbn [fst snd].
    simpl in Hcok. destruct Hcok as [Hcok_c [Hcok_t Hcok_f]].
    assert (Hnbc : forall v, In v (expr_names c) -> not_binop_name v) by (intros v Hv; apply (Hnbinop v (action_names_if_c c tb fb v Hv))).
    assert (Hnuc : forall v, In v (expr_names c) -> not_unop_name v) by (intros v Hv; apply (Hnunop v (action_names_if_c c tb fb v Hv))).
    assert (Hnbt : forall v, In v (action_names tb) -> not_binop_name v) by (intros v Hv; apply (Hnbinop v (action_names_if_t c tb fb v Hv))).
    assert (Hnut : forall v, In v (action_names tb) -> not_unop_name v) by (intros v Hv; apply (Hnunop v (action_names_if_t c tb fb v Hv))).
    assert (Hnbf : forall v, In v (action_names fb) -> not_binop_name v) by (intros v Hv; apply (Hnbinop v (action_names_if_f c tb fb v Hv))).
    assert (Hnuf : forall v, In v (action_names fb) -> not_unop_name v) by (intros v Hv; apply (Hnunop v (action_names_if_f c tb fb v Hv))).
    assert (Hnb_skip : forall v, In v (action_names (KIf c tb KSkip)) -> not_binop_name v) by (intros v Hv; apply (Hnbinop v (action_names_KIf_Skip_mono c tb fb v Hv))).
    assert (Hnu_skip : forall v, In v (action_names (KIf c tb KSkip)) -> not_unop_name v) by (intros v Hv; apply (Hnunop v (action_names_KIf_Skip_mono c tb fb v Hv))).
    assert (Hwire_t : forall v, In v (action_vars tb) -> cell_prim v cells = Some "std_wire") by (intros v Hv; apply (Hwire v (action_vars_if_t c tb fb v Hv))).
    assert (Hwire_f : forall v, In v (action_vars fb) -> cell_prim v cells = Some "std_wire") by (intros v Hv; apply (Hwire v (action_vars_if_f c tb fb v Hv))).
    assert (Hwire_skip : forall v, In v (action_vars (KIf c tb KSkip)) -> cell_prim v cells = Some "std_wire") by (intros v Hv; apply (Hwire v (action_vars_KIf_Skip_mono c tb fb v Hv))).
    assert (Hdisjvr_t : forall v, In v (action_regs tb) -> ~ In v (action_vars tb)) by (intros v Hv Hv'; apply (Hdisjvr v (action_regs_if_t c tb fb v Hv)); apply (action_vars_if_t c tb fb v Hv')).
    assert (Hdisjvr_f : forall v, In v (action_regs fb) -> ~ In v (action_vars fb)) by (intros v Hv Hv'; apply (Hdisjvr v (action_regs_if_f c tb fb v Hv)); apply (action_vars_if_f c tb fb v Hv')).
    assert (Hdisjvr_skip : forall v, In v (action_regs (KIf c tb KSkip)) -> ~ In v (action_vars (KIf c tb KSkip))) by (intros v Hv Hv'; apply (Hdisjvr v (action_regs_KIf_Skip_mono c tb fb v Hv)); apply (action_vars_KIf_Skip_mono c tb fb v Hv')).
    assert (Hnn_t : forall v, In v (action_names tb) -> v <> "") by (intros v Hv; apply (Hnn v (action_names_if_t c tb fb v Hv))).
    assert (Hnn_f : forall v, In v (action_names fb) -> v <> "") by (intros v Hv; apply (Hnn v (action_names_if_f c tb fb v Hv))).
    assert (Hnn_skip : forall v, In v (action_names (KIf c tb KSkip)) -> v <> "") by (intros v Hv; apply (Hnn v (action_names_KIf_Skip_mono c tb fb v Hv))).
    assert (Hdf_t : forall v, In v (action_names tb) -> dot_free v = true) by (intros v Hv; apply (Hdf v (action_names_if_t c tb fb v Hv))).
    assert (Hdf_f : forall v, In v (action_names fb) -> dot_free v = true) by (intros v Hv; apply (Hdf v (action_names_if_f c tb fb v Hv))).
    assert (Hdf_skip : forall v, In v (action_names (KIf c tb KSkip)) -> dot_free v = true) by (intros v Hv; apply (Hdf v (action_names_KIf_Skip_mono c tb fb v Hv))).
    assert (Hdf_c : forall v, In v (expr_names c) -> dot_free v = true) by (intros v Hv; apply (Hdf v (action_names_if_c c tb fb v Hv))).
    assert (Hnn_c : forall v, In v (expr_names c) -> v <> "") by (intros v Hv; apply (Hnn v (action_names_if_c c tb fb v Hv))).
    intros cond Hc. unfold lower_control in Hc. cbn [lower_action] in Hc. rewrite Ec, Et, Ef in Hc. cbn [conds_of fst snd flat_map seq_steps] in Hc.
    assert (Hwkif : lower_wires width n gname (KIf c tb fb) = (gcond ++ (w1 ++ w2))%list) by (unfold lower_wires; cbn [lower_action]; rewrite Ec, Et, Ef; reflexivity). rewrite Hwkif.
    destruct Hc as [Hc | Hc].
    + subst cond. assert (Hcrhs : lower_rhs_at width n c = crhs) by (unfold lower_rhs_at; rewrite Ec; reflexivity). rewrite <- Hcrhs.
      rewrite <- Hwkif. apply (Hcl (KIf c tb fb) n gname (or_introl eq_refl) c).
    + apply in_app_or in Hc. destruct Hc as [Hc | Hc].
      * assert (Hct : lower_control width nc (gname ++ "t") tb = c1) by (unfold lower_control; cbn [lower_action]; rewrite Et; reflexivity).
        rewrite <- Hct in Hc.
        specialize (IHtb width nc (gname ++ "t") f regs cells Hdot Hnames ltac:(pose proof (f_equal fst Ec) as Hfst_cokt; cbn [fst] in Hfst_cokt; rewrite Hfst_cokt in Hcok_t; exact Hcok_t) Hunop Hwire_t Hnbt Hnut Hgt Hdf_t (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_if_t c tb fb v Hv) (sub_actions_in_if_l c tb fb (KAssign lhs0 e0) Hin)) Hdisjvr_t Hnn_t (fun a' n' gname' Hina' e0 => Hcl a' n' gname' (sub_actions_in_if_l c tb fb a' Hina') e0) cond Hc).
        assert (Hwt : lower_wires width nc (gname ++ "t") tb = w1) by (unfold lower_wires; cbn [lower_action]; rewrite Et; reflexivity).
        assert (Hgc : gcond = lower_wires width n gname (KWrite "reg" c)) by (unfold lower_wires, lower_conns_at; cbn [lower_action]; rewrite Ec; reflexivity).
        (* step 1: prepend gcond *)
        assert (Hprep : closed_rhs f width regs cells (gcond ++ w1)%list cond).
        { rewrite <- Hwt.
          assert (Prh3 : a1_rhs_port tb nf (rhs_port cond) /\ ~ a1_lower_port nc (rhs_port cond)).
          { destruct (conds_of_lower_control_lower_rhs_at width tb nc (gname ++ "t") cond Hc) as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. rewrite (f_equal fst Et) in Hctr. cbn [fst] in Hctr. pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hnf. rewrite (f_equal fst Ef) in Hnf. cbn [fst] in Hnf. split; [apply (a1_rhs_port_of_strong width nf cond tb n' e Heq Hnbt Hnut Hmem Hmemv Hmemvr Hmemr (@Nat.le_trans (fst (lower_expr width n' e)) nt nf Hctr Hnf)) | apply (a2_rhs_port_not_lower_of_strong width nc cond tb n' e Heq Hnbt Hnut Hmem Hlb)]. }
          destruct (closed_rhs_a1_ext_two_sided f width regs cells tb nc (gname ++ "t") gcond nf Hdot Hnames ltac:(pose proof (f_equal fst Ec) as Hfst_cokt; cbn [fst] in Hfst_cokt; rewrite Hfst_cokt in Hcok_t; exact Hcok_t) Hunop Hwire_t Hnbt Hnut ltac:(pose proof (f_equal fst Et) as Hft; cbn [fst] in Hft; rewrite Hft; pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hg; rewrite Ef in Hg; cbn [fst] in Hg; exact Hg) ltac:(intros p Hp Hnl; rewrite Hgc; apply (a1_rhs_port_lower_wires2_none width n gname (KWrite "reg" c) tb nf p Hp)) ltac:(intros p Hq; rewrite Hgc; apply (a2_conn_port_fresh width n gname (KWrite "reg" c) tb nf Hgt Hnbc Hnuc Hdf_c Hnn_c (fun v lhs0 e0 Hv Hin => match in_KAssign_KWrite_false "reg" c lhs0 e0 Hin with end) p); cbn [lower_action fst snd]; rewrite Ec; cbn [fst]; exact Hq) Hdisjvr_t Hnn_t) as [Crhs Cport].
          apply (Crhs cond Prh3 IHtb).
        }
        (* step 2: append w2 *)
        rewrite (app_assoc gcond w1 w2).
        assert (Hkif : lower_wires width n gname (KIf c tb KSkip) = (gcond ++ w1)%list) by (unfold lower_wires; cbn [lower_action]; rewrite Ec, Et; cbn [fst snd]; rewrite (app_nil_r w1); reflexivity).
        rewrite <- Hkif.
        assert (Hw2e3 : lower_wires width nt (gname ++ "f") fb = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ef; reflexivity).
        rewrite <- Hw2e3.
        rewrite <- Hkif in Hprep.
        assert (Prh4 : a1_rhs_port (KIf c tb KSkip) nt (rhs_port cond)).
        { destruct (conds_of_lower_control_lower_rhs_at width tb nc (gname ++ "t") cond Hc) as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. rewrite (f_equal fst Et) in Hctr. cbn [fst] in Hctr. apply (a1_rhs_port_of_strong width nt cond (KIf c tb KSkip) n' e Heq Hnb_skip Hnu_skip (fun v Hv => action_names_t_KIf_Skip c tb v (Hmem v Hv)) (fun v Hv => action_vars_t_KIf_Skip c tb v (Hmemv v Hv)) (fun v Hv => read_names_if_t c tb KSkip v (Hmemvr v Hv)) (fun r Hr => action_regs_t_KIf_Skip c tb r (Hmemr r Hr)) Hctr). }
        apply (proj1 (closed_rhs_a1_prepend_arb f width regs cells (KIf c tb KSkip) n gname (lower_wires width nt (gname ++ "f") fb) nt Hdot Hnames (conj Hcok_c (conj Hcok_t I)) Hunop Hwire_skip Hnb_skip Hnu_skip ltac:(cbn [lower_action]; rewrite Ec, Et; cbn [fst]; reflexivity) ltac:(intros p Hp; apply (a1_rhs_port_lower_wires2_none width nt (gname ++ "f") fb (KIf c tb KSkip) nt p Hp)) ltac:(intros p Hq; apply (a1_conn_port_lower_wires_none width nt (gname ++ "f") (KIf c tb KSkip) fb Hgt Hnbf Hnuf Hdf_f Hnn_f (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_KIf_Skip_mono c tb fb v Hv) (sub_actions_in_if_r c tb fb (KAssign lhs0 e0) Hin)) p Hq)) Hdisjvr_skip Hnn_skip) cond Prh4 Hprep).
      * assert (Hcf : lower_control width nt (gname ++ "f") fb = c2) by (unfold lower_control; cbn [lower_action]; rewrite Ef; reflexivity).
        rewrite <- Hcf in Hc.
        specialize (IHfb width nt (gname ++ "f") f regs cells Hdot Hnames ltac:(pose proof (f_equal fst Ec) as Hfst_cokf; cbn [fst] in Hfst_cokf; rewrite Hfst_cokf in Hcok_f; pose proof (f_equal fst Et) as Hfst_cokf2; cbn [fst] in Hfst_cokf2; rewrite Hfst_cokf2 in Hcok_f; exact Hcok_f) Hunop Hwire_f Hnbf Hnuf Hgt Hdf_f (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_if_f c tb fb v Hv) (sub_actions_in_if_r c tb fb (KAssign lhs0 e0) Hin)) Hdisjvr_f Hnn_f (fun a' n' gname' Hina' e0 => Hcl a' n' gname' (sub_actions_in_if_r c tb fb a' Hina') e0) cond Hc).
        assert (Hwf : lower_wires width nt (gname ++ "f") fb = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ef; reflexivity).
        rewrite (app_assoc gcond w1 w2). rewrite <- Hwf.
        assert (Hgcw1 : (gcond ++ w1)%list = lower_wires2 width n gname (KIf c tb KSkip)) by (unfold lower_wires2; cbn [lower_action]; rewrite Ec, Et; cbn [fst snd]; rewrite (app_nil_r w1); reflexivity).
        assert (Prh5 : a1_rhs_port fb nf (rhs_port cond) /\ ~ a1_lower_port nt (rhs_port cond)).
        { destruct (conds_of_lower_control_lower_rhs_at width fb nt (gname ++ "f") cond Hc) as [n' [e [Heq [Hmem [Hmemv [Hmemvr [Hmemr [Hlb Hctr]]]]]]]]. rewrite (f_equal fst Ef) in Hctr. cbn [fst] in Hctr. split; [apply (a1_rhs_port_of_strong width nf cond fb n' e Heq Hnbf Hnuf Hmem Hmemv Hmemvr Hmemr Hctr) | apply (a2_rhs_port_not_lower_of_strong width nt cond fb n' e Heq Hnbf Hnuf Hmem Hlb)]. }
        apply (proj1 (closed_rhs_a1_ext_two_sided f width regs cells fb nt (gname ++ "f") (gcond ++ w1)%list nf Hdot Hnames ltac:(pose proof (f_equal fst Ec) as Hfst_cokf; cbn [fst] in Hfst_cokf; rewrite Hfst_cokf in Hcok_f; pose proof (f_equal fst Et) as Hfst_cokf2; cbn [fst] in Hfst_cokf2; rewrite Hfst_cokf2 in Hcok_f; exact Hcok_f) Hunop Hwire_f Hnbf Hnuf ltac:(pose proof (f_equal fst Ef) as Hff; cbn [fst] in Hff; rewrite Hff; reflexivity) ltac:(intros p Hp Hnl; rewrite Hgcw1; apply (a1_rhs_port_lower_wires2_none width n gname (KIf c tb KSkip) fb nf p Hp)) ltac:(intros p Hq; rewrite Hgcw1; apply (a2_conn_port_fresh width n gname (KIf c tb KSkip) fb nf Hgt Hnb_skip Hnu_skip Hdf_skip Hnn_skip (fun v lhs0 e0 Hv Hin => Hdisj v lhs0 e0 (read_names_if_f c tb fb v Hv) (sub_actions_in_if_l c tb fb (KAssign lhs0 e0) (in_KAssign_KIf_KSkip_lt c tb lhs0 e0 Hin))) p); cbn [lower_action fst snd]; rewrite Ec, Et; cbn [fst snd]; exact Hq) Hdisjvr_f Hnn_f) cond Prh5 IHfb).
  - unfold lower_control in *. cbn [conds_of flat_map] in *. intros cond Hc. exfalso; exact Hc.
  - unfold lower_control in *. cbn [conds_of flat_map] in *. intros cond Hc. exfalso; exact Hc.
Qed.

Lemma lower_control_closed_depth2 : forall width a n gname f regs cells,
  cells_dot_free cells = true ->
  (forall n0 p w, In (calyx_Cell n0 p w) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  action_cells_ok width a n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall v, In v (action_vars a) -> cell_prim v cells = Some "std_wire") ->
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  0 < width ->
  (forall v, In v (action_names a) -> dot_free v = true) ->
  (forall v lhs e, In v (read_names a) -> In (KAssign lhs e) (sub_actions a) -> lhs <> v) ->
  (forall v, In v (action_regs a) -> ~ In v (action_vars a)) ->
  (forall v, In v (action_names a) -> v <> "") ->
  (forall a' n' gname', In a' (sub_actions a) -> forall e, closed_rhs f width regs cells (lower_wires width n' gname' a') (lower_rhs_at width n' e)) ->
  control_closed_depth2 (fuel_depth (lower_control width n gname a)) f width regs cells (lower_wires width n gname a) (lower_groups width n gname a) (lower_control width n gname a).
Proof.
  intros width a n gname f regs cells Hdot Hnames Hcok Hunop Hwire Hnbinop Hnunop Hgt Hdf Hdisj Hdisjvr Hnn Hcl.
  assert (Hgc : groups_closed f width regs cells (lower_wires width n gname a) (lower_groups width n gname a)).
  { apply (lower_groups_closed width a n gname f regs cells Hdot Hnames Hcok Hunop Hwire Hnbinop Hnunop Hgt Hdf Hdisj Hdisjvr Hnn Hcl). }
  assert (Hrhs : forall cond, In cond (conds_of (lower_control width n gname a)) -> closed_rhs f width regs cells (lower_wires width n gname a) cond).
  { apply (lower_control_conds_closed width a n gname f regs cells Hdot Hnames Hcok Hunop Hwire Hnbinop Hnunop Hgt Hdf Hdisj Hdisjvr Hnn Hcl). }
  set (Pctl := fun c => forall wires groups, groups_closed f width regs cells wires groups -> (forall cond, In cond (conds_of c) -> closed_rhs f width regs cells wires cond) -> control_closed_depth2 (fuel_depth c) f width regs cells wires groups c).
  refine (calyx_control_rec Pctl _ _ _ (lower_control width n gname a) (lower_wires width n gname a) (lower_groups width n gname a) Hgc Hrhs).
  - (* Seq *) intros steps H wires groups Hgc0 Hrhs0. unfold Pctl in H. cbn [fuel_depth]. simpl. apply Forall_forall. intros s Hs.
    apply (ccd_mono_up (fuel_depth s) (list_fuel steps) f width regs cells wires groups s); [exact (fuel_depth_in_list_fuel steps s Hs) | apply (H s Hs wires groups Hgc0); intros cond Hc; apply (Hrhs0 cond); cbn [conds_of flat_map seq_steps fst snd]; exact (proj2 (in_flat_map conds_of steps cond) (ex_intro (fun x => In x steps /\ In cond (conds_of x)) s (conj Hs Hc)))].
  - (* Enable *) intros gr wires groups Hgc0 Hrhs0. cbn [fuel_depth]. simpl. exact Hgc0.
  - (* If *) intros cond tb fb Htb Hfb wires groups Hgc0 Hrhs0. unfold Pctl in Htb, Hfb. cbn [fuel_depth]. simpl.
    split; [| split].
    + apply (Hrhs0 cond). cbn [conds_of flat_map seq_steps fst snd]. left. reflexivity.
    + apply (ccd_mono_up (fuel_depth tb) (Nat.max (fuel_depth tb) (fuel_depth fb)) f width regs cells wires groups tb); [lia | apply (Htb wires groups Hgc0); intros cond' Hc'; apply (Hrhs0 cond'); cbn [conds_of flat_map seq_steps fst snd]; apply in_cons; apply in_or_app; left; exact Hc'].
    + apply (ccd_mono_up (fuel_depth fb) (Nat.max (fuel_depth tb) (fuel_depth fb)) f width regs cells wires groups fb); [lia | apply (Hfb wires groups Hgc0); intros cond' Hc'; apply (Hrhs0 cond'); cbn [conds_of flat_map seq_steps fst snd]; apply in_cons; apply in_or_app; right; exact Hc'].
Qed.

(* Fixed-wires variants: `closed_rhs` is over a single fixed wire list `w` (the whole
   design's wires).  The premise is scoped to the ACTUAL groups/conditions of the
   lowering (not `forall n' e`), so it is satisfiable.  No per-sub-action
   recursion/lifting is needed. *)
Lemma lower_groups_closed_full : forall width a n gname f regs cells w,
  (forall g conns reg rhs, In (calyx_Group g conns) (lower_groups width n gname a) -> find_in conns = Some (reg, rhs) -> closed_rhs f width regs cells w rhs) ->
  groups_closed f width regs cells w (lower_groups width n gname a).
Proof.
  intros width a. revert width. induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | | what]; intros width n gname f regs cells w Hcl; unfold lower_groups; cbn [lower_action fst snd].
  - (* KWrite *) destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    unfold groups_closed. rewrite (find_in_cons_in reg rhs (cons (calyx_Conn (reg ++ ".write_en") (calyx_Const 1 1)) (cons (calyx_Conn (gname ++ "[done]") (calyx_Sig (reg ++ ".done"))) nil))). cbn.
    split; [| constructor].
    set (conns := calyx_Conn (reg ++ ".in") rhs :: calyx_Conn (reg ++ ".write_en") (calyx_Const 1 1) :: calyx_Conn (gname ++ "[done]") (calyx_Sig (reg ++ ".done")) :: nil).
    assert (Hin : In (calyx_Group gname conns) (lower_groups width n gname (KWrite reg e))).
    { unfold lower_groups. cbn [lower_action]. rewrite Ee. cbn [fst snd]. unfold conns. simpl. left. reflexivity. }
    assert (Hf : find_in conns = Some (reg, rhs)) by (unfold conns; rewrite (find_in_cons_in reg rhs (calyx_Conn (reg ++ ".write_en") (calyx_Const 1 1) :: calyx_Conn (gname ++ "[done]") (calyx_Sig (reg ++ ".done")) :: nil)); reflexivity).
    apply (Hcl gname conns reg rhs Hin Hf).
  - (* KAssign *) destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. constructor.
  - (* KSeq *) destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd].
    assert (Hg_seq : lower_groups width n gname (KSeq a1 a2) = (g1 ++ g2)%list).
    { unfold lower_groups. cbn [lower_action fst snd]. rewrite Ea1, Ea2. cbn [fst snd]. reflexivity. }
    apply (proj2 (groups_closed_app f width regs cells w g1 g2)). split.
    + assert (Hcl1 : forall g conns reg0 rhs0, In (calyx_Group g conns) g1 -> find_in conns = Some (reg0, rhs0) -> closed_rhs f width regs cells w rhs0).
      { intros g conns reg0 rhs0 Hin1 Hf. apply (Hcl g conns reg0 rhs0); [rewrite Hg_seq; apply in_app_iff; left; exact Hin1 | exact Hf]. }
      assert (Hg1 : lower_groups width n (gname ++ "a") a1 = g1) by (unfold lower_groups; cbn [lower_action]; rewrite Ea1; reflexivity). rewrite <- Hg1. rewrite <- Hg1 in Hcl1. apply (IHa1 width n (gname ++ "a") f regs cells w Hcl1).
    + assert (Hcl2 : forall g conns reg0 rhs0, In (calyx_Group g conns) g2 -> find_in conns = Some (reg0, rhs0) -> closed_rhs f width regs cells w rhs0).
      { intros g conns reg0 rhs0 Hin2 Hf. apply (Hcl g conns reg0 rhs0); [rewrite Hg_seq; apply in_app_iff; right; exact Hin2 | exact Hf]. }
      assert (Hg2 : lower_groups width n1 (gname ++ "b") a2 = g2) by (unfold lower_groups; cbn [lower_action]; rewrite Ea2; reflexivity). rewrite <- Hg2. rewrite <- Hg2 in Hcl2. apply (IHa2 width n1 (gname ++ "b") f regs cells w Hcl2).
  - (* KIf *) destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    assert (Hgif : lower_groups width n gname (KIf c tb fb) = (g1 ++ g2)%list).
    { unfold lower_groups. cbn [lower_action fst snd]. rewrite Ec, Et, Ef. cbn [fst snd]. reflexivity. }
    apply (proj2 (groups_closed_app f width regs cells w g1 g2)). split.
    + assert (Hcl1 : forall g conns reg0 rhs0, In (calyx_Group g conns) g1 -> find_in conns = Some (reg0, rhs0) -> closed_rhs f width regs cells w rhs0).
      { intros g conns reg0 rhs0 Hin1 Hf. apply (Hcl g conns reg0 rhs0); [rewrite Hgif; apply in_app_iff; left; exact Hin1 | exact Hf]. }
      assert (Hg1 : lower_groups width nc (gname ++ "t") tb = g1) by (unfold lower_groups; cbn [lower_action]; rewrite Et; reflexivity). rewrite <- Hg1. rewrite <- Hg1 in Hcl1. apply (IHtb width nc (gname ++ "t") f regs cells w Hcl1).
    + assert (Hcl2 : forall g conns reg0 rhs0, In (calyx_Group g conns) g2 -> find_in conns = Some (reg0, rhs0) -> closed_rhs f width regs cells w rhs0).
      { intros g conns reg0 rhs0 Hin2 Hf. apply (Hcl g conns reg0 rhs0); [rewrite Hgif; apply in_app_iff; right; exact Hin2 | exact Hf]. }
      assert (Hg2 : lower_groups width nt (gname ++ "f") fb = g2) by (unfold lower_groups; cbn [lower_action]; rewrite Ef; reflexivity). rewrite <- Hg2. rewrite <- Hg2 in Hcl2. apply (IHfb width nt (gname ++ "f") f regs cells w Hcl2).
  - (* KSkip *) constructor.
  - (* KUnsupported *) constructor.
Qed.

Lemma lower_control_closed_depth2_full : forall width a n gname f regs cells w,
  (forall g conns reg rhs, In (calyx_Group g conns) (lower_groups width n gname a) -> find_in conns = Some (reg, rhs) -> closed_rhs f width regs cells w rhs) ->
  (forall cond, In cond (conds_of (lower_control width n gname a)) -> closed_rhs f width regs cells w cond) ->
  control_closed_depth2 (fuel_depth (lower_control width n gname a)) f width regs cells w (lower_groups width n gname a) (lower_control width n gname a).
Proof.
  intros width a n gname f regs cells w Hclg Hclc.
  assert (Hgc : groups_closed f width regs cells w (lower_groups width n gname a)).
  { apply (lower_groups_closed_full width a n gname f regs cells w Hclg). }
  set (Pctl := fun c => forall wires groups, groups_closed f width regs cells wires groups -> (forall cond, In cond (conds_of c) -> closed_rhs f width regs cells wires cond) -> control_closed_depth2 (fuel_depth c) f width regs cells wires groups c).
  refine (calyx_control_rec Pctl _ _ _ (lower_control width n gname a) w (lower_groups width n gname a) Hgc Hclc).
  - (* Seq *) intros steps H wires groups Hgc0 Hrhs0. unfold Pctl in H. cbn [fuel_depth]. simpl. apply Forall_forall. intros s Hs.
    apply (ccd_mono_up (fuel_depth s) (list_fuel steps) f width regs cells wires groups s); [exact (fuel_depth_in_list_fuel steps s Hs) | apply (H s Hs wires groups Hgc0); intros cond Hc; apply (Hrhs0 cond); cbn [conds_of flat_map seq_steps fst snd]; exact (proj2 (in_flat_map conds_of steps cond) (ex_intro (fun x => In x steps /\ In cond (conds_of x)) s (conj Hs Hc)))].
  - (* Enable *) intros gr wires groups Hgc0 Hrhs0. cbn [fuel_depth]. simpl. exact Hgc0.
  - (* If *) intros cond tb fb Htb Hfb wires groups Hgc0 Hrhs0. unfold Pctl in Htb, Hfb. cbn [fuel_depth]. simpl.
    split; [| split].
    + apply (Hrhs0 cond). cbn [conds_of flat_map seq_steps fst snd]. left. reflexivity.
    + apply (ccd_mono_up (fuel_depth tb) (Nat.max (fuel_depth tb) (fuel_depth fb)) f width regs cells wires groups tb); [lia | apply (Htb wires groups Hgc0); intros cond' Hc'; apply (Hrhs0 cond'); cbn [conds_of flat_map seq_steps fst snd]; apply in_cons; apply in_or_app; left; exact Hc'].
    + apply (ccd_mono_up (fuel_depth fb) (Nat.max (fuel_depth tb) (fuel_depth fb)) f width regs cells wires groups fb); [lia | apply (Hfb wires groups Hgc0); intros cond' Hc'; apply (Hrhs0 cond'); cbn [conds_of flat_map seq_steps fst snd]; apply in_cons; apply in_or_app; right; exact Hc'].
Qed.


(* The KAssign leaf's `.in` wire: connects `lhs.in` to `lower_rhs_at width n e`. *)
Lemma lower_wires_kassign_leaf_in : forall width n gname lhs e,
  not_unop_name lhs ->
  wire_lookup (lhs ++ ".in") (lower_wires width n gname (KAssign lhs e)) = Some (lower_rhs_at width n e).
Proof.
  intros width n gname lhs e Hnu. unfold lower_wires. cbn [lower_action fst snd].
  destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
  rewrite (wire_lookup_app (lhs ++ ".in") cs (calyx_Conn (lhs ++ ".in") rhs :: nil)).
  rewrite <- (lower_conns_at_Ee width n e n1 cs rhs ccl Ee).
  rewrite (lower_conns_wire_fresh lhs width n e Hnu). cbn.
  rewrite (string_eqb_refl (lhs ++ ".in")). cbn.
  rewrite <- (lower_rhs_at_Ee width n e n1 cs rhs ccl Ee). reflexivity.
Qed.
