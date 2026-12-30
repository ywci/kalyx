(*! Kalyx | Well-formedness of the lowering (induction, not reflexivity) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCalyxAst KalyxSource KalyxCore.

(* A (non-comb) group is well-formed iff its [done] hole is driven. *)
Definition group_has_done (g : calyx_group) : Prop :=
  match g with
  | calyx_Group name conns => exists rhs, In (calyx_Conn (String.append name "[done]") rhs) conns
  | calyx_CombGroup _ _ => True
  end.

(* The group names a control tree enables. *)
Fixpoint control_enables (c : calyx_control) : list string :=
  match c with
  | calyx_Seq steps => List.concat (List.map control_enables steps)
  | calyx_Enable g => cons g nil
  | calyx_If _ tb fb => List.app (control_enables tb) (control_enables fb)
  end.

Definition group_names (gs : list calyx_group) : list string :=
  List.map (fun g => match g with
    | calyx_Group n _ | calyx_CombGroup n _ => n
    end) gs.

Lemma control_enables_seq_steps : forall (c : calyx_control),
  List.concat (List.map control_enables (seq_steps c)) = control_enables c.
Proof. destruct c; simpl; try rewrite app_nil_r; reflexivity. Qed.

Lemma control_enables_seq_flatten : forall (c1 c2 : calyx_control),
  control_enables (calyx_Seq (List.app (seq_steps c1) (seq_steps c2))) =
  List.app (control_enables c1) (control_enables c2).
Proof.
  intros c1 c2. simpl.
  rewrite map_app, concat_app.
  rewrite (control_enables_seq_steps c1), (control_enables_seq_steps c2).
  reflexivity.
Qed.

Lemma control_enables_if : forall (cond : calyx_rhs) (tb fb : calyx_control),
  control_enables (calyx_If cond tb fb) = List.app (control_enables tb) (control_enables fb).
Proof. reflexivity. Qed.

Lemma group_names_app : forall (g1 g2 : list calyx_group),
  group_names (List.app g1 g2) = List.app (group_names g1) (group_names g2).
Proof. intros. unfold group_names. apply map_app. Qed.

Lemma lower_action_groups_done : forall (width n : nat) (gname : string) (a : k_action),
  Forall group_has_done (let '(_, (_, gs, _)) := lower_action width n gname a in gs).
Proof.
  intros width n gname a. revert n gname.
  induction a; intros n gname; simpl.
  - (* KWrite *)
    destruct (lower_expr width n e) as [n1 [[cs rhs] _]].
    constructor; [ | constructor ].
    unfold group_has_done. eexists.
    simpl; auto with datatypes.
  - (* KAssign *)
    destruct (lower_expr width n e) as [n1 [[cs rhs] _]]. constructor.
  - (* KSeq *)
    destruct (lower_action width n (String.append gname "a") a1) as [n1 [[w1 g1] c1]] eqn:H1.
    destruct (lower_action width n1 (String.append gname "b") a2) as [n2 [[w2 g2] c2]] eqn:H2.
    apply Forall_app; split.
    + specialize (IHa1 n (String.append gname "a")); rewrite H1 in IHa1; simpl in IHa1; exact IHa1.
    + specialize (IHa2 n1 (String.append gname "b")); rewrite H2 in IHa2; simpl in IHa2; exact IHa2.
  - (* KIf *)
    destruct (lower_expr width n cond) as [n1 [[cs rhs] _]].
    destruct (lower_action width n1 (String.append gname "t") a1) as [n2 [[w1 g1] c1]] eqn:H1.
    destruct (lower_action width n2 (String.append gname "f") a2) as [n3 [[w2 g2] c2]] eqn:H2.
    apply Forall_app; split.
    + specialize (IHa1 n1 (String.append gname "t")); rewrite H1 in IHa1; simpl in IHa1; exact IHa1.
    + specialize (IHa2 n2 (String.append gname "f")); rewrite H2 in IHa2; simpl in IHa2; exact IHa2.
  - (* KMemWrite *)
    constructor.
  - (* KSkip *)
    constructor.
  - (* KUnsupported *)
    constructor.
Qed.

Lemma lower_action_control_declared : forall (width n : nat) (gname : string) (a : k_action) (g : string),
  In g (control_enables (let '(_, (_, _, c)) := lower_action width n gname a in c)) ->
  In g (group_names (let '(_, (_, gs, _)) := lower_action width n gname a in gs)).
Proof.
  intros width n gname a g. revert n gname g.
  induction a; intros n gname g; simpl.
  - (* KWrite *)
    destruct (lower_expr width n e) as [n1 [[cs rhs] _]].
    simpl. intros H; exact H.
  - (* KAssign *)
    destruct (lower_expr width n e) as [n1 [[cs rhs] _]].
    simpl. intros H; inversion H.
  - (* KSeq *)
    destruct (lower_action width n (String.append gname "a") a1) as [n1 [[w1 g1] c1]] eqn:H1.
    destruct (lower_action width n1 (String.append gname "b") a2) as [n2 [[w2 g2] c2]] eqn:H2.
    specialize (IHa1 n (String.append gname "a") g); rewrite H1 in IHa1; simpl in IHa1.
    specialize (IHa2 n1 (String.append gname "b") g); rewrite H2 in IHa2; simpl in IHa2.
    rewrite control_enables_seq_flatten, group_names_app.
    intros HIn. apply in_app_iff in HIn. destruct HIn as [HIn1 | HIn2].
    + apply in_app_iff; left. apply IHa1; exact HIn1.
    + apply in_app_iff; right. apply IHa2; exact HIn2.
  - (* KIf *)
    destruct (lower_expr width n cond) as [n1 [[cs rhs] _]].
    destruct (lower_action width n1 (String.append gname "t") a1) as [n2 [[w1 g1] c1]] eqn:H1.
    destruct (lower_action width n2 (String.append gname "f") a2) as [n3 [[w2 g2] c2]] eqn:H2.
    specialize (IHa1 n1 (String.append gname "t") g); rewrite H1 in IHa1; simpl in IHa1.
    specialize (IHa2 n2 (String.append gname "f") g); rewrite H2 in IHa2; simpl in IHa2.
    rewrite control_enables_if, group_names_app.
    intros HIn. apply in_app_iff in HIn. destruct HIn as [HIn1 | HIn2].
    + apply in_app_iff; left. apply IHa1; exact HIn1.
    + apply in_app_iff; right. apply IHa2; exact HIn2.
  - (* KMemWrite *)
    simpl. intros H; inversion H.
  - (* KSkip *)
    simpl. intros H; inversion H.
  - (* KUnsupported *)
    simpl. intros H; inversion H.
Qed.
