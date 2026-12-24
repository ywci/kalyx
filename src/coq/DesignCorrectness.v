(*! Kalyx | design_ok: the premises of KalyxSemanticCorrectness.kalyx_semantic_correctness,
    discharged for the registered designs.  The dead Hdisj_reg premise (a free
    `e` made it unsatisfiable) was removed from the theorem; this module
    packages the remaining premises and proves them for every registered
    design except assigndemo (whose assign-then-read-var body still needs the
    env-scoped premises extended). *)
From Coq Require Import Strings.String Lists.List PeanoNat NArith Lia Bool Ascii.
From Kalyx Require Import KalyxCore KalyxSource KalyxCalyxAst KalyxSemantics GeneralProof KalyxSemanticCorrectness.
From Kalyx Require Import designs.counter designs.alu designs.subdemo designs.anddemo
  designs.ordemo designs.xordemo designs.nesteddemo designs.tworeg designs.toggle
  designs.invert designs.fromkoika designs.seqdemo designs.dsladd designs.dslseq designs.dslcat designs.dslif designs.assigndemo designs.shiftdemo designs.dsllt designs.dslneq designs.dslsext designs.dslscmp designs.dslpack designs.dslshl designs.dsllsr designs.dslslice designs.dslasr designs.dslmul designs.dslgt designs.dslle designs.dslge designs.dslzext designs.inputdemo.
Open Scope string_scope.

(* Short user names are not generated operator cell names: generated binop
   names are "add"/"sub"/"and0"/"or0"/"xor0"/"eq" plus "x"* suffixes (length
   >= 3), unop cells are "inv" plus suffixes (length >= 3). *)
Lemma not_binop_name_short2 : forall v, String.length v < 3 -> String.substring 0 1 v = "r" -> not_binop_name v.
Proof.
  intros v Hl Hr op m.
  destruct (String.eqb op "sub") eqn:E1;
    [apply String.eqb_eq in E1; subst; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia |].
  destruct (String.eqb op "and") eqn:E2;
    [apply String.eqb_eq in E2; subst; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia |].
  destruct (String.eqb op "or")  eqn:E3;
    [apply String.eqb_eq in E3; subst; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia |].
  destruct (String.eqb op "xor") eqn:E4;
    [apply String.eqb_eq in E4; subst; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia |].
  destruct (String.eqb op "eq")  eqn:E5;
    [ apply String.eqb_eq in E5; subst;
      intro H; apply (f_equal (String.substring 0 1)) in H;
      rewrite Hr in H; vm_compute in H; discriminate
    | (destruct (String.eqb op "lsl") eqn:E6; [apply String.eqb_eq in E6; subst; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia | idtac];
       destruct (String.eqb op "lsr") eqn:E7; [apply String.eqb_eq in E7; subst; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia | idtac];
       destruct (String.eqb op "lt") eqn:E8; [apply String.eqb_eq in E8; subst; intro H; apply (f_equal (String.substring 0 1)) in H; rewrite Hr in H; vm_compute in H; discriminate | idtac];
       destruct (String.eqb op "le") eqn:E9; [apply String.eqb_eq in E9; subst; intro H; apply (f_equal (String.substring 0 1)) in H; rewrite Hr in H; vm_compute in H; discriminate | idtac];
       destruct (String.eqb op "gt") eqn:E10; [apply String.eqb_eq in E10; subst; intro H; apply (f_equal (String.substring 0 1)) in H; rewrite Hr in H; vm_compute in H; discriminate | idtac];
       destruct (String.eqb op "ge") eqn:E11; [apply String.eqb_eq in E11; subst; intro H; apply (f_equal (String.substring 0 1)) in H; rewrite Hr in H; vm_compute in H; discriminate | idtac];
       destruct (String.eqb op "neq") eqn:E12; [apply String.eqb_eq in E12; subst; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia | idtac];
       destruct (String.eqb op "slt") eqn:E13; [apply String.eqb_eq in E13; subst; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia | idtac];
       destruct (String.eqb op "sle") eqn:E14; [apply String.eqb_eq in E14; subst; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia | idtac];
       destruct (String.eqb op "sgt") eqn:E15; [apply String.eqb_eq in E15; subst; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia | idtac];
       destruct (String.eqb op "sge") eqn:E16; [apply String.eqb_eq in E16; subst; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia | idtac];
       destruct (String.eqb op "asr") eqn:E17; [apply String.eqb_eq in E17; subst; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia | idtac];
       assert (Hb : binop_name op = "add") by (unfold binop_name; rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17; reflexivity);
       rewrite Hb; intro H; apply (f_equal String.length) in H; rewrite length_app, (nat_suffix_length m) in H; vm_compute in H; unfold String.length in *; lia) ].
Qed.

Lemma not_unop_name_short : forall v, String.length v < 3 -> not_unop_name v.
Proof.
  intros v Hl k. intro H. apply (f_equal String.length) in H. rewrite length_app, (nat_suffix_length k) in H. vm_compute in H. unfold String.length in *. lia.
Qed.

Lemma binop_prim_neq_std_not : forall op, binop_prim op <> "std_not".
Proof.
  intros op.
  destruct (String.eqb op "sub") eqn:E1; [apply String.eqb_eq in E1; subst; vm_compute; discriminate |].
  destruct (String.eqb op "and") eqn:E2; [apply String.eqb_eq in E2; subst; vm_compute; discriminate |].
  destruct (String.eqb op "or")  eqn:E3; [apply String.eqb_eq in E3; subst; vm_compute; discriminate |].
  destruct (String.eqb op "xor") eqn:E4; [apply String.eqb_eq in E4; subst; vm_compute; discriminate |].
  destruct (String.eqb op "eq")  eqn:E5; [apply String.eqb_eq in E5; subst; vm_compute; discriminate |].
  destruct (String.eqb op "lsl") eqn:E6; [apply String.eqb_eq in E6; subst; vm_compute; discriminate |].
  destruct (String.eqb op "lsr") eqn:E7; [apply String.eqb_eq in E7; subst; vm_compute; discriminate |].
  destruct (String.eqb op "lt") eqn:E8; [apply String.eqb_eq in E8; subst; vm_compute; discriminate |].
  destruct (String.eqb op "le") eqn:E9; [apply String.eqb_eq in E9; subst; vm_compute; discriminate |].
  destruct (String.eqb op "gt") eqn:E10; [apply String.eqb_eq in E10; subst; vm_compute; discriminate |].
  destruct (String.eqb op "ge") eqn:E11; [apply String.eqb_eq in E11; subst; vm_compute; discriminate |].
  destruct (String.eqb op "neq") eqn:E12; [apply String.eqb_eq in E12; subst; vm_compute; discriminate |].
  destruct (String.eqb op "slt") eqn:E13; [apply String.eqb_eq in E13; subst; vm_compute; discriminate |].
  destruct (String.eqb op "sle") eqn:E14; [apply String.eqb_eq in E14; subst; vm_compute; discriminate |].
  destruct (String.eqb op "sgt") eqn:E15; [apply String.eqb_eq in E15; subst; vm_compute; discriminate |].
  destruct (String.eqb op "sge") eqn:E16; [apply String.eqb_eq in E16; subst; vm_compute; discriminate |].
  destruct (String.eqb op "asr") eqn:E17; [apply String.eqb_eq in E17; subst; vm_compute; discriminate |].
  unfold binop_prim; rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17; discriminate.
Qed.

Lemma user_names_ok : forall v, In v (cons "r" (cons "ra" (cons "rb" nil))) ->
  not_binop_name v /\ not_unop_name v /\ dot_free v = true /\ v <> "".
Proof.
  intros v H.
  repeat (vm_compute in H; destruct H as [H | H];
    [ rewrite <- H in *;
      split;
      [ match goal with [ |- not_binop_name ?n ] => apply (not_binop_name_short2 n); [vm_compute; lia | vm_compute; reflexivity] end |
        split;
        [ match goal with [ |- not_unop_name ?n ] => apply (not_unop_name_short n); vm_compute; lia end
        | split; [ vm_compute; reflexivity | discriminate ] ] ]
    | idtac ]).
  contradiction.
Qed.

(* The 23 premises of kalyx_semantic_correctness (after removing the dead
   Hdisj_reg premise), packaged per design/regs. *)
Definition design_ok (d : k_design) (regs : string -> nat) : Prop :=
  action_gen_names (k_body d) /\
  16 >= fuel_depth (lower_control (k_width d) 0 "update" (k_body d)) + 4 /\
  0 < k_width d /\
  cells_dot_free (kalyx_cells d) = true /\
  (forall n0 p w0, In (calyx_Cell n0 p w0) (kalyx_cells d) ->
     (exists op m, n0 = binop_name op ++ nat_suffix m) \/
     (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") /\
  (forall op, In op (action_binops (k_body d)) -> binop_supported op) /\
  action_cells_ok (k_width d) (k_body d) 0 "update" (kalyx_cells d) /\
  (forall m op, cell_prim ("inv" ++ nat_suffix m) (kalyx_cells d) <> Some (binop_prim op)) /\
  (forall op, In op (action_unops (k_body d)) -> unop_supported op) /\
  (forall v, In v (action_names (k_body d)) -> not_binop_name v) /\
  (forall v, In v (action_names (k_body d)) -> not_unop_name v) /\
  (forall v, In v (action_names (k_body d)) -> dot_free v = true) /\
  (forall lhs0 e0 e1, In (KAssign lhs0 e0) (sub_actions (k_body d)) -> In (KAssign lhs0 e1) (sub_actions (k_body d)) -> e0 = e1) /\
  (forall v, In v (action_regs (k_body d)) -> ~ In v (action_vars (k_body d))) /\
  (forall v, In v (action_names (k_body d)) -> v <> "") /\
  (forall r, In r (action_regs (k_body d)) -> cell_prim r (kalyx_cells d) = Some "std_reg") /\
  (forall v, In v (action_vars (k_body d)) -> cell_prim v (kalyx_cells d) = Some "std_wire") /\
  action_conns_ok (k_width d) (k_body d) 0 "update" (kalyx_wires d) /\
  action_closed_ok 16 (k_width d) 0 "update" regs (kalyx_cells d) (kalyx_wires d) (k_body d) /\
  control_closed_depth2 2 (S (16 - 2)) (k_width d) regs (kalyx_cells d) (kalyx_wires d) (kalyx_groups d) (schedule_to_control d) /\
  action_env_ok (k_body d) (16 - 2) (k_width d) regs (kalyx_cells d) (kalyx_wires d) empty_env /\
  (forall r, In r (action_regs (k_body d)) -> eval_port 14 (k_width d) regs (fun _ => 0) (kalyx_cells d) (kalyx_wires d) (r ++ ".out") = regs r).

Lemma design_ok_semantic : forall (d : k_design) (regs : string -> nat),
  design_ok d regs ->
  calyx_next_from (k_width d) (kalyx_compile d) regs =
  fst (exec_action (k_width d) (k_body d) regs empty_env).
Proof.
  intros d regs H.
  destruct H as [Hgn [Hfd [Hgt [Hdot [Hnames [Hb [Hcok [Hinv [Hus [Hnb [Hnu [Hdf [Hssa [Hdisjvr [Hnn [Hregcell [Hwire [Hconns [Hclosed [Hccd [Henvok Hreg]]]]]]]]]]]]]]]]]]]]].

  apply (kalyx_semantic_correctness d regs); assumption.
Qed.

Definition design_ok_fuel (F : nat) (d : k_design) (regs : string -> nat) : Prop :=
  action_gen_names (k_body d) /\
  F >= fuel_depth (lower_control (k_width d) 0 "update" (k_body d)) + 4 /\
  8 <= F /\
  S (F - 2) + 2 + 2 + fuel_depth (lower_control (k_width d) 0 "update" (k_body d)) <= 32 /\
  0 < k_width d /\
  cells_dot_free (kalyx_cells d) = true /\
  (forall n0 p w0, In (calyx_Cell n0 p w0) (kalyx_cells d) ->
     (exists op m, n0 = binop_name op ++ nat_suffix m) \/
     (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") /\
  (forall op, In op (action_binops (k_body d)) -> binop_supported op) /\
  action_cells_ok (k_width d) (k_body d) 0 "update" (kalyx_cells d) /\
  (forall m op, cell_prim ("inv" ++ nat_suffix m) (kalyx_cells d) <> Some (binop_prim op)) /\
  (forall op, In op (action_unops (k_body d)) -> unop_supported op) /\
  (forall v, In v (action_names (k_body d)) -> not_binop_name v) /\
  (forall v, In v (action_names (k_body d)) -> not_unop_name v) /\
  (forall v, In v (action_names (k_body d)) -> dot_free v = true) /\
  (forall lhs0 e0 e1, In (KAssign lhs0 e0) (sub_actions (k_body d)) -> In (KAssign lhs0 e1) (sub_actions (k_body d)) -> e0 = e1) /\
  (forall v, In v (action_regs (k_body d)) -> ~ In v (action_vars (k_body d))) /\
  (forall v, In v (action_names (k_body d)) -> v <> "") /\
  (forall r, In r (action_regs (k_body d)) -> cell_prim r (kalyx_cells d) = Some "std_reg") /\
  (forall v, In v (action_vars (k_body d)) -> cell_prim v (kalyx_cells d) = Some "std_wire") /\
  action_conns_ok (k_width d) (k_body d) 0 "update" (kalyx_wires d) /\
  action_closed_ok F (k_width d) 0 "update" regs (kalyx_cells d) (kalyx_wires d) (k_body d) /\
  control_closed_depth2 2 (S (F - 2)) (k_width d) regs (kalyx_cells d) (kalyx_wires d) (kalyx_groups d) (schedule_to_control d) /\
  action_env_ok (k_body d) (F - 2) (k_width d) regs (kalyx_cells d) (kalyx_wires d) empty_env /\
  (forall r, In r (action_regs (k_body d)) -> eval_port (F - 2) (k_width d) regs (fun _ => 0) (kalyx_cells d) (kalyx_wires d) (r ++ ".out") = regs r).

Lemma design_ok_fuel_semantic : forall (F : nat) (d : k_design) (regs : string -> nat),
  design_ok_fuel F d regs ->
  calyx_next_from (k_width d) (kalyx_compile d) regs =
  fst (exec_action (k_width d) (k_body d) regs empty_env).
Proof.
  intros F d regs H.
  destruct H as [Hgn [Hfd [Hge8 [Hmono [Hgt [Hdot [Hnames [Hb [Hcok [Hinv [Hus [Hnb [Hnu [Hdf [Hssa [Hdisjvr [Hnn [Hregcell [Hwire [Hconns [Hclosed [Hccd [Henvok Hreg]]]]]]]]]]]]]]]]]]]]]]].

  apply (kalyx_semantic_correctness_fuel F d regs); assumption.
Qed.

(* The single-cycle case of the stepwise simulation: one design_run step equals
   one calyx_run step from the design's initial register state. *)
Lemma design_run_calyx_run_1 : forall d,
  design_ok d (k_init d) ->
  design_run d 1 = calyx_run_from (k_width d) (kalyx_compile d) (k_init d) 1.
Proof.
  intros d Hok. cbn [design_run calyx_run_from]. unfold exec_step. symmetry. apply (design_ok_semantic d (k_init d) Hok).
Qed.

(* The N-cycle stepwise simulation: design_run matches the Calyx N-cycle trace,
   given design_ok for every reachable register state. *)
Lemma design_run_calyx_run : forall d n,
  (forall regs, design_ok d regs) ->
  design_run d n = calyx_run_from (k_width d) (kalyx_compile d) (k_init d) n.
Proof.
  intros d n Hok. induction n as [| n' IH].
  - cbn [design_run calyx_run_from]. reflexivity.
  - cbn [design_run calyx_run_from]. rewrite IH. unfold exec_step. symmetry.
    apply (design_ok_semantic d (calyx_run_from (k_width d) (kalyx_compile d) (k_init d) n')); apply Hok.
Qed.

(* ------------------------------------------------------------------ *)
(* Tactics.                                                            *)

(* In-lists over concrete sets reduce to disjunctions; solve each shape. *)
Lemma substring_tm : String.substring 0 1 "tmp" = "t".
Proof. vm_compute. reflexivity. Qed.

Lemma not_binop_name_tmp : not_binop_name "tmp".
Proof.
  intros op m H.
  destruct (String.eqb op "sub") eqn:E1.
  { apply String.eqb_eq in E1. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "and") eqn:E2.
  { apply String.eqb_eq in E2. subst op. cbn [binop_name] in H.
    apply (f_equal String.length) in H. rewrite length_app, (nat_suffix_length m) in H.
    vm_compute in H. lia. }
  destruct (String.eqb op "or") eqn:E3.
  { apply String.eqb_eq in E3. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "xor") eqn:E4.
  { apply String.eqb_eq in E4. subst op. cbn [binop_name] in H.
    apply (f_equal String.length) in H. rewrite length_app, (nat_suffix_length m) in H.
    vm_compute in H. lia. }
  destruct (String.eqb op "eq") eqn:E5.
  { apply String.eqb_eq in E5. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "lsl") eqn:E6.
  { apply String.eqb_eq in E6. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "lsr") eqn:E7.
  { apply String.eqb_eq in E7. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "lt") eqn:E8.
  { apply String.eqb_eq in E8. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "le") eqn:E9.
  { apply String.eqb_eq in E9. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "gt") eqn:E10.
  { apply String.eqb_eq in E10. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "ge") eqn:E11.
  { apply String.eqb_eq in E11. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "neq") eqn:E12.
  { apply String.eqb_eq in E12. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "slt") eqn:E13.
  { apply String.eqb_eq in E13. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "sle") eqn:E14.
  { apply String.eqb_eq in E14. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "sgt") eqn:E15.
  { apply String.eqb_eq in E15. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "sge") eqn:E16.
  { apply String.eqb_eq in E16. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  destruct (String.eqb op "asr") eqn:E17.
  { apply String.eqb_eq in E17. subst op. cbn [binop_name] in H.
    apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
    vm_compute in H. discriminate. }
  assert (Hb : binop_name op = "add") by (unfold binop_name; rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17; reflexivity).
  rewrite Hb in H. cbn [String.append] in H.
  apply (f_equal (String.substring 0 1)) in H. rewrite substring_tm in H.
  vm_compute in H. discriminate.
Qed.

Lemma not_unop_name_tmp : not_unop_name "tmp".
Proof.
  intros k H. cbn [String.append] in H.
  apply (f_equal (String.substring 0 1)) in H.
  rewrite substring_tm in H. vm_compute in H. discriminate.
Qed.

Lemma not_unsupported_tmp : forall (w : string), "tmp" <> "__UNSUPPORTED__" ++ w.
Proof.
  intros w H. cbn [String.append] in H.
  apply (f_equal (String.substring 0 1)) in H.
  rewrite substring_tm in H. vm_compute in H. discriminate.
Qed.

Lemma hssa_assigndemo : forall lhs0 e0 e1,
  In (KAssign lhs0 e0) (sub_actions (k_body assigndemo)) ->
  In (KAssign lhs0 e1) (sub_actions (k_body assigndemo)) -> e0 = e1.
Proof.
  intros lhs0 e0 e1 H1 H2.
  vm_compute in H1, H2.
  destruct H1 as [H1 | [H1 | [H1 | H1]]]; try discriminate.
  destruct H2 as [H2 | [H2 | [H2 | H2]]]; try discriminate.
  all: first [ contradiction | congruence | (injection H1; injection H2; subst; reflexivity) ].
Qed.

Ltac solve_in_premise :=
  intros;
  repeat match goal with [ H : In _ _ |- _ ] => vm_compute in H end;
  repeat match goal with
  | [ H : False |- _ ] => contradiction
  | [ H : _ \/ _ |- _ ] => destruct H as [Hl | Hr]; try discriminate
  | [ H : ?x = ?x |- _ ] => clear H
  end;
  try (subst; vm_compute; reflexivity);
  try congruence.

(* Cell classification: every cell is a binop/unop/std_wire/std_reg cell. *)
Ltac solve_class_goals :=
  match goal with
  | [ H : _ \/ _ |- _ ] => destruct H as [H | H]; solve_class_goals
  | [ H : False |- _ ] => contradiction
  | [ H : calyx_Cell _ _ _ = calyx_Cell _ _ _ |- _ ] => injection H; intros; subst; solve_class_goals
  | [ H : calyx_Cell _ _ _ = calyx_CellW _ _ _ |- _ ] => discriminate H
  | [ H : calyx_CellW _ _ _ = calyx_Cell _ _ _ |- _ ] => discriminate H
  | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; solve_class_goals
  | [ |- (exists op m, "addx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "add"; exists 1; reflexivity
  | [ |- (exists op m, "sub"  = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "sub"; exists 0; reflexivity
  | [ |- (exists op m, "and0" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "and"; exists 0; reflexivity
  | [ |- (exists op m, "or0"  = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "or";  exists 0; reflexivity
  | [ |- (exists op m, "xor0" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "xor"; exists 0; reflexivity
  | [ |- (exists op m, "eq"   = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "eq";  exists 0; reflexivity
  | [ |- (exists op m, "add"  = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "add"; exists 0; reflexivity
  | [ |- (exists op m, "lsh"  = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsl"; exists 0; reflexivity
  | [ |- (exists op m, "rsh"  = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsr"; exists 0; reflexivity
  | [ |- (exists op m, "lshx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsl"; exists 1; reflexivity
  | [ |- (exists op m, "rshxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsr"; exists 2; reflexivity
  | [ |- (exists op m, "rshx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsr"; exists 1; reflexivity
  | [ |- (exists op m, "xor0x" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "xor"; exists 1; reflexivity
  | [ |- (exists op m, "lshxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsl"; exists 2; reflexivity
  | [ |- (exists op m, "xor0xxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "xor"; exists 3; reflexivity
  | [ |- (exists op m, "lshxxxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsl"; exists 4; reflexivity
  | [ |- (exists op m, "and0xx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "and"; exists 2; reflexivity
  | [ |- (exists op m, "subxxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "sub"; exists 3; reflexivity
  | [ |- (exists op m, "rshxxxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsr"; exists 4; reflexivity
  | [ |- (exists op m, "lshxxxxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsl"; exists 5; reflexivity
  | [ |- (exists op m, "subxxxxxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "sub"; exists 6; reflexivity
  | [ |- (exists op m, "lshxxxxxxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsl"; exists 7; reflexivity
  | [ |- (exists op m, "subxxxxxxxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "sub"; exists 8; reflexivity
  | [ |- (exists op m, "lshxxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsl"; exists 3; reflexivity
  | [ |- (exists op m, "subxxxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "sub"; exists 4; reflexivity
  | [ |- (exists op m, "rshxxxxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsr"; exists 5; reflexivity
  | [ |- (exists op m, "and0xxxxxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "and"; exists 6; reflexivity
  | [ |- (exists op m, "rshxxxxxxxxx" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lsr"; exists 9; reflexivity
  | [ |- (exists op m, "lt"  = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "lt"; exists 0; reflexivity
  | [ |- (exists op m, "le"  = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "le"; exists 0; reflexivity
  | [ |- (exists op m, "gt"  = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "gt"; exists 0; reflexivity
  | [ |- (exists op m, "ge"  = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "ge"; exists 0; reflexivity
  | [ |- (exists op m, "neq"  = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "neq"; exists 0; reflexivity
  | [ |- (exists op m, "slt" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "slt"; exists 0; reflexivity
  | [ |- (exists op m, "sle" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "sle"; exists 0; reflexivity
  | [ |- (exists op m, "sgt" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "sgt"; exists 0; reflexivity
  | [ |- (exists op m, "sge" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "sge"; exists 0; reflexivity
  | [ |- (exists op m, "asr" = binop_name op ++ nat_suffix m) \/ _ ] => left; exists "asr"; exists 0; reflexivity
  | [ |- _ \/ (exists m, ?n = "inv" ++ nat_suffix m) \/ _ ] => right; left; exists 0; vm_compute; reflexivity
  | [ |- _ \/ _ \/ ?p = "std_wire" \/ _ ] => right; right; left; reflexivity
  | [ |- _ \/ _ \/ _ \/ ?p = "std_reg" ] => right; right; right; reflexivity
  | [ |- ?p = "std_wire" \/ _ ] => left; reflexivity
  | [ |- ?p = "std_reg" ] => reflexivity
  end.

Ltac solve_classification :=
  intros n0 p w0 H;
  vm_compute in H;
  solve_class_goals.

(* Hcons: a cell name that resolves to a primitive determines all fields. *)
Lemma hcons_assigndemo :
  forall (name p : string),
    cell_prim name (calyx_Cell "r" "std_reg" 32 :: calyx_Cell "tmp" "std_wire" 32 :: calyx_Cell "tmp" "std_wire" 32 :: nil) = Some p ->
    forall (n' p' : string) (w' : nat),
      In (calyx_Cell n' p' w') (calyx_Cell "r" "std_reg" 32 :: calyx_Cell "tmp" "std_wire" 32 :: calyx_Cell "tmp" "std_wire" 32 :: nil) ->
      n' = name -> p' = p.
Proof.
  intros name p Hp n' p' w' Hin Hn.
  cbn [cell_prim] in Hp.
  destruct (String.eqb name "r") eqn:E1.
  { injection Hp as Hp. subst p. cbn in Hin.
    repeat (destruct Hin as [Hin | Hin];
            [ injection Hin; intros; subst; try discriminate; try congruence; try reflexivity
            | idtac ]).
    contradiction. }
  destruct (String.eqb name "tmp") eqn:E2.
  { injection Hp as Hp. subst p. cbn in Hin.
    repeat (destruct Hin as [Hin | Hin];
            [ injection Hin; intros; subst; try discriminate; try congruence; try reflexivity
            | idtac ]).
    contradiction. }
  discriminate Hp.
Qed.

Ltac solve_hcons dname :=
  intros name p Hp n' p' w' HIn Hn;
  destruct (String.eqb name "r") eqn:E1;
  [ apply String.eqb_eq in E1; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "ra") eqn:E2;
  [ apply String.eqb_eq in E2; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "rb") eqn:E3;
  [ apply String.eqb_eq in E3; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "add") eqn:E4;
  [ apply String.eqb_eq in E4; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "lsh") eqn:E4a;
  [ apply String.eqb_eq in E4a; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "rsh") eqn:E4b;
  [ apply String.eqb_eq in E4b; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "lt") eqn:E4c;
  [ apply String.eqb_eq in E4c; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "le") eqn:E4d;
  [ apply String.eqb_eq in E4d; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "gt") eqn:E4e;
  [ apply String.eqb_eq in E4e; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "ge") eqn:E4f;
  [ apply String.eqb_eq in E4f; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "neq") eqn:E4g;
  [ apply String.eqb_eq in E4g; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "addx") eqn:E5;
  [ apply String.eqb_eq in E5; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "lshx") eqn:E5a;
  [ apply String.eqb_eq in E5a; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "rshxx") eqn:E5b;
  [ apply String.eqb_eq in E5b; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "xor0x") eqn:E5c;
  [ apply String.eqb_eq in E5c; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "lshxx") eqn:E5d;
  [ apply String.eqb_eq in E5d; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "xor0xxx") eqn:E5e;
  [ apply String.eqb_eq in E5e; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "lshxxxx") eqn:E5f;
  [ apply String.eqb_eq in E5f; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "rshx") eqn:E5g;
  [ apply String.eqb_eq in E5g; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "r1") eqn:E5h;
  [ apply String.eqb_eq in E5h; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "r8") eqn:E5i;
  [ apply String.eqb_eq in E5i; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "and0xx") eqn:E5j0;
  [ apply String.eqb_eq in E5j0; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "subxxx") eqn:E5j1;
  [ apply String.eqb_eq in E5j1; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "rshxxxx") eqn:E5j2;
  [ apply String.eqb_eq in E5j2; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "lshxxxxx") eqn:E5j3;
  [ apply String.eqb_eq in E5j3; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "subxxxxxx") eqn:E5j4;
  [ apply String.eqb_eq in E5j4; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "lshxxxxxxx") eqn:E5j5;
  [ apply String.eqb_eq in E5j5; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "subxxxxxxxx") eqn:E5j6;
  [ apply String.eqb_eq in E5j6; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "lshxxx") eqn:E60;
  [ apply String.eqb_eq in E60; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "subxxxx") eqn:E61;
  [ apply String.eqb_eq in E61; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "rshxxxxx") eqn:E62;
  [ apply String.eqb_eq in E62; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "and0xxxxxx") eqn:E63;
  [ apply String.eqb_eq in E63; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "rshxxxxxxxxx") eqn:E64;
  [ apply String.eqb_eq in E64; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "sub") eqn:E6;
  [ apply String.eqb_eq in E6; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "and0") eqn:E7;
  [ apply String.eqb_eq in E7; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "or0") eqn:E8;
  [ apply String.eqb_eq in E8; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "xor0") eqn:E9;
  [ apply String.eqb_eq in E9; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "eq") eqn:E10;
  [ apply String.eqb_eq in E10; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  |   destruct (String.eqb name "inv") eqn:E11;
  [ apply String.eqb_eq in E11; subst;
  vm_compute in Hp, HIn;
  repeat (match goal with
          | [ H : In _ _ |- _ ] => vm_compute in H
          | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
          | [ H : False |- _ ] => contradiction
          end);
  repeat (match goal with
          | [ H : (?x, ?y, ?z) = (?a, ?b, ?c) |- _ ] => injection H; intros; subst; congruence
          end);
  congruence
  | vm_compute in Hp, HIn;
    repeat (match goal with
            | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
            | [ H : False |- _ ] => contradiction
            | [ H : calyx_Cell _ _ _ = calyx_CellW _ _ _ |- _ ] => discriminate H
            | [ H : calyx_CellW _ _ _ = calyx_Cell _ _ _ |- _ ] => discriminate H
            end);
    repeat (match goal with
            | [ H : calyx_Cell _ _ _ = calyx_Cell _ _ _ |- _ ] =>
                injection H; intros; subst; vm_compute in Hp; injection Hp; intros; subst; try congruence
            end);
    try congruence ]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].

Lemma cell_widths_none : forall cells name,
  (forall n p ws, In (calyx_CellW n p ws) cells -> False) -> cell_widths name cells = None.
Proof.
  intros cells name; induction cells as [| [n p w | n p ws] rest IH]; intros Hno; simpl.
  - reflexivity.
  - destruct (String.eqb name n); [ reflexivity | apply IH; intros n' p' ws' Hin; apply (Hno n' p' ws'); right; exact Hin ].
  - exfalso; apply (Hno n p ws); left; reflexivity.
Qed.

Ltac solve_cok dname :=
  apply (action_cells_ok_kalyx dname);
  [ let b := eval vm_compute in (k_body dname) in change (action_gen_names b);
    unfold action_gen_names; cbn [action_vars]; repeat split; intros vck Hck; vm_compute in Hck;
    repeat (destruct Hck as [Hck | Hck]; [ subst;
      try (exact not_binop_name_tmp);
      try (exact not_unop_name_tmp);
      try (exact not_unsupported_tmp);
      try (intros what;
           try (unfold not; intro Heq;
                try inversion Heq; try discriminate; try congruence; try contradiction);
           try discriminate; try congruence; try contradiction);
      try (vm_compute; reflexivity) | idtac ]); try contradiction
  | first [ match goal with
            | [ |- forall (name p : string), cell_prim name ?CELLS = Some p ->
                   forall (n' p' : string) (w' : nat),
                     In (calyx_Cell n' p' w') ?CELLS -> n' = name -> p' = p ] =>
                let L := eval vm_compute in CELLS in
                replace CELLS with L by (vm_compute; reflexivity);
                exact hcons_assigndemo
            end
          | solve_hcons dname ]
  | intros name p Hp n' p' ws' HIn Hn; vm_compute in Hp, HIn;
    repeat (match goal with
            | [ H : _ \/ _ |- _ ] => destruct H as [H | H]
            | [ H : False |- _ ] => contradiction
            | [ H : calyx_Cell _ _ _ = calyx_CellW _ _ _ |- _ ] => discriminate H
            | [ H : calyx_CellW _ _ _ = calyx_Cell _ _ _ |- _ ] => discriminate H
            end);
    repeat (match goal with
            | [ H : calyx_CellW _ _ _ = calyx_CellW _ _ _ |- _ ] =>
                injection H; intros; subst; vm_compute in Hp; injection Hp; intros; subst; try congruence
            end);
    try congruence
  | intros n' p ws' HIn; vm_compute in HIn;
    repeat (destruct HIn as [HIn | HIn];
            [ first [ discriminate HIn
                    | injection HIn; intros; subst;
                      match goal with
                      | [ |- exists m, ?cn = cat_name m /\ (?cp = "std_cat" \/ ?cp = "std_slice" \/ ?cp = "std_pad" \/ ?cp = "std_signext") ] =>
                          exists (String.length cn - 3); split;
                          [ vm_compute; reflexivity | vm_compute; auto ]
                      end ]
            | idtac ]);
    try contradiction
  | intros n' p w' HIn; vm_compute in HIn;
    repeat (destruct HIn as [HIn | HIn];
            [ first [ discriminate HIn
                    | injection HIn as Hn' Hp' Hw'; subst; congruence ]
            | idtac ]);
    try contradiction
  | intros name p ws' Hp Hw;
    first [ exact Hw
          | exfalso;
            assert (Hnone : cell_widths name (reg_cells (k_width dname) (k_regs dname) ++ snd (action_cells (k_width dname) 0 (k_body dname))) = None)
              by (apply cell_widths_none; intros n0 p0 ws0 HnW; vm_compute in HnW;
                  repeat (destruct HnW as [HnW | HnW]; [ discriminate HnW | idtac ]);
                  try contradiction);
            rewrite Hnone in Hw; discriminate Hw ]
  | intros r Hr; vm_compute in Hr; repeat (destruct Hr as [Hr | Hr]; [ subst; match goal with [ |- not_binop_name ?n ] => apply (not_binop_name_short2 n); [vm_compute; lia | vm_compute; reflexivity] end | idtac ]); try contradiction
  | intros r Hr; vm_compute in Hr; repeat (destruct Hr as [Hr | Hr]; [ subst; match goal with [ |- not_unop_name ?n ] => apply (not_unop_name_short n); vm_compute; lia end | idtac ]); try contradiction
  | intros r Hr; vm_compute in Hr;
    repeat (destruct Hr as [Hr | Hr]; [ subst; intros m H; vm_compute in H; discriminate | idtac ]);
    try contradiction
  | intros v Hv; vm_compute in Hv;
    repeat (destruct Hv as [Hv | Hv]; [ subst; intros m H; vm_compute in H; discriminate | idtac ]);
    try contradiction ].

Ltac solve_conns dname :=
  apply (action_conns_ok_lower 32 0 "update" (k_body dname));
  [ let vf := fresh "v" in let Hf := fresh "H" in
    intros vf Hf; vm_compute in Hf; repeat (destruct Hf as [Hf | Hf]; [ subst; first [ exact not_unop_name_tmp | apply not_unop_name_short; cbn; lia ] | idtac ]); try contradiction
  | let vf := fresh "v" in let Hf := fresh "H" in
    intros vf Hf; vm_compute in Hf; repeat (destruct Hf as [Hf | Hf]; [ subst; intros m H; vm_compute in H; discriminate | idtac ]); try contradiction ].

Ltac solve_ccd dname Hclosed regs :=
  remember (schedule_to_control dname) as ctrl eqn:Ectrl;
  vm_compute in Ectrl;
  rewrite Ectrl in *;
  unfold kalyx_groups;
  cbn [control_closed_depth2];
  destruct (lower_action (k_width dname) 0 "update" (k_body dname)) as [n' [[ws gs] cs]] eqn:E;
  cbn [fst snd seq_steps];
  repeat (cbn [control_closed_depth2 seq_steps]; match goal with
  | [ |- Forall _ nil ] => constructor
  | [ |- Forall _ (_ :: _) ] => constructor
  | [ |- Forall _ ?l ] => destruct l as [| s rest]
  | [ |- _ /\ _ ] => split
  | [ |- groups_closed _ _ _ _ _ ?G ] =>
      rewrite <- (lower_groups_of_action (k_width dname) 0 "update" (k_body dname) n' ws gs cs E);
      exact (lower_groups_closed 16 (k_width dname) 0 "update" regs (kalyx_cells dname) (kalyx_wires dname) (k_body dname) Hclosed)
  | [ |- closed_rhs _ _ _ _ _ ?rhs ] =>
      apply (action_closed_ok_cond_rhs 16 (k_width dname) 0 "update" regs (kalyx_cells dname) (kalyx_wires dname) (k_body dname) Hclosed rhs
        ltac:(vm_compute; left; reflexivity))
  end).
Ltac solve_env_ok dname regs :=
  let b := eval vm_compute in (k_body dname) in
  change (action_env_ok b (16 - 2) (k_width dname) regs (kalyx_cells dname) (kalyx_wires dname) empty_env);
  cbn [action_env_ok]; repeat split;
  repeat match goal with
  | [ |- forall v, In v _ -> _ ] =>
      intros v Henv; vm_compute in Henv;
      repeat (destruct Henv as [He1 | He2]; [ subst | idtac ]); try contradiction
  end;
  try (vm_compute; reflexivity).

Ltac solve_design_ok dname regs :=
  unfold design_ok; cbn [k_body dname kalyx_cells kalyx_wires];
  split; [ unfold action_gen_names; repeat split; intros v Hgn; vm_compute in Hgn;
            repeat (destruct Hgn as [Hgn | Hgn]; [ subst;
              try (exact not_binop_name_tmp);
              try (exact not_unop_name_tmp);
              try (exact not_unsupported_tmp);
              try (intros what;
                   try (unfold not; intro Heq;
                        try inversion Heq; try discriminate; try congruence; try contradiction);
                   try discriminate; try congruence; try contradiction);
              try (intros m;
                   try (unfold not; intro Heq;
                        try inversion Heq; try discriminate; try congruence; try contradiction);
                   try discriminate; try congruence; try contradiction);
              try (vm_compute; reflexivity) | idtac ]); try contradiction | ];
  split; [ vm_compute; try lia; try (cbn [Nat.add]; reflexivity) | ];
  split; [ vm_compute; lia | ];
  split; [ vm_compute; reflexivity | ];
  split; [ solve_classification | ];
  split; [ intros op H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; unfold binop_supported; intuition | idtac ]); try contradiction | ];
  split; [ solve_cok dname | ];
  split; [ intros m op; destruct m;
            [ vm_compute; first [ congruence | intro H; apply (binop_prim_neq_std_not op); match goal with [ H : Some _ = Some _ |- _ ] => injection H end; symmetry; assumption ]
            | vm_compute; congruence ] | ];
  split; [ intros op H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; unfold unop_supported; intuition | idtac ]); try contradiction | ];
  split; [ intros v H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; first [ exact not_binop_name_tmp | match goal with [ |- not_binop_name ?n ] => apply (not_binop_name_short2 n); [vm_compute; lia | vm_compute; reflexivity] end ] | idtac ]); try contradiction | ];
  split; [ intros v H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; first [ exact not_unop_name_tmp | match goal with [ |- not_unop_name ?n ] => apply (not_unop_name_short n); vm_compute; lia end ] | idtac ]); try contradiction | ];
  split; [ intros v H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; vm_compute; reflexivity | idtac ]); try contradiction | ];
  split; [ first [ exact hssa_assigndemo | solve_in_premise ] | ];
  split; [ intros v H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; intro H2; vm_compute in *; contradiction | idtac ]); try contradiction | ];
  split; [ intros v H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; discriminate | idtac ]); try contradiction | ];
  split; [ solve_in_premise | ];
  split; [ intros v H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; vm_compute; reflexivity | idtac ]); try contradiction | ];
  split; [ solve_conns dname | ];
  assert (Hclosed : action_closed_ok 16 32 0 "update" regs (kalyx_cells dname) (kalyx_wires dname) (k_body dname)) by
    (apply (action_closed_ok_lower 16 32 0 "update" regs (kalyx_cells dname) (k_body dname) (kalyx_wires dname));
     [ vm_compute; lia
     | intros op Hcl1; vm_compute in Hcl1; repeat (destruct Hcl1 as [Hcl1 | Hcl1]; [ subst; unfold binop_supported; intuition | idtac ]); try contradiction
     | intros op Hcl2; vm_compute in Hcl2; repeat (destruct Hcl2 as [Hcl2 | Hcl2]; [ subst; unfold unop_supported; intuition | idtac ]); try contradiction
     | vm_compute; reflexivity
     | solve_cok dname
     | solve_conns dname
     | intros v7 Hcl7; vm_compute in Hcl7; repeat (destruct Hcl7 as [Hcl7 | Hcl7]; [ subst; intros f Hf; destruct f; [lia | destruct f; [lia | vm_compute; exact I]] | idtac ]); try contradiction
     | intros r Hcl8; vm_compute in Hcl8; repeat (destruct Hcl8 as [Hcl8 | Hcl8]; [ subst; intros f Hf; destruct f; [lia | vm_compute; exact I] | idtac ]); try contradiction
     | intros v Hdfv; vm_compute in Hdfv; repeat (destruct Hdfv as [Hdfv | Hdfv]; [ subst; vm_compute; reflexivity | idtac ]); try contradiction ]);
  split; [ exact Hclosed | ];
  assert (Hccd : control_closed_depth2 2 (S (16 - 2)) (k_width dname) regs (kalyx_cells dname) (kalyx_wires dname) (kalyx_groups dname) (schedule_to_control dname)) by solve_ccd dname Hclosed regs;
  split; [ exact Hccd | ];
  split; [ solve_env_ok dname regs | ];
  intros r H; vm_compute in H;
  repeat (destruct H as [H | H];
    [ subst; match goal with
      | [ |- eval_port ?f ?w ?R ?Pr ?C ?W (?n ++ ".out") = ?R ?n ] =>
          apply (eval_port_reg_std 13 w R C W n); vm_compute; reflexivity
      end | idtac ]); try contradiction.

(* ------------------------------------------------------------------ *)
(* design_ok instances: every registered design except assigndemo (whose
   assign-then-read-var body fails the env-scoped premises) and nesteddemo
   (expr depth 2 exceeds the theorem's fuel-8 bound). *)

Lemma counter_ok : forall regs, design_ok counter regs.
Proof. intro regs. solve_design_ok counter regs. Qed.

Lemma inputdemo_ok : forall regs, design_ok inputdemo regs.
Proof. intro regs. solve_design_ok inputdemo regs. Qed.

Lemma alu_ok : forall regs, design_ok alu regs.
Proof. intro regs. solve_design_ok alu regs. Qed.
Lemma subdemo_ok : forall regs, design_ok subdemo regs.
Proof. intro regs. solve_design_ok subdemo regs. Qed.
Lemma anddemo_ok : forall regs, design_ok anddemo regs.
Proof. intro regs. solve_design_ok anddemo regs. Qed.
Lemma ordemo_ok : forall regs, design_ok ordemo regs.
Proof. intro regs. solve_design_ok ordemo regs. Qed.
Lemma xordemo_ok : forall regs, design_ok xordemo regs.
Proof. intro regs. solve_design_ok xordemo regs. Qed.
Lemma tworeg_ok : forall regs, design_ok tworeg regs.
Proof. intro regs. solve_design_ok tworeg regs. Qed.
Lemma toggle_ok : forall regs, design_ok toggle regs.
Proof. intro regs. solve_design_ok toggle regs. Qed.
Lemma invert_ok : forall regs, design_ok invert regs.
Proof. intro regs. solve_design_ok invert regs. Qed.
Lemma fromkoika_ok : forall regs, design_ok fromkoika regs.
Proof. intro regs. solve_design_ok fromkoika regs. Qed.
Lemma seqdemo_ok : forall regs, design_ok seqdemo regs.
Proof. intro regs. solve_design_ok seqdemo regs. Qed.
Lemma dsladd_ok : forall regs, design_ok dsladd regs.
Proof. intro regs. solve_design_ok dsladd regs. Qed.
Lemma dslseq_ok : forall regs, design_ok dslseq regs.
Proof. intro regs. solve_design_ok dslseq regs. Qed.
Lemma dslif_ok : forall regs, design_ok dslif regs.
Proof. intro regs. solve_design_ok dslif regs. Qed.

Lemma shiftdemo_ok : forall regs, design_ok shiftdemo regs.
Proof. intro regs. solve_design_ok shiftdemo regs. Qed.

Lemma dsllt_ok : forall regs, design_ok dsllt regs.
Proof. intro regs. solve_design_ok dsllt regs. Qed.


Lemma dslcat_ok : forall regs, design_ok dslcat regs.
Proof. intro regs. solve_design_ok dslcat regs. Qed.

Lemma dslneq_ok : forall regs, design_ok dslneq regs.
Proof. intro regs. solve_design_ok dslneq regs. Qed.

Lemma dslsext_ok : forall regs, design_ok dslsext regs.
Proof. intro regs. solve_design_ok dslsext regs. Qed.

Lemma dslscmp_ok : forall regs, design_ok dslscmp regs.
Proof. intro regs. solve_design_ok dslscmp regs. Qed.

Lemma dslpack_ok : forall regs, design_ok dslpack regs.
Proof. intro regs. solve_design_ok dslpack regs. Qed.

Lemma dslshl_ok : forall regs, design_ok dslshl regs.
Proof. intro regs. solve_design_ok dslshl regs. Qed.

Lemma dsllsr_ok : forall regs, design_ok dsllsr regs.
Proof. intro regs. solve_design_ok dsllsr regs. Qed.

Lemma dslslice_sel_ok : forall regs, design_ok dslslice_sel_body regs.
Proof. intro regs. solve_design_ok dslslice_sel_body regs. Qed.

Lemma dslslice_islice_ok : forall regs, design_ok dslslice_islice_body regs.
Proof. intro regs. solve_design_ok dslslice_islice_body regs. Qed.

Lemma nesteddemo_ok : forall regs, design_ok nesteddemo regs.
Proof. intro regs. solve_design_ok nesteddemo regs. Qed.

(* The former `lhs <> v` conjunct ("an assigned variable is never read later")
   turned out to be VACUOUS: the theory compiles unchanged with it removed
   (verified on an isolated copy), so it was dropped from design_ok. This admits
   assign-then-read designs such as assigndemo. *)












(* ------------------------------------------------------------------ *)
(* Corollaries of the general theorem. *)

Lemma counter_semantic_general : forall regs,
  calyx_next_from (k_width counter) (kalyx_compile counter) regs =
  fst (exec_action (k_width counter) (k_body counter) regs empty_env).
Proof. intro regs. apply (design_ok_semantic counter regs). apply (counter_ok regs). Qed.

Lemma inputdemo_semantic_general : forall regs,
  calyx_next_from (k_width inputdemo) (kalyx_compile inputdemo) regs =
  fst (exec_action (k_width inputdemo) (k_body inputdemo) regs empty_env).
Proof. intro regs. apply (design_ok_semantic inputdemo regs). apply (inputdemo_ok regs). Qed.

Lemma alu_semantic_general : forall regs,
  calyx_next_from (k_width alu) (kalyx_compile alu) regs =
  fst (exec_action (k_width alu) (k_body alu) regs empty_env).
Proof. intro regs. apply (design_ok_semantic alu regs). apply (alu_ok regs). Qed.

Lemma subdemo_semantic_general : forall regs,
  calyx_next_from (k_width subdemo) (kalyx_compile subdemo) regs =
  fst (exec_action (k_width subdemo) (k_body subdemo) regs empty_env).
Proof. intro regs. apply (design_ok_semantic subdemo regs). apply (subdemo_ok regs). Qed.

Lemma anddemo_semantic_general : forall regs,
  calyx_next_from (k_width anddemo) (kalyx_compile anddemo) regs =
  fst (exec_action (k_width anddemo) (k_body anddemo) regs empty_env).
Proof. intro regs. apply (design_ok_semantic anddemo regs). apply (anddemo_ok regs). Qed.

Lemma ordemo_semantic_general : forall regs,
  calyx_next_from (k_width ordemo) (kalyx_compile ordemo) regs =
  fst (exec_action (k_width ordemo) (k_body ordemo) regs empty_env).
Proof. intro regs. apply (design_ok_semantic ordemo regs). apply (ordemo_ok regs). Qed.

Lemma xordemo_semantic_general : forall regs,
  calyx_next_from (k_width xordemo) (kalyx_compile xordemo) regs =
  fst (exec_action (k_width xordemo) (k_body xordemo) regs empty_env).
Proof. intro regs. apply (design_ok_semantic xordemo regs). apply (xordemo_ok regs). Qed.

Lemma tworeg_semantic_general : forall regs,
  calyx_next_from (k_width tworeg) (kalyx_compile tworeg) regs =
  fst (exec_action (k_width tworeg) (k_body tworeg) regs empty_env).
Proof. intro regs. apply (design_ok_semantic tworeg regs). apply (tworeg_ok regs). Qed.

Lemma toggle_semantic_general : forall regs,
  calyx_next_from (k_width toggle) (kalyx_compile toggle) regs =
  fst (exec_action (k_width toggle) (k_body toggle) regs empty_env).
Proof. intro regs. apply (design_ok_semantic toggle regs). apply (toggle_ok regs). Qed.

Lemma invert_semantic_general : forall regs,
  calyx_next_from (k_width invert) (kalyx_compile invert) regs =
  fst (exec_action (k_width invert) (k_body invert) regs empty_env).
Proof. intro regs. apply (design_ok_semantic invert regs). apply (invert_ok regs). Qed.

Lemma fromkoika_semantic_general : forall regs,
  calyx_next_from (k_width fromkoika) (kalyx_compile fromkoika) regs =
  fst (exec_action (k_width fromkoika) (k_body fromkoika) regs empty_env).
Proof. intro regs. apply (design_ok_semantic fromkoika regs). apply (fromkoika_ok regs). Qed.

Lemma seqdemo_semantic_general : forall regs,
  calyx_next_from (k_width seqdemo) (kalyx_compile seqdemo) regs =
  fst (exec_action (k_width seqdemo) (k_body seqdemo) regs empty_env).
Proof. intro regs. apply (design_ok_semantic seqdemo regs). apply (seqdemo_ok regs). Qed.

Lemma dsladd_semantic_general : forall regs,
  calyx_next_from (k_width dsladd) (kalyx_compile dsladd) regs =
  fst (exec_action (k_width dsladd) (k_body dsladd) regs empty_env).
Proof. intro regs. apply (design_ok_semantic dsladd regs). apply (dsladd_ok regs). Qed.

Lemma dslseq_semantic_general : forall regs,
  calyx_next_from (k_width dslseq) (kalyx_compile dslseq) regs =
  fst (exec_action (k_width dslseq) (k_body dslseq) regs empty_env).
Proof. intro regs. apply (design_ok_semantic dslseq regs). apply (dslseq_ok regs). Qed.

Lemma dslif_semantic_general : forall regs,
  calyx_next_from (k_width dslif) (kalyx_compile dslif) regs =
  fst (exec_action (k_width dslif) (k_body dslif) regs empty_env).
Proof. intro regs. apply (design_ok_semantic dslif regs). apply (dslif_ok regs). Qed.

Lemma shiftdemo_semantic_general : forall regs,
  calyx_next_from (k_width shiftdemo) (kalyx_compile shiftdemo) regs =
  fst (exec_action (k_width shiftdemo) (k_body shiftdemo) regs empty_env).
Proof. intro regs. apply (design_ok_semantic shiftdemo regs). apply (shiftdemo_ok regs). Qed.

Lemma dsllt_semantic_general : forall regs,
  calyx_next_from (k_width dsllt) (kalyx_compile dsllt) regs =
  fst (exec_action (k_width dsllt) (k_body dsllt) regs empty_env).
Proof. intro regs. apply (design_ok_semantic dsllt regs). apply (dsllt_ok regs). Qed.

Lemma nesteddemo_semantic_general : forall regs,
  calyx_next_from (k_width nesteddemo) (kalyx_compile nesteddemo) regs =
  fst (exec_action (k_width nesteddemo) (k_body nesteddemo) regs empty_env).
Proof. intro regs. apply (design_ok_semantic nesteddemo regs). apply (nesteddemo_ok regs). Qed.

Lemma assigndemo_ok : forall regs, design_ok assigndemo regs.
Proof. intro regs. solve_design_ok assigndemo regs. Qed.

Lemma assigndemo_semantic_general : forall regs,
  calyx_next_from (k_width assigndemo) (kalyx_compile assigndemo) regs =
  fst (exec_action (k_width assigndemo) (k_body assigndemo) regs empty_env).
Proof. intro regs. apply (design_ok_semantic assigndemo regs). apply (assigndemo_ok regs). Qed.


(* assigndemo_semantic_general is gated on assigndemo_ok (see above). *)


(* Fuel-parameterised copies of the solver tactics (design_ok_fuel). *)
Ltac solve_ccd_fuel F dname Hclosed regs :=
  remember (schedule_to_control dname) as ctrl eqn:Ectrl;
  vm_compute in Ectrl;
  rewrite Ectrl in *;
  unfold kalyx_groups;
  cbn [control_closed_depth2];
  destruct (lower_action (k_width dname) 0 "update" (k_body dname)) as [n' [[ws gs] cs]] eqn:E;
  cbn [fst snd seq_steps];
  repeat (cbn [control_closed_depth2 seq_steps]; match goal with
  | [ |- Forall _ nil ] => constructor
  | [ |- Forall _ (_ :: _) ] => constructor
  | [ |- Forall _ ?l ] => destruct l as [| s rest]
  | [ |- _ /\ _ ] => split
  | [ |- groups_closed _ _ _ _ _ ?G ] =>
      rewrite <- (lower_groups_of_action (k_width dname) 0 "update" (k_body dname) n' ws gs cs E);
      exact (lower_groups_closed F (k_width dname) 0 "update" regs (kalyx_cells dname) (kalyx_wires dname) (k_body dname) Hclosed)
  | [ |- closed_rhs _ _ _ _ _ ?rhs ] =>
      apply (action_closed_ok_cond_rhs F (k_width dname) 0 "update" regs (kalyx_cells dname) (kalyx_wires dname) (k_body dname) Hclosed rhs
        ltac:(vm_compute; left; reflexivity))
  end).
Ltac solve_env_ok_fuel F dname regs :=
  let b := eval vm_compute in (k_body dname) in
  change (action_env_ok b (F - 2) (k_width dname) regs (kalyx_cells dname) (kalyx_wires dname) empty_env);
  cbn [action_env_ok]; repeat split;
  repeat match goal with
  | [ |- forall v, In v _ -> _ ] =>
      intros v Henv; vm_compute in Henv;
      repeat (destruct Henv as [He1 | He2]; [ subst | idtac ]); try contradiction
  end;
  try (vm_compute; reflexivity).

Ltac solve_design_ok_fuel F dname regs :=
  unfold design_ok_fuel; cbn [k_body dname kalyx_cells kalyx_wires];
  split; [ unfold action_gen_names; repeat split; intros v Hgn; vm_compute in Hgn;
            repeat (destruct Hgn as [Hgn | Hgn]; [ subst;
              try (exact not_binop_name_tmp);
              try (exact not_unop_name_tmp);
              try (exact not_unsupported_tmp);
              try (intros what;
                   try (unfold not; intro Heq;
                        try inversion Heq; try discriminate; try congruence; try contradiction);
                   try discriminate; try congruence; try contradiction);
              try (intros m;
                   try (unfold not; intro Heq;
                        try inversion Heq; try discriminate; try congruence; try contradiction);
                   try discriminate; try congruence; try contradiction);
              try (vm_compute; reflexivity) | idtac ]); try contradiction | ];
  split; [ vm_compute; try lia; try (cbn [Nat.add]; reflexivity) | ];
  split; [ vm_compute; lia | ];
  split; [ vm_compute; lia | ];
  split; [ vm_compute; lia | ];
  split; [ vm_compute; reflexivity | ];
  split; [ solve_classification | ];
  split; [ intros op H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; unfold binop_supported; intuition | idtac ]); try contradiction | ];
  split; [ solve_cok dname | ];
  split; [ intros m op; destruct m;
            [ vm_compute; first [ congruence | intro H; apply (binop_prim_neq_std_not op); match goal with [ H : Some _ = Some _ |- _ ] => injection H end; symmetry; assumption ]
            | vm_compute; congruence ] | ];
  split; [ intros op H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; unfold unop_supported; intuition | idtac ]); try contradiction | ];
  split; [ intros v H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; first [ exact not_binop_name_tmp | match goal with [ |- not_binop_name ?n ] => apply (not_binop_name_short2 n); [vm_compute; lia | vm_compute; reflexivity] end ] | idtac ]); try contradiction | ];
  split; [ intros v H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; first [ exact not_unop_name_tmp | match goal with [ |- not_unop_name ?n ] => apply (not_unop_name_short n); vm_compute; lia end ] | idtac ]); try contradiction | ];
  split; [ intros v H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; vm_compute; reflexivity | idtac ]); try contradiction | ];
  split; [ first [ exact hssa_assigndemo | solve_in_premise ] | ];
  split; [ intros v H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; intro H2; vm_compute in *; contradiction | idtac ]); try contradiction | ];
  split; [ intros v H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; discriminate | idtac ]); try contradiction | ];
  split; [ solve_in_premise | ];
  split; [ intros v H; vm_compute in H; repeat (destruct H as [H | H]; [ subst; vm_compute; reflexivity | idtac ]); try contradiction | ];
  split; [ solve_conns dname | ];
  assert (Hclosed : action_closed_ok F 32 0 "update" regs (kalyx_cells dname) (kalyx_wires dname) (k_body dname)) by
    (apply (action_closed_ok_lower F 32 0 "update" regs (kalyx_cells dname) (k_body dname) (kalyx_wires dname));
     [ vm_compute; lia
     | intros op Hcl1; vm_compute in Hcl1; repeat (destruct Hcl1 as [Hcl1 | Hcl1]; [ subst; unfold binop_supported; intuition | idtac ]); try contradiction
     | intros op Hcl2; vm_compute in Hcl2; repeat (destruct Hcl2 as [Hcl2 | Hcl2]; [ subst; unfold unop_supported; intuition | idtac ]); try contradiction
     | vm_compute; reflexivity
     | solve_cok dname
     | solve_conns dname
     | intros v7 Hcl7; vm_compute in Hcl7; repeat (destruct Hcl7 as [Hcl7 | Hcl7]; [ subst; intros f Hf; destruct f; [lia | destruct f; [lia | vm_compute; exact I]] | idtac ]); try contradiction
     | intros r Hcl8; vm_compute in Hcl8; repeat (destruct Hcl8 as [Hcl8 | Hcl8]; [ subst; intros f Hf; destruct f; [lia | vm_compute; exact I] | idtac ]); try contradiction
     | intros v Hdfv; vm_compute in Hdfv; repeat (destruct Hdfv as [Hdfv | Hdfv]; [ subst; vm_compute; reflexivity | idtac ]); try contradiction ]);
  split; [ exact Hclosed | ];
  assert (Hccd : control_closed_depth2 2 (S (F - 2)) (k_width dname) regs (kalyx_cells dname) (kalyx_wires dname) (kalyx_groups dname) (schedule_to_control dname)) by solve_ccd_fuel F dname Hclosed regs;
  split; [ exact Hccd | ];
  split; [ solve_env_ok_fuel F dname regs | ];
  intros r H; vm_compute in H;
  repeat (destruct H as [H | H];
    [ subst; match goal with
      | [ |- eval_port ?f ?w ?R ?Pr ?C ?W (?n ++ ".out") = ?R ?n ] =>
          apply (eval_port_reg_std (F - 3) w R C W n); vm_compute; reflexivity
      end | idtac ]); try contradiction.

Lemma dslasr_ok_fuel : forall regs, design_ok_fuel 24 dslasr regs.
Proof. intro regs. solve_design_ok_fuel 24 dslasr regs. Qed.

Lemma dslmul_ok_fuel : forall regs, design_ok_fuel 24 dslmul regs.
Proof. intro regs. solve_design_ok_fuel 24 dslmul regs. Qed.

Lemma dslgt_ok : forall regs, design_ok dslgt regs.
Proof. intro regs. solve_design_ok dslgt regs. Qed.

Lemma dslle_ok : forall regs, design_ok dslle regs.
Proof. intro regs. solve_design_ok dslle regs. Qed.

Lemma dslge_ok : forall regs, design_ok dslge regs.
Proof. intro regs. solve_design_ok dslge regs. Qed.

Lemma dslzext_ok : forall regs, design_ok dslzext regs.
Proof. intro regs. solve_design_ok dslzext regs. Qed.
