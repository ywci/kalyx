(*! Kalyx | The general semantic-correctness theorem: for every design whose
    premises hold, the emitted Calyx step equals the source action step.
    Formerly developed standalone as wip_semantic_correctness.v; integrated
    into the theory on 2026-11-26. 0 admits. *)
From Coq Require Import Strings.String Lists.List PeanoNat NArith Ascii Bool Lia.
From Kalyx Require Import KalyxCore KalyxSource KalyxCalyxAst KalyxSemantics GeneralProof.
Open Scope string_scope.

(* ===== Revised fuel policy =====
   Execution fuel:  4 * fuel   (so f = 4*fuel - 2, b = S(fuel-2), f - b = 3*fuel - 1)
   Hypothesis:      fuel >= fuel_depth (lower_control width n gname a) + 4
   KSeq depth:      d := max (fuel_depth c1) (fuel_depth c2)   (NOT fuel_depth (calyx_Seq …))
   ============================= *)

(* NOTE (corrected premises): the two composition/drop lemmas below are stated with
   the *minimal* fuel premises the underlying GeneralProof lemmas actually require.

   exec_control_seq_compose:  the original hand-off had
       b + d + 2 + fuel_depth c1 <= S f      (should be <= f)
       b + d + 2 + fuel_depth c2 <= S f - length (seq_steps c1)
                                             (should be ... - 1)
   Both were off by one: exec_control_seq_steps c d b f0 needs
   b + d + 2 + fuel_depth c <= f0, and the c2 refold needs fuel (S f - L - 1).

   exec_control_wires_app_right:  the original hand-off had
       (forall port, Q port -> wire_lookup port w2 <> None)
   which is the wrong condition for the drop-left direction.  To prove
   eval_port (w1 ++ w2) = eval_port w2 one must know that every Q (".in") port is
   absent from the dropped list w1, i.e. the correct premise is
       (forall port, Q port -> wire_lookup port w1 = None).
   ============================= *)

Lemma exec_steps_append_split : forall steps1, forall steps2 F width regs cells wires groups,
  (forall g0 conns, In (calyx_Group g0 conns) groups -> find_pipe_in conns = None) ->
  fst (exec_steps F width regs (fun _ => 0) cells wires groups (steps1 ++ steps2))
  = fst (exec_steps (F - length steps1) width (fst (exec_steps F width regs (fun _ => 0) cells wires groups steps1)) (fun _ => 0) cells wires groups steps2).
Proof.
  induction steps1 as [|s rest IH].
  - intros steps2 F width regs cells wires groups Hnopipe. cbn [app length].
    replace (F - 0) with F by lia.
    rewrite (exec_steps_nil F width regs (fun _ => 0) cells wires groups). reflexivity.
  - intros steps2 F width regs cells wires groups Hnopipe. cbn [app length].
    destruct F as [|F']; [cbn [exec_steps]; reflexivity |].
    rewrite (exec_steps_cons_fst_pipe F' width regs (fun _ => 0) cells wires groups s (rest ++ steps2) Hnopipe).
    rewrite (exec_steps_cons_fst_pipe F' width regs (fun _ => 0) cells wires groups s rest Hnopipe).
    rewrite (IH steps2 F' width (fst (exec_control F' width regs (fun _ => 0) cells wires groups s)) cells wires groups Hnopipe).
    replace (S F' - S (length rest)) with (F' - length rest) by lia. reflexivity.
Qed.

Lemma seq_steps_nil_inv : forall c, seq_steps c = nil -> c = calyx_Seq nil.
Proof. intros c H. destruct c; simpl in H; [f_equal; exact H | discriminate | discriminate]. Qed.

Lemma exec_control_seq_compose : forall c1 c2 d b f width regs cells wires groups,
  (forall g0 conns, In (calyx_Group g0 conns) groups -> find_pipe_in conns = None) ->
  control_closed_depth2 d b width regs cells wires groups c1 ->
  control_closed_depth2 d b width regs cells wires groups c2 ->
  length (seq_steps c1 ++ seq_steps c2) <= S f ->
  b + d + 2 + fuel_depth c1 <= f ->
  b + d + 2 + fuel_depth c2 <= S f - length (seq_steps c1) - 1 ->
  fst (exec_control (S (S f)) width (fst (exec_control (S (S f)) width regs (fun _ => 0) cells wires groups c1)) (fun _ => 0) cells wires groups c2)
  = fst (exec_control (S (S f)) width regs (fun _ => 0) cells wires groups (calyx_Seq (seq_steps c1 ++ seq_steps c2))).
Proof.
  intros c1 c2 d b f width regs cells wires groups Hnopipe Hc1 Hc2 Hlen Hfuel1 Hfuel2.
  change (fst (exec_control (S (S f)) width (fst (exec_control (S (S f)) width regs (fun _ => 0) cells wires groups c1)) (fun _ => 0) cells wires groups c2)
          = fst (exec_steps (S f) width regs (fun _ => 0) cells wires groups (seq_steps c1 ++ seq_steps c2))).
  rewrite (exec_steps_append_split (seq_steps c1) (seq_steps c2) (S f) width regs cells wires groups Hnopipe).
  rewrite <- (exec_control_seq_steps c1 d b f width regs cells wires groups Hnopipe Hfuel1 Hc1).
  set (st := fst (exec_control (S (S f)) width regs (fun _ => 0) cells wires groups c1)).
  destruct (seq_steps c2) as [|s2 rest2] eqn:E2.
  - apply seq_steps_nil_inv in E2. subst c2.
    change (fst (exec_control (S (S f)) width st (fun _ => 0) cells wires groups (calyx_Seq nil))
            = fst (exec_steps (S f - length (seq_steps c1)) width st (fun _ => 0) cells wires groups nil)).
    change (fst (exec_steps (S f) width st (fun _ => 0) cells wires groups nil)
            = fst (exec_steps (S f - length (seq_steps c1)) width st (fun _ => 0) cells wires groups nil)).
    rewrite (exec_steps_nil (S f) width st (fun _ => 0) cells wires groups).
    rewrite (exec_steps_nil (S f - length (seq_steps c1)) width st (fun _ => 0) cells wires groups).
    reflexivity.
  - assert (Hsub : S f - length (seq_steps c1) = S (S f - length (seq_steps c1) - 1)) by lia.
    rewrite Hsub.
    rewrite <- E2.
    assert (Hc2_st : control_closed_depth2 d b width st cells wires groups c2) by exact (ccd_regs_irr d b width regs st cells wires groups c2 Hc2).
    rewrite <- (exec_control_seq_steps c2 d b (S f - length (seq_steps c1) - 1) width st cells wires groups Hnopipe ltac:(lia) Hc2_st).
    rewrite <- (exec_control_mono_multi c2 d b (S (S f - length (seq_steps c1))) width st cells wires groups Hnopipe ltac:(lia) Hc2_st (S (S f)) ltac:(lia)).
    f_equal. f_equal. f_equal. exact Hsub.
Qed.

Lemma eval_wires_app_right : forall f (P Q : string -> Prop),
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".left")) ->
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".right")) ->
  (forall w1 w2 port r, P port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> Q (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall width regs cells w1 w2 rhs, (forall p, P p -> wire_lookup p w1 = None) -> (forall p, Q p -> wire_lookup p w1 = None) -> P (rhs_port rhs) -> eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) rhs = eval_rhs f width regs (fun _ => 0) cells w2 rhs) /\
  (forall width regs cells w1 w2 port, (forall p, P p -> wire_lookup p w1 = None) -> (forall p, Q p -> wire_lookup p w1 = None) -> P port -> eval_port f width regs (fun _ => 0) cells (w1 ++ w2) port = eval_port f width regs (fun _ => 0) cells w2 port).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl; reflexivity.
  - split.
    + intros width regs cells w1 w2 rhs HmissP HmissQ Prh. simpl. destruct rhs as [s | w v]; simpl; [| reflexivity].
      apply (IHp width regs cells w1 w2 s HmissP HmissQ Prh).
    + intros width regs cells w1 w2 port HmissP HmissQ Hp. simpl.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_cat"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_slice"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); rewrite (IHr width regs cells w1 w2 r HmissP HmissQ (Pd_i w1 w2 port r Hp Hw)); reflexivity | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); reflexivity] |].
        destruct (String.eqb prim "std_pad"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); rewrite (IHr width regs cells w1 w2 r HmissP HmissQ (Pd_i w1 w2 port r Hp Hw)); reflexivity | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); reflexivity] |].
destruct (String.eqb prim "std_signext"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); rewrite (IHr width regs cells w1 w2 r HmissP HmissQ (Pd_i w1 w2 port r Hp Hw)); reflexivity | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); reflexivity] |].
        destruct (String.eqb prim "std_add"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_sub"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_and"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_or"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_xor"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_eq"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_lsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_rsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_lt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_le"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_gt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_ge"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_neq"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_slt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_sle"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_sgt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_sge"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_srsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP HmissQ (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP HmissQ (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); rewrite (IHr width regs cells w1 w2 r HmissP HmissQ (Pd_i w1 w2 port r Hp Hw)); reflexivity | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); reflexivity] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); rewrite (IHr width regs cells w1 w2 r HmissP HmissQ (Pd_i w1 w2 port r Hp Hw)); reflexivity | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); reflexivity] |].
        reflexivity.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right port w1 w2 r (HmissP port Hp) Hw); rewrite (IHr width regs cells w1 w2 r HmissP HmissQ (Pd_w w1 w2 port r Hp Hw)); reflexivity |].
        rewrite (wire_lookup_app_right_none port w1 w2 (HmissP port Hp) Hw).
        destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw2; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw2); rewrite (IHr width regs cells w1 w2 r2 HmissP HmissQ (Pd_i w1 w2 port r2 Hp Hw2)); reflexivity | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw2); reflexivity].
Qed.

Lemma group_r_in_wires_app_right : forall f width regs cells w1 w2 groups g (P Q : string -> Prop),
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".left")) ->
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".right")) ->
  (forall w1 w2 port r, P port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> Q (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall p, P p -> wire_lookup p w1 = None) ->
  (forall p, Q p -> wire_lookup p w1 = None) ->
  (forall rhs, P (rhs_port rhs)) ->
  group_r_in f width regs (fun _ => 0) cells (w1 ++ w2) groups g = group_r_in f width regs (fun _ => 0) cells w2 groups g.
Proof.
  intros f width regs cells w1 w2 groups g P Q Pd_l Pd_r Pd_i Pd_iq Pd_w HmissP HmissQ Prh.
  induction groups as [|gr rest IH]; simpl.
  - reflexivity.
  - destruct gr as [n conns | n conns]; simpl.
    + destruct (String.eqb n g) eqn:E.
      * destruct (find_in conns) as [[reg rhs]|] eqn:F.
        -- destruct (eval_wires_app_right f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w) as [Erh Eport]. rewrite (Erh width regs cells w1 w2 rhs HmissP HmissQ (Prh rhs)). reflexivity.
        -- reflexivity.
      * apply IH.
    + apply IH.
Qed.

Lemma eval_wires_app_right_spec : forall f width regs cells w1 w2 (P Q : string -> Prop),
  (forall port, P port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P (strip_out port ++ ".right")) ->
  (forall port, P port -> cell_prim (strip_out port) cells = Some "std_cat" -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> cell_prim (strip_out port) cells = Some "std_cat" -> P (strip_out port ++ ".right")) ->
  (forall port r, P port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> Q (strip_out port ++ ".in")) ->
  (forall port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> wire_lookup port w1 = None) ->
  (forall port, Q port -> wire_lookup port w1 = None) ->
  (forall rhs, P (rhs_port rhs) -> eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) rhs = eval_rhs f width regs (fun _ => 0) cells w2 rhs) /\
  (forall port, P port -> eval_port f width regs (fun _ => 0) cells (w1 ++ w2) port = eval_port f width regs (fun _ => 0) cells w2 port).
Proof.
  intros f width regs cells w1 w2 P Q Pd_l Pd_r Pd_lc Pd_rc Pd_i Pd_iq Pd_w HmissP HmissQ.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl; reflexivity.
  - split.
    + intros rhs Prh. simpl. destruct rhs as [s | w v]; simpl; [| reflexivity].
      apply (IHp s Prh).
    + intros port Hp. simpl.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_cat") eqn:Ecat; [apply String.eqb_eq in Ecat; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_lc port Hp Hcp)); rewrite (IHp (strip_out port ++ ".right") (Pd_rc port Hp Hcp)); reflexivity |].
        destruct (String.eqb prim "std_slice") eqn:Eslice; [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); rewrite (IHr r (Pd_i port r Hp Hw)); reflexivity | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); reflexivity] |].
        destruct (String.eqb prim "std_pad") eqn:Eslicep; [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); rewrite (IHr r (Pd_i port r Hp Hw)); reflexivity | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); reflexivity] |].
destruct (String.eqb prim "std_signext") eqn:Esgn1; [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); rewrite (IHr r (Pd_i port r Hp Hw)); reflexivity | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); reflexivity] |].
        destruct (String.eqb prim "std_add") eqn:Eadd; [apply String.eqb_eq in Eadd; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_sub") eqn:Esub; [apply String.eqb_eq in Esub; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_and") eqn:Eand; [apply String.eqb_eq in Eand; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_or") eqn:Eor; [apply String.eqb_eq in Eor; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_xor") eqn:Exor; [apply String.eqb_eq in Exor; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_eq") eqn:Eeq; [apply String.eqb_eq in Eeq; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_lsh") eqn:Elsh; [apply String.eqb_eq in Elsh; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_rsh") eqn:Ersh; [apply String.eqb_eq in Ersh; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_lt") eqn:Elt; [apply String.eqb_eq in Elt; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_le") eqn:Ele; [apply String.eqb_eq in Ele; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_gt") eqn:Egt; [apply String.eqb_eq in Egt; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_ge") eqn:Ege; [apply String.eqb_eq in Ege; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_neq") eqn:Eneq; [apply String.eqb_eq in Eneq; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_slt") eqn:EneqZ0; [apply String.eqb_eq in EneqZ0; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "slt"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "slt"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_sle") eqn:EneqZ1; [apply String.eqb_eq in EneqZ1; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "sle"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "sle"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_sgt") eqn:EneqZ2; [apply String.eqb_eq in EneqZ2; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "sgt"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "sgt"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_sge") eqn:EneqZ3; [apply String.eqb_eq in EneqZ3; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "sge"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "sge"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_srsh") eqn:EneqZ3R; [apply String.eqb_eq in EneqZ3R; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "asr"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "asr"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); rewrite (IHr r (Pd_i port r Hp Hw)); reflexivity | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); reflexivity] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); rewrite (IHr r (Pd_i port r Hp Hw)); reflexivity | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw); reflexivity] |].
        reflexivity.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw; [rewrite (wire_lookup_app_right port w1 w2 r (HmissP port Hp) Hw); rewrite (IHr r (Pd_w port r Hp Hw)); reflexivity |].
        rewrite (wire_lookup_app_right_none port w1 w2 (HmissP port Hp) Hw).
        destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw2; [rewrite (wire_lookup_app_right (strip_out port ++ ".in") w1 w2 r2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw2); rewrite (IHr r2 (Pd_i port r2 Hp Hw2)); reflexivity | rewrite (wire_lookup_app_right_none (strip_out port ++ ".in") w1 w2 (HmissQ (strip_out port ++ ".in") (Pd_iq port Hp)) Hw2); reflexivity].
Qed.

Lemma group_r_in_wires_app_right_spec : forall f width regs cells w1 w2 groups g (P Q : string -> Prop),
  (forall port, P port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P (strip_out port ++ ".right")) ->
  (forall port r, P port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> Q (strip_out port ++ ".in")) ->
  (forall port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall p, P p -> wire_lookup p w1 = None) ->
  (forall p, Q p -> wire_lookup p w1 = None) ->
  (forall rhs, P (rhs_port rhs) -> eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) rhs = eval_rhs f width regs (fun _ => 0) cells w2 rhs) ->
  (forall g0 conns reg0 rhs0, In (calyx_Group g0 conns) groups -> find_in conns = Some (reg0, rhs0) -> P (rhs_port rhs0)) ->
  group_r_in f width regs (fun _ => 0) cells (w1 ++ w2) groups g = group_r_in f width regs (fun _ => 0) cells w2 groups g.
Proof.
  intros f width regs cells w1 w2 groups g P Q Pd_l Pd_r Pd_i Pd_iq Pd_w HmissP HmissQ Erh Prh_grp.
  induction groups as [|gr rest IH]; simpl.
  - reflexivity.
  - destruct gr as [n conns | n conns]; simpl.
    + destruct (String.eqb n g) eqn:E.
      * destruct (find_in conns) as [[reg rhs]|] eqn:F.
        -- rewrite (Erh rhs (Prh_grp n conns reg rhs (or_introl eq_refl) F)). reflexivity.
        -- reflexivity.
      * apply IH. intros g0 conns0 reg0 rhs0 Hin F. apply (Prh_grp g0 conns0 reg0 rhs0 (or_intror Hin) F).
    + apply IH. intros g0 conns0 reg0 rhs0 Hin F. apply (Prh_grp g0 conns0 reg0 rhs0 (or_intror Hin) F).
Qed.

Lemma eval_wires_app_left_spec : forall f width regs cells w1 w2 (P Q : string -> Prop),
  (forall port, P port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P (strip_out port ++ ".right")) ->
  (forall port, P port -> cell_prim (strip_out port) cells = Some "std_cat" -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> cell_prim (strip_out port) cells = Some "std_cat" -> P (strip_out port ++ ".right")) ->
  (forall port r, P port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> Q (strip_out port ++ ".in")) ->
  (forall port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> wire_lookup port w2 = None) ->
  (forall port, Q port -> wire_lookup port w1 <> None) ->
  (forall rhs, P (rhs_port rhs) -> eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) rhs = eval_rhs f width regs (fun _ => 0) cells w1 rhs) /\
  (forall port, P port -> eval_port f width regs (fun _ => 0) cells (w1 ++ w2) port = eval_port f width regs (fun _ => 0) cells w1 port).
Proof.
  intros f width regs cells w1 w2 P Q Pd_l Pd_r Pd_lc Pd_rc Pd_i Pd_iq Pd_w HmissP Hn.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl; reflexivity.
  - split.
    + intros rhs Prh. simpl. destruct rhs as [s | w v]; simpl; [| reflexivity].
      apply (IHp s Prh).
    + intros port Hp. simpl.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_cat") eqn:Ecat; [apply String.eqb_eq in Ecat; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_lc port Hp Hcp)); rewrite (IHp (strip_out port ++ ".right") (Pd_rc port Hp Hcp)); reflexivity |].
        destruct (String.eqb prim "std_slice"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [rewrite Hw1; rewrite (IHr r (Pd_i port r Hp Hw)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r1|] eqn:Hw1'; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r1) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1'; reflexivity); rewrite Hw in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1']] |].
        destruct (String.eqb prim "std_pad"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [rewrite Hw1; rewrite (IHr r (Pd_i port r Hp Hw)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r1|] eqn:Hw1'; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r1) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1'; reflexivity); rewrite Hw in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1']] |].
destruct (String.eqb prim "std_signext"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [rewrite Hw1; rewrite (IHr r (Pd_i port r Hp Hw)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r1|] eqn:Hw1'; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r1) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1'; reflexivity); rewrite Hw in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1']] |].
        destruct (String.eqb prim "std_add") eqn:Eadd; [apply String.eqb_eq in Eadd; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "add"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_sub") eqn:Esub; [apply String.eqb_eq in Esub; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "sub"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_and") eqn:Eand; [apply String.eqb_eq in Eand; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "and"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_or") eqn:Eor; [apply String.eqb_eq in Eor; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "or"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_xor") eqn:Exor; [apply String.eqb_eq in Exor; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "xor"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_eq") eqn:Eeq; [apply String.eqb_eq in Eeq; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "eq"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_lsh") eqn:Elsh; [apply String.eqb_eq in Elsh; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "lsl"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_rsh") eqn:Ersh; [apply String.eqb_eq in Ersh; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "lsr"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_lt") eqn:Elt; [apply String.eqb_eq in Elt; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "lt"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_le") eqn:Ele; [apply String.eqb_eq in Ele; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "le"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_gt") eqn:Egt; [apply String.eqb_eq in Egt; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "gt"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_ge") eqn:Ege; [apply String.eqb_eq in Ege; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "ge"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_neq") eqn:Eneq; [apply String.eqb_eq in Eneq; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "neq"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_slt") eqn:EneqZ0; [apply String.eqb_eq in EneqZ0; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "slt"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "slt"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_sle") eqn:EneqZ1; [apply String.eqb_eq in EneqZ1; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "sle"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "sle"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_sgt") eqn:EneqZ2; [apply String.eqb_eq in EneqZ2; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "sgt"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "sgt"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_sge") eqn:EneqZ3; [apply String.eqb_eq in EneqZ3; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "sge"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "sge"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_srsh") eqn:EneqZ3R; [apply String.eqb_eq in EneqZ3R; subst prim; rewrite (IHp (strip_out port ++ ".left") (Pd_l port Hp ltac:(exists "asr"; unfold binop_prim; simpl; exact Hcp))); rewrite (IHp (strip_out port ++ ".right") (Pd_r port Hp ltac:(exists "asr"; unfold binop_prim; simpl; exact Hcp))); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [rewrite Hw1; rewrite (IHr r (Pd_i port r Hp Hw)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r1|] eqn:Hw1'; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r1) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1'; reflexivity); rewrite Hw in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1']] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [rewrite Hw1; rewrite (IHr r (Pd_i port r Hp Hw)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r1|] eqn:Hw1'; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r1) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1'; reflexivity); rewrite Hw in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1']] |].
        reflexivity.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw; [destruct (wire_lookup_app_some_w1 port w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [rewrite Hw1; rewrite (IHr r (Pd_w port r Hp Hw)); reflexivity | exfalso; rewrite (HmissP port Hp) in Hw2; discriminate] |].
        rewrite (wire_lookup_app_left_none port w1 w2 (HmissP port Hp) Hw).
        destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw2; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r2 Hw2) as [Hw3 | [Hw3n Hw4]]; [rewrite Hw3; rewrite (IHr r2 (Pd_i port r2 Hp Hw2)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw3n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r3|] eqn:Hw5; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r3) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw5; reflexivity); rewrite Hw2 in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw5]].
Qed.

Lemma group_r_in_wires_app_left_spec : forall f width regs cells w1 w2 groups g (P Q : string -> Prop),
  (forall port, P port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P (strip_out port ++ ".left")) ->
  (forall port, P port -> (exists op, cell_prim (strip_out port) cells = Some (binop_prim op)) -> P (strip_out port ++ ".right")) ->
  (forall port r, P port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> Q (strip_out port ++ ".in")) ->
  (forall port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall p, P p -> wire_lookup p w2 = None) ->
  (forall p, Q p -> wire_lookup p w1 <> None) ->
  (forall rhs, P (rhs_port rhs) -> eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) rhs = eval_rhs f width regs (fun _ => 0) cells w1 rhs) ->
  (forall g0 conns reg0 rhs0, In (calyx_Group g0 conns) groups -> find_in conns = Some (reg0, rhs0) -> P (rhs_port rhs0)) ->
  group_r_in f width regs (fun _ => 0) cells (w1 ++ w2) groups g = group_r_in f width regs (fun _ => 0) cells w1 groups g.
Proof.
  intros f width regs cells w1 w2 groups g P Q Pd_l Pd_r Pd_i Pd_iq Pd_w HmissP Hn Erh Prh_grp.
  induction groups as [|gr rest IH]; simpl.
  - reflexivity.
  - destruct gr as [n conns | n conns]; simpl.
    + destruct (String.eqb n g) eqn:E.
      * destruct (find_in conns) as [[reg rhs]|] eqn:F.
        -- rewrite (Erh rhs (Prh_grp n conns reg rhs (or_introl eq_refl) F)). reflexivity.
        -- reflexivity.
      * apply IH. intros g0 conns0 reg0 rhs0 Hin F. apply (Prh_grp g0 conns0 reg0 rhs0 (or_intror Hin) F).
    + apply IH. intros g0 conns0 reg0 rhs0 Hin F. apply (Prh_grp g0 conns0 reg0 rhs0 (or_intror Hin) F).
Qed.

Lemma a2_conn_port_a1 : forall n1 n2 port, a2_conn_port n1 n2 port -> a1_conn_port n2 port.
Proof.
  intros n1 n2 port Hp. destruct Hp as [Hl | [Hr | [Hi | [[lhs [Hw Hnu]] | [Hcl | Hcr]]]]].
  - destruct Hl as [op [m [Hle [Hm Hp']]]]. subst port. unfold a1_conn_port. left. exists op, m. split; [exact Hm | reflexivity].
  - destruct Hr as [op [m [Hle [Hm Hp']]]]. subst port. unfold a1_conn_port. right. left. exists op, m. split; [exact Hm | reflexivity].
  - destruct Hi as [m [Hle [Hm Hp']]]. subst port. unfold a1_conn_port. right. right. left. exists m. split; [exact Hm | reflexivity].
  - subst port. unfold a1_conn_port. right. right. right. left. exists lhs. split; [reflexivity | exact Hnu].
  - destruct Hcl as [m [Hle [Hm Hp']]]. subst port. unfold a1_conn_port. right. right. right. right. left. exists m. split; [exact Hm | reflexivity].
  - destruct Hcr as [m [Hle [Hm Hp']]]. subst port. unfold a1_conn_port. right. right. right. right. right. exists m. split; [exact Hm | reflexivity].
Qed.

Lemma a2_conn_port_arith_a1 : forall n1 n2 port, a2_conn_port_arith n1 n2 port -> a1_conn_port_arith n2 port.
Proof.
  intros n1 n2 port Hp. destruct Hp as [[op [m [Hle [Hm Hp']]]] | [[op [m [Hle [Hm Hp']]]] | [[m [Hle [Hm Hp']]] | [m [Hle [Hm Hp']]]]]].
  - subst port. unfold a1_conn_port_arith. left. exists op, m. split; [exact Hm | reflexivity].
  - subst port. unfold a1_conn_port_arith. right. left. exists op, m. split; [exact Hm | reflexivity].
  - subst port. unfold a1_conn_port_arith. right. right. left. exists m. split; [exact Hm | reflexivity].
  - subst port. unfold a1_conn_port_arith. right. right. right. exists m. split; [exact Hm | reflexivity].
Qed.

Lemma a2_conn_port_arith_cell_none : forall n1 n2 cells port, cells_dot_free cells = true -> a2_conn_port_arith n1 n2 port -> cell_prim (strip_out port) cells = None.
Proof.
  intros n1 n2 cells port Hdot Hpc. apply (a1_conn_port_arith_cell_none n2 cells port Hdot (a2_conn_port_arith_a1 n1 n2 port Hpc)).
Qed.


Lemma a2_conn_port_mono : forall lo lo' hi port, lo' <= lo -> a2_conn_port lo hi port -> a2_conn_port lo' hi port.
Proof.
  intros lo lo' hi port Hle Hp. destruct Hp as [Hl | [Hr | [Hi | [[lhs [Hw Hnu]] | [Hcl | Hcr]]]]].
  - destruct Hl as [op [m [Hlo [Hm Hp']]]]. subst port. unfold a2_conn_port. left. exists op, m. split; [lia | split; [exact Hm | reflexivity]].
  - destruct Hr as [op [m [Hlo [Hm Hp']]]]. subst port. unfold a2_conn_port. right. left. exists op, m. split; [lia | split; [exact Hm | reflexivity]].
  - destruct Hi as [m [Hlo [Hm Hp']]]. subst port. unfold a2_conn_port. right. right. left. exists m. split; [lia | split; [exact Hm | reflexivity]].
  - subst port. unfold a2_conn_port. right. right. right. left. exists lhs. split; [reflexivity | exact Hnu].
  - destruct Hcl as [m [Hlo [Hm Hp']]]. subst port. unfold a2_conn_port. right. right. right. right. left. exists m. split; [lia | split; [exact Hm | reflexivity]].
  - destruct Hcr as [m [Hlo [Hm Hp']]]. subst port. unfold a2_conn_port. right. right. right. right. right. exists m. split; [lia | split; [exact Hm | reflexivity]].
Qed.

Lemma a2_conn_port_arith_mono : forall lo lo' hi port, lo' <= lo -> a2_conn_port_arith lo hi port -> a2_conn_port_arith lo' hi port.
Proof.
  intros lo lo' hi port Hle Hp. destruct Hp as [[op [m [Hlo [Hm Hp']]]] | [[op [m [Hlo [Hm Hp']]]] | [[m [Hlo [Hm Hp']]] | [m [Hlo [Hm Hp']]]]]].
  - subst port. unfold a2_conn_port_arith. left. exists op, m. split; [lia | split; [exact Hm | reflexivity]].
  - subst port. unfold a2_conn_port_arith. right. left. exists op, m. split; [lia | split; [exact Hm | reflexivity]].
  - subst port. unfold a2_conn_port_arith. right. right. left. exists m. split; [lia | split; [exact Hm | reflexivity]].
  - subst port. unfold a2_conn_port_arith. right. right. right. exists m. split; [lia | split; [exact Hm | reflexivity]].
Qed.

(* ccd lift: if a control is closed w.r.t. wires w / groups g, then it is closed
   w.r.t. any wires w' / groups g' provided (a) every closed_rhs over w is closed
   over w', and (b) g' is groups_closed over w'.  (The Enable case only needs (b),
   the If case only needs (a); the Seq case recurses.) *)
Lemma ccd_lift_full : forall d, forall f width regs cells w w' g g' c,
  (forall rhs, closed_rhs f width regs cells w rhs -> closed_rhs f width regs cells w' rhs) ->
  groups_closed f width regs cells w' g' ->
  control_closed_depth2 d f width regs cells w g c ->
  control_closed_depth2 d f width regs cells w' g' c.
Proof.
  induction d as [|d' IH]; intros f width regs cells w w' g g' c Crhs Hgc' Hccd.
  - simpl in Hccd. destruct c as [steps | gname | cond tb fb]; simpl in Hccd.
    + exfalso; exact Hccd.
    + exact Hgc'.
    + exfalso; exact Hccd.
  - simpl in Hccd. destruct c as [steps | gname | cond tb fb]; simpl in Hccd; simpl.
    + apply Forall_forall. intros x Hx. apply Forall_forall with (x := x) in Hccd; [exact (IH f width regs cells w w' g g' x Crhs Hgc' Hccd) | exact Hx].
    + exact Hgc'.
    + destruct Hccd as [Hc [Ht Hf]]. split; [exact (Crhs cond Hc) | split; [exact (IH f width regs cells w w' g g' tb Crhs Hgc' Ht) | exact (IH f width regs cells w w' g g' fb Crhs Hgc' Hf)]].
Qed.

Lemma closed_port_mono : forall b f' width regs cells wires port,
  b <= f' -> closed_port b width regs cells wires port -> closed_port f' width regs cells wires port.
Proof.
  intros b f'. induction f' as [|f'' IH]; intros width regs cells wires port Hle H.
  - assert (b = 0) by lia. subst. exact H.
  - destruct (Nat.eq_dec b (S f'')) as [Hb | Hb]; [subst; exact H |].
    destruct (closed_mono f'') as [_ Cp]. exact (Cp width regs cells wires port (IH width regs cells wires port ltac:(lia) H)).
Qed.

Lemma eval_port_mono_multi : forall f width regs cells wires port,
  closed_port f width regs cells wires port -> forall f', f <= f' -> eval_port f width regs (fun _ => 0) cells wires port = eval_port f' width regs (fun _ => 0) cells wires port.
Proof.
  intros f width regs cells wires port Hcl f' Hle.
  induction f' as [|f'' IH]; [assert (f = 0) by lia; subst; reflexivity |].
  destruct (Nat.eq_dec f (S f'')) as [He | He]; [subst; reflexivity |].
  destruct f'' as [|f''']; [exfalso; assert (f = 0) by lia; subst; simpl in Hcl; exact Hcl |].
  transitivity (eval_port (S f''') width regs (fun _ => 0) cells wires port).
  - apply (IH ltac:(lia)).
  - destruct (eval_mono f''') as [_ Ep]. apply (Ep width regs cells wires port (closed_port_mono f (S f''') width regs cells wires port ltac:(lia) Hcl)).
Qed.

Lemma fuel_depth_ge_1 : forall c, 1 <= fuel_depth c.
Proof. intros c; destruct c; cbn [fuel_depth]; lia. Qed.

Lemma length_le_list_fuel : forall steps, length steps <= list_fuel steps.
Proof. induction steps as [|s rest IH]; cbn [length list_fuel]; [lia |]. pose proof (fuel_depth_ge_1 s). lia. Qed.

Lemma fuel_depth_seq_steps_le : forall c, fuel_depth c <= fuel_depth (calyx_Seq (seq_steps c)).
Proof. intros c; destruct c; cbn [fuel_depth seq_steps list_fuel]; lia. Qed.

Lemma fuel_depth_seq_append_le : forall c1 c2, fuel_depth c1 <= fuel_depth (calyx_Seq (seq_steps c1 ++ seq_steps c2)).
Proof.
  intros c1 c2.
  transitivity (fuel_depth (calyx_Seq (seq_steps c1))).
  - apply fuel_depth_seq_steps_le.
  - cbn [fuel_depth]. apply Nat.add_le_mono_l. apply (list_fuel_app (seq_steps c1) (seq_steps c2)).
Qed.

Lemma list_fuel_app_r : forall steps1 steps2, list_fuel steps2 <= list_fuel (steps1 ++ steps2).
Proof.
  induction steps1 as [|s rest IH]; intros steps2; cbn [list_fuel app].
  - lia.
  - transitivity (list_fuel (rest ++ steps2)); [apply IH | cbn [list_fuel]; lia].
Qed.

Lemma fuel_depth_seq_append_le_r : forall c1 c2, fuel_depth c2 <= fuel_depth (calyx_Seq (seq_steps c1 ++ seq_steps c2)).
Proof.
  intros c1 c2.
  transitivity (fuel_depth (calyx_Seq (seq_steps c2))).
  - apply fuel_depth_seq_steps_le.
  - cbn [fuel_depth]. apply Nat.add_le_mono_l. apply (list_fuel_app_r (seq_steps c1) (seq_steps c2)).
Qed.

(* regs-independence of eval: eval_rhs/eval_port never read `regs` when `cells`
   contains no std_reg cell. *)
Lemma eval_regs_irr : forall f,
  (forall width regs regs' cells wires rhs, (forall name, cell_prim name cells <> Some "std_reg") -> (forall r, is_input_port r = true -> regs r = regs' r) -> eval_rhs f width regs (fun _ => 0) cells wires rhs = eval_rhs f width regs' (fun _ => 0) cells wires rhs) /\
  (forall width regs regs' cells wires port, (forall name, cell_prim name cells <> Some "std_reg") -> (forall r, is_input_port r = true -> regs r = regs' r) -> eval_port f width regs (fun _ => 0) cells wires port = eval_port f width regs' (fun _ => 0) cells wires port).
Proof.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl; reflexivity.
  - split.
    + intros width regs regs' cells wires rhs Hn Hni. simpl. destruct rhs as [s | w v]; simpl; [| reflexivity].
      apply (IHp width regs regs' cells wires s Hn Hni).
    + intros width regs regs' cells wires port Hn Hni. simpl.
      destruct (is_input_port port) eqn:Ei; [apply (Hni port Ei) |].
      simpl.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * destruct (String.eqb prim "std_reg") eqn:E; [apply String.eqb_eq in E; subst prim; exfalso; exact (Hn (strip_out port) Hcp) |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_cat"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_slice"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [rewrite (IHr width regs regs' cells wires r Hn Hni); reflexivity | reflexivity] |].
        destruct (String.eqb prim "std_pad"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [rewrite (IHr width regs regs' cells wires r Hn Hni); reflexivity | reflexivity] |].
destruct (String.eqb prim "std_signext"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [rewrite (IHr width regs regs' cells wires r Hn Hni); reflexivity | reflexivity] |].
        destruct (String.eqb prim "std_add"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_sub"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_and"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_or"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_xor"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_eq"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_lsh"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_rsh"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_lt"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_le"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_gt"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_ge"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_neq"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_slt"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_sle"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_sgt"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_sge"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_srsh"); [rewrite (IHp width regs regs' cells wires (strip_out port ++ ".left") Hn Hni); rewrite (IHp width regs regs' cells wires (strip_out port ++ ".right") Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [rewrite (IHr width regs regs' cells wires r Hn Hni); reflexivity | reflexivity] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [rewrite (IHr width regs regs' cells wires r Hn Hni); reflexivity | reflexivity] |].
        reflexivity.
      * destruct (wire_lookup port wires) as [r|] eqn:Hw; [rewrite (IHr width regs regs' cells wires r Hn Hni); reflexivity |].
        destruct (wire_lookup (strip_out port ++ ".in") wires) as [r2|] eqn:Hw2; [rewrite (IHr width regs regs' cells wires r2 Hn Hni); reflexivity | reflexivity].
Qed.

Lemma cell_prim_some_in : forall cells name p, cell_prim name cells = Some p -> (exists w, In (calyx_Cell name p w) cells) \/ (exists ws, In (calyx_CellW name p ws) cells).
Proof.
  induction cells as [|[n p' w | n p' ws] rest IH]; intros name p H; simpl in H.
  - discriminate.
  - destruct (String.eqb name n) eqn:E.
    + apply String.eqb_eq in E. subst n. inversion H; subst. left. exists w. left. reflexivity.
    + apply IH in H. destruct H as [[w' Hw'] | [ws' Hws']]; [left; exists w'; right; exact Hw' | right; exists ws'; right; exact Hws'].
  - destruct (String.eqb name n) eqn:E.
    + apply String.eqb_eq in E. subst n. inversion H; subst. right. exists ws. left. reflexivity.
    + apply IH in H. destruct H as [[w' Hw'] | [ws' Hws']]; [left; exists w'; right; exact Hw' | right; exists ws'; right; exact Hws'].
Qed.

Lemma binop_prim_neq_std_reg : forall op, binop_prim op <> "std_reg".
Proof.
  intros op. unfold binop_prim.
  destruct (String.eqb op "sub") eqn:E1; [apply String.eqb_eq in E1; subst op; simpl; discriminate |].
  destruct (String.eqb op "and") eqn:E2; [apply String.eqb_eq in E2; subst op; simpl; discriminate |].
  destruct (String.eqb op "or") eqn:E3; [apply String.eqb_eq in E3; subst op; simpl; discriminate |].
  destruct (String.eqb op "xor") eqn:E4; [apply String.eqb_eq in E4; subst op; simpl; discriminate |].
  destruct (String.eqb op "eq") eqn:E5; [apply String.eqb_eq in E5; subst op; simpl; discriminate |].
  destruct (String.eqb op "lsl") eqn:E6; [apply String.eqb_eq in E6; subst op; simpl; discriminate |].
  destruct (String.eqb op "lsr") eqn:E7; [apply String.eqb_eq in E7; subst op; simpl; discriminate |].
  destruct (String.eqb op "lt") eqn:E8; [apply String.eqb_eq in E8; subst op; simpl; discriminate |].
  destruct (String.eqb op "le") eqn:E9; [apply String.eqb_eq in E9; subst op; simpl; discriminate |].
  destruct (String.eqb op "gt") eqn:E10; [apply String.eqb_eq in E10; subst op; simpl; discriminate |].
  destruct (String.eqb op "ge") eqn:E11; [apply String.eqb_eq in E11; subst op; simpl; discriminate |].
  destruct (String.eqb op "neq") eqn:E12; [apply String.eqb_eq in E12; subst op; simpl; discriminate |].
  destruct (String.eqb op "slt") eqn:E13; [apply String.eqb_eq in E13; subst op; simpl; discriminate |].
  destruct (String.eqb op "sle") eqn:E14; [apply String.eqb_eq in E14; subst op; simpl; discriminate |].
  destruct (String.eqb op "sgt") eqn:E15; [apply String.eqb_eq in E15; subst op; simpl; discriminate |].
  destruct (String.eqb op "sge") eqn:E16; [apply String.eqb_eq in E16; subst op; simpl; discriminate |].
  destruct (String.eqb op "asr") eqn:E17; [apply String.eqb_eq in E17; subst op; simpl; discriminate |].
  simpl; discriminate.
Qed.


Lemma eval_wires_app_left : forall f (P Q : string -> Prop),
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".left")) ->
  (forall cells port, P port -> cell_prim (strip_out port) cells <> None -> P (strip_out port ++ ".right")) ->
  (forall w1 w2 port r, P port -> wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall port, P port -> Q (strip_out port ++ ".in")) ->
  (forall w1 w2 port r, P port -> wire_lookup port (w1 ++ w2) = Some r -> P (rhs_port r)) ->
  (forall width regs cells w1 w2 rhs, (forall p, P p -> wire_lookup p w2 = None) -> (forall p, Q p -> wire_lookup p w1 <> None) -> P (rhs_port rhs) -> eval_rhs f width regs (fun _ => 0) cells (w1 ++ w2) rhs = eval_rhs f width regs (fun _ => 0) cells w1 rhs) /\
  (forall width regs cells w1 w2 port, (forall p, P p -> wire_lookup p w2 = None) -> (forall p, Q p -> wire_lookup p w1 <> None) -> P port -> eval_port f width regs (fun _ => 0) cells (w1 ++ w2) port = eval_port f width regs (fun _ => 0) cells w1 port).
Proof.
  intros f P Q Pd_l Pd_r Pd_i Pd_iq Pd_w.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl; reflexivity.
  - split.
    + intros width regs cells w1 w2 rhs HmissP Hn Prh. simpl. destruct rhs as [s | w v]; simpl; [| reflexivity].
      apply (IHp width regs cells w1 w2 s HmissP Hn Prh).
    + intros width regs cells w1 w2 port HmissP Hn Hp. simpl.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * destruct (String.eqb prim "std_reg"); [reflexivity |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_cat"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_slice"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [simpl; rewrite Hw1; rewrite (IHr width regs cells w1 w2 r HmissP Hn (Pd_i w1 w2 port r Hp Hw)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r1|] eqn:Hw1'; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r1) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1'; reflexivity); rewrite Hw in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1']] |].
        destruct (String.eqb prim "std_pad"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [simpl; rewrite Hw1; rewrite (IHr width regs cells w1 w2 r HmissP Hn (Pd_i w1 w2 port r Hp Hw)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r1|] eqn:Hw1'; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r1) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1'; reflexivity); rewrite Hw in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1']] |].
destruct (String.eqb prim "std_signext"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [simpl; rewrite Hw1; rewrite (IHr width regs cells w1 w2 r HmissP Hn (Pd_i w1 w2 port r Hp Hw)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r1|] eqn:Hw1'; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r1) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1'; reflexivity); rewrite Hw in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1']] |].
        destruct (String.eqb prim "std_add"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_sub"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_and"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_or"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_xor"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_eq"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_lsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_rsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_lt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_le"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_gt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_ge"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_neq"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_slt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_sle"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_sgt"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_sge"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_srsh"); [rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".left") HmissP Hn (Pd_l cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); rewrite (IHp width regs cells w1 w2 (strip_out port ++ ".right") HmissP Hn (Pd_r cells port Hp ltac:(intro Hc; rewrite Hcp in Hc; discriminate))); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [simpl; rewrite Hw1; rewrite (IHr width regs cells w1 w2 r HmissP Hn (Pd_i w1 w2 port r Hp Hw)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r1|] eqn:Hw1'; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r1) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1'; reflexivity); rewrite Hw in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1']] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r|] eqn:Hw; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [simpl; rewrite Hw1; rewrite (IHr width regs cells w1 w2 r HmissP Hn (Pd_i w1 w2 port r Hp Hw)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r1|] eqn:Hw1'; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r1) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw1'; reflexivity); rewrite Hw in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw1']] |].
        reflexivity.
      * destruct (wire_lookup port (w1 ++ w2)) as [r|] eqn:Hw; [destruct (wire_lookup_app_some_w1 port w1 w2 r Hw) as [Hw1 | [Hw1n Hw2]]; [simpl; rewrite Hw1; rewrite (IHr width regs cells w1 w2 r HmissP Hn (Pd_w w1 w2 port r Hp Hw)); reflexivity | exfalso; rewrite (HmissP port Hp) in Hw2; discriminate] |].
        rewrite (wire_lookup_app_left_none port w1 w2 (HmissP port Hp) Hw).
        destruct (wire_lookup (strip_out port ++ ".in") (w1 ++ w2)) as [r2|] eqn:Hw2; [destruct (wire_lookup_app_some_w1 (strip_out port ++ ".in") w1 w2 r2 Hw2) as [Hw21 | [Hw21n Hw22]]; [simpl; rewrite Hw21; rewrite (IHr width regs cells w1 w2 r2 HmissP Hn (Pd_i w1 w2 port r2 Hp Hw2)); reflexivity | exfalso; apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw21n] | exfalso; destruct (wire_lookup (strip_out port ++ ".in") w1) as [r3|] eqn:Hw5; [exfalso; assert (Hc : wire_lookup (strip_out port ++ ".in") (w1 ++ w2) = Some r3) by (rewrite (wire_lookup_app (strip_out port ++ ".in") w1 w2); rewrite Hw5; reflexivity); rewrite Hw2 in Hc; discriminate | apply (Hn (strip_out port ++ ".in") (Pd_iq port Hp)); exact Hw5]].
Qed.

Lemma closed_rhs_port_regs_irr : forall f,
  (forall width regs regs' cells wires rhs, closed_rhs f width regs cells wires rhs -> closed_rhs f width regs' cells wires rhs) /\
  (forall width regs regs' cells wires port, closed_port f width regs cells wires port -> closed_port f width regs' cells wires port).
Proof.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl in H; exact H.
  - split.
    + intros width regs regs' cells wires rhs H. simpl in *. destruct rhs; [apply (IHp width regs regs' cells wires s H) | exact H].
    + intros width regs regs' cells wires port H. simpl in *.
      destruct (is_input_port port) eqn:Ei; [exact I |].
      simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * destruct (String.eqb prim "std_reg"); [exact H |].
        destruct (String.eqb prim "std_mult_pipe"); [exact H |].
        destruct (String.eqb prim "std_cat"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_slice"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [apply (IHr width regs regs' cells wires r H) | exact H] |].
        destruct (String.eqb prim "std_pad"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [apply (IHr width regs regs' cells wires r H) | exact H] |].
destruct (String.eqb prim "std_signext"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [apply (IHr width regs regs' cells wires r H) | exact H] |].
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
        destruct (String.eqb prim "std_slt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_sle"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_sgt"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_sge"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_srsh"); [destruct H as [Hl Hr]; split; [apply (IHp width regs regs' cells wires (strip_out port ++ ".left") Hl) | apply (IHp width regs regs' cells wires (strip_out port ++ ".right") Hr)] |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [apply (IHr width regs regs' cells wires r H) | exact H] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [apply (IHr width regs regs' cells wires r H) | exact H] |].
        exact H.
      * destruct (wire_lookup port wires) as [r|] eqn:Hw; [apply (IHr width regs regs' cells wires r H) |].
        destruct (wire_lookup (strip_out port ++ ".in") wires) as [r2|] eqn:Hw2; [apply (IHr width regs regs' cells wires r2 H) | exact H].
Qed.

Fixpoint expr_regs_of_action (a : k_action) : list string :=
  match a with
  | KWrite _ e => expr_regs e
  | KAssign _ e => expr_regs e
  | KSeq a1 a2 => List.app (expr_regs_of_action a1) (expr_regs_of_action a2)
  | KIf c tb fb => List.app (expr_regs c) (List.app (expr_regs_of_action tb) (expr_regs_of_action fb))
  | KMemWrite _ _ _ => nil
  | KSkip => nil
  | KUnsupported _ => nil
  end.

Lemma lower_control_enable_register : forall width n gname a g,
  control_enables g (lower_control width n gname a) -> exists reg e, In (KWrite reg e) (sub_actions a).
Proof.
  intros width n gname a g. revert width n gname g. induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what].
  - intros width n gname g Hce. exists reg, e; unfold sub_actions; cbn; auto.
  - intros width n gname g Hce. unfold lower_control in Hce. cbn [lower_action fst snd] in Hce. destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd] in Hce. inversion Hce as [steps Hse | | |]; inversion Hse.
  - intros width n gname g Hce. unfold lower_control in Hce. cbn [lower_action fst snd] in Hce.
    destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd] in Hce.
    inversion Hce as [steps Hsteps | | |]. apply steps_enables_app in Hsteps. destruct Hsteps as [Hs1 | Hs2].
    + apply (steps_enables_seq_control g c1) in Hs1. assert (Hc1' : control_enables g (lower_control width n (gname ++ "a") a1)) by (unfold lower_control; rewrite Ea1; cbn [fst snd]; exact Hs1). destruct (IHa1 width n (gname ++ "a") g Hc1') as [reg0 [e0 Hin]]. exists reg0, e0. apply (sub_actions_in_seq_l a1 a2 (KWrite reg0 e0) Hin).
    + apply (steps_enables_seq_control g c2) in Hs2. assert (Hc2' : control_enables g (lower_control width n1 (gname ++ "b") a2)) by (unfold lower_control; rewrite Ea2; cbn [fst snd]; exact Hs2). destruct (IHa2 width n1 (gname ++ "b") g Hc2') as [reg0 [e0 Hin]]. exists reg0, e0. apply (sub_actions_in_seq_r a1 a2 (KWrite reg0 e0) Hin).
  - intros width n gname g Hce. unfold lower_control in Hce. cbn [lower_action fst snd] in Hce.
    destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd] in Hce.
    inversion Hce as [ | | cond0 tb0 fb0 Ht | cond0 tb0 fb0 Hf].
    + assert (Ht' : control_enables g (lower_control width nc (gname ++ "t") tb)) by (unfold lower_control; rewrite Et; cbn [fst snd]; exact Ht). destruct (IHtb width nc (gname ++ "t") g Ht') as [reg0 [e0 Hin]]. exists reg0, e0. apply (sub_actions_in_if_l c tb fb (KWrite reg0 e0) Hin).
    + assert (Hf' : control_enables g (lower_control width nt (gname ++ "f") fb)) by (unfold lower_control; rewrite Ef; cbn [fst snd]; exact Hf). destruct (IHfb width nt (gname ++ "f") g Hf') as [reg0 [e0 Hin]]. exists reg0, e0. apply (sub_actions_in_if_r c tb fb (KWrite reg0 e0) Hin).
  - intros width n gname g Hce. unfold lower_control in Hce. cbn [lower_action fst snd] in Hce. inversion Hce as [steps Hse | | |]; inversion Hse.
  - intros width n gname g Hce. unfold lower_control in Hce. cbn [lower_action fst snd] in Hce. inversion Hce as [steps Hse | | |]; inversion Hse.
  - intros width n gname g Hce. unfold lower_control in Hce. cbn [lower_action fst snd] in Hce. inversion Hce as [steps Hse | | |]; inversion Hse.
Qed.


Lemma exec_action_fst_regs_unwritten : forall a width regs env r,
  (forall reg e, In (KWrite reg e) (sub_actions a) -> reg <> r) ->
  fst (exec_action width a regs env) r = regs r.
Proof.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width regs env r Hnw; cbn [exec_action fst].
  - unfold reg_update. destruct (String.eqb r reg) eqn:Eeq; [exfalso; apply (Hnw reg e ltac:(unfold sub_actions; cbn; left; reflexivity)); symmetry; apply String.eqb_eq; exact Eeq | reflexivity].
  - reflexivity.
  - destruct (exec_action width a1 regs env) as [r1 env1] eqn:Ea. cbn [exec_action fst].
    rewrite (IHa2 width r1 env1 r ltac:(intros reg0 e0 H; apply (Hnw reg0 e0 (sub_actions_in_seq_r a1 a2 (KWrite reg0 e0) H)))).
    pose proof (f_equal fst Ea) as Hfst. simpl in Hfst. rewrite <- Hfst.
    rewrite (IHa1 width regs env r ltac:(intros reg0 e0 H; apply (Hnw reg0 e0 (sub_actions_in_seq_l a1 a2 (KWrite reg0 e0) H)))). reflexivity.
  - destruct (Nat.eqb (eval_expr width regs env c) 0).
    + apply (IHfb width regs env r ltac:(intros reg0 e0 H; apply (Hnw reg0 e0 (sub_actions_in_if_r c tb fb (KWrite reg0 e0) H)))).
    + apply (IHtb width regs env r ltac:(intros reg0 e0 H; apply (Hnw reg0 e0 (sub_actions_in_if_l c tb fb (KWrite reg0 e0) H)))).
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma ccd_lift_full_conds : forall d, forall f width regs cells w w' g g' c,
  (forall rhs, In rhs (conds_of c) -> closed_rhs f width regs cells w rhs -> closed_rhs f width regs cells w' rhs) ->
  groups_closed f width regs cells w' g' ->
  control_closed_depth2 d f width regs cells w g c ->
  control_closed_depth2 d f width regs cells w' g' c.
Proof.
  induction d as [|d' IH]; intros f width regs cells w w' g g' c Crhs Hgc' Hccd.
  - simpl in Hccd. destruct c as [steps | gname | cond tb fb]; simpl in Hccd.
    + exfalso; exact Hccd.
    + exact Hgc'.
    + exfalso; exact Hccd.
  - simpl in Hccd. destruct c as [steps | gname | cond tb fb]; simpl in Hccd; simpl.
    + apply Forall_forall. intros x Hx. apply Forall_forall with (x := x) in Hccd; [| exact Hx].
      apply (IH f width regs cells w w' g g' x (fun rhs Hin Hr => Crhs rhs ltac:(cbn [conds_of]; apply (proj2 (List.in_flat_map conds_of steps rhs)); exists x; split; [exact Hx | exact Hin]) Hr) Hgc' Hccd).
    + exact Hgc'.
    + destruct Hccd as [Hc [Ht Hf]]. split; [exact (Crhs cond ltac:(cbn [conds_of]; left; reflexivity) Hc) | split; [apply (IH f width regs cells w w' g g' tb (fun rhs Hin Hr => Crhs rhs ltac:(cbn [conds_of]; right; apply in_app_iff; left; exact Hin) Hr) Hgc' Ht) | apply (IH f width regs cells w w' g g' fb (fun rhs Hin Hr => Crhs rhs ltac:(cbn [conds_of]; right; apply in_app_iff; right; exact Hin) Hr) Hgc' Hf)]].
Qed.

Lemma in_action_binops_seq_l : forall a1 a2 op, In op (action_binops a1) -> In op (action_binops (KSeq a1 a2)).
Proof. intros. cbn [action_binops]. apply in_app_iff. left. exact H. Qed.
Lemma in_action_binops_seq_r : forall a1 a2 op, In op (action_binops a2) -> In op (action_binops (KSeq a1 a2)).
Proof. intros. cbn [action_binops]. apply in_app_iff. right. exact H. Qed.
Lemma in_action_unops_seq_l : forall a1 a2 op, In op (action_unops a1) -> In op (action_unops (KSeq a1 a2)).
Proof. intros. cbn [action_unops]. apply in_app_iff. left. exact H. Qed.
Lemma in_action_unops_seq_r : forall a1 a2 op, In op (action_unops a2) -> In op (action_unops (KSeq a1 a2)).
Proof. intros. cbn [action_unops]. apply in_app_iff. right. exact H. Qed.
Lemma in_action_binops_if_c : forall c tb fb op, In op (expr_binops c) -> In op (action_binops (KIf c tb fb)).
Proof. intros. cbn [action_binops]. apply in_app_iff. left. exact H. Qed.
Lemma in_action_binops_if_t : forall c tb fb op, In op (action_binops tb) -> In op (action_binops (KIf c tb fb)).
Proof. intros. cbn [action_binops]. apply in_app_iff. right. apply in_app_iff. left. exact H. Qed.
Lemma in_action_binops_if_f : forall c tb fb op, In op (action_binops fb) -> In op (action_binops (KIf c tb fb)).
Proof. intros. cbn [action_binops]. apply in_app_iff. right. apply in_app_iff. right. exact H. Qed.
Lemma in_action_unops_if_c : forall c tb fb op, In op (expr_unops c) -> In op (action_unops (KIf c tb fb)).
Proof. intros. cbn [action_unops]. apply in_app_iff. left. exact H. Qed.
Lemma in_action_unops_if_t : forall c tb fb op, In op (action_unops tb) -> In op (action_unops (KIf c tb fb)).
Proof. intros. cbn [action_unops]. apply in_app_iff. right. apply in_app_iff. left. exact H. Qed.
Lemma in_action_unops_if_f : forall c tb fb op, In op (action_unops fb) -> In op (action_unops (KIf c tb fb)).
Proof. intros. cbn [action_unops]. apply in_app_iff. right. apply in_app_iff. right. exact H. Qed.

(* ===== NEW helper: read-set tracking + regs-congruence ===== *)
Fixpoint reads_rhs_in (S : string -> Prop) (fuel width : nat) (cells : list calyx_cell) (wires : list calyx_connection) (rhs : calyx_rhs) : Prop :=
  match fuel with
  | 0 => True
  | S f => match rhs with
           | calyx_Sig s => reads_port_in S f width cells wires s
           | calyx_Const _ _ => True
           end
  end
with reads_port_in (S : string -> Prop) (fuel width : nat) (cells : list calyx_cell) (wires : list calyx_connection) (port : string) : Prop :=
  match fuel with
  | 0 => True
  | S f =>
      let base := strip_out port in
      match cell_prim base cells with
      | Some prim =>
          if String.eqb prim "std_reg" then S base
          else if String.eqb prim "std_mult_pipe" then True
          else if String.eqb prim "std_cat" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_slice" then
            match wire_lookup (base ++ ".in") wires with Some r => reads_rhs_in S f width cells wires r | None => True end
          else if String.eqb prim "std_pad" then
            match wire_lookup (base ++ ".in") wires with Some r => reads_rhs_in S f width cells wires r | None => True end
          else if String.eqb prim "std_signext" then
            match wire_lookup (base ++ ".in") wires with Some r => reads_rhs_in S f width cells wires r | None => True end
          else if String.eqb prim "std_add" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_sub" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_and" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_or" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_xor" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_eq" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_lsh" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_rsh" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_lt" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_le" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_gt" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_ge" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_neq" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_slt" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_sle" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_sgt" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_sge" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_srsh" then reads_port_in S f width cells wires (base ++ ".left") /\ reads_port_in S f width cells wires (base ++ ".right")
          else if String.eqb prim "std_not" then
            match wire_lookup (base ++ ".in") wires with Some r => reads_rhs_in S f width cells wires r | None => True end
          else if String.eqb prim "std_wire" then
            match wire_lookup (base ++ ".in") wires with Some r => reads_rhs_in S f width cells wires r | None => True end
          else True
      | None =>
          match wire_lookup port wires with
          | Some r => reads_rhs_in S f width cells wires r
          | None => match wire_lookup (base ++ ".in") wires with Some r => reads_rhs_in S f width cells wires r | None => True end
          end
      end
  end.

Lemma eval_regs_congr_set : forall f,
  (forall width R1 R2 cells wires rhs S, reads_rhs_in S f width cells wires rhs -> (forall r, cell_prim r cells = Some "std_reg" -> S r -> R1 r = R2 r) -> (forall r, is_input_port r = true -> R1 r = R2 r) -> eval_rhs f width R1 (fun _ => 0) cells wires rhs = eval_rhs f width R2 (fun _ => 0) cells wires rhs) /\
  (forall width R1 R2 cells wires port S, reads_port_in S f width cells wires port -> (forall r, cell_prim r cells = Some "std_reg" -> S r -> R1 r = R2 r) -> (forall r, is_input_port r = true -> R1 r = R2 r) -> eval_port f width R1 (fun _ => 0) cells wires port = eval_port f width R2 (fun _ => 0) cells wires port).
Proof.
  induction f as [|f' [IHr IHp]].
  - split; intros; simpl; reflexivity.
  - split.
    + intros width R1 R2 cells wires rhs S Hr Hn Hni. simpl in *. destruct rhs as [s | w v]; simpl in *; [| reflexivity]. apply (IHp width R1 R2 cells wires s S Hr Hn Hni).
    + intros width R1 R2 cells wires port S Hr Hn Hni. simpl in *.
      destruct (is_input_port port) eqn:Ei; [apply (Hni port Ei) |].
      simpl in *.
      destruct (cell_prim (strip_out port) cells) as [prim|] eqn:Hcp.
      * destruct (String.eqb prim "std_reg") eqn:E; [apply String.eqb_eq in E; subst prim; apply (Hn (strip_out port) Hcp Hr) |].
        destruct (String.eqb prim "std_mult_pipe"); [reflexivity |].
        destruct (String.eqb prim "std_cat"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_slice"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [rewrite (IHr width R1 R2 cells wires r S Hr Hn Hni); reflexivity | reflexivity] |].
        destruct (String.eqb prim "std_pad"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [rewrite (IHr width R1 R2 cells wires r S Hr Hn Hni); reflexivity | reflexivity] |].
destruct (String.eqb prim "std_signext"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [rewrite (IHr width R1 R2 cells wires r S Hr Hn Hni); reflexivity | reflexivity] |].
        destruct (String.eqb prim "std_add"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_sub"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_and"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_or"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_xor"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_eq"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_lsh"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_rsh"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_lt"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_le"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_gt"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_ge"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_neq"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_slt"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_sle"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_sgt"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_sge"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_srsh"); [destruct Hr as [Hl Hrr]; rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".left") S Hl Hn Hni); rewrite (IHp width R1 R2 cells wires (strip_out port ++ ".right") S Hrr Hn Hni); reflexivity |].
        destruct (String.eqb prim "std_not"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [rewrite (IHr width R1 R2 cells wires r S Hr Hn Hni); reflexivity | reflexivity] |].
        destruct (String.eqb prim "std_wire"); [destruct (wire_lookup (strip_out port ++ ".in") wires) as [r|] eqn:Hw; [rewrite (IHr width R1 R2 cells wires r S Hr Hn Hni); reflexivity | reflexivity] |].
        reflexivity.
      * destruct (wire_lookup port wires) as [r|] eqn:Hw; [rewrite (IHr width R1 R2 cells wires r S Hr Hn Hni); reflexivity |].
        destruct (wire_lookup (strip_out port ++ ".in") wires) as [r2|] eqn:Hw2; [rewrite (IHr width R1 R2 cells wires r2 S Hr Hn Hni); reflexivity | reflexivity].
Qed.

(* ===== SSA single-assignment + KAssign wire-lookup helpers ===== *)

Lemma control_enables_lower_groups_disjoint_ba : forall width n0 n1 gname a1 a2 g,
  control_enables g (lower_control width n0 (gname ++ "a") a1) ->
  forall n conns, In (calyx_Group n conns) (lower_groups width n1 (gname ++ "b") a2) -> n <> g.
Proof.
  intros width n0 n1 gname a1 a2 g Hce n conns Hin.
  destruct (control_enables_lower_control_prefix width n0 (gname ++ "a") a1 g Hce) as [s Hs].
  destruct (lower_groups_group_names_prefix width n1 (gname ++ "b") a2 n conns Hin) as [t Ht].
  subst g n. intro H. repeat rewrite append_assoc_str in H. apply (append_inj gname ("b" ++ t) ("a" ++ s)) in H. simpl in H. discriminate.
Qed.

(* Converse: a `.in` wire for a non-inv `lhs` in `lower_wires a` comes from a KAssign leaf. *)
Lemma lower_wires_kassign_in_rev : forall width n gname a lhs r,
  not_unop_name lhs ->
  (forall m, lhs <> cat_name m) ->
  wire_lookup (lhs ++ ".in") (lower_wires width n gname a) = Some r ->
  exists n' e', In (KAssign lhs e') (sub_actions a) /\ r = lower_rhs_at width n' e'.
Proof.
  intros width n gname a lhs r Hnu Hcat Hw. revert width n gname lhs r Hnu Hcat Hw.
  induction a as [reg e | lhs0 e0 | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what];
    intros width n gname lhs r Hnu Hcat Hw.
  - (* KWrite *) unfold lower_wires in Hw. cbn [lower_action] in Hw.
    destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd] in Hw.
    pose proof (wire_lookup_some_in (lhs ++ ".in") r cs Hw) as Hin.
    pose proof (lower_conns_at_in_inv width n e lhs r) as Hinv.
    unfold lower_conns_at in Hinv. rewrite Ee in Hinv. cbn [fst snd] in Hinv.
    destruct (Hinv Hin) as [[m Hm] | [m Hm]]; [exfalso; apply (Hnu m); exact Hm | exfalso; exact (Hcat m Hm)].
  - (* KAssign lhs0 e0 *) unfold lower_wires in Hw. cbn [lower_action] in Hw.
    destruct (lower_expr width n e0) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd] in Hw.
    rewrite (wire_lookup_app (lhs ++ ".in") cs (calyx_Conn (lhs0 ++ ".in") rhs :: nil)) in Hw.
    destruct (wire_lookup (lhs ++ ".in") cs) as [r'|] eqn:Hcs.
    + pose proof (wire_lookup_some_in (lhs ++ ".in") r' cs Hcs) as Hin.
      pose proof (lower_conns_at_in_inv width n e0 lhs r') as Hinv.
      unfold lower_conns_at in Hinv. rewrite Ee in Hinv. cbn [fst snd] in Hinv.
      destruct (Hinv Hin) as [[m Hm] | [m Hm]]; [exfalso; apply (Hnu m); exact Hm | exfalso; exact (Hcat m Hm)].
    + cbn [wire_lookup] in Hw.
      destruct (String.eqb (lhs0 ++ ".in") (lhs ++ ".in")) eqn:Eeq.
      * apply String.eqb_eq in Eeq.
        assert (Hl : lhs0 = lhs) by (apply (append_inj_l lhs0 lhs ".in"); exact Eeq).
        injection Hw as Hw'. subst lhs0. subst r.
        exists n, e0. split; [cbn [sub_actions]; left; reflexivity | symmetry; apply (lower_rhs_at_Ee width n e0 n1 cs rhs ccl Ee)].
      * discriminate.
  - (* KSeq a1 a2 *) unfold lower_wires in Hw. cbn [lower_action] in Hw.
    destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd] in Hw.
    rewrite (wire_lookup_app (lhs ++ ".in") w2 w1) in Hw.
    destruct (wire_lookup (lhs ++ ".in") w2) as [r2|] eqn:Hw2.
    + assert (Hw2e : lower_wires width n1 (gname ++ "b") a2 = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ea2; cbn [fst snd]; reflexivity).
      rewrite <- Hw2e in Hw2.
      destruct (IHa2 width n1 (gname ++ "b") lhs r2 Hnu Hcat Hw2) as [n' [e' [Hin' Hr]]].
      injection Hw as Hwr. subst r.
      exists n', e'. split; [apply (sub_actions_in_seq_r a1 a2 (KAssign lhs e') Hin') | exact Hr].
    + assert (Hw1e : lower_wires width n (gname ++ "a") a1 = w1) by (unfold lower_wires; cbn [lower_action]; rewrite Ea1; cbn [fst snd]; reflexivity).
      rewrite <- Hw1e in Hw.
      destruct (IHa1 width n (gname ++ "a") lhs r Hnu Hcat Hw) as [n' [e' [Hin' Hr]]].
      exists n', e'. split; [apply (sub_actions_in_seq_l a1 a2 (KAssign lhs e') Hin') | exact Hr].
  - (* KIf c tb fb *) unfold lower_wires in Hw. cbn [lower_action] in Hw.
    destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd] in Hw.
    rewrite (wire_lookup_app (lhs ++ ".in") gcond (w1 ++ w2)) in Hw.
    destruct (wire_lookup (lhs ++ ".in") gcond) as [rg|] eqn:Hg.
    + pose proof (wire_lookup_some_in (lhs ++ ".in") rg gcond Hg) as Hin.
      pose proof (lower_conns_at_in_inv width n c lhs rg) as Hinv.
      unfold lower_conns_at in Hinv. rewrite Ec in Hinv. cbn [fst snd] in Hinv.
      destruct (Hinv Hin) as [[m Hm] | [m Hm]]; [exfalso; apply (Hnu m); exact Hm | exfalso; exact (Hcat m Hm)].
    + rewrite (wire_lookup_app (lhs ++ ".in") w1 w2) in Hw.
      destruct (wire_lookup (lhs ++ ".in") w1) as [r1|] eqn:Hw1.
      * assert (Hw1e : lower_wires width nc (gname ++ "t") tb = w1) by (unfold lower_wires; cbn [lower_action]; rewrite Et; cbn [fst snd]; reflexivity).
        rewrite <- Hw1e in Hw1.
        destruct (IHtb width nc (gname ++ "t") lhs r1 Hnu Hcat Hw1) as [n' [e' [Hin' Hr]]].
        injection Hw as Hwr. subst r.
        exists n', e'. split; [apply (sub_actions_in_if_l c tb fb (KAssign lhs e') Hin') | exact Hr].
      * assert (Hw2e : lower_wires width nt (gname ++ "f") fb = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ef; cbn [fst snd]; reflexivity).
        rewrite <- Hw2e in Hw.
        destruct (IHfb width nt (gname ++ "f") lhs r Hnu Hcat Hw) as [n' [e' [Hin' Hr]]].
        exists n', e'. split; [apply (sub_actions_in_if_r c tb fb (KAssign lhs e') Hin') | exact Hr].
  - (* KSkip *) cbn [sub_actions lower_wires lower_action] in Hw. discriminate.
  - (* KUnsupported *) cbn [sub_actions lower_wires lower_action] in Hw. discriminate.
  - (* KUnsupported *) cbn [sub_actions lower_wires lower_action] in Hw. discriminate.
Qed.

(* Forward: each KAssign leaf's `.in` wire resolves to its own (single) rhs. *)
Lemma lower_wires_kassign_in : forall width n gname a lhs e',
  (forall lhs0 e0 e1, In (KAssign lhs0 e0) (sub_actions a) -> In (KAssign lhs0 e1) (sub_actions a) -> e0 = e1) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  (forall m, lhs <> cat_name m) ->
  In (KAssign lhs e') (sub_actions a) ->
  exists n', wire_lookup (lhs ++ ".in") (lower_wires width n gname a) = Some (lower_rhs_at width n' e').
Proof.
  intros width n gname a lhs e' Hssa Hnu Hcat Hin. revert width n gname lhs e' Hssa Hnu Hcat Hin.
  induction a as [reg e | lhs0 e0 | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what];
    intros width n gname lhs e' Hssa Hnu Hcat Hin.
  - cbn [sub_actions] in Hin. destruct Hin as [Heq | []]; discriminate.
  - cbn [sub_actions] in Hin. destruct Hin as [Heq | []].
    injection Heq as Hl He. subst lhs0 e0.
    exists n. exact (lower_wires_kassign_leaf_in width n gname lhs e' (Hnu lhs ltac:(cbn [action_names]; left; reflexivity)) Hcat).
  - (* KSeq a1 a2 *)
    assert (Hnu_lhs : not_unop_name lhs) by (apply (Hnu lhs (in_action_names_assign (KSeq a1 a2) lhs e' Hin))).
    unfold lower_wires. cbn [lower_action].
    destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd].
    cbn [sub_actions] in Hin. destruct Hin as [Heq | Hin]; [discriminate |].
    apply in_app_iff in Hin. destruct Hin as [Hin1 | Hin2].
    + destruct (IHa1 width n (gname ++ "a") lhs e'
        (fun lhs0 e0 e1 H1 H2 => Hssa lhs0 e0 e1 (sub_actions_in_seq_l a1 a2 (KAssign lhs0 e0) H1) (sub_actions_in_seq_l a1 a2 (KAssign lhs0 e1) H2))
        (fun v Hv => Hnu v (action_names_seq_l a1 a2 v Hv)) Hcat Hin1) as [n' Hw1].
      destruct (wire_lookup (lhs ++ ".in") w2) as [r|] eqn:Hw2.
      * assert (Hw2e : lower_wires width n1 (gname ++ "b") a2 = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ea2; cbn [fst snd]; reflexivity).
        assert (Hw2' : wire_lookup (lhs ++ ".in") (lower_wires width n1 (gname ++ "b") a2) = Some r) by (rewrite Hw2e; exact Hw2).
        destruct (lower_wires_kassign_in_rev width n1 (gname ++ "b") a2 lhs r Hnu_lhs Hcat Hw2') as [n2' [e'' [Hin2 Heq]]].
        assert (Heq' : e'' = e') by (symmetry; apply (Hssa lhs e' e'' (sub_actions_in_seq_l a1 a2 (KAssign lhs e') Hin1) (sub_actions_in_seq_r a1 a2 (KAssign lhs e'') Hin2))).
        subst e''. exists n2'. rewrite (wire_lookup_app (lhs ++ ".in") w2 w1). rewrite Hw2. cbn. rewrite Heq. reflexivity.
      * assert (Hw1e : lower_wires width n (gname ++ "a") a1 = w1) by (unfold lower_wires; cbn [lower_action]; rewrite Ea1; cbn [fst snd]; reflexivity).
        rewrite Hw1e in Hw1.
        exists n'. rewrite (wire_lookup_app (lhs ++ ".in") w2 w1). rewrite Hw2. cbn. exact Hw1.
    + destruct (IHa2 width n1 (gname ++ "b") lhs e'
        (fun lhs0 e0 e1 H1 H2 => Hssa lhs0 e0 e1 (sub_actions_in_seq_r a1 a2 (KAssign lhs0 e0) H1) (sub_actions_in_seq_r a1 a2 (KAssign lhs0 e1) H2))
        (fun v Hv => Hnu v (action_names_seq_r a1 a2 v Hv)) Hcat Hin2) as [n' Hw2'].
      assert (Hw2e : lower_wires width n1 (gname ++ "b") a2 = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ea2; cbn [fst snd]; reflexivity).
      rewrite Hw2e in Hw2'.
      exists n'. rewrite (wire_lookup_app (lhs ++ ".in") w2 w1). rewrite Hw2'. cbn. reflexivity.
  - (* KIf c tb fb *)
    assert (Hnu_lhs : not_unop_name lhs) by (apply (Hnu lhs (in_action_names_assign (KIf c tb fb) lhs e' Hin))).
    unfold lower_wires. cbn [lower_action].
    destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    cbn [sub_actions] in Hin. destruct Hin as [Heq | Hin]; [discriminate |].
    apply in_app_iff in Hin. destruct Hin as [Hin1 | Hin2].
    + destruct (IHtb width nc (gname ++ "t") lhs e'
        (fun lhs0 e0 e1 H1 H2 => Hssa lhs0 e0 e1 (sub_actions_in_if_l c tb fb (KAssign lhs0 e0) H1) (sub_actions_in_if_l c tb fb (KAssign lhs0 e1) H2))
        (fun v Hv => Hnu v (action_names_if_t c tb fb v Hv)) Hcat Hin1) as [n' Hw1].
      assert (Hw1e : lower_wires width nc (gname ++ "t") tb = w1) by (unfold lower_wires; cbn [lower_action]; rewrite Et; cbn [fst snd]; reflexivity).
      rewrite Hw1e in Hw1.
      assert (Hg : wire_lookup (lhs ++ ".in") gcond = None).
      { rewrite <- (lower_conns_at_Ee width n c nc gcond crhs ccells Ec). apply (lower_conns_wire_fresh lhs width n c Hnu_lhs Hcat). }
      exists n'. rewrite (wire_lookup_app (lhs ++ ".in") gcond (w1 ++ w2)). rewrite Hg. cbn.
      rewrite (wire_lookup_app (lhs ++ ".in") w1 w2). rewrite Hw1. cbn. reflexivity.
    + destruct (IHfb width nt (gname ++ "f") lhs e'
        (fun lhs0 e0 e1 H1 H2 => Hssa lhs0 e0 e1 (sub_actions_in_if_r c tb fb (KAssign lhs0 e0) H1) (sub_actions_in_if_r c tb fb (KAssign lhs0 e1) H2))
        (fun v Hv => Hnu v (action_names_if_f c tb fb v Hv)) Hcat Hin2) as [n' Hw2'].
      assert (Hg : wire_lookup (lhs ++ ".in") gcond = None).
      { rewrite <- (lower_conns_at_Ee width n c nc gcond crhs ccells Ec). apply (lower_conns_wire_fresh lhs width n c Hnu_lhs Hcat). }
      rewrite (wire_lookup_app (lhs ++ ".in") gcond (w1 ++ w2)). rewrite Hg. cbn.
      rewrite (wire_lookup_app (lhs ++ ".in") w1 w2).
      destruct (wire_lookup (lhs ++ ".in") w1) as [r|] eqn:Hw1'.
      * assert (Hw1e : lower_wires width nc (gname ++ "t") tb = w1) by (unfold lower_wires; cbn [lower_action]; rewrite Et; cbn [fst snd]; reflexivity).
        assert (Hw1'' : wire_lookup (lhs ++ ".in") (lower_wires width nc (gname ++ "t") tb) = Some r) by (rewrite Hw1e; exact Hw1').
        destruct (lower_wires_kassign_in_rev width nc (gname ++ "t") tb lhs r Hnu_lhs Hcat Hw1'') as [n1' [e'' [Hin1' Heq]]].
        assert (Heq' : e'' = e') by (symmetry; apply (Hssa lhs e' e'' (sub_actions_in_if_r c tb fb (KAssign lhs e') Hin2) (sub_actions_in_if_l c tb fb (KAssign lhs e'') Hin1'))).
        subst e''. exists n1'. rewrite Heq. reflexivity.
      * assert (Hw2e : lower_wires width nt (gname ++ "f") fb = w2) by (unfold lower_wires; cbn [lower_action]; rewrite Ef; cbn [fst snd]; reflexivity).
        rewrite Hw2e in Hw2'.
        exists n'. exact Hw2'.
  - cbn [sub_actions] in Hin. destruct Hin as [Heq | []]; discriminate.
  - cbn [sub_actions] in Hin. destruct Hin as [Heq | []]; discriminate.
  - cbn [sub_actions] in Hin. destruct Hin as [Heq | []]; discriminate.
Qed.

(* ===== Option-(b) scoped content fixpoints + bridges ===== *)

(* KAssign `.in` wire facts, threaded through the counter exactly like lower_action. *)
Fixpoint action_kassign_in_ok (width n : nat) (gname : string) (w : list calyx_connection) (a : k_action) : Prop :=
  match a with
  | KAssign lhs e => wire_lookup (lhs ++ ".in") w = Some (lower_rhs_at width n e)
  | KSeq a1 a2 => action_kassign_in_ok width n (gname ++ "a") w a1 /\ action_kassign_in_ok width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") w a2
  | KIf c tb fb => action_kassign_in_ok width (fst (lower_expr width n c)) (gname ++ "t") w tb /\ action_kassign_in_ok width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") w fb
  | _ => True
  end.

(* Closedness (rhs + var/reg ports) of every leaf/cond, threaded through the counter. *)
Fixpoint action_closed_ok (fuel width n : nat) (gname : string) (regs : string -> nat) (cells : list calyx_cell) (w : list calyx_connection) (a : k_action) : Prop :=
  match a with
  | KWrite _ e =>
      closed_rhs (S (fuel - 2)) width regs cells w (lower_rhs_at width n e) /\
      (forall v, In v (expr_vars e) -> forall f, f >= 2 -> closed_port f width regs cells w (v ++ ".out")) /\
      (forall r, In r (expr_regs e) -> forall f, f >= 2 -> closed_port f width regs cells w (r ++ ".out"))
  | KAssign _ e =>
      closed_rhs (S (fuel - 2)) width regs cells w (lower_rhs_at width n e) /\
      (forall v, In v (expr_vars e) -> forall f, f >= 2 -> closed_port f width regs cells w (v ++ ".out")) /\
      (forall r, In r (expr_regs e) -> forall f, f >= 2 -> closed_port f width regs cells w (r ++ ".out"))
  | KSeq a1 a2 =>
      action_closed_ok fuel width n (gname ++ "a") regs cells w a1 /\
      action_closed_ok fuel width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") regs cells w a2
  | KIf c tb fb =>
      (closed_rhs (S (fuel - 2)) width regs cells w (lower_rhs_at width n c) /\
       (forall v, In v (expr_vars c) -> forall f, f >= 2 -> closed_port f width regs cells w (v ++ ".out")) /\
       (forall r, In r (expr_regs c) -> forall f, f >= 2 -> closed_port f width regs cells w (r ++ ".out"))) /\
      action_closed_ok fuel width (fst (lower_expr width n c)) (gname ++ "t") regs cells w tb /\
      action_closed_ok fuel width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") regs cells w fb
  | _ => True
  end.

Lemma eval_port_reg_std : forall f width regs cells wires r,
  cell_prim r cells = Some "std_reg" ->
  eval_port (S f) width regs (fun _ => 0) cells wires (r ++ ".out") = regs r.
Proof.
  intros. cbn [eval_port]. rewrite is_input_port_out. cbn. rewrite (strip_out_app r). rewrite H. cbn. reflexivity.
Qed.

(* Bridge: `action_closed_ok` -> group-rhs closedness (feeds lower_groups_closed_full). *)
Lemma action_closed_ok_group_rhs : forall fuel width n gname regs cells w a,
  action_closed_ok fuel width n gname regs cells w a ->
  forall g conns reg0 rhs, In (calyx_Group g conns) (lower_groups width n gname a) -> find_in conns = Some (reg0, rhs) -> closed_rhs (S (fuel - 2)) width regs cells w rhs.
Proof.
  intros fuel width n gname regs cells w a. revert fuel width n gname regs cells w.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what];
    intros fuel width n gname regs cells w Hcok g conns reg0 rhs Hin F;
    unfold lower_groups in Hin; cbn [lower_action] in Hin.
  - destruct (lower_expr width n e) as [n1 [[cs rhs'] ccl]] eqn:Ee. cbn [fst snd] in Hin.
    simpl in Hin. destruct Hin as [Hin' | []].
    injection Hin' as Hg Hc. subst g conns.
    rewrite (find_in_cons_in reg rhs' (cons (calyx_Conn (reg ++ ".write_en") (calyx_Const 1 1)) (cons (calyx_Conn (gname ++ "[done]") (calyx_Sig (reg ++ ".done"))) nil))) in F.
    injection F as Freg Frhs. subst reg0 rhs.
    simpl in Hcok. destruct Hcok as [Hcl _].
    rewrite <- (lower_rhs_at_Ee width n e n1 cs rhs' ccl Ee). exact Hcl.
  - destruct (lower_expr width n e) as [n1 [[cs rhs'] ccl]] eqn:Ee. cbn [fst snd] in Hin. simpl in Hin. contradiction.
  - destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd] in Hin.
    simpl in Hcok. destruct Hcok as [Hcok1 Hcok2].
    pose proof (f_equal fst Ea1) as Hfst1. cbn [fst] in Hfst1. rewrite Hfst1 in Hcok2.
    apply in_app_iff in Hin. destruct Hin as [Hin1 | Hin2].
    + apply (IHa1 fuel width n (gname ++ "a") regs cells w Hcok1 g conns reg0 rhs); [unfold lower_groups; rewrite Ea1; cbn [fst snd]; exact Hin1 | exact F].
    + apply (IHa2 fuel width n1 (gname ++ "b") regs cells w Hcok2 g conns reg0 rhs); [unfold lower_groups; rewrite Ea2; cbn [fst snd]; exact Hin2 | exact F].
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd] in Hin.
    simpl in Hcok. destruct Hcok as [Hcok_c [Hcok_t Hcok_f]].
    pose proof (f_equal fst Ec) as Hfstc. cbn [fst] in Hfstc. rewrite Hfstc in Hcok_t. rewrite Hfstc in Hcok_f.
    pose proof (f_equal fst Et) as Hfstt. cbn [fst] in Hfstt. rewrite Hfstt in Hcok_f.
    apply in_app_iff in Hin. destruct Hin as [Hin1 | Hin2].
    + apply (IHtb fuel width nc (gname ++ "t") regs cells w Hcok_t g conns reg0 rhs); [unfold lower_groups; rewrite Et; cbn [fst snd]; exact Hin1 | exact F].
    + apply (IHfb fuel width nt (gname ++ "f") regs cells w Hcok_f g conns reg0 rhs); [unfold lower_groups; rewrite Ef; cbn [fst snd]; exact Hin2 | exact F].
  - cbn [fst snd] in Hin. contradiction.
  - cbn [fst snd] in Hin. contradiction.
  - cbn [fst snd] in Hin. contradiction.
Qed.

(* Bridge: `action_closed_ok` -> cond-rhs closedness (feeds lower_control_closed_depth2_full). *)
Lemma action_closed_ok_cond_rhs : forall fuel width n gname regs cells w a,
  action_closed_ok fuel width n gname regs cells w a ->
  forall cond, In cond (conds_of (lower_control width n gname a)) -> closed_rhs (S (fuel - 2)) width regs cells w cond.
Proof.
  intros fuel width n gname regs cells w a. revert fuel width n gname regs cells w.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what];
    intros fuel width n gname regs cells w Hcok cond Hin; unfold lower_control in Hin; cbn [lower_action] in Hin.
  - destruct (lower_expr width n e) as [n1 [[cs rhs'] ccl]] eqn:Ee. cbn [conds_of flat_map] in Hin. exfalso; exact Hin.
  - destruct (lower_expr width n e) as [n1 [[cs rhs'] ccl]] eqn:Ee. cbn [conds_of flat_map] in Hin. exfalso; exact Hin.
  - destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd] in Hin. cbn [conds_of] in Hin.
    simpl in Hcok. destruct Hcok as [Hcok1 Hcok2].
    pose proof (f_equal fst Ea1) as Hfst1. cbn [fst] in Hfst1. rewrite Hfst1 in Hcok2.
    rewrite (flat_map_app conds_of (seq_steps c1) (seq_steps c2)) in Hin. apply in_app_or in Hin. destruct Hin as [Hc | Hc].
    + rewrite <- (conds_of_seq_steps c1) in Hc.
      assert (Hc1 : lower_control width n (gname ++ "a") a1 = c1) by (unfold lower_control; cbn [lower_action]; rewrite Ea1; reflexivity).
      rewrite <- Hc1 in Hc. apply (IHa1 fuel width n (gname ++ "a") regs cells w Hcok1 cond Hc).
    + rewrite <- (conds_of_seq_steps c2) in Hc.
      assert (Hc2 : lower_control width n1 (gname ++ "b") a2 = c2) by (unfold lower_control; cbn [lower_action]; rewrite Ea2; reflexivity).
      rewrite <- Hc2 in Hc. apply (IHa2 fuel width n1 (gname ++ "b") regs cells w Hcok2 cond Hc).
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd] in Hin.
    simpl in Hcok. destruct Hcok as [Hcok_c [Hcok_t Hcok_f]].
    pose proof (f_equal fst Ec) as Hfstc. cbn [fst] in Hfstc. rewrite Hfstc in Hcok_t. rewrite Hfstc in Hcok_f.
    pose proof (f_equal fst Et) as Hfstt. cbn [fst] in Hfstt. rewrite Hfstt in Hcok_f.
    destruct Hin as [Hc | Hc]; [subst cond; assert (Hcr : lower_rhs_at width n c = crhs) by (unfold lower_rhs_at; rewrite Ec; reflexivity); rewrite <- Hcr; destruct Hcok_c as [Hclc _]; exact Hclc | apply in_app_or in Hc; destruct Hc as [Hc | Hc]].
    + assert (Hct : lower_control width nc (gname ++ "t") tb = c1) by (unfold lower_control; cbn [lower_action]; rewrite Et; reflexivity).
      rewrite <- Hct in Hc. apply (IHtb fuel width nc (gname ++ "t") regs cells w Hcok_t cond Hc).
    + assert (Hcf : lower_control width nt (gname ++ "f") fb = c2) by (unfold lower_control; cbn [lower_action]; rewrite Ef; reflexivity).
      rewrite <- Hcf in Hc. apply (IHfb fuel width nt (gname ++ "f") regs cells w Hcok_f cond Hc).
  - cbn [conds_of flat_map] in Hin. exfalso; exact Hin.
  - cbn [conds_of flat_map] in Hin. exfalso; exact Hin.
  - cbn [conds_of flat_map] in Hin. exfalso; exact Hin.
Qed.

(* Source VARIABLES actually read (KVar only; excludes assign-LHS and KRead registers).
   This is the correct scope for `Hev`: reading a never-assigned source var gives env v. *)
Fixpoint action_read_vars (a : k_action) : list string :=
  match a with
  | KWrite _ e | KAssign _ e => expr_vars e
  | KSeq a1 a2 => List.app (action_read_vars a1) (action_read_vars a2)
  | KIf c tb fb => List.app (expr_vars c) (List.app (action_read_vars tb) (action_read_vars fb))
  | _ => nil
  end.

Lemma action_read_vars_in_action_vars : forall a v, In v (action_read_vars a) -> In v (action_vars a).
Proof.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros v H; cbn [action_read_vars action_vars] in *.
  - exact H.
  - right. exact H.
  - apply in_app_iff in H. destruct H as [H|H]; [apply in_app_iff; left; apply (IHa1 v H) | apply in_app_iff; right; apply (IHa2 v H)].
  - apply in_app_iff in H. destruct H as [H|H]; [apply in_app_iff; left; exact H | apply in_app_iff; right; apply in_app_iff in H; destruct H as [H|H]; [apply in_app_iff; left; apply (IHtb v H) | apply in_app_iff; right; apply (IHfb v H)]].
  - contradiction.
  - contradiction.
  - contradiction.
Qed.

Lemma action_read_vars_in_read_names : forall a v, In v (action_read_vars a) -> In v (read_names a).
Proof.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros v H; cbn [action_read_vars read_names] in *.
  - apply (expr_vars_in_expr_names e v H).
  - apply (expr_vars_in_expr_names e v H).
  - apply in_app_iff in H. destruct H as [H|H]; [apply in_app_iff; left; apply (IHa1 v H) | apply in_app_iff; right; apply (IHa2 v H)].
  - apply in_app_iff in H. destruct H as [H|H]; [apply in_app_iff; left; apply (expr_vars_in_expr_names c v H) | apply in_app_iff; right; apply in_app_iff in H; destruct H as [H|H]; [apply in_app_iff; left; apply (IHtb v H) | apply in_app_iff; right; apply (IHfb v H)]].
  - contradiction.
  - contradiction.
  - contradiction.
Qed.

Lemma exec_action_snd_vars_unwritten : forall a width regs env v,
  (forall lhs e, In (KAssign lhs e) (sub_actions a) -> lhs <> v) ->
  snd (exec_action width a regs env) v = env v.
Proof.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width regs env v Hnw; cbn [exec_action snd].
  - reflexivity.
  - unfold env_update. destruct (String.eqb v lhs) eqn:Eeq; [apply String.eqb_eq in Eeq; subst v; exfalso; apply (Hnw lhs e ltac:(unfold sub_actions; cbn; left; reflexivity)); reflexivity | reflexivity].
  - destruct (exec_action width a1 regs env) as [r1 env1] eqn:Ea. cbn [exec_action snd].
    rewrite (IHa2 width r1 env1 v ltac:(intros lhs0 e0 H; apply (Hnw lhs0 e0 (sub_actions_in_seq_r a1 a2 (KAssign lhs0 e0) H)))).
    pose proof (f_equal snd Ea) as Hsnd. simpl in Hsnd. rewrite <- Hsnd.
    rewrite (IHa1 width regs env v ltac:(intros lhs0 e0 H; apply (Hnw lhs0 e0 (sub_actions_in_seq_l a1 a2 (KAssign lhs0 e0) H)))). reflexivity.
  - destruct (Nat.eqb (eval_expr width regs env c) 0).
    + apply (IHfb width regs env v ltac:(intros lhs0 e0 H; apply (Hnw lhs0 e0 (sub_actions_in_if_r c tb fb (KAssign lhs0 e0) H)))).
    + apply (IHtb width regs env v ltac:(intros lhs0 e0 H; apply (Hnw lhs0 e0 (sub_actions_in_if_l c tb fb (KAssign lhs0 e0) H)))).
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma eval_port_var_no_reg_irr : forall f width regs regs' cells w v,
  cell_prim v cells = Some "std_wire" ->
  wire_lookup (v ++ ".in") w = None ->
  eval_port (S f) width regs (fun _ => 0) cells w (v ++ ".out") = eval_port (S f) width regs' (fun _ => 0) cells w (v ++ ".out").
Proof.
  intros f width regs regs' cells w v Hcell Hnoin. cbn [eval_port]. rewrite is_input_port_out. cbn. rewrite !(strip_out_app v). rewrite Hcell. cbn. rewrite Hnoin. reflexivity.
Qed.

Lemma action_closed_ok_regs_irr : forall fuel width n gname regs regs' cells w a,
  action_closed_ok fuel width n gname regs cells w a -> action_closed_ok fuel width n gname regs' cells w a.
Proof.
  intros fuel width n gname regs regs' cells w a. revert fuel width n gname regs regs' cells w.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros fuel width n gname regs regs' cells w H; cbn [action_closed_ok] in H.
  - destruct H as [Hcl [Hcv Hcr]]. destruct (closed_rhs_port_regs_irr (S (fuel - 2))) as [Crhs _].
    split; [apply (Crhs width regs regs' cells w (lower_rhs_at width n e) Hcl) | split; [intros v Hv f Hf; destruct (closed_rhs_port_regs_irr f) as [_ Cport]; apply (Cport width regs regs' cells w (v ++ ".out") (Hcv v Hv f Hf)) | intros r Hr f Hf; destruct (closed_rhs_port_regs_irr f) as [_ Cport]; apply (Cport width regs regs' cells w (r ++ ".out") (Hcr r Hr f Hf))]].
  - destruct H as [Hcl [Hcv Hcr]]. destruct (closed_rhs_port_regs_irr (S (fuel - 2))) as [Crhs _].
    split; [apply (Crhs width regs regs' cells w (lower_rhs_at width n e) Hcl) | split; [intros v Hv f Hf; destruct (closed_rhs_port_regs_irr f) as [_ Cport]; apply (Cport width regs regs' cells w (v ++ ".out") (Hcv v Hv f Hf)) | intros r Hr f Hf; destruct (closed_rhs_port_regs_irr f) as [_ Cport]; apply (Cport width regs regs' cells w (r ++ ".out") (Hcr r Hr f Hf))]].
  - destruct H as [H1 H2]. split; [apply (IHa1 fuel width n (gname ++ "a") regs regs' cells w H1) | apply (IHa2 fuel width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") regs regs' cells w H2)].
  - destruct H as [Hc [Ht Hfb]]. destruct Hc as [Hcl [Hcv Hcr]]. destruct (closed_rhs_port_regs_irr (S (fuel - 2))) as [Crhs _].
    split; [split; [apply (Crhs width regs regs' cells w (lower_rhs_at width n c) Hcl) | split; [intros v Hv f0 Hf0; destruct (closed_rhs_port_regs_irr f0) as [_ Cport]; apply (Cport width regs regs' cells w (v ++ ".out") (Hcv v Hv f0 Hf0)) | intros r Hr f0 Hf0; destruct (closed_rhs_port_regs_irr f0) as [_ Cport]; apply (Cport width regs regs' cells w (r ++ ".out") (Hcr r Hr f0 Hf0))]] | split; [apply (IHtb fuel width (fst (lower_expr width n c)) (gname ++ "t") regs regs' cells w Ht) | apply (IHfb fuel width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") regs regs' cells w Hfb)]].
  - exact H.
  - exact H.
  - exact H.
Qed.

(* ===== NEW lower_action_correct =====
   Conclusion: fst + snd over VARIABLES (action_vars, not action_names — the OLD
   statement's `action_names` conjunct was false for KRead register names).
   value/closedness premises re-parameterized over an explicit combined wire
   list `w` (so a sub-action's KVar/KRead resolve through the outer wires).
   Register threading uses eval_regs_congr_set (NOT eval_regs_irr). *)




(* Env-threaded read-closedness: the read-vars' out-ports must agree with the
   environment THREADED through the sequential sub-actions (KAssign updates it,
   KSeq threads it), rather than a single design-level env.  This is what
   assigndemo (assign-then-read) needs; for assign-free actions it reduces to the
   plain design-level premise. *)
Fixpoint action_env_ok (a : k_action) (f : nat) (width : nat) (regs : string -> nat)
  (cells : list calyx_cell) (w : list calyx_connection) (env : wire_env) : Prop :=
  match a with
  | KWrite reg e =>
      (forall v, In v (action_read_vars (KWrite reg e)) -> eval_port f width regs (fun _ => 0) cells w (v ++ ".out") = env v)
  | KAssign lhs e =>
      (forall v, In v (action_read_vars (KAssign lhs e)) -> eval_port f width regs (fun _ => 0) cells w (v ++ ".out") = env v)
  | KSeq a1 a2 =>
      action_env_ok a1 f width regs cells w env /\
      action_env_ok a2 f width (fst (exec_action width a1 regs env)) cells w (snd (exec_action width a1 regs env))
  | KIf c tb fb =>
      (forall v, In v (expr_vars c) -> eval_port f width regs (fun _ => 0) cells w (v ++ ".out") = env v) /\
      action_env_ok tb f width regs cells w env /\
      action_env_ok fb f width regs cells w env
  | KMemWrite _ _ _ => True
  | KSkip => True
  | KUnsupported _ => True
  end.

Lemma lower_action_correct : forall (a : k_action),
  forall fuel width n gname regs env cells w,
  (forall g0 conns, In (calyx_Group g0 conns) (lower_groups width n gname a) -> find_pipe_in conns = None) ->
  fuel >= fuel_depth (lower_control width n gname a) + 4 ->
  0 < width ->
  cells_dot_free cells = true ->
  (forall n0 p w0, In (calyx_Cell n0 p w0) cells -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  (forall op, In op (action_binops a) -> binop_supported op) ->
  action_cells_ok width a n gname cells ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) cells <> Some (binop_prim op)) ->
  (forall op, In op (action_unops a) -> unop_supported op) ->
  (forall v, In v (action_names a) -> not_binop_name v) ->
  (forall v, In v (action_names a) -> not_unop_name v) ->
  (forall v, In v (action_names a) -> dot_free v = true) ->
  (forall lhs0 e0 e1, In (KAssign lhs0 e0) (sub_actions a) -> In (KAssign lhs0 e1) (sub_actions a) -> e0 = e1) ->
  (forall v, In v (action_regs a) -> ~ In v (action_vars a)) ->
  (forall v, In v (action_names a) -> v <> "") ->
  (forall r, In r (action_regs a) -> cell_prim r cells = Some "std_reg") ->
  (forall v, In v (action_vars a) -> cell_prim v cells = Some "std_wire") ->
  action_conns_ok width a n gname w ->
  action_closed_ok fuel width n gname regs cells w a ->
  action_env_ok a (fuel - 2) width regs cells w env ->
  (forall r, In r (action_regs a) -> eval_port (fuel - 2) width regs (fun _ => 0) cells w (r ++ ".out") = regs r) ->
  fst (exec_action width a regs env) =
    fst (exec_control (4 * fuel) width regs (fun _ => 0) cells w (lower_groups width n gname a) (lower_control width n gname a)).
Proof.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what];
    intros fuel width n gname regs env cells w Hnopipe Hge Hgt Hdot Hnames Hb Hcok Hunop Hus Hnbinop Hnunop Hdf Hssa Hdisjvr Hnn Hregcell Hwire Hconns Hclosed Henvok Hreg.
  - (* KWrite reg e *)
    unfold lower_groups, lower_control. cbn [exec_action lower_action].
    destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    simpl in Hcok. simpl in Hconns. simpl in Hclosed.
    destruct Hclosed as [Hcl [Hclvar Hregvar]].
    replace (4 * fuel) with (S (S (4 * fuel - 2))) by lia.
      rewrite (exec_control_seq_single (4 * fuel - 2) width regs (fun _ => 0) cells w (calyx_Group gname (calyx_Conn (String.append reg ".in") rhs :: calyx_Conn (String.append reg ".write_en") (calyx_Const 1 1) :: calyx_Conn (String.append gname "[done]") (calyx_Sig (String.append reg ".done")) :: nil) :: nil) (calyx_Enable gname)).
      replace (4 * fuel - 2) with (S (4 * fuel - 3)) by lia.
      rewrite (exec_control_enable_fst (4 * fuel - 3) width regs (fun _ => 0) cells w (calyx_Group gname (calyx_Conn (String.append reg ".in") rhs :: calyx_Conn (String.append reg ".write_en") (calyx_Const 1 1) :: calyx_Conn (String.append gname "[done]") (calyx_Sig (String.append reg ".done")) :: nil) :: nil) gname).
      assert (Hlra : lower_rhs_at width n e = rhs) by (apply (lower_rhs_at_Ee width n e n1 cs rhs ccl Ee)).
      rewrite (group_r_in_single (4 * fuel - 3) width regs cells w reg rhs gname (calyx_Conn (String.append reg ".write_en") (calyx_Const 1 1) :: calyx_Conn (String.append gname "[done]") (calyx_Sig (String.append reg ".done")) :: nil)).
      change (reg_update regs reg (eval_expr width regs env e) = reg_update regs reg (eval_rhs (4 * fuel - 3) width regs (fun _ => 0) cells w rhs)).
      rewrite <- Hlra.
      assert (Hcl' : closed_rhs (S (4 * fuel - 2 - 2)) width regs cells w (lower_rhs_at width n e)).
      { apply (closed_rhs_mono (S (fuel - 2)) (S (4 * fuel - 2 - 2)) width regs cells w (lower_rhs_at width n e) ltac:(lia) Hcl). }
      assert (Hclvar' : forall v, In v (expr_vars e) -> forall f0, f0 >= 2 -> closed_port f0 width regs cells w (v ++ ".out")) by (intros v Hv f0 Hf0; apply (Hclvar v Hv f0 Hf0)).
      assert (Hregvar' : forall r, In r (expr_regs e) -> forall f0, f0 >= 2 -> closed_port f0 width regs cells w (r ++ ".out")) by (intros r Hr f0 Hf0; apply (Hregvar r Hr f0 Hf0)).
      assert (Hev' : forall v, In v (expr_vars e) -> eval_port (4 * fuel - 2 - 2) width regs (fun _ => 0) cells w (v ++ ".out") = env v).
      { intros v Hv. specialize (Henvok v Hv). rewrite (eval_port_mono_multi (fuel - 2) width regs cells w (v ++ ".out") (Hclvar' v Hv (fuel - 2) ltac:(lia)) (4 * fuel - 2 - 2) ltac:(lia)) in Henvok. exact Henvok. }
      assert (Hreg' : forall r, In r (expr_regs e) -> eval_port (4 * fuel - 2 - 2) width regs (fun _ => 0) cells w (r ++ ".out") = regs r).
      { intros r Hr. specialize (Hreg r Hr). rewrite (eval_port_mono_multi (fuel - 2) width regs cells w (r ++ ".out") (Hregvar' r Hr (fuel - 2) ltac:(lia)) (4 * fuel - 2 - 2) ltac:(lia)) in Hreg. exact Hreg. }
      assert (Hinput_e : forall i, In i (expr_inputs e) -> is_input_port i = true).
      { intros i Hi. rewrite <- dot_free_is_input_port. apply Hdf. exact (expr_inputs_in_expr_names e i Hi). }
      replace (4 * fuel - 3) with (S (4 * fuel - 2 - 2)) by lia.
      rewrite (lower_expr_correct e (4 * fuel - 2 - 2) width n regs env cells w Hinput_e Hb Hdot Hcok Hus Hcl' Hconns Hclvar' Hregvar' Hev' Hreg').
      reflexivity.
  - (* KAssign lhs e *)
    unfold lower_groups, lower_control. cbn [exec_action lower_action].
    destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    simpl in Hcok. simpl in Hconns. simpl in Hclosed.
    destruct Hclosed as [Hcl [Hclvar Hregvar]].
    replace (4 * fuel) with (S (4 * fuel - 1)) by lia. rewrite (exec_control_seq_nil (4 * fuel - 1) width regs (fun _ => 0) cells w nil). reflexivity.
  - (* KSeq a1 a2 *)
    unfold lower_groups, lower_control. cbn [exec_action lower_action].
    destruct (lower_action width n (gname ++ "a") a1) as [N1 [[W1 G1] C1]] eqn:Ea1.
    destruct (lower_action width N1 (gname ++ "b") a2) as [N2 [[W2 G2] C2]] eqn:Ea2. cbn [fst snd].
    destruct (exec_action width a1 regs env) as [R1 E1] eqn:EE.
    pose proof (f_equal fst Ea1) as Hfst1. cbn [fst] in Hfst1.
    simpl in Hcok, Hconns, Hclosed.
    destruct Hcok as [Hcok1 Hcok2]. destruct Hconns as [Hconns1 Hconns2]. destruct Hclosed as [Hclosed1 Hclosed2].
    rewrite Hfst1 in Hcok2, Hconns2, Hclosed2.
    assert (Hb1 : forall op, In op (action_binops a1) -> binop_supported op) by (intros op H; apply (Hb op (in_action_binops_seq_l a1 a2 op H))).
    assert (Hb2 : forall op, In op (action_binops a2) -> binop_supported op) by (intros op H; apply (Hb op (in_action_binops_seq_r a1 a2 op H))).
    assert (Hus1 : forall op, In op (action_unops a1) -> unop_supported op) by (intros op H; apply (Hus op (in_action_unops_seq_l a1 a2 op H))).
    assert (Hus2 : forall op, In op (action_unops a2) -> unop_supported op) by (intros op H; apply (Hus op (in_action_unops_seq_r a1 a2 op H))).
    assert (Hnbinop1 : forall v, In v (action_names a1) -> not_binop_name v) by (intros v H; apply (Hnbinop v (action_names_seq_l a1 a2 v H))).
    assert (Hnbinop2 : forall v, In v (action_names a2) -> not_binop_name v) by (intros v H; apply (Hnbinop v (action_names_seq_r a1 a2 v H))).
    assert (Hnunop1 : forall v, In v (action_names a1) -> not_unop_name v) by (intros v H; apply (Hnunop v (action_names_seq_l a1 a2 v H))).
    assert (Hnunop2 : forall v, In v (action_names a2) -> not_unop_name v) by (intros v H; apply (Hnunop v (action_names_seq_r a1 a2 v H))).
    assert (Hdf1 : forall v, In v (action_names a1) -> dot_free v = true) by (intros v H; apply (Hdf v (action_names_seq_l a1 a2 v H))).
    assert (Hdf2 : forall v, In v (action_names a2) -> dot_free v = true) by (intros v H; apply (Hdf v (action_names_seq_r a1 a2 v H))).
    assert (Hssa1 : forall lhs0 e0 e1, In (KAssign lhs0 e0) (sub_actions a1) -> In (KAssign lhs0 e1) (sub_actions a1) -> e0 = e1) by (intros lhs0 e0 e1 H1 H2; apply (Hssa lhs0 e0 e1 (sub_actions_in_seq_l a1 a2 (KAssign lhs0 e0) H1) (sub_actions_in_seq_l a1 a2 (KAssign lhs0 e1) H2))).
    assert (Hssa2 : forall lhs0 e0 e1, In (KAssign lhs0 e0) (sub_actions a2) -> In (KAssign lhs0 e1) (sub_actions a2) -> e0 = e1) by (intros lhs0 e0 e1 H1 H2; apply (Hssa lhs0 e0 e1 (sub_actions_in_seq_r a1 a2 (KAssign lhs0 e0) H1) (sub_actions_in_seq_r a1 a2 (KAssign lhs0 e1) H2))).
    assert (Hdisjvr1 : forall v, In v (action_regs a1) -> ~ In v (action_vars a1)) by (intros v H1 H2; apply (Hdisjvr v (action_regs_seq_l a1 a2 v H1)); apply (action_vars_seq_l a1 a2 v H2)).
    assert (Hdisjvr2 : forall v, In v (action_regs a2) -> ~ In v (action_vars a2)) by (intros v H1 H2; apply (Hdisjvr v (action_regs_seq_r a1 a2 v H1)); apply (action_vars_seq_r a1 a2 v H2)).
    assert (Hnn1 : forall v, In v (action_names a1) -> v <> "") by (intros v H; apply (Hnn v (action_names_seq_l a1 a2 v H))).
    assert (Hnn2 : forall v, In v (action_names a2) -> v <> "") by (intros v H; apply (Hnn v (action_names_seq_r a1 a2 v H))).
    assert (Hregcell1 : forall r, In r (action_regs a1) -> cell_prim r cells = Some "std_reg") by (intros r H; apply (Hregcell r (action_regs_seq_l a1 a2 r H))).
    assert (Hregcell2 : forall r, In r (action_regs a2) -> cell_prim r cells = Some "std_reg") by (intros r H; apply (Hregcell r (action_regs_seq_r a1 a2 r H))).
    assert (Hwire1 : forall v, In v (action_vars a1) -> cell_prim v cells = Some "std_wire") by (intros v H; apply (Hwire v (action_vars_seq_l a1 a2 v H))).
    assert (Hwire2 : forall v, In v (action_vars a2) -> cell_prim v cells = Some "std_wire") by (intros v H; apply (Hwire v (action_vars_seq_r a1 a2 v H))).
    destruct Henvok as [Henvok1 Henvok2]. rewrite EE in Henvok2. cbn [fst snd] in Henvok2.
    assert (Hreg1 : forall r, In r (action_regs a1) -> eval_port (fuel - 2) width regs (fun _ => 0) cells w (r ++ ".out") = regs r) by (intros r H; apply (Hreg r (action_regs_seq_l a1 a2 r H))).
    assert (Hge1 : fuel >= fuel_depth (lower_control width n (gname ++ "a") a1) + 4).
    { cut (fuel_depth (lower_control width n (gname ++ "a") a1) <= fuel_depth (lower_control width n gname (KSeq a1 a2))); [lia |].
      unfold lower_control. cbn [lower_action fst snd]. rewrite Ea1, Ea2. cbn [fst snd]. apply fuel_depth_seq_append_le. }
    assert (Hge2 : fuel >= fuel_depth (lower_control width N1 (gname ++ "b") a2) + 4).
    { cut (fuel_depth (lower_control width N1 (gname ++ "b") a2) <= fuel_depth (lower_control width n gname (KSeq a1 a2))); [lia |].
      unfold lower_control. cbn [lower_action fst snd]. rewrite Ea1, Ea2. cbn [fst snd]. apply fuel_depth_seq_append_le_r. }
    specialize (IHa1 fuel width n (gname ++ "a") regs env cells w (lower_groups_find_pipe_in_none width n (gname ++ "a") a1) Hge1 Hgt Hdot Hnames Hb1 Hcok1 Hunop Hus1 Hnbinop1 Hnunop1 Hdf1 Hssa1 Hdisjvr1 Hnn1 Hregcell1 Hwire1 Hconns1 Hclosed1 Henvok1 Hreg1).

    assert (Hreg2 : forall r, In r (action_regs a2) -> eval_port (fuel - 2) width R1 (fun _ => 0) cells w (r ++ ".out") = R1 r).
    { intros r Hr. replace (fuel - 2) with (S (fuel - 3)) by lia. apply (eval_port_reg_std (fuel - 3) width R1 cells w r (Hregcell2 r Hr)). }
    assert (Hclosed2' : action_closed_ok fuel width N1 (gname ++ "b") R1 cells w a2) by (apply (action_closed_ok_regs_irr fuel width N1 (gname ++ "b") regs R1 cells w a2 Hclosed2)).
    specialize (IHa2 fuel width N1 (gname ++ "b") R1 E1 cells w (lower_groups_find_pipe_in_none width N1 (gname ++ "b") a2) Hge2 Hgt Hdot Hnames Hb2 Hcok2 Hunop Hus2 Hnbinop2 Hnunop2 Hdf2 Hssa2 Hdisjvr2 Hnn2 Hregcell2 Hwire2 Hconns2 Hclosed2' Henvok2 Hreg2).
    (* fst *)
      assert (Hg1 : lower_groups width n (gname ++ "a") a1 = G1) by (unfold lower_groups; cbn [lower_action]; rewrite Ea1; reflexivity).
      assert (Hc1 : lower_control width n (gname ++ "a") a1 = C1) by (unfold lower_control; cbn [lower_action]; rewrite Ea1; reflexivity).
      assert (Hg2 : lower_groups width N1 (gname ++ "b") a2 = G2) by (unfold lower_groups; cbn [lower_action]; rewrite Ea2; reflexivity).
      assert (Hc2 : lower_control width N1 (gname ++ "b") a2 = C2) by (unfold lower_control; cbn [lower_action]; rewrite Ea2; reflexivity).
      assert (Hlc : lower_control width n gname (KSeq a1 a2) = calyx_Seq ((seq_steps C1 ++ seq_steps C2)%list)) by (unfold lower_control; cbn [lower_action fst snd]; rewrite Ea1, Ea2; cbn [fst snd]; reflexivity).
      rewrite Hg1, Hc1 in IHa1. rewrite Hg2, Hc2 in IHa2.
      pose proof (f_equal fst EE) as HfstEE. cbn [fst] in HfstEE.
      pose proof (eq_trans (eq_sym HfstEE) IHa1) as HR1.
      set (d := Nat.max (fuel_depth C1) (fuel_depth C2)).
      set (b := S (fuel - 2)).
      set (f0 := 4 * fuel - 2).
      assert (Hclg1 : forall g conns reg rhs, In (calyx_Group g conns) (lower_groups width n (gname ++ "a") a1) -> find_in conns = Some (reg, rhs) -> closed_rhs b width regs cells w rhs) by (intros g conns reg rhs Hin F; change (closed_rhs (S (fuel - 2)) width regs cells w rhs); apply (action_closed_ok_group_rhs fuel width n (gname ++ "a") regs cells w a1 Hclosed1 g conns reg rhs Hin F)).
      assert (Hclg2 : forall g conns reg rhs, In (calyx_Group g conns) (lower_groups width N1 (gname ++ "b") a2) -> find_in conns = Some (reg, rhs) -> closed_rhs b width regs cells w rhs) by (intros g conns reg rhs Hin F; change (closed_rhs (S (fuel - 2)) width regs cells w rhs); apply (action_closed_ok_group_rhs fuel width N1 (gname ++ "b") regs cells w a2 Hclosed2 g conns reg rhs Hin F)).
      assert (Hclc1 : forall cond, In cond (conds_of (lower_control width n (gname ++ "a") a1)) -> closed_rhs b width regs cells w cond) by (intros cond Hc; change (closed_rhs (S (fuel - 2)) width regs cells w cond); apply (action_closed_ok_cond_rhs fuel width n (gname ++ "a") regs cells w a1 Hclosed1 cond Hc)).
      assert (Hclc2 : forall cond, In cond (conds_of (lower_control width N1 (gname ++ "b") a2)) -> closed_rhs b width regs cells w cond) by (intros cond Hc; change (closed_rhs (S (fuel - 2)) width regs cells w cond); apply (action_closed_ok_cond_rhs fuel width N1 (gname ++ "b") regs cells w a2 Hclosed2 cond Hc)).
      assert (Hclg_seq : forall g conns reg rhs, In (calyx_Group g conns) (lower_groups width n gname (KSeq a1 a2)) -> find_in conns = Some (reg, rhs) -> closed_rhs b width regs cells w rhs).
      { intros g conns reg rhs Hin F. change (closed_rhs (S (fuel - 2)) width regs cells w rhs).
        apply (action_closed_ok_group_rhs fuel width n gname regs cells w (KSeq a1 a2) (ltac:(cbn [action_closed_ok]; rewrite Hfst1; split; [exact Hclosed1 | exact Hclosed2])) g conns reg rhs Hin F). }
      assert (Hgc : groups_closed b width regs cells w ((G1 ++ G2)%list)).
      { assert (Hlk : lower_groups width n gname (KSeq a1 a2) = (G1 ++ G2)%list) by (unfold lower_groups; cbn [lower_action fst snd]; rewrite Ea1, Ea2; cbn [fst snd]; reflexivity). rewrite <- Hlk. apply (lower_groups_closed_full width (KSeq a1 a2) n gname b regs cells w Hclg_seq). }
      assert (Hccd1_base : control_closed_depth2 (fuel_depth C1) b width regs cells w G1 C1) by (rewrite <- Hg1, <- Hc1; apply (lower_control_closed_depth2_full width a1 n (gname ++ "a") b regs cells w Hclg1 Hclc1)).
      assert (Hccd2_base : control_closed_depth2 (fuel_depth C2) b width regs cells w G2 C2) by (rewrite <- Hg2, <- Hc2; apply (lower_control_closed_depth2_full width a2 N1 (gname ++ "b") b regs cells w Hclg2 Hclc2)).
      assert (Hccd1 : control_closed_depth2 d b width regs cells w G1 C1) by (apply (ccd_mono_up (fuel_depth C1) d b width regs cells w G1 C1 ltac:(unfold d; apply Nat.le_max_l) Hccd1_base)).
      assert (Hccd2 : control_closed_depth2 d b width regs cells w G2 C2) by (apply (ccd_mono_up (fuel_depth C2) d b width regs cells w G2 C2 ltac:(unfold d; apply Nat.le_max_r) Hccd2_base)).
      assert (Hccd1' : control_closed_depth2 d b width regs cells w ((G1 ++ G2)%list) C1) by (apply (ccd_lift_full_conds d b width regs cells w w G1 ((G1 ++ G2)%list) C1 (fun rhs Hin Hr => Hr) Hgc Hccd1)).
      assert (Hccd2' : control_closed_depth2 d b width regs cells w ((G1 ++ G2)%list) C2) by (apply (ccd_lift_full_conds d b width regs cells w w G2 ((G1 ++ G2)%list) C2 (fun rhs Hin Hr => Hr) Hgc Hccd2)).
      assert (Hdisj_g2 : forall g, control_enables g C1 -> forall n0 conns, In (calyx_Group n0 conns) G2 -> n0 <> g).
      { intros g Hce n0 conns Hin. rewrite <- Hc1 in Hce. rewrite <- Hg2 in Hin. apply (control_enables_lower_groups_disjoint_ba width n N1 gname a1 a2 g Hce n0 conns Hin). }
      assert (Hdisj_g1 : forall g, control_enables g C2 -> forall n0 conns, In (calyx_Group n0 conns) G1 -> n0 <> g).
      { intros g Hce n0 conns Hin. rewrite <- Hc2 in Hce. rewrite <- Hg1 in Hin. apply (control_enables_lower_groups_disjoint_ab width n N1 gname a1 a2 g Hce n0 conns Hin). }
      assert (Hlen : length ((seq_steps C1 ++ seq_steps C2)%list) <= S f0).
      { unfold f0. rewrite Hlc in Hge. rewrite (fuel_depth_seq ((seq_steps C1 ++ seq_steps C2)%list)) in Hge. pose proof (length_le_list_fuel ((seq_steps C1 ++ seq_steps C2)%list)). lia. }
      assert (Hfd1 : fuel_depth C1 <= fuel - 4).
      { rewrite Hlc in Hge. rewrite (fuel_depth_seq ((seq_steps C1 ++ seq_steps C2)%list)) in Hge. pose proof (fuel_depth_seq_append_le C1 C2). rewrite (fuel_depth_seq ((seq_steps C1 ++ seq_steps C2)%list)) in H. lia. }
      assert (Hfd2 : fuel_depth C2 <= fuel - 4).
      { rewrite Hlc in Hge. rewrite (fuel_depth_seq ((seq_steps C1 ++ seq_steps C2)%list)) in Hge. pose proof (fuel_depth_seq_append_le_r C1 C2). rewrite (fuel_depth_seq ((seq_steps C1 ++ seq_steps C2)%list)) in H. lia. }
      assert (Hfuel1 : b + d + 2 + fuel_depth C1 <= f0).
      { unfold b, d, f0. assert (Hd : Nat.max (fuel_depth C1) (fuel_depth C2) <= fuel - 4) by (apply Nat.max_lub; assumption). lia. }
      assert (Hfuel2 : b + d + 2 + fuel_depth C2 <= S f0 - length (seq_steps C1) - 1).
      { unfold b, d, f0. assert (Hd : Nat.max (fuel_depth C1) (fuel_depth C2) <= fuel - 4) by (apply Nat.max_lub; assumption).
        assert (Hle : length (seq_steps C1) <= fuel - 4). { pose proof (length_le_list_fuel (seq_steps C1)). pose proof (list_fuel_app (seq_steps C1) (seq_steps C2)). rewrite Hlc in Hge. rewrite (fuel_depth_seq ((seq_steps C1 ++ seq_steps C2)%list)) in Hge. lia. }
        lia. }
      assert (Hff : 4 * fuel = S (S f0)) by (unfold f0; lia).
      assert (HnopipeG12 : forall g0 conns, In (calyx_Group g0 conns) ((G1 ++ G2)%list) -> find_pipe_in conns = None).
      { intros g0 conns Hin. apply (Hnopipe g0 conns). unfold lower_groups. cbn [lower_action fst snd]. rewrite Ea1, Ea2. cbn [fst snd]. exact Hin. }
      rewrite IHa2. rewrite HR1. rewrite Hff.
      rewrite <- (exec_control_groups_app_right C1 (S (S f0)) width regs cells w G1 G2 HnopipeG12 Hdisj_g2).
      rewrite <- (exec_control_groups_app_left2 C2 (S (S f0)) width (fst (exec_control (S (S f0)) width regs (fun _ => 0) cells w ((G1 ++ G2)%list) C1)) cells w G1 G2 HnopipeG12 Hdisj_g1).
      apply (exec_control_seq_compose C1 C2 d b f0 width regs cells w ((G1 ++ G2)%list) HnopipeG12 Hccd1' Hccd2' Hlen Hfuel1 Hfuel2).
  - (* KIf c tb fb *)
    unfold lower_groups, lower_control. cbn [exec_action lower_action].
    destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[W1 G1] C1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[W2 G2] C2]] eqn:Ef. cbn [fst snd].
    pose proof (f_equal fst Ec) as Hfstc. cbn [fst] in Hfstc.
    pose proof (f_equal fst Et) as Hfstt. cbn [fst] in Hfstt.
    simpl in Hcok, Hconns, Hclosed.
    destruct Hcok as [Hcok_c [Hcok_t Hcok_f]]. destruct Hconns as [Hconns_c [Hconns_t Hconns_f]]. destruct Hclosed as [Hclosed_c [Hclosed_t Hclosed_f]].
    rewrite Hfstc in Hcok_t, Hconns_t, Hclosed_t. rewrite Hfstc in Hcok_f, Hconns_f, Hclosed_f. rewrite Hfstt in Hcok_f, Hconns_f, Hclosed_f.
    destruct Hclosed_c as [Hcl_c [Hclvar_c Hregvar_c]].
    (* cond content *)
    assert (Hb_c : forall op, In op (expr_binops c) -> binop_supported op) by (intros op H; apply (Hb op (in_action_binops_if_c c tb fb op H))).
    assert (Hus_c : forall op, In op (expr_unops c) -> unop_supported op) by (intros op H; apply (Hus op (in_action_unops_if_c c tb fb op H))).
    destruct Henvok as [HenvokC [HenvokT HenvokF]].
    assert (Hev_c : forall v, In v (expr_vars c) -> eval_port (fuel - 2) width regs (fun _ => 0) cells w (v ++ ".out") = env v) by (exact HenvokC).
    assert (Hreg_c : forall r, In r (expr_regs c) -> eval_port (fuel - 2) width regs (fun _ => 0) cells w (r ++ ".out") = regs r) by (intros r H; apply (Hreg r); apply (action_regs_if_c c tb fb r H)).
    (* sub-action premises for tb *)
    assert (Hb_t : forall op, In op (action_binops tb) -> binop_supported op) by (intros op H; apply (Hb op (in_action_binops_if_t c tb fb op H))).
    assert (Hb_f : forall op, In op (action_binops fb) -> binop_supported op) by (intros op H; apply (Hb op (in_action_binops_if_f c tb fb op H))).
    assert (Hus_t : forall op, In op (action_unops tb) -> unop_supported op) by (intros op H; apply (Hus op (in_action_unops_if_t c tb fb op H))).
    assert (Hus_f : forall op, In op (action_unops fb) -> unop_supported op) by (intros op H; apply (Hus op (in_action_unops_if_f c tb fb op H))).
    assert (Hnbinop_t : forall v, In v (action_names tb) -> not_binop_name v) by (intros v H; apply (Hnbinop v (action_names_if_t c tb fb v H))).
    assert (Hnbinop_f : forall v, In v (action_names fb) -> not_binop_name v) by (intros v H; apply (Hnbinop v (action_names_if_f c tb fb v H))).
    assert (Hnunop_t : forall v, In v (action_names tb) -> not_unop_name v) by (intros v H; apply (Hnunop v (action_names_if_t c tb fb v H))).
    assert (Hnunop_f : forall v, In v (action_names fb) -> not_unop_name v) by (intros v H; apply (Hnunop v (action_names_if_f c tb fb v H))).
    assert (Hdf_t : forall v, In v (action_names tb) -> dot_free v = true) by (intros v H; apply (Hdf v (action_names_if_t c tb fb v H))).
    assert (Hdf_f : forall v, In v (action_names fb) -> dot_free v = true) by (intros v H; apply (Hdf v (action_names_if_f c tb fb v H))).
    assert (Hssa_t : forall lhs0 e0 e1, In (KAssign lhs0 e0) (sub_actions tb) -> In (KAssign lhs0 e1) (sub_actions tb) -> e0 = e1) by (intros lhs0 e0 e1 H1 H2; apply (Hssa lhs0 e0 e1 (sub_actions_in_if_l c tb fb (KAssign lhs0 e0) H1) (sub_actions_in_if_l c tb fb (KAssign lhs0 e1) H2))).
    assert (Hssa_f : forall lhs0 e0 e1, In (KAssign lhs0 e0) (sub_actions fb) -> In (KAssign lhs0 e1) (sub_actions fb) -> e0 = e1) by (intros lhs0 e0 e1 H1 H2; apply (Hssa lhs0 e0 e1 (sub_actions_in_if_r c tb fb (KAssign lhs0 e0) H1) (sub_actions_in_if_r c tb fb (KAssign lhs0 e1) H2))).
    assert (Hdisjvr_t : forall v, In v (action_regs tb) -> ~ In v (action_vars tb)) by (intros v H1 H2; apply (Hdisjvr v (action_regs_if_t c tb fb v H1)); apply (action_vars_if_t c tb fb v H2)).
    assert (Hdisjvr_f : forall v, In v (action_regs fb) -> ~ In v (action_vars fb)) by (intros v H1 H2; apply (Hdisjvr v (action_regs_if_f c tb fb v H1)); apply (action_vars_if_f c tb fb v H2)).
    assert (Hnn_t : forall v, In v (action_names tb) -> v <> "") by (intros v H; apply (Hnn v (action_names_if_t c tb fb v H))).
    assert (Hnn_f : forall v, In v (action_names fb) -> v <> "") by (intros v H; apply (Hnn v (action_names_if_f c tb fb v H))).
    assert (Hregcell_t : forall r, In r (action_regs tb) -> cell_prim r cells = Some "std_reg") by (intros r H; apply (Hregcell r (action_regs_if_t c tb fb r H))).
    assert (Hregcell_f : forall r, In r (action_regs fb) -> cell_prim r cells = Some "std_reg") by (intros r H; apply (Hregcell r (action_regs_if_f c tb fb r H))).
    assert (Hwire_t : forall v, In v (action_vars tb) -> cell_prim v cells = Some "std_wire") by (intros v H; apply (Hwire v (action_vars_if_t c tb fb v H))).
    assert (Hwire_f : forall v, In v (action_vars fb) -> cell_prim v cells = Some "std_wire") by (intros v H; apply (Hwire v (action_vars_if_f c tb fb v H))).


    assert (Hreg_t : forall r, In r (action_regs tb) -> eval_port (fuel - 2) width regs (fun _ => 0) cells w (r ++ ".out") = regs r) by (intros r H; apply (Hreg r (action_regs_if_t c tb fb r H))).
    assert (Hreg_f : forall r, In r (action_regs fb) -> eval_port (fuel - 2) width regs (fun _ => 0) cells w (r ++ ".out") = regs r) by (intros r H; apply (Hreg r (action_regs_if_f c tb fb r H))).
    assert (Hge_t : fuel >= fuel_depth (lower_control width nc (gname ++ "t") tb) + 4).
    { cut (fuel_depth (lower_control width nc (gname ++ "t") tb) <= fuel_depth (lower_control width n gname (KIf c tb fb))); [lia |].
      unfold lower_control. cbn [lower_action fst snd]. rewrite Ec, Et, Ef. cbn [fst snd fuel_depth]. lia. }
    assert (Hge_f : fuel >= fuel_depth (lower_control width nt (gname ++ "f") fb) + 4).
    { cut (fuel_depth (lower_control width nt (gname ++ "f") fb) <= fuel_depth (lower_control width n gname (KIf c tb fb))); [lia |].
      unfold lower_control. cbn [lower_action fst snd]. rewrite Ec, Et, Ef. cbn [fst snd fuel_depth]. lia. }
    specialize (IHtb fuel width nc (gname ++ "t") regs env cells w (lower_groups_find_pipe_in_none width nc (gname ++ "t") tb) Hge_t Hgt Hdot Hnames Hb_t Hcok_t Hunop Hus_t Hnbinop_t Hnunop_t Hdf_t Hssa_t Hdisjvr_t Hnn_t Hregcell_t Hwire_t Hconns_t Hclosed_t HenvokT Hreg_t).
    specialize (IHfb fuel width nt (gname ++ "f") regs env cells w (lower_groups_find_pipe_in_none width nt (gname ++ "f") fb) Hge_f Hgt Hdot Hnames Hb_f Hcok_f Hunop Hus_f Hnbinop_f Hnunop_f Hdf_f Hssa_f Hdisjvr_f Hnn_f Hregcell_f Hwire_f Hconns_f Hclosed_f HenvokF Hreg_f).
    assert (Hg1 : lower_groups width nc (gname ++ "t") tb = G1) by (unfold lower_groups; cbn [lower_action]; rewrite Et; reflexivity).
    assert (Hc1 : lower_control width nc (gname ++ "t") tb = C1) by (unfold lower_control; cbn [lower_action]; rewrite Et; reflexivity).
    assert (Hg2 : lower_groups width nt (gname ++ "f") fb = G2) by (unfold lower_groups; cbn [lower_action]; rewrite Ef; reflexivity).
    assert (Hc2 : lower_control width nt (gname ++ "f") fb = C2) by (unfold lower_control; cbn [lower_action]; rewrite Ef; reflexivity).
    rewrite Hg1, Hc1 in IHtb. rewrite Hg2, Hc2 in IHfb.
    (* cond eval *)
    assert (Hcl_c' : closed_rhs (S (4 * fuel - 2)) width regs cells w (lower_rhs_at width n c)).
    { apply (closed_rhs_mono (S (fuel - 2)) (S (4 * fuel - 2)) width regs cells w (lower_rhs_at width n c) ltac:(lia) Hcl_c). }
    assert (Hclvar_c' : forall v, In v (expr_vars c) -> forall f0, f0 >= 2 -> closed_port f0 width regs cells w (v ++ ".out")) by (intros v Hv f0 Hf0; apply (Hclvar_c v Hv f0 Hf0)).
    assert (Hregvar_c' : forall r, In r (expr_regs c) -> forall f0, f0 >= 2 -> closed_port f0 width regs cells w (r ++ ".out")) by (intros r Hr f0 Hf0; apply (Hregvar_c r Hr f0 Hf0)).
    assert (Hev_c' : forall v, In v (expr_vars c) -> eval_port (4 * fuel - 2) width regs (fun _ => 0) cells w (v ++ ".out") = env v).
    { intros v Hv. specialize (Hev_c v Hv). rewrite (eval_port_mono_multi (fuel - 2) width regs cells w (v ++ ".out") (Hclvar_c' v Hv (fuel - 2) ltac:(lia)) (4 * fuel - 2) ltac:(lia)) in Hev_c. exact Hev_c. }
    assert (Hreg_c' : forall r, In r (expr_regs c) -> eval_port (4 * fuel - 2) width regs (fun _ => 0) cells w (r ++ ".out") = regs r).
    { intros r Hr. specialize (Hreg_c r Hr). rewrite (eval_port_mono_multi (fuel - 2) width regs cells w (r ++ ".out") (Hregvar_c' r Hr (fuel - 2) ltac:(lia)) (4 * fuel - 2) ltac:(lia)) in Hreg_c. exact Hreg_c. }
    assert (Hevalc : eval_rhs (4 * fuel - 1) width regs (fun _ => 0) cells w (lower_rhs_at width n c) = eval_expr width regs env c).
    assert (Hinput_c : forall i, In i (expr_inputs c) -> is_input_port i = true).
    { intros i Hi. rewrite <- dot_free_is_input_port. apply Hdf. apply (action_names_if_c c tb fb i). apply (expr_inputs_in_expr_names c i Hi). }
    { replace (4 * fuel - 1) with (S (4 * fuel - 2)) by lia. apply (lower_expr_correct c (4 * fuel - 2) width n regs env cells w Hinput_c Hb_c Hdot Hcok_c Hus_c Hcl_c' Hconns_c Hclvar_c' Hregvar_c' Hev_c' Hreg_c'). }
    (* closedness for branches at combined groups *)
    set (d := Nat.max (fuel_depth C1) (fuel_depth C2)). set (b := S (fuel - 2)).
    assert (Hclg_t : forall g conns reg rhs, In (calyx_Group g conns) (lower_groups width nc (gname ++ "t") tb) -> find_in conns = Some (reg, rhs) -> closed_rhs b width regs cells w rhs) by (intros g conns reg rhs Hin F; change (closed_rhs (S (fuel - 2)) width regs cells w rhs); apply (action_closed_ok_group_rhs fuel width nc (gname ++ "t") regs cells w tb Hclosed_t g conns reg rhs Hin F)).
    assert (Hclg_f : forall g conns reg rhs, In (calyx_Group g conns) (lower_groups width nt (gname ++ "f") fb) -> find_in conns = Some (reg, rhs) -> closed_rhs b width regs cells w rhs) by (intros g conns reg rhs Hin F; change (closed_rhs (S (fuel - 2)) width regs cells w rhs); apply (action_closed_ok_group_rhs fuel width nt (gname ++ "f") regs cells w fb Hclosed_f g conns reg rhs Hin F)).
    assert (Hclc_t : forall cond, In cond (conds_of (lower_control width nc (gname ++ "t") tb)) -> closed_rhs b width regs cells w cond) by (intros cond Hc; change (closed_rhs (S (fuel - 2)) width regs cells w cond); apply (action_closed_ok_cond_rhs fuel width nc (gname ++ "t") regs cells w tb Hclosed_t cond Hc)).
    assert (Hclc_f : forall cond, In cond (conds_of (lower_control width nt (gname ++ "f") fb)) -> closed_rhs b width regs cells w cond) by (intros cond Hc; change (closed_rhs (S (fuel - 2)) width regs cells w cond); apply (action_closed_ok_cond_rhs fuel width nt (gname ++ "f") regs cells w fb Hclosed_f cond Hc)).
    assert (Hclg_seq : forall g conns reg rhs, In (calyx_Group g conns) (lower_groups width n gname (KIf c tb fb)) -> find_in conns = Some (reg, rhs) -> closed_rhs b width regs cells w rhs).
    { intros g conns reg rhs Hin F. change (closed_rhs (S (fuel - 2)) width regs cells w rhs). apply (action_closed_ok_group_rhs fuel width n gname regs cells w (KIf c tb fb) (ltac:(cbn [action_closed_ok]; rewrite Hfstc, Hfstt; split; [exact (conj Hcl_c (conj Hclvar_c Hregvar_c)) | split; [exact Hclosed_t | exact Hclosed_f]])) g conns reg rhs Hin F). }
    assert (Hgc : groups_closed b width regs cells w ((G1 ++ G2)%list)).
    { assert (Hlk : lower_groups width n gname (KIf c tb fb) = (G1 ++ G2)%list) by (unfold lower_groups; cbn [lower_action fst snd]; rewrite Ec, Et, Ef; cbn [fst snd]; reflexivity). rewrite <- Hlk. apply (lower_groups_closed_full width (KIf c tb fb) n gname b regs cells w Hclg_seq). }
    assert (Hccd_t_base : control_closed_depth2 (fuel_depth C1) b width regs cells w G1 C1) by (rewrite <- Hg1, <- Hc1; apply (lower_control_closed_depth2_full width tb nc (gname ++ "t") b regs cells w Hclg_t Hclc_t)).
    assert (Hccd_f_base : control_closed_depth2 (fuel_depth C2) b width regs cells w G2 C2) by (rewrite <- Hg2, <- Hc2; apply (lower_control_closed_depth2_full width fb nt (gname ++ "f") b regs cells w Hclg_f Hclc_f)).
    assert (Hccd_t : control_closed_depth2 d b width regs cells w G1 C1) by (apply (ccd_mono_up (fuel_depth C1) d b width regs cells w G1 C1 ltac:(unfold d; apply Nat.le_max_l) Hccd_t_base)).
    assert (Hccd_f : control_closed_depth2 d b width regs cells w G2 C2) by (apply (ccd_mono_up (fuel_depth C2) d b width regs cells w G2 C2 ltac:(unfold d; apply Nat.le_max_r) Hccd_f_base)).
    assert (Hccd_t' : control_closed_depth2 d b width regs cells w ((G1 ++ G2)%list) C1) by (apply (ccd_lift_full_conds d b width regs cells w w G1 ((G1 ++ G2)%list) C1 (fun rhs Hin Hr => Hr) Hgc Hccd_t)).
    assert (Hccd_f' : control_closed_depth2 d b width regs cells w ((G1 ++ G2)%list) C2) by (apply (ccd_lift_full_conds d b width regs cells w w G2 ((G1 ++ G2)%list) C2 (fun rhs Hin Hr => Hr) Hgc Hccd_f)).
    assert (Hdisj_g2 : forall g, control_enables g C1 -> forall n0 conns, In (calyx_Group n0 conns) G2 -> n0 <> g).
    { intros g Hce n0 conns Hin. rewrite <- Hc1 in Hce. rewrite <- Hg2 in Hin. apply (control_enables_lower_groups_disjoint_tf width nc nt gname tb fb g Hce n0 conns Hin). }
    assert (Hdisj_g1 : forall g, control_enables g C2 -> forall n0 conns, In (calyx_Group n0 conns) G1 -> n0 <> g).
    { intros g Hce n0 conns Hin. rewrite <- Hc2 in Hce. rewrite <- Hg1 in Hin. apply (control_enables_lower_groups_disjoint width nc nt gname tb fb g Hce n0 conns Hin). }
    (* fuel mono for branches *)
    assert (Hmax : Nat.max (fuel_depth C1) (fuel_depth C2) <= fuel - 4).
    { assert (Hk : fuel_depth (lower_control width n gname (KIf c tb fb)) = 1 + Nat.max (fuel_depth C1) (fuel_depth C2)).
      { unfold lower_control. cbn [lower_action fst snd]. rewrite Ec, Et, Ef. cbn [fst snd fuel_depth]. reflexivity. }
      rewrite Hk in Hge. lia. }
    assert (Hfuel_t : b + d + 2 + fuel_depth C1 <= 4 * fuel - 1) by (unfold b, d; lia).
    assert (Hfuel_f : b + d + 2 + fuel_depth C2 <= 4 * fuel - 1) by (unfold b, d; lia).
    assert (HnopipeG12 : forall g0 conns, In (calyx_Group g0 conns) ((G1 ++ G2)%list) -> find_pipe_in conns = None).
    { intros g0 conns Hin. apply (Hnopipe g0 conns). unfold lower_groups. cbn [lower_action fst snd]. rewrite Ec, Et, Ef. cbn [fst snd]. exact Hin. }
    replace (4 * fuel) with (S (4 * fuel - 1)) by lia. cbn [exec_control fst].
    rewrite <- (lower_rhs_at_Ee width n c nc gcond crhs ccells Ec).
    rewrite Hevalc.
    case_eq (Nat.eqb (eval_expr width regs env c) 0); intros Econd.
    * (* cond = 0: take fb *)
      rewrite IHfb.
      rewrite <- (exec_control_groups_app_left2 C2 (4 * fuel) width regs cells w G1 G2 HnopipeG12 Hdisj_g1).
      rewrite <- (exec_control_mono_multi C2 d b (4 * fuel - 1) width regs cells w ((G1 ++ G2)%list) HnopipeG12 Hfuel_f Hccd_f' (4 * fuel) ltac:(lia)).
      reflexivity.
    * (* cond <> 0: take tb *)
      rewrite IHtb.
      rewrite <- (exec_control_groups_app_right C1 (4 * fuel) width regs cells w G1 G2 HnopipeG12 Hdisj_g2).
      rewrite <- (exec_control_mono_multi C1 d b (4 * fuel - 1) width regs cells w ((G1 ++ G2)%list) HnopipeG12 Hfuel_t Hccd_t' (4 * fuel) ltac:(lia)).
      reflexivity.
  - (* KMemWrite *)
    unfold lower_groups, lower_control. cbn [exec_action lower_action fst snd]. assert (Hf : 4 * fuel = S (4 * fuel - 1)) by lia; rewrite Hf; rewrite (exec_control_seq_nil (4 * fuel - 1) width regs (fun _ => 0) cells w nil); reflexivity.
  - (* KSkip *)
    unfold lower_groups, lower_control. cbn [exec_action lower_action fst snd]. assert (Hf : 4 * fuel = S (4 * fuel - 1)) by lia; rewrite Hf; rewrite (exec_control_seq_nil (4 * fuel - 1) width regs (fun _ => 0) cells w nil); reflexivity.
  - (* KUnsupported *)
    unfold lower_groups, lower_control. cbn [exec_action lower_action fst snd]. assert (Hf : 4 * fuel = S (4 * fuel - 1)) by lia; rewrite Hf; rewrite (exec_control_seq_nil (4 * fuel - 1) width regs (fun _ => 0) cells w nil); reflexivity.
Qed.


(* ===== Definitional lift-out: lowering is self-consistent ===== *)

Fixpoint conns_fresh (width n : nat) (e : k_expr) (w : list calyx_connection) : Prop :=
  match e with
  | KBinop op l r =>
      wire_lookup ((binop_name op ++ nat_suffix n) ++ ".left") w = None /\
      wire_lookup ((binop_name op ++ nat_suffix n) ++ ".right") w = None /\
      conns_fresh width (S n) l w /\ conns_fresh width (fst (lower_expr width (S n) l)) r w
  | KCat _ l r =>
      wire_lookup ((cat_name (S n)) ++ ".in") w = None /\
      wire_lookup ((cat_name (S (S n))) ++ ".in") w = None /\
      wire_lookup ((cat_name n) ++ ".left") w = None /\
      wire_lookup ((cat_name n) ++ ".right") w = None /\
      conns_fresh width (S (S (S n))) l w /\ conns_fresh width (fst (lower_expr width (S (S (S n))) l)) r w
  | KPad _ e => wire_lookup ((cat_name n) ++ ".in") w = None /\ conns_fresh width (S n) e w
  | KSext _ e => wire_lookup ((cat_name n) ++ ".in") w = None /\ conns_fresh width (S n) e w
  | KUnop _ e => wire_lookup (("inv" ++ nat_suffix n) ++ ".in") w = None /\ conns_fresh width (S n) e w
  | _ => True
  end.


Lemma conns_ok_app_right : forall width n e w1 w2,
  conns_ok width e n w1 -> conns_ok width e n (w1 ++ w2).
Proof.
  intros width n e. revert width n.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e IHe | mem addr IHaddr | what]; intros width n w1 w2 H; cbn [conns_ok] in *.
  - exact H. - exact H. - exact H. - exact H.
  - destruct H as [Hl [Hrr [Hcl Hcr]]].
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".left") w1 w2), Hl. cbn.
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".right") w1 w2), Hrr. cbn.
    split; [reflexivity | split; [reflexivity | split; [apply (IHl width (S n) w1 w2 Hcl) | apply (IHr width (fst (lower_expr width (S n) l)) w1 w2 Hcr)]]].
  - destruct H as [Hsl [Hsr [Hl [Hrr [Hcl Hcr]]]]].
    rewrite (wire_lookup_app ((cat_name (S n)) ++ ".in") w1 w2), Hsl. cbn [wire_lookup].
    rewrite (wire_lookup_app ((cat_name (S (S n))) ++ ".in") w1 w2), Hsr. cbn [wire_lookup].
    rewrite (wire_lookup_app ((cat_name n) ++ ".left") w1 w2), Hl. cbn [wire_lookup].
    rewrite (wire_lookup_app ((cat_name n) ++ ".right") w1 w2), Hrr. cbn [wire_lookup].
    split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [apply (IHl width (S (S (S n))) w1 w2 Hcl) | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) w1 w2 Hcr)]]]]].
  - destruct H as [Hi He]. rewrite (wire_lookup_app ((cat_name n) ++ ".in") w1 w2), Hi. cbn. split; [reflexivity | apply (IHe width (S n) w1 w2 He)].
  - destruct H as [Hi He]. rewrite (wire_lookup_app ((cat_name n) ++ ".in") w1 w2), Hi. cbn. split; [reflexivity | apply (IHe width (S n) w1 w2 He)].
  - destruct H as [Hi He]. rewrite (wire_lookup_app (("inv" ++ nat_suffix n) ++ ".in") w1 w2), Hi. cbn. split; [reflexivity | apply (IHe width (S n) w1 w2 He)].
  - exact H.
  - exact H.
Qed.

Lemma conns_ok_app_left : forall width n e w1 w2,
  conns_fresh width n e w1 -> conns_ok width e n w2 -> conns_ok width e n (w1 ++ w2).
Proof.
  intros width n e. revert width n.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e IHe | mem addr IHaddr | what]; intros width n w1 w2 Hf H; cbn [conns_ok conns_fresh] in *.
  - exact H. - exact H. - exact H. - exact H.
  - destruct Hf as [Hfl [Hfr [Hfl' Hfr']]]. destruct H as [Hl [Hrr [Hcl Hcr]]].
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".left") w1 w2), Hfl. cbn.
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".right") w1 w2), Hfr. cbn.
    split; [exact Hl | split; [exact Hrr | split; [apply (IHl width (S n) w1 w2 Hfl' Hcl) | apply (IHr width (fst (lower_expr width (S n) l)) w1 w2 Hfr' Hcr)]]].
  - destruct Hf as [Hfsl [Hfsr [Hfl [Hfr [Hfl' Hfr']]]]]. destruct H as [Hsl [Hsr [Hl [Hrr [Hcl Hcr]]]]].
    rewrite (wire_lookup_app ((cat_name (S n)) ++ ".in") w1 w2), Hfsl. cbn [wire_lookup].
    rewrite (wire_lookup_app ((cat_name (S (S n))) ++ ".in") w1 w2), Hfsr. cbn [wire_lookup].
    rewrite (wire_lookup_app ((cat_name n) ++ ".left") w1 w2), Hfl. cbn [wire_lookup].
    rewrite (wire_lookup_app ((cat_name n) ++ ".right") w1 w2), Hfr. cbn [wire_lookup].
    split; [exact Hsl | split; [exact Hsr | split; [exact Hl | split; [exact Hrr | split; [apply (IHl width (S (S (S n))) w1 w2 Hfl' Hcl) | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) w1 w2 Hfr' Hcr)]]]]].
  - destruct Hf as [Hfi Hfe]. destruct H as [Hi He]. rewrite (wire_lookup_app ((cat_name n) ++ ".in") w1 w2), Hfi. cbn. split; [exact Hi | apply (IHe width (S n) w1 w2 Hfe He)].
  - destruct Hf as [Hfi Hfe]. destruct H as [Hi He]. rewrite (wire_lookup_app ((cat_name n) ++ ".in") w1 w2), Hfi. cbn. split; [exact Hi | apply (IHe width (S n) w1 w2 Hfe He)].
  - destruct Hf as [Hfi Hfe]. destruct H as [Hi He]. rewrite (wire_lookup_app (("inv" ++ nat_suffix n) ++ ".in") w1 w2), Hfi. cbn. split; [exact Hi | apply (IHe width (S n) w1 w2 Hfe He)].
  - exact H.
  - exact H.
Qed.

Lemma conns_fresh_lower_conns_at : forall width base e n' e',
  fst (lower_expr width base e) <= n' ->
  conns_fresh width n' e' (lower_conns_at width base e).
Proof.
  intros width base e n' e'. revert n'.
  induction e' as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e1 IHe | sz e1 IHe | op e0 IHe | mem addr IHaddr | what]; intros n' Hge; cbn [conns_fresh].
  - exact I. - exact I. - exact I. - exact I.
  - split; [apply (lower_conns_dot_left_fresh_ge op n' width base e Hge) | split; [apply (lower_conns_dot_right_fresh_ge op n' width base e Hge) | split; [apply (IHl (S n') ltac:(transitivity n'; [exact Hge | lia])) | apply (IHr (fst (lower_expr width (S n') l)) ltac:(transitivity n'; [exact Hge | transitivity (S n'); [lia | apply (lower_expr_counter_ge width (S n') l)]]))]]].
  - split; [apply (lower_conns_cat_in_fresh_ge (S n') width base e ltac:(lia)) | split; [apply (lower_conns_cat_in_fresh_ge (S (S n')) width base e ltac:(lia)) | split; [apply (lower_conns_cat_left_fresh_ge n' width base e Hge) | split; [apply (lower_conns_cat_right_fresh_ge n' width base e Hge) | split; [apply (IHl (S (S (S n'))) ltac:(lia)) | apply (IHr (fst (lower_expr width (S (S (S n'))) l)) ltac:(transitivity (S (S (S n'))); [lia | apply (lower_expr_counter_ge width (S (S (S n'))) l)]))]]]]].
  - split; [apply (lower_conns_cat_in_fresh_ge n' width base e Hge) | apply (IHe (S n') ltac:(transitivity n'; [exact Hge | lia]))].
  - split; [apply (lower_conns_cat_in_fresh_ge n' width base e Hge) | apply (IHe (S n') ltac:(transitivity n'; [exact Hge | lia]))].
  - split; [apply (lower_conns_inv_in_fresh_ge n' width base e Hge) | apply (IHe (S n') ltac:(transitivity n'; [exact Hge | lia]))].
  - exact I.
  - exact I.
Qed.

Lemma conns_ok_lower : forall width n e, conns_ok width e n (lower_conns_at width n e).
Proof.
  intros width n e. revert width n.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e0 IHe | mem addr IHaddr | what]; intros width n; unfold lower_conns_at; cbn [lower_expr fst snd].
  - exact I. - exact I. - exact I. - exact I.
  - destruct (lower_expr width (S n) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er. cbn [fst snd].
    assert (Hn1 : S n <= n1) by (pose proof (lower_expr_counter_ge width (S n) l) as Hc; rewrite (f_equal fst El) in Hc; cbn [fst] in Hc; exact Hc).
    assert (Hfll : wire_lookup ((binop_name op ++ nat_suffix n) ++ ".left") cl = None) by (rewrite <- (lower_conns_at_Ee width (S n) l n1 cl rl ccl El); apply (lower_conns_dot_left_fresh (binop_name op ++ nat_suffix n) width (S n) l (fun op' m Hle => binop_name_neq op op' n m ltac:(lia)) (fun m Hle => binop_cat_neq op n m))).
    assert (Hflr : wire_lookup ((binop_name op ++ nat_suffix n) ++ ".right") cl = None).
    { rewrite <- (lower_conns_at_Ee width (S n) l n1 cl rl ccl El). apply (lower_conns_dot_right_fresh (binop_name op ++ nat_suffix n) width (S n) l (fun op' m Hle => binop_name_neq op op' n m ltac:(lia)) (fun m Hle => binop_cat_neq op n m)). }
    assert (Hfrl : wire_lookup ((binop_name op ++ nat_suffix n) ++ ".left") cr = None).
    { rewrite <- (lower_conns_at_Ee width n1 r n2 cr rr ccr Er). apply (lower_conns_dot_left_fresh (binop_name op ++ nat_suffix n) width n1 r (fun op' m Hle => binop_name_neq op op' n m ltac:(lia)) (fun m Hle => binop_cat_neq op n m)). }
    assert (Hfrr : wire_lookup ((binop_name op ++ nat_suffix n) ++ ".right") cr = None).
    { rewrite <- (lower_conns_at_Ee width n1 r n2 cr rr ccr Er). apply (lower_conns_dot_right_fresh (binop_name op ++ nat_suffix n) width n1 r (fun op' m Hle => binop_name_neq op op' n m ltac:(lia)) (fun m Hle => binop_cat_neq op n m)). }
    assert (Hconns_l : conns_ok width l (S n) cl) by (specialize (IHl width (S n)); unfold lower_conns_at in IHl; rewrite El in IHl; cbn [fst snd] in IHl; exact IHl).
    assert (Hconns_r : conns_ok width r n1 cr) by (specialize (IHr width n1); unfold lower_conns_at in IHr; rewrite Er in IHr; cbn [fst snd] in IHr; exact IHr).
    split.
    { rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".left") (cl ++ cr) (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".left") rl) (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".right") rr) nil))).
      rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".left") cl cr), Hfll. cbn. rewrite Hfrl. cbn. cbn [wire_lookup]. rewrite (string_eqb_refl ((binop_name op ++ nat_suffix n) ++ ".left")). cbn.
      rewrite <- (lower_rhs_at_Ee width (S n) l n1 cl rl ccl El). reflexivity. }
    split.
    { rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".right") (cl ++ cr) (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".left") rl) (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".right") rr) nil))).
      rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".right") cl cr), Hflr. cbn. rewrite Hfrr. cbn. cbn [wire_lookup].
      rewrite (String_eqb_neq ((binop_name op ++ nat_suffix n) ++ ".left") ((binop_name op ++ nat_suffix n) ++ ".right")) by (apply (dot_left_neq_dot_right (binop_name op ++ nat_suffix n) (binop_name op ++ nat_suffix n))). cbn. rewrite (string_eqb_refl ((binop_name op ++ nat_suffix n) ++ ".right")). cbn.
      rewrite (f_equal fst El). rewrite <- (lower_rhs_at_Ee width n1 r n2 cr rr ccr Er). reflexivity. }
    rewrite <- (app_assoc cl cr (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".left") rl) (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".right") rr) nil))).
    split.
    + apply (conns_ok_app_right width (S n) l cl (cr ++ (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".left") rl) (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".right") rr) nil))) Hconns_l).
    + rewrite (f_equal fst El).
      assert (Hfcl : conns_fresh width n1 r cl).
      { rewrite <- (lower_conns_at_Ee width (S n) l n1 cl rl ccl El). apply (conns_fresh_lower_conns_at width (S n) l n1 r). rewrite (f_equal fst El). cbn [fst]. reflexivity. }
      assert (Hconns_r_top : conns_ok width r n1 (cr ++ (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".left") rl) (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".right") rr) nil)))).
      { apply (conns_ok_app_right width n1 r cr (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".left") rl) (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".right") rr) nil)) Hconns_r). }
      apply (conns_ok_app_left width n1 r cl (cr ++ (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".left") rl) (cons (calyx_Conn ((binop_name op ++ nat_suffix n) ++ ".right") rr) nil))) Hfcl Hconns_r_top).
  - destruct (lower_expr width (S (S (S n))) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er. cbn [fst snd].
    assert (Hn1 : S (S (S n)) <= n1) by (pose proof (lower_expr_counter_ge width (S (S (S n))) l) as Hc; rewrite (f_equal fst El) in Hc; cbn [fst] in Hc; exact Hc).
    assert (Hfsl : wire_lookup ((cat_name (S n)) ++ ".in") cl = None).
    { rewrite <- (lower_conns_at_Ee width (S (S (S n))) l n1 cl rl ccl El). apply (lower_conns_cat_in_fresh_lt (S n) width (S (S (S n))) l ltac:(lia)). }
    assert (Hfsr : wire_lookup ((cat_name (S (S n))) ++ ".in") cl = None).
    { rewrite <- (lower_conns_at_Ee width (S (S (S n))) l n1 cl rl ccl El). apply (lower_conns_cat_in_fresh_lt (S (S n)) width (S (S (S n))) l ltac:(lia)). }
    assert (Hfll : wire_lookup ((cat_name n) ++ ".left") cl = None).
    { rewrite <- (lower_conns_at_Ee width (S (S (S n))) l n1 cl rl ccl El). apply (lower_conns_dot_left_fresh (cat_name n) width (S (S (S n))) l (fun op' m Hle => cat_binop_neq n op' m) (fun m Hle => cat_name_neq n m ltac:(lia))). }
    assert (Hflr : wire_lookup ((cat_name n) ++ ".right") cl = None).
    { rewrite <- (lower_conns_at_Ee width (S (S (S n))) l n1 cl rl ccl El). apply (lower_conns_dot_right_fresh (cat_name n) width (S (S (S n))) l (fun op' m Hle => cat_binop_neq n op' m) (fun m Hle => cat_name_neq n m ltac:(lia))). }
    assert (Hfrl : wire_lookup ((cat_name n) ++ ".left") cr = None).
    { rewrite <- (lower_conns_at_Ee width n1 r n2 cr rr ccr Er). apply (lower_conns_dot_left_fresh (cat_name n) width n1 r (fun op' m Hle => cat_binop_neq n op' m) (fun m Hle => cat_name_neq n m ltac:(lia))). }
    assert (Hfrr : wire_lookup ((cat_name n) ++ ".right") cr = None).
    { rewrite <- (lower_conns_at_Ee width n1 r n2 cr rr ccr Er). apply (lower_conns_dot_right_fresh (cat_name n) width n1 r (fun op' m Hle => cat_binop_neq n op' m) (fun m Hle => cat_name_neq n m ltac:(lia))). }
    assert (Hfsl_r : wire_lookup ((cat_name (S n)) ++ ".in") cr = None).
    { rewrite <- (lower_conns_at_Ee width n1 r n2 cr rr ccr Er). apply (lower_conns_cat_in_fresh_lt (S n) width n1 r ltac:(lia)). }
    assert (Hfsr_r : wire_lookup ((cat_name (S (S n))) ++ ".in") cr = None).
    { rewrite <- (lower_conns_at_Ee width n1 r n2 cr rr ccr Er). apply (lower_conns_cat_in_fresh_lt (S (S n)) width n1 r ltac:(lia)). }
    assert (Hconns_l : conns_ok width l (S (S (S n))) cl) by (specialize (IHl width (S (S (S n)))); unfold lower_conns_at in IHl; rewrite El in IHl; cbn [fst snd] in IHl; exact IHl).
    assert (Hconns_r : conns_ok width r n1 cr) by (specialize (IHr width n1); unfold lower_conns_at in IHr; rewrite Er in IHr; cbn [fst snd] in IHr; exact IHr).
    split.
    { rewrite (wire_lookup_app ((cat_name (S n)) ++ ".in") (cl ++ cr) (cons (calyx_Conn ((cat_name (S n)) ++ ".in") rl) (cons (calyx_Conn ((cat_name (S (S n))) ++ ".in") rr) (cons (calyx_Conn ((cat_name n) ++ ".left") (calyx_Sig ((cat_name (S n)) ++ ".out"))) (cons (calyx_Conn ((cat_name n) ++ ".right") (calyx_Sig ((cat_name (S (S n))) ++ ".out"))) nil))))).
      rewrite (wire_lookup_app ((cat_name (S n)) ++ ".in") cl cr), Hfsl. cbn [wire_lookup]. rewrite Hfsl_r. cbn [wire_lookup].
      rewrite (string_eqb_refl ((cat_name (S n)) ++ ".in")). cbn [wire_lookup].
      rewrite <- (lower_rhs_at_Ee width (S (S (S n))) l n1 cl rl ccl El). reflexivity. }
    split.
    { rewrite (wire_lookup_app ((cat_name (S (S n))) ++ ".in") (cl ++ cr) (cons (calyx_Conn ((cat_name (S n)) ++ ".in") rl) (cons (calyx_Conn ((cat_name (S (S n))) ++ ".in") rr) (cons (calyx_Conn ((cat_name n) ++ ".left") (calyx_Sig ((cat_name (S n)) ++ ".out"))) (cons (calyx_Conn ((cat_name n) ++ ".right") (calyx_Sig ((cat_name (S (S n))) ++ ".out"))) nil))))).
      rewrite (wire_lookup_app ((cat_name (S (S n))) ++ ".in") cl cr), Hfsr. cbn [wire_lookup]. rewrite Hfsr_r. cbn [wire_lookup].
      rewrite (String_eqb_neq ((cat_name (S n)) ++ ".in") ((cat_name (S (S n))) ++ ".in")) by (intro Hc; apply (cat_name_neq (S n) (S (S n)) ltac:(lia)); apply append_inj_l in Hc; exact Hc). cbn [wire_lookup].
      rewrite (string_eqb_refl ((cat_name (S (S n))) ++ ".in")). cbn [wire_lookup].
      rewrite (f_equal fst El). rewrite <- (lower_rhs_at_Ee width n1 r n2 cr rr ccr Er). reflexivity. }
    split.
    { rewrite (wire_lookup_app ((cat_name n) ++ ".left") (cl ++ cr) (cons (calyx_Conn ((cat_name (S n)) ++ ".in") rl) (cons (calyx_Conn ((cat_name (S (S n))) ++ ".in") rr) (cons (calyx_Conn ((cat_name n) ++ ".left") (calyx_Sig ((cat_name (S n)) ++ ".out"))) (cons (calyx_Conn ((cat_name n) ++ ".right") (calyx_Sig ((cat_name (S (S n))) ++ ".out"))) nil))))).
      rewrite (wire_lookup_app ((cat_name n) ++ ".left") cl cr), Hfll. cbn [wire_lookup]. rewrite Hfrl. cbn [wire_lookup].
      rewrite (String_eqb_neq ((cat_name (S n)) ++ ".in") ((cat_name n) ++ ".left")) by (apply (dot_in_neq_dot_left (cat_name (S n)) (cat_name n))). cbn [wire_lookup].
      rewrite (String_eqb_neq ((cat_name (S (S n))) ++ ".in") ((cat_name n) ++ ".left")) by (apply (dot_in_neq_dot_left (cat_name (S (S n))) (cat_name n))). cbn [wire_lookup].
      rewrite (string_eqb_refl ((cat_name n) ++ ".left")). cbn [wire_lookup]. reflexivity. }
    split.
    { rewrite (wire_lookup_app ((cat_name n) ++ ".right") (cl ++ cr) (cons (calyx_Conn ((cat_name (S n)) ++ ".in") rl) (cons (calyx_Conn ((cat_name (S (S n))) ++ ".in") rr) (cons (calyx_Conn ((cat_name n) ++ ".left") (calyx_Sig ((cat_name (S n)) ++ ".out"))) (cons (calyx_Conn ((cat_name n) ++ ".right") (calyx_Sig ((cat_name (S (S n))) ++ ".out"))) nil))))).
      rewrite (wire_lookup_app ((cat_name n) ++ ".right") cl cr), Hflr. cbn [wire_lookup]. rewrite Hfrr. cbn [wire_lookup].
      rewrite (String_eqb_neq ((cat_name (S n)) ++ ".in") ((cat_name n) ++ ".right")) by (apply (dot_in_neq_dot_right (cat_name (S n)) (cat_name n))). cbn [wire_lookup].
      rewrite (String_eqb_neq ((cat_name (S (S n))) ++ ".in") ((cat_name n) ++ ".right")) by (apply (dot_in_neq_dot_right (cat_name (S (S n))) (cat_name n))). cbn [wire_lookup].
      rewrite (String_eqb_neq ((cat_name n) ++ ".left") ((cat_name n) ++ ".right")) by (apply (dot_left_neq_dot_right (cat_name n) (cat_name n))). cbn [wire_lookup].
      rewrite (string_eqb_refl ((cat_name n) ++ ".right")). cbn [wire_lookup]. reflexivity. }
    rewrite <- (app_assoc cl cr (cons (calyx_Conn ((cat_name (S n)) ++ ".in") rl) (cons (calyx_Conn ((cat_name (S (S n))) ++ ".in") rr) (cons (calyx_Conn ((cat_name n) ++ ".left") (calyx_Sig ((cat_name (S n)) ++ ".out"))) (cons (calyx_Conn ((cat_name n) ++ ".right") (calyx_Sig ((cat_name (S (S n))) ++ ".out"))) nil))))).
    split.
    + apply (conns_ok_app_right width (S (S (S n))) l cl (cr ++ (cons (calyx_Conn ((cat_name (S n)) ++ ".in") rl) (cons (calyx_Conn ((cat_name (S (S n))) ++ ".in") rr) (cons (calyx_Conn ((cat_name n) ++ ".left") (calyx_Sig ((cat_name (S n)) ++ ".out"))) (cons (calyx_Conn ((cat_name n) ++ ".right") (calyx_Sig ((cat_name (S (S n))) ++ ".out"))) nil))))) Hconns_l).
    + rewrite (f_equal fst El).
      assert (Hfcl : conns_fresh width n1 r cl).
      { rewrite <- (lower_conns_at_Ee width (S (S (S n))) l n1 cl rl ccl El). apply (conns_fresh_lower_conns_at width (S (S (S n))) l n1 r). rewrite (f_equal fst El). cbn [fst]. reflexivity. }
      assert (Hconns_r_top : conns_ok width r n1 (cr ++ (cons (calyx_Conn ((cat_name (S n)) ++ ".in") rl) (cons (calyx_Conn ((cat_name (S (S n))) ++ ".in") rr) (cons (calyx_Conn ((cat_name n) ++ ".left") (calyx_Sig ((cat_name (S n)) ++ ".out"))) (cons (calyx_Conn ((cat_name n) ++ ".right") (calyx_Sig ((cat_name (S (S n))) ++ ".out"))) nil)))))).
      { apply (conns_ok_app_right width n1 r cr (cons (calyx_Conn ((cat_name (S n)) ++ ".in") rl) (cons (calyx_Conn ((cat_name (S (S n))) ++ ".in") rr) (cons (calyx_Conn ((cat_name n) ++ ".left") (calyx_Sig ((cat_name (S n)) ++ ".out"))) (cons (calyx_Conn ((cat_name n) ++ ".right") (calyx_Sig ((cat_name (S (S n))) ++ ".out"))) nil)))) Hconns_r). }
      apply (conns_ok_app_left width n1 r cl (cr ++ (cons (calyx_Conn ((cat_name (S n)) ++ ".in") rl) (cons (calyx_Conn ((cat_name (S (S n))) ++ ".in") rr) (cons (calyx_Conn ((cat_name n) ++ ".left") (calyx_Sig ((cat_name (S n)) ++ ".out"))) (cons (calyx_Conn ((cat_name n) ++ ".right") (calyx_Sig ((cat_name (S (S n))) ++ ".out"))) nil))))) Hfcl Hconns_r_top).
  - destruct (lower_expr width (S n) e) as [n1 [[cs rhs] ccs]] eqn:Ee. cbn [fst snd].
    assert (Hfin : wire_lookup ((cat_name n) ++ ".in") cs = None).
    { rewrite <- (lower_conns_at_Ee width (S n) e n1 cs rhs ccs Ee). apply (lower_conns_cat_in_fresh_le n width (S n) e ltac:(lia)). }
    assert (Hconns_e : conns_ok width e (S n) cs) by (specialize (IHe width (S n)); unfold lower_conns_at in IHe; rewrite Ee in IHe; cbn [fst snd] in IHe; exact IHe).
    split.
    { rewrite (wire_lookup_app ((cat_name n) ++ ".in") cs (cons (calyx_Conn ((cat_name n) ++ ".in") rhs) nil)), Hfin. cbn. simpl. rewrite (string_eqb_refl (nat_suffix n ++ ".in")). simpl. rewrite <- (lower_rhs_at_Ee width (S n) e n1 cs rhs ccs Ee). reflexivity. }
    { apply (conns_ok_app_right width (S n) e cs (cons (calyx_Conn ((cat_name n) ++ ".in") rhs) nil) Hconns_e). }
  - destruct (lower_expr width (S n) e) as [n1 [[cs rhs] ccs]] eqn:Ee. cbn [fst snd].
    assert (Hfin : wire_lookup ((cat_name n) ++ ".in") cs = None).
    { rewrite <- (lower_conns_at_Ee width (S n) e n1 cs rhs ccs Ee). apply (lower_conns_cat_in_fresh_le n width (S n) e ltac:(lia)). }
    assert (Hconns_e : conns_ok width e (S n) cs) by (specialize (IHe width (S n)); unfold lower_conns_at in IHe; rewrite Ee in IHe; cbn [fst snd] in IHe; exact IHe).
    split.
    { rewrite (wire_lookup_app ((cat_name n) ++ ".in") cs (cons (calyx_Conn ((cat_name n) ++ ".in") rhs) nil)), Hfin. cbn. simpl. rewrite (string_eqb_refl (nat_suffix n ++ ".in")). simpl. rewrite <- (lower_rhs_at_Ee width (S n) e n1 cs rhs ccs Ee). reflexivity. }
    { apply (conns_ok_app_right width (S n) e cs (cons (calyx_Conn ((cat_name n) ++ ".in") rhs) nil) Hconns_e). }
  - destruct (lower_expr width (S n) e0) as [n1 [[cs rhs] ccs]] eqn:Ee. cbn [fst snd].
    assert (Hfin : wire_lookup (("inv" ++ nat_suffix n) ++ ".in") cs = None).
    { rewrite <- (lower_conns_at_Ee width (S n) e0 n1 cs rhs ccs Ee). rewrite (append_assoc_str "inv" (nat_suffix n) ".in"). apply (lower_conns_inv_in_fresh n width (S n) e0 ltac:(lia)). }
    assert (Hconns_e : conns_ok width e0 (S n) cs) by (specialize (IHe width (S n)); unfold lower_conns_at in IHe; rewrite Ee in IHe; cbn [fst snd] in IHe; exact IHe).
    split.
    { rewrite (wire_lookup_app (("inv" ++ nat_suffix n) ++ ".in") cs (cons (calyx_Conn (("inv" ++ nat_suffix n) ++ ".in") rhs) nil)), Hfin. cbn. simpl. rewrite (string_eqb_refl (nat_suffix n ++ ".in")). simpl. rewrite <- (lower_rhs_at_Ee width (S n) e0 n1 cs rhs ccs Ee). reflexivity. }
    { apply (conns_ok_app_right width (S n) e0 cs (cons (calyx_Conn (("inv" ++ nat_suffix n) ++ ".in") rhs) nil) Hconns_e). }
  - exact I.
  - exact I.
Qed.

Fixpoint action_conns_fresh (width n : nat) (gname : string) (a : k_action) (w : list calyx_connection) : Prop :=
  match a with
  | KWrite _ e | KAssign _ e => conns_fresh width n e w
  | KSeq a1 a2 => action_conns_fresh width n (gname ++ "a") a1 w /\ action_conns_fresh width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") a2 w
  | KIf c tb fb => conns_fresh width n c w /\ action_conns_fresh width (fst (lower_expr width n c)) (gname ++ "t") tb w /\ action_conns_fresh width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") fb w
  | _ => True
  end.

Lemma action_conns_ok_app_right : forall width n gname a w1 w2,
  action_conns_ok width a n gname w1 -> action_conns_ok width a n gname (w1 ++ w2).
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname w1 w2 H; cbn [action_conns_ok] in *.
  - apply (conns_ok_app_right width n e w1 w2 H).
  - apply (conns_ok_app_right width n e w1 w2 H).
  - destruct H as [H1 H2]. split; [apply (IHa1 width n (gname ++ "a") w1 w2 H1) | apply (IHa2 width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") w1 w2 H2)].
  - destruct H as [Hc [Ht Hf]]. split; [apply (conns_ok_app_right width n c w1 w2 Hc) | split; [apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") w1 w2 Ht) | apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") w1 w2 Hf)]].
  - exact H.
  - exact H.
  - exact H.
Qed.

Lemma action_conns_ok_app_left : forall width n gname a w1 w2,
  action_conns_fresh width n gname a w1 -> action_conns_ok width a n gname w2 -> action_conns_ok width a n gname (w1 ++ w2).
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname w1 w2 Hf H; cbn [action_conns_ok action_conns_fresh] in *.
  - apply (conns_ok_app_left width n e w1 w2 Hf H).
  - apply (conns_ok_app_left width n e w1 w2 Hf H).
  - destruct Hf as [Hf1 Hf2]. destruct H as [H1 H2]. split; [apply (IHa1 width n (gname ++ "a") w1 w2 Hf1 H1) | apply (IHa2 width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") w1 w2 Hf2 H2)].
  - destruct Hf as [Hfc [Hft Hff]]. destruct H as [Hc [Ht Hf]]. split; [apply (conns_ok_app_left width n c w1 w2 Hfc Hc) | split; [apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") w1 w2 Hft Ht) | apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") w1 w2 Hff Hf)]].
  - exact H.
  - exact H.
  - exact H.
Qed.


Lemma lt_neq_trans : forall n n' m, n < n' -> n' <= m -> n <> m.
Proof. intros. lia. Qed.

Lemma lower_expr_counter_gt_S_binop : forall width n op l r, S n <= fst (lower_expr width n (KBinop op l r)).
Proof.
  intros. cbn [lower_expr fst snd].
  destruct (lower_expr width (S n) l) as [n1 [[cl rl] ccl]] eqn:El.
  destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er. cbn [fst snd].
  pose proof (lower_expr_counter_ge width (S n) l) as Hc. rewrite (f_equal fst El) in Hc. cbn [fst] in Hc.
  pose proof (lower_expr_counter_ge width n1 r) as Hc'. rewrite (f_equal fst Er) in Hc'. cbn [fst] in Hc'.
  transitivity n1; [exact Hc | exact Hc'].
Qed.

Lemma lower_expr_counter_gt_S_unop : forall width n op e, S n <= fst (lower_expr width n (KUnop op e)).
Proof.
  intros. cbn [lower_expr fst snd]. destruct (lower_expr width (S n) e) as [n1 [[cs rhs] ccs]] eqn:Ee. cbn [fst snd].
  pose proof (lower_expr_counter_ge width (S n) e) as Hc. rewrite (f_equal fst Ee) in Hc. cbn [fst] in Hc. exact Hc.
Qed.

Lemma lower_expr_counter_gt_S_cat : forall width n sz2 l r, S n <= fst (lower_expr width n (KCat sz2 l r)).
Proof.
  intros. cbn [lower_expr fst snd].
  destruct (lower_expr width (S (S (S n))) l) as [n1 [[cl rl] ccl]] eqn:El.
  destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er. cbn [fst snd].
  pose proof (lower_expr_counter_ge width (S (S (S n))) l) as Hc. rewrite (f_equal fst El) in Hc. cbn [fst] in Hc.
  pose proof (lower_expr_counter_ge width n1 r) as Hc'. rewrite (f_equal fst Er) in Hc'. cbn [fst] in Hc'.
  lia.
Qed.

Lemma lower_action_wires_cat_in_fresh : forall k width base gname a,
  k < base ->
  (forall lhs, In lhs (action_names a) -> forall m, lhs <> cat_name m) ->
  wire_lookup (cat_name k ++ ".in") (lower_wires2 width base gname a) = None.
Proof.
  intros k width base gname a. revert k width base gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros k width base gname Hk Hncat.
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). apply (lower_conns_cat_in_fresh_le k width base e Hk).
  - unfold lower_wires2. cbn [lower_action]. destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). rewrite <- (lower_rhs_at_Ee width base e n1 cs rhs ccl Ee).
    rewrite (wire_lookup_app (cat_name k ++ ".in")).
    rewrite (lower_conns_cat_in_fresh_le k width base e Hk). cbn [wire_lookup].
    rewrite (String_eqb_neq (lhs ++ ".in") ((cat_name k) ++ ".in")) by (intro H; apply (Hncat lhs ltac:(simpl; left; reflexivity) k); apply (append_inj_l lhs (cat_name k) ".in") in H; exact H).
    reflexivity.
  - unfold lower_wires2. cbn [lower_action].
    destruct (lower_action width base (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ha1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ha2. cbn [fst snd].
    rewrite (wire_lookup_app (cat_name k ++ ".in")).
    assert (k < n1) as Hk1 by (specialize (lower_action_counter_ge width base (gname ++ "a") a1); rewrite Ha1; cbn [fst]; lia).
    specialize (IHa1 k width base (gname ++ "a") Hk (fun lhs Hl => Hncat lhs (action_names_seq_l a1 a2 lhs Hl))). unfold lower_wires2 in IHa1. rewrite Ha1 in IHa1. cbn [fst snd] in IHa1. rewrite IHa1. cbn [wire_lookup].
    specialize (IHa2 k width n1 (gname ++ "b") Hk1 (fun lhs Hl => Hncat lhs (action_names_seq_r a1 a2 lhs Hl))). unfold lower_wires2 in IHa2. rewrite Ha2 in IHa2. cbn [fst snd] in IHa2. rewrite IHa2. reflexivity.
  - unfold lower_wires2. cbn [lower_action].
    destruct (lower_expr width base c) as [n1 [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width n1 (gname ++ "t") tb) as [n2 [[w1 g1] c1]] eqn:Htb.
    destruct (lower_action width n2 (gname ++ "f") fb) as [n3 [[w2 g2] c2]] eqn:Hfb. cbn [fst snd].
    rewrite (wire_lookup_app (cat_name k ++ ".in")). rewrite (wire_lookup_app (cat_name k ++ ".in")).
    rewrite <- (lower_conns_at_Ee width base c n1 gcond crhs ccells Ec). rewrite (lower_conns_cat_in_fresh_le k width base c Hk). cbn [wire_lookup].
    assert (k < n1) as Hk1 by (specialize (lower_expr_counter_ge width base c); rewrite Ec; cbn [fst]; lia).
    assert (n1 <= n2) as Hn2 by (specialize (lower_action_counter_ge width n1 (gname ++ "t") tb); rewrite Htb; cbn [fst]; lia).
    assert (k < n2) as Hk2 by lia.
    assert (n2 <= n3) as Hn3 by (specialize (lower_action_counter_ge width n2 (gname ++ "f") fb); rewrite Hfb; cbn [fst]; lia).
    specialize (IHtb k width n1 (gname ++ "t") Hk1 (fun lhs Hl => Hncat lhs (action_names_if_t c tb fb lhs Hl))). unfold lower_wires2 in IHtb. rewrite Htb in IHtb. cbn [fst snd] in IHtb. rewrite IHtb. cbn [wire_lookup].
    specialize (IHfb k width n2 (gname ++ "f") Hk2 (fun lhs Hl => Hncat lhs (action_names_if_f c tb fb lhs Hl))). unfold lower_wires2 in IHfb. rewrite Hfb in IHfb. cbn [fst snd] in IHfb. rewrite IHfb. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma conns_fresh_lower_wires : forall width n e n' gname a2,
  (forall v, In v (action_names a2) -> not_unop_name v) ->
  (forall v, In v (action_names a2) -> forall m, v <> cat_name m) ->
  fst (lower_expr width n e) <= n' ->
  conns_fresh width n e (lower_wires width n' gname a2).
Proof.
  intros width n e. revert width n.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e0 IHe | mem addr IHaddr | what]; intros width n n' gname a2 Hnu Hncat Hge; cbn [conns_fresh].
  - exact I. - exact I. - exact I. - exact I.
  - destruct (lower_expr width (S n) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    assert (Hn : n < n') by (pose proof (lower_expr_counter_gt_S_binop width n op l r); lia).
    split; [apply (lower_action_wires_dot_left_fresh (binop_name op ++ nat_suffix n) width n' gname a2 (fun op' m Hle => binop_name_neq op op' n m (lt_neq_trans n n' m Hn Hle)) (fun m Hle => binop_cat_neq op n m)) | split; [apply (lower_action_wires_dot_right_fresh (binop_name op ++ nat_suffix n) width n' gname a2 (fun op' m Hle => binop_name_neq op op' n m (lt_neq_trans n n' m Hn Hle)) (fun m Hle => binop_cat_neq op n m)) | split; [apply (IHl width (S n) n' gname a2 Hnu Hncat); rewrite (f_equal fst El); cbn [fst]; cbn [lower_expr fst snd] in Hge; rewrite El, Er in Hge; cbn [fst snd] in Hge; pose proof (lower_expr_counter_ge width n1 r) as Hc; rewrite (f_equal fst Er) in Hc; cbn [fst] in Hc; transitivity n2; [exact Hc | exact Hge] | apply (IHr width n1 n' gname a2 Hnu Hncat); rewrite (f_equal fst Er); cbn [fst]; cbn [lower_expr fst snd] in Hge; rewrite El, Er in Hge; cbn [fst snd] in Hge; exact Hge]]].
  - destruct (lower_expr width (S (S (S n))) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    assert (Hge2 : n2 <= n') by (cbn [lower_expr fst snd] in Hge; rewrite El, Er in Hge; cbn [fst snd] in Hge; exact Hge).
    assert (Hc1 : S (S (S n)) <= n1) by (pose proof (lower_expr_counter_ge width (S (S (S n))) l) as Hc; rewrite (f_equal fst El) in Hc; cbn [fst] in Hc; exact Hc).
    assert (Hc2 : n1 <= n2) by (pose proof (lower_expr_counter_ge width n1 r) as Hc; rewrite (f_equal fst Er) in Hc; cbn [fst] in Hc; exact Hc).
    assert (Hn : n < n') by lia.
    split; [apply (lower_action_wires_cat_in_fresh (S n) width n' gname a2 ltac:(lia) Hncat) | split; [apply (lower_action_wires_cat_in_fresh (S (S n)) width n' gname a2 ltac:(lia) Hncat) | split; [apply (lower_action_wires_dot_left_fresh (cat_name n) width n' gname a2 (fun op' m Hle => cat_binop_neq n op' m) (fun m Hle => cat_name_neq n m (lt_neq_trans n n' m Hn Hle))) | split; [apply (lower_action_wires_dot_right_fresh (cat_name n) width n' gname a2 (fun op' m Hle => cat_binop_neq n op' m) (fun m Hle => cat_name_neq n m (lt_neq_trans n n' m Hn Hle))) | split; [apply (IHl width (S (S (S n))) n' gname a2 Hnu Hncat); rewrite (f_equal fst El); cbn [fst]; pose proof (lower_expr_counter_ge width n1 r) as Hc; rewrite (f_equal fst Er) in Hc; cbn [fst] in Hc; lia | apply (IHr width n1 n' gname a2 Hnu Hncat); rewrite (f_equal fst Er); cbn [fst]; exact Hge2]]]]].
  - destruct (lower_expr width (S n) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    assert (Hlt : n < n') by (pose proof (lower_expr_counter_ge width (S n) e) as Hcg; rewrite Ee in Hcg; cbn [fst] in Hcg; cbn [lower_expr fst snd] in Hge; rewrite Ee in Hge; cbn [fst] in Hge; lia).
    split; [apply (lower_action_wires_cat_in_fresh n width n' gname a2 Hlt Hncat) | apply (IHe width (S n) n' gname a2 Hnu Hncat); cbn [lower_expr fst snd] in Hge; rewrite Ee in Hge; cbn [fst snd] in Hge; rewrite Ee; cbn [fst]; exact Hge].
  - destruct (lower_expr width (S n) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    assert (Hlt : n < n') by (pose proof (lower_expr_counter_ge width (S n) e) as Hcg; rewrite Ee in Hcg; cbn [fst] in Hcg; cbn [lower_expr fst snd] in Hge; rewrite Ee in Hge; cbn [fst] in Hge; lia).
    split; [apply (lower_action_wires_cat_in_fresh n width n' gname a2 Hlt Hncat) | apply (IHe width (S n) n' gname a2 Hnu Hncat); cbn [lower_expr fst snd] in Hge; rewrite Ee in Hge; cbn [fst snd] in Hge; rewrite Ee; cbn [fst]; exact Hge].
  - destruct (lower_expr width (S n) e0) as [n1 [[cs rhs] ccs]] eqn:Ee.
    assert (Hlt : n < n') by (change (S n <= n'); transitivity (fst (lower_expr width n (KUnop op e0))); [exact (lower_expr_counter_gt_S_unop width n op e0) | exact Hge]).
    split; [apply (lower_action_wires_inv_in_fresh n width n' gname a2 Hlt Hnu) | apply (IHe width (S n) n' gname a2 Hnu Hncat); rewrite Ee; simpl; cbn [lower_expr fst snd] in Hge; rewrite Ee in Hge; cbn [fst snd] in Hge; exact Hge].
  - exact I.
  - exact I.
Qed.

Lemma action_conns_fresh_lower_wires : forall width n gname a1 a2 n1,
  fst (lower_action width n gname a1) <= n1 ->
  (forall v, In v (action_names a2) -> not_unop_name v) ->
  (forall v, In v (action_names a2) -> forall m, v <> cat_name m) ->
  action_conns_fresh width n gname a1 (lower_wires width n1 gname a2).
Proof.
  intros width n gname a1. revert width n gname.
  induction a1 as [reg e | lhs e | x IHa1 y IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname a2 n1 Hge Hnu Hncat; cbn [action_conns_fresh lower_action fst snd].
  - destruct (lower_expr width n e) as [ne [[cs rhs] ccl]] eqn:Ee. cbn [lower_action fst snd] in Hge. rewrite Ee in Hge. cbn [fst snd] in Hge. apply (conns_fresh_lower_wires width n e n1 gname a2 Hnu Hncat). rewrite (f_equal fst Ee). cbn [fst]. exact Hge.
  - destruct (lower_expr width n e) as [ne [[cs rhs] ccl]] eqn:Ee. cbn [lower_action fst snd] in Hge. rewrite Ee in Hge. cbn [fst snd] in Hge. apply (conns_fresh_lower_wires width n e n1 gname a2 Hnu Hncat). rewrite (f_equal fst Ee). cbn [fst]. exact Hge.
  - destruct (lower_action width n (gname ++ "a") x) as [n1x [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1x (gname ++ "b") y) as [n2y [[w2 g2] c2]] eqn:Ey. cbn [fst snd].
    cbn [lower_action fst snd] in Hge. rewrite Ea1, Ey in Hge. cbn [fst snd] in Hge.
    split.
    + rewrite <- (lower_wires_gname_irr width n1 (gname ++ "a") gname a2). apply (IHa1 width n (gname ++ "a") a2 n1). rewrite (f_equal fst Ea1). cbn [fst]. transitivity n2y; [pose proof (lower_action_counter_ge width n1x (gname ++ "b") y) as Hc; rewrite (f_equal fst Ey) in Hc; cbn [fst] in Hc; exact Hc | exact Hge]. exact Hnu. exact Hncat.
    + rewrite <- (lower_wires_gname_irr width n1 (gname ++ "b") gname a2). apply (IHa2 width n1x (gname ++ "b") a2 n1). rewrite (f_equal fst Ey). cbn [fst]. exact Hge. exact Hnu. exact Hncat.
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    cbn [lower_action fst snd] in Hge. rewrite Ec, Et, Ef in Hge. cbn [fst snd] in Hge.
    split.
    + apply (conns_fresh_lower_wires width n c n1 gname a2 Hnu Hncat).
      transitivity (fst (lower_action width nc (gname ++ "t") tb)); [rewrite Ec; simpl; apply (lower_action_counter_ge width nc (gname ++ "t") tb) | rewrite Et; simpl; transitivity (fst (lower_action width nt (gname ++ "f") fb)); [apply (lower_action_counter_ge width nt (gname ++ "f") fb) | rewrite Ef; simpl; exact Hge]].
    + split.
      * rewrite <- (lower_wires_gname_irr width n1 (gname ++ "t") gname a2). apply (IHtb width nc (gname ++ "t") a2 n1); [rewrite Et; simpl; transitivity (fst (lower_action width nt (gname ++ "f") fb)); [apply (lower_action_counter_ge width nt (gname ++ "f") fb) | rewrite Ef; simpl; exact Hge] | exact Hnu | exact Hncat].
      * rewrite <- (lower_wires_gname_irr width n1 (gname ++ "f") gname a2). rewrite Et; cbn [fst]. apply (IHfb width nt (gname ++ "f") a2 n1); [rewrite Ef; simpl; exact Hge | exact Hnu | exact Hncat].
  - exact I.
  - exact I.
  - exact I.
Qed.


Lemma conns_fresh_app : forall width n e w1 w2,
  conns_fresh width n e w1 -> conns_fresh width n e w2 -> conns_fresh width n e (w1 ++ w2).
Proof.
  intros width n e. revert width n.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e0 IHe | mem addr IHaddr | what]; intros width n w1 w2 H1 H2; cbn [conns_fresh] in *.
  - exact I. - exact I. - exact I. - exact I.
  - destruct H1 as [H1l [H1r [H1l' H1r']]]. destruct H2 as [H2l [H2r [H2l' H2r']]].
    split.
    + rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".left") w1 w2), H1l. cbn. exact H2l.
    + split.
      * rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".right") w1 w2), H1r. cbn. exact H2r.
      * split; [apply (IHl width (S n) w1 w2 H1l' H2l') | apply (IHr width (fst (lower_expr width (S n) l)) w1 w2 H1r' H2r')].
  - destruct H1 as [H1sl [H1sr [H1l [H1r [H1l' H1r']]]]]. destruct H2 as [H2sl [H2sr [H2l [H2r [H2l' H2r']]]]].
    split.
    + rewrite (wire_lookup_app ((cat_name (S n)) ++ ".in") w1 w2), H1sl. cbn. exact H2sl.
    + split.
      * rewrite (wire_lookup_app ((cat_name (S (S n))) ++ ".in") w1 w2), H1sr. cbn. exact H2sr.
      * split.
        -- rewrite (wire_lookup_app ((cat_name n) ++ ".left") w1 w2), H1l. cbn. exact H2l.
        -- split.
           ++ rewrite (wire_lookup_app ((cat_name n) ++ ".right") w1 w2), H1r. cbn. exact H2r.
           ++ split; [apply (IHl width (S (S (S n))) w1 w2 H1l' H2l') | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) w1 w2 H1r' H2r')].
  - destruct H1 as [H1i H1e]. destruct H2 as [H2i H2e].
    split.
    + rewrite (wire_lookup_app ((cat_name n) ++ ".in") w1 w2), H1i. cbn. exact H2i.
    + apply (IHe width (S n) w1 w2 H1e H2e).
  - destruct H1 as [H1i H1e]. destruct H2 as [H2i H2e].
    split.
    + rewrite (wire_lookup_app ((cat_name n) ++ ".in") w1 w2), H1i. cbn. exact H2i.
    + apply (IHe width (S n) w1 w2 H1e H2e).
  - destruct H1 as [H1i H1e]. destruct H2 as [H2i H2e].
    split.
    + rewrite (wire_lookup_app (("inv" ++ nat_suffix n) ++ ".in") w1 w2), H1i. cbn. exact H2i.
    + apply (IHe width (S n) w1 w2 H1e H2e).
  - exact I.
  - exact I.
Qed.

Lemma action_conns_fresh_app : forall width n gname a w1 w2,
  action_conns_fresh width n gname a w1 -> action_conns_fresh width n gname a w2 -> action_conns_fresh width n gname a (w1 ++ w2).
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname w1 w2 H1 H2; cbn [action_conns_fresh] in *.
  - apply (conns_fresh_app width n e w1 w2 H1 H2).
  - apply (conns_fresh_app width n e w1 w2 H1 H2).
  - destruct H1 as [H11 H12]. destruct H2 as [H21 H22]. split; [apply (IHa1 width n (gname ++ "a") w1 w2 H11 H21) | apply (IHa2 width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") w1 w2 H12 H22)].
  - destruct H1 as [H1c [H1t H1f]]. destruct H2 as [H2c [H2t H2f]]. split; [apply (conns_fresh_app width n c w1 w2 H1c H2c) | split; [apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") w1 w2 H1t H2t) | apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") w1 w2 H1f H2f)]].
  - exact I.
  - exact I.
  - exact I.
Qed.

Lemma action_conns_fresh_lower_conns_at : forall width n gname a e n',
  fst (lower_expr width n e) <= n' ->
  action_conns_fresh width n' gname a (lower_conns_at width n e).
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e' | lhs e' | a1 IHa1 a2 IHa2 | c' tb IHtb fb IHfb | mem addr data | | what]; intros width n gname e n' Hge; cbn [action_conns_fresh].
  - apply (conns_fresh_lower_conns_at width n e n' e' Hge).
  - apply (conns_fresh_lower_conns_at width n e n' e' Hge).
  - split.
    + apply (IHa1 width n (gname ++ "a") e n' Hge).
    + apply (IHa2 width n (gname ++ "b") e (fst (lower_action width n' (gname ++ "a") a1))). transitivity n'; [exact Hge | apply (lower_action_counter_ge width n' (gname ++ "a") a1)].
  - split.
    + apply (conns_fresh_lower_conns_at width n e n' c' Hge).
    + split.
      * apply (IHtb width n (gname ++ "t") e (fst (lower_expr width n' c'))). transitivity n'; [exact Hge | apply (lower_expr_counter_ge width n' c')].
      * apply (IHfb width n (gname ++ "f") e (fst (lower_action width (fst (lower_expr width n' c')) (gname ++ "t") tb))). transitivity n'; [exact Hge | transitivity (fst (lower_expr width n' c')); [apply (lower_expr_counter_ge width n' c') | apply (lower_action_counter_ge width (fst (lower_expr width n' c')) (gname ++ "t") tb)]].
  - exact I.
  - exact I.
  - exact I.
Qed.



Lemma lower_action_wires_dot_left_fresh_ge : forall op m width base gname a,
  fst (lower_action width base gname a) <= m ->
  wire_lookup ((binop_name op ++ nat_suffix m) ++ ".left") (lower_wires2 width base gname a) = None.
Proof.
  intros op m width base gname a. revert op m width base gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros op m width base gname Hge; unfold lower_wires2; cbn [lower_action fst snd].
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). apply (lower_conns_dot_left_fresh_ge op m width base e). cbn [lower_action fst snd] in Hge. rewrite Ee in Hge. cbn [fst snd] in Hge. rewrite Ee; simpl; exact Hge.
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). rewrite <- (lower_rhs_at_Ee width base e n1 cs rhs ccl Ee).
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".left")).
    rewrite (lower_conns_dot_left_fresh_ge op m width base e ltac:(cbn [lower_action fst snd] in Hge; rewrite Ee in Hge; cbn [fst snd] in Hge; rewrite Ee; simpl; exact Hge)). simpl.
    rewrite (String_eqb_neq (lhs ++ ".in") ((binop_name op ++ nat_suffix m) ++ ".left")) by (intro H; apply (dot_left_neq_dot_in (binop_name op ++ nat_suffix m) lhs); symmetry; exact H). reflexivity.
  - destruct (lower_action width base (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd].
    cbn [lower_action fst snd] in Hge. rewrite Ea1, Ea2 in Hge. cbn [fst snd] in Hge.
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".left")).
    specialize (IHa1 op m width base (gname ++ "a") ltac:(rewrite Ea1; simpl; transitivity n2; [pose proof (lower_action_counter_ge width n1 (gname ++ "b") a2) as Hc; rewrite Ea2 in Hc; cbn [fst] in Hc; exact Hc | exact Hge])). unfold lower_wires2 in IHa1. rewrite Ea1 in IHa1. cbn [fst snd] in IHa1. rewrite IHa1. simpl.
    specialize (IHa2 op m width n1 (gname ++ "b") ltac:(rewrite Ea2; simpl; exact Hge)). unfold lower_wires2 in IHa2. rewrite Ea2 in IHa2. cbn [fst snd] in IHa2. rewrite IHa2. reflexivity.
  - destruct (lower_expr width base c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    cbn [lower_action fst snd] in Hge. rewrite Ec, Et, Ef in Hge. cbn [fst snd] in Hge.
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".left")). rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".left")).
    rewrite <- (lower_conns_at_Ee width base c nc gcond crhs ccells Ec). rewrite (lower_conns_dot_left_fresh_ge op m width base c ltac:(transitivity nc; [rewrite Ec; simpl; reflexivity | transitivity nt; [pose proof (lower_action_counter_ge width nc (gname ++ "t") tb) as Hc; rewrite Et in Hc; cbn [fst] in Hc; exact Hc | transitivity nf; [pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hc2; rewrite Ef in Hc2; cbn [fst] in Hc2; exact Hc2 | exact Hge]]])). simpl.
    specialize (IHtb op m width nc (gname ++ "t") ltac:(rewrite Et; simpl; transitivity nf; [pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hc; rewrite Ef in Hc; cbn [fst] in Hc; exact Hc | exact Hge])). unfold lower_wires2 in IHtb. rewrite Et in IHtb. cbn [fst snd] in IHtb. rewrite IHtb. simpl.
    specialize (IHfb op m width nt (gname ++ "f") ltac:(rewrite Ef; simpl; exact Hge)). unfold lower_wires2 in IHfb. rewrite Ef in IHfb. cbn [fst snd] in IHfb. rewrite IHfb. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma lower_action_wires_dot_right_fresh_ge : forall op m width base gname a,
  fst (lower_action width base gname a) <= m ->
  wire_lookup ((binop_name op ++ nat_suffix m) ++ ".right") (lower_wires2 width base gname a) = None.
Proof.
  intros op m width base gname a. revert op m width base gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros op m width base gname Hge; unfold lower_wires2; cbn [lower_action fst snd].
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). apply (lower_conns_dot_right_fresh_ge op m width base e). cbn [lower_action fst snd] in Hge. rewrite Ee in Hge. cbn [fst snd] in Hge. rewrite Ee; simpl; exact Hge.
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). rewrite <- (lower_rhs_at_Ee width base e n1 cs rhs ccl Ee).
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".right")).
    rewrite (lower_conns_dot_right_fresh_ge op m width base e ltac:(cbn [lower_action fst snd] in Hge; rewrite Ee in Hge; cbn [fst snd] in Hge; rewrite Ee; simpl; exact Hge)). simpl.
    rewrite (String_eqb_neq (lhs ++ ".in") ((binop_name op ++ nat_suffix m) ++ ".right")) by (apply (dot_in_neq_dot_right lhs (binop_name op ++ nat_suffix m))). reflexivity.
  - destruct (lower_action width base (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd].
    cbn [lower_action fst snd] in Hge. rewrite Ea1, Ea2 in Hge. cbn [fst snd] in Hge.
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".right")).
    specialize (IHa1 op m width base (gname ++ "a") ltac:(rewrite Ea1; simpl; transitivity n2; [pose proof (lower_action_counter_ge width n1 (gname ++ "b") a2) as Hc; rewrite Ea2 in Hc; cbn [fst] in Hc; exact Hc | exact Hge])). unfold lower_wires2 in IHa1. rewrite Ea1 in IHa1. cbn [fst snd] in IHa1. rewrite IHa1. simpl.
    specialize (IHa2 op m width n1 (gname ++ "b") ltac:(rewrite Ea2; simpl; exact Hge)). unfold lower_wires2 in IHa2. rewrite Ea2 in IHa2. cbn [fst snd] in IHa2. rewrite IHa2. reflexivity.
  - destruct (lower_expr width base c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    cbn [lower_action fst snd] in Hge. rewrite Ec, Et, Ef in Hge. cbn [fst snd] in Hge.
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".right")). rewrite (wire_lookup_app ((binop_name op ++ nat_suffix m) ++ ".right")).
    rewrite <- (lower_conns_at_Ee width base c nc gcond crhs ccells Ec). rewrite (lower_conns_dot_right_fresh_ge op m width base c ltac:(transitivity nc; [rewrite Ec; simpl; reflexivity | transitivity nt; [pose proof (lower_action_counter_ge width nc (gname ++ "t") tb) as Hc; rewrite Et in Hc; cbn [fst] in Hc; exact Hc | transitivity nf; [pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hc2; rewrite Ef in Hc2; cbn [fst] in Hc2; exact Hc2 | exact Hge]]])). simpl.
    specialize (IHtb op m width nc (gname ++ "t") ltac:(rewrite Et; simpl; transitivity nf; [pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hc; rewrite Ef in Hc; cbn [fst] in Hc; exact Hc | exact Hge])). unfold lower_wires2 in IHtb. rewrite Et in IHtb. cbn [fst snd] in IHtb. rewrite IHtb. simpl.
    specialize (IHfb op m width nt (gname ++ "f") ltac:(rewrite Ef; simpl; exact Hge)). unfold lower_wires2 in IHfb. rewrite Ef in IHfb. cbn [fst snd] in IHfb. rewrite IHfb. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma lower_action_wires_inv_in_fresh_ge : forall m width base gname a,
  fst (lower_action width base gname a) <= m ->
  (forall lhs, In lhs (action_names a) -> not_unop_name lhs) ->
  wire_lookup (("inv" ++ nat_suffix m) ++ ".in") (lower_wires2 width base gname a) = None.
Proof.
  intros m width base gname a. revert m width base gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros m width base gname Hge Hnu; unfold lower_wires2; cbn [lower_action fst snd].
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). apply (lower_conns_inv_in_fresh_ge m width base e). cbn [lower_action fst snd] in Hge. rewrite Ee in Hge. cbn [fst snd] in Hge. rewrite Ee; simpl; exact Hge.
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    rewrite <- (lower_conns_at_Ee width base e n1 cs rhs ccl Ee). rewrite <- (lower_rhs_at_Ee width base e n1 cs rhs ccl Ee).
    rewrite (wire_lookup_app (("inv" ++ nat_suffix m) ++ ".in")).
    rewrite (lower_conns_inv_in_fresh_ge m width base e ltac:(cbn [lower_action fst snd] in Hge; rewrite Ee in Hge; cbn [fst snd] in Hge; rewrite Ee; simpl; exact Hge)). simpl.
    setoid_rewrite (String_eqb_neq (lhs ++ ".in") (("inv" ++ nat_suffix m) ++ ".in") ltac:(intro H; apply (Hnu lhs (or_introl eq_refl) m); exact (append_inj_l lhs ("inv" ++ nat_suffix m) ".in" H))). reflexivity.
  - destruct (lower_action width base (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd].
    cbn [lower_action fst snd] in Hge. rewrite Ea1, Ea2 in Hge. cbn [fst snd] in Hge.
    assert (Hnu1 : forall lhs, In lhs (action_names a1) -> not_unop_name lhs) by (intros v H; apply (Hnu v (action_names_seq_l a1 a2 v H))).
    assert (Hnu2 : forall lhs, In lhs (action_names a2) -> not_unop_name lhs) by (intros v H; apply (Hnu v (action_names_seq_r a1 a2 v H))).
    rewrite (wire_lookup_app (("inv" ++ nat_suffix m) ++ ".in")).
    specialize (IHa2 m width n1 (gname ++ "b") ltac:(rewrite Ea2; simpl; exact Hge) Hnu2). unfold lower_wires2 in IHa2. rewrite Ea2 in IHa2. cbn [fst snd] in IHa2. setoid_rewrite IHa2. simpl.
    specialize (IHa1 m width base (gname ++ "a") ltac:(rewrite Ea1; simpl; transitivity n2; [pose proof (lower_action_counter_ge width n1 (gname ++ "b") a2) as Hc; rewrite Ea2 in Hc; cbn [fst] in Hc; exact Hc | exact Hge]) Hnu1). unfold lower_wires2 in IHa1. rewrite Ea1 in IHa1. cbn [fst snd] in IHa1. setoid_rewrite IHa1. reflexivity.
  - destruct (lower_expr width base c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    cbn [lower_action fst snd] in Hge. rewrite Ec, Et, Ef in Hge. cbn [fst snd] in Hge.
    assert (Hnut : forall lhs, In lhs (action_names tb) -> not_unop_name lhs) by (intros v H; apply (Hnu v (action_names_if_t c tb fb v H))).
    assert (Hnuf : forall lhs, In lhs (action_names fb) -> not_unop_name lhs) by (intros v H; apply (Hnu v (action_names_if_f c tb fb v H))).
    rewrite (wire_lookup_app (("inv" ++ nat_suffix m) ++ ".in")). rewrite (wire_lookup_app (("inv" ++ nat_suffix m) ++ ".in")).
    rewrite <- (lower_conns_at_Ee width base c nc gcond crhs ccells Ec). rewrite (lower_conns_inv_in_fresh_ge m width base c ltac:(transitivity nc; [rewrite Ec; simpl; reflexivity | transitivity nt; [pose proof (lower_action_counter_ge width nc (gname ++ "t") tb) as Hc; rewrite Et in Hc; cbn [fst] in Hc; exact Hc | transitivity nf; [pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hc2; rewrite Ef in Hc2; cbn [fst] in Hc2; exact Hc2 | exact Hge]]])). simpl.
    specialize (IHtb m width nc (gname ++ "t") ltac:(rewrite Et; simpl; transitivity nf; [pose proof (lower_action_counter_ge width nt (gname ++ "f") fb) as Hc; rewrite Ef in Hc; cbn [fst] in Hc; exact Hc | exact Hge]) Hnut). unfold lower_wires2 in IHtb. rewrite Et in IHtb. cbn [fst snd] in IHtb. setoid_rewrite IHtb. simpl.
    specialize (IHfb m width nt (gname ++ "f") ltac:(rewrite Ef; simpl; exact Hge) Hnuf). unfold lower_wires2 in IHfb. rewrite Ef in IHfb. cbn [fst snd] in IHfb. setoid_rewrite IHfb. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma conns_fresh_lower_wires_gt : forall width n e gname a2 n0,
  fst (lower_action width n0 gname a2) <= n ->
  (forall v, In v (action_names a2) -> not_unop_name v) ->
  (forall v, In v (action_names a2) -> forall m, v <> cat_name m) ->
  conns_fresh width n e (lower_wires width n0 gname a2).
Proof.
  intros width n e. revert width n.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e0 IHe | mem addr IHaddr | what]; intros width n gname a2 n0 Hge Hnu Hncat; cbn [conns_fresh].
  - exact I. - exact I. - exact I. - exact I.
  - split; [apply (lower_action_wires_dot_left_fresh_ge op n width n0 gname a2 Hge) | split; [apply (lower_action_wires_dot_right_fresh_ge op n width n0 gname a2 Hge) | split; [apply (IHl width (S n) gname a2 n0 ltac:(transitivity n; [exact Hge | lia]) Hnu Hncat) | apply (IHr width (fst (lower_expr width (S n) l)) gname a2 n0 ltac:(transitivity n; [exact Hge | transitivity (S n); [lia | apply (lower_expr_counter_ge width (S n) l)]]) Hnu Hncat)]]].
  - split; [apply (lower_wires2_cat_in_fresh_ge (S n) width n0 gname a2 Hncat ltac:(lia)) | split; [apply (lower_wires2_cat_in_fresh_ge (S (S n)) width n0 gname a2 Hncat ltac:(lia)) | split; [apply (lower_wires2_cat_fresh_left n width n0 gname a2 Hge) | split; [apply (lower_wires2_cat_fresh_right n width n0 gname a2 Hge) | split; [apply (IHl width (S (S (S n))) gname a2 n0 ltac:(transitivity n; [exact Hge | lia]) Hnu Hncat) | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) gname a2 n0 ltac:(transitivity n; [exact Hge | transitivity (S (S (S n))); [lia | apply (lower_expr_counter_ge width (S (S (S n))) l)]]) Hnu Hncat)]]]]].
  - split; [apply (lower_wires2_cat_in_fresh_ge n width n0 gname a2 Hncat Hge) | apply (IHe width (S n) gname a2 n0 ltac:(transitivity n; [exact Hge | lia]) Hnu Hncat)].
  - split; [apply (lower_wires2_cat_in_fresh_ge n width n0 gname a2 Hncat Hge) | apply (IHe width (S n) gname a2 n0 ltac:(transitivity n; [exact Hge | lia]) Hnu Hncat)].
  - split; [apply (lower_action_wires_inv_in_fresh_ge n width n0 gname a2 Hge Hnu) | apply (IHe width (S n) gname a2 n0 ltac:(transitivity n; [exact Hge | lia]) Hnu Hncat)].
  - exact I.
  - exact I.
Qed.

Lemma action_conns_fresh_lower_wires_gt : forall width n gname a1 a2 n0,
  fst (lower_action width n0 gname a2) <= n ->
  (forall v, In v (action_names a2) -> not_unop_name v) ->
  (forall v, In v (action_names a2) -> forall m, v <> cat_name m) ->
  action_conns_fresh width n gname a1 (lower_wires width n0 gname a2).
Proof.
  intros width n gname a1. revert width n gname.
  induction a1 as [reg e | lhs e | x IHa1 y IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname a2 n0 Hge Hnu Hncat; cbn [action_conns_fresh].
  - apply (conns_fresh_lower_wires_gt width n e gname a2 n0 Hge Hnu Hncat).
  - apply (conns_fresh_lower_wires_gt width n e gname a2 n0 Hge Hnu Hncat).
  - split; [rewrite <- (lower_wires_gname_irr width n0 (gname ++ "a") gname a2); apply (IHa1 width n (gname ++ "a") a2 n0 ltac:(rewrite <- (lower_action_fst_gname_irr width n0 gname (gname ++ "a") a2); exact Hge) Hnu Hncat) | rewrite <- (lower_wires_gname_irr width n0 (gname ++ "b") gname a2); apply (IHa2 width (fst (lower_action width n (gname ++ "a") x)) (gname ++ "b") a2 n0 ltac:(rewrite <- (lower_action_fst_gname_irr width n0 gname (gname ++ "b") a2); transitivity n; [exact Hge | apply (lower_action_counter_ge width n (gname ++ "a") x)]) Hnu Hncat)].
  - split; [apply (conns_fresh_lower_wires_gt width n c gname a2 n0 Hge Hnu Hncat) | split; [rewrite <- (lower_wires_gname_irr width n0 (gname ++ "t") gname a2); apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") a2 n0 ltac:(rewrite <- (lower_action_fst_gname_irr width n0 gname (gname ++ "t") a2); transitivity n; [exact Hge | apply (lower_expr_counter_ge width n c)]) Hnu Hncat) | rewrite <- (lower_wires_gname_irr width n0 (gname ++ "f") gname a2); apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") a2 n0 ltac:(rewrite <- (lower_action_fst_gname_irr width n0 gname (gname ++ "f") a2); transitivity n; [exact Hge | transitivity (fst (lower_expr width n c)); [apply (lower_expr_counter_ge width n c) | apply (lower_action_counter_ge width (fst (lower_expr width n c)) (gname ++ "t") tb)]]) Hnu Hncat)]].
  - exact I.
  - exact I.
  - exact I.
Qed.

Lemma action_conns_ok_lower : forall width n gname a,
  (forall v, In v (action_names a) -> not_unop_name v) ->
  (forall v, In v (action_names a) -> forall m, v <> cat_name m) ->
  action_conns_ok width a n gname (lower_wires width n gname a).
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname Hnu Hncat; unfold lower_wires; cbn [action_conns_ok lower_action fst snd].
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. rewrite <- (lower_conns_at_Ee width n e n1 cs rhs ccl Ee). apply (conns_ok_lower width n e).
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. rewrite <- (lower_conns_at_Ee width n e n1 cs rhs ccl Ee). apply (conns_ok_app_right width n e (lower_conns_at width n e) (cons (calyx_Conn (lhs ++ ".in") rhs) nil) (conns_ok_lower width n e)).
  - destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd].
    assert (Hnu1 : forall v, In v (action_names a1) -> not_unop_name v) by (intros v H; apply (Hnu v (action_names_seq_l a1 a2 v H))).
    assert (Hnu2 : forall v, In v (action_names a2) -> not_unop_name v) by (intros v H; apply (Hnu v (action_names_seq_r a1 a2 v H))).
    assert (Hncat1 : forall v, In v (action_names a1) -> forall m, v <> cat_name m) by (intros v H; apply (Hncat v (action_names_seq_l a1 a2 v H))).
    assert (Hncat2 : forall v, In v (action_names a2) -> forall m, v <> cat_name m) by (intros v H; apply (Hncat v (action_names_seq_r a1 a2 v H))).
    assert (Hw1a : w1 = lower_wires width n (gname ++ "a") a1) by (unfold lower_wires; rewrite Ea1; cbn [fst snd]; reflexivity).
    assert (Hw2b : w2 = lower_wires width n1 (gname ++ "b") a2) by (unfold lower_wires; rewrite Ea2; cbn [fst snd]; reflexivity).
    assert (Hfresh1 : action_conns_fresh width n (gname ++ "a") a1 w2).
    { rewrite Hw2b. rewrite (lower_wires_gname_irr width n1 (gname ++ "b") (gname ++ "a") a2). apply (action_conns_fresh_lower_wires width n (gname ++ "a") a1 a2 n1 ltac:(rewrite Ea1; simpl; reflexivity) Hnu2 Hncat2). }
    assert (HIa1 : action_conns_ok width a1 n (gname ++ "a") w1).
    { rewrite Hw1a. apply (IHa1 width n (gname ++ "a") Hnu1 Hncat1). }
    assert (HIa2 : action_conns_ok width a2 n1 (gname ++ "b") w2).
    { rewrite Hw2b. apply (IHa2 width n1 (gname ++ "b") Hnu2 Hncat2). }
    split.
    + apply (action_conns_ok_app_left width n (gname ++ "a") a1 w2 w1 Hfresh1 HIa1).
    + apply (action_conns_ok_app_right width n1 (gname ++ "b") a2 w2 w1 HIa2).
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    assert (Hnut : forall v, In v (action_names tb) -> not_unop_name v) by (intros v H; apply (Hnu v (action_names_if_t c tb fb v H))).
    assert (Hnuf : forall v, In v (action_names fb) -> not_unop_name v) by (intros v H; apply (Hnu v (action_names_if_f c tb fb v H))).
    assert (Hncat_t : forall v, In v (action_names tb) -> forall m, v <> cat_name m) by (intros v H; apply (Hncat v (action_names_if_t c tb fb v H))).
    assert (Hncat_f : forall v, In v (action_names fb) -> forall m, v <> cat_name m) by (intros v H; apply (Hncat v (action_names_if_f c tb fb v H))).
    assert (Hw1t : w1 = lower_wires width nc (gname ++ "t") tb) by (unfold lower_wires; rewrite Et; cbn [fst snd]; reflexivity).
    assert (Hw2f : w2 = lower_wires width nt (gname ++ "f") fb) by (unfold lower_wires; rewrite Ef; cbn [fst snd]; reflexivity).
    assert (HItb : action_conns_ok width tb nc (gname ++ "t") w1).
    { rewrite Hw1t. apply (IHtb width nc (gname ++ "t") Hnut Hncat_t). }
    assert (HIfb : action_conns_ok width fb nt (gname ++ "f") w2).
    { rewrite Hw2f. apply (IHfb width nt (gname ++ "f") Hnuf Hncat_f). }
    split.
    + rewrite <- (lower_conns_at_Ee width n c nc gcond crhs ccells Ec). apply (conns_ok_app_right width n c (lower_conns_at width n c) (w1 ++ w2) (conns_ok_lower width n c)).
    + split.
      * apply (action_conns_ok_app_left width nc (gname ++ "t") tb gcond (w1 ++ w2)).
        { rewrite <- (lower_conns_at_Ee width n c nc gcond crhs ccells Ec). apply (action_conns_fresh_lower_conns_at width n (gname ++ "t") tb c nc ltac:(rewrite Ec; simpl; reflexivity)). }
        { apply (action_conns_ok_app_right width nc (gname ++ "t") tb w1 w2 HItb). }
      * rewrite Et. simpl. rewrite (app_assoc gcond w1 w2). apply (action_conns_ok_app_left width nt (gname ++ "f") fb (gcond ++ w1) w2).
        { apply (action_conns_fresh_app width nt (gname ++ "f") fb gcond w1).
          - rewrite <- (lower_conns_at_Ee width n c nc gcond crhs ccells Ec). apply (action_conns_fresh_lower_conns_at width n (gname ++ "f") fb c nt ltac:(transitivity nc; [rewrite Ec; simpl; reflexivity | pose proof (lower_action_counter_ge width nc (gname ++ "t") tb) as Hc; rewrite Et in Hc; simpl in Hc; exact Hc])).
          - rewrite Hw1t. rewrite (lower_wires_gname_irr width nc (gname ++ "t") (gname ++ "f") tb). apply (action_conns_fresh_lower_wires_gt width nt (gname ++ "f") fb tb nc ltac:(rewrite <- (lower_action_fst_gname_irr width nc (gname ++ "t") (gname ++ "f") tb); rewrite Et; simpl; reflexivity) Hnut Hncat_t). }
        { apply HIfb. }
  - exact I.
  - exact I.
  - exact I.
Qed.







Fixpoint expr_depth (e : k_expr) : nat :=
  match e with
  | KBinop _ l r => S (max (expr_depth l) (expr_depth r))
  | KCat _ l r => S (S (max (expr_depth l) (expr_depth r)))
  | KPad _ e => S (expr_depth e)
  | KSext _ e => S (expr_depth e)
  | KUnop _ e => S (expr_depth e)
  | _ => 0
  end.

Lemma closed_port_binop_suff : forall op f width regs cells wires c,
  binop_supported op ->
  cell_prim c cells = Some (binop_prim op) ->
  closed_port f width regs cells wires (c ++ ".left") ->
  closed_port f width regs cells wires (c ++ ".right") ->
  closed_port (S f) width regs cells wires (c ++ ".out").
Proof.
  intros op f width regs cells wires c Hb H Hl Hr.
  destruct Hb as [E | [E | [E | [E | [E | [E | [E | [E | [E | [E | [E | [E | [E | [E | [E | [E | [E | E]]]]]]]]]]]]]]]]]; subst op.
  all: unfold closed_port; rewrite is_input_port_out; simpl; rewrite (strip_out_app c); fold closed_port; rewrite H; simpl; split; assumption.
Qed.

Lemma closed_port_cat_suff : forall f width regs cells wires c,
  cell_prim c cells = Some "std_cat" ->
  closed_port f width regs cells wires (c ++ ".left") ->
  closed_port f width regs cells wires (c ++ ".right") ->
  closed_port (S f) width regs cells wires (c ++ ".out").
Proof.
  intros f width regs cells wires c H Hl Hr.
  unfold closed_port; rewrite is_input_port_out; simpl; rewrite (strip_out_app c); fold closed_port; rewrite H; simpl; split; assumption.
Qed.

Lemma closed_port_unop_suff : forall f width regs cells wires c,
  cell_prim c cells = Some "std_not" ->
  (match wire_lookup (c ++ ".in") wires with Some r => closed_rhs f width regs cells wires r | None => False end) ->
  closed_port (S f) width regs cells wires (c ++ ".out").
Proof.
  intros. unfold closed_port. rewrite is_input_port_out. cbn iota. rewrite (strip_out_app c). fold closed_port. rewrite H. simpl. exact H0.
Qed.

Lemma closed_port_pad_suff : forall f width regs cells wires c,
  cell_prim c cells = Some "std_pad" ->
  (match wire_lookup (c ++ ".in") wires with Some r => closed_rhs f width regs cells wires r | None => False end) ->
  closed_port (S f) width regs cells wires (c ++ ".out").
Proof.
  intros. unfold closed_port. rewrite is_input_port_out. cbn iota. rewrite (strip_out_app c). fold closed_port. rewrite H. simpl. exact H0.
Qed.

Lemma closed_port_sext_suff : forall f width regs cells wires c,
  cell_prim c cells = Some "std_signext" ->
  (match wire_lookup (c ++ ".in") wires with Some r => closed_rhs f width regs cells wires r | None => False end) ->
  closed_port (S f) width regs cells wires (c ++ ".out").
Proof.
  intros. unfold closed_port. rewrite is_input_port_out. cbn iota. rewrite (strip_out_app c). fold closed_port. rewrite H. simpl. exact H0.
Qed.

Lemma lower_expr_closed : forall width n e regs cells wires,
  (forall op, In op (expr_binops e) -> binop_supported op) ->
  (forall op, In op (expr_unops e) -> unop_supported op) ->
  cells_dot_free cells = true ->
  cells_ok width e n cells ->
  conns_ok width e n wires ->
  (forall v, In v (expr_vars e) -> forall f, f >= 2 -> closed_port f width regs cells wires (v ++ ".out")) ->
  (forall r, In r (expr_regs e) -> forall f, f >= 2 -> closed_port f width regs cells wires (r ++ ".out")) ->
  (forall i, In i (expr_inputs e) -> is_input_port i = true) ->
  closed_rhs (4 * expr_depth e + 3) width regs cells wires (lower_rhs_at width n e).
Proof.
  intros width n e. revert width n.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e0 IHe | mem addr IHaddr | what]; intros width n regs cells wires Hb Hus Hdot Hcells Hconns Hclvar Hregvar Hinput.
  - unfold lower_rhs_at. cbn [lower_expr fst snd]. simpl. exact I.
  - unfold lower_rhs_at. cbn [lower_expr fst snd]. simpl. apply (Hclvar v (or_introl eq_refl) 2 ltac:(lia)).
  - unfold lower_rhs_at. cbn [lower_expr fst snd]. simpl. apply (Hregvar r (or_introl eq_refl) 2 ltac:(lia)).
  - unfold lower_rhs_at. cbn [lower_expr fst snd]. simpl. cbn [closed_port]. rewrite (Hinput i (or_introl eq_refl)). exact I.
  - unfold lower_rhs_at. cbn [lower_expr fst snd expr_depth]. lazy zeta.
    remember (lower_expr width (S n) l) as LE eqn:El.
    destruct LE as [n1 [[cl rl] ccl]].
    remember (lower_expr width n1 r) as RE eqn:Er.
    destruct RE as [n2 [[cr rr] ccr]].
    cbn [fst snd].
    cbn [cells_ok conns_ok] in Hcells, Hconns.
    destruct Hcells as [Hcell [Hcells_l Hcells_r]]. destruct Hconns as [Hwl [Hwr [Hconn_l Hconn_r]]].
    rewrite <- El in Hwr. rewrite <- El in Hcells_r. rewrite <- El in Hconn_r. cbn [fst] in *.
    replace (4 * S (max (expr_depth l) (expr_depth r)) + 3) with (S (4 * S (max (expr_depth l) (expr_depth r)) + 2)) by lia.
    replace (4 * S (max (expr_depth l) (expr_depth r)) + 2) with (S (4 * S (max (expr_depth l) (expr_depth r)) + 1)) by lia.
    unfold closed_rhs. cbn [fst snd].
    refine (closed_port_binop_suff op (4 * S (max (expr_depth l) (expr_depth r)) + 1) width regs cells wires (binop_name op ++ nat_suffix n) _ _ _ _).
    { apply (Hb op (in_expr_binops_self op l r)). }
    { exact Hcell. }
    { replace (4 * S (max (expr_depth l) (expr_depth r)) + 1) with (S (4 * S (max (expr_depth l) (expr_depth r)))) by lia. unfold closed_port. rewrite is_input_port_left. cbn iota. rewrite (strip_out_left (binop_name op ++ nat_suffix n)). fold closed_port.
      rewrite (cell_prim_dot_neq (binop_name op ++ nat_suffix n) cells Hdot). fold closed_port. simpl.
      rewrite Hwl. simpl.
      refine (closed_rhs_mono (4 * expr_depth l + 3) (4 * S (max (expr_depth l) (expr_depth r))) width regs cells wires (lower_rhs_at width (S n) l) _ _); [lia |].
      apply (IHl width (S n) regs cells wires
        (fun op0 H => Hb op0 (in_expr_binops_l op op0 l r H))
        (fun op0 H => Hus op0 (in_expr_unops_l op op0 l r H))
        Hdot Hcells_l Hconn_l
        (fun v H => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl H)))
        (fun r0 H => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl H))) (fun i Hi => Hinput i (expr_inputs_binop_l op l r i Hi))). }
    { replace (4 * S (max (expr_depth l) (expr_depth r)) + 1) with (S (4 * S (max (expr_depth l) (expr_depth r)))) by lia. unfold closed_port. rewrite is_input_port_right. cbn iota. rewrite (strip_out_right (binop_name op ++ nat_suffix n)). fold closed_port.
      rewrite (cell_prim_dot_any ((binop_name op ++ nat_suffix n) ++ ".r") cells (dot_free_dot_r (binop_name op ++ nat_suffix n)) Hdot). fold closed_port. simpl.
      rewrite Hwr. simpl.
      refine (closed_rhs_mono (4 * expr_depth r + 3) (4 * S (max (expr_depth l) (expr_depth r))) width regs cells wires (lower_rhs_at width n1 r) _ _); [lia |].
      apply (IHr width n1 regs cells wires
        (fun op0 H => Hb op0 (in_expr_binops_r op op0 l r H))
        (fun op0 H => Hus op0 (in_expr_unops_r op op0 l r H))
        Hdot Hcells_r Hconn_r
        (fun v H => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror H)))
        (fun r0 H => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror H))) (fun i Hi => Hinput i (expr_inputs_binop_r op l r i Hi))). }
  - unfold lower_rhs_at. cbn [lower_expr fst snd expr_depth]. lazy zeta.
    remember (lower_expr width (S (S (S n))) l) as LE eqn:El.
    destruct LE as [n1 [[cl rl] ccl]].
    remember (lower_expr width n1 r) as RE eqn:Er.
    destruct RE as [n2 [[cr rr] ccr]].
    cbn [fst snd].
    cbn [cells_ok conns_ok] in Hcells, Hconns.
    destruct Hcells as [Hcell [Hcw [Hcp1 [Hcw1 [Hcp2 [Hcw2 [Hcells_l Hcells_r]]]]]]].
    destruct Hconns as [Hcsl [Hcsr [Hwl [Hwr [Hconn_l Hconn_r]]]]].
    rewrite <- El in Hcsr. rewrite <- El in Hcells_r. rewrite <- El in Hconn_r. cbn [fst] in *.
    replace (4 * S (S (max (expr_depth l) (expr_depth r))) + 3) with (S (4 * S (S (max (expr_depth l) (expr_depth r))) + 2)) by lia.
    replace (4 * S (S (max (expr_depth l) (expr_depth r))) + 2) with (S (4 * S (S (max (expr_depth l) (expr_depth r))) + 1)) by lia.
    unfold closed_rhs. cbn [fst snd].
    refine (closed_port_cat_suff (4 * S (S (max (expr_depth l) (expr_depth r))) + 1) width regs cells wires (cat_name n) _ _ _).
    { exact Hcell. }
    { replace (4 * S (S (max (expr_depth l) (expr_depth r))) + 1) with (S (4 * S (S (max (expr_depth l) (expr_depth r))))) by lia.
      unfold closed_port. rewrite is_input_port_left. cbn iota. rewrite (strip_out_left (cat_name n)). fold closed_port.
      rewrite (cell_prim_dot_neq (cat_name n) cells Hdot). fold closed_port. cbn [wire_lookup].
      rewrite Hwl. cbn [wire_lookup].
      replace (4 * S (S (max (expr_depth l) (expr_depth r)))) with (S (4 * S (S (max (expr_depth l) (expr_depth r))) - 1)) by lia.
      unfold closed_rhs. cbn [fst snd].
      replace (4 * S (S (max (expr_depth l) (expr_depth r))) - 1) with (S (4 * S (S (max (expr_depth l) (expr_depth r))) - 2)) by lia.
      unfold closed_port. rewrite is_input_port_out. cbn iota. rewrite (strip_out_app (cat_name (S n))). fold closed_port.
      rewrite Hcp1. cbn [wire_lookup]. rewrite Hcsl. cbn [wire_lookup].
      refine (closed_rhs_mono (4 * expr_depth l + 3) (4 * S (S (max (expr_depth l) (expr_depth r))) - 2) width regs cells wires (lower_rhs_at width (S (S (S n))) l) _ _); [lia |].
      apply (IHl width (S (S (S n))) regs cells wires
        (fun op0 H => Hb op0 (in_expr_binops_cat_l sz2 op0 l r H))
        (fun op0 H => Hus op0 (in_expr_unops_cat_l sz2 op0 l r H))
        Hdot Hcells_l Hconn_l
        (fun v H => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_introl H)))
        (fun r0 H => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_introl H))) (fun i Hi => Hinput i (expr_inputs_cat_l sz2 l r i Hi))). }
    { replace (4 * S (S (max (expr_depth l) (expr_depth r))) + 1) with (S (4 * S (S (max (expr_depth l) (expr_depth r))))) by lia.
      unfold closed_port. rewrite is_input_port_right. cbn iota. rewrite (strip_out_right (cat_name n)). fold closed_port.
      rewrite (cell_prim_dot_any ((cat_name n) ++ ".r") cells (dot_free_dot_r (cat_name n)) Hdot). fold closed_port. cbn [wire_lookup].
      rewrite Hwr. cbn [wire_lookup].
      replace (4 * S (S (max (expr_depth l) (expr_depth r)))) with (S (4 * S (S (max (expr_depth l) (expr_depth r))) - 1)) by lia.
      unfold closed_rhs. cbn [fst snd].
      replace (4 * S (S (max (expr_depth l) (expr_depth r))) - 1) with (S (4 * S (S (max (expr_depth l) (expr_depth r))) - 2)) by lia.
      unfold closed_port. rewrite is_input_port_out. cbn iota. rewrite (strip_out_app (cat_name (S (S n)))). fold closed_port.
      rewrite Hcp2. cbn [wire_lookup]. rewrite Hcsr. cbn [wire_lookup].
      refine (closed_rhs_mono (4 * expr_depth r + 3) (4 * S (S (max (expr_depth l) (expr_depth r))) - 2) width regs cells wires (lower_rhs_at width n1 r) _ _); [lia |].
      apply (IHr width n1 regs cells wires
        (fun op0 H => Hb op0 (in_expr_binops_cat_r sz2 op0 l r H))
        (fun op0 H => Hus op0 (in_expr_unops_cat_r sz2 op0 l r H))
        Hdot Hcells_r Hconn_r
        (fun v H => Hclvar v (in_or_app (expr_vars l) (expr_vars r) v (or_intror H)))
        (fun r0 H => Hregvar r0 (in_or_app (expr_regs l) (expr_regs r) r0 (or_intror H))) (fun i Hi => Hinput i (expr_inputs_cat_r sz2 l r i Hi))). }
  - unfold lower_rhs_at. cbn [lower_expr fst snd expr_depth]. lazy zeta.
    remember (lower_expr width (S n) e) as LE eqn:Ee.
    destruct LE as [n1 [[cs rhs] ccs]].
    cbn [fst snd].
    cbn [cells_ok conns_ok] in Hcells, Hconns.
    destruct Hcells as [Hcell [Hcw Hcells_e]]. destruct Hconns as [Hw Hconn_e].
    replace (4 * S (expr_depth e) + 3) with (S (4 * S (expr_depth e) + 2)) by lia.
    replace (4 * S (expr_depth e) + 2) with (S (4 * S (expr_depth e) + 1)) by lia.
    unfold closed_rhs. cbn [fst snd].
    refine (closed_port_pad_suff (4 * S (expr_depth e) + 1) width regs cells wires (cat_name n) _ _).
    { exact Hcell. }
    { rewrite Hw. simpl.
      refine (closed_rhs_mono (4 * expr_depth e + 3) (4 * S (expr_depth e) + 1) width regs cells wires (lower_rhs_at width (S n) e) _ _); [lia |].
      apply (IHe width (S n) regs cells wires
        (fun op0 H => Hb op0 (in_expr_binops_pad sz op0 e H))
        (fun op0 H => Hus op0 (in_expr_unops_pad sz op0 e H))
        Hdot Hcells_e Hconn_e
        (fun v H => Hclvar v H)
        (fun r0 H => Hregvar r0 H) (fun i Hi => Hinput i (expr_inputs_pad sz e i Hi))). }
  - unfold lower_rhs_at. cbn [lower_expr fst snd expr_depth]. lazy zeta.
    remember (lower_expr width (S n) e) as LE eqn:Ee.
    destruct LE as [n1 [[cs rhs] ccs]].
    cbn [fst snd].
    cbn [cells_ok conns_ok] in Hcells, Hconns.
    destruct Hcells as [Hcell [Hcw Hcells_e]]. destruct Hconns as [Hw Hconn_e].
    replace (4 * S (expr_depth e) + 3) with (S (4 * S (expr_depth e) + 2)) by lia.
    replace (4 * S (expr_depth e) + 2) with (S (4 * S (expr_depth e) + 1)) by lia.
    unfold closed_rhs. cbn [fst snd].
    refine (closed_port_sext_suff (4 * S (expr_depth e) + 1) width regs cells wires (cat_name n) _ _).
    { exact Hcell. }
    { rewrite Hw. simpl.
      refine (closed_rhs_mono (4 * expr_depth e + 3) (4 * S (expr_depth e) + 1) width regs cells wires (lower_rhs_at width (S n) e) _ _); [lia |].
      apply (IHe width (S n) regs cells wires
        (fun op0 H => Hb op0 (in_expr_binops_sext sz op0 e H))
        (fun op0 H => Hus op0 (in_expr_unops_sext sz op0 e H))
        Hdot Hcells_e Hconn_e
        (fun v H => Hclvar v H)
        (fun r0 H => Hregvar r0 H) (fun i Hi => Hinput i (expr_inputs_sext sz e i Hi))). }
  - unfold lower_rhs_at. cbn [lower_expr fst snd expr_depth]. lazy zeta.
    remember (lower_expr width (S n) e0) as LE eqn:Ee.
    destruct LE as [n1 [[cs rhs] ccs]].
    cbn [fst snd].
    cbn [cells_ok conns_ok] in Hcells, Hconns.
    destruct Hcells as [Hcell Hcells_e]. destruct Hconns as [Hw Hconn_e].
    replace (4 * S (expr_depth e0) + 3) with (S (4 * S (expr_depth e0) + 2)) by lia.
    replace (4 * S (expr_depth e0) + 2) with (S (4 * S (expr_depth e0) + 1)) by lia.
    unfold closed_rhs. cbn [fst snd].
    refine (closed_port_unop_suff (4 * S (expr_depth e0) + 1) width regs cells wires ("inv" ++ nat_suffix n) _ _).
    { exact Hcell. }
    { rewrite Hw. simpl.
      refine (closed_rhs_mono (4 * expr_depth e0 + 3) (4 * S (expr_depth e0) + 1) width regs cells wires (lower_rhs_at width (S n) e0) _ _); [lia |].
      apply (IHe width (S n) regs cells wires
        (fun op0 H => Hb op0 (in_expr_binops_unop op op0 e0 H))
        (fun op0 H => Hus op0 (in_expr_unops_unop op op0 e0 H))
        Hdot Hcells_e Hconn_e
        (fun v H => Hclvar v H)
        (fun r0 H => Hregvar r0 H) (fun i Hi => Hinput i (expr_inputs_unop op e0 i Hi))). }
  - unfold lower_rhs_at. cbn [lower_expr fst snd]. simpl. exact I.
  - unfold lower_rhs_at. cbn [lower_expr fst snd]. simpl. exact I.
Qed.


Lemma conns_ok_strip_left : forall width n e w1 w2,
  conns_ok width e n (w1 ++ w2) -> conns_fresh width n e w1 -> conns_ok width e n w2.
Proof.
  intros width n e. revert width n.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e IHe | mem addr IHaddr | what]; intros width n w1 w2 H Hf; cbn [conns_ok conns_fresh] in *.
  - exact H. - exact H. - exact H. - exact H.
  - destruct H as [Hl [Hr [Hcl Hcr]]]. destruct Hf as [Hfl [Hfr [Hfl' Hfr']]].
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".left") w1 w2) in Hl. rewrite Hfl in Hl. cbn in Hl.
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".right") w1 w2) in Hr. rewrite Hfr in Hr. cbn in Hr.
    split; [exact Hl | split; [exact Hr | split; [apply (IHl width (S n) w1 w2 Hcl Hfl') | apply (IHr width (fst (lower_expr width (S n) l)) w1 w2 Hcr Hfr')]]].
  - destruct H as [Hsl [Hsr [Hl [Hr [Hcl Hcr]]]]]. destruct Hf as [Hfsl [Hfsr [Hfl [Hfr [Hfl' Hfr']]]]].
    rewrite (wire_lookup_app ((cat_name (S n)) ++ ".in") w1 w2) in Hsl. rewrite Hfsl in Hsl. cbn in Hsl.
    rewrite (wire_lookup_app ((cat_name (S (S n))) ++ ".in") w1 w2) in Hsr. rewrite Hfsr in Hsr. cbn in Hsr.
    rewrite (wire_lookup_app ((cat_name n) ++ ".left") w1 w2) in Hl. rewrite Hfl in Hl. cbn in Hl.
    rewrite (wire_lookup_app ((cat_name n) ++ ".right") w1 w2) in Hr. rewrite Hfr in Hr. cbn in Hr.
    split; [exact Hsl | split; [exact Hsr | split; [exact Hl | split; [exact Hr | split; [apply (IHl width (S (S (S n))) w1 w2 Hcl Hfl') | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) w1 w2 Hcr Hfr')]]]]].
  - destruct H as [Hi He]. destruct Hf as [Hfi Hfe].
    setoid_rewrite (wire_lookup_app ((cat_name n) ++ ".in") w1 w2) in Hi. rewrite Hfi in Hi. cbn in Hi.
    split; [exact Hi | apply (IHe width (S n) w1 w2 He Hfe)].
  - destruct H as [Hi He]. destruct Hf as [Hfi Hfe].
    setoid_rewrite (wire_lookup_app ((cat_name n) ++ ".in") w1 w2) in Hi. rewrite Hfi in Hi. cbn in Hi.
    split; [exact Hi | apply (IHe width (S n) w1 w2 He Hfe)].
  - destruct H as [Hi He]. destruct Hf as [Hfi Hfe].
    setoid_rewrite (wire_lookup_app (("inv" ++ nat_suffix n) ++ ".in") w1 w2) in Hi. rewrite Hfi in Hi. cbn in Hi.
    split; [exact Hi | apply (IHe width (S n) w1 w2 He Hfe)].
  - exact H.
  - exact H.
Qed.

Lemma action_conns_ok_strip_left : forall width n gname a w1 w2,
  action_conns_ok width a n gname (w1 ++ w2) ->
  action_conns_fresh width n gname a w1 ->
  action_conns_ok width a n gname w2.
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname w1 w2 H Hf; cbn [action_conns_ok action_conns_fresh] in *.
  - apply (conns_ok_strip_left width n e w1 w2 H Hf).
  - apply (conns_ok_strip_left width n e w1 w2 H Hf).
  - destruct H as [H1 H2]. destruct Hf as [Hf1 Hf2]. split; [apply (IHa1 width n (gname ++ "a") w1 w2 H1 Hf1) | apply (IHa2 width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") w1 w2 H2 Hf2)].
  - destruct H as [Hc [Ht Hfb]]. destruct Hf as [Hfc [Hft Hff]]. split; [apply (conns_ok_strip_left width n c w1 w2 Hc Hfc) | split; [apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") w1 w2 Ht Hft) | apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") w1 w2 Hfb Hff)]].
  - exact H.
  - exact H.
  - exact H.
Qed.

Lemma conns_ok_strip_right : forall width n e w1 w2,
  conns_ok width e n (w1 ++ w2) -> conns_fresh width n e w2 -> conns_ok width e n w1.
Proof.
  intros width n e. revert width n.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e IHe | mem addr IHaddr | what]; intros width n w1 w2 H Hf; cbn [conns_ok conns_fresh] in *.
  - exact H. - exact H. - exact H. - exact H.
  - destruct H as [Hl [Hr [Hcl Hcr]]]. destruct Hf as [Hfl [Hfr [Hfl' Hfr']]].
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".left") w1 w2) in Hl.
    rewrite Hfl in Hl.
    rewrite (wire_lookup_app ((binop_name op ++ nat_suffix n) ++ ".right") w1 w2) in Hr.
    rewrite Hfr in Hr.
    destruct (wire_lookup ((binop_name op ++ nat_suffix n) ++ ".left") w1) as [x|] eqn:Ex; cbn in Hl.
    + destruct (wire_lookup ((binop_name op ++ nat_suffix n) ++ ".right") w1) as [y|] eqn:Ey; cbn in Hr.
      * injection Hl as Hl'. injection Hr as Hr'. rewrite <- Hl'. rewrite <- Hr'.
        split; [reflexivity | split; [reflexivity | split; [apply (IHl width (S n) w1 w2 Hcl Hfl') | apply (IHr width (fst (lower_expr width (S n) l)) w1 w2 Hcr Hfr')]]].
      * exfalso; congruence.
    + exfalso; congruence.
  - destruct H as [Hsl [Hsr [Hl [Hr [Hcl Hcr]]]]]. destruct Hf as [Hfsl [Hfsr [Hfl [Hfr [Hfl' Hfr']]]]].
    rewrite (wire_lookup_app ((cat_name (S n)) ++ ".in") w1 w2) in Hsl.
    rewrite Hfsl in Hsl.
    rewrite (wire_lookup_app ((cat_name (S (S n))) ++ ".in") w1 w2) in Hsr.
    rewrite Hfsr in Hsr.
    rewrite (wire_lookup_app ((cat_name n) ++ ".left") w1 w2) in Hl.
    rewrite Hfl in Hl.
    rewrite (wire_lookup_app ((cat_name n) ++ ".right") w1 w2) in Hr.
    rewrite Hfr in Hr.
    destruct (wire_lookup ((cat_name (S n)) ++ ".in") w1) as [x1|] eqn:E1; cbn in Hsl.
    + destruct (wire_lookup ((cat_name (S (S n))) ++ ".in") w1) as [x2|] eqn:E2; cbn in Hsr.
      * destruct (wire_lookup ((cat_name n) ++ ".left") w1) as [x3|] eqn:E3; cbn in Hl.
        -- destruct (wire_lookup ((cat_name n) ++ ".right") w1) as [x4|] eqn:E4; cbn in Hr.
           ++ injection Hsl as Hsl'. injection Hsr as Hsr'. injection Hl as Hl'. injection Hr as Hr'.
              split.
              { rewrite Hsl'. reflexivity. }
              split.
              { rewrite Hsr'. reflexivity. }
              split.
              { rewrite Hl'. reflexivity. }
              split.
              { rewrite Hr'. reflexivity. }
              split; [apply (IHl width (S (S (S n))) w1 w2 Hcl Hfl') | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) w1 w2 Hcr Hfr')].
           ++ exfalso; congruence.
        -- exfalso; congruence.
      * exfalso; congruence.
    + exfalso; congruence.
  - destruct H as [Hi He]. destruct Hf as [Hfi Hfe].
    setoid_rewrite (wire_lookup_app ((cat_name n) ++ ".in") w1 w2) in Hi.
    rewrite Hfi in Hi.
    destruct (wire_lookup ((cat_name n) ++ ".in") w1) as [x|] eqn:Ex; cbn in Hi.
    + injection Hi as Hi'. rewrite <- Hi'. split; [reflexivity | apply (IHe width (S n) w1 w2 He Hfe)].
    + exfalso; congruence.
  - destruct H as [Hi He]. destruct Hf as [Hfi Hfe].
    setoid_rewrite (wire_lookup_app ((cat_name n) ++ ".in") w1 w2) in Hi.
    rewrite Hfi in Hi.
    destruct (wire_lookup ((cat_name n) ++ ".in") w1) as [x|] eqn:Ex; cbn in Hi.
    + injection Hi as Hi'. rewrite <- Hi'. split; [reflexivity | apply (IHe width (S n) w1 w2 He Hfe)].
    + exfalso; congruence.
  - destruct H as [Hi He]. destruct Hf as [Hfi Hfe].
    setoid_rewrite (wire_lookup_app (("inv" ++ nat_suffix n) ++ ".in") w1 w2) in Hi.
    rewrite Hfi in Hi.
    destruct (wire_lookup (("inv" ++ nat_suffix n) ++ ".in") w1) as [x|] eqn:Ex; cbn in Hi.
    + injection Hi as Hi'. rewrite <- Hi'. split; [reflexivity | apply (IHe width (S n) w1 w2 He Hfe)].
    + exfalso; congruence.
  - exact H.
  - exact H.
Qed.

Lemma action_conns_ok_strip_right : forall width n gname a w1 w2,
  action_conns_ok width a n gname (w1 ++ w2) ->
  action_conns_fresh width n gname a w2 ->
  action_conns_ok width a n gname w1.
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname w1 w2 H Hf; cbn [action_conns_ok action_conns_fresh] in *.
  - apply (conns_ok_strip_right width n e w1 w2 H Hf).
  - apply (conns_ok_strip_right width n e w1 w2 H Hf).
  - destruct H as [H1 H2]. destruct Hf as [Hf1 Hf2]. split; [apply (IHa1 width n (gname ++ "a") w1 w2 H1 Hf1) | apply (IHa2 width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") w1 w2 H2 Hf2)].
  - destruct H as [Hc [Ht Hfb]]. destruct Hf as [Hfc [Hft Hff]]. split; [apply (conns_ok_strip_right width n c w1 w2 Hc Hfc) | split; [apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") w1 w2 Ht Hft) | apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") w1 w2 Hfb Hff)]].
  - exact H.
  - exact H.
  - exact H.
Qed.


Fixpoint action_depth (a : k_action) : nat :=
  match a with
  | KWrite _ e | KAssign _ e => expr_depth e
  | KSeq a1 a2 => max (action_depth a1) (action_depth a2)
  | KIf c tb fb => max (expr_depth c) (max (action_depth tb) (action_depth fb))
  | _ => 0
  end.

Lemma action_closed_ok_lower : forall fuel width n gname regs cells a w,
  4 * action_depth a + 4 <= fuel ->
  (forall op, In op (action_binops a) -> binop_supported op) ->
  (forall op, In op (action_unops a) -> unop_supported op) ->
  cells_dot_free cells = true ->
  action_cells_ok width a n gname cells ->
  action_conns_ok width a n gname w ->
  (forall v, In v (action_vars a) -> forall f, f >= 2 -> closed_port f width regs cells w (v ++ ".out")) ->
  (forall r, In r (action_regs a) -> forall f, f >= 2 -> closed_port f width regs cells w (r ++ ".out")) ->
  (forall v, In v (action_names a) -> dot_free v = true) ->
  action_closed_ok fuel width n gname regs cells w a.
Proof.
  intros fuel width n gname regs cells a. revert fuel width n gname regs cells.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros fuel width n gname regs cells w Hfuel Hb Hus Hdot Hcells Hconns Hclvar Hregvar Hdf; cbn [action_closed_ok action_cells_ok action_conns_ok].
  - split.
    + apply (closed_rhs_mono (4 * expr_depth e + 3) (S (fuel - 2)) width regs cells w (lower_rhs_at width n e) ltac:(transitivity (4 * action_depth (KWrite reg e) + 3); [cbn [action_depth]; lia | lia])).
      apply (lower_expr_closed width n e regs cells w Hb Hus Hdot Hcells Hconns
        (fun v H f Hf => Hclvar v H f Hf)
        (fun r0 H f Hf => Hregvar r0 H f Hf)
        (dot_free_to_input e Hdf)).
    + split; [intros v H f Hf; apply (Hclvar v H f Hf) | intros r0 H f Hf; apply (Hregvar r0 H f Hf)].
  - split.
    + apply (closed_rhs_mono (4 * expr_depth e + 3) (S (fuel - 2)) width regs cells w (lower_rhs_at width n e) ltac:(transitivity (4 * action_depth (KAssign lhs e) + 3); [cbn [action_depth]; lia | lia])).
      apply (lower_expr_closed width n e regs cells w Hb Hus Hdot Hcells Hconns
        (fun v H f Hf => Hclvar v (or_intror H) f Hf)
        (fun r0 H f Hf => Hregvar r0 H f Hf)
        (dot_free_to_input e (fun v Hv => Hdf v (or_intror Hv)))).
    + split; [intros v H f Hf; apply (Hclvar v (or_intror H) f Hf) | intros r0 H f Hf; apply (Hregvar r0 H f Hf)].
  - destruct Hcells as [Hcells1 Hcells2]. destruct Hconns as [Hconns1 Hconns2].
    assert (Hfuel1 : 4 * action_depth a1 + 4 <= fuel) by (transitivity (4 * action_depth (KSeq a1 a2) + 4); [cbn [action_depth]; lia | exact Hfuel]).
    assert (Hfuel2 : 4 * action_depth a2 + 4 <= fuel) by (transitivity (4 * action_depth (KSeq a1 a2) + 4); [cbn [action_depth]; lia | exact Hfuel]).
    assert (Hb1 : forall op, In op (action_binops a1) -> binop_supported op) by (intros op H; apply (Hb op (in_or_app (action_binops a1) (action_binops a2) op (or_introl H)))).
    assert (Hb2 : forall op, In op (action_binops a2) -> binop_supported op) by (intros op H; apply (Hb op (in_or_app (action_binops a1) (action_binops a2) op (or_intror H)))).
    assert (Hus1 : forall op, In op (action_unops a1) -> unop_supported op) by (intros op H; apply (Hus op (in_or_app (action_unops a1) (action_unops a2) op (or_introl H)))).
    assert (Hus2 : forall op, In op (action_unops a2) -> unop_supported op) by (intros op H; apply (Hus op (in_or_app (action_unops a1) (action_unops a2) op (or_intror H)))).
    assert (Hclvar1 : forall v, In v (action_vars a1) -> forall f, f >= 2 -> closed_port f width regs cells w (v ++ ".out")) by (intros v H f Hf; apply (Hclvar v (in_or_app (action_vars a1) (action_vars a2) v (or_introl H)) f Hf)).
    assert (Hclvar2 : forall v, In v (action_vars a2) -> forall f, f >= 2 -> closed_port f width regs cells w (v ++ ".out")) by (intros v H f Hf; apply (Hclvar v (in_or_app (action_vars a1) (action_vars a2) v (or_intror H)) f Hf)).
    assert (Hregvar1 : forall r0, In r0 (action_regs a1) -> forall f, f >= 2 -> closed_port f width regs cells w (r0 ++ ".out")) by (intros r0 H f Hf; apply (Hregvar r0 (in_or_app (action_regs a1) (action_regs a2) r0 (or_introl H)) f Hf)).
    assert (Hregvar2 : forall r0, In r0 (action_regs a2) -> forall f, f >= 2 -> closed_port f width regs cells w (r0 ++ ".out")) by (intros r0 H f Hf; apply (Hregvar r0 (in_or_app (action_regs a1) (action_regs a2) r0 (or_intror H)) f Hf)).
    split.
    + apply (IHa1 fuel width n (gname ++ "a") regs cells w Hfuel1 Hb1 Hus1 Hdot Hcells1 Hconns1 Hclvar1 Hregvar1 (fun v Hv => Hdf v (action_names_seq_l a1 a2 v Hv))).
    + apply (IHa2 fuel width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") regs cells w Hfuel2 Hb2 Hus2 Hdot Hcells2 Hconns2 Hclvar2 Hregvar2 (fun v Hv => Hdf v (action_names_seq_r a1 a2 v Hv))).
  - destruct Hcells as [Hcellsc [Hcellst Hcellsf]]. destruct Hconns as [Hconnsc [Hconnst Hconnsf]].
    assert (Hfuelc : 4 * expr_depth c + 4 <= fuel) by (transitivity (4 * action_depth (KIf c tb fb) + 4); [cbn [action_depth]; lia | exact Hfuel]).
    assert (Hfuelt : 4 * action_depth tb + 4 <= fuel) by (transitivity (4 * action_depth (KIf c tb fb) + 4); [cbn [action_depth]; lia | exact Hfuel]).
    assert (Hfuelf : 4 * action_depth fb + 4 <= fuel) by (transitivity (4 * action_depth (KIf c tb fb) + 4); [cbn [action_depth]; lia | exact Hfuel]).
    assert (Hbc : forall op, In op (expr_binops c) -> binop_supported op) by (intros op H; apply (Hb op (in_or_app (expr_binops c) (List.app (action_binops tb) (action_binops fb)) op (or_introl H)))).
    assert (Hbt : forall op, In op (action_binops tb) -> binop_supported op) by (intros op H; apply (Hb op (in_or_app (expr_binops c) (List.app (action_binops tb) (action_binops fb)) op (or_intror (in_or_app (action_binops tb) (action_binops fb) op (or_introl H)))))).
    assert (Hbf : forall op, In op (action_binops fb) -> binop_supported op) by (intros op H; apply (Hb op (in_or_app (expr_binops c) (List.app (action_binops tb) (action_binops fb)) op (or_intror (in_or_app (action_binops tb) (action_binops fb) op (or_intror H)))))).
    assert (Husc : forall op, In op (expr_unops c) -> unop_supported op) by (intros op H; apply (Hus op (in_or_app (expr_unops c) (List.app (action_unops tb) (action_unops fb)) op (or_introl H)))).
    assert (Hust : forall op, In op (action_unops tb) -> unop_supported op) by (intros op H; apply (Hus op (in_or_app (expr_unops c) (List.app (action_unops tb) (action_unops fb)) op (or_intror (in_or_app (action_unops tb) (action_unops fb) op (or_introl H)))))).
    assert (Husf : forall op, In op (action_unops fb) -> unop_supported op) by (intros op H; apply (Hus op (in_or_app (expr_unops c) (List.app (action_unops tb) (action_unops fb)) op (or_intror (in_or_app (action_unops tb) (action_unops fb) op (or_intror H)))))).
    assert (Hclvarc : forall v, In v (expr_vars c) -> forall f, f >= 2 -> closed_port f width regs cells w (v ++ ".out")) by (intros v H f Hf; apply (Hclvar v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl H)) f Hf)).
    assert (Hclvart : forall v, In v (action_vars tb) -> forall f, f >= 2 -> closed_port f width regs cells w (v ++ ".out")) by (intros v H f Hf; apply (Hclvar v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl H)))) f Hf)).
    assert (Hclvarf : forall v, In v (action_vars fb) -> forall f, f >= 2 -> closed_port f width regs cells w (v ++ ".out")) by (intros v H f Hf; apply (Hclvar v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror H)))) f Hf)).
    assert (Hregvarc : forall r0, In r0 (expr_regs c) -> forall f, f >= 2 -> closed_port f width regs cells w (r0 ++ ".out")) by (intros r0 H f Hf; apply (Hregvar r0 (in_or_app (expr_regs c) (List.app (action_regs tb) (action_regs fb)) r0 (or_introl H)) f Hf)).
    assert (Hregvart : forall r0, In r0 (action_regs tb) -> forall f, f >= 2 -> closed_port f width regs cells w (r0 ++ ".out")) by (intros r0 H f Hf; apply (Hregvar r0 (in_or_app (expr_regs c) (List.app (action_regs tb) (action_regs fb)) r0 (or_intror (in_or_app (action_regs tb) (action_regs fb) r0 (or_introl H)))) f Hf)).
    assert (Hregvarf : forall r0, In r0 (action_regs fb) -> forall f, f >= 2 -> closed_port f width regs cells w (r0 ++ ".out")) by (intros r0 H f Hf; apply (Hregvar r0 (in_or_app (expr_regs c) (List.app (action_regs tb) (action_regs fb)) r0 (or_intror (in_or_app (action_regs tb) (action_regs fb) r0 (or_intror H)))) f Hf)).
    split.
    + split.
      * apply (closed_rhs_mono (4 * expr_depth c + 3) (S (fuel - 2)) width regs cells w (lower_rhs_at width n c) ltac:(transitivity (4 * action_depth (KIf c tb fb) + 3); [cbn [action_depth]; lia | lia])).
        apply (lower_expr_closed width n c regs cells w Hbc Husc Hdot Hcellsc Hconnsc
          (fun v H f Hf => Hclvarc v H f Hf)
          (fun r0 H f Hf => Hregvarc r0 H f Hf)
          (dot_free_to_input c (fun v Hv => Hdf v (action_names_if_c c tb fb v Hv)))).
      * split; [intros v H f Hf; apply (Hclvarc v H f Hf) | intros r0 H f Hf; apply (Hregvarc r0 H f Hf)].
    + split.
      * apply (IHtb fuel width (fst (lower_expr width n c)) (gname ++ "t") regs cells w Hfuelt Hbt Hust Hdot Hcellst Hconnst Hclvart Hregvart (fun v Hv => Hdf v (action_names_if_t c tb fb v Hv))).
      * apply (IHfb fuel width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") regs cells w Hfuelf Hbf Husf Hdot Hcellsf Hconnsf Hclvarf Hregvarf (fun v Hv => Hdf v (action_names_if_f c tb fb v Hv))).
  - exact I.
  - exact I.
  - exact I.
Qed.


Fixpoint cells_fresh (width n : nat) (e : k_expr) (cells : list calyx_cell) : Prop :=
  match e with
  | KBinop op l r => cell_prim (binop_name op ++ nat_suffix n) cells = None /\ cells_fresh width (S n) l cells /\ cells_fresh width (fst (lower_expr width (S n) l)) r cells
  | KCat _ l r => cell_prim (cat_name n) cells = None /\ cell_prim (cat_name (S n)) cells = None /\ cell_prim (cat_name (S (S n))) cells = None /\ cells_fresh width (S (S (S n))) l cells /\ cells_fresh width (fst (lower_expr width (S (S (S n))) l)) r cells
  | KPad _ e => cell_prim (cat_name n) cells = None /\ cells_fresh width (S n) e cells
  | KSext _ e => cell_prim (cat_name n) cells = None /\ cells_fresh width (S n) e cells
  | KUnop _ e => cell_prim ("inv" ++ nat_suffix n) cells = None /\ cells_fresh width (S n) e cells
  | _ => True
  end.

Lemma cell_prim_none_cell_widths_none : forall name cells, cell_prim name cells = None -> cell_widths name cells = None.
Proof.
  intros name cells. induction cells as [|[n p w | n p ws] rest IH]; intros H; simpl in *.
  - reflexivity.
  - destruct (String.eqb name n) eqn:E; [discriminate | apply IH; exact H].
  - destruct (String.eqb name n) eqn:E; [discriminate | apply IH; exact H].
Qed.

Lemma cell_prim_None_inW : forall name cells, cell_prim name cells = None -> forall n p ws, In (calyx_CellW n p ws) cells -> name <> n.
Proof.
  intros name cells. induction cells as [|[n0 p0 w0 | n0 p0 ws0] rest IH]; intros H n p ws Hin; simpl in H.
  - destruct Hin.
  - destruct (String.eqb name n0) eqn:E.
    + discriminate H.
    + destruct Hin as [Hin | Hin].
      * inversion Hin.
      * apply (IH H n p ws Hin).
  - destruct (String.eqb name n0) eqn:E.
    + discriminate H.
    + destruct Hin as [Hin | Hin].
      * inversion Hin. subst. apply String.eqb_neq. exact E.
      * apply (IH H n p ws Hin).
Qed.

Lemma cell_widths_app_left_none : forall name cells1 cells2,
  cell_prim name cells1 = None ->
  cell_widths name (cells1 ++ cells2) = cell_widths name cells2.
Proof.
  intros name cells1 cells2. induction cells1 as [|[n p w | n p ws] rest IH]; intros H; simpl in *.
  - reflexivity.
  - destruct (String.eqb name n) eqn:E; [cbn in H; discriminate | apply IH; exact H].
  - destruct (String.eqb name n) eqn:E; [cbn in H; discriminate | apply IH; exact H].
Qed.

Lemma cells_ok_app_right : forall width e n cells1 cells2,
  cells_ok width e n cells1 -> cells_ok width e n (cells1 ++ cells2).
Proof.
  intros width e. revert width.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e IHe | mem addr IHaddr | what]; intros width n cells1 cells2 H; cbn [cells_ok] in *.
  - exact H. - exact H. - exact H. - exact H.
  - destruct H as [Hc [Hl Hr]]. rewrite (cell_prim_app (binop_name op ++ nat_suffix n) cells1 cells2), Hc. cbn.
    split; [reflexivity | split; [apply (IHl width (S n) cells1 cells2 Hl) | apply (IHr width (fst (lower_expr width (S n) l)) cells1 cells2 Hr)]].
  - destruct H as [Hc [Hw [Hc1 [Hw1 [Hc2 [Hw2 [Hl Hr]]]]]]].
    rewrite (cell_prim_app (cat_name n) cells1 cells2), Hc. cbn [cell_prim].
    split; [reflexivity | split; [rewrite (cell_widths_app_cell_prim (cat_name n) cells1 cells2 "std_cat" Hc); exact Hw | split; [rewrite (cell_prim_app (cat_name (S n)) cells1 cells2), Hc1; cbn [cell_prim]; reflexivity | split; [rewrite (cell_widths_app_cell_prim (cat_name (S n)) cells1 cells2 "std_slice" Hc1); exact Hw1 | split; [rewrite (cell_prim_app (cat_name (S (S n))) cells1 cells2), Hc2; cbn [cell_prim]; reflexivity | split; [rewrite (cell_widths_app_cell_prim (cat_name (S (S n))) cells1 cells2 "std_slice" Hc2); exact Hw2 | split; [apply (IHl width (S (S (S n))) cells1 cells2 Hl) | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) cells1 cells2 Hr)]]]]]]].
  - destruct H as [Hc [Hw He]]. rewrite (cell_prim_app (cat_name n) cells1 cells2), Hc. cbn [cell_prim].
    split; [reflexivity | split; [rewrite (cell_widths_app_cell_prim (cat_name n) cells1 cells2 "std_pad" Hc); exact Hw | apply (IHe width (S n) cells1 cells2 He)]].
  - destruct H as [Hc [Hw He]]. rewrite (cell_prim_app (cat_name n) cells1 cells2), Hc. cbn [cell_prim].
    split; [reflexivity | split; [rewrite (cell_widths_app_cell_prim (cat_name n) cells1 cells2 "std_signext" Hc); exact Hw | apply (IHe width (S n) cells1 cells2 He)]].
  - destruct H as [Hc He]. rewrite (cell_prim_app ("inv" ++ nat_suffix n) cells1 cells2), Hc. cbn.
    split; [reflexivity | apply (IHe width (S n) cells1 cells2 He)].
  - exact H.
  - exact H.
Qed.

Lemma cells_ok_app_left : forall width e n cells1 cells2,
  cells_fresh width n e cells1 -> cells_ok width e n cells2 -> cells_ok width e n (cells1 ++ cells2).
Proof.
  intros width e. revert width.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e IHe | mem addr IHaddr | what]; intros width n cells1 cells2 Hf H; cbn [cells_ok cells_fresh] in *.
  - exact H. - exact H. - exact H. - exact H.
  - destruct Hf as [Hfc [Hfl Hfr]]. destruct H as [Hc [Hl Hr]].
    rewrite (cell_prim_app (binop_name op ++ nat_suffix n) cells1 cells2), Hfc. cbn.
    split; [exact Hc | split; [apply (IHl width (S n) cells1 cells2 Hfl Hl) | apply (IHr width (fst (lower_expr width (S n) l)) cells1 cells2 Hfr Hr)]].
  - destruct Hf as [Hfc [Hfc1 [Hfc2 [Hfl Hfr]]]]. destruct H as [Hc [Hw [Hc1 [Hw1 [Hc2 [Hw2 [Hl Hr]]]]]]].
    rewrite (cell_prim_app (cat_name n) cells1 cells2), Hfc. cbn [cell_prim].
    split; [exact Hc | split; [rewrite (cell_widths_app_left_none (cat_name n) cells1 cells2 Hfc); exact Hw | split; [rewrite (cell_prim_app (cat_name (S n)) cells1 cells2), Hfc1; cbn [cell_prim]; exact Hc1 | split; [rewrite (cell_widths_app_left_none (cat_name (S n)) cells1 cells2 Hfc1); exact Hw1 | split; [rewrite (cell_prim_app (cat_name (S (S n))) cells1 cells2), Hfc2; cbn [cell_prim]; exact Hc2 | split; [rewrite (cell_widths_app_left_none (cat_name (S (S n))) cells1 cells2 Hfc2); exact Hw2 | split; [apply (IHl width (S (S (S n))) cells1 cells2 Hfl Hl) | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) cells1 cells2 Hfr Hr)]]]]]]].
  - destruct Hf as [Hfc Hfe]. destruct H as [Hc [Hw He]].
    rewrite (cell_prim_app (cat_name n) cells1 cells2), Hfc. cbn [cell_prim].
    split; [exact Hc | split; [rewrite (cell_widths_app_left_none (cat_name n) cells1 cells2 Hfc); exact Hw | apply (IHe width (S n) cells1 cells2 Hfe He)]].
  - destruct Hf as [Hfc Hfe]. destruct H as [Hc [Hw He]].
    rewrite (cell_prim_app (cat_name n) cells1 cells2), Hfc. cbn [cell_prim].
    split; [exact Hc | split; [rewrite (cell_widths_app_left_none (cat_name n) cells1 cells2 Hfc); exact Hw | apply (IHe width (S n) cells1 cells2 Hfe He)]].
  - destruct Hf as [Hfc Hfe]. destruct H as [Hc He].
    rewrite (cell_prim_app ("inv" ++ nat_suffix n) cells1 cells2), Hfc. cbn.
    split; [exact Hc | apply (IHe width (S n) cells1 cells2 Hfe He)].
  - exact H.
  - exact H.
Qed.

Lemma cells_binop_name_fresh : forall width base e n' op,
  gen_names_not_vars e ->
  fst (lower_expr width base e) <= n' ->
  cell_prim (binop_name op ++ nat_suffix n') (lower_cells_at width base e) = None.
Proof.
  intros width base e n' op Hgn Hge. apply (cell_prim_not_in_lt width base e (binop_name op ++ nat_suffix n') Hgn).
  - intros op' m Heq. assert (Hnm : n' = m).
    { destruct (Nat.eq_dec n' m) as [E | Hne]; [exact E | exfalso; exact (binop_name_neq op op' n' m Hne Heq)]. }
    subst m. exact Hge.
  - intros m Heq. exfalso. symmetry in Heq. apply (binop_unop_neq op n' m). symmetry. exact Heq.
  - intros what Heq. exfalso. apply (binop_unsup_neq op n' what). exact Heq.
  - intros m Heq. exfalso. apply (binop_cat_neq op n' m). exact Heq.
  - intros v Hv Heq. exfalso. destruct Hgn as [Hb _]. apply (Hb op n' v Hv). exact Heq.
Qed.

Lemma cells_unop_name_fresh : forall width base e n',
  gen_names_not_vars e ->
  fst (lower_expr width base e) <= n' ->
  cell_prim ("inv" ++ nat_suffix n') (lower_cells_at width base e) = None.
Proof.
  intros width base e n' Hgn Hge. apply (cell_prim_unop_not_in_lt width base e ("inv" ++ nat_suffix n') Hgn).
  - intros m Heq. assert (Hnm : n' = m).
    { apply nat_suffix_inj. apply (append_inj_r "inv" (nat_suffix n') (nat_suffix m) Heq). }
    subst m. exact Hge.
  - intros op m Heq. exfalso. apply (binop_unop_neq op m n' (eq_sym Heq)).
  - intros what Heq. exfalso. apply (unop_unsup_neq n' what). exact Heq.
  - intros m Heq. exfalso. apply (inv_cat_neq n' m). exact Heq.
  - intros v Hv Heq. exfalso. destruct Hgn as [_ [Hi _]]. exact (Hi n' v Hv Heq).
Qed.

Lemma cells_binop_name_fresh_lt : forall width base e n op,
  gen_names_not_vars e ->
  n < base ->
  cell_prim (binop_name op ++ nat_suffix n) (lower_cells_at width base e) = None.
Proof.
  intros width base e n op Hgn Hlt. destruct (cell_prim (binop_name op ++ nat_suffix n) (lower_cells_at width base e)) as [p|] eqn:E.
  - destruct (cell_prim_some_in (lower_cells_at width base e) (binop_name op ++ nat_suffix n) p E) as [[w Hin] | [ws Hin]].
    + exfalso. apply (Nat.lt_irrefl n). apply (Nat.lt_le_trans n base n Hlt (lower_cells_binop_ge width base e Hgn op n p w Hin)).
    + destruct (lower_cells_cat_char width base e (binop_name op ++ nat_suffix n) p ws Hin) as [[m [Hm Hp]] | [[m [Hm Hp]] | [[m [Hm Hp]] | [m [Hm Hp]]]]].
      * exfalso. apply (cat_binop_neq m op n). exact (eq_sym Hm).
      * exfalso. apply (cat_binop_neq m op n). exact (eq_sym Hm).
      * exfalso. apply (cat_binop_neq m op n). exact (eq_sym Hm).
      * exfalso. apply (cat_binop_neq m op n). exact (eq_sym Hm).
  - reflexivity.
Qed.

Lemma cells_unop_name_fresh_lt : forall width base e n,
  gen_names_not_vars e ->
  n < base ->
  cell_prim ("inv" ++ nat_suffix n) (lower_cells_at width base e) = None.
Proof.
  intros width base e n Hgn Hlt. destruct (cell_prim ("inv" ++ nat_suffix n) (lower_cells_at width base e)) as [p|] eqn:E.
  - destruct (cell_prim_some_in (lower_cells_at width base e) ("inv" ++ nat_suffix n) p E) as [[w Hin] | [ws Hin]].
    + exfalso. apply (Nat.lt_irrefl n). apply (Nat.lt_le_trans n base n Hlt (lower_cells_unop_ge width base e Hgn n p w Hin)).
    + destruct (lower_cells_cat_char width base e ("inv" ++ nat_suffix n) p ws Hin) as [[m [Hm Hp]] | [[m [Hm Hp]] | [[m [Hm Hp]] | [m [Hm Hp]]]]].
      * exfalso. apply (cat_inv_neq m n). exact (eq_sym Hm).
      * exfalso. apply (cat_inv_neq m n). exact (eq_sym Hm).
      * exfalso. apply (cat_inv_neq m n). exact (eq_sym Hm).
      * exfalso. apply (cat_inv_neq m n). exact (eq_sym Hm).
  - reflexivity.
Qed.

Lemma cells_cat_name_fresh_lt : forall width base e n,
  gen_names_not_vars e ->
  n < base ->
  cell_prim (cat_name n) (lower_cells_at width base e) = None.
Proof.
  intros width base e n Hgn Hlt. destruct (cell_prim (cat_name n) (lower_cells_at width base e)) as [p|] eqn:E.
  - destruct (cell_prim_some_in (lower_cells_at width base e) (cat_name n) p E) as [[w Hin] | [ws Hin]].
    + destruct (lower_cells_prim_char width base e Hgn (cat_name n) p w Hin) as [H | [H | [H | H]]].
      * destruct H as [op [m [Heq _]]]. exfalso. apply (cat_binop_neq n op m). exact Heq.
      * destruct H as [m [Heq _]]. exfalso. apply (cat_inv_neq n m). exact Heq.
      * destruct H as [what [Heq Hp]]. exfalso. apply (cat_unsup_neq n what). exact Heq.
      * destruct H as [v [Heq [Hv Hp]]]. destruct Hgn as [_ [_ [_ Hc]]]. exfalso. exact (Hc n v Hv Heq).
    + destruct (lower_cells_cat_char width base e (cat_name n) p ws Hin) as [[m [Hm Hp]] | [[m [Hm Hp]] | [[m [Hm Hp]] | [m [Hm Hp]]]]].
      * apply (cat_name_suffix_inj n m) in Hm. subst m.
        exfalso. apply (Nat.lt_irrefl n). apply (Nat.lt_le_trans n base n Hlt (lower_cells_cat_ge width base e Hgn n p ws Hin)).
      * apply (cat_name_suffix_inj n m) in Hm. subst m.
        exfalso. apply (Nat.lt_irrefl n). apply (Nat.lt_le_trans n base n Hlt (lower_cells_cat_ge width base e Hgn n p ws Hin)).
      * apply (cat_name_suffix_inj n m) in Hm. subst m.
        exfalso. apply (Nat.lt_irrefl n). apply (Nat.lt_le_trans n base n Hlt (lower_cells_cat_ge width base e Hgn n p ws Hin)).
      * apply (cat_name_suffix_inj n m) in Hm. subst m.
        exfalso. apply (Nat.lt_irrefl n). apply (Nat.lt_le_trans n base n Hlt (lower_cells_cat_ge width base e Hgn n p ws Hin)).
  - reflexivity.
Qed.

Lemma cells_cat_name_fresh : forall width base e m,
  gen_names_not_vars e ->
  fst (lower_expr width base e) <= m ->
  cell_prim (cat_name m) (lower_cells_at width base e) = None.
Proof.
  intros width base e m Hgn Hge. apply (cell_prim_cat_not_in width base e (cat_name m) Hgn).
  - intros m' Heq. apply (cat_name_suffix_inj m m') in Heq. subst m'. exact Hge.
  - intros op m' Heq. apply (cat_binop_neq m op m'). exact Heq.
  - intros m' Heq. apply (cat_inv_neq m m'). exact Heq.
  - intros what Heq. apply (cat_unsup_neq m what). exact Heq.
  - intros v Hv Heq. destruct Hgn as [_ [_ [_ Hc]]]. exact (Hc m v Hv Heq).
Qed.

Lemma cells_fresh_lower_cells_at : forall width base e n' e',
  fst (lower_expr width base e) <= n' ->
  gen_names_not_vars e ->
  cells_fresh width n' e' (lower_cells_at width base e).
Proof.
  intros width base e n' e'. revert n'.
  induction e' as [v | vv | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e1 IHe | sz e1 IHe | op e0 IHe | mem addr IHaddr | what]; intros n' Hge Hgn; cbn [cells_fresh].
  - exact I. - exact I. - exact I. - exact I.
  - split; [apply (cells_binop_name_fresh width base e n' op Hgn Hge) | split; [apply (IHl (S n') ltac:(transitivity n'; [exact Hge | lia]) Hgn) | apply (IHr (fst (lower_expr width (S n') l)) ltac:(transitivity n'; [exact Hge | transitivity (S n'); [lia | apply (lower_expr_counter_ge width (S n') l)]]) Hgn)]].
  - split; [apply (cells_cat_name_fresh width base e n' Hgn Hge) | split; [apply (cells_cat_name_fresh width base e (S n') Hgn ltac:(transitivity n'; [exact Hge | lia])) | split; [apply (cells_cat_name_fresh width base e (S (S n')) Hgn ltac:(transitivity n'; [exact Hge | lia])) | split; [apply (IHl (S (S (S n'))) ltac:(transitivity n'; [exact Hge | lia]) Hgn) | apply (IHr (fst (lower_expr width (S (S (S n'))) l)) ltac:(transitivity n'; [exact Hge | transitivity (S (S (S n'))); [lia | apply (lower_expr_counter_ge width (S (S (S n'))) l)]]) Hgn)]]]].
  - split; [apply (cells_cat_name_fresh width base e n' Hgn Hge) | apply (IHe (S n') ltac:(transitivity n'; [exact Hge | lia]) Hgn)].
  - split; [apply (cells_cat_name_fresh width base e n' Hgn Hge) | apply (IHe (S n') ltac:(transitivity n'; [exact Hge | lia]) Hgn)].
  - split; [apply (cells_unop_name_fresh width base e n' Hgn Hge) | apply (IHe (S n') ltac:(transitivity n'; [exact Hge | lia]) Hgn)].
  - exact I.
  - exact I.
Qed.

Lemma lower_cells_at_Ee : forall width n e n1 cs rhs ccs,
  lower_expr width n e = (n1, (cs, rhs, ccs)) -> lower_cells_at width n e = ccs.
Proof. intros. unfold lower_cells_at. rewrite H. cbn [snd]. reflexivity. Qed.

Lemma cells_ok_lower : forall width e n, gen_names_not_vars e -> cells_ok width e n (snd (snd (lower_expr width n e))).
Proof.
  intros width e. revert width.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e0 IHe | mem addr IHaddr | what]; intros width n Hgn; cbn [lower_expr fst snd].
  - exact I. - exact I. - exact I. - exact I.
  - destruct (lower_expr width (S n) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er. cbn [fst snd].
    assert (Hgnl : gen_names_not_vars l) by (apply (gen_vars_left op l r Hgn)).
    assert (Hgnr : gen_names_not_vars r) by (apply (gen_vars_right op l r Hgn)).
    assert (IHl' : cells_ok width l (S n) ccl) by (specialize (IHl width (S n) Hgnl); cbn [lower_expr] in IHl; rewrite El in IHl; cbn [fst snd] in IHl; exact IHl).
    assert (IHr' : cells_ok width r n1 ccr) by (specialize (IHr width n1 Hgnr); cbn [lower_expr] in IHr; rewrite Er in IHr; cbn [fst snd] in IHr; exact IHr).
    split.
    + rewrite (cell_prim_app (binop_name op ++ nat_suffix n) (ccl ++ ccr) (cons (calyx_Cell (binop_name op ++ nat_suffix n) (binop_prim op) width) nil)).
      rewrite (cell_prim_app (binop_name op ++ nat_suffix n) ccl ccr).
      assert (Hfc : cell_prim (binop_name op ++ nat_suffix n) ccl = None).
      { rewrite <- (lower_cells_at_Ee width (S n) l n1 cl rl ccl El). apply (cells_binop_name_fresh_lt width (S n) l n op Hgnl ltac:(lia)). }
      rewrite Hfc. cbn. assert (Hfcr : cell_prim (binop_name op ++ nat_suffix n) ccr = None).
      { rewrite <- (lower_cells_at_Ee width n1 r n2 cr rr ccr Er). apply (cells_binop_name_fresh_lt width n1 r n op Hgnr ltac:(pose proof (lower_expr_counter_ge width (S n) l) as Hcg; rewrite El in Hcg; cbn [fst] in Hcg; lia)). }
      rewrite Hfcr. cbn. simpl. rewrite (String.eqb_refl (binop_name op ++ nat_suffix n)). cbn. reflexivity.
    + split.
      * rewrite <- (app_assoc ccl ccr (cons (calyx_Cell (binop_name op ++ nat_suffix n) (binop_prim op) width) nil)). apply (cells_ok_app_right width l (S n) ccl (ccr ++ (cons (calyx_Cell (binop_name op ++ nat_suffix n) (binop_prim op) width) nil)) IHl').
      * rewrite (f_equal fst El).
        assert (Hfcl : cells_fresh width n1 r ccl).
        { rewrite <- (lower_cells_at_Ee width (S n) l n1 cl rl ccl El). apply (cells_fresh_lower_cells_at width (S n) l n1 r). rewrite (f_equal fst El). cbn [fst]. reflexivity. exact Hgnl. }
        apply (cells_ok_app_right width r n1 (ccl ++ ccr) (cons (calyx_Cell (binop_name op ++ nat_suffix n) (binop_prim op) width) nil)).
        apply (cells_ok_app_left width r n1 ccl ccr Hfcl IHr').
  - destruct (lower_expr width (S (S (S n))) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er. cbn [fst snd].
    assert (Hgnl : gen_names_not_vars l) by (apply (gen_vars_left_cat sz2 l r Hgn)).
    assert (Hgnr : gen_names_not_vars r) by (apply (gen_vars_right_cat sz2 l r Hgn)).
    assert (IHl' : cells_ok width l (S (S (S n))) ccl) by (specialize (IHl width (S (S (S n))) Hgnl); cbn [lower_expr] in IHl; rewrite El in IHl; cbn [fst snd] in IHl; exact IHl).
    assert (IHr' : cells_ok width r n1 ccr) by (specialize (IHr width n1 Hgnr); cbn [lower_expr] in IHr; rewrite Er in IHr; cbn [fst snd] in IHr; exact IHr).
    assert (Hcgl : S (S (S n)) <= n1) by (pose proof (lower_expr_counter_ge width (S (S (S n))) l) as Hcg; rewrite (f_equal fst El) in Hcg; cbn [fst] in Hcg; exact Hcg).
    assert (Hcgr : n1 <= n2) by (pose proof (lower_expr_counter_ge width n1 r) as Hcg; rewrite (f_equal fst Er) in Hcg; cbn [fst] in Hcg; exact Hcg).
    assert (Hfc : cell_prim (cat_name n) ccl = None).
    { rewrite <- (lower_cells_at_Ee width (S (S (S n))) l n1 cl rl ccl El). apply (cells_cat_name_fresh_lt width (S (S (S n))) l n Hgnl ltac:(lia)). }
    assert (Hfcr : cell_prim (cat_name n) ccr = None).
    { rewrite <- (lower_cells_at_Ee width n1 r n2 cr rr ccr Er). apply (cells_cat_name_fresh_lt width n1 r n Hgnr ltac:(lia)). }
    assert (Hfc1 : cell_prim (cat_name (S n)) ccl = None).
    { rewrite <- (lower_cells_at_Ee width (S (S (S n))) l n1 cl rl ccl El). apply (cells_cat_name_fresh_lt width (S (S (S n))) l (S n) Hgnl ltac:(lia)). }
    assert (Hfcr1 : cell_prim (cat_name (S n)) ccr = None).
    { rewrite <- (lower_cells_at_Ee width n1 r n2 cr rr ccr Er). apply (cells_cat_name_fresh_lt width n1 r (S n) Hgnr ltac:(lia)). }
    assert (Hfc2 : cell_prim (cat_name (S (S n))) ccl = None).
    { rewrite <- (lower_cells_at_Ee width (S (S (S n))) l n1 cl rl ccl El). apply (cells_cat_name_fresh_lt width (S (S (S n))) l (S (S n)) Hgnl ltac:(lia)). }
    assert (Hfcr2 : cell_prim (cat_name (S (S n))) ccr = None).
    { rewrite <- (lower_cells_at_Ee width n1 r n2 cr rr ccr Er). apply (cells_cat_name_fresh_lt width n1 r (S (S n)) Hgnr ltac:(lia)). }
    split.
    { rewrite (cell_prim_app (cat_name n) (ccl ++ ccr) (cons (calyx_CellW (cat_name n) "std_cat" (cons (width - sz2) (cons sz2 (cons width nil)))) (cons (calyx_CellW (cat_name (S n)) "std_slice" (cons width (cons (width - sz2) nil))) (cons (calyx_CellW (cat_name (S (S n))) "std_slice" (cons width (cons sz2 nil))) nil)))).
      rewrite (cell_prim_app (cat_name n) ccl ccr). rewrite Hfc. cbn [cell_prim]. rewrite Hfcr. cbn [cell_prim]. cbn [cell_prim]. rewrite (String.eqb_refl (cat_name n)). cbn [cell_prim]. reflexivity. }
    split.
    { rewrite (cell_widths_app_left_none (cat_name n) (ccl ++ ccr) (cons (calyx_CellW (cat_name n) "std_cat" (cons (width - sz2) (cons sz2 (cons width nil)))) (cons (calyx_CellW (cat_name (S n)) "std_slice" (cons width (cons (width - sz2) nil))) (cons (calyx_CellW (cat_name (S (S n))) "std_slice" (cons width (cons sz2 nil))) nil)))).
      cbn [cell_widths]. rewrite (String.eqb_refl (cat_name n)). cbn [cell_widths]. reflexivity.
      rewrite (cell_prim_app (cat_name n) ccl ccr), Hfc. cbn [cell_prim]. rewrite Hfcr. reflexivity. }
    split.
    { rewrite (cell_prim_app (cat_name (S n)) (ccl ++ ccr) (cons (calyx_CellW (cat_name n) "std_cat" (cons (width - sz2) (cons sz2 (cons width nil)))) (cons (calyx_CellW (cat_name (S n)) "std_slice" (cons width (cons (width - sz2) nil))) (cons (calyx_CellW (cat_name (S (S n))) "std_slice" (cons width (cons sz2 nil))) nil)))).
      rewrite (cell_prim_app (cat_name (S n)) ccl ccr), Hfc1. cbn [cell_prim]. rewrite Hfcr1. cbn [cell_prim].
      rewrite (String_eqb_neq (cat_name (S n)) (cat_name n)) by (apply cat_name_neq; lia). cbn [cell_prim].
      rewrite (String.eqb_refl (cat_name (S n))). cbn [cell_prim]. reflexivity. }
    split.
    { rewrite (cell_widths_app_left_none (cat_name (S n)) (ccl ++ ccr) (cons (calyx_CellW (cat_name n) "std_cat" (cons (width - sz2) (cons sz2 (cons width nil)))) (cons (calyx_CellW (cat_name (S n)) "std_slice" (cons width (cons (width - sz2) nil))) (cons (calyx_CellW (cat_name (S (S n))) "std_slice" (cons width (cons sz2 nil))) nil)))).
      cbn [cell_widths]. rewrite (String_eqb_neq (cat_name (S n)) (cat_name n)) by (apply cat_name_neq; lia). cbn [cell_widths].
      rewrite (String.eqb_refl (cat_name (S n))). cbn [cell_widths]. reflexivity.
      rewrite (cell_prim_app (cat_name (S n)) ccl ccr), Hfc1. cbn [cell_prim]. rewrite Hfcr1. reflexivity. }
    split.
    { rewrite (cell_prim_app (cat_name (S (S n))) (ccl ++ ccr) (cons (calyx_CellW (cat_name n) "std_cat" (cons (width - sz2) (cons sz2 (cons width nil)))) (cons (calyx_CellW (cat_name (S n)) "std_slice" (cons width (cons (width - sz2) nil))) (cons (calyx_CellW (cat_name (S (S n))) "std_slice" (cons width (cons sz2 nil))) nil)))).
      rewrite (cell_prim_app (cat_name (S (S n))) ccl ccr), Hfc2. cbn [cell_prim]. rewrite Hfcr2. cbn [cell_prim].
      rewrite (String_eqb_neq (cat_name (S (S n))) (cat_name n)) by (apply cat_name_neq; lia). cbn [cell_prim].
      rewrite (String_eqb_neq (cat_name (S (S n))) (cat_name (S n))) by (apply cat_name_neq; lia). cbn [cell_prim].
      rewrite (String.eqb_refl (cat_name (S (S n)))). cbn [cell_prim]. reflexivity. }
    split.
    { rewrite (cell_widths_app_left_none (cat_name (S (S n))) (ccl ++ ccr) (cons (calyx_CellW (cat_name n) "std_cat" (cons (width - sz2) (cons sz2 (cons width nil)))) (cons (calyx_CellW (cat_name (S n)) "std_slice" (cons width (cons (width - sz2) nil))) (cons (calyx_CellW (cat_name (S (S n))) "std_slice" (cons width (cons sz2 nil))) nil)))).
      cbn [cell_widths]. rewrite (String_eqb_neq (cat_name (S (S n))) (cat_name n)) by (apply cat_name_neq; lia). cbn [cell_widths].
      rewrite (String_eqb_neq (cat_name (S (S n))) (cat_name (S n))) by (apply cat_name_neq; lia). cbn [cell_widths].
      rewrite (String.eqb_refl (cat_name (S (S n)))). cbn [cell_widths]. reflexivity.
      rewrite (cell_prim_app (cat_name (S (S n))) ccl ccr), Hfc2. cbn [cell_prim]. rewrite Hfcr2. reflexivity. }
    split.
    { rewrite <- (app_assoc ccl ccr (cons (calyx_CellW (cat_name n) "std_cat" (cons (width - sz2) (cons sz2 (cons width nil)))) (cons (calyx_CellW (cat_name (S n)) "std_slice" (cons width (cons (width - sz2) nil))) (cons (calyx_CellW (cat_name (S (S n))) "std_slice" (cons width (cons sz2 nil))) nil)))). apply (cells_ok_app_right width l (S (S (S n))) ccl (ccr ++ (cons (calyx_CellW (cat_name n) "std_cat" (cons (width - sz2) (cons sz2 (cons width nil)))) (cons (calyx_CellW (cat_name (S n)) "std_slice" (cons width (cons (width - sz2) nil))) (cons (calyx_CellW (cat_name (S (S n))) "std_slice" (cons width (cons sz2 nil))) nil)))) IHl'). }
    { rewrite (f_equal fst El).
      assert (Hfcl : cells_fresh width n1 r ccl).
      { rewrite <- (lower_cells_at_Ee width (S (S (S n))) l n1 cl rl ccl El). apply (cells_fresh_lower_cells_at width (S (S (S n))) l n1 r). rewrite (f_equal fst El). cbn [fst]. reflexivity. exact Hgnl. }
      apply (cells_ok_app_right width r n1 (ccl ++ ccr) (cons (calyx_CellW (cat_name n) "std_cat" (cons (width - sz2) (cons sz2 (cons width nil)))) (cons (calyx_CellW (cat_name (S n)) "std_slice" (cons width (cons (width - sz2) nil))) (cons (calyx_CellW (cat_name (S (S n))) "std_slice" (cons width (cons sz2 nil))) nil)))).
      apply (cells_ok_app_left width r n1 ccl ccr Hfcl IHr'). }
  - destruct (lower_expr width (S n) e) as [n1 [[cs rhs] ccs]] eqn:Ee. cbn [fst snd].
    assert (Hgne : gen_names_not_vars e) by (apply (gen_vars_pad sz e Hgn)).
    assert (IHe' : cells_ok width e (S n) ccs) by (specialize (IHe width (S n) Hgne); cbn [lower_expr] in IHe; rewrite Ee in IHe; cbn [fst snd] in IHe; exact IHe).
    assert (Hfc : cell_prim (cat_name n) ccs = None).
    { rewrite <- (lower_cells_at_Ee width (S n) e n1 cs rhs ccs Ee). apply (cells_cat_name_fresh_lt width (S n) e n Hgne ltac:(lia)). }
    split.
    + rewrite (cell_prim_app (cat_name n) ccs (cons (calyx_CellW (cat_name n) "std_pad" (cons width (cons width nil))) nil)).
      rewrite Hfc. cbn [cell_prim]. rewrite (string_eqb_refl (cat_name n)). cbn. reflexivity.
    + split.
      * rewrite (cell_widths_app_left_none (cat_name n) ccs (cons (calyx_CellW (cat_name n) "std_pad" (cons width (cons width nil))) nil) Hfc).
        cbn [cell_widths]. rewrite (String.eqb_refl (cat_name n)). cbn. reflexivity.
      * apply (cells_ok_app_right width e (S n) ccs (cons (calyx_CellW (cat_name n) "std_pad" (cons width (cons width nil))) nil) IHe').
  - destruct (lower_expr width (S n) e) as [n1 [[cs rhs] ccs]] eqn:Ee. cbn [fst snd].
    assert (Hgne : gen_names_not_vars e) by (apply (gen_vars_sext sz e Hgn)).
    assert (IHe' : cells_ok width e (S n) ccs) by (specialize (IHe width (S n) Hgne); cbn [lower_expr] in IHe; rewrite Ee in IHe; cbn [fst snd] in IHe; exact IHe).
    assert (Hfc : cell_prim (cat_name n) ccs = None).
    { rewrite <- (lower_cells_at_Ee width (S n) e n1 cs rhs ccs Ee). apply (cells_cat_name_fresh_lt width (S n) e n Hgne ltac:(lia)). }
    split.
    + rewrite (cell_prim_app (cat_name n) ccs (cons (calyx_CellW (cat_name n) "std_signext" (cons sz (cons width nil))) nil)).
      rewrite Hfc. cbn [cell_prim]. rewrite (string_eqb_refl (cat_name n)). cbn. reflexivity.
    + split.
      * rewrite (cell_widths_app_left_none (cat_name n) ccs (cons (calyx_CellW (cat_name n) "std_signext" (cons sz (cons width nil))) nil) Hfc).
        cbn [cell_widths]. rewrite (String.eqb_refl (cat_name n)). cbn. reflexivity.
      * apply (cells_ok_app_right width e (S n) ccs (cons (calyx_CellW (cat_name n) "std_signext" (cons sz (cons width nil))) nil) IHe').
  - destruct (lower_expr width (S n) e0) as [n1 [[cs rhs] ccs]] eqn:Ee. cbn [fst snd].
    assert (Hgne : gen_names_not_vars e0) by (apply (gen_vars_unop op e0 Hgn)).
    assert (IHe' : cells_ok width e0 (S n) ccs) by (specialize (IHe width (S n) Hgne); cbn [lower_expr] in IHe; rewrite Ee in IHe; cbn [fst snd] in IHe; exact IHe).
    split.
    + rewrite (cell_prim_app ("inv" ++ nat_suffix n) ccs (cons (calyx_Cell ("inv" ++ nat_suffix n) "std_not" width) nil)).
      assert (Hfc : cell_prim ("inv" ++ nat_suffix n) ccs = None).
      { rewrite <- (lower_cells_at_Ee width (S n) e0 n1 cs rhs ccs Ee). apply (cells_unop_name_fresh_lt width (S n) e0 n Hgne ltac:(lia)). }
      rewrite Hfc. cbn [cell_prim]. rewrite (string_eqb_refl ("inv" ++ nat_suffix n)). cbn. reflexivity.
    + apply (cells_ok_app_right width e0 (S n) ccs (cons (calyx_Cell ("inv" ++ nat_suffix n) "std_not" width) nil) IHe').
  - exact I.
  - exact I.
Qed.

Definition action_gen_names (a : k_action) : Prop :=
  (forall v, In v (action_vars a) -> not_binop_name v) /\
  (forall v, In v (action_vars a) -> not_unop_name v) /\
  (forall v, In v (action_vars a) -> forall what, v <> "__UNSUPPORTED__" ++ what).

Lemma gen_names_not_vars_intro : forall e,
  (forall v, In v (expr_vars e) -> not_binop_name v) ->
  (forall v, In v (expr_vars e) -> not_unop_name v) ->
  (forall v, In v (expr_vars e) -> forall what, v <> "__UNSUPPORTED__" ++ what) ->
  (forall v, In v (expr_vars e) -> forall m, v <> cat_name m) ->
  gen_names_not_vars e.
Proof.
  intros e Hb Hi Hu Hc. unfold gen_names_not_vars. split; [|split]; [| |split].
  - intros op' m v Hv Heq. exact (Hb v Hv op' m (eq_sym Heq)).
  - intros m v Hv Heq. exact (Hi v Hv m (eq_sym Heq)).
  - intros what v Hv Heq. exact (Hu v Hv what (eq_sym Heq)).
  - intros m v Hv Heq. exact (Hc v Hv m (eq_sym Heq)).
Qed.

Lemma gen_names_not_vars_intro_action : forall a e,
  (forall v, In v (expr_vars e) -> In v (action_vars a)) ->
  action_gen_names a ->
  (forall v, In v (action_vars a) -> forall m, v <> cat_name m) ->
  gen_names_not_vars e.
Proof.
  intros a e Hmem Hgn Hcatv. apply (gen_names_not_vars_intro e).
  - destruct Hgn as [Hb _]. intros v Hv. apply (Hb v (Hmem v Hv)).
  - destruct Hgn as [_ [Hi _]]. intros v Hv. apply (Hi v (Hmem v Hv)).
  - destruct Hgn as [_ [_ Hu]]. intros v Hv. apply (Hu v (Hmem v Hv)).
  - intros v Hv. apply (Hcatv v (Hmem v Hv)).
Qed.

Fixpoint action_cells_fresh (width n : nat) (gname : string) (a : k_action) (cells : list calyx_cell) : Prop :=
  match a with
  | KWrite _ e | KAssign _ e => cells_fresh width n e cells
  | KSeq a1 a2 => action_cells_fresh width n (gname ++ "a") a1 cells /\ action_cells_fresh width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") a2 cells
  | KIf c tb fb => cells_fresh width n c cells /\ action_cells_fresh width (fst (lower_expr width n c)) (gname ++ "t") tb cells /\ action_cells_fresh width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") fb cells
  | _ => True
  end.

Lemma cells_fresh_app : forall width n e c1 c2,
  cells_fresh width n e c1 -> cells_fresh width n e c2 -> cells_fresh width n e (c1 ++ c2).
Proof.
  intros width n e. revert width n.
  induction e as [v | v | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e IHe | mem addr IHaddr | what]; intros width n c1 c2 H1 H2; cbn [cells_fresh] in *.
  - exact I. - exact I. - exact I. - exact I.
  - destruct H1 as [H1c [H1l H1r]]. destruct H2 as [H2c [H2l H2r]].
    split.
    + rewrite (cell_prim_app (binop_name op ++ nat_suffix n) c1 c2), H1c. cbn. exact H2c.
    + split; [apply (IHl width (S n) c1 c2 H1l H2l) | apply (IHr width (fst (lower_expr width (S n) l)) c1 c2 H1r H2r)].
  - destruct H1 as [H1c [H1c1 [H1c2 [H1l H1r]]]]. destruct H2 as [H2c [H2c1 [H2c2 [H2l H2r]]]].
    split.
    + rewrite (cell_prim_app (cat_name n) c1 c2), H1c. cbn. exact H2c.
    + split.
      * rewrite (cell_prim_app (cat_name (S n)) c1 c2), H1c1. cbn. exact H2c1.
      * split.
        -- rewrite (cell_prim_app (cat_name (S (S n))) c1 c2), H1c2. cbn. exact H2c2.
        -- split; [apply (IHl width (S (S (S n))) c1 c2 H1l H2l) | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) c1 c2 H1r H2r)].
  - destruct H1 as [H1c H1e]. destruct H2 as [H2c H2e].
    split.
    + rewrite (cell_prim_app (cat_name n) c1 c2), H1c. cbn. exact H2c.
    + apply (IHe width (S n) c1 c2 H1e H2e).
  - destruct H1 as [H1c H1e]. destruct H2 as [H2c H2e].
    split.
    + rewrite (cell_prim_app (cat_name n) c1 c2), H1c. cbn. exact H2c.
    + apply (IHe width (S n) c1 c2 H1e H2e).
  - destruct H1 as [H1c H1e]. destruct H2 as [H2c H2e].
    split.
    + rewrite (cell_prim_app ("inv" ++ nat_suffix n) c1 c2), H1c. cbn. exact H2c.
    + apply (IHe width (S n) c1 c2 H1e H2e).
  - exact I.
  - exact I.
Qed.

Lemma action_cells_fresh_app : forall width n gname a c1 c2,
  action_cells_fresh width n gname a c1 -> action_cells_fresh width n gname a c2 -> action_cells_fresh width n gname a (c1 ++ c2).
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname c1 c2 H1 H2; cbn [action_cells_fresh] in *.
  - apply (cells_fresh_app width n e c1 c2 H1 H2).
  - apply (cells_fresh_app width n e c1 c2 H1 H2).
  - destruct H1 as [H11 H12]. destruct H2 as [H21 H22]. split; [apply (IHa1 width n (gname ++ "a") c1 c2 H11 H21) | apply (IHa2 width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") c1 c2 H12 H22)].
  - destruct H1 as [H1c [H1t H1f]]. destruct H2 as [H2c [H2t H2f]]. split; [apply (cells_fresh_app width n c c1 c2 H1c H2c) | split; [apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") c1 c2 H1t H2t) | apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") c1 c2 H1f H2f)]].
  - exact I.
  - exact I.
  - exact I.
Qed.




Lemma action_cells_counter_ge : forall width n a, n <= fst (action_cells width n a).
Proof. intros. rewrite (action_cells_counter_eq width n "x" a). apply (lower_action_counter_ge width n "x" a). Qed.

Lemma action_cells_binop_fresh_lt : forall width base a op m,
  action_gen_names a ->
  (forall v, In v (action_vars a) -> forall m, v <> cat_name m) ->
  m < base ->
  cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width base a)) = None.
Proof.
  intros width base a. revert width base.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width base op m Hgn Hcatv Hlt; simpl action_cells in *. cbn [fst snd] in *.
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v Hv) | intros v Hv; apply (Hi v Hv) | intros v Hv; apply (Hu v Hv) | intros v Hv m'; apply (Hcatv v Hv m')]).
    rewrite <- (lower_cells_at_Ee width base e n1 cs rhs ccl Ee). apply (cells_binop_name_fresh_lt width base e m op Hgn_e Hlt).
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v (or_intror Hv)) | intros v Hv; apply (Hi v (or_intror Hv)) | intros v Hv; apply (Hu v (or_intror Hv)) | intros v Hv m'; apply (Hcatv v (or_intror Hv) m')]).
    cbn [cell_prim]. destruct Hgn as [Hb _]. rewrite (String_eqb_neq (binop_name op ++ nat_suffix m) lhs) by (intro H; apply (Hb lhs (or_introl eq_refl) op m); symmetry; exact H). cbn.
    rewrite <- (lower_cells_at_Ee width base e n1 cs rhs ccl Ee). apply (cells_binop_name_fresh_lt width base e m op Hgn_e Hlt).
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgn1 : action_gen_names a1) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)))]).
    assert (Hgn2 : action_gen_names a2) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)))]).
    assert (Hcatv1 : forall v, In v (action_vars a1) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)) m')).
    assert (Hcatv2 : forall v, In v (action_vars a2) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)) m')).
    remember (action_cells width base a1) as A1 eqn:E1. destruct A1 as [na1 ca1].
    remember (action_cells width na1 a2) as A2 eqn:E2. destruct A2 as [na2 ca2]. simpl in *.
    apply (cell_prim_none (binop_name op ++ nat_suffix m) (ca1 ++ ca2)).
    intros n p w Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in (binop_name op ++ nat_suffix m) ca1); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width base a1)) = None) by (exact (IHa1 width base op m Hgn1 Hcatv1 Hlt)); rewrite <- (f_equal snd E1) in H; exact H | exact Hin] | eapply (cell_prim_None_in (binop_name op ++ nat_suffix m) ca2); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width na1 a2)) = None) by (exact (IHa2 width na1 op m Hgn2 Hcatv2 ltac:(pose proof (action_cells_counter_ge width base a1) as Hc; rewrite <- (f_equal fst E1) in Hc; cbn [fst] in Hc; lia))); rewrite <- (f_equal snd E2) in H; exact H | exact Hin]].
    intros n p ws Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW (binop_name op ++ nat_suffix m) ca1); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width base a1)) = None) by (exact (IHa1 width base op m Hgn1 Hcatv1 Hlt)); rewrite <- (f_equal snd E1) in H; exact H | exact Hin] | eapply (cell_prim_None_inW (binop_name op ++ nat_suffix m) ca2); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width na1 a2)) = None) by (exact (IHa2 width na1 op m Hgn2 Hcatv2 ltac:(pose proof (action_cells_counter_ge width base a1) as Hc; rewrite <- (f_equal fst E1) in Hc; cbn [fst] in Hc; lia))); rewrite <- (f_equal snd E2) in H; exact H | exact Hin]].

  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgnc : gen_names_not_vars c) by (apply (gen_names_not_vars_intro c); [intros v Hv; apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv)) m')]).
    assert (Hgnt : action_gen_names tb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))))]).
    assert (Hgnf : action_gen_names fb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))))]).
    assert (Hcatvt : forall v, In v (action_vars tb) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))) m')).
    assert (Hcatvf : forall v, In v (action_vars fb) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))) m')).
    assert (Hcatv_kc : forall v, In v (action_vars (KWrite "" c)) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv)) m')).
    assert (Hcatv_kstb : forall v, In v (action_vars (KSeq (KWrite "" c) tb)) -> forall m', v <> cat_name m') by (intros v Hv m'; simpl action_vars in Hv; apply in_app_iff in Hv; destruct Hv as [Hl | Hr]; [apply (Hcatv_kc v Hl m') | apply (Hcatvt v Hr m')]).
    destruct (lower_expr width base c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    remember (action_cells width nc tb) as At eqn:Et. destruct At as [nt ctb].
    remember (action_cells width nt fb) as Af eqn:Ef. destruct Af as [nf cfb]. cbn [fst snd] in *.
    apply (cell_prim_none (binop_name op ++ nat_suffix m) (ccells ++ ctb ++ cfb)).
    intros n p w Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in (binop_name op ++ nat_suffix m) ccells); [rewrite <- (lower_cells_at_Ee width base c nc gcond crhs ccells Ec); apply (cells_binop_name_fresh_lt width base c m op Hgnc Hlt) | exact Hin] | apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in (binop_name op ++ nat_suffix m) ctb); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width nc tb)) = None) by (exact (IHtb width nc op m Hgnt Hcatvt ltac:(pose proof (lower_expr_counter_ge width base c) as Hc; rewrite (f_equal fst Ec) in Hc; cbn [fst] in Hc; lia))); rewrite <- (f_equal snd Et) in H; exact H | exact Hin] | eapply (cell_prim_None_in (binop_name op ++ nat_suffix m) cfb); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width nt fb)) = None) by (exact (IHfb width nt op m Hgnf Hcatvf ltac:(pose proof (lower_expr_counter_ge width base c) as Hc; rewrite (f_equal fst Ec) in Hc; cbn [fst] in Hc; pose proof (action_cells_counter_ge width nc tb) as Ht; rewrite <- (f_equal fst Et) in Ht; cbn [fst] in Ht; lia))); rewrite <- (f_equal snd Ef) in H; exact H | exact Hin]]].
    intros n p ws Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW (binop_name op ++ nat_suffix m) ccells); [rewrite <- (lower_cells_at_Ee width base c nc gcond crhs ccells Ec); apply (cells_binop_name_fresh_lt width base c m op Hgnc Hlt) | exact Hin] | apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW (binop_name op ++ nat_suffix m) ctb); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width nc tb)) = None) by (exact (IHtb width nc op m Hgnt Hcatvt ltac:(pose proof (lower_expr_counter_ge width base c) as Hc; rewrite (f_equal fst Ec) in Hc; cbn [fst] in Hc; lia))); rewrite <- (f_equal snd Et) in H; exact H | exact Hin] | eapply (cell_prim_None_inW (binop_name op ++ nat_suffix m) cfb); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width nt fb)) = None) by (exact (IHfb width nt op m Hgnf Hcatvf ltac:(pose proof (lower_expr_counter_ge width base c) as Hc; rewrite (f_equal fst Ec) in Hc; cbn [fst] in Hc; pose proof (action_cells_counter_ge width nc tb) as Ht; rewrite <- (f_equal fst Et) in Ht; cbn [fst] in Ht; lia))); rewrite <- (f_equal snd Ef) in H; exact H | exact Hin]]].
  - simpl. reflexivity.
  - simpl. reflexivity.
  - apply (cell_prim_none (binop_name op ++ nat_suffix m) (snd (action_cells width base (KUnsupported what)))).
    intros n p w Hin. simpl in Hin. destruct Hin as [Hin | []].
    injection Hin as Hn _ _. subst n. exact (binop_unsup_neq op m what).
    intros n p ws Hin. simpl in Hin. destruct Hin as [Hin | []]. inversion Hin.
Qed.

Lemma action_cells_unop_fresh_lt : forall width base a m,
  action_gen_names a ->
  (forall v, In v (action_vars a) -> forall m, v <> cat_name m) ->
  m < base ->
  cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width base a)) = None.
Proof.
  intros width base a. revert width base.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width base m Hgn Hcatv Hlt; simpl action_cells in *. cbn [fst snd] in *.
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v Hv) | intros v Hv; apply (Hi v Hv) | intros v Hv; apply (Hu v Hv) | intros v Hv m'; apply (Hcatv v Hv m')]).
    rewrite <- (lower_cells_at_Ee width base e n1 cs rhs ccl Ee). apply (cells_unop_name_fresh_lt width base e m Hgn_e Hlt).
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v (or_intror Hv)) | intros v Hv; apply (Hi v (or_intror Hv)) | intros v Hv; apply (Hu v (or_intror Hv)) | intros v Hv m'; apply (Hcatv v (or_intror Hv) m')]).
    cbn [cell_prim]. destruct Hgn as [_ [Hi _]]. rewrite (String_eqb_neq ("inv" ++ nat_suffix m) lhs) by (intro H; apply (Hi lhs (or_introl eq_refl) m); symmetry; exact H). cbn.
    rewrite <- (lower_cells_at_Ee width base e n1 cs rhs ccl Ee). apply (cells_unop_name_fresh_lt width base e m Hgn_e Hlt).
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgn1 : action_gen_names a1) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)))]).
    assert (Hgn2 : action_gen_names a2) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)))]).
    assert (Hcatv1 : forall v, In v (action_vars a1) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)) m')).
    assert (Hcatv2 : forall v, In v (action_vars a2) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)) m')).
    remember (action_cells width base a1) as A1 eqn:E1. destruct A1 as [na1 ca1].
    remember (action_cells width na1 a2) as A2 eqn:E2. destruct A2 as [na2 ca2]. simpl.
    apply (cell_prim_none ("inv" ++ nat_suffix m) (ca1 ++ ca2)).
    intros n p w Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in ("inv" ++ nat_suffix m) ca1); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width base a1)) = None) by (exact (IHa1 width base m Hgn1 Hcatv1 Hlt)); rewrite <- (f_equal snd E1) in H; exact H | exact Hin] | eapply (cell_prim_None_in ("inv" ++ nat_suffix m) ca2); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width na1 a2)) = None) by (exact (IHa2 width na1 m Hgn2 Hcatv2 ltac:(pose proof (action_cells_counter_ge width base a1) as Hc; rewrite <- (f_equal fst E1) in Hc; cbn [fst] in Hc; lia))); rewrite <- (f_equal snd E2) in H; exact H | exact Hin]].
    intros n p ws Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW ("inv" ++ nat_suffix m) ca1); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width base a1)) = None) by (exact (IHa1 width base m Hgn1 Hcatv1 Hlt)); rewrite <- (f_equal snd E1) in H; exact H | exact Hin] | eapply (cell_prim_None_inW ("inv" ++ nat_suffix m) ca2); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width na1 a2)) = None) by (exact (IHa2 width na1 m Hgn2 Hcatv2 ltac:(pose proof (action_cells_counter_ge width base a1) as Hc; rewrite <- (f_equal fst E1) in Hc; cbn [fst] in Hc; lia))); rewrite <- (f_equal snd E2) in H; exact H | exact Hin]].
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgnc : gen_names_not_vars c) by (apply (gen_names_not_vars_intro c); [intros v Hv; apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv)) m')]).
    assert (Hgnt : action_gen_names tb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))))]).
    assert (Hgnf : action_gen_names fb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))))]).
    assert (Hcatvt : forall v, In v (action_vars tb) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))) m')).
    assert (Hcatvf : forall v, In v (action_vars fb) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))) m')).
    destruct (lower_expr width base c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    remember (action_cells width nc tb) as At eqn:Et. destruct At as [nt ctb].
    remember (action_cells width nt fb) as Af eqn:Ef. destruct Af as [nf cfb]. cbn [fst snd].
    apply (cell_prim_none ("inv" ++ nat_suffix m) (ccells ++ ctb ++ cfb)).
    intros n p w Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in ("inv" ++ nat_suffix m) ccells); [rewrite <- (lower_cells_at_Ee width base c nc gcond crhs ccells Ec); apply (cells_unop_name_fresh_lt width base c m Hgnc Hlt) | exact Hin] | apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in ("inv" ++ nat_suffix m) ctb); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width nc tb)) = None) by (exact (IHtb width nc m Hgnt Hcatvt ltac:(pose proof (lower_expr_counter_ge width base c) as Hc; rewrite (f_equal fst Ec) in Hc; cbn [fst] in Hc; lia))); rewrite <- (f_equal snd Et) in H; exact H | exact Hin] | eapply (cell_prim_None_in ("inv" ++ nat_suffix m) cfb); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width nt fb)) = None) by (exact (IHfb width nt m Hgnf Hcatvf ltac:(pose proof (lower_expr_counter_ge width base c) as Hc; rewrite (f_equal fst Ec) in Hc; cbn [fst] in Hc; pose proof (action_cells_counter_ge width nc tb) as Ht; rewrite <- (f_equal fst Et) in Ht; cbn [fst] in Ht; lia))); rewrite <- (f_equal snd Ef) in H; exact H | exact Hin]]].
    intros n p ws Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW ("inv" ++ nat_suffix m) ccells); [rewrite <- (lower_cells_at_Ee width base c nc gcond crhs ccells Ec); apply (cells_unop_name_fresh_lt width base c m Hgnc Hlt) | exact Hin] | apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW ("inv" ++ nat_suffix m) ctb); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width nc tb)) = None) by (exact (IHtb width nc m Hgnt Hcatvt ltac:(pose proof (lower_expr_counter_ge width base c) as Hc; rewrite (f_equal fst Ec) in Hc; cbn [fst] in Hc; lia))); rewrite <- (f_equal snd Et) in H; exact H | exact Hin] | eapply (cell_prim_None_inW ("inv" ++ nat_suffix m) cfb); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width nt fb)) = None) by (exact (IHfb width nt m Hgnf Hcatvf ltac:(pose proof (lower_expr_counter_ge width base c) as Hc; rewrite (f_equal fst Ec) in Hc; cbn [fst] in Hc; pose proof (action_cells_counter_ge width nc tb) as Ht; rewrite <- (f_equal fst Et) in Ht; cbn [fst] in Ht; lia))); rewrite <- (f_equal snd Ef) in H; exact H | exact Hin]]].
  - simpl. reflexivity.
  - simpl. reflexivity.
  - apply (cell_prim_none ("inv" ++ nat_suffix m) (snd (action_cells width base (KUnsupported what)))).
    intros n p w Hin. simpl in Hin. destruct Hin as [Hin | []].
    injection Hin as Hn _ _. subst n. exact (unop_unsup_neq m what).
    intros n p ws Hin. simpl in Hin. destruct Hin as [Hin | []]. inversion Hin.
Qed.

Lemma action_cells_cat_fresh_lt : forall width base a m,
  action_gen_names a ->
  (forall v, In v (action_vars a) -> forall m', cat_name m' <> v) ->
  m < base ->
  cell_prim (cat_name m) (snd (action_cells width base a)) = None.
Proof.
  intros width base a. revert width base.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width base m Hgn Hcatv Hlt; simpl action_cells in *. cbn [fst snd] in *.
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v Hv) | intros v Hv; apply (Hi v Hv) | intros v Hv; apply (Hu v Hv) | intros v Hv m'; intro H; apply (Hcatv v Hv m'); symmetry; exact H]).
    rewrite <- (lower_cells_at_Ee width base e n1 cs rhs ccl Ee). apply (cells_cat_name_fresh_lt width base e m Hgn_e Hlt).
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v (or_intror Hv)) | intros v Hv; apply (Hi v (or_intror Hv)) | intros v Hv; apply (Hu v (or_intror Hv)) | intros v Hv m'; intro H; apply (Hcatv v (or_intror Hv) m'); symmetry; exact H]).
    cbn [cell_prim]. rewrite (String_eqb_neq (cat_name m) lhs) by (intro H; apply (Hcatv lhs (or_introl eq_refl) m); exact H). cbn.
    rewrite <- (lower_cells_at_Ee width base e n1 cs rhs ccl Ee). apply (cells_cat_name_fresh_lt width base e m Hgn_e Hlt).
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgn1 : action_gen_names a1) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)))]).
    assert (Hgn2 : action_gen_names a2) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)))]).
    assert (Hcatv1 : forall v, In v (action_vars a1) -> forall m', cat_name m' <> v) by (intros v Hv m'; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)) m')).
    assert (Hcatv2 : forall v, In v (action_vars a2) -> forall m', cat_name m' <> v) by (intros v Hv m'; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)) m')).
    remember (action_cells width base a1) as A1 eqn:E1. destruct A1 as [na1 ca1].
    remember (action_cells width na1 a2) as A2 eqn:E2. destruct A2 as [na2 ca2]. simpl in *.
    apply (cell_prim_none (cat_name m) (ca1 ++ ca2)).
    intros n p w Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in (cat_name m) ca1); [assert (H : cell_prim (cat_name m) (snd (action_cells width base a1)) = None) by (exact (IHa1 width base m Hgn1 Hcatv1 Hlt)); rewrite <- (f_equal snd E1) in H; exact H | exact Hin] | eapply (cell_prim_None_in (cat_name m) ca2); [assert (H : cell_prim (cat_name m) (snd (action_cells width na1 a2)) = None) by (exact (IHa2 width na1 m Hgn2 Hcatv2 ltac:(pose proof (action_cells_counter_ge width base a1) as Hc; rewrite <- (f_equal fst E1) in Hc; cbn [fst] in Hc; lia))); rewrite <- (f_equal snd E2) in H; exact H | exact Hin]].
    intros n p ws Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW (cat_name m) ca1); [assert (H : cell_prim (cat_name m) (snd (action_cells width base a1)) = None) by (exact (IHa1 width base m Hgn1 Hcatv1 Hlt)); rewrite <- (f_equal snd E1) in H; exact H | exact Hin] | eapply (cell_prim_None_inW (cat_name m) ca2); [assert (H : cell_prim (cat_name m) (snd (action_cells width na1 a2)) = None) by (exact (IHa2 width na1 m Hgn2 Hcatv2 ltac:(pose proof (action_cells_counter_ge width base a1) as Hc; rewrite <- (f_equal fst E1) in Hc; cbn [fst] in Hc; lia))); rewrite <- (f_equal snd E2) in H; exact H | exact Hin]].
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgnc : gen_names_not_vars c) by (apply (gen_names_not_vars_intro c); [intros v Hv; apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv m'; intro H; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv)) m'); symmetry; exact H]).
    assert (Hgnt : action_gen_names tb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))))]).
    assert (Hgnf : action_gen_names fb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))))]).
    assert (Hcatvt : forall v, In v (action_vars tb) -> forall m', cat_name m' <> v) by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))) m')).
    assert (Hcatvf : forall v, In v (action_vars fb) -> forall m', cat_name m' <> v) by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))) m')).
    destruct (lower_expr width base c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    remember (action_cells width nc tb) as At eqn:Et. destruct At as [nt ctb].
    remember (action_cells width nt fb) as Af eqn:Ef. destruct Af as [nf cfb]. cbn [fst snd] in *.
    apply (cell_prim_none (cat_name m) (ccells ++ ctb ++ cfb)).
    intros n p w Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in (cat_name m) ccells); [rewrite <- (lower_cells_at_Ee width base c nc gcond crhs ccells Ec); apply (cells_cat_name_fresh_lt width base c m Hgnc Hlt) | exact Hin] | apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in (cat_name m) ctb); [assert (H : cell_prim (cat_name m) (snd (action_cells width nc tb)) = None) by (exact (IHtb width nc m Hgnt Hcatvt ltac:(pose proof (lower_expr_counter_ge width base c) as Hc; rewrite (f_equal fst Ec) in Hc; cbn [fst] in Hc; lia))); rewrite <- (f_equal snd Et) in H; exact H | exact Hin] | eapply (cell_prim_None_in (cat_name m) cfb); [assert (H : cell_prim (cat_name m) (snd (action_cells width nt fb)) = None) by (exact (IHfb width nt m Hgnf Hcatvf ltac:(pose proof (lower_expr_counter_ge width base c) as Hc; rewrite (f_equal fst Ec) in Hc; cbn [fst] in Hc; pose proof (action_cells_counter_ge width nc tb) as Ht; rewrite <- (f_equal fst Et) in Ht; cbn [fst] in Ht; lia))); rewrite <- (f_equal snd Ef) in H; exact H | exact Hin]]].
    intros n p ws Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW (cat_name m) ccells); [rewrite <- (lower_cells_at_Ee width base c nc gcond crhs ccells Ec); apply (cells_cat_name_fresh_lt width base c m Hgnc Hlt) | exact Hin] | apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW (cat_name m) ctb); [assert (H : cell_prim (cat_name m) (snd (action_cells width nc tb)) = None) by (exact (IHtb width nc m Hgnt Hcatvt ltac:(pose proof (lower_expr_counter_ge width base c) as Hc; rewrite (f_equal fst Ec) in Hc; cbn [fst] in Hc; lia))); rewrite <- (f_equal snd Et) in H; exact H | exact Hin] | eapply (cell_prim_None_inW (cat_name m) cfb); [assert (H : cell_prim (cat_name m) (snd (action_cells width nt fb)) = None) by (exact (IHfb width nt m Hgnf Hcatvf ltac:(pose proof (lower_expr_counter_ge width base c) as Hc; rewrite (f_equal fst Ec) in Hc; cbn [fst] in Hc; pose proof (action_cells_counter_ge width nc tb) as Ht; rewrite <- (f_equal fst Et) in Ht; cbn [fst] in Ht; lia))); rewrite <- (f_equal snd Ef) in H; exact H | exact Hin]]].
  - simpl. reflexivity.
  - simpl. reflexivity.
  - apply (cell_prim_none (cat_name m) (snd (action_cells width base (KUnsupported what)))).
    intros n p w Hin. simpl in Hin. destruct Hin as [Hin | []].
    injection Hin as Hn _ _. subst n. exact (cat_unsup_neq m what).
    intros n p ws Hin. simpl in Hin. destruct Hin as [Hin | []]. inversion Hin.
Qed.

Lemma cells_fresh_lower_cells : forall width n e n' a2,
  action_gen_names a2 ->
  (forall v, In v (action_vars a2) -> forall m, v <> cat_name m) ->
  fst (lower_expr width n e) <= n' ->
  cells_fresh width n e (snd (action_cells width n' a2)).
Proof.
  intros width n e. revert width n.
  induction e as [v | vv | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e0 IHe | mem addr IHaddr | what]; intros width n n' a2 Hgn Hcatv Hge; cbn [cells_fresh].
  - exact I. - exact I. - exact I. - exact I.
  - destruct (lower_expr width (S n) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    assert (Hn : n < n') by (pose proof (lower_expr_counter_gt_S_binop width n op l r); lia).
    split.
    + apply (action_cells_binop_fresh_lt width n' a2 op n Hgn Hcatv Hn).
    + split.
      * apply (IHl width (S n) n' a2 Hgn Hcatv). cbn [lower_expr fst snd] in Hge. rewrite El, Er in Hge. cbn [fst snd] in Hge. pose proof (lower_expr_counter_ge width n1 r) as Hc. rewrite (f_equal fst Er) in Hc. cbn [fst] in Hc. transitivity n2; [rewrite (f_equal fst El); cbn [fst]; exact Hc | exact Hge].
      * apply (IHr width n1 n' a2 Hgn Hcatv). cbn [lower_expr fst snd] in Hge. rewrite El, Er in Hge. cbn [fst snd] in Hge. rewrite (f_equal fst Er); cbn [fst]; exact Hge.
  - destruct (lower_expr width (S (S (S n))) l) as [n1 [[cl rl] ccl]] eqn:El.
    destruct (lower_expr width n1 r) as [n2 [[cr rr] ccr]] eqn:Er.
    assert (Hge2 : n2 <= n') by (cbn [lower_expr fst snd] in Hge; rewrite El, Er in Hge; cbn [fst snd] in Hge; exact Hge).
    assert (Hc1 : S (S (S n)) <= n1) by (pose proof (lower_expr_counter_ge width (S (S (S n))) l) as Hc; rewrite (f_equal fst El) in Hc; cbn [fst] in Hc; exact Hc).
    assert (Hc2 : n1 <= n2) by (pose proof (lower_expr_counter_ge width n1 r) as Hc; rewrite (f_equal fst Er) in Hc; cbn [fst] in Hc; exact Hc).
    assert (Hn : n < n') by lia.
    assert (Hn1 : S n < n') by lia.
    assert (Hn2 : S (S n) < n') by lia.
    split.
    + apply (action_cells_cat_fresh_lt width n' a2 n Hgn (fun v Hv m' H => Hcatv v Hv m' (eq_sym H)) Hn).
    + split.
      * apply (action_cells_cat_fresh_lt width n' a2 (S n) Hgn (fun v Hv m' H => Hcatv v Hv m' (eq_sym H)) Hn1).
      * split.
        -- apply (action_cells_cat_fresh_lt width n' a2 (S (S n)) Hgn (fun v Hv m' H => Hcatv v Hv m' (eq_sym H)) Hn2).
        -- split.
           ++ apply (IHl width (S (S (S n))) n' a2 Hgn Hcatv). cbn [lower_expr fst snd] in Hge. rewrite El, Er in Hge. cbn [fst snd] in Hge. pose proof (lower_expr_counter_ge width n1 r) as Hc. rewrite (f_equal fst Er) in Hc. cbn [fst] in Hc. transitivity n2; [rewrite (f_equal fst El); cbn [fst]; exact Hc | exact Hge].
           ++ apply (IHr width n1 n' a2 Hgn Hcatv). cbn [lower_expr fst snd] in Hge. rewrite El, Er in Hge. cbn [fst snd] in Hge. rewrite (f_equal fst Er); cbn [fst]; exact Hge.
  - destruct (lower_expr width (S n) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    assert (Hlt : n < n') by (pose proof (lower_expr_counter_ge width (S n) e) as Hcg; rewrite Ee in Hcg; cbn [fst] in Hcg; cbn [lower_expr fst snd] in Hge; rewrite Ee in Hge; cbn [fst] in Hge; lia).
    split.
    + apply (action_cells_cat_fresh_lt width n' a2 n Hgn (fun v Hv m' H => Hcatv v Hv m' (eq_sym H)) Hlt).
    + apply (IHe width (S n) n' a2 Hgn Hcatv). rewrite Ee; simpl. cbn [lower_expr fst snd] in Hge. rewrite Ee in Hge. cbn [fst snd] in Hge. exact Hge.
  - destruct (lower_expr width (S n) e) as [n1 [[cs rhs] ccs]] eqn:Ee.
    assert (Hlt : n < n') by (pose proof (lower_expr_counter_ge width (S n) e) as Hcg; rewrite Ee in Hcg; cbn [fst] in Hcg; cbn [lower_expr fst snd] in Hge; rewrite Ee in Hge; cbn [fst] in Hge; lia).
    split.
    + apply (action_cells_cat_fresh_lt width n' a2 n Hgn (fun v Hv m' H => Hcatv v Hv m' (eq_sym H)) Hlt).
    + apply (IHe width (S n) n' a2 Hgn Hcatv). rewrite Ee; simpl. cbn [lower_expr fst snd] in Hge. rewrite Ee in Hge. cbn [fst snd] in Hge. exact Hge.
  - destruct (lower_expr width (S n) e0) as [n1 [[cs rhs] ccs]] eqn:Ee.
    assert (Hlt : n < n') by (change (S n <= n'); transitivity (fst (lower_expr width n (KUnop op e0))); [exact (lower_expr_counter_gt_S_unop width n op e0) | exact Hge]).
    split.
    + apply (action_cells_unop_fresh_lt width n' a2 n Hgn Hcatv Hlt).
    + apply (IHe width (S n) n' a2 Hgn Hcatv). rewrite Ee; simpl. cbn [lower_expr fst snd] in Hge. rewrite Ee in Hge. cbn [fst snd] in Hge. exact Hge.
  - exact I.
  - exact I.
Qed.

Lemma action_cells_fresh_lower_cells : forall width n gname a1 a2 n1,
  fst (lower_action width n gname a1) <= n1 ->
  action_gen_names a2 ->
  (forall v, In v (action_vars a2) -> forall m, v <> cat_name m) ->
  action_cells_fresh width n gname a1 (snd (action_cells width n1 a2)).
Proof.
  intros width n gname a1. revert width n gname.
  induction a1 as [reg e | lhs e | x IHa1 y IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname a2 n1 Hge Hgn Hcatv; cbn [action_cells_fresh lower_action fst snd].
  - destruct (lower_expr width n e) as [ne [[cs rhs] ccl]] eqn:Ee. cbn [lower_action fst snd] in Hge. rewrite Ee in Hge. cbn [fst snd] in Hge. apply (cells_fresh_lower_cells width n e n1 a2 Hgn Hcatv). rewrite (f_equal fst Ee). cbn [fst]. exact Hge.
  - destruct (lower_expr width n e) as [ne [[cs rhs] ccl]] eqn:Ee. cbn [lower_action fst snd] in Hge. rewrite Ee in Hge. cbn [fst snd] in Hge. apply (cells_fresh_lower_cells width n e n1 a2 Hgn Hcatv). rewrite (f_equal fst Ee). cbn [fst]. exact Hge.
  - destruct (lower_action width n (gname ++ "a") x) as [n1x [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1x (gname ++ "b") y) as [n2y [[w2 g2] c2]] eqn:Ey. cbn [fst snd].
    cbn [lower_action fst snd] in Hge. rewrite Ea1, Ey in Hge. cbn [fst snd] in Hge.
    split.
    + apply (IHa1 width n (gname ++ "a") a2 n1). rewrite (f_equal fst Ea1). cbn [fst]. transitivity n2y; [pose proof (lower_action_counter_ge width n1x (gname ++ "b") y) as Hc; rewrite (f_equal fst Ey) in Hc; cbn [fst] in Hc; exact Hc | exact Hge]. exact Hgn. exact Hcatv.
    + apply (IHa2 width n1x (gname ++ "b") a2 n1). rewrite (f_equal fst Ey). cbn [fst]. exact Hge. exact Hgn. exact Hcatv.
  - destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
    cbn [lower_action fst snd] in Hge. rewrite Ec, Et, Ef in Hge. cbn [fst snd] in Hge.
    split.
    + apply (cells_fresh_lower_cells width n c n1 a2 Hgn Hcatv).
      transitivity (fst (lower_action width nc (gname ++ "t") tb)); [rewrite Ec; simpl; apply (lower_action_counter_ge width nc (gname ++ "t") tb) | rewrite Et; simpl; transitivity (fst (lower_action width nt (gname ++ "f") fb)); [apply (lower_action_counter_ge width nt (gname ++ "f") fb) | rewrite Ef; simpl; exact Hge]].
    + split.
      * apply (IHtb width nc (gname ++ "t") a2 n1); [rewrite Et; simpl; transitivity (fst (lower_action width nt (gname ++ "f") fb)); [apply (lower_action_counter_ge width nt (gname ++ "f") fb) | rewrite Ef; simpl; exact Hge] | exact Hgn | exact Hcatv].
      * rewrite Et; cbn [fst]. apply (IHfb width nt (gname ++ "f") a2 n1); [rewrite Ef; simpl; exact Hge | exact Hgn | exact Hcatv].
  - exact I.
  - exact I.
  - exact I.
Qed.

Lemma action_cells_ok_app_right : forall width a n gname cells1 cells2,
  action_cells_ok width a n gname cells1 -> action_cells_ok width a n gname (cells1 ++ cells2).
Proof.
  intros width a. revert width.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname cells1 cells2 H; cbn [action_cells_ok] in *.
  - apply (cells_ok_app_right width e n cells1 cells2 H).
  - apply (cells_ok_app_right width e n cells1 cells2 H).
  - destruct H as [H1 H2]. split; [apply (IHa1 width n (gname ++ "a") cells1 cells2 H1) | apply (IHa2 width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") cells1 cells2 H2)].
  - destruct H as [Hc [Ht Hf]]. split; [apply (cells_ok_app_right width c n cells1 cells2 Hc) | split; [apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") cells1 cells2 Ht) | apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") cells1 cells2 Hf)]].
  - exact H.
  - exact H.
  - exact H.
Qed.

Lemma action_cells_ok_app_left : forall width a n gname cells1 cells2,
  action_cells_fresh width n gname a cells1 -> action_cells_ok width a n gname cells2 -> action_cells_ok width a n gname (cells1 ++ cells2).
Proof.
  intros width a. revert width.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname cells1 cells2 Hf H; cbn [action_cells_ok action_cells_fresh] in *.
  - apply (cells_ok_app_left width e n cells1 cells2 Hf H).
  - apply (cells_ok_app_left width e n cells1 cells2 Hf H).
  - destruct Hf as [Hf1 Hf2]. destruct H as [H1 H2]. split; [apply (IHa1 width n (gname ++ "a") cells1 cells2 Hf1 H1) | apply (IHa2 width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") cells1 cells2 Hf2 H2)].
  - destruct Hf as [Hfc [Hft Hff]]. destruct H as [Hc [Ht Hf]]. split; [apply (cells_ok_app_left width c n cells1 cells2 Hfc Hc) | split; [apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") cells1 cells2 Hft Ht) | apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") cells1 cells2 Hff Hf)]].
  - exact H.
  - exact H.
  - exact H.
Qed.

Lemma cells_fresh_singleton : forall width n e lhs,
  gen_names_not_vars e -> not_binop_name lhs -> not_unop_name lhs -> (forall what, lhs <> "__UNSUPPORTED__" ++ what) ->
  (forall m, lhs <> cat_name m) ->
  cells_fresh width n e (cons (calyx_Cell lhs "std_wire" width) nil).
Proof.
  intros width n e. revert width n.
  induction e as [v | vv | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e IHe | mem addr IHaddr | what]; intros width n lhs Hgn Hb Hu Hsu Hcat; cbn [cells_fresh].
  - exact I. - exact I. - exact I. - exact I.
  - split.
    + cbn [cell_prim]. rewrite (String_eqb_neq (binop_name op ++ nat_suffix n) lhs) by (intro H; apply (Hb op n); symmetry; exact H). cbn. reflexivity.
    + split; [apply (IHl width (S n) lhs (gen_vars_left op l r Hgn) Hb Hu Hsu Hcat) | apply (IHr width (fst (lower_expr width (S n) l)) lhs (gen_vars_right op l r Hgn) Hb Hu Hsu Hcat)].
  - split.
    + cbn [cell_prim]. rewrite (String_eqb_neq (cat_name n) lhs) by (intro H; apply (Hcat n); symmetry; exact H). cbn. reflexivity.
    + split.
      * cbn [cell_prim]. rewrite (String_eqb_neq (cat_name (S n)) lhs) by (intro H; apply (Hcat (S n)); symmetry; exact H). cbn. reflexivity.
      * split.
        -- cbn [cell_prim]. rewrite (String_eqb_neq (cat_name (S (S n))) lhs) by (intro H; apply (Hcat (S (S n))); symmetry; exact H). cbn. reflexivity.
        -- split; [apply (IHl width (S (S (S n))) lhs (gen_vars_left_cat sz2 l r Hgn) Hb Hu Hsu Hcat) | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) lhs (gen_vars_right_cat sz2 l r Hgn) Hb Hu Hsu Hcat)].
  - split.
    + cbn [cell_prim]. rewrite (String_eqb_neq (cat_name n) lhs) by (intro H; apply (Hcat n); symmetry; exact H). cbn. reflexivity.
    + apply (IHe width (S n) lhs (gen_vars_pad sz e Hgn) Hb Hu Hsu Hcat).
  - split.
    + cbn [cell_prim]. rewrite (String_eqb_neq (cat_name n) lhs) by (intro H; apply (Hcat n); symmetry; exact H). cbn. reflexivity.
    + apply (IHe width (S n) lhs (gen_vars_sext sz e Hgn) Hb Hu Hsu Hcat).
  - split.
    + cbn [cell_prim]. rewrite (String_eqb_neq ("inv" ++ nat_suffix n) lhs) by (intro H; apply (Hu n); symmetry; exact H). cbn. reflexivity.
    + apply (IHe width (S n) lhs (gen_vars_unop op e Hgn) Hb Hu Hsu Hcat).
  - exact I.
  - exact I.
Qed.





Lemma action_cells_counter_le_seq_l : forall width n a1 a2,
  fst (action_cells width n a1) <= fst (action_cells width n (KSeq a1 a2)).
Proof.
  intros. rewrite (action_cells_counter_eq width n ("x" ++ "a") a1), (action_cells_counter_eq width n "x" (KSeq a1 a2)).
  cbn [lower_action]. destruct (lower_action width n ("x" ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
  destruct (lower_action width n1 ("x" ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd].
  pose proof (lower_action_counter_ge width n1 ("x" ++ "b") a2) as Hg. rewrite (f_equal fst Ea2) in Hg. cbn [fst] in Hg. exact Hg.
Qed.

Lemma action_cells_counter_eq_seq_r : forall width n a1 a2,
  fst (action_cells width (fst (action_cells width n a1)) a2) = fst (action_cells width n (KSeq a1 a2)).
Proof.
  intros. rewrite (action_cells_counter_eq width n "x" (KSeq a1 a2)).
  rewrite (action_cells_counter_eq width (fst (action_cells width n a1)) ("x" ++ "b") a2).
  rewrite (action_cells_counter_eq width n ("x" ++ "a") a1).
  cbn [lower_action]. destruct (lower_action width n ("x" ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
  destruct (lower_action width n1 ("x" ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2. cbn [fst snd]. rewrite (f_equal fst Ea2). cbn [fst]. reflexivity.
Qed.

Lemma action_cells_counter_le_if_t : forall width n c tb fb,
  fst (action_cells width (fst (lower_expr width n c)) tb) <= fst (action_cells width n (KIf c tb fb)).
Proof.
  intros. rewrite (action_cells_counter_eq width (fst (lower_expr width n c)) ("x" ++ "t") tb), (action_cells_counter_eq width n "x" (KIf c tb fb)).
  cbn [lower_action]. destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
  destruct (lower_action width nc ("x" ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
  destruct (lower_action width nt ("x" ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
  pose proof (lower_action_counter_ge width nt ("x" ++ "f") fb) as Hg. rewrite (f_equal fst Ef) in Hg. cbn [fst] in Hg. rewrite (f_equal fst Et). cbn [fst]. exact Hg.
Qed.

Lemma action_cells_counter_eq_if_f : forall width n c tb fb,
  fst (action_cells width (fst (action_cells width (fst (lower_expr width n c)) tb)) fb) = fst (action_cells width n (KIf c tb fb)).
Proof.
  intros. rewrite (action_cells_counter_eq width n "x" (KIf c tb fb)).
  rewrite (action_cells_counter_eq width (fst (action_cells width (fst (lower_expr width n c)) tb)) ("x" ++ "f") fb).
  rewrite (action_cells_counter_eq width (fst (lower_expr width n c)) ("x" ++ "t") tb).
  cbn [lower_action]. destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
  destruct (lower_action width nc ("x" ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
  destruct (lower_action width nt ("x" ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd]. rewrite (f_equal fst Et). cbn [fst]. rewrite (f_equal fst Ef). cbn [fst]. reflexivity.
Qed.







Lemma action_cells_counter_le_if_c : forall width base c tb fb,
  fst (lower_expr width base c) <= fst (action_cells width base (KIf c tb fb)).
Proof.
  intros. rewrite (action_cells_counter_eq width base "x" (KIf c tb fb)).
  cbn [lower_action]. destruct (lower_expr width base c) as [nc [[gcond crhs] ccells]] eqn:Ec.
  destruct (lower_action width nc ("x" ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
  destruct (lower_action width nt ("x" ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef. cbn [fst snd].
  transitivity nt.
  - pose proof (lower_action_counter_ge width nc ("x" ++ "t") tb) as H. rewrite (f_equal fst Et) in H. cbn [fst] in H. exact H.
  - pose proof (lower_action_counter_ge width nt ("x" ++ "f") fb) as H. rewrite (f_equal fst Ef) in H. cbn [fst] in H. exact H.
Qed.

Lemma action_cells_binop_fresh_ge : forall width base a op m,
  action_gen_names a ->
  (forall v, In v (action_vars a) -> forall m, v <> cat_name m) ->
  fst (action_cells width base a) <= m ->
  cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width base a)) = None.
Proof.
  intros width base a. revert width base.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width base op m Hgn Hcatv Hge; simpl action_cells in *. cbn [fst snd] in *.
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v Hv) | intros v Hv; apply (Hi v Hv) | intros v Hv; apply (Hu v Hv) | intros v Hv m'; apply (Hcatv v Hv m')]).
    rewrite <- (lower_cells_at_Ee width base e n1 cs rhs ccl Ee). apply (cells_binop_name_fresh width base e m op Hgn_e). rewrite (f_equal fst Ee). cbn [fst]. exact Hge.
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v (or_intror Hv)) | intros v Hv; apply (Hi v (or_intror Hv)) | intros v Hv; apply (Hu v (or_intror Hv)) | intros v Hv m'; apply (Hcatv v (or_intror Hv) m')]).
    cbn [cell_prim]. destruct Hgn as [Hb _]. rewrite (String_eqb_neq (binop_name op ++ nat_suffix m) lhs) by (intro H; apply (Hb lhs (or_introl eq_refl) op m); symmetry; exact H). cbn.
    rewrite <- (lower_cells_at_Ee width base e n1 cs rhs ccl Ee). apply (cells_binop_name_fresh width base e m op Hgn_e). rewrite (f_equal fst Ee). cbn [fst]. exact Hge.
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgn1 : action_gen_names a1) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)))]).
    assert (Hgn2 : action_gen_names a2) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)))]).
    assert (Hcatv1 : forall v, In v (action_vars a1) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)) m')).
    assert (Hcatv2 : forall v, In v (action_vars a2) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)) m')).
    remember (action_cells width base a1) as A1 eqn:E1. destruct A1 as [na1 ca1].
    remember (action_cells width na1 a2) as A2 eqn:E2. destruct A2 as [na2 ca2]. simpl in *.
    assert (Ha1 : fst (action_cells width base a1) <= m) by (transitivity (fst (action_cells width base (KSeq a1 a2))); [apply (action_cells_counter_le_seq_l width base a1 a2) | transitivity na2; [rewrite <- (action_cells_counter_eq_seq_r width base a1 a2); pose proof (f_equal fst E1) as Hf1; cbn [fst] in Hf1; rewrite <- Hf1; pose proof (f_equal fst E2) as Hf2; cbn [fst] in Hf2; rewrite <- Hf2; reflexivity | exact Hge]]).
    assert (Ha2 : fst (action_cells width na1 a2) <= m) by (pose proof (f_equal fst E2) as Hf2; cbn [fst] in Hf2; rewrite <- Hf2; exact Hge).
    apply (cell_prim_none (binop_name op ++ nat_suffix m) (ca1 ++ ca2)).
    intros n p w Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in (binop_name op ++ nat_suffix m) ca1); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width base a1)) = None) by (exact (IHa1 width base op m Hgn1 Hcatv1 Ha1)); rewrite <- (f_equal snd E1) in H; exact H | exact Hin] | eapply (cell_prim_None_in (binop_name op ++ nat_suffix m) ca2); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width na1 a2)) = None) by (exact (IHa2 width na1 op m Hgn2 Hcatv2 Ha2)); rewrite <- (f_equal snd E2) in H; exact H | exact Hin]].
    intros n p ws Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW (binop_name op ++ nat_suffix m) ca1); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width base a1)) = None) by (exact (IHa1 width base op m Hgn1 Hcatv1 Ha1)); rewrite <- (f_equal snd E1) in H; exact H | exact Hin] | eapply (cell_prim_None_inW (binop_name op ++ nat_suffix m) ca2); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width na1 a2)) = None) by (exact (IHa2 width na1 op m Hgn2 Hcatv2 Ha2)); rewrite <- (f_equal snd E2) in H; exact H | exact Hin]].
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgnc : gen_names_not_vars c) by (apply (gen_names_not_vars_intro c); [intros v Hv; apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv)) m')]).
    assert (Hgnt : action_gen_names tb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))))]).
    assert (Hgnf : action_gen_names fb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))))]).
    assert (Hcatvt : forall v, In v (action_vars tb) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))) m')).
    assert (Hcatvf : forall v, In v (action_vars fb) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))) m')).
    destruct (lower_expr width base c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    remember (action_cells width nc tb) as At eqn:Et. destruct At as [nt ctb].
    remember (action_cells width nt fb) as Af eqn:Ef. destruct Af as [nf cfb]. cbn [fst snd] in *.
    assert (Htb_bound : fst (action_cells width nc tb) <= m).
    { transitivity (fst (action_cells width base (KIf c tb fb))).
      - pose proof (action_cells_counter_le_if_t width base c tb fb) as Hle. rewrite (f_equal fst Ec) in Hle. cbn [fst] in Hle. exact Hle.
      - transitivity nf.
        + rewrite <- (action_cells_counter_eq_if_f width base c tb fb). pose proof (f_equal fst Ec) as Hfc; cbn [fst] in Hfc; rewrite Hfc. pose proof (f_equal fst Et) as Hft; cbn [fst] in Hft; rewrite <- Hft. pose proof (f_equal fst Ef) as Hff; cbn [fst] in Hff; rewrite <- Hff. reflexivity.
        + exact Hge. }
    assert (Hfb_bound : fst (action_cells width nt fb) <= m) by (pose proof (f_equal fst Ef) as Hff; cbn [fst] in Hff; rewrite <- Hff; exact Hge).
    assert (Hc_bound : fst (lower_expr width base c) <= m).
    { transitivity (fst (action_cells width base (KIf c tb fb))).
      - apply (action_cells_counter_le_if_c width base c tb fb).
      - transitivity nf.
        + rewrite <- (action_cells_counter_eq_if_f width base c tb fb). pose proof (f_equal fst Ec) as Hfc; cbn [fst] in Hfc; rewrite Hfc. pose proof (f_equal fst Et) as Hft; cbn [fst] in Hft; rewrite <- Hft. pose proof (f_equal fst Ef) as Hff; cbn [fst] in Hff; rewrite <- Hff. reflexivity.
        + exact Hge. }
    apply (cell_prim_none (binop_name op ++ nat_suffix m) (ccells ++ ctb ++ cfb)).
    intros n p w Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in (binop_name op ++ nat_suffix m) ccells); [rewrite <- (lower_cells_at_Ee width base c nc gcond crhs ccells Ec); apply (cells_binop_name_fresh width base c m op Hgnc Hc_bound) | exact Hin] | apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in (binop_name op ++ nat_suffix m) ctb); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width nc tb)) = None) by (exact (IHtb width nc op m Hgnt Hcatvt Htb_bound)); rewrite <- (f_equal snd Et) in H; exact H | exact Hin] | eapply (cell_prim_None_in (binop_name op ++ nat_suffix m) cfb); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width nt fb)) = None) by (exact (IHfb width nt op m Hgnf Hcatvf Hfb_bound)); rewrite <- (f_equal snd Ef) in H; exact H | exact Hin]]].
    intros n p ws Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW (binop_name op ++ nat_suffix m) ccells); [rewrite <- (lower_cells_at_Ee width base c nc gcond crhs ccells Ec); apply (cells_binop_name_fresh width base c m op Hgnc Hc_bound) | exact Hin] | apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW (binop_name op ++ nat_suffix m) ctb); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width nc tb)) = None) by (exact (IHtb width nc op m Hgnt Hcatvt Htb_bound)); rewrite <- (f_equal snd Et) in H; exact H | exact Hin] | eapply (cell_prim_None_inW (binop_name op ++ nat_suffix m) cfb); [assert (H : cell_prim (binop_name op ++ nat_suffix m) (snd (action_cells width nt fb)) = None) by (exact (IHfb width nt op m Hgnf Hcatvf Hfb_bound)); rewrite <- (f_equal snd Ef) in H; exact H | exact Hin]]].
  - simpl. reflexivity.
  - simpl. reflexivity.
  - apply (cell_prim_none (binop_name op ++ nat_suffix m) (snd (action_cells width base (KUnsupported what)))).
    intros n p w Hin. simpl in Hin. destruct Hin as [Hin | []].
    injection Hin as Hn _ _. subst n. exact (binop_unsup_neq op m what).
    intros n p ws Hin. simpl in Hin. destruct Hin as [Hin | []]. inversion Hin.
Qed.

Lemma action_cells_unop_fresh_ge : forall width base a m,
  action_gen_names a ->
  (forall v, In v (action_vars a) -> forall m, v <> cat_name m) ->
  fst (action_cells width base a) <= m ->
  cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width base a)) = None.
Proof.
  intros width base a. revert width base.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width base m Hgn Hcatv Hge; simpl action_cells in *. cbn [fst snd] in *.
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v Hv) | intros v Hv; apply (Hi v Hv) | intros v Hv; apply (Hu v Hv) | intros v Hv m'; apply (Hcatv v Hv m')]).
    rewrite <- (lower_cells_at_Ee width base e n1 cs rhs ccl Ee). apply (cells_unop_name_fresh width base e m Hgn_e). rewrite (f_equal fst Ee). cbn [fst]. exact Hge.
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v (or_intror Hv)) | intros v Hv; apply (Hi v (or_intror Hv)) | intros v Hv; apply (Hu v (or_intror Hv)) | intros v Hv m'; apply (Hcatv v (or_intror Hv) m')]).
    cbn [cell_prim]. destruct Hgn as [_ [Hi _]]. rewrite (String_eqb_neq ("inv" ++ nat_suffix m) lhs) by (intro H; apply (Hi lhs (or_introl eq_refl) m); symmetry; exact H). cbn.
    rewrite <- (lower_cells_at_Ee width base e n1 cs rhs ccl Ee). apply (cells_unop_name_fresh width base e m Hgn_e). rewrite (f_equal fst Ee). cbn [fst]. exact Hge.
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgn1 : action_gen_names a1) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)))]).
    assert (Hgn2 : action_gen_names a2) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)))]).
    assert (Hcatv1 : forall v, In v (action_vars a1) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)) m')).
    assert (Hcatv2 : forall v, In v (action_vars a2) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)) m')).
    remember (action_cells width base a1) as A1 eqn:E1. destruct A1 as [na1 ca1].
    remember (action_cells width na1 a2) as A2 eqn:E2. destruct A2 as [na2 ca2]. simpl in *.
    assert (Ha1 : fst (action_cells width base a1) <= m) by (transitivity (fst (action_cells width base (KSeq a1 a2))); [apply (action_cells_counter_le_seq_l width base a1 a2) | transitivity na2; [rewrite <- (action_cells_counter_eq_seq_r width base a1 a2); pose proof (f_equal fst E1) as Hf1; cbn [fst] in Hf1; rewrite <- Hf1; pose proof (f_equal fst E2) as Hf2; cbn [fst] in Hf2; rewrite <- Hf2; reflexivity | exact Hge]]).
    assert (Ha2 : fst (action_cells width na1 a2) <= m) by (pose proof (f_equal fst E2) as Hf2; cbn [fst] in Hf2; rewrite <- Hf2; exact Hge).
    apply (cell_prim_none ("inv" ++ nat_suffix m) (ca1 ++ ca2)).
    intros n p w Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in ("inv" ++ nat_suffix m) ca1); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width base a1)) = None) by (exact (IHa1 width base m Hgn1 Hcatv1 Ha1)); rewrite <- (f_equal snd E1) in H; exact H | exact Hin] | eapply (cell_prim_None_in ("inv" ++ nat_suffix m) ca2); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width na1 a2)) = None) by (exact (IHa2 width na1 m Hgn2 Hcatv2 Ha2)); rewrite <- (f_equal snd E2) in H; exact H | exact Hin]].
    intros n p ws Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW ("inv" ++ nat_suffix m) ca1); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width base a1)) = None) by (exact (IHa1 width base m Hgn1 Hcatv1 Ha1)); rewrite <- (f_equal snd E1) in H; exact H | exact Hin] | eapply (cell_prim_None_inW ("inv" ++ nat_suffix m) ca2); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width na1 a2)) = None) by (exact (IHa2 width na1 m Hgn2 Hcatv2 Ha2)); rewrite <- (f_equal snd E2) in H; exact H | exact Hin]].
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgnc : gen_names_not_vars c) by (apply (gen_names_not_vars_intro c); [intros v Hv; apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv)) m')]).
    assert (Hgnt : action_gen_names tb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))))]).
    assert (Hgnf : action_gen_names fb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))))]).
    assert (Hcatvt : forall v, In v (action_vars tb) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))) m')).
    assert (Hcatvf : forall v, In v (action_vars fb) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))) m')).
    destruct (lower_expr width base c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    remember (action_cells width nc tb) as At eqn:Et. destruct At as [nt ctb].
    remember (action_cells width nt fb) as Af eqn:Ef. destruct Af as [nf cfb]. cbn [fst snd] in *.
    assert (Htb_bound : fst (action_cells width nc tb) <= m).
    { transitivity (fst (action_cells width base (KIf c tb fb))).
      - pose proof (action_cells_counter_le_if_t width base c tb fb) as Hle. rewrite (f_equal fst Ec) in Hle. cbn [fst] in Hle. exact Hle.
      - transitivity nf.
        + rewrite <- (action_cells_counter_eq_if_f width base c tb fb). pose proof (f_equal fst Ec) as Hfc; cbn [fst] in Hfc; rewrite Hfc. pose proof (f_equal fst Et) as Hft; cbn [fst] in Hft; rewrite <- Hft. pose proof (f_equal fst Ef) as Hff; cbn [fst] in Hff; rewrite <- Hff. reflexivity.
        + exact Hge. }
    assert (Hfb_bound : fst (action_cells width nt fb) <= m) by (pose proof (f_equal fst Ef) as Hff; cbn [fst] in Hff; rewrite <- Hff; exact Hge).
    assert (Hc_bound : fst (lower_expr width base c) <= m).
    { transitivity (fst (action_cells width base (KIf c tb fb))).
      - apply (action_cells_counter_le_if_c width base c tb fb).
      - transitivity nf.
        + rewrite <- (action_cells_counter_eq_if_f width base c tb fb). pose proof (f_equal fst Ec) as Hfc; cbn [fst] in Hfc; rewrite Hfc. pose proof (f_equal fst Et) as Hft; cbn [fst] in Hft; rewrite <- Hft. pose proof (f_equal fst Ef) as Hff; cbn [fst] in Hff; rewrite <- Hff. reflexivity.
        + exact Hge. }
    apply (cell_prim_none ("inv" ++ nat_suffix m) (ccells ++ ctb ++ cfb)).
    intros n p w Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in ("inv" ++ nat_suffix m) ccells); [rewrite <- (lower_cells_at_Ee width base c nc gcond crhs ccells Ec); apply (cells_unop_name_fresh width base c m Hgnc Hc_bound) | exact Hin] | apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in ("inv" ++ nat_suffix m) ctb); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width nc tb)) = None) by (exact (IHtb width nc m Hgnt Hcatvt Htb_bound)); rewrite <- (f_equal snd Et) in H; exact H | exact Hin] | eapply (cell_prim_None_in ("inv" ++ nat_suffix m) cfb); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width nt fb)) = None) by (exact (IHfb width nt m Hgnf Hcatvf Hfb_bound)); rewrite <- (f_equal snd Ef) in H; exact H | exact Hin]]].
    intros n p ws Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW ("inv" ++ nat_suffix m) ccells); [rewrite <- (lower_cells_at_Ee width base c nc gcond crhs ccells Ec); apply (cells_unop_name_fresh width base c m Hgnc Hc_bound) | exact Hin] | apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW ("inv" ++ nat_suffix m) ctb); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width nc tb)) = None) by (exact (IHtb width nc m Hgnt Hcatvt Htb_bound)); rewrite <- (f_equal snd Et) in H; exact H | exact Hin] | eapply (cell_prim_None_inW ("inv" ++ nat_suffix m) cfb); [assert (H : cell_prim ("inv" ++ nat_suffix m) (snd (action_cells width nt fb)) = None) by (exact (IHfb width nt m Hgnf Hcatvf Hfb_bound)); rewrite <- (f_equal snd Ef) in H; exact H | exact Hin]]].
  - simpl. reflexivity.
  - simpl. reflexivity.
  - apply (cell_prim_none ("inv" ++ nat_suffix m) (snd (action_cells width base (KUnsupported what)))).
    intros n p w Hin. simpl in Hin. destruct Hin as [Hin | []].
    injection Hin as Hn _ _. subst n. exact (unop_unsup_neq m what).
    intros n p ws Hin. simpl in Hin. destruct Hin as [Hin | []]. inversion Hin.
Qed.

Lemma action_cells_cat_fresh_ge : forall width base a m,
  action_gen_names a ->
  (forall v, In v (action_vars a) -> forall m', cat_name m' <> v) ->
  fst (action_cells width base a) <= m ->
  cell_prim (cat_name m) (snd (action_cells width base a)) = None.
Proof.
  intros width base a. revert width base.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width base m Hgn Hcatv Hge; simpl action_cells in *. cbn [fst snd] in *.
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v Hv) | intros v Hv; apply (Hi v Hv) | intros v Hv; apply (Hu v Hv) | intros v Hv m'; intro H; apply (Hcatv v Hv m'); symmetry; exact H]).
    rewrite <- (lower_cells_at_Ee width base e n1 cs rhs ccl Ee). apply (cells_cat_name_fresh width base e m Hgn_e). rewrite (f_equal fst Ee). cbn [fst]. exact Hge.
  - destruct (lower_expr width base e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v (or_intror Hv)) | intros v Hv; apply (Hi v (or_intror Hv)) | intros v Hv; apply (Hu v (or_intror Hv)) | intros v Hv m'; intro H; apply (Hcatv v (or_intror Hv) m'); symmetry; exact H]).
    cbn [cell_prim]. rewrite (String_eqb_neq (cat_name m) lhs) by (intro H; apply (Hcatv lhs (or_introl eq_refl) m); exact H). cbn.
    rewrite <- (lower_cells_at_Ee width base e n1 cs rhs ccl Ee). apply (cells_cat_name_fresh width base e m Hgn_e). rewrite (f_equal fst Ee). cbn [fst]. exact Hge.
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgn1 : action_gen_names a1) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)))]).
    assert (Hgn2 : action_gen_names a2) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)))]).
    assert (Hcatv1 : forall v, In v (action_vars a1) -> forall m', cat_name m' <> v) by (intros v Hv m'; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)) m')).
    assert (Hcatv2 : forall v, In v (action_vars a2) -> forall m', cat_name m' <> v) by (intros v Hv m'; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)) m')).
    remember (action_cells width base a1) as A1 eqn:E1. destruct A1 as [na1 ca1].
    remember (action_cells width na1 a2) as A2 eqn:E2. destruct A2 as [na2 ca2]. simpl in *.
    assert (Ha1 : fst (action_cells width base a1) <= m) by (transitivity (fst (action_cells width base (KSeq a1 a2))); [apply (action_cells_counter_le_seq_l width base a1 a2) | transitivity na2; [rewrite <- (action_cells_counter_eq_seq_r width base a1 a2); pose proof (f_equal fst E1) as Hf1; cbn [fst] in Hf1; rewrite <- Hf1; pose proof (f_equal fst E2) as Hf2; cbn [fst] in Hf2; rewrite <- Hf2; reflexivity | exact Hge]]).
    assert (Ha2 : fst (action_cells width na1 a2) <= m) by (pose proof (f_equal fst E2) as Hf2; cbn [fst] in Hf2; rewrite <- Hf2; exact Hge).
    apply (cell_prim_none (cat_name m) (ca1 ++ ca2)).
    intros n p w Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in (cat_name m) ca1); [assert (H : cell_prim (cat_name m) (snd (action_cells width base a1)) = None) by (exact (IHa1 width base m Hgn1 Hcatv1 Ha1)); rewrite <- (f_equal snd E1) in H; exact H | exact Hin] | eapply (cell_prim_None_in (cat_name m) ca2); [assert (H : cell_prim (cat_name m) (snd (action_cells width na1 a2)) = None) by (exact (IHa2 width na1 m Hgn2 Hcatv2 Ha2)); rewrite <- (f_equal snd E2) in H; exact H | exact Hin]].
    intros n p ws Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW (cat_name m) ca1); [assert (H : cell_prim (cat_name m) (snd (action_cells width base a1)) = None) by (exact (IHa1 width base m Hgn1 Hcatv1 Ha1)); rewrite <- (f_equal snd E1) in H; exact H | exact Hin] | eapply (cell_prim_None_inW (cat_name m) ca2); [assert (H : cell_prim (cat_name m) (snd (action_cells width na1 a2)) = None) by (exact (IHa2 width na1 m Hgn2 Hcatv2 Ha2)); rewrite <- (f_equal snd E2) in H; exact H | exact Hin]].
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgnc : gen_names_not_vars c) by (apply (gen_names_not_vars_intro c); [intros v Hv; apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv m'; intro H; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv)) m'); symmetry; exact H]).
    assert (Hgnt : action_gen_names tb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))))]).
    assert (Hgnf : action_gen_names fb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))))]).
    assert (Hcatvt : forall v, In v (action_vars tb) -> forall m', cat_name m' <> v) by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))) m')).
    assert (Hcatvf : forall v, In v (action_vars fb) -> forall m', cat_name m' <> v) by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))) m')).
    destruct (lower_expr width base c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    remember (action_cells width nc tb) as At eqn:Et. destruct At as [nt ctb].
    remember (action_cells width nt fb) as Af eqn:Ef. destruct Af as [nf cfb]. cbn [fst snd] in *.
    assert (Htb_bound : fst (action_cells width nc tb) <= m).
    { transitivity (fst (action_cells width base (KIf c tb fb))).
      - pose proof (action_cells_counter_le_if_t width base c tb fb) as Hle. rewrite (f_equal fst Ec) in Hle. cbn [fst] in Hle. exact Hle.
      - transitivity nf.
        + rewrite <- (action_cells_counter_eq_if_f width base c tb fb). pose proof (f_equal fst Ec) as Hfc; cbn [fst] in Hfc; rewrite Hfc. pose proof (f_equal fst Et) as Hft; cbn [fst] in Hft; rewrite <- Hft. pose proof (f_equal fst Ef) as Hff; cbn [fst] in Hff; rewrite <- Hff. reflexivity.
        + exact Hge. }
    assert (Hfb_bound : fst (action_cells width nt fb) <= m) by (pose proof (f_equal fst Ef) as Hff; cbn [fst] in Hff; rewrite <- Hff; exact Hge).
    assert (Hc_bound : fst (lower_expr width base c) <= m).
    { transitivity (fst (action_cells width base (KIf c tb fb))).
      - apply (action_cells_counter_le_if_c width base c tb fb).
      - transitivity nf.
        + rewrite <- (action_cells_counter_eq_if_f width base c tb fb). pose proof (f_equal fst Ec) as Hfc; cbn [fst] in Hfc; rewrite Hfc. pose proof (f_equal fst Et) as Hft; cbn [fst] in Hft; rewrite <- Hft. pose proof (f_equal fst Ef) as Hff; cbn [fst] in Hff; rewrite <- Hff. reflexivity.
        + exact Hge. }
    apply (cell_prim_none (cat_name m) (ccells ++ ctb ++ cfb)).
    intros n p w Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in (cat_name m) ccells); [rewrite <- (lower_cells_at_Ee width base c nc gcond crhs ccells Ec); apply (cells_cat_name_fresh width base c m Hgnc Hc_bound) | exact Hin] | apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_in (cat_name m) ctb); [assert (H : cell_prim (cat_name m) (snd (action_cells width nc tb)) = None) by (exact (IHtb width nc m Hgnt Hcatvt Htb_bound)); rewrite <- (f_equal snd Et) in H; exact H | exact Hin] | eapply (cell_prim_None_in (cat_name m) cfb); [assert (H : cell_prim (cat_name m) (snd (action_cells width nt fb)) = None) by (exact (IHfb width nt m Hgnf Hcatvf Hfb_bound)); rewrite <- (f_equal snd Ef) in H; exact H | exact Hin]]].
    intros n p ws Hin; apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW (cat_name m) ccells); [rewrite <- (lower_cells_at_Ee width base c nc gcond crhs ccells Ec); apply (cells_cat_name_fresh width base c m Hgnc Hc_bound) | exact Hin] | apply in_app_iff in Hin; destruct Hin as [Hin | Hin]; [eapply (cell_prim_None_inW (cat_name m) ctb); [assert (H : cell_prim (cat_name m) (snd (action_cells width nc tb)) = None) by (exact (IHtb width nc m Hgnt Hcatvt Htb_bound)); rewrite <- (f_equal snd Et) in H; exact H | exact Hin] | eapply (cell_prim_None_inW (cat_name m) cfb); [assert (H : cell_prim (cat_name m) (snd (action_cells width nt fb)) = None) by (exact (IHfb width nt m Hgnf Hcatvf Hfb_bound)); rewrite <- (f_equal snd Ef) in H; exact H | exact Hin]]].
  - simpl. reflexivity.
  - simpl. reflexivity.
  - apply (cell_prim_none (cat_name m) (snd (action_cells width base (KUnsupported what)))).
    intros n p w Hin. simpl in Hin. destruct Hin as [Hin | []].
    injection Hin as Hn _ _. subst n. exact (cat_unsup_neq m what).
    intros n p ws Hin. simpl in Hin. destruct Hin as [Hin | []]. inversion Hin.
Qed.

Lemma cells_fresh_lower_cells_gt : forall width n e a2 n0,
  fst (action_cells width n0 a2) <= n ->
  action_gen_names a2 ->
  (forall v, In v (action_vars a2) -> forall m, v <> cat_name m) ->
  cells_fresh width n e (snd (action_cells width n0 a2)).
Proof.
  intros width n e. revert width n.
  induction e as [v | vv | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e0 IHe | mem addr IHaddr | what]; intros width n a2 n0 Hge Hgn Hcatv; cbn [cells_fresh].
  - exact I. - exact I. - exact I. - exact I.
  - split; [apply (action_cells_binop_fresh_ge width n0 a2 op n Hgn Hcatv Hge) | split; [apply (IHl width (S n) a2 n0 ltac:(transitivity n; [exact Hge | lia]) Hgn Hcatv) | apply (IHr width (fst (lower_expr width (S n) l)) a2 n0 ltac:(transitivity n; [exact Hge | transitivity (S n); [lia | apply (lower_expr_counter_ge width (S n) l)]]) Hgn Hcatv)]].
  - split; [apply (action_cells_cat_fresh_ge width n0 a2 n Hgn (fun v Hv m' H => Hcatv v Hv m' (eq_sym H)) Hge) | split; [apply (action_cells_cat_fresh_ge width n0 a2 (S n) Hgn (fun v Hv m' H => Hcatv v Hv m' (eq_sym H)) ltac:(lia)) | split; [apply (action_cells_cat_fresh_ge width n0 a2 (S (S n)) Hgn (fun v Hv m' H => Hcatv v Hv m' (eq_sym H)) ltac:(lia)) | split; [apply (IHl width (S (S (S n))) a2 n0 ltac:(transitivity n; [exact Hge | lia]) Hgn Hcatv) | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) a2 n0 ltac:(transitivity n; [exact Hge | transitivity (S (S (S n))); [lia | apply (lower_expr_counter_ge width (S (S (S n))) l)]]) Hgn Hcatv)]]]].
  - split; [apply (action_cells_cat_fresh_ge width n0 a2 n Hgn (fun v Hv m' H => Hcatv v Hv m' (eq_sym H)) Hge) | apply (IHe width (S n) a2 n0 ltac:(transitivity n; [exact Hge | lia]) Hgn Hcatv)].
  - split; [apply (action_cells_cat_fresh_ge width n0 a2 n Hgn (fun v Hv m' H => Hcatv v Hv m' (eq_sym H)) Hge) | apply (IHe width (S n) a2 n0 ltac:(transitivity n; [exact Hge | lia]) Hgn Hcatv)].
  - split; [apply (action_cells_unop_fresh_ge width n0 a2 n Hgn Hcatv Hge) | apply (IHe width (S n) a2 n0 ltac:(transitivity n; [exact Hge | lia]) Hgn Hcatv)].
  - exact I.
  - exact I.
Qed.

Lemma action_cells_fresh_lower_cells_gt : forall width n gname a1 a2 n0,
  fst (action_cells width n0 a2) <= n ->
  action_gen_names a2 ->
  (forall v, In v (action_vars a2) -> forall m, v <> cat_name m) ->
  action_cells_fresh width n gname a1 (snd (action_cells width n0 a2)).
Proof.
  intros width n gname a1. revert width n gname.
  induction a1 as [reg e | lhs e | x IHa1 y IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname a2 n0 Hge Hgn Hcatv; cbn [action_cells_fresh].
  - apply (cells_fresh_lower_cells_gt width n e a2 n0 Hge Hgn Hcatv).
  - apply (cells_fresh_lower_cells_gt width n e a2 n0 Hge Hgn Hcatv).
  - split; [apply (IHa1 width n (gname ++ "a") a2 n0 ltac:(transitivity n; [exact Hge | lia]) Hgn Hcatv) | apply (IHa2 width (fst (lower_action width n (gname ++ "a") x)) (gname ++ "b") a2 n0 ltac:(transitivity n; [exact Hge | transitivity (fst (action_cells width n x)); [apply (action_cells_counter_ge width n x) | rewrite (action_cells_counter_eq width n (gname ++ "a") x); reflexivity]]) Hgn Hcatv)].
  - split; [apply (cells_fresh_lower_cells_gt width n c a2 n0 Hge Hgn Hcatv) | split; [apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") a2 n0 ltac:(transitivity n; [exact Hge | apply (lower_expr_counter_ge width n c)]) Hgn Hcatv) | apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") a2 n0 ltac:(transitivity n; [exact Hge | transitivity (fst (lower_expr width n c)); [apply (lower_expr_counter_ge width n c) | transitivity (fst (action_cells width (fst (lower_expr width n c)) tb)); [apply (action_cells_counter_ge width (fst (lower_expr width n c)) tb) | rewrite (action_cells_counter_eq width (fst (lower_expr width n c)) (gname ++ "t") tb); reflexivity]]]) Hgn Hcatv)]].
  - exact I.
  - exact I.
  - exact I.
Qed.




Lemma action_cells_ok_lower : forall width n gname a,
  action_gen_names a ->
  (forall v, In v (action_vars a) -> forall m, v <> cat_name m) ->
  action_cells_ok width a n gname (snd (action_cells width n a)).
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname Hgn Hcatv; cbn [action_cells_ok action_cells fst snd].
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v Hv) | intros v Hv; apply (Hi v Hv) | intros v Hv; apply (Hu v Hv) | intros v Hv m'; apply (Hcatv v Hv m')]).
    rewrite <- (lower_cells_at_Ee width n e n1 cs rhs ccl Ee). apply (cells_ok_lower width e n Hgn_e).
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd].
    assert (Hgn_e : gen_names_not_vars e) by (apply (gen_names_not_vars_intro e); destruct Hgn as [Hb [Hi Hu]]; [intros v Hv; apply (Hb v (or_intror Hv)) | intros v Hv; apply (Hi v (or_intror Hv)) | intros v Hv; apply (Hu v (or_intror Hv)) | intros v Hv m'; apply (Hcatv v (or_intror Hv) m')]).
    apply (cells_ok_app_left width e n (cons (calyx_Cell lhs "std_wire" width) nil) ccl).
    { apply (cells_fresh_singleton width n e lhs Hgn_e); destruct Hgn as [Hb [Hi Hu]]; [intros op' m'; apply (Hb lhs (or_introl eq_refl) op' m') | intros m'; apply (Hi lhs (or_introl eq_refl) m') | intros what'; apply (Hu lhs (or_introl eq_refl) what') | intros m'; apply (Hcatv lhs (or_introl eq_refl) m')]. }
    { rewrite <- (lower_cells_at_Ee width n e n1 cs rhs ccl Ee). apply (cells_ok_lower width e n Hgn_e). }
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgn1 : action_gen_names a1) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)))]).
    assert (Hgn2 : action_gen_names a2) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hi v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv))) | apply (Hu v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)))]).
    assert (Hcatv1 : forall v, In v (action_vars a1) -> forall m, v <> cat_name m) by (intros v Hv m; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_introl Hv)) m)).
    assert (Hcatv2 : forall v, In v (action_vars a2) -> forall m, v <> cat_name m) by (intros v Hv m; apply (Hcatv v (in_or_app (action_vars a1) (action_vars a2) v (or_intror Hv)) m)).
    destruct (action_cells width n a1) as [n1 c1] eqn:E1.
    destruct (action_cells width n1 a2) as [n2 c2] eqn:E2. cbn [fst snd].
    pose proof (f_equal snd E1) as Hc1. cbn [snd] in Hc1. symmetry in Hc1.
    pose proof (f_equal snd E2) as Hc2. cbn [snd] in Hc2. symmetry in Hc2.
    assert (Hf2 : action_cells_fresh width n1 (gname ++ "b") a2 c1).
    { rewrite Hc1. apply (action_cells_fresh_lower_cells_gt width n1 (gname ++ "b") a2 a1 n). pose proof (f_equal fst E1) as Hf1. cbn [fst] in Hf1. rewrite <- Hf1. reflexivity. exact Hgn1. exact Hcatv1. }
    split.
    + apply (action_cells_ok_app_right width a1 n (gname ++ "a") c1 c2). rewrite Hc1. apply (IHa1 width n (gname ++ "a") Hgn1 Hcatv1).
    + pose proof (action_cells_counter_eq width n (gname ++ "a") a1) as Hce. pose proof (f_equal fst E1) as Hf1. cbn [fst] in Hf1. rewrite <- Hce. rewrite Hf1.
      apply (action_cells_ok_app_left width a2 n1 (gname ++ "b") c1 c2).
      * exact Hf2.
      * rewrite Hc2. apply (IHa2 width n1 (gname ++ "b") Hgn2 Hcatv2).
  - destruct Hgn as [Hb [Hi Hu]].
    assert (Hgnc : gen_names_not_vars c) by (apply (gen_names_not_vars_intro c); [intros v Hv; apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv; apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))) | intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv)) m')]).
    assert (Hgnt : action_gen_names tb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))))]).
    assert (Hgnf : action_gen_names fb) by (split; [|split]; intros v Hv; [apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv))))) | apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))))]).
    assert (Hcatvt : forall v, In v (action_vars tb) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_introl Hv)))) m')).
    assert (Hcatvf : forall v, In v (action_vars fb) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_intror (in_or_app (action_vars tb) (action_vars fb) v (or_intror Hv)))) m')).
    assert (Hcatv_kc : forall v, In v (action_vars (KWrite "" c)) -> forall m', v <> cat_name m') by (intros v Hv m'; apply (Hcatv v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv)) m')).
    assert (Hcatv_kstb : forall v, In v (action_vars (KSeq (KWrite "" c) tb)) -> forall m', v <> cat_name m') by (intros v Hv m'; simpl action_vars in Hv; apply in_app_iff in Hv; destruct Hv as [Hl | Hr]; [apply (Hcatv_kc v Hl m') | apply (Hcatvt v Hr m')]).
    destruct (lower_expr width n c) as [nc [[gcond crhs] ccells]] eqn:Ec.
    destruct (action_cells width nc tb) as [nt ctb] eqn:Et.
    destruct (action_cells width nt fb) as [nf cfb] eqn:Ef. cbn [fst snd].
    pose proof (f_equal snd Et) as Hctb. cbn [snd] in Hctb. symmetry in Hctb.
    pose proof (f_equal snd Ef) as Hcfb. cbn [snd] in Hcfb. symmetry in Hcfb.
    assert (Hgn_kc : action_gen_names (KWrite "" c)).
    { unfold action_gen_names. cbn [action_vars]. split; [|split].
      - intros v Hv. apply (Hb v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))).
      - intros v Hv. apply (Hi v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))).
      - intros v Hv. apply (Hu v (in_or_app (expr_vars c) (List.app (action_vars tb) (action_vars fb)) v (or_introl Hv))). }
    assert (Hgn_kstb : action_gen_names (KSeq (KWrite "" c) tb)).
    { unfold action_gen_names. cbn [action_vars]. split; [|split].
      - intros v Hv. apply (Hb v). simpl action_vars. rewrite app_assoc. apply (in_or_app (expr_vars c ++ action_vars tb) (action_vars fb) v (or_introl Hv)).
      - intros v Hv. apply (Hi v). simpl action_vars. rewrite app_assoc. apply (in_or_app (expr_vars c ++ action_vars tb) (action_vars fb) v (or_introl Hv)).
      - intros v Hv. apply (Hu v). simpl action_vars. rewrite app_assoc. apply (in_or_app (expr_vars c ++ action_vars tb) (action_vars fb) v (or_introl Hv)). }
    split.
    + apply (cells_ok_app_right width c n ccells (ctb ++ cfb)). rewrite <- (lower_cells_at_Ee width n c nc gcond crhs ccells Ec). apply (cells_ok_lower width c n Hgnc).
    + split.
      * apply (action_cells_ok_app_left width tb nc (gname ++ "t") ccells (ctb ++ cfb)).
        { pose proof (action_cells_fresh_lower_cells_gt width nc (gname ++ "t") tb (KWrite "" c) n ltac:(cbn [action_cells]; rewrite Ec; cbn [fst]; reflexivity) Hgn_kc Hcatv_kc) as Hftb. cbn [action_cells] in Hftb. rewrite Ec in Hftb. cbn [fst snd] in Hftb. exact Hftb. }
        { apply (action_cells_ok_app_right width tb nc (gname ++ "t") ctb cfb). rewrite Hctb. apply (IHtb width nc (gname ++ "t") Hgnt Hcatvt). }
      * pose proof (action_cells_counter_eq width nc (gname ++ "t") tb) as Hcet. pose proof (f_equal fst Et) as Hfet. cbn [fst] in Hfet. rewrite <- Hcet. rewrite Hfet.
        rewrite app_assoc. apply (action_cells_ok_app_left width fb nt (gname ++ "f") (ccells ++ ctb) cfb).
        { pose proof (action_cells_fresh_lower_cells_gt width nt (gname ++ "f") fb (KSeq (KWrite "" c) tb) n ltac:(rewrite <- (action_cells_counter_eq_seq_r width n (KWrite "" c) tb); simpl action_cells; rewrite Ec; cbn [fst snd]; rewrite Et; cbn [fst snd]; reflexivity) Hgn_kstb Hcatv_kstb) as Hffb. simpl action_cells in Hffb. rewrite Ec, Et in Hffb. cbn [fst snd] in Hffb. exact Hffb. }
        { rewrite Hcfb. apply (IHfb width nt (gname ++ "f") Hgnf Hcatvf). }
  - exact I.
  - exact I.
  - exact I.
Qed.


Lemma cell_prim_dedup_none : forall name cells, cell_prim name cells = None -> cell_prim name (dedup_cells cells) = None.
Proof.
  intros name cells. revert name.
  induction cells as [|[n p w | n p ws] rest IH]; intros name H; simpl in H.
  - reflexivity.
  - destruct (String.eqb name n) eqn:E; simpl in H.
    + discriminate.
    + cbn [dedup_cells]. destruct (cell_named n rest) eqn:Cn.
      * apply (IH name). exact H.
      * cbn [cell_prim]. rewrite E. apply (IH name). exact H.
  - destruct (String.eqb name n) eqn:E; simpl in H.
    + discriminate.
    + cbn [dedup_cells]. destruct (cell_named n rest) eqn:Cn.
      * apply (IH name). exact H.
      * cbn [cell_prim]. rewrite E. apply (IH name). exact H.
Qed.

Lemma cell_prim_reg_cells_none : forall name width regs,
  (forall r, In r regs -> r <> name) ->
  cell_prim name (reg_cells width regs) = None.
Proof.
  intros name width regs Hnr.
  induction regs as [|r rest IHr]; simpl.
  - reflexivity.
  - destruct (String.eqb name r) eqn:E.
    + apply (proj1 (String.eqb_eq name r)) in E. subst name. exfalso. apply (Hnr r (or_introl eq_refl)). reflexivity.
    + apply IHr. intros r' Hr'. apply (Hnr r'). right. exact Hr'.
Qed.

Lemma cell_named_true : forall name cells, cell_named name cells = true -> (exists p w, In (calyx_Cell name p w) cells) \/ (exists p ws, In (calyx_CellW name p ws) cells).
Proof.
  intros name cells. induction cells as [|[n p w | n p ws] rest IH]; simpl; intros H.
  - discriminate.
  - destruct (String.eqb name n) eqn:E.
    + left. exists p, w. left. apply (proj1 (String.eqb_eq name n)) in E. rewrite E. reflexivity.
    + apply IH in H. destruct H as [[p' [w' H']] | [p' [ws' H']]]; [left; exists p', w'; right; exact H' | right; exists p', ws'; right; exact H'].
  - destruct (String.eqb name n) eqn:E.
    + right. exists p, ws. left. apply (proj1 (String.eqb_eq name n)) in E. rewrite E. reflexivity.
    + apply IH in H. destruct H as [[p' [w' H']] | [p' [ws' H']]]; [left; exists p', w'; right; exact H' | right; exists p', ws'; right; exact H'].
Qed.












Lemma cell_prim_in_some : forall name cells p w,
  In (calyx_Cell name p w) cells ->
  (forall n' p' w', In (calyx_Cell n' p' w') cells -> n' = name -> p' = p) ->
  (forall n' p' ws', In (calyx_CellW n' p' ws') cells -> n' = name -> p' = p) ->
  cell_prim name cells = Some p.
Proof.
  induction cells as [|[n p0 w0 | n p0 ws0] rest IH]; simpl; intros p w Hin Hsame HsameW.
  - inversion Hin.
  - destruct Hin as [Hin | Hin].
    + injection Hin as Hn Hp Hw. subst n p0 w0. destruct (String.eqb name name) eqn:E; [reflexivity | pose proof (string_eqb_refl name) as Hr; congruence].
    + destruct (String.eqb name n) eqn:E.
      * apply String.eqb_eq in E. subst n. destruct (String.eqb name name) eqn:E'; [f_equal; apply (Hsame name p0 w0 (or_introl eq_refl) eq_refl) | pose proof (string_eqb_refl name) as Hr; congruence].
      * apply (IH p w Hin). intros n' p' w' Hin' Hn'. apply (Hsame n' p' w' (or_intror Hin') Hn'). intros n' p' ws' Hin' Hn'. apply (HsameW n' p' ws' (or_intror Hin') Hn').
  - destruct Hin as [Hin | Hin]; [discriminate |].
    destruct (String.eqb name n) eqn:E.
    + apply String.eqb_eq in E. subst n. f_equal. apply (HsameW name p0 ws0 (or_introl eq_refl) eq_refl).
    + apply (IH p w Hin). intros n' p' w' Hin' Hn'. apply (Hsame n' p' w' (or_intror Hin') Hn'). intros n' p' ws' Hin' Hn'. apply (HsameW n' p' ws' (or_intror Hin') Hn').
Qed.

Lemma cell_prim_in_some_cellW : forall name cells p ws,
  In (calyx_CellW name p ws) cells ->
  (forall n' p' w', In (calyx_Cell n' p' w') cells -> n' = name -> p' = p) ->
  (forall n' p' ws', In (calyx_CellW n' p' ws') cells -> n' = name -> p' = p) ->
  cell_prim name cells = Some p.
Proof.
  induction cells as [|[n p0 w0 | n p0 ws0] rest IH]; simpl; intros p ws Hin Hsame HsameW.
  - inversion Hin.
  - destruct Hin as [Hin | Hin]; [discriminate |].
    destruct (String.eqb name n) eqn:E.
    + apply String.eqb_eq in E. subst n. f_equal. apply (Hsame name p0 w0 (or_introl eq_refl) eq_refl).
    + apply (IH p ws Hin). intros n' p' w' Hin' Hn'. apply (Hsame n' p' w' (or_intror Hin') Hn'). intros n' p' ws' Hin' Hn'. apply (HsameW n' p' ws' (or_intror Hin') Hn').
  - destruct Hin as [Hin | Hin].
    + injection Hin as Hn Hp Hws. subst n p0 ws0. destruct (String.eqb name name) eqn:E; [reflexivity | pose proof (string_eqb_refl name) as Hr; congruence].
    + destruct (String.eqb name n) eqn:E.
      * apply String.eqb_eq in E. subst n. f_equal. apply (HsameW name p0 ws0 (or_introl eq_refl) eq_refl).
      * apply (IH p ws Hin). intros n' p' w' Hin' Hn'. apply (Hsame n' p' w' (or_intror Hin') Hn'). intros n' p' ws' Hin' Hn'. apply (HsameW n' p' ws' (or_intror Hin') Hn').
Qed.

Lemma cell_prim_dedup_some : forall name cells p,
  cell_prim name cells = Some p ->
  (forall n' p' w', In (calyx_Cell n' p' w') cells -> n' = name -> p' = p) ->
  (forall n' p' ws', In (calyx_CellW n' p' ws') cells -> n' = name -> p' = p) ->
  cell_prim name (dedup_cells cells) = Some p.
Proof.
  intros name cells. revert name.
  induction cells as [|[n p0 w0 | n p0 ws0] rest IH]; intros name p Hprim Hsame HsameW; simpl in *.
  - discriminate.
  - destruct (String.eqb name n) eqn:E.
    + injection Hprim as Hp. subst p0.
      destruct (cell_named n rest) eqn:Cn.
      * apply (IH name p).
        assert (Hin : (exists p' w', In (calyx_Cell name p' w') rest) \/ (exists p' ws', In (calyx_CellW name p' ws') rest)) by (apply (cell_named_true name rest); apply String.eqb_eq in E; rewrite E; exact Cn).
        destruct Hin as [[p' [w' Hin]] | [p' [ws' Hin]]];
        [rewrite (Hsame name p' w' (or_intror Hin) eq_refl) in Hin; apply (cell_prim_in_some name rest p w' Hin); [intros n' p'' w'' Hin' Hn'; apply (Hsame n' p'' w'' (or_intror Hin') Hn') | intros n' p'' ws'' Hin' Hn'; apply (HsameW n' p'' ws'' (or_intror Hin') Hn')]
        | rewrite (HsameW name p' ws' (or_intror Hin) eq_refl) in Hin; apply (cell_prim_in_some_cellW name rest p ws' Hin); [intros n' p'' w'' Hin' Hn'; apply (Hsame n' p'' w'' (or_intror Hin') Hn') | intros n' p'' ws'' Hin' Hn'; apply (HsameW n' p'' ws'' (or_intror Hin') Hn')]].
        intros n' p' w' Hin Hn'. apply (Hsame n' p' w' (or_intror Hin) Hn').
        intros n' p' ws' Hin Hn'. apply (HsameW n' p' ws' (or_intror Hin) Hn').
      * simpl. rewrite E. reflexivity.
    + destruct (cell_named n rest) eqn:Cn.
      * apply (IH name p). exact Hprim. intros n' p' w' Hin Hn'. apply (Hsame n' p' w' (or_intror Hin) Hn'). intros n' p' ws' Hin Hn'. apply (HsameW n' p' ws' (or_intror Hin) Hn').
      * simpl. rewrite E. apply (IH name p). exact Hprim. intros n' p' w' Hin Hn'. apply (Hsame n' p' w' (or_intror Hin) Hn'). intros n' p' ws' Hin Hn'. apply (HsameW n' p' ws' (or_intror Hin) Hn').
  - destruct (String.eqb name n) eqn:E; simpl in Hprim.
    + injection Hprim as Hp. subst p0.
      destruct (cell_named n rest) eqn:Cn.
      * apply (IH name p).
        assert (Hin : (exists p' w', In (calyx_Cell name p' w') rest) \/ (exists p' ws', In (calyx_CellW name p' ws') rest)) by (apply (cell_named_true name rest); apply String.eqb_eq in E; rewrite E; exact Cn).
        destruct Hin as [[p' [w' Hin]] | [p' [ws' Hin]]];
        [rewrite (Hsame name p' w' (or_intror Hin) eq_refl) in Hin; apply (cell_prim_in_some name rest p w' Hin); [intros n' p'' w'' Hin' Hn'; apply (Hsame n' p'' w'' (or_intror Hin') Hn') | intros n' p'' ws'' Hin' Hn'; apply (HsameW n' p'' ws'' (or_intror Hin') Hn')]
        | rewrite (HsameW name p' ws' (or_intror Hin) eq_refl) in Hin; apply (cell_prim_in_some_cellW name rest p ws' Hin); [intros n' p'' w'' Hin' Hn'; apply (Hsame n' p'' w'' (or_intror Hin') Hn') | intros n' p'' ws'' Hin' Hn'; apply (HsameW n' p'' ws'' (or_intror Hin') Hn')]].
        intros n' p' w' Hin Hn'. apply (Hsame n' p' w' (or_intror Hin) Hn').
        intros n' p' ws' Hin Hn'. apply (HsameW n' p' ws' (or_intror Hin) Hn').
      * simpl. rewrite E. reflexivity.
    + destruct (cell_named n rest) eqn:Cn.
      * apply (IH name p). exact Hprim. intros n' p' w' Hin Hn'. apply (Hsame n' p' w' (or_intror Hin) Hn'). intros n' p' ws' Hin Hn'. apply (HsameW n' p' ws' (or_intror Hin) Hn').
      * simpl. rewrite E. apply (IH name p). exact Hprim. intros n' p' w' Hin Hn'. apply (Hsame n' p' w' (or_intror Hin) Hn'). intros n' p' ws' Hin Hn'. apply (HsameW n' p' ws' (or_intror Hin) Hn').
Qed.

Lemma cells_fresh_dedup : forall width n e cells, cells_fresh width n e cells -> cells_fresh width n e (dedup_cells cells).
Proof.
  intros width n e. revert width n.
  induction e as [v | vv | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e0 IHe | mem addr IHaddr | what]; intros width n cells H; cbn [cells_fresh] in *.
  - exact H. - exact H. - exact H. - exact H.
  - destruct H as [H1 [Hl Hr]]. split; [apply (cell_prim_dedup_none (binop_name op ++ nat_suffix n) cells H1) | split; [apply (IHl width (S n) cells Hl) | apply (IHr width (fst (lower_expr width (S n) l)) cells Hr)]].
  - destruct H as [H1 [H1' [H1'' [Hl Hr]]]]. split; [apply (cell_prim_dedup_none (cat_name n) cells H1) | split; [apply (cell_prim_dedup_none (cat_name (S n)) cells H1') | split; [apply (cell_prim_dedup_none (cat_name (S (S n))) cells H1'') | split; [apply (IHl width (S (S (S n))) cells Hl) | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) cells Hr)]]]].
  - destruct H as [H1 He]. split; [apply (cell_prim_dedup_none (cat_name n) cells H1) | apply (IHe width (S n) cells He)].
  - destruct H as [H1 He]. split; [apply (cell_prim_dedup_none (cat_name n) cells H1) | apply (IHe width (S n) cells He)].
  - destruct H as [H1 He]. split; [apply (cell_prim_dedup_none ("inv" ++ nat_suffix n) cells H1) | apply (IHe width (S n) cells He)].
  - exact H.
  - exact H.
Qed.

Lemma action_cells_fresh_dedup : forall width n gname a cells, action_cells_fresh width n gname a cells -> action_cells_fresh width n gname a (dedup_cells cells).
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | x IHa1 y IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname cells H; cbn [action_cells_fresh] in *.
  - apply (cells_fresh_dedup width n e cells H).
  - apply (cells_fresh_dedup width n e cells H).
  - destruct H as [H1 H2]. split; [apply (IHa1 width n (gname ++ "a") cells H1) | apply (IHa2 width (fst (lower_action width n (gname ++ "a") x)) (gname ++ "b") cells H2)].
  - destruct H as [Hc [Ht Hf]]. split; [apply (cells_fresh_dedup width n c cells Hc) | split; [apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") cells Ht) | apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") cells Hf)]].
  - exact H.
  - exact H.
  - exact H.
Qed.

Lemma cells_ok_dedup : forall width e n cells,
  (forall name p, cell_prim name cells = Some p -> forall n' p' w', In (calyx_Cell n' p' w') cells -> n' = name -> p' = p) ->
  (forall name p, cell_prim name cells = Some p -> forall n' p' ws', In (calyx_CellW n' p' ws') cells -> n' = name -> p' = p) ->
  (forall n' p ws, In (calyx_CellW n' p ws) cells -> exists m, n' = cat_name m /\ (p = "std_cat" \/ p = "std_slice" \/ p = "std_pad" \/ p = "std_signext")) ->
  (forall n' p w', In (calyx_Cell n' p w') cells -> p <> "std_cat") ->
  (forall name p ws, cell_prim name cells = Some p -> cell_widths name cells = Some ws -> cell_widths name (dedup_cells cells) = Some ws) ->
  cells_ok width e n cells -> cells_ok width e n (dedup_cells cells).
Proof.
  intros width e n cells Hcons HconsW HnamesW HcatC HcatW. revert width n.
  induction e as [v | vv | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e0 IHe | mem addr IHaddr | what]; intros width n H; cbn [cells_ok] in *.
  - exact H. - exact H. - exact H. - exact H.
  - destruct H as [H1 [Hl Hr]]. split.
    + apply (cell_prim_dedup_some (binop_name op ++ nat_suffix n) cells (binop_prim op) H1). intros n' p' w' Hin Hn'. apply (Hcons (binop_name op ++ nat_suffix n) (binop_prim op) H1 n' p' w' Hin Hn'). intros n' p' ws' Hin Hn'. exfalso. destruct (HnamesW n' p' ws' Hin) as [m [Hm Hp]]. apply (cat_binop_neq m op n). rewrite <- Hn'. symmetry. exact Hm.
    + split; [apply (IHl width (S n) Hl) | apply (IHr width (fst (lower_expr width (S n) l)) Hr)].
  - destruct H as [Hc [Hw [Hc1 [Hw1 [Hc2 [Hw2 [Hl Hr]]]]]]]. split.
    + apply (cell_prim_dedup_some (cat_name n) cells "std_cat" Hc). intros n' p' w' Hin Hn'. apply (Hcons (cat_name n) "std_cat" Hc n' p' w' Hin Hn'). intros n' p' ws' Hin Hn'. apply (HconsW (cat_name n) "std_cat" Hc n' p' ws' Hin Hn').
    + split.
      * apply (HcatW (cat_name n) "std_cat" (cons (width - sz2) (cons sz2 (cons width nil))) Hc Hw).
      * split.
        -- apply (cell_prim_dedup_some (cat_name (S n)) cells "std_slice" Hc1). intros n' p' w' Hin Hn'. apply (Hcons (cat_name (S n)) "std_slice" Hc1 n' p' w' Hin Hn'). intros n' p' ws' Hin Hn'. apply (HconsW (cat_name (S n)) "std_slice" Hc1 n' p' ws' Hin Hn').
        -- split.
           ++ apply (HcatW (cat_name (S n)) "std_slice" (cons width (cons (width - sz2) nil)) Hc1 Hw1).
           ++ split.
              ** apply (cell_prim_dedup_some (cat_name (S (S n))) cells "std_slice" Hc2). intros n' p' w' Hin Hn'. apply (Hcons (cat_name (S (S n))) "std_slice" Hc2 n' p' w' Hin Hn'). intros n' p' ws' Hin Hn'. apply (HconsW (cat_name (S (S n))) "std_slice" Hc2 n' p' ws' Hin Hn').
              ** split.
                 --- apply (HcatW (cat_name (S (S n))) "std_slice" (cons width (cons sz2 nil)) Hc2 Hw2).
                 --- split; [apply (IHl width (S (S (S n))) Hl) | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) Hr)].
  - destruct H as [Hc [Hw He]]. split.
    + apply (cell_prim_dedup_some (cat_name n) cells "std_pad" Hc). intros n' p' w' Hin Hn'. apply (Hcons (cat_name n) "std_pad" Hc n' p' w' Hin Hn'). intros n' p' ws' Hin Hn'. apply (HconsW (cat_name n) "std_pad" Hc n' p' ws' Hin Hn').
    + split.
      * apply (HcatW (cat_name n) "std_pad" (cons width (cons width nil)) Hc Hw).
      * apply (IHe width (S n) He).
  - destruct H as [Hc [Hw He]]. split.
    + apply (cell_prim_dedup_some (cat_name n) cells "std_signext" Hc). intros n' p' w' Hin Hn'. apply (Hcons (cat_name n) "std_signext" Hc n' p' w' Hin Hn'). intros n' p' ws' Hin Hn'. apply (HconsW (cat_name n) "std_signext" Hc n' p' ws' Hin Hn').
    + split.
      * apply (HcatW (cat_name n) "std_signext" (cons sz (cons width nil)) Hc Hw).
      * apply (IHe width (S n) He).
  - destruct H as [H1 He]. split.
    + apply (cell_prim_dedup_some ("inv" ++ nat_suffix n) cells "std_not" H1). intros n' p' w' Hin Hn'. apply (Hcons ("inv" ++ nat_suffix n) "std_not" H1 n' p' w' Hin Hn').
      intros n' p' ws' Hin Hn'. exfalso. destruct (HnamesW n' p' ws' Hin) as [m [Hm Hp]]. apply (cat_inv_neq m n). rewrite <- Hn'. symmetry. exact Hm.
    + apply (IHe width (S n) He).
  - exact H.
  - exact H.
Qed.

Lemma action_cells_ok_dedup : forall width a n gname cells,
  (forall name p, cell_prim name cells = Some p -> forall n' p' w', In (calyx_Cell n' p' w') cells -> n' = name -> p' = p) ->
  (forall name p, cell_prim name cells = Some p -> forall n' p' ws', In (calyx_CellW n' p' ws') cells -> n' = name -> p' = p) ->
  (forall n' p ws, In (calyx_CellW n' p ws) cells -> exists m, n' = cat_name m /\ (p = "std_cat" \/ p = "std_slice" \/ p = "std_pad" \/ p = "std_signext")) ->
  (forall n' p w', In (calyx_Cell n' p w') cells -> p <> "std_cat") ->
  (forall name p ws, cell_prim name cells = Some p -> cell_widths name cells = Some ws -> cell_widths name (dedup_cells cells) = Some ws) ->
  action_cells_ok width a n gname cells -> action_cells_ok width a n gname (dedup_cells cells).
Proof.
  intros width a n gname cells Hcons HconsW HnamesW HcatC HcatW. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname H; cbn [action_cells_ok] in *.
  - apply (cells_ok_dedup width e n cells Hcons HconsW HnamesW HcatC HcatW H).
  - apply (cells_ok_dedup width e n cells Hcons HconsW HnamesW HcatC HcatW H).
  - destruct H as [H1 H2]. split; [apply (IHa1 width n (gname ++ "a") H1) | apply (IHa2 width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") H2)].
  - destruct H as [Hc [Ht Hf]]. split; [apply (cells_ok_dedup width c n cells Hcons HconsW HnamesW HcatC HcatW Hc) | split; [apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") Ht) | apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") Hf)]].
  - exact H.
  - exact H.
  - exact H.
Qed.

Lemma cells_fresh_reg_cells : forall width n e regs,
  (forall r, In r regs -> not_binop_name r) ->
  (forall r, In r regs -> not_unop_name r) ->
  (forall r, In r regs -> forall m, r <> cat_name m) ->
  cells_fresh width n e (reg_cells width regs).
Proof.
  intros width n e. revert width n.
  induction e as [v | vv | r | i | op l IHl r IHr | sz2 l IHl r IHr | sz e IHe | sz e IHe | op e0 IHe | mem addr IHaddr | what]; intros width n regs Hnb Hnu Hncat; cbn [cells_fresh].
  - exact I. - exact I. - exact I. - exact I.
  - split; [apply (cell_prim_reg_cells_none (binop_name op ++ nat_suffix n) width regs); intros r' Hr' Hneq; exact (Hnb r' Hr' op n Hneq) | split; [apply (IHl width (S n) regs Hnb Hnu Hncat) | apply (IHr width (fst (lower_expr width (S n) l)) regs Hnb Hnu Hncat)]].
  - split; [apply (cell_prim_reg_cells_none (cat_name n) width regs); intros r' Hr' Hneq; exact (Hncat r' Hr' n Hneq) | split; [apply (cell_prim_reg_cells_none (cat_name (S n)) width regs); intros r' Hr' Hneq; exact (Hncat r' Hr' (S n) Hneq) | split; [apply (cell_prim_reg_cells_none (cat_name (S (S n))) width regs); intros r' Hr' Hneq; exact (Hncat r' Hr' (S (S n)) Hneq) | split; [apply (IHl width (S (S (S n))) regs Hnb Hnu Hncat) | apply (IHr width (fst (lower_expr width (S (S (S n))) l)) regs Hnb Hnu Hncat)]]]].
  - split; [apply (cell_prim_reg_cells_none (cat_name n) width regs); intros r' Hr' Hneq; exact (Hncat r' Hr' n Hneq) | apply (IHe width (S n) regs Hnb Hnu Hncat)].
  - split; [apply (cell_prim_reg_cells_none (cat_name n) width regs); intros r' Hr' Hneq; exact (Hncat r' Hr' n Hneq) | apply (IHe width (S n) regs Hnb Hnu Hncat)].
  - split; [apply (cell_prim_reg_cells_none ("inv" ++ nat_suffix n) width regs); intros r' Hr' Hneq; exact (Hnu r' Hr' n Hneq) | apply (IHe width (S n) regs Hnb Hnu Hncat)].
  - exact I.
  - exact I.
Qed.

Lemma action_cells_fresh_reg_cells : forall width n gname a regs,
  (forall r, In r regs -> not_binop_name r) ->
  (forall r, In r regs -> not_unop_name r) ->
  (forall r, In r regs -> forall m, r <> cat_name m) ->
  action_cells_fresh width n gname a (reg_cells width regs).
Proof.
  intros width n gname a. revert width n gname.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what]; intros width n gname regs Hnb Hnu Hncat; cbn [action_cells_fresh].
  - apply (cells_fresh_reg_cells width n e regs Hnb Hnu Hncat).
  - apply (cells_fresh_reg_cells width n e regs Hnb Hnu Hncat).
  - split; [apply (IHa1 width n (gname ++ "a") regs Hnb Hnu Hncat) | apply (IHa2 width (fst (lower_action width n (gname ++ "a") a1)) (gname ++ "b") regs Hnb Hnu Hncat)].
  - split; [apply (cells_fresh_reg_cells width n c regs Hnb Hnu Hncat) | split; [apply (IHtb width (fst (lower_expr width n c)) (gname ++ "t") regs Hnb Hnu Hncat) | apply (IHfb width (fst (lower_action width (fst (lower_expr width n c)) (gname ++ "t") tb)) (gname ++ "f") regs Hnb Hnu Hncat)]].
  - exact I.
  - exact I.
  - exact I.
Qed.

Lemma action_cells_ok_kalyx : forall d,
  action_gen_names (k_body d) ->
  (forall name p, cell_prim name (reg_cells (k_width d) (k_regs d) ++ snd (action_cells (k_width d) 0 (k_body d))) = Some p -> forall n' p' w', In (calyx_Cell n' p' w') (reg_cells (k_width d) (k_regs d) ++ snd (action_cells (k_width d) 0 (k_body d))) -> n' = name -> p' = p) ->
  (forall name p, cell_prim name (reg_cells (k_width d) (k_regs d) ++ snd (action_cells (k_width d) 0 (k_body d))) = Some p -> forall n' p' ws', In (calyx_CellW n' p' ws') (reg_cells (k_width d) (k_regs d) ++ snd (action_cells (k_width d) 0 (k_body d))) -> n' = name -> p' = p) ->
  (forall n' p ws, In (calyx_CellW n' p ws) (reg_cells (k_width d) (k_regs d) ++ snd (action_cells (k_width d) 0 (k_body d))) -> exists m, n' = cat_name m /\ (p = "std_cat" \/ p = "std_slice" \/ p = "std_pad" \/ p = "std_signext")) ->
  (forall n' p w', In (calyx_Cell n' p w') (reg_cells (k_width d) (k_regs d) ++ snd (action_cells (k_width d) 0 (k_body d))) -> p <> "std_cat") ->
  (forall name p ws, cell_prim name (reg_cells (k_width d) (k_regs d) ++ snd (action_cells (k_width d) 0 (k_body d))) = Some p -> cell_widths name (reg_cells (k_width d) (k_regs d) ++ snd (action_cells (k_width d) 0 (k_body d))) = Some ws -> cell_widths name (dedup_cells (reg_cells (k_width d) (k_regs d) ++ snd (action_cells (k_width d) 0 (k_body d)))) = Some ws) ->
  (forall r, In r (k_regs d) -> not_binop_name r) ->
  (forall r, In r (k_regs d) -> not_unop_name r) ->
  (forall r, In r (k_regs d) -> forall m, r <> cat_name m) ->
  (forall v, In v (action_vars (k_body d)) -> forall m, v <> cat_name m) ->
  action_cells_ok (k_width d) (k_body d) 0 "update" (kalyx_cells d).
Proof.
  intros d Hgn Hcons HconsW HnamesW HcatC HcatW Hnb Hnu Hncatr Hcatv.
  unfold kalyx_cells.
  apply (action_cells_ok_dedup (k_width d) (k_body d) 0 "update" (reg_cells (k_width d) (k_regs d) ++ snd (action_cells (k_width d) 0 (k_body d))) Hcons HconsW HnamesW HcatC HcatW).
  apply (action_cells_ok_app_left (k_width d) (k_body d) 0 "update" (reg_cells (k_width d) (k_regs d)) (snd (action_cells (k_width d) 0 (k_body d)))).
  - apply (action_cells_fresh_reg_cells (k_width d) 0 "update" (k_body d) (k_regs d) Hnb Hnu Hncatr).
  - apply (action_cells_ok_lower (k_width d) 0 "update" (k_body d) Hgn Hcatv).
Qed.

Lemma eval_port_wire_none : forall fuel width regs cells wires v,
  cell_prim v cells = Some "std_wire" ->
  wire_lookup (v ++ ".in") wires = None ->
  eval_port (S fuel) width regs (fun _ => 0) cells wires (v ++ ".out") = 0.
Proof.
  intros. cbn [eval_port]. rewrite is_input_port_out. cbn. rewrite strip_out_app. rewrite H. simpl. rewrite H0. reflexivity.
Qed.

Lemma lower_groups_of_action : forall width n gname a n' ws gs cs,
  lower_action width n gname a = (n', ((ws, gs), cs)) -> lower_groups width n gname a = gs.
Proof.
  intros. unfold lower_groups. rewrite H. cbn [fst snd]. reflexivity.
Qed.

Lemma lower_control_of_action : forall width n gname a n' ws gs cs,
  lower_action width n gname a = (n', ((ws, gs), cs)) -> lower_control width n gname a = cs.
Proof.
  intros. unfold lower_control. rewrite H. cbn [fst snd]. reflexivity.
Qed.

Lemma groups_closed_app : forall f width regs cells wires g1 g2,
  groups_closed f width regs cells wires g1 -> groups_closed f width regs cells wires g2 ->
  groups_closed f width regs cells wires (g1 ++ g2).
Proof.
  intros f width regs cells wires g1. induction g1 as [|g rest IH]; intros g2 Hg1 Hg2; cbn [app groups_closed].
  - exact Hg2.
  - destruct g as [g0 conns | g0 conns].
    + destruct Hg1 as [Hc Hr]. split; [exact Hc | exact (IH g2 Hr Hg2)].
    + exact (IH g2 Hg1 Hg2).
Qed.

Lemma lower_groups_closed : forall fuel width n gname regs cells w a,
  action_closed_ok fuel width n gname regs cells w a ->
  groups_closed (S (fuel - 2)) width regs cells w (lower_groups width n gname a).
Proof.
  intros fuel width n gname regs cells w a. revert fuel width n gname regs cells w.
  induction a as [reg e | lhs e | a1 IHa1 a2 IHa2 | c tb IHtb fb IHfb | mem addr data | | what];
    intros fuel width n gname regs cells w Hcok; unfold lower_groups; cbn [lower_action].
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd groups_closed]. split.
    + rewrite (find_in_cons_in reg rhs (cons (calyx_Conn (reg ++ ".write_en") (calyx_Const 1 1)) (cons (calyx_Conn (gname ++ "[done]") (calyx_Sig (reg ++ ".done"))) nil))).
      cbn [action_closed_ok] in Hcok. destruct Hcok as [Hcrhs Hcports].
      unfold lower_rhs_at in Hcrhs. rewrite Ee in Hcrhs. cbn [fst snd] in Hcrhs. exact Hcrhs.
    + exact I.
  - destruct (lower_expr width n e) as [n1 [[cs rhs] ccl]] eqn:Ee. cbn [fst snd]. reflexivity.
  - simpl in Hcok. destruct Hcok as [Hcok1 Hcok2].
    destruct (lower_action width n (gname ++ "a") a1) as [n1 [[w1 g1] c1]] eqn:Ea1.
    destruct (lower_action width n1 (gname ++ "b") a2) as [n2 [[w2 g2] c2]] eqn:Ea2.
    cbn [fst snd app].
    apply (groups_closed_app (S (fuel - 2)) width regs cells w g1 g2).
    + rewrite <- (lower_groups_of_action width n (gname ++ "a") a1 n1 w1 g1 c1 Ea1).
      apply (IHa1 fuel width n (gname ++ "a") regs cells w Hcok1).
    + replace (fst (lower_action width n (gname ++ "a") a1)) with n1 in Hcok2 by (rewrite Ea1; reflexivity).
      rewrite <- (lower_groups_of_action width n1 (gname ++ "b") a2 n2 w2 g2 c2 Ea2).
      apply (IHa2 fuel width n1 (gname ++ "b") regs cells w Hcok2).
  - simpl in Hcok. destruct Hcok as [Hcokc [Hcokt Hcokf]].
    destruct (lower_expr width n c) as [nc [[gc crhs] ccells]] eqn:Ec.
    destruct (lower_action width nc (gname ++ "t") tb) as [nt [[w1 g1] c1]] eqn:Et.
    destruct (lower_action width nt (gname ++ "f") fb) as [nf [[w2 g2] c2]] eqn:Ef.
    cbn [fst snd app].
    apply (groups_closed_app (S (fuel - 2)) width regs cells w g1 g2).
    + replace (fst (lower_expr width n c)) with nc in Hcokt by (rewrite Ec; reflexivity).
      rewrite <- (lower_groups_of_action width nc (gname ++ "t") tb nt w1 g1 c1 Et).
      apply (IHtb fuel width nc (gname ++ "t") regs cells w Hcokt).
    + replace (fst (lower_action width (fst (nc, (gc, crhs, ccells))) (gname ++ "t") tb)) with nt in Hcokf by (cbn [fst]; rewrite Et; cbn [fst]; reflexivity).
      rewrite <- (lower_groups_of_action width nt (gname ++ "f") fb nf w2 g2 c2 Ef).
      apply (IHfb fuel width nt (gname ++ "f") regs cells w Hcokf).
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma kalyx_semantic_correctness : forall (d : k_design) (regs : string -> nat),
  action_gen_names (k_body d) ->
  16 >= fuel_depth (lower_control (k_width d) 0 "update" (k_body d)) + 4 ->
  0 < k_width d ->
  cells_dot_free (kalyx_cells d) = true ->
  (forall n0 p w0, In (calyx_Cell n0 p w0) (kalyx_cells d) -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  (forall op, In op (action_binops (k_body d)) -> binop_supported op) ->
  action_cells_ok (k_width d) (k_body d) 0 "update" (kalyx_cells d) ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) (kalyx_cells d) <> Some (binop_prim op)) ->
  (forall op, In op (action_unops (k_body d)) -> unop_supported op) ->
  (forall v, In v (action_names (k_body d)) -> not_binop_name v) ->
  (forall v, In v (action_names (k_body d)) -> not_unop_name v) ->
  (forall v, In v (action_names (k_body d)) -> dot_free v = true) ->
  (forall lhs0 e0 e1, In (KAssign lhs0 e0) (sub_actions (k_body d)) -> In (KAssign lhs0 e1) (sub_actions (k_body d)) -> e0 = e1) ->
  (forall v, In v (action_regs (k_body d)) -> ~ In v (action_vars (k_body d))) ->
  (forall v, In v (action_names (k_body d)) -> v <> "") ->
  (forall r, In r (action_regs (k_body d)) -> cell_prim r (kalyx_cells d) = Some "std_reg") ->
  (forall v, In v (action_vars (k_body d)) -> cell_prim v (kalyx_cells d) = Some "std_wire") ->
  action_conns_ok (k_width d) (k_body d) 0 "update" (kalyx_wires d) ->
  action_closed_ok 16 (k_width d) 0 "update" regs (kalyx_cells d) (kalyx_wires d) (k_body d) ->
  action_env_ok (k_body d) (16 - 2) (k_width d) regs (kalyx_cells d) (kalyx_wires d) empty_env ->
  (forall r, In r (action_regs (k_body d)) -> eval_port 14 (k_width d) regs (fun _ => 0) (kalyx_cells d) (kalyx_wires d) (r ++ ".out") = regs r) ->
  control_closed_depth2 2 (S (16 - 2)) (k_width d) regs (kalyx_cells d) (kalyx_wires d) (kalyx_groups d) (schedule_to_control d) ->
  calyx_next_from (k_width d) (kalyx_compile d) regs = fst (exec_action (k_width d) (k_body d) regs empty_env).
Proof.
  intros d regs Hgn Hfd Hgt Hdot Hnames Hbs Hcok Hinv Hus Hnb Hnu Hdf Hssa Hdisjvr Hnn Hregcell Hwire Hconns Hclosed Henvok Hreg Hccd.
  change (fst (exec_control fuel (k_width d) regs (fun _ => 0) (kalyx_cells d) (kalyx_wires d) (kalyx_groups d) (schedule_to_control d)) = fst (exec_action (k_width d) (k_body d) regs empty_env)).
  unfold kalyx_groups, schedule_to_control, kalyx_wires.
  unfold kalyx_wires in Hconns, Hclosed, Hreg, Hccd.
  destruct (lower_action (k_width d) 0 "update" (k_body d)) as [n' [[ws gs] cs]] eqn:E. cbn [fst snd].
  unfold kalyx_groups, schedule_to_control in Hccd. rewrite E in Hccd. cbn [fst snd] in Hccd.
  unfold kalyx_wires in Henvok. rewrite E in Henvok. cbn [fst snd] in Henvok.
  symmetry.
  transitivity (fst (exec_control (4 * 16) (k_width d) regs (fun _ => 0) (kalyx_cells d) ws gs cs)).
  - rewrite <- (lower_groups_of_action (k_width d) 0 "update" (k_body d) n' ws gs cs E).
    rewrite <- (lower_control_of_action (k_width d) 0 "update" (k_body d) n' ws gs cs E).
    apply (lower_action_correct (k_body d) 16 (k_width d) 0 "update" regs empty_env (kalyx_cells d) ws (lower_groups_find_pipe_in_none (k_width d) 0 "update" (k_body d))).
  + exact Hfd.
  + exact Hgt.
  + exact Hdot.
  + exact Hnames.
  + exact Hbs.
  + exact Hcok.
  + exact Hinv.
  + exact Hus.
  + exact Hnb.
  + exact Hnu.
  + exact Hdf.
  + exact Hssa.
  + exact Hdisjvr.
  + exact Hnn.
  + exact Hregcell.
  + exact Hwire.
  + exact Hconns.
  + exact Hclosed.
  + exact Henvok.
  + exact Hreg.
  - symmetry.
    assert (Hnopipe_gs : forall g0 conns, In (calyx_Group g0 conns) gs -> find_pipe_in conns = None).
    { intros g0 conns Hin. apply (lower_groups_find_pipe_in_none (k_width d) 0 "update" (k_body d) g0 conns). rewrite (lower_groups_of_action (k_width d) 0 "update" (k_body d) n' ws gs cs E). exact Hin. }
    apply (exec_control_mono_multi cs 2 (S (16 - 2)) 32 (k_width d) regs (kalyx_cells d) ws gs Hnopipe_gs).
    + change (S (16 - 2) + 2 + 2 + fuel_depth cs <= 32).
      rewrite (lower_control_of_action (k_width d) 0 "update" (k_body d) n' ws gs cs E) in Hfd. lia.
    + exact Hccd.
    + change (32 <= 4 * 16). lia.
Qed.

Lemma kalyx_semantic_correctness_fuel : forall (F : nat) (d : k_design) (regs : string -> nat),
  action_gen_names (k_body d) ->
  F >= fuel_depth (lower_control (k_width d) 0 "update" (k_body d)) + 4 ->
  8 <= F ->
  S (F - 2) + 2 + 2 + fuel_depth (lower_control (k_width d) 0 "update" (k_body d)) <= 32 ->
  0 < k_width d ->
  cells_dot_free (kalyx_cells d) = true ->
  (forall n0 p w0, In (calyx_Cell n0 p w0) (kalyx_cells d) -> (exists op m, n0 = binop_name op ++ nat_suffix m) \/ (exists m, n0 = "inv" ++ nat_suffix m) \/ p = "std_wire" \/ p = "std_reg") ->
  (forall op, In op (action_binops (k_body d)) -> binop_supported op) ->
  action_cells_ok (k_width d) (k_body d) 0 "update" (kalyx_cells d) ->
  (forall m op, cell_prim ("inv" ++ nat_suffix m) (kalyx_cells d) <> Some (binop_prim op)) ->
  (forall op, In op (action_unops (k_body d)) -> unop_supported op) ->
  (forall v, In v (action_names (k_body d)) -> not_binop_name v) ->
  (forall v, In v (action_names (k_body d)) -> not_unop_name v) ->
  (forall v, In v (action_names (k_body d)) -> dot_free v = true) ->
  (forall lhs0 e0 e1, In (KAssign lhs0 e0) (sub_actions (k_body d)) -> In (KAssign lhs0 e1) (sub_actions (k_body d)) -> e0 = e1) ->
  (forall v, In v (action_regs (k_body d)) -> ~ In v (action_vars (k_body d))) ->
  (forall v, In v (action_names (k_body d)) -> v <> "") ->
  (forall r, In r (action_regs (k_body d)) -> cell_prim r (kalyx_cells d) = Some "std_reg") ->
  (forall v, In v (action_vars (k_body d)) -> cell_prim v (kalyx_cells d) = Some "std_wire") ->
  action_conns_ok (k_width d) (k_body d) 0 "update" (kalyx_wires d) ->
  action_closed_ok F (k_width d) 0 "update" regs (kalyx_cells d) (kalyx_wires d) (k_body d) ->
  action_env_ok (k_body d) (F - 2) (k_width d) regs (kalyx_cells d) (kalyx_wires d) empty_env ->
  (forall r, In r (action_regs (k_body d)) -> eval_port (F - 2) (k_width d) regs (fun _ => 0) (kalyx_cells d) (kalyx_wires d) (r ++ ".out") = regs r) ->
  control_closed_depth2 2 (S (F - 2)) (k_width d) regs (kalyx_cells d) (kalyx_wires d) (kalyx_groups d) (schedule_to_control d) ->
  calyx_next_from (k_width d) (kalyx_compile d) regs = fst (exec_action (k_width d) (k_body d) regs empty_env).
Proof.
  intros F d regs Hgn Hfd Hge8 Hmono Hgt Hdot Hnames Hbs Hcok Hinv Hus Hnb Hnu Hdf Hssa Hdisjvr Hnn Hregcell Hwire Hconns Hclosed Henvok Hreg Hccd.
  change (fst (exec_control fuel (k_width d) regs (fun _ => 0) (kalyx_cells d) (kalyx_wires d) (kalyx_groups d) (schedule_to_control d)) = fst (exec_action (k_width d) (k_body d) regs empty_env)).
  unfold kalyx_groups, schedule_to_control, kalyx_wires.
  unfold kalyx_wires in Hconns, Hclosed, Hreg, Hccd.
  destruct (lower_action (k_width d) 0 "update" (k_body d)) as [n' [[ws gs] cs]] eqn:E. cbn [fst snd].
  unfold kalyx_groups, schedule_to_control in Hccd. rewrite E in Hccd. cbn [fst snd] in Hccd.
  unfold kalyx_wires in Henvok. rewrite E in Henvok. cbn [fst snd] in Henvok.
  symmetry.
  transitivity (fst (exec_control (4 * F) (k_width d) regs (fun _ => 0) (kalyx_cells d) ws gs cs)).
  - rewrite <- (lower_groups_of_action (k_width d) 0 "update" (k_body d) n' ws gs cs E).
    rewrite <- (lower_control_of_action (k_width d) 0 "update" (k_body d) n' ws gs cs E).
    apply (lower_action_correct (k_body d) F (k_width d) 0 "update" regs empty_env (kalyx_cells d) ws (lower_groups_find_pipe_in_none (k_width d) 0 "update" (k_body d))).
  + exact Hfd.
  + exact Hgt.
  + exact Hdot.
  + exact Hnames.
  + exact Hbs.
  + exact Hcok.
  + exact Hinv.
  + exact Hus.
  + exact Hnb.
  + exact Hnu.
  + exact Hdf.
  + exact Hssa.
  + exact Hdisjvr.
  + exact Hnn.
  + exact Hregcell.
  + exact Hwire.
  + exact Hconns.
  + exact Hclosed.
  + exact Henvok.
  + exact Hreg.
  - symmetry.
    assert (Hnopipe_gs : forall g0 conns, In (calyx_Group g0 conns) gs -> find_pipe_in conns = None).
    { intros g0 conns Hin. apply (lower_groups_find_pipe_in_none (k_width d) 0 "update" (k_body d) g0 conns). rewrite (lower_groups_of_action (k_width d) 0 "update" (k_body d) n' ws gs cs E). exact Hin. }
    apply (exec_control_mono_multi cs 2 (S (F - 2)) 32 (k_width d) regs (kalyx_cells d) ws gs Hnopipe_gs).
    + change (S (F - 2) + 2 + 2 + fuel_depth cs <= 32).
      rewrite (lower_control_of_action (k_width d) 0 "update" (k_body d) n' ws gs cs E) in Hmono. exact Hmono.
    + exact Hccd.
    + change (32 <= 4 * F). lia.
Qed.
