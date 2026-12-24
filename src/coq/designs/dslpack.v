(*! Kalyx | Design exercising `pack`/`unpack` on scalar values.  `pack`/`unpack`
    of a `bits_t` are identity (a scalar is already its own flat bits); the
    struct/array flattening is the follow-up step. *)
From Coq Require Import Strings.String Lists.List.
From Coq Require Import NArith Arith Lia.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar KalyxSemantics.
Open Scope string_scope.

Inductive dslpack_reg_t := KR.
Definition dslpack_Rf (_ : dslpack_reg_t) : type := bits_t 32.
Inductive dslpack_rule_name_t := KW.

Definition dslpack_urules (rl : dslpack_rule_name_t) : uaction dslpack_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, pack(read0(KR))) }}
  end.

Definition dslpack_rules := tc_rules dslpack_Rf empty_Sigma dslpack_urules.

Definition dslpack_reg_name (r : dslpack_reg_t) : string :=
  match r with KR => "r" end.

Definition dslpack : k_design :=
  {| k_name := "dslpack"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action dslpack_Rf empty_Sigma dslpack_reg_name (dslpack_rules KW) |}.

Lemma dslpack_pack : k_body dslpack = KWrite "r" (KRead "r").
Proof. vm_compute. reflexivity. Qed.

Definition example_struct_type :=
  struct_t {| struct_name := "s"; struct_fields := [("a", bits_t 8); ("b", bits_t 8)] |}.
Definition example_struct := KFields [KScalar (KConst 1); KScalar (KConst 2)].

Lemma pack_flatten_example : pack_flatten example_struct_type example_struct =
  KBinop "add" (KBinop "lsl" (KConst 1) (KConst 8))
               (KBinop "add" (KBinop "lsl" (KConst 2) (KConst 0)) (KConst 0)).
Proof. vm_compute. reflexivity. Qed.

Definition example_const_struct : type_denote example_struct_type :=
  (Vect.Bits.of_nat 8 1, (Vect.Bits.of_nat 8 2, tt)).

(* pack of a constant struct folds to its flat nat via bits_of_value. *)
Lemma pack_const_struct : Vect.Bits.to_nat (bits_of_value example_const_struct) = 258.
Proof. vm_compute. reflexivity. Qed.

(* type_depth is the well-founded measure for the struct/array split. *)
Lemma type_depth_example : type_depth example_struct_type = 1.
Proof. vm_compute. reflexivity. Qed.

(* unpack_split mirrors bits_of_value: split the flat vector into fields. *)
Lemma unpack_split_example : unpack_split example_struct_type (KConst 0) =
  KFields [KScalar (slice_k (KConst 0) 8 8); KScalar (slice_k (KConst 0) 0 8)].
Proof. vm_compute. reflexivity. Qed.

(* pack_flatten and unpack_split are inverse on the flat bit-vector (a constant
   instance; the general proof needs the Nat bit-manipulation lemmas). *)
Lemma unpack_split_roundtrip_const : forall regs env,
  eval_expr 16 regs env (pack_flatten example_struct_type (unpack_split example_struct_type (KConst 258))) = 258.
Proof. intros. vm_compute. reflexivity. Qed.

Lemma shiftl_shiftr_mod_test : forall v, Nat.shiftl (Nat.shiftr v 8) 8 + v mod 256 = v.
Proof. intros. apply shiftl_shiftr_mod. Qed.

Lemma mod_add_pred : forall a m, m <> 0 -> 0 < a < m ->
  Nat.modulo (a + m - 1) m = a - 1.
Proof.
  intros a m Hm [Ha Hlt].
  replace (a + m - 1) with ((a - 1) + 1 * m) by lia.
  rewrite Nat.mod_add by auto.
  rewrite Nat.mod_small; lia.
Qed.

Lemma mod_add_pred_test : Nat.modulo (256 + 65536 - 1) 65536 = 255.
Proof. vm_compute. reflexivity. Qed.

Lemma mask_eval : forall width regs env sz,
  1 <= sz <= width ->
  eval_expr width regs env (KBinop "sub" (KBinop "lsl" (KConst 1) (KConst sz)) (KConst 1)) = 2^sz - 1.
Proof.
  intros width regs env sz [Hsz1 Hszw]. cbn.
  rewrite Nat.shiftl_mul_pow2. rewrite Nat.mul_1_l.
  set (x := Nat.modulo (2^sz) (2^width)).
  destruct (Nat.lt_ge_cases sz width) as [Hlt | Hge].
  - assert (Hx: x = 2^sz).
    { subst x. apply Nat.mod_small. apply (Nat.pow_lt_mono_r 2 sz width); lia. }
    rewrite Hx. apply (mod_add_pred (2^sz) (2^width)); [apply Nat.pow_nonzero; lia | split; [apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia | apply (Nat.pow_lt_mono_r 2 sz width); lia]].
  - assert (Hszw_eq: sz = width) by lia. subst.
    assert (Hx: x = 0).
    { subst x. apply Nat.mod_same. apply Nat.pow_nonzero; lia. }
    rewrite Hx. rewrite Nat.add_0_l. apply Nat.mod_small. apply Nat.sub_lt; [apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia | lia].
Qed.

Lemma slice_eval : forall width regs env e off sz,
  1 <= sz <= width ->
  eval_expr width regs env (slice_k e off sz) = Nat.land (Nat.shiftr (eval_expr width regs env e) off) (2^sz - 1).
Proof.
  intros width regs env e off sz H. unfold slice_k.
  change (Nat.land (Nat.shiftr (eval_expr width regs env e) off) (eval_expr width regs env (KBinop "sub" (KBinop "lsl" (KConst 1) (KConst sz)) (KConst 1))) = Nat.land (Nat.shiftr (eval_expr width regs env e) off) (2^sz - 1)).
  rewrite (mask_eval width regs env sz H). reflexivity.
Qed.

Lemma slice_eval_test : forall regs env,
  eval_expr 16 regs env (slice_k (KConst 258) 8 8) = 1.
Proof. intros. rewrite (slice_eval 16 regs env (KConst 258) 8 8) by lia. vm_compute. reflexivity. Qed.

Lemma land_mask : forall a n, Nat.land a (2^n - 1) = a mod 2^n.
Proof.
  intros a n.
  rewrite <- (Nat.land_ones a n).
  f_equal. rewrite Nat.ones_equiv. rewrite <- Nat.sub_1_r. reflexivity.
Qed.

Lemma land_mask_test : forall a, Nat.land a (2^8 - 1) = a mod 256.
Proof. intros. apply (land_mask a 8). Qed.

(* pack_flatten (unpack_split e) for the two-field struct reduces to the
   split-then-recombine expression; the trailing add(lsl s 0) 0 is the single
   low field. *)
Lemma pack_flatten_unpack_split_2field : forall e,
  pack_flatten example_struct_type (unpack_split example_struct_type e) =
  KBinop "add" (KBinop "lsl" (slice_k e 8 8) (KConst 8)) (KBinop "add" (KBinop "lsl" (slice_k e 0 8) (KConst 0)) (KConst 0)).
Proof. intros. vm_compute. reflexivity. Qed.

Lemma eval_add : forall width regs env l r,
  eval_expr width regs env (KBinop "add" l r) = Nat.modulo (eval_expr width regs env l + eval_expr width regs env r) (2^width).
Proof. intros. cbn. reflexivity. Qed.
Lemma eval_lsl : forall width regs env l r,
  eval_expr width regs env (KBinop "lsl" l r) = Nat.modulo (Nat.shiftl (eval_expr width regs env l) (eval_expr width regs env r)) (2^width).
Proof. intros. cbn. reflexivity. Qed.
Lemma eval_and : forall width regs env l r,
  eval_expr width regs env (KBinop "and" l r) = Nat.land (eval_expr width regs env l) (eval_expr width regs env r).
Proof. intros. cbn. reflexivity. Qed.
Lemma eval_lsr : forall width regs env l r,
  eval_expr width regs env (KBinop "lsr" l r) = Nat.shiftr (eval_expr width regs env l) (eval_expr width regs env r).
Proof. intros. cbn. reflexivity. Qed.
Lemma eval_sub : forall width regs env l r,
  eval_expr width regs env (KBinop "sub" l r) = Nat.modulo (eval_expr width regs env l + 2^width - eval_expr width regs env r) (2^width).
Proof. intros. cbn. reflexivity. Qed.

Lemma eval_add_lsl0_0 : forall width regs env s,
  eval_expr width regs env (KBinop "add" (KBinop "lsl" s (KConst 0)) (KConst 0)) = Nat.modulo (eval_expr width regs env s) (2^width).
Proof.
  intros. rewrite eval_add. rewrite eval_lsl. cbn [eval_expr].
  rewrite Nat.shiftl_0_r. rewrite Nat.add_0_r. rewrite Nat.Div0.mod_mod. reflexivity.
Qed.

Lemma recombine_eq : forall width v,
  16 <= width -> v < 2^16 ->
  (Nat.shiftl (Nat.shiftr v 8 mod 2^8) 8 mod 2^width + (v mod 2^8) mod 2^width) mod 2^width = v.
Proof.
  intros width v Hw Hv.
  rewrite (Nat.mod_small (v mod 2^8) (2^width)) by
    (apply Nat.lt_le_trans with (m := 2^8);
     [apply Nat.mod_upper_bound; apply Nat.pow_nonzero; lia |
      apply (Nat.pow_le_mono_r 2 8 width); [lia | lia]]).
  rewrite (Nat.mod_small (Nat.shiftl (Nat.shiftr v 8 mod 2^8) 8) (2^width)) by
    (rewrite Nat.shiftl_mul_pow2;
     apply Nat.lt_le_trans with (m := 2^8 * 2^8);
     [apply Nat.mul_lt_mono_pos_r; [apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia | apply Nat.mod_upper_bound; apply Nat.pow_nonzero; lia] |
      rewrite <- (Nat.pow_add_r 2 8 8); apply (Nat.pow_le_mono_r 2 (8+8) width); [lia | lia]]).
  rewrite (Nat.mod_small (Nat.shiftr v 8) (2^8)) by
    (rewrite Nat.shiftr_div_pow2;
     apply (Nat.Div0.div_lt_upper_bound _ (2^8) (2^8));
     rewrite <- (Nat.pow_add_r 2 8 8); change (2^(8+8)) with (2^16); exact Hv).
  rewrite (shiftl_shiftr_mod v 8).
  rewrite Nat.mod_small by (apply Nat.lt_le_trans with (m := 2^16); [exact Hv | apply (Nat.pow_le_mono_r 2 16 width); [lia | lia]]).
  reflexivity.
Qed.

Lemma unpack_split_roundtrip_2field : forall width regs env e,
  16 <= width ->
  eval_expr width regs env e < 2^16 ->
  eval_expr width regs env (pack_flatten example_struct_type (unpack_split example_struct_type e)) = eval_expr width regs env e.
Proof.
  intros width regs env e Hw Hv.
  rewrite pack_flatten_unpack_split_2field. unfold slice_k.
  repeat rewrite eval_add. repeat rewrite eval_lsl. repeat rewrite eval_and. repeat rewrite eval_lsr.
  repeat rewrite (mask_eval width regs env 8) by lia.
  cbn [eval_expr].
  rewrite (land_mask (Nat.shiftr (eval_expr width regs env e) 8) 8).
  rewrite Nat.shiftr_0_r.
  rewrite (land_mask (eval_expr width regs env e) 8).
  rewrite Nat.shiftl_0_r. rewrite Nat.add_0_r. rewrite Nat.Div0.mod_mod.
  apply (recombine_eq width (eval_expr width regs env e)); [exact Hw | exact Hv].
Qed.

(* General round-trip (pack_flatten . unpack_split = id) — base cases for the
   scalar leaves; the struct/array field recombine generalizes recombine_eq. *)
Lemma pack_flatten_unpack_split_bits : forall sz e,
  pack_flatten (bits_t sz) (unpack_split (bits_t sz) e) = e.
Proof. intros. cbn. reflexivity. Qed.

Lemma pack_flatten_unpack_split_enum : forall sig e,
  pack_flatten (enum_t sig) (unpack_split (enum_t sig) e) = e.
Proof. intros. cbn. reflexivity. Qed.

Lemma pack_flatten_unpack_split_bits_test : forall e,
  pack_flatten (bits_t 16) (unpack_split (bits_t 16) e) = e.
Proof. intro. apply pack_flatten_unpack_split_bits. Qed.

(* Generalized split-then-recombine: the high sz bits at offset n plus the low
   n bits recover v, for v < 2^(n+sz).  Subsumes recombine_eq (n = sz = 8). *)
Lemma recombine_eq_gen : forall width n sz v,
  sz <= width -> n + sz <= width -> v < 2^(n+sz) ->
  (Nat.shiftl (Nat.shiftr v n mod 2^sz) n mod 2^width + (v mod 2^n) mod 2^width) mod 2^width = v.
Proof.
  intros width n sz v Hsz Hnsz Hv.
  rewrite (Nat.mod_small (v mod 2^n) (2^width)) by
    (apply Nat.lt_le_trans with (m := 2^n);
     [apply Nat.mod_upper_bound; apply Nat.pow_nonzero; lia |
      apply (Nat.pow_le_mono_r 2 n width); [lia | lia]]).
  rewrite (Nat.mod_small (Nat.shiftl (Nat.shiftr v n mod 2^sz) n) (2^width)) by
    (rewrite Nat.shiftl_mul_pow2;
     apply Nat.lt_le_trans with (m := 2^n * 2^sz);
     [rewrite <- (Nat.mul_comm (2^sz) (2^n));
      apply (Nat.mul_lt_mono_pos_r (2^n) (Nat.shiftr v n mod 2^sz) (2^sz));
      [apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia | apply Nat.mod_upper_bound; apply Nat.pow_nonzero; lia] |
      rewrite <- (Nat.pow_add_r 2 n sz); apply (Nat.pow_le_mono_r 2 (n+sz) width); [lia | lia]]).
  rewrite (Nat.mod_small (Nat.shiftr v n) (2^sz)) by
    (rewrite Nat.shiftr_div_pow2;
     apply (Nat.Div0.div_lt_upper_bound _ (2^n) (2^sz));
     rewrite <- (Nat.pow_add_r 2 n sz); exact Hv).
  rewrite (shiftl_shiftr_mod v n).
  rewrite Nat.mod_small by (apply Nat.lt_le_trans with (m := 2^(n+sz)); [exact Hv | apply (Nat.pow_le_mono_r 2 (n+sz) width); [lia | lia]]).
  reflexivity.
Qed.

Lemma recombine_eq_gen_test : forall width v,
  16 <= width -> v < 2^16 ->
  (Nat.shiftl (Nat.shiftr v 8 mod 2^8) 8 mod 2^width + (v mod 2^8) mod 2^width) mod 2^width = v.
Proof. intros width v Hw Hv. apply (recombine_eq_gen width 8 8 v); [lia | lia | exact Hv]. Qed.

(* shiftr of a masked value equals the shiftr masked to sz bits — the lemma
   that lets the n-element recombine induction peel one field at a time. *)
Lemma shiftr_mod : forall v n sz,
  Nat.shiftr (v mod 2^(n+sz)) n = Nat.shiftr v n mod 2^sz.
Proof.
  intros v n sz.
  rewrite Nat.shiftr_div_pow2, Nat.shiftr_div_pow2.
  rewrite (Nat.pow_add_r 2 n sz).
  rewrite (Nat.Div0.mod_mul_r v (2^n) (2^sz)).
  rewrite (Nat.mul_comm (2^n) ((v / 2^n) mod 2^sz)).
  rewrite (Nat.div_add (v mod 2^n) ((v / 2^n) mod 2^sz) (2^n)) by (apply Nat.pow_nonzero; lia).
  rewrite (Nat.div_small (v mod 2^n) (2^n)) by (apply Nat.mod_upper_bound; apply Nat.pow_nonzero; lia).
  rewrite Nat.add_0_l. reflexivity.
Qed.

Lemma shiftr_mod_test : forall v, Nat.shiftr (v mod 2^16) 8 = Nat.shiftr v 8 mod 256.
Proof. intro. apply (shiftr_mod v 8 8). Qed.

(* The smaller-modulus idempotence: (v mod 2^(n+sz)) mod 2^n = v mod 2^n. *)
Lemma mod_mod_small : forall v n sz,
  (v mod 2^(n+sz)) mod 2^n = v mod 2^n.
Proof.
  intros v n sz.
  rewrite (Nat.pow_add_r 2 n sz).
  rewrite (Nat.Div0.mod_mul_r v (2^n) (2^sz)).
  rewrite (Nat.mul_comm (2^n) ((v / 2^n) mod 2^sz)).
  rewrite (Nat.mod_add (v mod 2^n) ((v / 2^n) mod 2^sz) (2^n)) by (apply Nat.pow_nonzero; lia).
  rewrite (Nat.mod_small (v mod 2^n) (2^n)) by (apply Nat.mod_upper_bound; apply Nat.pow_nonzero; lia).
  reflexivity.
Qed.

Lemma mod_mod_small_test : forall v, (v mod 2^16) mod 256 = v mod 256.
Proof. intro. apply (mod_mod_small v 8 8). Qed.

(* The low n+sz bits recombine: recombine_eq_gen applied to the masked value,
   composed with shiftr_mod + mod_mod_small.  This is the exact pattern the
   n-element fold applies once per element. *)
Lemma low16_recombine : forall width v,
  16 <= width ->
  (Nat.shiftl (Nat.shiftr v 8 mod 2^8) 8 mod 2^width + (v mod 2^8) mod 2^width) mod 2^width = v mod 2^(8+8).
Proof.
  intros width v Hw.
  rewrite <- (recombine_eq_gen width 8 8 (v mod 2^(8+8))); [| lia | lia | apply Nat.mod_upper_bound; apply Nat.pow_nonzero; lia].
  f_equal. f_equal.
  - rewrite (shiftr_mod v 8 8). rewrite (Nat.Div0.mod_mod (Nat.shiftr v 8) (2^8)). reflexivity.
  - rewrite (mod_mod_small v 8 8). reflexivity.
Qed.

Lemma low16_recombine_test : forall width v,
  16 <= width ->
  (Nat.shiftl (Nat.shiftr v 8 mod 2^8) 8 mod 2^width + (v mod 2^8) mod 2^width) mod 2^width = v mod 2^(8+8).
Proof. intros. apply low16_recombine. exact H. Qed.

(* low_recombine: the arbitrary-split per-element step of the n-element fold —
   recombine_eq_gen at (n, 8) on the masked value, with shiftr_mod/mod_mod_small
   threading the LHS.  Subsumes low16_recombine (n = 8). *)
Lemma low_recombine : forall width n v,
  n + 8 <= width ->
  (Nat.shiftl (Nat.shiftr v n mod 2^8) n mod 2^width + (v mod 2^n) mod 2^width) mod 2^width = v mod 2^(n+8).
Proof.
  intros width n v Hw.
  rewrite <- (recombine_eq_gen width n 8 (v mod 2^(n+8))); [| lia | lia | apply Nat.mod_upper_bound; apply Nat.pow_nonzero; lia].
  f_equal. f_equal.
  - rewrite (shiftr_mod v n 8). rewrite (Nat.Div0.mod_mod (Nat.shiftr v n) (2^8)). reflexivity.
  - rewrite (mod_mod_small v n 8). reflexivity.
Qed.

Lemma low_recombine_test : forall width v,
  16 <= width ->
  (Nat.shiftl (Nat.shiftr v 8 mod 2^8) 8 mod 2^width + (v mod 2^8) mod 2^width) mod 2^width = v mod 2^(8+8).
Proof. intros. apply (low_recombine width 8 v); lia. Qed.

(* n-element (bits_t 8) array recombine, via top-level split/flatten mirrors of
   unpack_split/pack_flatten's array case. *)
Fixpoint split_elems8 (n : nat) (e : k_expr) : list k_struct :=
  match n with
  | 0 => nil
  | S n' => KScalar (slice_k e (Bits.rmul n' 8) 8) :: split_elems8 n' e
  end.

Fixpoint flatten_elems8 (fs : list k_struct) : k_expr :=
  match fs with
  | [] => KConst 0
  | f :: fs' => KBinop "add" (KBinop "lsl" (pack_flatten (bits_t 8) f) (KConst (Bits.rmul (List.length fs') 8))) (flatten_elems8 fs')
  end.

Lemma split_elems8_length : forall n e, List.length (split_elems8 n e) = n.
Proof. induction n; intros; cbn; [reflexivity | rewrite IHn; reflexivity]. Qed.

Lemma flatten_split_elems8_mod : forall width n e regs env,
  n * 8 <= width ->
  eval_expr width regs env (flatten_elems8 (split_elems8 n e)) = eval_expr width regs env e mod 2^(n*8).
Proof.
  induction n as [| n' IH]; intros e regs env Hw.
  - cbn. change (2 ^ (0 * 8)) with 1. symmetry. apply (Nat.mod_1_r (eval_expr width regs env e)).
  - cbn [split_elems8 flatten_elems8 pack_flatten].
    rewrite split_elems8_length. rewrite Bits.rmul_correct.
    rewrite (Nat.mul_succ_l n' 8).
    unfold slice_k.
    repeat rewrite eval_add. repeat rewrite eval_lsl. repeat rewrite eval_and. repeat rewrite eval_lsr.
    repeat rewrite (mask_eval width regs env 8) by lia.
    cbn [eval_expr].
    rewrite (land_mask (Nat.shiftr (eval_expr width regs env e) (n'*8)) 8).
    rewrite IH by lia.
    rewrite (Nat.add_mod (Nat.modulo (Nat.shiftl (Nat.shiftr (eval_expr width regs env e) (n'*8) mod 2^8) (n'*8)) (2^width)) (eval_expr width regs env e mod 2^(n'*8)) (2^width)) by (apply Nat.pow_nonzero; lia).
    rewrite (Nat.Div0.mod_mod (Nat.shiftl (Nat.shiftr (eval_expr width regs env e) (n'*8) mod 2^8) (n'*8)) (2^width)).
    rewrite (low_recombine width (n'*8) (eval_expr width regs env e)); [reflexivity | lia].
Qed.

Definition arr_ty (n : nat) := array_t {| array_type := bits_t 8; array_len := n |}.

Lemma pack_flatten_unpack_split_3elem : forall e,
  pack_flatten (arr_ty 3) (unpack_split (arr_ty 3) e) =
  KBinop "add" (KBinop "lsl" (slice_k e 16 8) (KConst 16))
    (KBinop "add" (KBinop "lsl" (slice_k e 8 8) (KConst 8))
      (KBinop "add" (KBinop "lsl" (slice_k e 0 8) (KConst 0)) (KConst 0))).
Proof. intros. vm_compute. reflexivity. Qed.

Lemma array_roundtrip_3elem : forall width regs env e,
  24 <= width ->
  eval_expr width regs env e < 2^24 ->
  eval_expr width regs env (pack_flatten (arr_ty 3) (unpack_split (arr_ty 3) e)) = eval_expr width regs env e.
Proof.
  intros width regs env e Hw Hv.
  rewrite pack_flatten_unpack_split_3elem.
  unfold slice_k.
  repeat rewrite eval_add. repeat rewrite eval_lsl. repeat rewrite eval_and. repeat rewrite eval_lsr.
  repeat rewrite (mask_eval width regs env 8) by lia.
  cbn [eval_expr].
  rewrite (land_mask (Nat.shiftr (eval_expr width regs env e) 16) 8).
  rewrite (land_mask (Nat.shiftr (eval_expr width regs env e) 8) 8).
  rewrite Nat.shiftr_0_r.
  rewrite (land_mask (eval_expr width regs env e) 8).
  rewrite Nat.shiftl_0_r. rewrite Nat.add_0_r. rewrite Nat.Div0.mod_mod.
  rewrite (low_recombine width 8 (eval_expr width regs env e)) by lia.
  rewrite <- (Nat.mod_small (eval_expr width regs env e mod 2^(8+8)) (2^width)) by (apply Nat.lt_le_trans with (m := 2^(8+8)); [apply Nat.mod_upper_bound; apply Nat.pow_nonzero; lia | apply (Nat.pow_le_mono_r 2 (8+8) width); [lia | lia]]).
  apply (recombine_eq_gen width 16 8 (eval_expr width regs env e)); [lia | lia | exact Hv].
Qed.

(* The general-n array wiring: unpack_split reduces to the top-level mirror,
   and pack_flatten of KElems reduces to flatten_elems8. *)
Lemma unpack_split_arr_eq : forall n e,
  unpack_split (arr_ty n) e = KElems (split_elems8 n e).
Proof. intros. vm_compute. reflexivity. Qed.

Lemma pack_kelems_reduce : forall n es,
  pack_flatten (arr_ty n) (KElems es) = flatten_elems8 es.
Proof.
  induction es as [| f fs' IH]; intros.
  - cbn. reflexivity.
  - cbn. f_equal. f_equal. cbn in IH. exact IH.
Qed.

Lemma pack_unpack_arr_reduce : forall n e,
  pack_flatten (arr_ty n) (unpack_split (arr_ty n) e) = flatten_elems8 (split_elems8 n e).
Proof. intros. rewrite unpack_split_arr_eq. apply (pack_kelems_reduce n (split_elems8 n e)). Qed.

Lemma array_roundtrip : forall width n e regs env,
  n * 8 <= width ->
  eval_expr width regs env e < 2^(n*8) ->
  eval_expr width regs env (pack_flatten (arr_ty n) (unpack_split (arr_ty n) e)) = eval_expr width regs env e.
Proof.
  intros width n e regs env Hw Hv.
  rewrite (pack_unpack_arr_reduce n e).
  rewrite (flatten_split_elems8_mod width n e regs env Hw).
  rewrite Nat.mod_small; [reflexivity | exact Hv].
Qed.

(* Variable-width struct round-trip: two fields of different sizes (8 and 16),
   demonstrating the suffix-sum offsets (struct_fields_sz'). *)
Definition var_struct_ty := struct_t {| struct_name := "s"; struct_fields := [("a", bits_t 8); ("b", bits_t 16)] |}.

Lemma pack_flatten_unpack_split_varstruct : forall e,
  pack_flatten var_struct_ty (unpack_split var_struct_ty e) =
  KBinop "add" (KBinop "lsl" (slice_k e 16 8) (KConst 16))
    (KBinop "add" (KBinop "lsl" (slice_k e 0 16) (KConst 0)) (KConst 0)).
Proof. intros. vm_compute. reflexivity. Qed.

Lemma var_struct_roundtrip : forall width regs env e,
  24 <= width ->
  eval_expr width regs env e < 2^24 ->
  eval_expr width regs env (pack_flatten var_struct_ty (unpack_split var_struct_ty e)) = eval_expr width regs env e.
Proof.
  intros width regs env e Hw Hv.
  rewrite pack_flatten_unpack_split_varstruct.
  unfold slice_k.
  repeat rewrite eval_add. repeat rewrite eval_lsl. repeat rewrite eval_and. repeat rewrite eval_lsr.
  repeat rewrite (mask_eval width regs env 8) by lia.
  rewrite (mask_eval width regs env 16) by lia.
  cbn [eval_expr].
  rewrite (land_mask (Nat.shiftr (eval_expr width regs env e) 16) 8).
  rewrite Nat.shiftr_0_r.
  rewrite (land_mask (eval_expr width regs env e) 16).
  rewrite Nat.shiftl_0_r. rewrite Nat.add_0_r. rewrite Nat.Div0.mod_mod.
  apply (recombine_eq_gen width 16 8 (eval_expr width regs env e)); [lia | lia | exact Hv].
Qed.
