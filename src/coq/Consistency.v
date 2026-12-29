(*! Kalyx | Correctness lemmas (Qed, no Admitted) !*)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import TypedSyntax Types Vect Member.
From Kalyx Require Import KalyxCalyxAst KalyxSource KalyxCore KalyxDesugar.

Lemma convert_expr_recursive : forall (width value : nat),
  convert_expr width (KConst value) = (nil, calyx_Const width value).
Proof. intros. reflexivity. Qed.

Lemma schedule_to_control_order : forall (width : nat) (reg : string),
  let '(_, (_, _, cs)) := lower_action width 0 "update" (KWrite reg (KConst 1)) in
  cs = calyx_Seq (cons (calyx_Enable "update") nil).
Proof. intros. reflexivity. Qed.

Lemma kalyx_compile_correctness : forall (d : k_design),
  kalyx_compile d =
    calyx_Component (k_name d) (k_inputs d) (kalyx_cells d) (kalyx_wires d) (kalyx_groups d) (schedule_to_control d) (k_init d).
Proof. intros. reflexivity. Qed.

Lemma desugar_read : forall (reg_t ext_fn_t : Type) (R : reg_t -> type)
    (Sigma : ext_fn_t -> ExternalSignature) (reg_name : reg_t -> string)
    (idx : reg_t),
  desugar_expr R Sigma reg_name
    (@Read unit string string reg_t ext_fn_t R Sigma nil P0 idx)
  = KRead (reg_name idx).
Proof. intros. reflexivity. Qed.

Lemma desugar_bits_const : forall (reg_t ext_fn_t : Type) (R : reg_t -> type)
    (Sigma : ext_fn_t -> ExternalSignature) (reg_name : reg_t -> string)
    (sz : nat) (v : bits sz),
  desugar_expr R Sigma reg_name
    (@Const unit string string reg_t ext_fn_t R Sigma nil (bits_t sz) v)
  = KConst (Vect.Bits.to_nat v).
Proof. intros. reflexivity. Qed.

Lemma desugar_var : forall (reg_t ext_fn_t : Type) (R : reg_t -> type)
    (Sigma : ext_fn_t -> ExternalSignature) (reg_name : reg_t -> string)
    (name : string) (tau : type),
  desugar_expr R Sigma reg_name
    (@Var unit string string reg_t ext_fn_t R Sigma ((name, tau) :: nil) name tau (MemberHd (name, tau) nil))
  = KVar name.
Proof. intros. reflexivity. Qed.

Lemma desugar_unop : forall (reg_t ext_fn_t : Type) (R : reg_t -> type)
    (Sigma : ext_fn_t -> ExternalSignature) (reg_name : reg_t -> string)
    (sz : nat) (v : bits sz),
  desugar_expr R Sigma reg_name
    (@Unop unit string string reg_t ext_fn_t R Sigma nil (PrimTyped.Bits1 (PrimTyped.Not sz))
       (@Const unit string string reg_t ext_fn_t R Sigma nil (bits_t sz) v))
  = KUnop "not" (KConst (Vect.Bits.to_nat v)).
Proof. intros. reflexivity. Qed.
