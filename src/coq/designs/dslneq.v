(*! Kalyx | Design defined via the real Kōika frontend DSL: if with a `!=`
    (not-equal) condition, which desugars to KBinop "neq". *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslneq_reg_t := KR.
Definition dslneq_Rf (_ : dslneq_reg_t) : type := bits_t 32.
Inductive dslneq_rule_name_t := KW.

Definition dslneq_urules (rl : dslneq_rule_name_t) : uaction dslneq_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ if (read0(KR) != |32`d0|) then write0(KR, |32`d1|) else write0(KR, |32`d2|) }}
  end.

Definition dslneq_rules := tc_rules dslneq_Rf empty_Sigma dslneq_urules.

Definition dslneq_reg_name (r : dslneq_reg_t) : string :=
  match r with KR => "r" end.

Definition dslneq : k_design :=
  {| k_name := "dslneq"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action dslneq_Rf empty_Sigma dslneq_reg_name (dslneq_rules KW) |}.

Lemma dslneq_neq : k_body dslneq =
  KIf (KBinop "neq" (KRead "r") (KConst 0)) (KWrite "r" (KConst 1)) (KWrite "r" (KConst 2)).
Proof. vm_compute. reflexivity. Qed.
