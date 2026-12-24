(*! Kalyx | Design defined via the real Kōika frontend DSL: if with a `<`
    (unsigned less-than) condition, which desugars to KBinop "lt". *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dsllt_reg_t := KR.
Definition dsllt_Rf (_ : dsllt_reg_t) : type := bits_t 32.
Inductive dsllt_rule_name_t := KW.

Definition dsllt_urules (rl : dsllt_rule_name_t) : uaction dsllt_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ if (read0(KR) < |32`d1|) then write0(KR, |32`d1|) else write0(KR, |32`d2|) }}
  end.

Definition dsllt_rules := tc_rules dsllt_Rf empty_Sigma dsllt_urules.

Definition dsllt_reg_name (r : dsllt_reg_t) : string :=
  match r with KR => "r" end.

Definition dsllt : k_design :=
  {| k_name := "dsllt"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action dsllt_Rf empty_Sigma dsllt_reg_name (dsllt_rules KW) |}.

Lemma dsllt_lt : k_body dsllt =
  KIf (KBinop "lt" (KRead "r") (KConst 1)) (KWrite "r" (KConst 1)) (KWrite "r" (KConst 2)).
Proof. vm_compute. reflexivity. Qed.
