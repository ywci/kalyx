(*! Kalyx | Design exercising `>=` (cGe -> KBinop "ge"). *)
(*! Kalyx | Designs exercising the remaining unsigned comparisons: `>` (cGt),
    `<=` (cLe) and `>=` (cGe), which desugar to KBinop "gt"/"le"/"ge".
    Together with dsllt (`<`), dslif (`==`) and dslneq (`!=`) these complete
    the unsigned comparison coverage. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslge_reg_t := KRa | KRb | KR.
Definition dslge_Rf (_ : dslge_reg_t) : type := bits_t 32.
Inductive dslge_rule_name_t := KW.

Definition dslge_urules (rl : dslge_rule_name_t) : uaction dslge_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ if (read0(KRa) >= read0(KRb)) then write0(KR, |32`d1|) else write0(KR, |32`d2|) }}
  end.

Definition dslge_rules := tc_rules dslge_Rf empty_Sigma dslge_urules.

Definition dslge_reg_name (r : dslge_reg_t) : string :=
  match r with KRa => "ra" | KRb => "rb" | KR => "r" end.

Definition dslge : k_design :=
  {| k_name := "dslge"; k_inputs := nil; k_width := 32; k_regs := (cons "r" (cons "ra" (cons "rb" nil))); k_init := (fun _ => 0);
     k_body := desugar_action dslge_Rf empty_Sigma dslge_reg_name (dslge_rules KW) |}.

Lemma dslge_ge : k_body dslge =
  KIf (KBinop "ge" (KRead "ra") (KRead "rb")) (KWrite "r" (KConst 1)) (KWrite "r" (KConst 2)).
Proof. vm_compute. reflexivity. Qed.
