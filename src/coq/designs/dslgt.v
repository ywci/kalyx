(*! Kalyx | Design exercising `>` (cGt -> KBinop "gt"). *)
(*! Kalyx | Designs exercising the remaining unsigned comparisons: `>` (cGt),
    `<=` (cLe) and `>=` (cGe), which desugar to KBinop "gt"/"le"/"ge".
    Together with dsllt (`<`), dslif (`==`) and dslneq (`!=`) these complete
    the unsigned comparison coverage. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslgt_reg_t := KRa | KRb | KR.
Definition dslgt_Rf (_ : dslgt_reg_t) : type := bits_t 32.
Inductive dslgt_rule_name_t := KW.

Definition dslgt_urules (rl : dslgt_rule_name_t) : uaction dslgt_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ if (read0(KRa) > read0(KRb)) then write0(KR, |32`d1|) else write0(KR, |32`d2|) }}
  end.

Definition dslgt_rules := tc_rules dslgt_Rf empty_Sigma dslgt_urules.

Definition dslgt_reg_name (r : dslgt_reg_t) : string :=
  match r with KRa => "ra" | KRb => "rb" | KR => "r" end.

Definition dslgt : k_design :=
  {| k_name := "dslgt"; k_inputs := nil; k_width := 32; k_regs := (cons "r" (cons "ra" (cons "rb" nil))); k_init := (fun _ => 0);
     k_body := desugar_action dslgt_Rf empty_Sigma dslgt_reg_name (dslgt_rules KW) |}.

Lemma dslgt_gt : k_body dslgt =
  KIf (KBinop "gt" (KRead "ra") (KRead "rb")) (KWrite "r" (KConst 1)) (KWrite "r" (KConst 2)).
Proof. vm_compute. reflexivity. Qed.

