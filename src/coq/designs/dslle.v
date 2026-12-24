(*! Kalyx | Design exercising `<=` (cLe -> KBinop "le"). *)
(*! Kalyx | Designs exercising the remaining unsigned comparisons: `>` (cGt),
    `<=` (cLe) and `>=` (cGe), which desugar to KBinop "gt"/"le"/"ge".
    Together with dsllt (`<`), dslif (`==`) and dslneq (`!=`) these complete
    the unsigned comparison coverage. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslle_reg_t := KRa | KRb | KR.
Definition dslle_Rf (_ : dslle_reg_t) : type := bits_t 32.
Inductive dslle_rule_name_t := KW.

Definition dslle_urules (rl : dslle_rule_name_t) : uaction dslle_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ if (read0(KRa) <= read0(KRb)) then write0(KR, |32`d1|) else write0(KR, |32`d2|) }}
  end.

Definition dslle_rules := tc_rules dslle_Rf empty_Sigma dslle_urules.

Definition dslle_reg_name (r : dslle_reg_t) : string :=
  match r with KRa => "ra" | KRb => "rb" | KR => "r" end.

Definition dslle : k_design :=
  {| k_name := "dslle"; k_inputs := nil; k_width := 32; k_regs := (cons "r" (cons "ra" (cons "rb" nil))); k_init := (fun _ => 0);
     k_body := desugar_action dslle_Rf empty_Sigma dslle_reg_name (dslle_rules KW) |}.

Lemma dslle_le : k_body dslle =
  KIf (KBinop "le" (KRead "ra") (KRead "rb")) (KWrite "r" (KConst 1)) (KWrite "r" (KConst 2)).
Proof. vm_compute. reflexivity. Qed.

