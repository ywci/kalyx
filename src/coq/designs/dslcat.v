(*! Kalyx | Design exercising `++` (Concat).  Concat is lowered DIRECTLY to the
    Calyx `std_cat` multi-width primitive (a `calyx_CellW` cell), not desugared
    to `add (lsl a sz2) b`. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslcat_reg_t := KRa | KRb | KR.
Definition dslcat_Rf (r : dslcat_reg_t) : type :=
  match r with KRa | KRb => bits_t 16 | KR => bits_t 32 end.
Inductive dslcat_rule_name_t := KW.

Definition dslcat_urules (rl : dslcat_rule_name_t) : uaction dslcat_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, read0(KRa) ++ read0(KRb)) }}
  end.

Definition dslcat_rules := tc_rules dslcat_Rf empty_Sigma dslcat_urules.

Definition dslcat_reg_name (r : dslcat_reg_t) : string :=
  match r with KRa => "ra" | KRb => "rb" | KR => "r" end.

Definition dslcat : k_design :=
  {| k_name := "dslcat"; k_inputs := nil; k_width := 32; k_regs := (cons "r" (cons "ra" (cons "rb" nil))); k_init := (fun _ => 0);
     k_body := desugar_action dslcat_Rf empty_Sigma dslcat_reg_name (dslcat_rules KW) |}.

Lemma dslcat_cat : k_body dslcat =
  KWrite "r" (KCat 16 (KRead "ra") (KRead "rb")).
Proof. vm_compute. reflexivity. Qed.
