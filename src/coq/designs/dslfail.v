(*! Kalyx | The DSL's `fail` desugars to KUnsupported "Fail" (loud, not silent). *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslfail_reg_t := KR.
Definition dslfail_Rf (_ : dslfail_reg_t) : type := bits_t 32.
Inductive dslfail_rule_name_t := KW.

Definition dslfail_urules (rl : dslfail_rule_name_t) : uaction dslfail_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ fail }}
  end.

Definition dslfail_rules := tc_rules dslfail_Rf empty_Sigma dslfail_urules.

Definition dslfail_reg_name (r : dslfail_reg_t) : string :=
  match r with KR => "r" end.

Definition dslfail : k_design :=
  {| k_name := "dslfail"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action dslfail_Rf empty_Sigma dslfail_reg_name (dslfail_rules KW) |}.

Lemma dslfail_unsupported : k_body dslfail = KUnsupported "Fail".
Proof. vm_compute. reflexivity. Qed.
