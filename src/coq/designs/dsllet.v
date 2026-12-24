(*! Kalyx | The DSL's `let` (Bind) and `set` (on let-bound vars) desugar to
    KUnsupported (loud, not silent): Koika rule-local vars require `let`. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dsllet_reg_t := KR.
Definition dsllet_Rf (_ : dsllet_reg_t) : type := bits_t 32.
Inductive dsllet_rule_name_t := KW.

Definition dsllet_urules (rl : dsllet_rule_name_t) : uaction dsllet_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ let t := |32`d7| in (set t := |32`d9|; write0(KR, t)) }}
  end.

Definition dsllet_rules := tc_rules dsllet_Rf empty_Sigma dsllet_urules.

Definition dsllet_reg_name (r : dsllet_reg_t) : string :=
  match r with KR => "r" end.

Definition dsllet : k_design :=
  {| k_name := "dsllet"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action dsllet_Rf empty_Sigma dsllet_reg_name (dsllet_rules KW) |}.

Lemma dsllet_unsupported : k_body dsllet = KUnsupported "Bind/ExternalCall/InternalCall".
Proof. vm_compute. reflexivity. Qed.
