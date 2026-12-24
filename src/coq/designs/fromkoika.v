(*! Kalyx | Design defined via the real Kōika frontend DSL, wired through
    desugar -> lower end-to-end. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive fromkoika_reg_t := KR.
Definition fromkoika_Rf (_ : fromkoika_reg_t) : type := bits_t 32.
Inductive fromkoika_rule_name_t := KW.

Definition fromkoika_urules (rl : fromkoika_rule_name_t) : uaction fromkoika_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, |32`d42|) }}
  end.

Definition fromkoika_rules := tc_rules fromkoika_Rf empty_Sigma fromkoika_urules.

Definition fromkoika_reg_name (r : fromkoika_reg_t) : string :=
  match r with KR => "r" end.

Definition fromkoika : k_design :=
  {| k_name := "fromkoika"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action fromkoika_Rf empty_Sigma fromkoika_reg_name (fromkoika_rules KW) |}.
