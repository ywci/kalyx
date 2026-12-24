(*! Kalyx | Design defined via the real Kōika frontend DSL: write + read + binop. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dsladd_reg_t := KR.
Definition dsladd_Rf (_ : dsladd_reg_t) : type := bits_t 32.
Inductive dsladd_rule_name_t := KW.

Definition dsladd_urules (rl : dsladd_rule_name_t) : uaction dsladd_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, read0(KR) + |32`d7|) }}
  end.

Definition dsladd_rules := tc_rules dsladd_Rf empty_Sigma dsladd_urules.

Definition dsladd_reg_name (r : dsladd_reg_t) : string :=
  match r with KR => "r" end.

Definition dsladd : k_design :=
  {| k_name := "dsladd"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action dsladd_Rf empty_Sigma dsladd_reg_name (dsladd_rules KW) |}.
