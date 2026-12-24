(*! Kalyx | Design defined via the real Kōika frontend DSL: if with an equality condition. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslif_reg_t := KR.
Definition dslif_Rf (_ : dslif_reg_t) : type := bits_t 32.
Inductive dslif_rule_name_t := KW.

Definition dslif_urules (rl : dslif_rule_name_t) : uaction dslif_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ if (read0(KR) == |32`d0|) then write0(KR, |32`d1|) else write0(KR, |32`d2|) }}
  end.

Definition dslif_rules := tc_rules dslif_Rf empty_Sigma dslif_urules.

Definition dslif_reg_name (r : dslif_reg_t) : string :=
  match r with KR => "r" end.

Definition dslif : k_design :=
  {| k_name := "dslif"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action dslif_Rf empty_Sigma dslif_reg_name (dslif_rules KW) |}.
