(*! Kalyx | Design defined via the real Kōika frontend DSL: shift left by one
    (`<<` → Lsl → std_lsh). *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive shiftdemo_reg_t := KR.
Definition shiftdemo_Rf (_ : shiftdemo_reg_t) : type := bits_t 32.
Inductive shiftdemo_rule_name_t := KW.

Definition shiftdemo_urules (rl : shiftdemo_rule_name_t) : uaction shiftdemo_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, read0(KR) << |32`d1|) }}
  end.

Definition shiftdemo_rules := tc_rules shiftdemo_Rf empty_Sigma shiftdemo_urules.

Definition shiftdemo_reg_name (r : shiftdemo_reg_t) : string :=
  match r with KR => "r" end.

Definition shiftdemo : k_design :=
  {| k_name := "shiftdemo"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action shiftdemo_Rf empty_Sigma shiftdemo_reg_name (shiftdemo_rules KW) |}.
