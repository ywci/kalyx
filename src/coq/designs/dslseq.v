(*! Kalyx | Design defined via the real Kōika frontend DSL: sequential writes. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslseq_reg_t := KR.
Definition dslseq_Rf (_ : dslseq_reg_t) : type := bits_t 32.
Inductive dslseq_rule_name_t := KW.

Definition dslseq_urules (rl : dslseq_rule_name_t) : uaction dslseq_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, |32`d1|); write0(KR, |32`d2|) }}
  end.

Definition dslseq_rules := tc_rules dslseq_Rf empty_Sigma dslseq_urules.

Definition dslseq_reg_name (r : dslseq_reg_t) : string :=
  match r with KR => "r" end.

Definition dslseq : k_design :=
  {| k_name := "dslseq"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action dslseq_Rf empty_Sigma dslseq_reg_name (dslseq_rules KW) |}.
