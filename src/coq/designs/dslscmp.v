(*! Kalyx | Design exercising a signed comparison (`<s`).  Signed comparisons
    desugar to an unsigned comparison of the MSB-flipped operands (the XOR-bias
    trick), so they need no signed primitive. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslscmp_reg_t := KRa | KRb | KR.
Definition dslscmp_Rf (_ : dslscmp_reg_t) : type := bits_t 32.
Inductive dslscmp_rule_name_t := KW.

Definition dslscmp_urules (rl : dslscmp_rule_name_t) : uaction dslscmp_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ if (read0(KRa) <s read0(KRb)) then write0(KR, |32`d1|) else write0(KR, |32`d2|) }}
  end.

Definition dslscmp_rules := tc_rules dslscmp_Rf empty_Sigma dslscmp_urules.

Definition dslscmp_reg_name (r : dslscmp_reg_t) : string :=
  match r with KRa => "ra" | KRb => "rb" | KR => "r" end.

Definition dslscmp : k_design :=
  {| k_name := "dslscmp"; k_width := 32; k_regs := (cons "r" (cons "ra" (cons "rb" nil))); k_init := (fun _ => 0);
     k_body := desugar_action dslscmp_Rf empty_Sigma dslscmp_reg_name (dslscmp_rules KW) |}.

Lemma dslscmp_lt : k_body dslscmp =
  KIf (KBinop "lt"
         (KBinop "xor" (KRead "ra") (KBinop "lsl" (KConst 1) (KConst 31)))
         (KBinop "xor" (KRead "rb") (KBinop "lsl" (KConst 1) (KConst 31))))
      (KWrite "r" (KConst 1)) (KWrite "r" (KConst 2)).
Proof. vm_compute. reflexivity. Qed.
