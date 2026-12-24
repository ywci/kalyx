(*! Kalyx | Design exercising `*` (Mul).  Mul is desugared to a bit-serial
    shift-add using the existing `add`/`and`/`lsl`/`lsr`/`sub` operators, so it
    needs no new primitive or width-changing lowering. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslmul_reg_t := KRa | KRb | KR.
Definition dslmul_Rf (r : dslmul_reg_t) : type :=
  match r with KRa | KRb => bits_t 2 | KR => bits_t 4 end.
Inductive dslmul_rule_name_t := KW.

Definition dslmul_urules (rl : dslmul_rule_name_t) : uaction dslmul_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, read0(KRa) * read0(KRb)) }}
  end.

Definition dslmul_rules := tc_rules dslmul_Rf empty_Sigma dslmul_urules.

Definition dslmul_reg_name (r : dslmul_reg_t) : string :=
  match r with KRa => "ra" | KRb => "rb" | KR => "r" end.

Definition dslmul : k_design :=
  {| k_name := "dslmul"; k_inputs := nil; k_width := 32; k_regs := (cons "r" (cons "ra" (cons "rb" nil))); k_init := (fun _ => 0);
     k_body := desugar_action dslmul_Rf empty_Sigma dslmul_reg_name (dslmul_rules KW) |}.

Lemma dslmul_mul : k_body dslmul =
  KWrite "r" (KBinop "add"
    (KBinop "add" (KConst 0)
      (KBinop "and" (KBinop "lsl" (KRead "ra") (KConst 0))
                    (KBinop "sub" (KConst 0) (KBinop "lsr" (KRead "rb") (KConst 0)))))
    (KBinop "and" (KBinop "lsl" (KRead "ra") (KConst 1))
                  (KBinop "sub" (KConst 0) (KBinop "lsr" (KRead "rb") (KConst 1))))).
Proof. vm_compute. reflexivity. Qed.
