(*! Kalyx | Design exercising `>>>` (Asr, arithmetic shift right).  Asr is
    desugared to a logical shift plus a sign-fill using the existing
    add/and/lsl/lsr/sub operators, so it needs no new primitive. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslasr_reg_t := KRa | KRb | KR.
Definition dslasr_Rf (r : dslasr_reg_t) : type :=
  match r with KRa | KR => bits_t 4 | KRb => bits_t 2 end.
Inductive dslasr_rule_name_t := KW.

Definition dslasr_urules (rl : dslasr_rule_name_t) : uaction dslasr_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, read0(KRa) >>> read0(KRb)) }}
  end.

Definition dslasr_rules := tc_rules dslasr_Rf empty_Sigma dslasr_urules.

Definition dslasr_reg_name (r : dslasr_reg_t) : string :=
  match r with KRa => "ra" | KRb => "rb" | KR => "r" end.

Definition dslasr : k_design :=
  {| k_name := "dslasr"; k_width := 32; k_regs := (cons "r" (cons "ra" (cons "rb" nil))); k_init := (fun _ => 0);
     k_body := desugar_action dslasr_Rf empty_Sigma dslasr_reg_name (dslasr_rules KW) |}.

Lemma dslasr_asr : k_body dslasr =
  KWrite "r" (KBinop "add" (KBinop "lsr" (KRead "ra") (KRead "rb"))
    (KBinop "and" (KBinop "sub" (KConst 0) (KBinop "lsr" (KRead "ra") (KConst 3)))
                  (KBinop "lsl" (KBinop "sub" (KBinop "lsl" (KConst 1) (KRead "rb")) (KConst 1))
                                (KBinop "sub" (KConst 4) (KRead "rb"))))).
Proof. vm_compute. reflexivity. Qed.
