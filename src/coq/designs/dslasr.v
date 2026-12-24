(*! Kalyx | Design exercising `>>>` (Asr, arithmetic shift right).  Asr now
    lowers directly to the Calyx signed-shift primitive `std_srsh`. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslasr_reg_t := KRa | KRb | KR.
Definition dslasr_Rf (r : dslasr_reg_t) : type :=
  match r with KRa | KRb | KR => bits_t 32 end.
Inductive dslasr_rule_name_t := KW.

Definition dslasr_urules (rl : dslasr_rule_name_t) : uaction dslasr_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, read0(KRa) >>> read0(KRb)) }}
  end.

Definition dslasr_rules := tc_rules dslasr_Rf empty_Sigma dslasr_urules.

Definition dslasr_reg_name (r : dslasr_reg_t) : string :=
  match r with KRa => "ra" | KRb => "rb" | KR => "r" end.

Definition dslasr : k_design :=
  {| k_name := "dslasr"; k_inputs := nil; k_width := 32; k_regs := (cons "r" (cons "ra" (cons "rb" nil))); k_init := (fun _ => 0);
     k_body := desugar_action dslasr_Rf empty_Sigma dslasr_reg_name (dslasr_rules KW) |}.

Lemma dslasr_asr : k_body dslasr =
  KWrite "r" (KBinop "asr" (KRead "ra") (KRead "rb")).
Proof. vm_compute. reflexivity. Qed.
