(*! Kalyx | A supported Kōika shift (`>>` → Lsr) desugars to KBinop "lsr",
    which lowers to a `std_rsh` cell (not silently to `add`). *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dsllsr_reg_t := KR.
Definition dsllsr_Rf (_ : dsllsr_reg_t) : type := bits_t 32.
Inductive dsllsr_rule_name_t := KW.

Definition dsllsr_urules (rl : dsllsr_rule_name_t) : uaction dsllsr_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, read0(KR) >> read0(KR)) }}
  end.

Definition dsllsr_rules := tc_rules dsllsr_Rf empty_Sigma dsllsr_urules.

Definition dsllsr_reg_name (r : dsllsr_reg_t) : string :=
  match r with KR => "r" end.

Definition dsllsr : k_design :=
  {| k_name := "dsllsr"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action dsllsr_Rf empty_Sigma dsllsr_reg_name (dsllsr_rules KW) |}.

Lemma dsllsr_lsr : k_body dsllsr = KWrite "r" (KBinop "lsr" (KRead "r") (KRead "r")).
Proof. vm_compute. reflexivity. Qed.
