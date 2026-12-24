(*! Kalyx | Design exercising bit-selection `a[b]` (Sel) and the dynamic slice
    `a[b:+c]` (IndexedSlice).  Both desugar to the existing `and`/`lsr` operators,
    so they need no new primitive or width-changing lowering. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslslice_reg_t := KRa | KRb | KR1 | KR8.
Definition dslslice_Rf (r : dslslice_reg_t) : type :=
  match r with KRa => bits_t 32 | KRb => bits_t 5 | KR1 => bits_t 1 | KR8 => bits_t 8 end.
Inductive dslslice_rule_name_t := KWSel | KWSlice.

Definition dslslice_urules (rl : dslslice_rule_name_t) : uaction dslslice_reg_t empty_ext_fn_t :=
  match rl with
  | KWSel => {{ write0(KR1, read0(KRa)[read0(KRb)]) }}
  | KWSlice => {{ write0(KR8, read0(KRa)[read0(KRb):+8]) }}
  end.

Definition dslslice_rules := tc_rules dslslice_Rf empty_Sigma dslslice_urules.

Definition dslslice_reg_name (r : dslslice_reg_t) : string :=
  match r with KRa => "ra" | KRb => "rb" | KR1 => "r1" | KR8 => "r8" end.

Definition dslslice_sel_body : k_design :=
  {| k_name := "dslslice_sel"; k_inputs := nil; k_width := 32; k_regs := (cons "r1" (cons "ra" (cons "rb" nil))); k_init := (fun _ => 0);
     k_body := desugar_action dslslice_Rf empty_Sigma dslslice_reg_name (dslslice_rules KWSel) |}.

Lemma dslslice_sel : k_body dslslice_sel_body =
  KWrite "r1" (KBinop "and" (KBinop "lsr" (KRead "ra") (KRead "rb")) (KConst 1)).
Proof. vm_compute. reflexivity. Qed.

Definition dslslice_islice_body : k_design :=
  {| k_name := "dslslice_islice"; k_inputs := nil; k_width := 32; k_regs := (cons "r8" (cons "ra" (cons "rb" nil))); k_init := (fun _ => 0);
     k_body := desugar_action dslslice_Rf empty_Sigma dslslice_reg_name (dslslice_rules KWSlice) |}.

Lemma dslslice_islice : k_body dslslice_islice_body =
  KWrite "r8" (KBinop "and" (KBinop "lsr" (KRead "ra") (KRead "rb")) (KConst 255)).
Proof. vm_compute. reflexivity. Qed.
