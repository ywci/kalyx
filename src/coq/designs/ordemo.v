(*! Kalyx | Design: ordemo (Coq module path designs.ordemo) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCore KalyxSource.
Open Scope string_scope.

Definition ordemo : k_design :=
  {| k_name := "ordemo"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := KWrite "r" (KBinop "or" (KRead "r") (KConst 1)) |}.
