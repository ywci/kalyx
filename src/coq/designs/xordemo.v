(*! Kalyx | Design: xordemo (Coq module path designs.xordemo) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCore KalyxSource.
Open Scope string_scope.

Definition xordemo : k_design :=
  {| k_name := "xordemo"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := KWrite "r" (KBinop "xor" (KRead "r") (KConst 1)) |}.
