(*! Kalyx | Design: anddemo (Coq module path designs.anddemo) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCore KalyxSource.
Open Scope string_scope.

Definition anddemo : k_design :=
  {| k_name := "anddemo"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := KWrite "r" (KBinop "and" (KRead "r") (KConst 1)) |}.
