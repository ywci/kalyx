(*! Kalyx | Design: toggle (uses If) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCore KalyxSource.
Open Scope string_scope.

Definition toggle : k_design :=
  {| k_name := "toggle"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := KIf (KRead "r") (KWrite "r" (KConst 0)) (KWrite "r" (KConst 1)) |}.
