(*! Kalyx | Design: nesteddemo (Coq module path designs.nesteddemo) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCore KalyxSource.
Open Scope string_scope.

Definition nesteddemo : k_design :=
  {| k_name := "nesteddemo"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := KWrite "r" (KBinop "add" (KBinop "add" (KRead "r") (KConst 1)) (KConst 2)) |}.
