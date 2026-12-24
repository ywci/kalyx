(*! Kalyx | Design: alu (Coq module path designs.alu) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCore KalyxSource.
Open Scope string_scope.

Definition alu : k_design :=
  {| k_name := "alu"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := KWrite "r" (KBinop "add" (KRead "r") (KConst 2)) |}.
