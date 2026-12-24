(*! Kalyx | Design: invert (uses Unop/not) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCore KalyxSource.
Open Scope string_scope.

Definition invert : k_design :=
  {| k_name := "invert"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := KWrite "r" (KUnop "not" (KRead "r")) |}.
