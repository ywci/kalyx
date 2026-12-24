(*! Kalyx | Design: inputdemo (reads a bare-name input port) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCore KalyxSource.
Open Scope string_scope.

Definition inputdemo : k_design :=
  {| k_name := "inputdemo"; k_inputs := cons ("ra", 32) nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := KWrite "r" (KInput "ra") |}.
