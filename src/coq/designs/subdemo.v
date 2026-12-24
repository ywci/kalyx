(*! Kalyx | Design: subdemo (Coq module path designs.subdemo) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCore KalyxSource.
Open Scope string_scope.

Definition subdemo : k_design :=
  {| k_name := "subdemo"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := KWrite "r" (KBinop "sub" (KRead "r") (KConst 2)) |}.
