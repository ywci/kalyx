(*! Kalyx | Design: assigndemo (uses KAssign + KVar + KSeq) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCore KalyxSource.
Open Scope string_scope.

Definition assigndemo : k_design :=
  {| k_name := "assigndemo"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := KSeq (KAssign "tmp" (KConst 7)) (KWrite "r" (KVar "tmp")) |}.
