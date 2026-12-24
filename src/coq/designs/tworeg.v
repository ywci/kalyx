(*! Kalyx | Design: tworeg (two registers ra and rb, two binops in a KSeq) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCore KalyxSource.
Open Scope string_scope.

Definition tworeg : k_design :=
  {| k_name := "tworeg"; k_inputs := nil; k_width := 32;
     k_regs := (cons "ra" (cons "rb" nil));
     k_init := (fun _ => 0);
     k_body := KSeq (KWrite "ra" (KBinop "add" (KRead "rb") (KConst 1)))
                    (KWrite "rb" (KBinop "add" (KRead "rb") (KConst 2))) |}.
