(*! Kalyx | Design exercising `zeroExtend(a, w)` (ZExtL): zero-extension is
    lowered directly to a std_pad cell (value-preserving in the nat semantics).
    Also locks in the ZExtR support (zero-extension at the beginning). *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop Primitives.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslzext_reg_t := KRa | KR.
Definition dslzext_Rf (r : dslzext_reg_t) : type :=
  match r with KRa => bits_t 16 | KR => bits_t 32 end.
Inductive dslzext_rule_name_t := KW.

Definition dslzext_urules (rl : dslzext_rule_name_t) : uaction dslzext_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, zeroExtend(read0(KRa), 32)) }}
  end.

Definition dslzext_rules := tc_rules dslzext_Rf empty_Sigma dslzext_urules.

Definition dslzext_reg_name (r : dslzext_reg_t) : string :=
  match r with KRa => "ra" | KR => "r" end.

Definition dslzext : k_design :=
  {| k_name := "dslzext"; k_inputs := nil; k_width := 32; k_regs := (cons "r" (cons "ra" nil)); k_init := (fun _ => 0);
     k_body := desugar_action dslzext_Rf empty_Sigma dslzext_reg_name (dslzext_rules KW) |}.

Lemma dslzext_zext : k_body dslzext = KWrite "r" (KPad 16 (KRead "ra")).
Proof. vm_compute. reflexivity. Qed.

(* ZExtR is now in the supported unary set (zero-extension is value-preserving). *)
Lemma zextr_supported : fbits1_supported (PrimTyped.ZExtR 32 64) = true.
Proof. reflexivity. Qed.
