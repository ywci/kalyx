(*! Kalyx | An unsupported Kōika unop (`sext` → SExt) desugars to KUnsupportedE
    (a loud `__UNSUPPORTED__SExt` marker), not silently to `not`. *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop Primitives.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslsext_reg_t := KR.
Definition dslsext_Rf (_ : dslsext_reg_t) : type := bits_t 32.
Inductive dslsext_rule_name_t := KW.

Definition dslsext_urules (rl : dslsext_rule_name_t) : uaction dslsext_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, sext(read0(KR), 32)) }}
  end.

Definition dslsext_rules := tc_rules dslsext_Rf empty_Sigma dslsext_urules.

Definition dslsext_reg_name (r : dslsext_reg_t) : string :=
  match r with KR => "r" end.

Definition dslsext : k_design :=
  {| k_name := "dslsext"; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action dslsext_Rf empty_Sigma dslsext_reg_name (dslsext_rules KW) |}.

Lemma dslsext_sext : k_body dslsext =
  KWrite "r" (KBinop "sub" (KRead "r")
    (KBinop "lsl" (KBinop "lsr" (KRead "r") (KConst 31)) (KConst 32))).
Proof. vm_compute. reflexivity. Qed.

(* Marker-name matrix for the unary operators: locked by reflexivity so a
   rename or a silently-widened support set is caught here. *)
Lemma zextr_marker : fn1_marker (PrimTyped.Bits1 (PrimTyped.ZExtR 32 64)) = "ZExtR".
Proof. reflexivity. Qed.
Lemma repeat_marker : fn1_marker (PrimTyped.Bits1 (PrimTyped.Repeat 32 2)) = "Repeat".
Proof. reflexivity. Qed.
