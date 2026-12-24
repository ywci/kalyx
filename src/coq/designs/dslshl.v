(*! Kalyx | A supported Kōika shift (`<<` → Lsl) desugars to KBinop "lsl",
    which lowers to a `std_lsh` cell (not silently to `add`). *)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import Frontend Interop Primitives.
From Kalyx Require Import KalyxCore KalyxSource KalyxDesugar.
Open Scope string_scope.

Inductive dslshl_reg_t := KR.
Definition dslshl_Rf (_ : dslshl_reg_t) : type := bits_t 32.
Inductive dslshl_rule_name_t := KW.

Definition dslshl_urules (rl : dslshl_rule_name_t) : uaction dslshl_reg_t empty_ext_fn_t :=
  match rl with
  | KW => {{ write0(KR, read0(KR) << read0(KR)) }}
  end.

Definition dslshl_rules := tc_rules dslshl_Rf empty_Sigma dslshl_urules.

Definition dslshl_reg_name (r : dslshl_reg_t) : string :=
  match r with KR => "r" end.

Definition dslshl : k_design :=
  {| k_name := "dslshl"; k_inputs := nil; k_width := 32; k_regs := (cons "r" nil); k_init := (fun _ => 0);
     k_body := desugar_action dslshl_Rf empty_Sigma dslshl_reg_name (dslshl_rules KW) |}.

Lemma dslshl_lsl : k_body dslshl = KWrite "r" (KBinop "lsl" (KRead "r") (KRead "r")).
Proof. vm_compute. reflexivity. Qed.

(* Marker-name matrix for the binary operators: locked by reflexivity so a
   rename or a silently-widened support set is caught here. *)

(* SliceSubst (array field update) is now a supported scalar desugar. *)
Lemma slicesubst_supported : fbits2_supported (PrimTyped.SliceSubst 32 0 8) = true.
Proof. reflexivity. Qed.
