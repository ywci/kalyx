(*! Kalyx | Desugaring: Koika.TypedSyntax.action -> KalyxSource !*)
From Coq Require Import Strings.String Lists.List.
From Koika Require Import TypedSyntax Types Primitives Vect Member.
From Kalyx Require Import KalyxSource.
Open Scope string_scope.

Definition bits_const_to_nat {tau : type} (cst : type_denote tau) : nat :=
  match tau as t return type_denote t -> nat with
  | bits_t sz => fun c => Vect.Bits.to_nat c
  | _ => fun _ => 0
  end cst.

Definition fbits2_name (fn : PrimTyped.fbits2) : string :=
  match fn with
  | PrimTyped.Plus _ => "add"
  | PrimTyped.Minus _ => "sub"
  | PrimTyped.And _ => "and"
  | PrimTyped.Or _ => "or"
  | PrimTyped.Xor _ => "xor"
  | PrimTyped.EqBits _ _ => "eq"
  | _ => "op"
  end.

Definition fn2_name (fn : PrimTyped.fn2) : string :=
  match fn with
  | PrimTyped.Bits2 f => fbits2_name f
  (* The typed form of the DSL's `==` is `Eq tau false` (bool-typed); the
     bits-typed `EqBits` below is only produced by Koika's own lowering. *)
  | PrimTyped.Eq _ false => "eq"
  | _ => "op"
  end.

Definition fbits1_name (fn : PrimTyped.fbits1) : string :=
  match fn with
  | PrimTyped.Not _ => "not"
  | _ => "op"
  end.

Definition fn1_name (fn : PrimTyped.fn1) : string :=
  match fn with
  | PrimTyped.Bits1 f => fbits1_name f
  | _ => "op"
  end.

Definition member_name {k : string * type} {sig : list (string * type)} (m : member k sig) : string :=
  match m with
  | MemberHd (name, _) _ => name
  | MemberTl (name, _) _ _ _ => name
  end.

Section Desugar.
  Context {reg_t ext_fn_t : Type}.
  Context (R : reg_t -> type).
  Context (Sigma : ext_fn_t -> ExternalSignature).
  Context (reg_name : reg_t -> string).

  Fixpoint desugar_expr {sig : tsig string} {tau : type}
      (a : @action unit string string reg_t ext_fn_t R Sigma sig tau) : k_expr :=
    match a with
    | Const cst => KConst (bits_const_to_nat cst)
    | Var m => KVar (member_name m)
    | Read _port idx => KRead (reg_name idx)
    | Binop fn a1 a2 => KBinop (fn2_name fn) (desugar_expr a1) (desugar_expr a2)
    | Unop fn a1 => KUnop (fn1_name fn) (desugar_expr a1)
    | APos _ a => desugar_expr a
    | _ => KUnsupportedE "Fail/Bind/ExternalCall/InternalCall"
    end.

  Fixpoint desugar_action {sig : tsig string} {tau : type}
      (a : @action unit string string reg_t ext_fn_t R Sigma sig tau) : k_action :=
    match a with
    | Write _port idx value => KWrite (reg_name idx) (desugar_expr value)
    | Assign m value => KAssign (member_name m) (desugar_expr value)
    | Seq a1 a2 => KSeq (desugar_action a1) (desugar_action a2)
    | If cond tb fb => KIf (desugar_expr cond) (desugar_action tb) (desugar_action fb)
    | APos _ a => desugar_action a
    | Fail _ => KUnsupported "Fail"
    | _ => KUnsupported "Bind/ExternalCall/InternalCall"
    end.
End Desugar.
