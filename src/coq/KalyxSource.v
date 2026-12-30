(*! Kalyx | Source action language (mirrors Koika.Syntax/TypedSyntax) !*)
From Coq Require Import Strings.String Lists.List.

Inductive k_expr :=
| KConst (value : nat) : k_expr
| KVar (name : string) : k_expr
| KRead (reg : string) : k_expr
| KInput (name : string) : k_expr
| KBinop (op : string) (l r : k_expr) : k_expr
| KCat (sz2 : nat) (l r : k_expr) : k_expr
| KPad (sz : nat) (e : k_expr) : k_expr
| KSext (sz : nat) (e : k_expr) : k_expr
| KUnop (op : string) (e : k_expr) : k_expr
| KMemRead (mem : string) (addr : k_expr) : k_expr
| KUnsupportedE (what : string) : k_expr.

(* Recursive struct/array value: a scalar leaf, or a list of fields/elements.
   Kept SEPARATE from [k_expr] so the scalar expression language (and its
   ~50 induction sites) stays untouched; only the struct/array desugar and
   lowering touch this. *)
Inductive k_struct :=
| KScalar (e : k_expr) : k_struct
| KFields (fields : list k_struct) : k_struct
| KElems (elems : list k_struct) : k_struct.

Inductive k_action :=
| KWrite (reg : string) (e : k_expr) : k_action
| KAssign (lhs : string) (e : k_expr) : k_action
| KSeq (a1 a2 : k_action) : k_action
| KIf (cond : k_expr) (tb fb : k_action) : k_action
| KMemWrite (mem : string) (addr data : k_expr) : k_action
| KSkip : k_action
| KUnsupported (what : string) : k_action.
