(*! Kalyx | Source action language (mirrors Koika.Syntax/TypedSyntax) !*)
From Coq Require Import Strings.String Lists.List.

Inductive k_expr :=
| KConst (value : nat) : k_expr
| KVar (name : string) : k_expr
| KRead (reg : string) : k_expr
| KBinop (op : string) (l r : k_expr) : k_expr
| KUnop (op : string) (e : k_expr) : k_expr
| KUnsupportedE (what : string) : k_expr.

Inductive k_action :=
| KWrite (reg : string) (e : k_expr) : k_action
| KAssign (lhs : string) (e : k_expr) : k_action
| KSeq (a1 a2 : k_action) : k_action
| KIf (cond : k_expr) (tb fb : k_action) : k_action
| KSkip : k_action
| KUnsupported (what : string) : k_action.
