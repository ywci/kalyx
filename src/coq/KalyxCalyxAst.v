(*! Kalyx | Calyx AST !*)
(* A minimal, self-contained Calyx AST. The full version imports the Kōika
   source AST (From Koika Require Import Syntax) and lowers it to this form. *)

From Coq Require Import Strings.String Lists.List.

Inductive calyx_rhs :=
| calyx_Sig (s : string) : calyx_rhs
| calyx_Const (width value : nat) : calyx_rhs.

Inductive calyx_connection :=
| calyx_Conn (lhs : string) (rhs : calyx_rhs) : calyx_connection.

Inductive calyx_cell :=
| calyx_Cell (name prim : string) (width : nat) : calyx_cell
(* Width-changing primitives (std_cat / std_slice / std_pad) take several
   type parameters; [calyx_CellW] carries them all.  [calyx_Cell] stays for
   the single-width primitives so the existing lowering/proofs are untouched. *)
| calyx_CellW (name prim : string) (widths : list nat) : calyx_cell.

Inductive calyx_group :=
| calyx_Group (name : string) (conns : list calyx_connection)
| calyx_CombGroup (name : string) (conns : list calyx_connection) : calyx_group.

Inductive calyx_control :=
| calyx_Seq (steps : list calyx_control) : calyx_control
| calyx_Enable (g : string) : calyx_control
| calyx_If (cond : calyx_rhs) (tb fb : calyx_control) : calyx_control.

Inductive calyx_component :=
| calyx_Component (name : string) (cells : list calyx_cell)
                  (wires : list calyx_connection)
                  (groups : list calyx_group) (control : calyx_control)
  : calyx_component.
