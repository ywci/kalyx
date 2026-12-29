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
| calyx_CellW (name prim : string) (widths : list nat) : calyx_cell.

Inductive calyx_group :=
| calyx_Group (name : string) (conns : list calyx_connection)
| calyx_CombGroup (name : string) (conns : list calyx_connection) : calyx_group.

Inductive calyx_control :=
| calyx_Seq (steps : list calyx_control) : calyx_control
| calyx_Enable (g : string) : calyx_control
| calyx_If (cond : calyx_rhs) (tb fb : calyx_control) : calyx_control.

(* A component input port: its name and bit width. *)
Definition calyx_port := (string * nat)%type.

Inductive calyx_component :=
| calyx_Component (name : string) (inputs : list calyx_port)
                  (cells : list calyx_cell)
                  (wires : list calyx_connection)
                  (groups : list calyx_group) (control : calyx_control)
                  (init : string -> nat)
  : calyx_component.
