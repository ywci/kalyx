(*! Kalyx | Denotational semantics: source k_action and emitted Calyx !*)
From Coq Require Import Strings.String Lists.List PeanoNat NArith.
From Kalyx Require Import KalyxSource KalyxCore KalyxCalyxAst.

Definition wire_env := string -> nat.

(* ---- source expression/action denotation ---- *)

Definition reg_update (regs : string -> nat) (name : string) (v : nat) : string -> nat :=
  fun n => if String.eqb n name then v else regs n.

Fixpoint eval_expr (width : nat) (regs : string -> nat) (env : wire_env) (e : k_expr) : nat :=
  match e with
  | KConst v => v
  | KVar name => env name
  | KRead r => regs r
  | KBinop op l r =>
      let lv := eval_expr width regs env l in
      let rv := eval_expr width regs env r in
      let m := Nat.pow 2 width in
      if String.eqb op "add" then Nat.modulo (lv + rv) m
      else if String.eqb op "sub" then Nat.modulo (lv + m - rv) m
      else if String.eqb op "and" then Nat.land lv rv
      else if String.eqb op "or" then Nat.lor lv rv
      else if String.eqb op "xor" then Nat.lxor lv rv
      else if String.eqb op "eq" then if Nat.eqb lv rv then 1 else 0
      else 0
  | KUnop op e =>
      if String.eqb op "not"
      then (Nat.pow 2 width - 1) - eval_expr width regs env e
      else 0
  | KUnsupportedE _ => 0
  end.

Definition env_update (env : wire_env) (name : string) (v : nat) : wire_env :=
  fun n => if String.eqb n name then v else env n.

Fixpoint exec_action (width : nat) (a : k_action) (regs : string -> nat) (env : wire_env) : (string -> nat) * wire_env :=
  match a with
  | KWrite reg e => (reg_update regs reg (eval_expr width regs env e), env)
  | KAssign lhs e => (regs, env_update env lhs (eval_expr width regs env e))
  | KSeq a1 a2 =>
      let '(r1, env1) := exec_action width a1 regs env in
      exec_action width a2 r1 env1
  | KIf c tb fb =>
      if Nat.eqb (eval_expr width regs env c) 0
      then exec_action width fb regs env
      else exec_action width tb regs env
  | KSkip => (regs, env)
  | KUnsupported _ => (regs, env)
  end.

Definition empty_env : wire_env := fun _ => 0.

Definition design_next (d : k_design) : string -> nat :=
  fst (exec_action (k_width d) (k_body d) (k_init d) empty_env).

(* ---- emitted-Calxy denotation (fuel-bounded port resolution) ---- *)

(* Enough fuel for the deepest supported nesting (each binary-operator level
   consumes ~4 fuel for port resolution, plus the control-walk overhead). *)
Definition fuel : nat := 32.

Fixpoint wire_lookup (port : string) (wires : list calyx_connection) : option calyx_rhs :=
  match wires with
  | nil => None
  | cons (calyx_Conn lhs rhs) rest => if String.eqb lhs port then Some rhs else wire_lookup port rest
  end.

Definition strip_out (s : string) : string :=
  String.substring 0 (String.length s - 4) s.

(* Look up a cell's primitive by name. *)
Fixpoint cell_prim (name : string) (cells : list calyx_cell) : option string :=
  match cells with
  | nil => None
  | cons (calyx_Cell n p _) rest => if String.eqb name n then Some p else cell_prim name rest
  end.

Fixpoint eval_rhs (fuel : nat) (width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (rhs : calyx_rhs) : nat :=
  match fuel with
  | 0 => 0
  | S f =>
      match rhs with
      | calyx_Const _ v => v
      | calyx_Sig s => eval_port f width regs cells wires s
      end
  end

with eval_port (fuel : nat) (width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (port : string) : nat :=
  match fuel with
  | 0 => 0
  | S f =>
      let base := strip_out port in
      match cell_prim base cells with
      | Some prim =>
          if String.eqb prim "std_reg" then regs base
          else if String.eqb prim "std_add" then
            Nat.modulo (eval_port f width regs cells wires (String.append base ".left")
                        + eval_port f width regs cells wires (String.append base ".right"))
                       (Nat.pow 2 width)
          else if String.eqb prim "std_sub" then
            Nat.modulo (eval_port f width regs cells wires (String.append base ".left")
                        + Nat.pow 2 width
                        - eval_port f width regs cells wires (String.append base ".right"))
                       (Nat.pow 2 width)
          else if String.eqb prim "std_and" then
            Nat.land (eval_port f width regs cells wires (String.append base ".left"))
                     (eval_port f width regs cells wires (String.append base ".right"))
          else if String.eqb prim "std_or" then
            Nat.lor (eval_port f width regs cells wires (String.append base ".left"))
                    (eval_port f width regs cells wires (String.append base ".right"))
          else if String.eqb prim "std_xor" then
            Nat.lxor (eval_port f width regs cells wires (String.append base ".left"))
                     (eval_port f width regs cells wires (String.append base ".right"))
          else if String.eqb prim "std_eq" then
            if Nat.eqb (eval_port f width regs cells wires (String.append base ".left"))
                       (eval_port f width regs cells wires (String.append base ".right"))
            then 1 else 0
          else if String.eqb prim "std_not" then
            match wire_lookup (String.append base ".in") wires with
            | Some r => (Nat.pow 2 width - 1) - eval_rhs f width regs cells wires r
            | None => (Nat.pow 2 width - 1)
            end
          else if String.eqb prim "std_wire" then
            match wire_lookup (String.append base ".in") wires with
            | Some r => eval_rhs f width regs cells wires r
            | None => 0
            end
          else 0
      | None =>
          match wire_lookup port wires with
          | Some r => eval_rhs f width regs cells wires r
          | None =>
              match wire_lookup (String.append base ".in") wires with
              | Some r => eval_rhs f width regs cells wires r
              | None => 0
              end
          end
      end
  end.

Definition strip_in (s : string) : string :=
  String.substring 0 (String.length s - 3) s.

(* Find the `reg.in = rhs` connection in a group, returning (reg, rhs). *)
Fixpoint find_in (conns : list calyx_connection) : option (string * calyx_rhs) :=
  match conns with
  | nil => None
  | cons (calyx_Conn lhs rhs) rest =>
      if String.eqb (String.substring (String.length lhs - 3) 3 lhs) ".in"
      then Some (strip_in lhs, rhs)
      else find_in rest
  end.

Fixpoint group_r_in (fuel : nat) (width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection)
    (groups : list calyx_group) (gname : string) : option (string * nat) :=
  match groups with
  | nil => None
  | cons (calyx_Group n conns) rest =>
      if String.eqb n gname
      then match find_in conns with
           | Some (reg, rhs) => Some (reg, eval_rhs fuel width regs cells wires rhs)
           | None => None
           end
      else group_r_in fuel width regs cells wires rest gname
  | cons (calyx_CombGroup _ _) rest => group_r_in fuel width regs cells wires rest gname
  end.

Fixpoint exec_steps (fuel : nat) (width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection)
    (groups : list calyx_group) (steps : list calyx_control) : string -> nat :=
  match fuel with
  | 0 => regs
  | S f =>
      match steps with
      | nil => regs
      | cons s rest => exec_steps f width (exec_control f width regs cells wires groups s) cells wires groups rest
      end
  end

with exec_control (fuel : nat) (width : nat) (regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection)
    (groups : list calyx_group) (c : calyx_control) : string -> nat :=
  match fuel with
  | 0 => regs
  | S f =>
      match c with
      | calyx_Seq steps => exec_steps f width regs cells wires groups steps
      | calyx_Enable g =>
          match group_r_in f width regs cells wires groups g with
          | Some (reg, v) => reg_update regs reg v
          | None => regs
          end
      | calyx_If cond tb fb =>
          if Nat.eqb (eval_rhs f width regs cells wires cond) 0
          then exec_control f width regs cells wires groups fb
          else exec_control f width regs cells wires groups tb
      end
  end.

Definition calyx_next_from (width : nat) (comp : calyx_component) (regs : string -> nat) : string -> nat :=
  match comp with
  | calyx_Component name cells wires groups control =>
      exec_control fuel width regs cells wires groups control
  end.

Definition calyx_next (width : nat) (comp : calyx_component) : string -> nat :=
  calyx_next_from width comp (fun _ => 0).

(* Behavioral equivalence check: the emitted Calyx step equals the source action
   step pointwise on every register in the design. *)
Definition semantic_check (d : k_design) (regs : string -> nat) : bool :=
  List.forallb (fun r => Nat.eqb (calyx_next_from (k_width d) (kalyx_compile d) regs r)
                                (fst (exec_action (k_width d) (k_body d) regs empty_env) r))
    (k_regs d).


(* --------------------------------------------------------------------- *)
(* Remaining step: prove the emitted Calyx step equals the source action step
   for *all* designs (the general `forall d` version of the per-design lemmas in
   SemanticProof.v).  This needs a *fuel-independence* lemma for
   `eval_rhs`/`eval_port`.

   The port-resolution fixpoint is fuel-bounded for termination; `fuel := 32`
   is set high enough for the deepest supported nesting.  The resolution depth is
   dynamic (depends on the wire list), so fuel-independence is *not* provable for
   arbitrary `cells`/`wires`: at the base fuel the sub-port lookups return 0, so
   `eval_rhs f = eval_rhs f'` holds only for `f, f' >= depth` and only for the
   specific connection lists `lower_expr` emits.  The plain mutual `fix` on the
   fuel is rejected (the `Sig` case needs the port lemma at the same fuel), and a
   `Function`-based fuel-free definition needs the (dynamic) port depth as its
   measure.  The compositional proof is therefore

     convert_expr_correct : lower_expr's rhs, read back in its own cells/wires,
       equals eval_expr — by induction on k_expr, with fuel monotonicity for the
       sub-lists lower_expr produces;
     lower_action_correct : by induction on k_action;
     Theorem kalyx_semantic_correctness : forall (d : k_design) (regs : string -> nat),
       calyx_next_from (k_width d) (kalyx_compile d) regs =
       fst (exec_action (k_width d) (k_body d) regs empty_env).

   Until then, the per-design `Qed` lemmas in SemanticProof.v (all 13 registered
   designs) and the OCaml `semantic_check` cross-check are the semantic evidence.

   The single-register assumption is now lifted: `k_design` carries a
   `k_regs : list string` field, `kalyx_cells` emits one `std_reg` cell per
   register, and the source/Calyx denotations both thread a register state
   `regs : string -> nat` (see `reg_update`, and the `std_reg` case of
   `eval_port`).  Nested operators no longer collide either — `lower_expr`
   threads a counter and gives each instantiation a unique cell name (`add`,
   `addx`, …). *)

(* The counter is now threaded through `lower_action`/`action_cells` as well, so
   operators in *separate* actions of a `KSeq` also get unique cell names — the
   `tworeg` design (`ra := rb + 1; rb := rb + 2`) lowers to two distinct `add`
   cells. *)
