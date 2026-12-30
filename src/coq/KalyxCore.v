(*! Kalyx | Translation: Kōika-like actions -> Calyx !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCalyxAst KalyxSource.

Record k_design :=
  { k_name   : string;
    k_inputs : list calyx_port;
    k_width  : nat;
    k_regs   : list string;
    k_init   : string -> nat;
    k_body   : k_action;
    k_mems   : list (string * nat * nat) := nil;
    k_mem_init : string -> (nat -> nat) := (fun _ _ => 0) }.

(* Map a desugared binop name to its Calyx cell name.  `and`/`or`/`xor` are
   Calyx reserved keywords, so the cell names get a numeric suffix (matching the
   Calyx stdlib convention, e.g. `and0 = std_and(32)`).  Unknown operators fall
   back to "add" so lowering stays total. *)
Definition binop_name (op : string) : string :=
  if String.eqb op "sub" then "sub"
  else if String.eqb op "and" then "and0"
  else if String.eqb op "or" then "or0"
  else if String.eqb op "xor" then "xor0"
  else if String.eqb op "eq" then "eq"
  else if String.eqb op "lsl" then "lsh"
  else if String.eqb op "lsr" then "rsh"
  else if String.eqb op "lt" then "lt"
  else if String.eqb op "le" then "le"
  else if String.eqb op "gt" then "gt"
  else if String.eqb op "ge" then "ge"
  else if String.eqb op "neq" then "neq"
  else if String.eqb op "slt" then "slt"
  else if String.eqb op "sle" then "sle"
  else if String.eqb op "sgt" then "sgt"
  else if String.eqb op "sge" then "sge"
  else if String.eqb op "asr" then "asr"
  else "add".

Definition binop_prim (op : string) : string :=
  if String.eqb op "sub" then "std_sub"
  else if String.eqb op "and" then "std_and"
  else if String.eqb op "or" then "std_or"
  else if String.eqb op "xor" then "std_xor"
  else if String.eqb op "eq" then "std_eq"
  else if String.eqb op "lsl" then "std_lsh"
  else if String.eqb op "lsr" then "std_rsh"
  else if String.eqb op "lt" then "std_lt"
  else if String.eqb op "le" then "std_le"
  else if String.eqb op "gt" then "std_gt"
  else if String.eqb op "ge" then "std_ge"
  else if String.eqb op "neq" then "std_neq"
  else if String.eqb op "slt" then "std_slt"
  else if String.eqb op "sle" then "std_sle"
  else if String.eqb op "sgt" then "std_sgt"
  else if String.eqb op "sge" then "std_sge"
  else if String.eqb op "asr" then "std_srsh"
  else "std_add".

(* A unary per-occurrence suffix, so nested operators get distinct cell names
   (`add`, `addx`, `addxx`, ...).  Index 0 is the empty suffix, so single-level
   expressions keep their original cell names. *)
Fixpoint nat_suffix (n : nat) : string :=
  match n with
  | 0 => ""
  | S n' => String.append "x" (nat_suffix n')
  end.

Definition cat_name (n : nat) : string := String.append "cat" (nat_suffix n).

(* Lower an expression to (connections, rhs, cells) in one traversal, threading a
   counter so every operator instantiation gets a unique cell name. *)
Definition mem_lookup (mems : list (string * nat * nat)) (name : string) : option (nat * nat) :=
  match List.find (fun m => String.eqb (fst (fst m)) name) mems with
  | Some m => Some (snd (fst m), snd m)
  | None => None
  end.

Fixpoint lower_expr (width : nat) (n : nat) (e : k_expr)
  : nat * (list calyx_connection * calyx_rhs * list calyx_cell) :=
  match e with
  | KConst v => (n, (nil, calyx_Const width v, nil))
  | KVar v => (n, (nil, calyx_Sig (String.append v ".out"),
                   cons (calyx_Cell v "std_wire" width) nil))
  | KRead r => (n, (nil, calyx_Sig (String.append r ".out"), nil))
  | KInput i => (n, (nil, calyx_Sig i, nil))
  | KBinop op l r =>
      let c := String.append (binop_name op) (nat_suffix n) in
      let '(n1, (cl, rl, ccl)) := lower_expr width (S n) l in
      let '(n2, (cr, rr, ccr)) := lower_expr width n1 r in
      (n2, (List.app (List.app cl cr)
                (cons (calyx_Conn (String.append c ".left") rl)
                      (cons (calyx_Conn (String.append c ".right") rr) nil)),
            calyx_Sig (String.append c ".out"),
            List.app (List.app ccl ccr) (cons (calyx_Cell c (binop_prim op) width) nil)))
  | KCat sz2 l r =>
      let c := cat_name n in
      let csl := cat_name (S n) in
      let csr := cat_name (S (S n)) in
      let '(n1, (cl, rl, ccl)) := lower_expr width (S (S (S n))) l in
      let '(n2, (cr, rr, ccr)) := lower_expr width n1 r in
      (n2, (List.app (List.app cl cr)
                (cons (calyx_Conn (String.append csl ".in") rl)
                      (cons (calyx_Conn (String.append csr ".in") rr)
                            (cons (calyx_Conn (String.append c ".left") (calyx_Sig (String.append csl ".out")))
                                  (cons (calyx_Conn (String.append c ".right") (calyx_Sig (String.append csr ".out"))) nil)))),
            calyx_Sig (String.append c ".out"),
            List.app (List.app ccl ccr)
              (cons (calyx_CellW c "std_cat" (cons (width - sz2) (cons sz2 (cons width nil))))
                    (cons (calyx_CellW csl "std_slice" (cons width (cons (width - sz2) nil)))
                          (cons (calyx_CellW csr "std_slice" (cons width (cons sz2 nil))) nil)))))
  | KPad sz e =>
      let c := cat_name n in
      let '(n1, (cs, rhs, ccs)) := lower_expr width (S n) e in
      (n1, (List.app cs (cons (calyx_Conn (String.append c ".in") rhs) nil),
            calyx_Sig (String.append c ".out"),
            List.app ccs (cons (calyx_CellW c "std_pad" (cons width (cons width nil))) nil)))
  | KSext sz e =>
      let c := cat_name n in
      let '(n1, (cs, rhs, ccs)) := lower_expr width (S n) e in
      (n1, (List.app cs (cons (calyx_Conn (String.append c ".in") rhs) nil),
            calyx_Sig (String.append c ".out"),
            List.app ccs (cons (calyx_CellW c "std_signext" (cons sz (cons width nil))) nil)))
  | KUnop _op e =>
      let c := String.append "inv" (nat_suffix n) in
      let '(n1, (cs, rhs, ccs)) := lower_expr width (S n) e in
      (n1, (List.app cs (cons (calyx_Conn (String.append c ".in") rhs) nil),
            calyx_Sig (String.append c ".out"),
            List.app ccs (cons (calyx_Cell c "std_not" width) nil)))
  | KMemRead _ _ =>
      (n, (nil, calyx_Const 0 0,
           cons (calyx_Cell (String.append "__UNSUPPORTED__" "mem_read") "std_wire" 0) nil))
  | KUnsupportedE what =>
      (n, (nil, calyx_Const 0 0,
           cons (calyx_Cell (String.append "__UNSUPPORTED__" what) "std_wire" 0) nil))
  end.

Definition convert_expr (width : nat) (e : k_expr) : list calyx_connection * calyx_rhs :=
  let '(_, (cs, rhs, _)) := lower_expr width 0 e in (cs, rhs).

Definition expr_cells (width : nat) (e : k_expr) : list calyx_cell :=
  let '(_, (_, _, cells)) := lower_expr width 0 e in cells.

(* Flatten a Seq into its steps (so combinational assigns contribute no step). *)
Definition seq_steps (c : calyx_control) : list calyx_control :=
  match c with
  | calyx_Seq steps => steps
  | _ => cons c nil
  end.

(* Lower an action to (continuous wires, groups, control), threading the cell-name
   counter so operators in *separate* actions of a KSeq also get unique cells.
   `gname` is the group-name prefix, extended for sub-actions so groups stay
   unique. *)
Fixpoint lower_action (width : nat) (n : nat) (gname : string) (a : k_action)
  : nat * (list calyx_connection * list calyx_group * calyx_control) :=
  match a with
  | KWrite reg e =>
      let '(n1, (cs, rhs, _)) := lower_expr width n e in
      let conns := cons (calyx_Conn (String.append reg ".in") rhs)
                        (cons (calyx_Conn (String.append reg ".write_en") (calyx_Const 1 1))
                              (cons (calyx_Conn (String.append gname "[done]") (calyx_Sig (String.append reg ".done"))) nil)) in
      (n1, (cs, cons (calyx_Group gname conns) nil, calyx_Seq (cons (calyx_Enable gname) nil)))
  | KAssign lhs e =>
      let '(n1, (cs, rhs, _)) := lower_expr width n e in
      let conns := List.app cs (cons (calyx_Conn (String.append lhs ".in") rhs) nil) in
      (n1, (conns, nil, calyx_Seq nil))
  | KSeq a1 a2 =>
      let '(n1, (w1, g1, c1)) := lower_action width n (String.append gname "a") a1 in
      let '(n2, (w2, g2, c2)) := lower_action width n1 (String.append gname "b") a2 in
      (n2, (List.app w2 w1, List.app g1 g2, calyx_Seq (List.app (seq_steps c1) (seq_steps c2))))
  | KIf cond tb fb =>
      let '(n1, (gcond, crhs, _)) := lower_expr width n cond in
      let '(n2, (w1, g1, c1)) := lower_action width n1 (String.append gname "t") tb in
      let '(n3, (w2, g2, c2)) := lower_action width n2 (String.append gname "f") fb in
      (n3, (List.app gcond (List.app w1 w2), List.app g1 g2, calyx_If crhs c1 c2))
  | KMemWrite _ _ _ => (n, (nil, nil, calyx_Seq nil))
  | KSkip => (n, (nil, nil, calyx_Seq nil))
  | KUnsupported _what => (n, (nil, nil, calyx_Seq nil))
  end.

Fixpoint action_cells (width : nat) (n : nat) (a : k_action) : nat * list calyx_cell :=
  match a with
  | KWrite _ e => let '(n1, (_, _, cells)) := lower_expr width n e in (n1, cells)
  | KAssign lhs e => let '(n1, (_, _, cells)) := lower_expr width n e in (n1, cons (calyx_Cell lhs "std_wire" width) cells)
  | KSeq a1 a2 =>
      let '(n1, c1) := action_cells width n a1 in
      let '(n2, c2) := action_cells width n1 a2 in
      (n2, List.app c1 c2)
  | KIf c tb fb =>
      let '(n1, (_, _, ccells)) := lower_expr width n c in
      let '(n2, ctb) := action_cells width n1 tb in
      let '(n3, cfb) := action_cells width n2 fb in
      (n3, List.app ccells (List.app ctb cfb))
  | KMemWrite _ _ _ => (n, nil)
  | KSkip => (n, nil)
  | KUnsupported what => (n, cons (calyx_Cell (String.append "__UNSUPPORTED__" what) "std_wire" 0) nil)
  end.

Fixpoint lower_expr_mem (width : nat) (mems : list (string * nat * nat)) (n : nat) (e : k_expr)
  : nat * (list calyx_connection * calyx_rhs * list calyx_cell) :=
  match e with
  | KConst v => (n, (nil, calyx_Const width v, nil))
  | KVar v => (n, (nil, calyx_Sig (String.append v ".out"),
                   cons (calyx_Cell v "std_wire" width) nil))
  | KRead r => (n, (nil, calyx_Sig (String.append r ".out"), nil))
  | KInput i => (n, (nil, calyx_Sig i, nil))
  | KBinop op l r =>
      let c := String.append (binop_name op) (nat_suffix n) in
      let '(n1, (cl, rl, ccl)) := lower_expr_mem width mems (S n) l in
      let '(n2, (cr, rr, ccr)) := lower_expr_mem width mems n1 r in
      (n2, (List.app (List.app cl cr)
                (cons (calyx_Conn (String.append c ".left") rl)
                      (cons (calyx_Conn (String.append c ".right") rr) nil)),
            calyx_Sig (String.append c ".out"),
            List.app (List.app ccl ccr) (cons (calyx_Cell c (binop_prim op) width) nil)))
  | KCat sz2 l r =>
      let c := cat_name n in
      let csl := cat_name (S n) in
      let csr := cat_name (S (S n)) in
      let '(n1, (cl, rl, ccl)) := lower_expr_mem width mems (S (S (S n))) l in
      let '(n2, (cr, rr, ccr)) := lower_expr_mem width mems n1 r in
      (n2, (List.app (List.app cl cr)
                (cons (calyx_Conn (String.append csl ".in") rl)
                      (cons (calyx_Conn (String.append csr ".in") rr)
                            (cons (calyx_Conn (String.append c ".left") (calyx_Sig (String.append csl ".out")))
                                  (cons (calyx_Conn (String.append c ".right") (calyx_Sig (String.append csr ".out"))) nil)))),
            calyx_Sig (String.append c ".out"),
            List.app (List.app ccl ccr)
              (cons (calyx_CellW c "std_cat" (cons (width - sz2) (cons sz2 (cons width nil))))
                    (cons (calyx_CellW csl "std_slice" (cons width (cons (width - sz2) nil)))
                          (cons (calyx_CellW csr "std_slice" (cons width (cons sz2 nil))) nil)))))
  | KPad sz e =>
      let c := cat_name n in
      let '(n1, (cs, rhs, ccs)) := lower_expr_mem width mems (S n) e in
      (n1, (List.app cs (cons (calyx_Conn (String.append c ".in") rhs) nil),
            calyx_Sig (String.append c ".out"),
            List.app ccs (cons (calyx_CellW c "std_pad" (cons width (cons width nil))) nil)))
  | KSext sz e =>
      let c := cat_name n in
      let '(n1, (cs, rhs, ccs)) := lower_expr_mem width mems (S n) e in
      (n1, (List.app cs (cons (calyx_Conn (String.append c ".in") rhs) nil),
            calyx_Sig (String.append c ".out"),
            List.app ccs (cons (calyx_CellW c "std_signext" (cons sz (cons width nil))) nil)))
  | KUnop _op e =>
      let c := String.append "inv" (nat_suffix n) in
      let '(n1, (cs, rhs, ccs)) := lower_expr_mem width mems (S n) e in
      (n1, (List.app cs (cons (calyx_Conn (String.append c ".in") rhs) nil),
            calyx_Sig (String.append c ".out"),
            List.app ccs (cons (calyx_Cell c "std_not" width) nil)))
  | KMemRead mem addr =>
      let '(n1, (cs, rhs, ccs)) := lower_expr_mem width mems (S n) addr in
      match mem_lookup mems mem with
      | Some (ew, aw) =>
          (n1, (List.app cs (cons (calyx_Conn (String.append mem ".addr0") rhs) nil),
                calyx_Sig (String.append mem ".read_data"),
                List.app ccs (cons (calyx_CellW mem "std_mem_d1" (cons ew (cons (Nat.pow 2 aw) (cons aw nil)))) nil)))
      | None => (n1, (cs, calyx_Const 0 0, ccs))
      end
  | KUnsupportedE what =>
      (n, (nil, calyx_Const 0 0,
           cons (calyx_Cell (String.append "__UNSUPPORTED__" what) "std_wire" 0) nil))
  end.


Fixpoint lower_action_mem (width : nat) (mems : list (string * nat * nat)) (n : nat) (gname : string) (a : k_action)
  : nat * (list calyx_connection * list calyx_group * calyx_control) :=
  match a with
  | KWrite reg e =>
      let '(n1, (cs, rhs, _)) := lower_expr_mem width mems n e in
      let conns := cons (calyx_Conn (String.append reg ".in") rhs)
                        (cons (calyx_Conn (String.append reg ".write_en") (calyx_Const 1 1))
                              (cons (calyx_Conn (String.append gname "[done]") (calyx_Sig (String.append reg ".done"))) nil)) in
      (n1, (cs, cons (calyx_Group gname conns) nil, calyx_Seq (cons (calyx_Enable gname) nil)))
  | KAssign lhs e =>
      let '(n1, (cs, rhs, _)) := lower_expr_mem width mems n e in
      let conns := List.app cs (cons (calyx_Conn (String.append lhs ".in") rhs) nil) in
      (n1, (conns, nil, calyx_Seq nil))
  | KSeq a1 a2 =>
      let '(n1, (w1, g1, c1)) := lower_action_mem width mems n (String.append gname "a") a1 in
      let '(n2, (w2, g2, c2)) := lower_action_mem width mems n1 (String.append gname "b") a2 in
      (n2, (List.app w2 w1, List.app g1 g2, calyx_Seq (List.app (seq_steps c1) (seq_steps c2))))
  | KIf cond tb fb =>
      let '(n1, (gcond, crhs, _)) := lower_expr_mem width mems n cond in
      let '(n2, (w1, g1, c1)) := lower_action_mem width mems n1 (String.append gname "t") tb in
      let '(n3, (w2, g2, c2)) := lower_action_mem width mems n2 (String.append gname "f") fb in
      (n3, (List.app gcond (List.app w1 w2), List.app g1 g2, calyx_If crhs c1 c2))
  | KMemWrite mem addr data =>
      let '(n1, (cs1, raddr, _)) := lower_expr_mem width mems n addr in
      let '(n2, (cs2, rdata, _)) := lower_expr_mem width mems n1 data in
      let conns := List.app cs1 (List.app cs2
        (cons (calyx_Conn (String.append mem ".write_en") (calyx_Const 1 1))
              (cons (calyx_Conn (String.append mem ".addr0") raddr)
                    (cons (calyx_Conn (String.append mem ".write_data") rdata)
                          (cons (calyx_Conn (String.append gname "[done]") (calyx_Sig (String.append mem ".done"))) nil))))) in
      (n2, (conns, cons (calyx_Group gname conns) nil, calyx_Seq (cons (calyx_Enable gname) nil)))
  | KSkip => (n, (nil, nil, calyx_Seq nil))
  | KUnsupported _what => (n, (nil, nil, calyx_Seq nil))
  end.


Fixpoint action_cells_mem (width : nat) (mems : list (string * nat * nat)) (n : nat) (a : k_action) : nat * list calyx_cell :=
  match a with
  | KWrite _ e => let '(n1, (_, _, cells)) := lower_expr_mem width mems n e in (n1, cells)
  | KAssign lhs e => let '(n1, (_, _, cells)) := lower_expr_mem width mems n e in (n1, cons (calyx_Cell lhs "std_wire" width) cells)
  | KSeq a1 a2 =>
      let '(n1, c1) := action_cells_mem width mems n a1 in
      let '(n2, c2) := action_cells_mem width mems n1 a2 in
      (n2, List.app c1 c2)
  | KIf c tb fb =>
      let '(n1, (_, _, ccells)) := lower_expr_mem width mems n c in
      let '(n2, ctb) := action_cells_mem width mems n1 tb in
      let '(n3, cfb) := action_cells_mem width mems n2 fb in
      (n3, List.app ccells (List.app ctb cfb))
  | KMemWrite mem addr data =>
      let '(n1, (_, _, c1)) := lower_expr_mem width mems n addr in
      let '(n2, (_, _, c2)) := lower_expr_mem width mems n1 data in
      (n2, List.app c1 (List.app c2
        (match mem_lookup mems mem with
         | Some (ew, aw) => cons (calyx_CellW mem "std_mem_d1" (cons ew (cons (Nat.pow 2 aw) (cons aw nil)))) nil
         | None => nil
         end)))
  | KSkip => (n, nil)
  | KUnsupported what => (n, cons (calyx_Cell (String.append "__UNSUPPORTED__" what) "std_wire" 0) nil)
  end.


Fixpoint cell_named (name : string) (cells : list calyx_cell) : bool :=
  match cells with
  | nil => false
  | cons (calyx_Cell n _ _) rest => if String.eqb name n then true else cell_named name rest
  | cons (calyx_CellW n _ _) rest => if String.eqb name n then true else cell_named name rest
  end.

Fixpoint dedup_cells (cells : list calyx_cell) : list calyx_cell :=
  match cells with
  | nil => nil
  | cons (calyx_Cell n p w) rest =>
      if cell_named n rest then dedup_cells rest
      else cons (calyx_Cell n p w) (dedup_cells rest)
  | cons (calyx_CellW n p ws) rest =>
      if cell_named n rest then dedup_cells rest
      else cons (calyx_CellW n p ws) (dedup_cells rest)
  end.

Fixpoint reg_cells (width : nat) (regs : list string) : list calyx_cell :=
  match regs with
  | nil => nil
  | cons r rest => cons (calyx_Cell r "std_reg" width) (reg_cells width rest)
  end.

Definition kalyx_cells (d : k_design) : list calyx_cell :=
  dedup_cells (List.app (reg_cells (k_width d) (k_regs d)) (snd (action_cells (k_width d) 0 (k_body d)))).

Definition kalyx_wires (d : k_design) : list calyx_connection :=
  let '(_, (ws, _, _)) := lower_action (k_width d) 0 "update" (k_body d) in ws.

Definition kalyx_groups (d : k_design) : list calyx_group :=
  let '(_, (_, gs, _)) := lower_action (k_width d) 0 "update" (k_body d) in gs.

Definition schedule_to_control (d : k_design) : calyx_control :=
  let '(_, (_, _, cs)) := lower_action (k_width d) 0 "update" (k_body d) in cs.

Definition kalyx_compile (d : k_design) : calyx_component :=
  calyx_Component (k_name d) (k_inputs d) (kalyx_cells d) (kalyx_wires d) (kalyx_groups d) (schedule_to_control d) (k_init d).

(* Memory-aware lowering/compilation (used by the memory designs). *)
Definition kalyx_cells_mem (d : k_design) : list calyx_cell :=
  dedup_cells (List.app (reg_cells (k_width d) (k_regs d)) (snd (action_cells_mem (k_width d) (k_mems d) 0 (k_body d)))).

Definition kalyx_wires_mem (d : k_design) : list calyx_connection :=
  let '(_, (ws, _, _)) := lower_action_mem (k_width d) (k_mems d) 0 "update" (k_body d) in ws.

Definition kalyx_groups_mem (d : k_design) : list calyx_group :=
  let '(_, (_, gs, _)) := lower_action_mem (k_width d) (k_mems d) 0 "update" (k_body d) in gs.

Definition schedule_to_control_mem (d : k_design) : calyx_control :=
  let '(_, (_, _, cs)) := lower_action_mem (k_width d) (k_mems d) 0 "update" (k_body d) in cs.

Definition kalyx_compile_mem (d : k_design) : calyx_component :=
  calyx_Component (k_name d) (k_inputs d) (kalyx_cells_mem d) (kalyx_wires_mem d) (kalyx_groups_mem d) (schedule_to_control_mem d) (k_init d).
