(*! Kalyx | Denotational semantics: source k_action and emitted Calyx !*)
From Coq Require Import Strings.String Lists.List PeanoNat NArith Ascii Bool.
From Kalyx Require Import KalyxSource KalyxCore KalyxCalyxAst.

Definition wire_env := string -> nat.

(* ---- source expression/action denotation ---- *)

Definition reg_update (regs : string -> nat) (name : string) (v : nat) : string -> nat :=
  fun n => if String.eqb n name then v else regs n.

(* The input width (first width parameter) of a `std_signext[in_width, out_width]`
   cell. *)
Definition sext_iw (ws : option (list nat)) : nat :=
  match ws with
  | Some (cons iw _) => iw
  | _ => 0
  end.

(* Sign extension: reinterpret the low [iw] bits of [v] as a two's-complement
   signed value and extend it to [width] bits (a nat mod 2^width). *)
Definition signext_value (iw width v : nat) : nat :=
  let x := Nat.modulo v (Nat.pow 2 iw) in
  if Nat.ltb x (Nat.pow 2 (iw - 1))
  then x
  else Nat.modulo (x + Nat.pow 2 width - Nat.pow 2 iw) (Nat.pow 2 width).

(* Arithmetic shift right (Calyx std_srsh): the width-based sign-filling shift
   computed by the former `add (lsr a b) (and (sub 0 (lsr a (w-1))) (lsl ...))`
   desugar. *)
Definition asr_value (width lv rv : nat) : nat :=
  let m := Nat.pow 2 width in
  let s := Nat.shiftr lv (width - 1) in
  let t := Nat.modulo (Nat.shiftl 1 rv) m in
  let u := Nat.modulo (t + m - 1) m in
  let v := Nat.modulo (Nat.shiftl u (Nat.modulo (width + m - rv) m)) m in
  Nat.modulo (Nat.shiftr lv rv + Nat.land (Nat.modulo (m - s) m) v) m.

Fixpoint eval_expr (width : nat) (regs : string -> nat) (env : wire_env) (e : k_expr) : nat :=
  match e with
  | KConst v => v
  | KVar name => env name
  | KRead r => regs r
  | KInput i => regs i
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
      else if String.eqb op "lsl" then Nat.modulo (Nat.shiftl lv rv) m
      else if String.eqb op "lsr" then Nat.shiftr lv rv
      else if String.eqb op "lt" then if Nat.ltb lv rv then 1 else 0
      else if String.eqb op "le" then if Nat.leb lv rv then 1 else 0
      else if String.eqb op "gt" then if Nat.ltb rv lv then 1 else 0
      else if String.eqb op "ge" then if Nat.leb rv lv then 1 else 0
      else if String.eqb op "neq" then if Nat.eqb lv rv then 0 else 1
      else if String.eqb op "slt" then if Nat.ltb (Nat.lxor lv (Nat.pow 2 (width - 1))) (Nat.lxor rv (Nat.pow 2 (width - 1))) then 1 else 0
      else if String.eqb op "sle" then if Nat.leb (Nat.lxor lv (Nat.pow 2 (width - 1))) (Nat.lxor rv (Nat.pow 2 (width - 1))) then 1 else 0
      else if String.eqb op "sgt" then if Nat.ltb (Nat.lxor rv (Nat.pow 2 (width - 1))) (Nat.lxor lv (Nat.pow 2 (width - 1))) then 1 else 0
      else if String.eqb op "sge" then if Nat.leb (Nat.lxor rv (Nat.pow 2 (width - 1))) (Nat.lxor lv (Nat.pow 2 (width - 1))) then 1 else 0
      else if String.eqb op "asr" then asr_value width lv rv
      else 0
  | KCat sz2 l r =>
      Nat.modulo (Nat.shiftl (Nat.modulo (eval_expr width regs env l) (Nat.pow 2 (width - sz2))) sz2
                  + Nat.modulo (eval_expr width regs env r) (Nat.pow 2 sz2)) (Nat.pow 2 width)
  | KPad _ e => eval_expr width regs env e
  | KSext sz e => signext_value sz width (eval_expr width regs env e)
  | KUnop op e =>
      if String.eqb op "not"
      then (Nat.pow 2 width - 1) - eval_expr width regs env e
      else 0
  | KMemRead _ _ => 0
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
  | KMemWrite _ _ _ => (regs, env)
  | KSkip => (regs, env)
  | KUnsupported _ => (regs, env)
  end.

Definition mem_update (mems : string -> nat -> nat) (mem : string) (addr data : nat) : string -> nat -> nat :=
  fun m a => if String.eqb m mem then (if Nat.eqb a addr then data else mems m a) else mems m a.

Fixpoint eval_expr_mem (width : nat) (regs : string -> nat) (mems : string -> nat -> nat) (env : wire_env) (e : k_expr) : nat :=
  match e with
  | KConst v => v
  | KVar name => env name
  | KRead r => regs r
  | KInput i => regs i
  | KBinop op l r =>
      let lv := eval_expr_mem width regs mems env l in
      let rv := eval_expr_mem width regs mems env r in
      let m := Nat.pow 2 width in
      if String.eqb op "add" then Nat.modulo (lv + rv) m
      else if String.eqb op "sub" then Nat.modulo (lv + m - rv) m
      else if String.eqb op "and" then Nat.land lv rv
      else if String.eqb op "or" then Nat.lor lv rv
      else if String.eqb op "xor" then Nat.lxor lv rv
      else if String.eqb op "eq" then if Nat.eqb lv rv then 1 else 0
      else if String.eqb op "lsl" then Nat.modulo (Nat.shiftl lv rv) m
      else if String.eqb op "lsr" then Nat.shiftr lv rv
      else if String.eqb op "lt" then if Nat.ltb lv rv then 1 else 0
      else if String.eqb op "le" then if Nat.leb lv rv then 1 else 0
      else if String.eqb op "gt" then if Nat.ltb rv lv then 1 else 0
      else if String.eqb op "ge" then if Nat.leb rv lv then 1 else 0
      else if String.eqb op "neq" then if Nat.eqb lv rv then 0 else 1
      else if String.eqb op "slt" then if Nat.ltb (Nat.lxor lv (Nat.pow 2 (width - 1))) (Nat.lxor rv (Nat.pow 2 (width - 1))) then 1 else 0
      else if String.eqb op "sle" then if Nat.leb (Nat.lxor lv (Nat.pow 2 (width - 1))) (Nat.lxor rv (Nat.pow 2 (width - 1))) then 1 else 0
      else if String.eqb op "sgt" then if Nat.ltb (Nat.lxor rv (Nat.pow 2 (width - 1))) (Nat.lxor lv (Nat.pow 2 (width - 1))) then 1 else 0
      else if String.eqb op "sge" then if Nat.leb (Nat.lxor rv (Nat.pow 2 (width - 1))) (Nat.lxor lv (Nat.pow 2 (width - 1))) then 1 else 0
      else if String.eqb op "asr" then asr_value width lv rv
      else 0
  | KCat sz2 l r =>
      Nat.modulo (Nat.shiftl (Nat.modulo (eval_expr_mem width regs mems env l) (Nat.pow 2 (width - sz2))) sz2
                  + Nat.modulo (eval_expr_mem width regs mems env r) (Nat.pow 2 sz2)) (Nat.pow 2 width)
  | KPad _ e => eval_expr_mem width regs mems env e
  | KSext sz e => signext_value sz width (eval_expr_mem width regs mems env e)
  | KUnop op e =>
      if String.eqb op "not"
      then (Nat.pow 2 width - 1) - eval_expr_mem width regs mems env e
      else 0
  | KMemRead mem addr => mems mem (eval_expr_mem width regs mems env addr)
  | KUnsupportedE _ => 0
  end.


Fixpoint exec_action_mem (width : nat) (a : k_action) (regs : string -> nat) (mems : string -> nat -> nat) (env : wire_env) : (string -> nat) * (string -> nat -> nat) * wire_env :=
  match a with
  | KWrite reg e => (reg_update regs reg (eval_expr_mem width regs mems env e), mems, env)
  | KAssign lhs e => (regs, mems, env_update env lhs (eval_expr_mem width regs mems env e))
  | KSeq a1 a2 =>
      let '(r1, m1, env1) := exec_action_mem width a1 regs mems env in
      exec_action_mem width a2 r1 m1 env1
  | KIf c tb fb =>
      if Nat.eqb (eval_expr_mem width regs mems env c) 0
      then exec_action_mem width fb regs mems env
      else exec_action_mem width tb regs mems env
  | KMemWrite mem addr data =>
      (regs, mem_update mems mem (eval_expr_mem width regs mems env addr) (eval_expr_mem width regs mems env data), env)
  | KSkip => (regs, mems, env)
  | KUnsupported _ => (regs, mems, env)
  end.


Definition empty_env : wire_env := fun _ => 0.

(* ---- memory-aware design semantics (used by the memory designs) ---- *)
Definition design_next_mem (d : k_design) : string -> nat :=
  fst (fst (exec_action_mem (k_width d) (k_body d) (k_init d) (k_mem_init d) empty_env)).

Definition exec_step_mem (d : k_design) (regs : string -> nat) (mems : string -> nat -> nat)
  : (string -> nat) * (string -> nat -> nat) :=
  let '(r, m, _) := exec_action_mem (k_width d) (k_body d) regs mems empty_env in (r, m).

Fixpoint design_run_mem (d : k_design) (n : nat) : (string -> nat) * (string -> nat -> nat) :=
  match n with
  | 0 => (k_init d, k_mem_init d)
  | S n' => let '(r, m) := design_run_mem d n' in exec_step_mem d r m
  end.


Definition design_next (d : k_design) : string -> nat :=
  fst (exec_action (k_width d) (k_body d) (k_init d) empty_env).

(* ---- multi-cycle: one clock step + the N-cycle trace ---- *)

(* One clock step from an arbitrary register state.  For single-cycle designs
   this is exactly design_next; pipelined primitives (std_mult_pipe) will make
   the step depend on a per-cycle state, which is the follow-up. *)
Definition exec_step (d : k_design) (regs : string -> nat) : string -> nat :=
  fst (exec_action (k_width d) (k_body d) regs empty_env).

(* The register state after n clock cycles.  design_run d 1 = design_next d. *)
Fixpoint design_run (d : k_design) (n : nat) : string -> nat :=
  match n with
  | 0 => k_init d
  | S n' => exec_step d (design_run d n')
  end.

Lemma design_run_0 : forall d, design_run d 0 = k_init d.
Proof. reflexivity. Qed.

Lemma design_run_1 : forall d, design_run d 1 = design_next d.
Proof. intros. reflexivity. Qed.

Lemma design_run_S : forall d n, design_run d (S n) = exec_step d (design_run d n).
Proof. reflexivity. Qed.

(* Re-seed a design with a new initial register state (same body/width/regs). *)
Definition set_init (d : k_design) (init : string -> nat) : k_design :=
  {| k_name := k_name d; k_inputs := k_inputs d; k_width := k_width d; k_regs := k_regs d; k_init := init; k_body := k_body d |}.

(* The trace composes: running n+m cycles equals running n then m more. *)
Lemma design_run_add : forall d n m,
  design_run d (n + m) = design_run (set_init d (design_run d n)) m.
Proof.
  intros d n m. revert d n. induction m as [| m' IH]; intros d n.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite Nat.add_succ_r. rewrite !design_run_S.
    unfold set_init, exec_step. rewrite IH. reflexivity.
Qed.

(* ---- multi-cycle pipeline-shift ---- *)

(* The std_mult_pipe pipeline: three internal stage registers.  Advancing one
   cycle shifts the product left * right into ._internal_0, and each stage
   shifts down, so ._internal_2 (the `out` port's source) holds the product
   from two cycles ago. *)
Definition pipe_shift (base : string) (prod : nat) (pipe : string -> nat) : string -> nat :=
  fun r => if String.eqb r (String.append base "._internal_0") then prod
           else if String.eqb r (String.append base "._internal_1") then pipe (String.append base "._internal_0")
           else if String.eqb r (String.append base "._internal_2") then pipe (String.append base "._internal_1")
           else pipe r.

Lemma String_eqb_append : forall base a b,
  String.eqb (String.append base a) (String.append base b) = String.eqb a b.
Proof.
  induction base as [| c rest IH]; intros a b.
  - simpl. reflexivity.
  - simpl. rewrite Ascii.eqb_refl. rewrite IH. reflexivity.
Qed.

Lemma pipe_shift_internal_0 : forall base prod pipe,
  pipe_shift base prod pipe (String.append base "._internal_0") = prod.
Proof. intros. unfold pipe_shift. rewrite String.eqb_refl. reflexivity. Qed.

Lemma pipe_shift_internal_1 : forall base prod pipe,
  pipe_shift base prod pipe (String.append base "._internal_1") = pipe (String.append base "._internal_0").
Proof.
  intros. unfold pipe_shift.
  rewrite (String_eqb_append base "._internal_1" "._internal_0"). simpl.
  rewrite String.eqb_refl. reflexivity.
Qed.

Lemma pipe_shift_internal_2 : forall base prod pipe,
  pipe_shift base prod pipe (String.append base "._internal_2") = pipe (String.append base "._internal_1").
Proof.
  intros. unfold pipe_shift.
  rewrite (String_eqb_append base "._internal_2" "._internal_0"). simpl.
  rewrite (String_eqb_append base "._internal_2" "._internal_1"). simpl.
  rewrite String.eqb_refl. reflexivity.
Qed.

(* N-cycle iteration of the shift; prods is newest-first. *)
Fixpoint pipe_run (base : string) (prods : list nat) (pipe : string -> nat) : string -> nat :=
  match prods with
  | nil => pipe
  | p :: ps => pipe_shift base p (pipe_run base ps pipe)
  end.

(* After three cycles the oldest product has reached ._internal_2 (the out port). *)
Lemma pipe_run_internal_2 : forall base p0 p1 p2 pipe,
  pipe_run base (cons p0 (cons p1 (cons p2 nil))) pipe (String.append base "._internal_2") = p2.
Proof.
  intros. cbn [pipe_run]. rewrite pipe_shift_internal_2. rewrite pipe_shift_internal_1. rewrite pipe_shift_internal_0. reflexivity.
Qed.

(* Advance every in-flight std_mult_pipe in one cycle.  goes is the list of
   (base, product) pairs for the primitives whose @go is asserted this cycle. *)
Fixpoint pipe_step (goes : list (string * nat)) (pipe : string -> nat) : string -> nat :=
  match goes with
  | nil => pipe
  | (base, prod) :: rest => pipe_shift base prod (pipe_step rest pipe)
  end.

Lemma pipe_step_nil : forall pipe, pipe_step nil pipe = pipe.
Proof. reflexivity. Qed.

Lemma pipe_step_cons_internal_0 : forall base prod rest pipe,
  pipe_step ((base, prod) :: rest) pipe (String.append base "._internal_0") = prod.
Proof. intros. cbn [pipe_step]. apply pipe_shift_internal_0. Qed.

(* ---- emitted-Calxy denotation (fuel-bounded port resolution) ---- *)

(* Enough fuel for the deepest supported nesting (each binary-operator level
   consumes ~4 fuel for port resolution, plus the control-walk overhead). *)
Definition fuel : nat := 32.


(* Strip a fixed suffix, returning the base name if present. *)
Definition strip_suffix (suffix : string) (s : string) : option string :=
  let n := String.length s in
  let m := String.length suffix in
  if Nat.ltb m n then
    if String.eqb (String.substring (n - m) m s) suffix then Some (String.substring 0 (n - m) s) else None
  else None.

(* Find a memory-write group's (mem, addr_rhs, data_rhs) by its `.write_en` conn. *)

Fixpoint wire_lookup (port : string) (wires : list calyx_connection) : option calyx_rhs :=
  match wires with
  | nil => None
  | cons (calyx_Conn lhs rhs) rest => if String.eqb lhs port then Some rhs else wire_lookup port rest
  end.

Definition strip_out (s : string) : string :=
  String.substring 0 (String.length s - 4) s.

(* Input ports are referenced by their bare (dot-free) name; every cell port
   carries a suffix such as ".out", ".in", ".left", ".right".  `is_input_port`
   recognises the bare names (which is where an input valuation is read). *)
Fixpoint has_dot (s : string) : bool :=
  match s with
  | EmptyString => false
  | String c s' => if Ascii.eqb c "."%char then true else has_dot s'
  end.

Definition is_input_port (port : string) : bool := negb (has_dot port).

Lemma has_dot_app : forall s1 s2, has_dot (String.append s1 s2) = orb (has_dot s1) (has_dot s2).
Proof.
  induction s1 as [| c s1' IH]; intros s2; simpl.
  - reflexivity.
  - destruct (Ascii.eqb c "."%char); simpl; [reflexivity | exact (IH s2)].
Qed.

Lemma is_input_port_left : forall c, is_input_port (String.append c ".left") = false.
Proof. intro c. unfold is_input_port. rewrite has_dot_app. cbn [has_dot]. rewrite orb_true_r. reflexivity. Qed.
Lemma is_input_port_right : forall c, is_input_port (String.append c ".right") = false.
Proof. intro c. unfold is_input_port. rewrite has_dot_app. cbn [has_dot]. rewrite orb_true_r. reflexivity. Qed.
Lemma is_input_port_in : forall c, is_input_port (String.append c ".in") = false.
Proof. intro c. unfold is_input_port. rewrite has_dot_app. cbn [has_dot]. rewrite orb_true_r. reflexivity. Qed.
Lemma is_input_port_out : forall c, is_input_port (String.append c ".out") = false.
Proof. intro c. unfold is_input_port. rewrite has_dot_app. cbn [has_dot]. rewrite orb_true_r. reflexivity. Qed.

(* Look up a cell's primitive by name. *)
Fixpoint cell_prim (name : string) (cells : list calyx_cell) : option string :=
  match cells with
  | nil => None
  | cons (calyx_Cell n p _) rest => if String.eqb name n then Some p else cell_prim name rest
  | cons (calyx_CellW n p _) rest => if String.eqb name n then Some p else cell_prim name rest
  end.

(* Look up a multi-width cell's width list by name (calyx_Cell has no list). *)
Fixpoint cell_widths (name : string) (cells : list calyx_cell) : option (list nat) :=
  match cells with
  | nil => None
  | cons (calyx_Cell n _ _) rest => if String.eqb name n then None else cell_widths name rest
  | cons (calyx_CellW n _ ws) rest => if String.eqb name n then Some ws else cell_widths name rest
  end.

Definition cat_sz2 (ws : option (list nat)) : nat :=
  match ws with
  | Some (cons _ (cons sz2 _)) => sz2
  | _ => 0
  end.

(* The output width of a `std_slice[in_width, out_width]` cell, i.e. the
   second width parameter (a low-bits truncation). *)
Definition slice_ow (ws : option (list nat)) : nat :=
  match ws with
  | Some (cons _ (cons ow _)) => ow
  | _ => 0
  end.

Fixpoint eval_rhs (fuel : nat) (width : nat) (regs : string -> nat) (pipe_regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (rhs : calyx_rhs) : nat :=
  match fuel with
  | 0 => 0
  | S f =>
      match rhs with
      | calyx_Const _ v => v
      | calyx_Sig s => eval_port f width regs pipe_regs cells wires s
      end
  end

with eval_port (fuel : nat) (width : nat) (regs : string -> nat) (pipe_regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (port : string) : nat :=
  match fuel with
  | 0 => 0
  | S f =>
      if is_input_port port then regs port else
      let base := strip_out port in
      match cell_prim base cells with
      | Some prim =>
          if String.eqb prim "std_reg" then regs base
          else if String.eqb prim "std_mult_pipe" then pipe_regs (String.append base "._internal_2")
          else if String.eqb prim "std_cat" then
            Nat.modulo (Nat.shiftl (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
                                   (cat_sz2 (cell_widths base cells))
                        + eval_port f width regs pipe_regs cells wires (String.append base ".right"))
                       (Nat.pow 2 width)
          else if String.eqb prim "std_slice" then
            match wire_lookup (String.append base ".in") wires with
            | Some r => Nat.modulo (eval_rhs f width regs pipe_regs cells wires r) (Nat.pow 2 (slice_ow (cell_widths base cells)))
            | None => 0
            end
          else if String.eqb prim "std_pad" then
            match wire_lookup (String.append base ".in") wires with
            | Some r => eval_rhs f width regs pipe_regs cells wires r
            | None => 0
            end
          else if String.eqb prim "std_signext" then
            match wire_lookup (String.append base ".in") wires with
            | Some r => signext_value (sext_iw (cell_widths base cells)) width (eval_rhs f width regs pipe_regs cells wires r)
            | None => 0
            end
          else if String.eqb prim "std_add" then
            Nat.modulo (eval_port f width regs pipe_regs cells wires (String.append base ".left")
                        + eval_port f width regs pipe_regs cells wires (String.append base ".right"))
                       (Nat.pow 2 width)
          else if String.eqb prim "std_sub" then
            Nat.modulo (eval_port f width regs pipe_regs cells wires (String.append base ".left")
                        + Nat.pow 2 width
                        - eval_port f width regs pipe_regs cells wires (String.append base ".right"))
                       (Nat.pow 2 width)
          else if String.eqb prim "std_and" then
            Nat.land (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
                     (eval_port f width regs pipe_regs cells wires (String.append base ".right"))
          else if String.eqb prim "std_or" then
            Nat.lor (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
                    (eval_port f width regs pipe_regs cells wires (String.append base ".right"))
          else if String.eqb prim "std_xor" then
            Nat.lxor (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
                     (eval_port f width regs pipe_regs cells wires (String.append base ".right"))
          else if String.eqb prim "std_eq" then
            if Nat.eqb (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
                       (eval_port f width regs pipe_regs cells wires (String.append base ".right"))
            then 1 else 0
          else if String.eqb prim "std_lsh" then
            Nat.modulo (Nat.shiftl (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
                                   (eval_port f width regs pipe_regs cells wires (String.append base ".right")))
                       (Nat.pow 2 width)
          else if String.eqb prim "std_rsh" then
            Nat.shiftr (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
                       (eval_port f width regs pipe_regs cells wires (String.append base ".right"))
          else if String.eqb prim "std_lt" then
            if Nat.ltb (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
                       (eval_port f width regs pipe_regs cells wires (String.append base ".right"))
            then 1 else 0
          else if String.eqb prim "std_le" then
            if Nat.leb (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
                       (eval_port f width regs pipe_regs cells wires (String.append base ".right"))
            then 1 else 0
          else if String.eqb prim "std_gt" then
            if Nat.ltb (eval_port f width regs pipe_regs cells wires (String.append base ".right"))
                       (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
            then 1 else 0
          else if String.eqb prim "std_ge" then
            if Nat.leb (eval_port f width regs pipe_regs cells wires (String.append base ".right"))
                       (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
            then 1 else 0
          else if String.eqb prim "std_neq" then
            if Nat.eqb (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
                       (eval_port f width regs pipe_regs cells wires (String.append base ".right"))
            then 0 else 1
          else if String.eqb prim "std_slt" then
            if Nat.ltb (Nat.lxor (eval_port f width regs pipe_regs cells wires (String.append base ".left")) (Nat.pow 2 (width - 1)))
                       (Nat.lxor (eval_port f width regs pipe_regs cells wires (String.append base ".right")) (Nat.pow 2 (width - 1)))
            then 1 else 0
          else if String.eqb prim "std_sle" then
            if Nat.leb (Nat.lxor (eval_port f width regs pipe_regs cells wires (String.append base ".left")) (Nat.pow 2 (width - 1)))
                       (Nat.lxor (eval_port f width regs pipe_regs cells wires (String.append base ".right")) (Nat.pow 2 (width - 1)))
            then 1 else 0
          else if String.eqb prim "std_sgt" then
            if Nat.ltb (Nat.lxor (eval_port f width regs pipe_regs cells wires (String.append base ".right")) (Nat.pow 2 (width - 1)))
                       (Nat.lxor (eval_port f width regs pipe_regs cells wires (String.append base ".left")) (Nat.pow 2 (width - 1)))
            then 1 else 0
          else if String.eqb prim "std_sge" then
            if Nat.leb (Nat.lxor (eval_port f width regs pipe_regs cells wires (String.append base ".right")) (Nat.pow 2 (width - 1)))
                       (Nat.lxor (eval_port f width regs pipe_regs cells wires (String.append base ".left")) (Nat.pow 2 (width - 1)))
            then 1 else 0
          else if String.eqb prim "std_srsh" then
            asr_value width
              (eval_port f width regs pipe_regs cells wires (String.append base ".left"))
              (eval_port f width regs pipe_regs cells wires (String.append base ".right"))
          else if String.eqb prim "std_not" then
            match wire_lookup (String.append base ".in") wires with
            | Some r => (Nat.pow 2 width - 1) - eval_rhs f width regs pipe_regs cells wires r
            | None => (Nat.pow 2 width - 1)
            end
          else if String.eqb prim "std_wire" then
            match wire_lookup (String.append base ".in") wires with
            | Some r => eval_rhs f width regs pipe_regs cells wires r
            | None => 0
            end
          else 0
      | None =>
          match wire_lookup port wires with
          | Some r => eval_rhs f width regs pipe_regs cells wires r
          | None =>
              match wire_lookup (String.append base ".in") wires with
              | Some r => eval_rhs f width regs pipe_regs cells wires r
              | None => 0
              end
          end
      end
  end.

Definition strip_in (s : string) : string :=
  String.substring 0 (String.length s - 3) s.

Definition strip_left (s : string) : string :=
  String.substring 0 (String.length s - 5) s.

Definition strip_right (s : string) : string :=
  String.substring 0 (String.length s - 6) s.

(* Find the `port = rhs` connection, if any. *)
Fixpoint find_conn (port : string) (conns : list calyx_connection) : option calyx_rhs :=
  match conns with
  | nil => None
  | cons (calyx_Conn lhs rhs) rest => if String.eqb lhs port then Some rhs else find_conn port rest
  end.

Fixpoint find_mem_write (conns : list calyx_connection) : option (string * calyx_rhs * calyx_rhs) :=
  match conns with
  | nil => None
  | cons (calyx_Conn port _rhs) rest =>
      match strip_suffix ".write_en" port with
      | Some base =>
          match find_conn (String.append base ".addr0") conns, find_conn (String.append base ".write_data") conns with
          | Some raddr, Some rdata => Some (base, raddr, rdata)
          | _, _ => find_mem_write rest
          end
      | None => find_mem_write rest
      end
  end.

(* Find a std_mult_pipe @go group: a `.left` connection whose base also has a
   `.right` connection in the same group, returning (base, left_rhs, right_rhs). *)
Fixpoint find_pipe_in (conns : list calyx_connection) : option (string * calyx_rhs * calyx_rhs) :=
  match conns with
  | nil => None
  | cons (calyx_Conn lhs rhs) rest =>
      if String.eqb (String.substring (String.length lhs - 5) 5 lhs) ".left"
      then match find_conn (String.append (strip_left lhs) ".right") rest with
           | Some rrhs => Some (strip_left lhs, rhs, rrhs)
           | None => find_pipe_in rest
           end
      else find_pipe_in rest
  end.

(* Find the `reg.in = rhs` connection in a group, returning (reg, rhs). *)
Fixpoint find_in (conns : list calyx_connection) : option (string * calyx_rhs) :=
  match conns with
  | nil => None
  | cons (calyx_Conn lhs rhs) rest =>
      if String.eqb (String.substring (String.length lhs - 3) 3 lhs) ".in"
      then Some (strip_in lhs, rhs)
      else find_in rest
  end.

Fixpoint group_r_in (fuel : nat) (width : nat) (regs : string -> nat) (pipe_regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection)
    (groups : list calyx_group) (gname : string) : option (string * nat) :=
  match groups with
  | nil => None
  | cons (calyx_Group n conns) rest =>
      if String.eqb n gname
      then match find_in conns with
           | Some (reg, rhs) => Some (reg, eval_rhs fuel width regs pipe_regs cells wires rhs)
           | None => None
           end
      else group_r_in fuel width regs pipe_regs cells wires rest gname
  | cons (calyx_CombGroup _ _) rest => group_r_in fuel width regs pipe_regs cells wires rest gname
  end.

(* Find the connections of a named group. *)
Fixpoint find_group (gname : string) (groups : list calyx_group) : option (list calyx_connection) :=
  match groups with
  | nil => None
  | cons (calyx_Group n conns) rest => if String.eqb n gname then Some conns else find_group gname rest
  | cons (calyx_CombGroup _ _) rest => find_group gname rest
  end.

Fixpoint exec_steps (fuel : nat) (width : nat) (regs : string -> nat) (pipe_regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection)
    (groups : list calyx_group) (steps : list calyx_control) : (string -> nat) * (string -> nat) :=
  match fuel with
  | 0 => (regs, pipe_regs)
  | S f =>
      match steps with
      | nil => (regs, pipe_regs)
      | cons s rest =>
          let '(r, p) := exec_control f width regs pipe_regs cells wires groups s in
          exec_steps f width r p cells wires groups rest
      end
  end

with exec_control (fuel : nat) (width : nat) (regs : string -> nat) (pipe_regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection)
    (groups : list calyx_group) (c : calyx_control) : (string -> nat) * (string -> nat) :=
  match fuel with
  | 0 => (regs, pipe_regs)
  | S f =>
      match c with
      | calyx_Seq steps => exec_steps f width regs pipe_regs cells wires groups steps
      | calyx_Enable g =>
          match group_r_in f width regs pipe_regs cells wires groups g with
          | Some (reg, v) => (reg_update regs reg v, pipe_regs)
          | None =>
              match find_group g groups with
              | Some conns =>
                  match find_pipe_in conns with
                  | Some (base, lrhs, rrhs) =>
                      let lv := eval_rhs f width regs pipe_regs cells wires lrhs in
                      let rv := eval_rhs f width regs pipe_regs cells wires rrhs in
                      (regs, pipe_shift base (Nat.modulo (lv * rv) (Nat.pow 2 width)) pipe_regs)
                  | None => (regs, pipe_regs)
                  end
              | None => (regs, pipe_regs)
              end
          end
      | calyx_If cond tb fb =>
          if Nat.eqb (eval_rhs f width regs pipe_regs cells wires cond) 0
          then exec_control f width regs pipe_regs cells wires groups fb
          else exec_control f width regs pipe_regs cells wires groups tb
      end
  end.

Fixpoint eval_rhs_mem (fuel : nat) (width : nat) (regs : string -> nat) (mems : string -> nat -> nat) (pipe_regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (rhs : calyx_rhs) : nat :=
  match fuel with
  | 0 => 0
  | S f =>
      match rhs with
      | calyx_Const _ v => v
      | calyx_Sig s => eval_port_mem f width regs mems pipe_regs cells wires s
      end
  end

with eval_port_mem (fuel : nat) (width : nat) (regs : string -> nat) (mems : string -> nat -> nat) (pipe_regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection) (port : string) : nat :=
  match fuel with
  | 0 => 0
  | S f =>
      if is_input_port port then regs port else
      match strip_suffix ".read_data" port with
      | Some base =>
          match cell_prim base cells with
          | Some prim =>
              if String.eqb prim "std_mem_d1" then
                match wire_lookup (String.append base ".addr0") wires with
                | Some raddr => mems base (eval_rhs_mem f width regs mems pipe_regs cells wires raddr)
                | None => mems base 0
                end
              else 0
          | None => 0
          end
      | None =>
          let base := strip_out port in
          match cell_prim base cells with
          | Some prim =>
              if String.eqb prim "std_reg" then regs base
              else if String.eqb prim "std_mult_pipe" then pipe_regs (String.append base "._internal_2")
              else if String.eqb prim "std_cat" then
                Nat.modulo (Nat.shiftl (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                                       (cat_sz2 (cell_widths base cells))
                            + eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
                           (Nat.pow 2 width)
              else if String.eqb prim "std_slice" then
                match wire_lookup (String.append base ".in") wires with
                | Some r => Nat.modulo (eval_rhs_mem f width regs mems pipe_regs cells wires r) (Nat.pow 2 (slice_ow (cell_widths base cells)))
                | None => 0
                end
              else if String.eqb prim "std_pad" then
                match wire_lookup (String.append base ".in") wires with
                | Some r => eval_rhs_mem f width regs mems pipe_regs cells wires r
                | None => 0
                end
              else if String.eqb prim "std_signext" then
                match wire_lookup (String.append base ".in") wires with
                | Some r => signext_value (sext_iw (cell_widths base cells)) width (eval_rhs_mem f width regs mems pipe_regs cells wires r)
                | None => 0
                end
              else if String.eqb prim "std_add" then
                Nat.modulo (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left")
                            + eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
                           (Nat.pow 2 width)
              else if String.eqb prim "std_sub" then
                Nat.modulo (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left")
                            + Nat.pow 2 width
                            - eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
                           (Nat.pow 2 width)
              else if String.eqb prim "std_and" then
                Nat.land (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                         (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
              else if String.eqb prim "std_or" then
                Nat.lor (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                        (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
              else if String.eqb prim "std_xor" then
                Nat.lxor (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                         (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
              else if String.eqb prim "std_eq" then
                if Nat.eqb (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                           (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
                then 1 else 0
              else if String.eqb prim "std_lsh" then
                Nat.modulo (Nat.shiftl (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                                       (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right")))
                           (Nat.pow 2 width)
              else if String.eqb prim "std_rsh" then
                Nat.shiftr (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                           (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
              else if String.eqb prim "std_lt" then
                if Nat.ltb (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                           (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
                then 1 else 0
              else if String.eqb prim "std_le" then
                if Nat.leb (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                           (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
                then 1 else 0
              else if String.eqb prim "std_gt" then
                if Nat.ltb (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
                           (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                then 1 else 0
              else if String.eqb prim "std_ge" then
                if Nat.leb (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
                           (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                then 1 else 0
              else if String.eqb prim "std_neq" then
                if Nat.eqb (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                           (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
                then 0 else 1
              else if String.eqb prim "std_slt" then
                if Nat.ltb (Nat.lxor (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left")) (Nat.pow 2 (width - 1)))
                           (Nat.lxor (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right")) (Nat.pow 2 (width - 1)))
                then 1 else 0
              else if String.eqb prim "std_sle" then
                if Nat.leb (Nat.lxor (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left")) (Nat.pow 2 (width - 1)))
                           (Nat.lxor (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right")) (Nat.pow 2 (width - 1)))
                then 1 else 0
              else if String.eqb prim "std_sgt" then
                if Nat.ltb (Nat.lxor (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right")) (Nat.pow 2 (width - 1)))
                           (Nat.lxor (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left")) (Nat.pow 2 (width - 1)))
                then 1 else 0
              else if String.eqb prim "std_sge" then
                if Nat.leb (Nat.lxor (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right")) (Nat.pow 2 (width - 1)))
                           (Nat.lxor (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left")) (Nat.pow 2 (width - 1)))
                then 1 else 0
              else if String.eqb prim "std_srsh" then
                asr_value width
                  (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".left"))
                  (eval_port_mem f width regs mems pipe_regs cells wires (String.append base ".right"))
              else if String.eqb prim "std_not" then
                match wire_lookup (String.append base ".in") wires with
                | Some r => (Nat.pow 2 width - 1) - eval_rhs_mem f width regs mems pipe_regs cells wires r
                | None => (Nat.pow 2 width - 1)
                end
              else if String.eqb prim "std_wire" then
                match wire_lookup (String.append base ".in") wires with
                | Some r => eval_rhs_mem f width regs mems pipe_regs cells wires r
                | None => 0
                end
              else 0
          | None =>
              match wire_lookup port wires with
              | Some r => eval_rhs_mem f width regs mems pipe_regs cells wires r
              | None =>
                  match wire_lookup (String.append base ".in") wires with
                  | Some r => eval_rhs_mem f width regs mems pipe_regs cells wires r
                  | None => 0
                  end
              end
          end
      end
  end.


Fixpoint group_r_in_mem (fuel : nat) (width : nat) (regs : string -> nat) (mems : string -> nat -> nat) (pipe_regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection)
    (groups : list calyx_group) (gname : string) : option (string * nat) :=
  match groups with
  | nil => None
  | cons (calyx_Group n conns) rest =>
      if String.eqb n gname
      then match find_in conns with
           | Some (reg, rhs) => Some (reg, eval_rhs_mem fuel width regs mems pipe_regs cells wires rhs)
           | None => None
           end
      else group_r_in_mem fuel width regs mems pipe_regs cells wires rest gname
  | cons (calyx_CombGroup _ _) rest => group_r_in_mem fuel width regs mems pipe_regs cells wires rest gname
  end.

(* Find the connections of a named group. *)

Fixpoint exec_steps_mem (fuel : nat) (width : nat) (regs : string -> nat) (mems : string -> nat -> nat) (pipe_regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection)
    (groups : list calyx_group) (steps : list calyx_control) : (string -> nat) * (string -> nat) * (string -> nat -> nat) :=
  match fuel with
  | 0 => (regs, pipe_regs, mems)
  | S f =>
      match steps with
      | nil => (regs, pipe_regs, mems)
      | cons s rest =>
          let '(r, p, m) := exec_control_mem f width regs mems pipe_regs cells wires groups s in
          exec_steps_mem f width r m p cells wires groups rest
      end
  end

with exec_control_mem (fuel : nat) (width : nat) (regs : string -> nat) (mems : string -> nat -> nat) (pipe_regs : string -> nat) (cells : list calyx_cell) (wires : list calyx_connection)
    (groups : list calyx_group) (c : calyx_control) : (string -> nat) * (string -> nat) * (string -> nat -> nat) :=
  match fuel with
  | 0 => (regs, pipe_regs, mems)
  | S f =>
      match c with
      | calyx_Seq steps => exec_steps_mem f width regs mems pipe_regs cells wires groups steps
      | calyx_Enable g =>
          match group_r_in_mem f width regs mems pipe_regs cells wires groups g with
          | Some (reg, v) => (reg_update regs reg v, pipe_regs, mems)
          | None =>
              match find_group g groups with
              | Some conns =>
                  match find_mem_write conns with
                  | Some (mem, raddr, rdata) =>
                      let addr := eval_rhs_mem f width regs mems pipe_regs cells wires raddr in
                      let data := eval_rhs_mem f width regs mems pipe_regs cells wires rdata in
                      (regs, pipe_regs, mem_update mems mem addr data)
                  | None =>
                      match find_pipe_in conns with
                      | Some (base, lrhs, rrhs) =>
                          let lv := eval_rhs_mem f width regs mems pipe_regs cells wires lrhs in
                          let rv := eval_rhs_mem f width regs mems pipe_regs cells wires rrhs in
                          (regs, pipe_shift base (Nat.modulo (lv * rv) (Nat.pow 2 width)) pipe_regs, mems)
                      | None => (regs, pipe_regs, mems)
                      end
                  end
              | None => (regs, pipe_regs, mems)
              end
          end
      | calyx_If cond tb fb =>
          if Nat.eqb (eval_rhs_mem f width regs mems pipe_regs cells wires cond) 0
          then exec_control_mem f width regs mems pipe_regs cells wires groups fb
          else exec_control_mem f width regs mems pipe_regs cells wires groups tb
      end
  end.


Definition calyx_next_from (width : nat) (comp : calyx_component) (regs : string -> nat) : string -> nat :=
  match comp with
  | calyx_Component name inputs cells wires groups control _init =>
      fst (exec_control fuel width regs (fun _ => 0) cells wires groups control)
  end.

Definition calyx_next (width : nat) (comp : calyx_component) : string -> nat :=
  calyx_next_from width comp (fun _ => 0).

(* The Calyx-side N-cycle trace, mirroring design_run on the Kalyx side. *)
Fixpoint calyx_run_from (width : nat) (comp : calyx_component) (regs : string -> nat) (n : nat) : string -> nat :=
  match n with
  | 0 => regs
  | S n' => calyx_next_from width comp (calyx_run_from width comp regs n')
  end.

(* Memory-aware Calyx semantics (used by the memory designs). *)
Definition calyx_next_from_mem (width : nat) (comp : calyx_component) (regs : string -> nat) (mems : string -> nat -> nat)
  : (string -> nat) * (string -> nat -> nat) :=
  match comp with
  | calyx_Component name inputs cells wires groups control _init =>
      let '(r, _, m) := exec_control_mem fuel width regs mems (fun _ => 0) cells wires groups control in (r, m)
  end.

Fixpoint calyx_run_from_mem (width : nat) (comp : calyx_component) (regs : string -> nat) (mems : string -> nat -> nat) (n : nat)
  : (string -> nat) * (string -> nat -> nat) :=
  match n with
  | 0 => (regs, mems)
  | S n' => let '(r, m) := calyx_run_from_mem width comp regs mems n' in calyx_next_from_mem width comp r m
  end.


Definition calyx_run (width : nat) (comp : calyx_component) (n : nat) : string -> nat :=
  calyx_run_from width comp (fun _ => 0) n.

Lemma calyx_run_from_add : forall width comp regs n m,
  calyx_run_from width comp regs (n + m) = calyx_run_from width comp (calyx_run_from width comp regs n) m.
Proof.
  intros width comp regs n m. revert width comp regs n. induction m as [| m' IH]; intros width comp regs n.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite Nat.add_succ_r. cbn [calyx_run_from]. f_equal. rewrite IH. reflexivity.
Qed.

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
