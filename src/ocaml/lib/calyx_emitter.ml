(* Calyx pretty-printer (UNVERIFIED). Renders a calyx_component to .futil. *)
open Kalyx_exec

let string_of_rhs = function
  | Calyx_Sig s -> s
  | Calyx_Const (w, v) -> string_of_int w ^ "'d" ^ string_of_int v

let string_of_conn = function
  | Calyx_Conn (lhs, rhs) -> "      " ^ lhs ^ " = " ^ string_of_rhs rhs ^ ";"

let string_of_wire = function
  | Calyx_Conn (lhs, rhs) -> "    " ^ lhs ^ " = " ^ string_of_rhs rhs ^ ";"

let string_of_cell init = function
  | Calyx_Cell (name, prim, width) ->
      if String.equal prim "std_reg" && init name <> 0 then
        "    " ^ name ^ " = std_reg_init(" ^ string_of_int width ^ ", "
        ^ string_of_int (init name) ^ ");"
      else
        "    " ^ name ^ " = " ^ prim ^ "(" ^ string_of_int width ^ ");"
  | Calyx_CellW (name, prim, widths) ->
      "    " ^ name ^ " = " ^ prim ^ "("
      ^ String.concat ", " (List.map string_of_int widths) ^ ");"

let string_of_group = function
  | Calyx_Group (name, conns) ->
      "    group " ^ name ^ " {\n"
      ^ String.concat "\n" (List.map string_of_conn conns)
      ^ "\n    }"
  | Calyx_CombGroup (name, conns) ->
      "    comb group " ^ name ^ " {\n"
      ^ String.concat "\n" (List.map string_of_conn conns)
      ^ "\n    }"

let rec string_of_control = function
  | Calyx_Seq steps ->
      "seq { " ^ String.concat " " (List.map string_of_control steps) ^ " }"
  | Calyx_Enable g -> g ^ ";"
  | Calyx_If (cond, tb, fb) ->
      "if " ^ string_of_rhs cond ^ " { " ^ string_of_control tb ^ " } else { " ^ string_of_control fb ^ " }"

let calyx_cell_prim = function
  | Calyx_Cell (_, prim, _) -> prim
  | Calyx_CellW (_, prim, _) -> prim

(* Signed comparison primitives live in Calyx's binary_operators library. *)
let needs_binary_operators cells0 =
  List.exists
    (fun c ->
      match calyx_cell_prim c with
      | "std_slt" | "std_sle" | "std_sgt" | "std_sge"
      | "std_slsh" | "std_srsh" | "std_signext" -> true
      | _ -> false)
    cells0

let string_of_ports inputs0 =
  "("
  ^ String.concat ", "
      (List.map (fun (n, w) -> n ^ ": " ^ string_of_int w) inputs0)
  ^ ")"

let has_init_cells init cells0 =
  List.exists
    (function
      | Calyx_Cell (name, prim, _) ->
          String.equal prim "std_reg" && init name <> 0
      | _ -> false)
    cells0

let std_reg_init_prim =
  String.concat "\n"
    [ "primitive std_reg_init<\"state_share\"=1>[WIDTH, INIT](";
      "  @write_together(1) @data in: WIDTH,";
      "  @write_together(1) @static(1) @go write_en: 1,";
      "  @clk clk: 1,";
      "  @reset reset: 1";
      ") -> (";
      "  @stable out: WIDTH,";
      "  @done done: 1";
      ") {";
      "  always_ff @(posedge clk) begin";
      "    if (reset) begin";
      "      out <= INIT;";
      "      done <= 0;";
      "    end else if (write_en) begin";
      "      out <= in;";
      "      done <= 1'd1;";
      "    end else begin";
      "      done <= 0;";
      "    end";
      "  end";
      "}" ]

let string_of_component
    (Calyx_Component (name, inputs0, cells0, wires0, groups, control, init)) =
  "import \"primitives/core.futil\";\n"
  ^ (if needs_binary_operators cells0
     then "import \"primitives/binary_operators.futil\";\n"
     else "")
  ^ (if has_init_cells init cells0 then std_reg_init_prim else "")
  ^ "component " ^ name ^ "<\"toplevel\"=1>" ^ string_of_ports inputs0 ^ " -> () {\n"
  ^ "  cells {\n"
  ^ String.concat "\n" (List.map (string_of_cell init) cells0)
  ^ "\n  }\n"
  ^ "  wires {\n"
  ^ String.concat "\n" (List.map string_of_wire wires0)
  ^ (if wires0 = [] || groups = [] then "" else "\n")
  ^ String.concat "\n" (List.map string_of_group groups)
  ^ "\n  }\n"
  ^ "  control {\n"
  ^ "    " ^ string_of_control control ^ "\n"
  ^ "  }\n"
  ^ "}"
