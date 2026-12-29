(* Structural + lowering correctness of the Kalyx translation and registry. *)
let failures = ref 0

let check name cond =
  if cond then Printf.printf "  ok: %s\n" name
  else (Printf.printf "  FAIL: %s\n" name; incr failures)

(* Substring test (OCaml 4.14 has no String.contains). *)
let contains (s : string) (sub : string) : bool =
  let ls = String.length s and lsub = String.length sub in
  let rec go i = i + lsub <= ls && (String.sub s i lsub = sub || go (i + 1)) in
  lsub = 0 || go 0

let () =
  let open Kalyx_exec in
  check "registry has thirty-four designs" (List.length kalyx_registry = 34);
  check "registry names are inputdemo, counter, alu, subdemo, anddemo, ordemo, xordemo, nesteddemo, tworeg, toggle, invert, fromkoika, seqdemo, assigndemo, dsladd, dslseq, dslif, shiftdemo, dsllt, dslcat, dslneq, dslsext, dslscmp, dslpack, dslshl, dsllsr, dslslice_sel, dslslice_islice, dslasr, dslmul, dslgt, dslle, dslge, dslzext"
    (List.map fst kalyx_registry = ["inputdemo"; "counter"; "alu"; "subdemo"; "anddemo"; "ordemo"; "xordemo"; "nesteddemo"; "tworeg"; "toggle"; "invert"; "fromkoika"; "seqdemo"; "assigndemo"; "dsladd"; "dslseq"; "dslif"; "shiftdemo"; "dsllt"; "dslcat"; "dslneq"; "dslsext"; "dslscmp"; "dslpack"; "dslshl"; "dsllsr"; "dslslice_sel"; "dslslice_islice"; "dslasr"; "dslmul"; "dslgt"; "dslle"; "dslge"; "dslzext"]);
  check "registry keys match component names"
    (List.for_all (fun (n, Calyx_Component (cn, _, _, _, _, _, _)) -> String.equal n cn) kalyx_registry);

  (* counter : r := r + 1 *)
  let counter = List.assoc "counter" kalyx_registry in
  let Calyx_Component (name, _, cells, wires, groups, control, _) = counter in
  check "component name = counter" (name = "counter");
  (match cells with
   | [ Calyx_Cell ("r", "std_reg", 32); Calyx_Cell ("add", "std_add", 32) ] ->
       check "cells = r/std_reg/32 + add/std_add/32" true
   | _ -> check "cells = r/std_reg/32 + add/std_add/32" false);
  (match wires, groups, control with
   | [ Calyx_Conn ("add.left", Calyx_Sig "r.out");
       Calyx_Conn ("add.right", Calyx_Const (32, 1)) ],
     [ Calyx_Group ("update", conns) ],
     Calyx_Seq [ Calyx_Enable "update" ] ->
       (match conns with
        | [ Calyx_Conn ("r.in", Calyx_Sig "add.out");
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("update[done]", Calyx_Sig "r.done") ] ->
            check "counter lowered connections correct" true
        | _ -> check "counter lowered connections correct" false)
   | _ -> check "counter lowered connections correct" false);

  (* alu : r := r + 2 *)
  let alu = List.assoc "alu" kalyx_registry in
  let Calyx_Component (alname, _, alcells, alwires, algroups, alcontrol, _) = alu in
  check "alu name" (alname = "alu");
  (match alcells with
   | [ Calyx_Cell ("r", "std_reg", 32); Calyx_Cell ("add", "std_add", 32) ] ->
       check "alu cells correct" true
   | _ -> check "alu cells correct" false);
  (match alwires, algroups, alcontrol with
   | [ Calyx_Conn ("add.left", Calyx_Sig "r.out");
       Calyx_Conn ("add.right", Calyx_Const (32, 2)) ],
     [ Calyx_Group ("update", conns) ],
     Calyx_Seq [ Calyx_Enable "update" ] ->
       (match conns with
        | [ Calyx_Conn ("r.in", Calyx_Sig "add.out");
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("update[done]", Calyx_Sig "r.done") ] ->
            check "alu connections correct" true
        | _ -> check "alu connections correct" false)
   | _ -> check "alu connections correct" false);

  (* subdemo/anddemo/ordemo/xordemo : r := r <op> <cst> — the binop op must
     select the matching Calyx primitive (std_sub/std_and/std_or/std_xor), not
     always std_add. *)
  let check_binop name cell comp cst =
    let d = List.assoc name kalyx_registry in
    let Calyx_Component (n, _, cells, wires, groups, control, _) = d in
    check (name ^ " name") (n = name);
    (match cells with
     | [ Calyx_Cell ("r", "std_reg", 32); Calyx_Cell (cn, ccomp, 32) ] ->
         check (name ^ " cell = " ^ comp) (cn = cell && ccomp = comp)
     | _ -> check (name ^ " cell = " ^ comp) false);
    (match wires, groups, control with
     | [ Calyx_Conn (l, Calyx_Sig "r.out"); Calyx_Conn (r, Calyx_Const (32, c)) ],
       [ Calyx_Group ("update", conns) ],
       Calyx_Seq [ Calyx_Enable "update" ] ->
         (match conns with
          | [ Calyx_Conn ("r.in", Calyx_Sig o);
              Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
              Calyx_Conn ("update[done]", Calyx_Sig "r.done") ] ->
              check (name ^ " connections correct")
                (l = cell ^ ".left" && r = cell ^ ".right" && o = cell ^ ".out" && c = cst)
          | _ -> check (name ^ " connections correct") false)
     | _ -> check (name ^ " connections correct") false)
  in
  check_binop "subdemo" "sub" "std_sub" 2;
  check_binop "anddemo" "and0" "std_and" 1;
  check_binop "ordemo" "or0" "std_or" 1;
  check_binop "xordemo" "xor0" "std_xor" 1;

  (* nesteddemo : r := (r + 1) + 2 — nested binops get distinct cells (add, addx) *)
  let nesteddemo = List.assoc "nesteddemo" kalyx_registry in
  let Calyx_Component (nname, _, ncells, nwires, ngroups, ncontrol, _) = nesteddemo in
  check "nesteddemo name" (nname = "nesteddemo");
  (match ncells with
   | [ Calyx_Cell ("r", "std_reg", 32); Calyx_Cell ("addx", "std_add", 32); Calyx_Cell ("add", "std_add", 32) ] ->
       check "nesteddemo has two unique add cells" true
   | _ -> check "nesteddemo has two unique add cells" false);
  (match nwires, ngroups, ncontrol with
   | [ Calyx_Conn ("addx.left", Calyx_Sig "r.out");
       Calyx_Conn ("addx.right", Calyx_Const (32, 1));
       Calyx_Conn ("add.left", Calyx_Sig "addx.out");
       Calyx_Conn ("add.right", Calyx_Const (32, 2)) ],
     [ Calyx_Group ("update", conns) ],
     Calyx_Seq [ Calyx_Enable "update" ] ->
       (match conns with
        | [ Calyx_Conn ("r.in", Calyx_Sig "add.out");
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("update[done]", Calyx_Sig "r.done") ] ->
            check "nesteddemo nested connections correct" true
        | _ -> check "nesteddemo nested connections correct" false)
   | _ -> check "nesteddemo nested connections correct" false);

  (* tworeg : ra := rb + 1; rb := ra + 2 (two registers, two binops) *)
  let tworeg = List.assoc "tworeg" kalyx_registry in
  let Calyx_Component (trname, _, trcells, trwires, trgroups, trcontrol, _) = tworeg in
  check "tworeg name" (trname = "tworeg");
  (match trcells with
   | [ Calyx_Cell ("ra", "std_reg", 32); Calyx_Cell ("rb", "std_reg", 32);
       Calyx_Cell ("add", "std_add", 32); Calyx_Cell ("addx", "std_add", 32) ] ->
       check "tworeg has two register + two unique add cells" true
   | _ -> check "tworeg has two register + two unique add cells" false);
  (match trwires, trgroups, trcontrol with
   | [ Calyx_Conn ("addx.left", Calyx_Sig "rb.out");
       Calyx_Conn ("addx.right", Calyx_Const (32, 2));
       Calyx_Conn ("add.left", Calyx_Sig "rb.out");
       Calyx_Conn ("add.right", Calyx_Const (32, 1)) ],
     [ Calyx_Group ("updatea", ca); Calyx_Group ("updateb", cb) ],
     Calyx_Seq [ Calyx_Enable "updatea"; Calyx_Enable "updateb" ] ->
       check "tworeg two-write schedule correct"
         (ca = [ Calyx_Conn ("ra.in", Calyx_Sig "add.out");
                 Calyx_Conn ("ra.write_en", Calyx_Const (1, 1));
                 Calyx_Conn ("updatea[done]", Calyx_Sig "ra.done") ]
          && cb = [ Calyx_Conn ("rb.in", Calyx_Sig "addx.out");
                    Calyx_Conn ("rb.write_en", Calyx_Const (1, 1));
                    Calyx_Conn ("updateb[done]", Calyx_Sig "rb.done") ])
   | _ -> check "tworeg two-write schedule correct" false);

  (* toggle : if r then r := 0 else r := 1 *)
  let toggle = List.assoc "toggle" kalyx_registry in
  let Calyx_Component (tname, _, tcells, _twires, tgroups, tcontrol, _) = toggle in
  check "toggle name" (tname = "toggle");
  check "toggle has 1 cell" (List.length tcells = 1);
  (match tgroups, tcontrol with
   | [ Calyx_Group ("updatet", tconns); Calyx_Group ("updatef", fconns) ],
     Calyx_If (Calyx_Sig "r.out",
               Calyx_Seq [ Calyx_Enable "updatet" ],
               Calyx_Seq [ Calyx_Enable "updatef" ]) ->
       (match tconns, fconns with
        | [ Calyx_Conn ("r.in", Calyx_Const (32, 0));
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("updatet[done]", Calyx_Sig "r.done") ],
          [ Calyx_Conn ("r.in", Calyx_Const (32, 1));
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("updatef[done]", Calyx_Sig "r.done") ] ->
            check "toggle branches correct" true
        | _ -> check "toggle branches correct" false)
   | _ -> check "toggle branches correct" false);

  (* invert : r := ~r *)
  let invert = List.assoc "invert" kalyx_registry in
  let Calyx_Component (iname, _, icells, iwires, igroups, _icontrol, _) = invert in
  check "invert name" (iname = "invert");
  check "invert has 2 cells (r + inv)" (List.length icells = 2);
  (match iwires, igroups with
   | [ Calyx_Conn ("inv.in", Calyx_Sig "r.out") ],
     [ Calyx_Group ("update", conns) ] ->
       (match conns with
        | [ Calyx_Conn ("r.in", Calyx_Sig "inv.out");
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("update[done]", Calyx_Sig "r.done") ] ->
            check "invert connections correct" true
        | _ -> check "invert connections correct" false)
   | _ -> check "invert connections correct" false);

  (* fromkoika : r := 42 (via the real Koika frontend DSL) *)
  let fromkoika = List.assoc "fromkoika" kalyx_registry in
  let Calyx_Component (fname, _, fcells, _fwires, fgroups, _fcontrol, _) = fromkoika in
  check "fromkoika name" (fname = "fromkoika");
  check "fromkoika has 1 cell (r only)" (List.length fcells = 1);
  (match fgroups with
   | [ Calyx_Group ("update", conns) ] ->
       (match conns with
        | [ Calyx_Conn ("r.in", Calyx_Const (32, 42));
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("update[done]", Calyx_Sig "r.done") ] ->
            check "fromkoika lowered from Koika DSL" true
        | _ -> check "fromkoika lowered from Koika DSL" false)
   | _ -> check "fromkoika group = update" false);

  (* seqdemo : r := 1; r := 2  (flattened seq) *)
  let seqdemo = List.assoc "seqdemo" kalyx_registry in
  let Calyx_Component (sname, _, _scells, _swires, sgroups, scontrol, _) = seqdemo in
  check "seqdemo name" (sname = "seqdemo");
  (match sgroups, scontrol with
   | [ Calyx_Group ("updatea", aconns); Calyx_Group ("updateb", bconns) ],
     Calyx_Seq [ Calyx_Enable "updatea"; Calyx_Enable "updateb" ] ->
       (match aconns, bconns with
        | [ Calyx_Conn ("r.in", Calyx_Const (32, 1));
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("updatea[done]", Calyx_Sig "r.done") ],
          [ Calyx_Conn ("r.in", Calyx_Const (32, 2));
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("updateb[done]", Calyx_Sig "r.done") ] ->
            check "seqdemo flattened control correct" true
        | _ -> check "seqdemo flattened control correct" false)
   | _ -> check "seqdemo flattened control correct" false);

  (* assigndemo : tmp := 7; r := tmp  (KAssign contributes no control step) *)
  let assigndemo = List.assoc "assigndemo" kalyx_registry in
  let Calyx_Component (aname, _, _acells, awires, agroups, acontrol, _) = assigndemo in
  check "assigndemo name" (aname = "assigndemo");
  (match awires, agroups, acontrol with
   | [ Calyx_Conn ("tmp.in", Calyx_Const (32, 7)) ],
     [ Calyx_Group ("updateb", bconns) ],
     Calyx_Seq [ Calyx_Enable "updateb" ] ->
       (match bconns with
        | [ Calyx_Conn ("r.in", Calyx_Sig "tmp.out");
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("updateb[done]", Calyx_Sig "r.done") ] ->
            check "assigndemo assign tmp then write" true
        | _ -> check "assigndemo assign tmp then write" false)
   | _ -> check "assigndemo assign tmp then write" false);

  (* dsladd/dslseq/dslif: defined in the real Kōika frontend DSL
     ({{ ... }}), desugared and lowered end-to-end. *)
  let dsladd = List.assoc "dsladd" kalyx_registry in
  let Calyx_Component (daname, _, dacells, dawires, dagroups, dacontrol, _) = dsladd in
  check "dsladd name" (daname = "dsladd");
  (match dacells with
   | [ Calyx_Cell ("r", "std_reg", 32); Calyx_Cell ("add", "std_add", 32) ] ->
       check "dsladd cells (r + add)" true
   | _ -> check "dsladd cells (r + add)" false);
  (match dawires, dagroups, dacontrol with
   | [ Calyx_Conn ("add.left", Calyx_Sig "r.out"); Calyx_Conn ("add.right", Calyx_Const (32, 7)) ],
     [ Calyx_Group ("update", conns) ],
     Calyx_Seq [ Calyx_Enable "update" ] ->
       (match conns with
        | [ Calyx_Conn ("r.in", Calyx_Sig "add.out");
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("update[done]", Calyx_Sig "r.done") ] ->
            check "dsladd connections correct" true
        | _ -> check "dsladd connections correct" false)
   | _ -> check "dsladd connections correct" false);

  let dslseq = List.assoc "dslseq" kalyx_registry in
  let Calyx_Component (dsname, _, _dscells, _dswires, dsgroups, dscontrol, _) = dslseq in
  check "dslseq name" (dsname = "dslseq");
  (match dsgroups, dscontrol with
   | [ Calyx_Group ("updatea", ca); Calyx_Group ("updateb", cb) ],
     Calyx_Seq [ Calyx_Enable "updatea"; Calyx_Enable "updateb" ] ->
       check "dslseq two-write schedule correct"
         (ca = [ Calyx_Conn ("r.in", Calyx_Const (32, 1));
                 Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
                 Calyx_Conn ("updatea[done]", Calyx_Sig "r.done") ]
          && cb = [ Calyx_Conn ("r.in", Calyx_Const (32, 2));
                    Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
                    Calyx_Conn ("updateb[done]", Calyx_Sig "r.done") ])
   | _ -> check "dslseq two-write schedule correct" false);

  (* dslcat : r := ra ++ rb — concat lowers DIRECTLY to a std_cat cell. *)
  let dslcat = List.assoc "dslcat" kalyx_registry in
  let Calyx_Component (dcname, _, dccells, dcwires, dcgroups, dccontrol, _) = dslcat in
  check "dslcat name" (dcname = "dslcat");
  (match dccells with
   | [ Calyx_Cell ("r", "std_reg", 32); Calyx_Cell ("ra", "std_reg", 32);
       Calyx_Cell ("rb", "std_reg", 32); Calyx_CellW ("cat", "std_cat", [16; 16; 32]);
       Calyx_CellW ("catx", "std_slice", [32; 16]); Calyx_CellW ("catxx", "std_slice", [32; 16]) ] ->
       check "dslcat cells: r, ra, rb regs + std_cat(16,16,32) + slices" true
   | _ -> check "dslcat cells: r, ra, rb regs + std_cat(16,16,32) + slices" false);
  (match dcwires, dcgroups, dccontrol with
   | [ Calyx_Conn ("catx.in", Calyx_Sig "ra.out"); Calyx_Conn ("catxx.in", Calyx_Sig "rb.out");
       Calyx_Conn ("cat.left", Calyx_Sig "catx.out"); Calyx_Conn ("cat.right", Calyx_Sig "catxx.out") ],
     [ Calyx_Group ("update", conns) ],
     Calyx_Seq [ Calyx_Enable "update" ] ->
       (match conns with
        | [ Calyx_Conn ("r.in", Calyx_Sig "cat.out");
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("update[done]", Calyx_Sig "r.done") ] ->
            check "dslcat connections correct" true
        | _ -> check "dslcat connections correct" false)
   | _ -> check "dslcat connections correct" false);

  (* dslzext : r := zeroExtend(ra) — ZExtL lowers DIRECTLY to a std_pad cell. *)
  let dslzext = List.assoc "dslzext" kalyx_registry in
  let Calyx_Component (dzname, _, dzcells, dzwires, dzgroups, dzcontrol, _) = dslzext in
  check "dslzext name" (dzname = "dslzext");
  (match dzcells with
   | [ Calyx_Cell ("r", "std_reg", 32); Calyx_Cell ("ra", "std_reg", 32);
       Calyx_CellW ("cat", "std_pad", [32; 32]) ] ->
       check "dslzext cells: r, ra regs + std_pad(32,32)" true
   | _ -> check "dslzext cells: r, ra regs + std_pad(32,32)" false);
  (match dzwires, dzgroups, dzcontrol with
   | [ Calyx_Conn ("cat.in", Calyx_Sig "ra.out") ],
     [ Calyx_Group ("update", conns) ],
     Calyx_Seq [ Calyx_Enable "update" ] ->
       (match conns with
        | [ Calyx_Conn ("r.in", Calyx_Sig "cat.out");
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("update[done]", Calyx_Sig "r.done") ] ->
            check "dslzext connections correct" true
        | _ -> check "dslzext connections correct" false)
   | _ -> check "dslzext connections correct" false);

  (* dslscmp : signed <s comparison lowers DIRECTLY to a std_slt cell. *)
  let dslscmp = List.assoc "dslscmp" kalyx_registry in
  let Calyx_Component (dsname, _, dscells, _, dsgroups, _, _) = dslscmp in
  check "dslscmp name" (dsname = "dslscmp");
  check "dslscmp cells: r/ra/rb regs + std_slt(32)"
    (List.mem (Calyx_Cell ("r", "std_reg", 32)) dscells
     && List.mem (Calyx_Cell ("ra", "std_reg", 32)) dscells
     && List.mem (Calyx_Cell ("rb", "std_reg", 32)) dscells
     && List.mem (Calyx_Cell ("slt", "std_slt", 32)) dscells
     && List.length dscells = 4);
  check "dslscmp has the two branch groups" (List.length dsgroups = 2);

  (* dslasr : >>> lowers DIRECTLY to a std_srsh cell. *)
  let dslasr = List.assoc "dslasr" kalyx_registry in
  let Calyx_Component (darname, _, darcells, _, dargroups, _, _) = dslasr in
  check "dslasr name" (darname = "dslasr");
  check "dslasr cells: r/ra/rb regs + std_srsh(32)"
    (List.mem (Calyx_Cell ("r", "std_reg", 32)) darcells
     && List.mem (Calyx_Cell ("ra", "std_reg", 32)) darcells
     && List.mem (Calyx_Cell ("rb", "std_reg", 32)) darcells
     && List.mem (Calyx_Cell ("asr", "std_srsh", 32)) darcells
     && List.length darcells = 4);
  check "dslasr has one update group" (List.length dargroups = 1);

  (* dslsext : sext lowers DIRECTLY to a std_signext cell. *)
  let dslsext = List.assoc "dslsext" kalyx_registry in
  let Calyx_Component (dsename, _, dsecells, _, dsegroups, _, _) = dslsext in
  check "dslsext name" (dsename = "dslsext");
  check "dslsext cells: r reg + std_signext(32,32)"
    (List.mem (Calyx_Cell ("r", "std_reg", 32)) dsecells
     && List.mem (Calyx_CellW ("cat", "std_signext", [32; 32])) dsecells
     && List.length dsecells = 2);
  check "dslsext has one update group" (List.length dsegroups = 1);

  let dslif = List.assoc "dslif" kalyx_registry in
  let Calyx_Component (diname, _, dicells, diwires, digroups, dicontrol, _) = dslif in
  check "dslif name" (diname = "dslif");
  check "dslif has r + eq cells"
    (List.mem (Calyx_Cell ("r", "std_reg", 32)) dicells
     && List.mem (Calyx_Cell ("eq", "std_eq", 32)) dicells
     && List.length dicells = 2);
  (match diwires, digroups, dicontrol with
   | [ Calyx_Conn ("eq.left", Calyx_Sig "r.out"); Calyx_Conn ("eq.right", Calyx_Const (32, 0)) ],
     [ Calyx_Group ("updatet", tconns); Calyx_Group ("updatef", fconns) ],
     Calyx_If (Calyx_Sig "eq.out",
               Calyx_Seq [ Calyx_Enable "updatet" ],
               Calyx_Seq [ Calyx_Enable "updatef" ]) ->
       (match tconns, fconns with
        | [ Calyx_Conn ("r.in", Calyx_Const (32, 1)); _; _ ],
          [ Calyx_Conn ("r.in", Calyx_Const (32, 2)); _; _ ] ->
            check "dslif if-with-eq-cond correct" true
        | _ -> check "dslif if-with-eq-cond correct" false)
   | _ -> check "dslif if-with-eq-cond correct" false);

  (* GAP 3: an unsupported construct must be marked loudly (a
     "__UNSUPPORTED__*" cell), not silently defaulted to KConst 0 / KSkip. *)
  let bad = { k_inputs = []; k_name = "bad"; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0); k_body = KUnsupported "Bind" } in
  let Calyx_Component (_, _, bcells, bwires, bgroups, bcontrol, _) = kalyx_compile bad in
  check "unsupported construct marked loudly"
    (List.mem (Calyx_Cell ("__UNSUPPORTED__Bind", "std_wire", 0)) bcells);
  check "unsupported action emits no wires/groups/control"
    (bwires = [] && bgroups = [] && bcontrol = Calyx_Seq []);

  (* GAP 5: structural coverage for constructs the 13 registered designs do
     not exercise: KBinop "eq", KIf with a binop condition, KAssign with a
     binop rhs, KVar reads, KSkip, KUnsupportedE, and three-level nesting. *)

  (* eqdemo : r := (r == 42) — "eq" maps to the "eq"/std_eq cell *)
  let eqdemo = { k_inputs = []; k_name = "eqdemo"; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0);
                 k_body = KWrite ("r", KBinop ("eq", KRead "r", KConst 42)) } in
  let Calyx_Component (_, _, ecells, ewires, egroups, _, _) = kalyx_compile eqdemo in
  check "eqdemo has r/std_reg + eq/std_eq cells"
    (List.mem (Calyx_Cell ("r", "std_reg", 32)) ecells
     && List.mem (Calyx_Cell ("eq", "std_eq", 32)) ecells
     && List.length ecells = 2);
  (match ewires, egroups with
   | [ Calyx_Conn ("eq.left", Calyx_Sig "r.out"); Calyx_Conn ("eq.right", Calyx_Const (32, 42)) ],
     [ Calyx_Group ("update", conns) ] ->
       (match conns with
        | [ Calyx_Conn ("r.in", Calyx_Sig "eq.out");
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("update[done]", Calyx_Sig "r.done") ] ->
            check "eqdemo wires/group correct" true
        | _ -> check "eqdemo wires/group correct" false)
   | _ -> check "eqdemo wires/group correct" false);

  (* ifconddemo : if (r == 0) then r := 1 else r := 2 *)
  let ifconddemo = { k_inputs = []; k_name = "ifconddemo"; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0);
                     k_body = KIf (KBinop ("eq", KRead "r", KConst 0),
                                   KWrite ("r", KConst 1), KWrite ("r", KConst 2)) } in
  let Calyx_Component (_, _, fccells, fcwires, fcgroups, fccontrol, _) = kalyx_compile ifconddemo in
  check "ifconddemo has r + eq cells"
    (List.mem (Calyx_Cell ("r", "std_reg", 32)) fccells
     && List.mem (Calyx_Cell ("eq", "std_eq", 32)) fccells
     && List.length fccells = 2);
  (match fcwires, fcgroups, fccontrol with
   | [ Calyx_Conn ("eq.left", Calyx_Sig "r.out"); Calyx_Conn ("eq.right", Calyx_Const (32, 0)) ],
     [ Calyx_Group ("updatet", ftconns); Calyx_Group ("updatef", ffconns) ],
     Calyx_If (Calyx_Sig "eq.out",
               Calyx_Seq [ Calyx_Enable "updatet" ],
               Calyx_Seq [ Calyx_Enable "updatef" ]) ->
       (match ftconns, ffconns with
        | [ Calyx_Conn ("r.in", Calyx_Const (32, 1)); _; _ ],
          [ Calyx_Conn ("r.in", Calyx_Const (32, 2)); _; _ ] ->
            check "ifconddemo if-with-binop-cond correct" true
        | _ -> check "ifconddemo if-with-binop-cond correct" false)
   | _ -> check "ifconddemo if-with-binop-cond correct" false);

  (* assignadd : tmp := 1 + 2; r := tmp *)
  let assignadd = { k_inputs = []; k_name = "assignadd"; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0);
                    k_body = KSeq (KAssign ("tmp", KBinop ("add", KConst 1, KConst 2)),
                                   KWrite ("r", KVar "tmp")) } in
  let Calyx_Component (_, _, aacells, aawires, aagroups, aacontrol, _) = kalyx_compile assignadd in
  check "assignadd cells (r + add + tmp std_wire)"
    (List.mem (Calyx_Cell ("r", "std_reg", 32)) aacells
     && List.mem (Calyx_Cell ("add", "std_add", 32)) aacells
     && List.mem (Calyx_Cell ("tmp", "std_wire", 32)) aacells
     && List.length aacells = 3);
  (match aawires, aagroups, aacontrol with
   | [ Calyx_Conn ("add.left", Calyx_Const (32, 1));
       Calyx_Conn ("add.right", Calyx_Const (32, 2));
       Calyx_Conn ("tmp.in", Calyx_Sig "add.out") ],
     [ Calyx_Group ("updateb", aabconns) ],
     Calyx_Seq [ Calyx_Enable "updateb" ] ->
       (match aabconns with
        | [ Calyx_Conn ("r.in", Calyx_Sig "tmp.out");
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("updateb[done]", Calyx_Sig "r.done") ] ->
            check "assignadd assign-then-write correct" true
        | _ -> check "assignadd assign-then-write correct" false)
   | _ -> check "assignadd assign-then-write correct" false);

  (* varwrite : r := tmp — KVar lowers to a std_wire cell + tmp.out read *)
  let varwrite = { k_inputs = []; k_name = "varwrite"; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0);
                   k_body = KWrite ("r", KVar "tmp") } in
  let Calyx_Component (_, _, vcells, _, vgroups, vcontrol, _) = kalyx_compile varwrite in
  check "varwrite cells (r + tmp std_wire)"
    (List.mem (Calyx_Cell ("r", "std_reg", 32)) vcells
     && List.mem (Calyx_Cell ("tmp", "std_wire", 32)) vcells
     && List.length vcells = 2);
  (match vgroups, vcontrol with
   | [ Calyx_Group ("update", vconns) ], Calyx_Seq [ Calyx_Enable "update" ] ->
       (match vconns with
        | [ Calyx_Conn ("r.in", Calyx_Sig "tmp.out");
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("update[done]", Calyx_Sig "r.done") ] ->
            check "varwrite group correct" true
        | _ -> check "varwrite group correct" false)
   | _ -> check "varwrite group correct" false);

  (* skipdemo : empty body — lowers to an empty component shell *)
  let skipdemo = { k_inputs = []; k_name = "skipdemo"; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0);
                   k_body = KSkip } in
  let Calyx_Component (_, _, skcells, skwires, skgroups, skcontrol, _) = kalyx_compile skipdemo in
  check "skipdemo lowers to an empty body"
    (match skcells, skwires, skgroups, skcontrol with
     | [ Calyx_Cell ("r", "std_reg", 32) ], [], [], Calyx_Seq [] -> true
     | _ -> false);

  (* deepnest : r := ((r + 1) + 2) + 3 — three distinct add cells *)
  let deepnest = { k_inputs = []; k_name = "deepnest"; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0);
                   k_body = KWrite ("r", KBinop ("add", KBinop ("add", KBinop ("add", KRead "r", KConst 1), KConst 2), KConst 3)) } in
  let Calyx_Component (_, _, dcells, dwires, _, _, _) = kalyx_compile deepnest in
  check "deepnest has three unique add cells"
    (List.mem (Calyx_Cell ("add", "std_add", 32)) dcells
     && List.mem (Calyx_Cell ("addx", "std_add", 32)) dcells
     && List.mem (Calyx_Cell ("addxx", "std_add", 32)) dcells
     && List.length dcells = 4);
  (match dwires with
   | [ Calyx_Conn ("addxx.left", Calyx_Sig "r.out"); Calyx_Conn ("addxx.right", Calyx_Const (32, 1));
       Calyx_Conn ("addx.left", Calyx_Sig "addxx.out"); Calyx_Conn ("addx.right", Calyx_Const (32, 2));
       Calyx_Conn ("add.left", Calyx_Sig "addx.out"); Calyx_Conn ("add.right", Calyx_Const (32, 3)) ] ->
       check "deepnest wire chain correct" true
   | _ -> check "deepnest wire chain correct" false);

  (* Totality fallback: an unknown binop name lowers to an add cell.  The Coq
     theorem's binop_supported premise excludes it from semantic equivalence
     (source semantics evaluates unknown ops to 0, the emitted cell adds), so
     this is structural-only. *)
  let unknownbinop = { k_inputs = []; k_name = "unknownbinop"; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0);
                       k_body = KWrite ("r", KBinop ("foo", KRead "r", KConst 1)) } in
  let Calyx_Component (_, _, ucells, uwires, _, _, _) = kalyx_compile unknownbinop in
  check "unknown binop falls back to add/std_add"
    (List.mem (Calyx_Cell ("add", "std_add", 32)) ucells && List.length ucells = 2);
  (match uwires with
   | [ Calyx_Conn ("add.left", Calyx_Sig "r.out"); Calyx_Conn ("add.right", Calyx_Const (32, 1)) ] ->
       check "unknown binop wires correct" true
   | _ -> check "unknown binop wires correct" false);

  (* Logical shifts: lsl/lsr lower to std_lsh/std_rsh (not the add fallback). *)
  let shiftl = { k_inputs = []; k_name = "shiftl"; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0);
                 k_body = KWrite ("r", KBinop ("lsl", KRead "r", KConst 1)) } in
  let Calyx_Component (_, _, shlcells, shlwires, _, _, _) = kalyx_compile shiftl in
  check "lsl lowers to lsh/std_lsh"
    (List.mem (Calyx_Cell ("lsh", "std_lsh", 32)) shlcells && List.length shlcells = 2);
  (match shlwires with
   | [ Calyx_Conn ("lsh.left", Calyx_Sig "r.out"); Calyx_Conn ("lsh.right", Calyx_Const (32, 1)) ] ->
       check "lsl wires correct" true
   | _ -> check "lsl wires correct" false);

  let shiftr = { k_inputs = []; k_name = "shiftr"; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0);
                 k_body = KWrite ("r", KBinop ("lsr", KRead "r", KConst 1)) } in
  let Calyx_Component (_, _, shrcells, shrwires, _, _, _) = kalyx_compile shiftr in
  check "lsr lowers to rsh/std_rsh"
    (List.mem (Calyx_Cell ("rsh", "std_rsh", 32)) shrcells && List.length shrcells = 2);
  (match shrwires with
   | [ Calyx_Conn ("rsh.left", Calyx_Sig "r.out"); Calyx_Conn ("rsh.right", Calyx_Const (32, 1)) ] ->
       check "lsr wires correct" true
   | _ -> check "lsr wires correct" false);

  (* Comparisons: lt/le/gt/ge lower to std_lt/std_le/std_gt/std_ge (1-bit out). *)
  let check_cmp name cell comp =
    let d = { k_inputs = []; k_name = name; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0);
              k_body = KWrite ("r", KBinop (name, KRead "r", KConst 1)) } in
    let Calyx_Component (_, _, ccells, cwires, _, _, _) = kalyx_compile d in
    check (name ^ " lowers to " ^ cell ^ "/" ^ comp)
      (List.mem (Calyx_Cell (cell, comp, 32)) ccells && List.length ccells = 2);
    (match cwires with
     | [ Calyx_Conn (l, Calyx_Sig "r.out"); Calyx_Conn (r, Calyx_Const (32, 1)) ] ->
         check (name ^ " wires correct") (l = cell ^ ".left" && r = cell ^ ".right")
     | _ -> check (name ^ " wires correct") false) in
  check_cmp "lt" "lt" "std_lt";
  check_cmp "le" "le" "std_le";
  check_cmp "gt" "gt" "std_gt";
  check_cmp "ge" "ge" "std_ge";
  check_cmp "neq" "neq" "std_neq";

  (* unsup_expr : r := <unsupported> — marker cell + loud zero-width constant *)
  let unsup_expr = { k_inputs = []; k_name = "unsup_expr"; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0);
                     k_body = KWrite ("r", KUnsupportedE "ExternalCall") } in
  let Calyx_Component (_, _, uecells, _, uegroups, _, _) = kalyx_compile unsup_expr in
  check "unsupported expression marked loudly"
    (List.mem (Calyx_Cell ("__UNSUPPORTED__ExternalCall", "std_wire", 0)) uecells);
  (match uegroups with
   | [ Calyx_Group ("update", ueconns) ] ->
       (match ueconns with
        | [ Calyx_Conn ("r.in", Calyx_Const (0, 0));
            Calyx_Conn ("r.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("update[done]", Calyx_Sig "r.done") ] ->
            check "unsupported expression lowers to r := 0'd0" true
        | _ -> check "unsupported expression lowers to r := 0'd0" false)
   | _ -> check "unsupported expression lowers to r := 0'd0" false);

  (* Width-parametric behavior: every registered design and fixture so far is
     32-bit; these exercise 1-bit and 8-bit arithmetic and wrap-around. *)
  let width1toggle = { k_inputs = []; k_name = "width1toggle"; k_width = 1; k_regs = ["r"]; k_init = (fun _ -> 0);
                       k_body = KIf (KRead "r", KWrite ("r", KConst 0), KWrite ("r", KConst 1)) } in
  let width8counter = { k_inputs = []; k_name = "width8counter"; k_width = 8; k_regs = ["r"]; k_init = (fun _ -> 0);
                        k_body = KWrite ("r", KBinop ("add", KRead "r", KConst 1)) } in

  (* regcopy: direct register-to-register copy (KRead as the whole rhs). *)
  let regcopy = { k_inputs = []; k_name = "regcopy"; k_width = 32; k_regs = ["ra"; "rb"]; k_init = (fun _ -> 0);
                  k_body = KWrite ("ra", KRead "rb") } in
  let Calyx_Component (_, _, rgcells, rgwires, rggroups, rgcontrol, _) = kalyx_compile regcopy in
  check "regcopy cells (two std_reg, no operator cells)"
    (List.mem (Calyx_Cell ("ra", "std_reg", 32)) rgcells
     && List.mem (Calyx_Cell ("rb", "std_reg", 32)) rgcells
     && List.length rgcells = 2);
  (match rgwires, rggroups, rgcontrol with
   | [], [ Calyx_Group ("update", rgconns) ], Calyx_Seq [ Calyx_Enable "update" ] ->
       (match rgconns with
        | [ Calyx_Conn ("ra.in", Calyx_Sig "rb.out");
            Calyx_Conn ("ra.write_en", Calyx_Const (1, 1));
            Calyx_Conn ("update[done]", Calyx_Sig "ra.done") ] ->
            check "regcopy group correct" true
        | _ -> check "regcopy group correct" false)
   | _ -> check "regcopy group correct" false);

  (* unopbinop: not over add — the unop takes counter 0, so the nested binop
     gets the "x" suffix (addx), interleaving inv/add cells correctly. *)
  let unopbinop = { k_inputs = []; k_name = "unopbinop"; k_width = 32; k_regs = ["r"]; k_init = (fun _ -> 0);
                    k_body = KWrite ("r", KUnop ("not", KBinop ("add", KRead "r", KConst 1))) } in
  let Calyx_Component (_, _, ubcells, ubwires, _, _, _) = kalyx_compile unopbinop in
  check "unopbinop cells (inv + addx)"
    (List.mem (Calyx_Cell ("inv", "std_not", 32)) ubcells
     && List.mem (Calyx_Cell ("addx", "std_add", 32)) ubcells
     && List.length ubcells = 3);
  (match ubwires with
   | [ Calyx_Conn ("addx.left", Calyx_Sig "r.out"); Calyx_Conn ("addx.right", Calyx_Const (32, 1));
       Calyx_Conn ("inv.in", Calyx_Sig "addx.out") ] ->
       check "unopbinop wires correct" true
   | _ -> check "unopbinop wires correct" false);

  (* GAP 4: behavioral cross-check — the emitted Calyx step must equal the
     source action step for every design at every probe state.  Each register
     is probed independently and, for multi-register designs, in combination
     (values include 32-bit boundary cases). *)
  let probe_vals = [0; 1; 5; 42; 2147483648; 4294967295] in
  let all_states (regs : string list) : (string -> int) list =
    let rec go = function
      | [] -> [ (fun _ -> 0) ]
      | r :: rest ->
          let tails = go rest in
          List.concat_map
            (fun v -> List.map (fun st s -> if String.equal s r then v else st s) tails)
            probe_vals
    in
    go regs
  in
  List.iter (fun d ->
    let states = all_states d.k_regs in
    check (d.k_name ^ " behavioral equivalence (" ^ string_of_int (List.length states) ^ " states)")
      (List.for_all (fun st -> semantic_check d st) states))
    design_list;
  let extra_designs = [eqdemo; ifconddemo; assignadd; varwrite; skipdemo; deepnest; unsup_expr; bad;
                       width1toggle; width8counter; regcopy; unopbinop] in
  List.iter (fun d ->
    let states = all_states d.k_regs in
    check (d.k_name ^ " behavioral equivalence (" ^ string_of_int (List.length states) ^ " states)")
      (List.for_all (fun st -> semantic_check d st) states))
    extra_designs;

  (* 8-bit wrap-around boundary: the generic probe list has no 255, so probe
     the counter at 0/1/254/255 explicitly (255 + 1 wraps to 0). *)
  check "width8counter wraps at 255 (8-bit arithmetic)"
    (List.for_all (fun st -> semantic_check width8counter st)
       (List.map (fun v s -> if String.equal s "r" then v else 0) [0; 1; 254; 255]));

  (* GAP 6: randomized cross-check.  A deterministic generator (LCG, fixed
     seed, so failures are reproducible) builds 40 random designs over widths
     1/8/16/32.  The generator stays inside the theorem's premises: supported
     operators only, each register written at most once, KRead restricted to
     registers not yet written by an earlier sibling, fresh (SSA) variables
     for every KAssign, and no KVar reads.  `semantic_check` must hold at
     every state of every register. *)
  let rand_state = ref 12345 in
  let rand max =
    rand_state := (!rand_state * 1103515245 + 12345) land 0x3fffffff;
    !rand_state mod max
  in
  let var_counter = ref 0 in
  let fresh_var () = incr var_counter; "t" ^ string_of_int !var_counter in
  let rec gen_expr depth width regs =
    if depth <= 0 then
      (if regs = [] || rand 2 = 0 then KConst (rand (1 lsl width))
       else KRead (List.nth regs (rand (List.length regs))))
    else
      match rand 4 with
      | 0 -> KConst (rand (1 lsl width))
      | 1 -> if regs = [] then KConst (rand (1 lsl width))
             else KRead (List.nth regs (rand (List.length regs)))
      | 2 -> KBinop (List.nth ["add"; "sub"; "and"; "or"; "xor"; "eq"] (rand 6),
                     gen_expr (depth - 1) width regs,
                     gen_expr (depth - 1) width regs)
      | _ -> KUnop ("not", gen_expr (depth - 1) width regs)
  in
  let rec gen_action depth written width regs =
    if depth <= 0 then (KSkip, written)
    else
      let readable = List.filter (fun r -> not (List.mem r written)) regs in
      let kind = if readable = [] then 1 else rand 4 in
      match kind with
      | 0 (* KWrite *) ->
          let reg = List.nth readable (rand (List.length readable)) in
          (KWrite (reg, gen_expr (depth - 1) width readable), reg :: written)
      | 1 (* KAssign *) ->
          (KAssign (fresh_var (), gen_expr (depth - 1) width readable), written)
      | 2 (* KSeq *) ->
          let a1, w1 = gen_action (depth - 1) written width regs in
          let a2, w2 = gen_action (depth - 1) w1 width regs in
          (KSeq (a1, a2), w2)
      | _ (* KIf *) ->
          let cond = gen_expr (depth - 1) width readable in
          let tb, wt = gen_action (depth - 1) written width regs in
          let fb, wf = gen_action (depth - 1) written width regs in
          (KIf (cond, tb, fb), List.sort_uniq String.compare (wt @ wf))
  in
  List.iter (fun i ->
    let width = List.nth [1; 8; 16; 32] (i mod 4) in
    let regs = if rand 2 = 0 then ["r"; "s"] else ["r"] in
    let body, _ = gen_action (3 + rand 3) [] width regs in
    let d = { k_inputs = []; k_name = "rand" ^ string_of_int i; k_width = width; k_regs = regs;
              k_init = (fun _ -> 0); k_body = body } in
    let states = all_states d.k_regs in
    check (d.k_name ^ " random cross-check (w" ^ string_of_int width
           ^ ", " ^ string_of_int (List.length states) ^ " states)")
      (List.for_all (fun st -> semantic_check d st) states))
    (List.init 40 (fun i -> i));

  (* design_next: one step from k_init (initial-state stepping, extracted
     alongside semantic_check). *)
  let find_design name = List.find (fun d -> d.k_name = name) design_list in
  check "counter design_next: 0 -> 1" (design_next (find_design "counter") "r" = 1);
  check "alu design_next: 0 -> 2" (design_next (find_design "alu") "r" = 2);
  check "subdemo design_next: 0 -> 2^32-2" (design_next (find_design "subdemo") "r" = 4294967294);
  check "toggle design_next: 0 -> 1" (design_next (find_design "toggle") "r" = 1);
  check "invert design_next: 0 -> 2^32-1" (design_next (find_design "invert") "r" = 4294967295);
  check "fromkoika design_next: 0 -> 42" (design_next (find_design "fromkoika") "r" = 42);
  check "seqdemo design_next: 0 -> 2" (design_next (find_design "seqdemo") "r" = 2);
  check "assigndemo design_next: 0 -> 7" (design_next (find_design "assigndemo") "r" = 7);
  check "tworeg design_next: ra -> 1, rb -> 2"
    (design_next (find_design "tworeg") "ra" = 1
     && design_next (find_design "tworeg") "rb" = 2);

  (* Emitter coverage: whole-component rendering plus the branches the
     lowering never emits (comb group, nested if-control), and rhs forms. *)
  let text = Calyx_emitter.string_of_component counter in
  check "emitter output is non-empty" (text <> "");
  check "emitter renders the import + component header"
    (contains text "import \"primitives/core.futil\";"
     && contains text "component counter<\"toplevel\"=1>() -> () {");
  check "emitter renders input ports"
    (let t = Calyx_emitter.string_of_component
               (Calyx_Component ("foo", [ ("in0", 32); ("in1", 8) ], [], [], [], Calyx_Seq [], (fun _ -> 0))) in
     contains t "component foo<\"toplevel\"=1>(in0: 32, in1: 8) -> () {");
  check "emitter renders cells and a const rhs"
    (contains text "r = std_reg(32);" && contains text "add = std_add(32);"
     && contains text "32'd1");
  check "emitter renders group + control"
    (contains text "group update {" && contains text "seq { update; }");
  check "emitter renders a comb group"
    (Calyx_emitter.string_of_group (Calyx_CombGroup ("cg", [ Calyx_Conn ("a.in", Calyx_Sig "b.out") ]))
     = "    comb group cg {\n      a.in = b.out;\n    }");
  check "emitter renders if control"
    (Calyx_emitter.string_of_control
       (Calyx_If (Calyx_Sig "r.out", Calyx_Seq [ Calyx_Enable "t" ], Calyx_Seq [ Calyx_Enable "f" ]))
     = "if r.out { seq { t; } } else { seq { f; } }");
  check "emitter renders rhs forms"
    (Calyx_emitter.string_of_rhs (Calyx_Sig "x.out") = "x.out"
     && Calyx_emitter.string_of_rhs (Calyx_Const (32, 1)) = "32'd1");
  check "emitter renders a connection"
    (Calyx_emitter.string_of_conn (Calyx_Conn ("a.in", Calyx_Sig "b.out"))
     = "      a.in = b.out;");
  check "emitter renders a wire"
    (Calyx_emitter.string_of_wire (Calyx_Conn ("a.in", Calyx_Sig "b.out"))
     = "    a.in = b.out;");
  check "emitter renders a cell"
    (Calyx_emitter.string_of_cell (fun _ -> 0) (Calyx_Cell ("r", "std_reg", 32))
     = "    r = std_reg(32);");
  check "emitter renders an init cell"
    (Calyx_emitter.string_of_cell (fun _ -> 5) (Calyx_Cell ("r", "std_reg", 32))
     = "    r = std_reg_init(32, 5);");

  if !failures = 0 then Printf.printf "All unit tests passed.\n"
  else (Printf.eprintf "%d failure(s)\n" !failures; exit 1)
