(* Kalyx main binary: `--design <name>` emits .futil; `--list` lists designs. *)
open Kalyx_exec

let args = List.tl (Array.to_list Sys.argv)

let rec assoc name = function
  | [] -> None
  | (n, c) :: rest -> if String.equal n name then Some c else assoc name rest

let design =
  let rec go = function
    | [] -> None
    | "--design" :: n :: _ -> Some n
    | _ :: rest -> go rest
  in
  go args

(* The lowering marks an unsupported Koika construct (Bind / ExternalCall /
   InternalCall / Fail) with a cell named "__UNSUPPORTED__<what>". Detect it and
   fail loudly instead of emitting wrong-but-plausible Calyx. *)
let unsupported_marker = "__UNSUPPORTED__"

let unsupported comp =
  let Calyx_Component (_, _, cells, _, _, _, _) = comp in
  let rec go = function
    | [] -> None
    | Calyx_Cell (n, _, _) :: rest ->
        if String.length n >= String.length unsupported_marker
           && String.sub n 0 (String.length unsupported_marker) = unsupported_marker
        then Some n
        else go rest
    | Calyx_CellW (n, _, _) :: rest ->
        if String.length n >= String.length unsupported_marker
           && String.sub n 0 (String.length unsupported_marker) = unsupported_marker
        then Some n
        else go rest
  in
  go cells

let () =
  if List.mem "--list" args then
    List.iter (fun (n, _) -> print_endline n) Kalyx_exec.kalyx_registry
  else
    match design with
    | None ->
        Printf.eprintf "usage: kalyx_main.exe --design <name> | --list\n";
        exit 2
    | Some name ->
        match assoc name Kalyx_exec.kalyx_registry with
        | None -> Printf.eprintf "design not found: %s\n" name; exit 1
        | Some comp ->
            match unsupported comp with
            | Some marker ->
                let what = String.sub marker (String.length unsupported_marker)
                    (String.length marker - String.length unsupported_marker) in
                Printf.eprintf "error: unsupported Kōika construct: %s\n" what;
                exit 1
            | None -> print_endline (Calyx_emitter.string_of_component comp)
