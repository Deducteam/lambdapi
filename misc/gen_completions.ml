(** Generate LSP tactic completion tables from RST user manuals. *)

type tactic = {
  name : string;
  short_description : string;
  documentation : string;
  snippet : string;
}

let trim = String.trim

let starts_with prefix s =
  String.starts_with ~prefix s

(* ----------------------------------------------------------------------- *)
(* RST parsing                                                             *)
(* ----------------------------------------------------------------------- *)

(* True if s is a line that underlines a heading with -, =, ~ or ^ *)
let is_underline s =
  match trim s with
  | "" -> false
  | s ->
      String.for_all
        (function '-' | '=' | '~' | '^' -> true | _ -> false)
        s

(** Extract a heading name enclosed in double backticks, if present. *)
let heading_name s =
  let s = trim s in
  let len = String.length s in
  if len >= 4 &&
     String.sub s 0 2 = "``" &&
     String.sub s (len - 2) 2 = "``"
  then Some (String.sub s 2 (len - 4))
  else None

let is_heading s =
  Option.is_some (heading_name s)

let is_reference s =
  starts_with ".. _" (trim s)

(* Collapse pairs of backticks into single backticks for normalized RST text. *)
let normalize_backticks s =
  let buffer = Buffer.create (String.length s) in
  let rec loop i =
    if i >= String.length s then ()
    else if i + 1 < String.length s &&
            s.[i] = '`' && s.[i + 1] = '`'
    then (
      Buffer.add_char buffer '`';
      loop (i + 2)
    )
    else (
      Buffer.add_char buffer s.[i];
      loop (i + 1)
    )
  in
  loop 0;
  Buffer.contents buffer

(** Trim and normalize documentation lines, excluding RST references and blank lines. *)
let normalize_doc lines =
  lines
  |> List.map trim
  |> List.filter (fun s -> s <> "" && not (is_reference s))
  |> List.map normalize_backticks
  |> String.concat " "

(* -------------------------------------------------------------------------- *)
(* Documentation                                                              *)
(* -------------------------------------------------------------------------- *)

let first_sentence s =
  let s = normalize_backticks s in
  let rec find i =
    if i >= String.length s then i
    else if s.[i] = '.' &&
            (i + 1 = String.length s || s.[i + 1] = ' ')
    then i + 1
    else find (i + 1)
  in
  trim (String.sub s 0 (find 0))

(** Derive a concise description from a tactic's documentation. *)
let short_description_of name documentation =
  let short_description = first_sentence documentation in
  if short_description = "" then
    name
  else
    short_description

(* -------------------------------------------------------------------------- *)
(* Snippet generation                                                         *)
(* -------------------------------------------------------------------------- *)

(** Find the first syntax snippet in [description]. The snippet is
    double-backtick-delimited andbegins with the given [name]. *)
let find_syntax_in_description name description =
  let len = String.length description in
  let rec search i =
    if i + 1 >= len then None
    else if description.[i] = '`' && description.[i + 1] = '`' then (
      let start = i + 2 in
      match String.index_from_opt description start '`' with
      | None -> None
      | Some stop when stop + 1 < len && description.[stop + 1] = '`' ->
          let syntax = String.sub description start (stop - start) in
          if starts_with name syntax &&
             String.length syntax > String.length name
          then Some syntax
          else search (stop + 2)
      | _ -> search (i + 1)
    )
    else search (i + 1)
  in
  search 0

(** Convert syntax arguments into numbered completion placeholders. *)
let snippet_arguments args =
  let index = ref 0 in
  let placeholder name =
    incr index;
    Printf.sprintf "${%d:%s}" !index name
  in
  let argument = function
    | (":" | "≔") as s -> s
    | arg when String.ends_with ~suffix:":" arg ->
        placeholder
          (String.sub arg 0 (String.length arg - 1)) ^ ":"
    | "t" | "term" ->
        placeholder "term"
    | "n" ->
        placeholder "n"
    | arg when starts_with "t1" arg ->
        placeholder "tac1"
    | arg when starts_with "t2" arg ->
        placeholder "tac2"
    | arg when starts_with "h" arg ->
        placeholder "h"
    | arg ->
        placeholder arg
  in
  args
  |> String.split_on_char ' '
  |> List.filter (fun s -> s <> "" && s <> "…")
  |> List.map argument
  |> String.concat " "

(** Build a completion snippet of [tac_name] from the tactic syntax
    in its [description]. *)
let infer_snippet tac_name description =
  let text = String.concat " " description in
  match find_syntax_in_description tac_name text with
  | None -> tac_name
  | Some syntax ->
      let args =
        String.sub syntax
          (String.length tac_name)
          (String.length syntax - String.length tac_name)
        |> trim
      in
      if args = "" then tac_name
      else tac_name ^ " " ^ snippet_arguments args

(* -------------------------------------------------------------------------- *)
(* File parsing                                                               *)
(* -------------------------------------------------------------------------- *)

(** Read a file and return its contents as a list of lines. *)
let read_lines file =
  let lines =
    Lplib.String.string_of_file file |> String.split_on_char '\n'
  in
  match List.rev lines with
  | "" :: reversed_lines -> List.rev reversed_lines
  | _ -> lines

(** Parse tactic entries from an RST manual file. *)
let parse_file file =
  let lines = read_lines file in
  let rec parse acc = function
    | heading :: underline :: rest
      when is_heading heading && is_underline underline ->
        let name = Option.get (heading_name heading) in
        let rec take_section docs = function
          | [] -> List.rev docs, []
          | (next :: next_underline :: _ as remaining)
            when is_heading next && is_underline next_underline ->
              List.rev docs, remaining
          | line :: rest ->
              take_section (line :: docs) rest
        in
        let docs, remaining = take_section [] rest in
        let documentation = normalize_doc docs in
        let tactic = {
          name;
          short_description = short_description_of name documentation;
          documentation;
          snippet = infer_snippet name docs;
        } in
        parse (tactic :: acc) remaining
    | _ :: rest ->
        parse acc rest
    | [] ->
        List.rev acc
  in
  parse [] lines

(* -------------------------------------------------------------------------- *)
(* Generation                                                                 *)
(* -------------------------------------------------------------------------- *)

let print_string s =
  Printf.printf "%S" s

let generate tactics =
  Printf.printf
    "let tactic_completions : (string * string * string * string) list = [\n";

  let seen = Hashtbl.create 64 in

  List.iter
    (fun tactic ->
      let name = tactic.name in
      if name <> "and" && not (Hashtbl.mem seen name) then (
        Hashtbl.add seen name ();
        Printf.printf "  (";
        print_string name;
        Printf.printf ", ";
        print_string tactic.short_description;
        Printf.printf ", ";
        print_string tactic.documentation;
        Printf.printf ", ";
        print_string tactic.snippet;
        Printf.printf ");\n"
      )
    )
    tactics;
  Printf.printf "]\n"

let () =
  let files =
    Array.to_list Sys.argv
    |> List.tl
  in
  let tactics =
    List.concat_map parse_file files
  in
  generate tactics
