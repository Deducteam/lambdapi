(************************************************************************)
(* The λΠ-modulo Interactive Proof Assistant                            *)
(************************************************************************)

(************************************************************************)
(* λΠ-modulo serialization Toplevel                                     *)
(* Copyright 2018 MINES ParisTech -- Dual License LGPL 2.1 / GPL3+      *)
(* Written by: Emilio J. Gallego Arias                                  *)
(************************************************************************)
(* Status: Very Experimental                                            *)
(************************************************************************)

open Lplib
open Common
open Core

module F = Format
module J = Yojson.Basic
module U = Yojson.Basic.Util

let    int_field name dict = U.to_int    List.(assoc name dict)
let   dict_field name dict = U.to_assoc  List.(assoc name dict)
let   list_field name dict = U.to_list   List.(assoc name dict)
let string_field name dict = U.to_string List.(assoc name dict)

(* Conditionals *)
let odict_field name dict =
  Option.get [] U.(to_option to_assoc
                      (Option.get `Null List.(assoc_opt name dict)))

module LIO = Lsp_io
module LSP = Lsp_base

(* Walks a nested path of keys in a json; returns the corresponding value
   or [None] if any segment is missing / has the wrong shape. *)
let json_value_by_path (json : J.t) (path : string list) : J.t option =
  List.fold_left
    (fun json key ->
       match json with
       | Some (`Assoc fields) -> List.assoc_opt key fields
       | _ -> None)
    (Some json) path

(* set to true if the client understands hierarchical [DocumentSymbol[]]
   responses [textDocument.documentSymbol.hierarchicalDocumentSymbolSupport].
   false elsewhere*)
let hierarchical_document_symbol_support = ref false

(** [path_of_file_uri uri] strips the [file://] scheme and percent-decodes
    the remainder. Returns [None] when [uri] is not a [file:] URI. *)
let path_of_file_uri (uri : string) : string option =
  if String.is_prefix "file://" uri then
    Some (Uri.pct_decode (String.sub uri 7 (String.length uri - 7)))
  else None

(* Client capabilities we gate features on, read from the [initialize]
   request. *)

(* [textDocument.completion.completionItem.snippetSupport]: snippet
   syntax allowed in completion [insertText]. *)
let snippet_support = ref false

(* [textDocument.completion.completionItem.documentationFormat]
   includes "markdown": completion docs may be sent as markdown
   [MarkupContent] (plain strings render literally otherwise). *)
let markdown_completion_docs = ref false

(* Request Handling: The client expects a reply *)
let do_initialize ofmt ~id params =
  (* Read clientCapabilities for features we gate on client support. *)
  let client_caps =
    Option.get `Null (List.assoc_opt "capabilities" params) in

let is_capability_supported capability_path =
    match json_value_by_path client_caps capability_path with
    | Some (`Bool b) -> b
    | _ -> false
  in

  hierarchical_document_symbol_support :=
    is_capability_supported
      ["textDocument"; "documentSymbol";
       "hierarchicalDocumentSymbolSupport"];

  snippet_support :=
    is_capability_supported
      ["textDocument"; "completion"; "completionItem"; "snippetSupport"];

  markdown_completion_docs :=
    (match json_value_by_path client_caps
             ["textDocument"; "completion"; "completionItem";
              "documentationFormat"]
     with
     | Some (`List fmts) -> List.mem (`String "markdown") fmts
     | _ -> false);
  (* Apply the workspace's [lambdapi.pkg] (if any) so module mappings
     are live before the first document is opened. [rootUri] is the
     pre-3.6 field; [workspaceFolders] is the current one — clients
     typically send BOTH for the same directory, so deduplicate. And a
     failure (e.g. "module path already mapped") must never abort
     [initialize] — the client would kill the server and retry in a
     loop; per-file [Package.apply_config] still runs on every open. *)
  let apply_folder uri =
    match path_of_file_uri uri with
    | Some p ->
      (try
         LIO.log_error "initialize" ("applying package config at " ^ p);
         Parsing.Package.set_root_path p
       with e ->
         LIO.log_error "initialize"
           ("package config skipped: " ^ Printexc.to_string e))
    | None -> ()
  in
  let root_folders =
    match List.assoc_opt "rootUri" params with
    | Some (`String uri) -> [uri]
    | _ -> []
  in
  let ws_folders =
    match List.assoc_opt "workspaceFolders" params with
    | Some (`List folders) ->
      List.filter_map
        (fun f ->
           match json_value_by_path f ["uri"] with
           | Some (`String uri) -> Some uri
           | _ -> None)
        folders
    | _ -> []
  in
  List.iter apply_folder
    (List.sort_uniq Stdlib.compare (root_folders @ ws_folders));
  let msg = LSP.mk_reply ~id ~result:(
      `Assoc ["capabilities",
       `Assoc [
          "textDocumentSync", `Int 1
        ; "documentSymbolProvider", `Bool true
        ; "hoverProvider", `Bool true
        ; "definitionProvider", `Bool true
        ; "codeActionProvider", `Bool false
        ]]) in
  LIO.send_json ofmt msg

let do_shutdown ofmt ~id =
  let msg = LSP.mk_reply ~id ~result:`Null in
  LIO.send_json ofmt msg

let doc_table : (string, _) Hashtbl.t = Hashtbl.create 39
let completed_table : (string, Lp_doc.t) Hashtbl.t = Hashtbl.create 39

(* Notification handling; reply is optional / asynchronous *)
let do_check_text ofmt ~doc =
  let doc, diags =
    try
      Lp_doc.check_text ~doc
    with Common.Error.Fatal(_pos, msg, err_desc) ->
      (doc, Lp_doc.mk_error ~doc (Pos.file_start doc.uri)
              (msg ^ "\n" ^ err_desc))
  in
  Hashtbl.replace doc_table doc.uri doc;
  Hashtbl.replace completed_table doc.uri doc;
  LIO.send_json ofmt @@ diags

let do_open ofmt params =
  let document = dict_field "textDocument" params in
  let uri, version, text =
    string_field "uri" document,
    int_field "version" document,
    string_field "text" document in
  let doc = Lp_doc.new_doc ~uri ~text ~version in
  begin match Hashtbl.find_opt doc_table uri with
    | None -> ()
    | Some _ ->
        LIO.log_error "do_open"
          ("file " ^ uri ^ " not properly closed by client")
  end;
  Hashtbl.add doc_table uri doc;
  do_check_text ofmt ~doc

let do_change ofmt params =
  let document = dict_field "textDocument" params in
  let uri, version  =
    string_field "uri" document,
    int_field "version" document in
  let changes = List.map U.to_assoc @@ list_field "contentChanges" params in
  LIO.log_error "checking file"
    (uri ^ " / version: " ^ (string_of_int version));
  let doc = Hashtbl.find doc_table uri in
  let doc = { doc with Lp_doc.version; } in
  (* With full-document sync each change carries the whole new text;
     the fold applies them all, then a single re-check runs. *)
  let doc =
    List.fold_left
      (fun (doc : Lp_doc.t) change ->
        { doc with text = string_field "text" change })
      doc changes in
  do_check_text ofmt ~doc

let do_close _ofmt params =
  let document = dict_field "textDocument" params in
  let doc_file = string_field "uri" document in
  Hashtbl.remove doc_table doc_file

let grab_doc params =
  let document = dict_field "textDocument" params in
  let doc_file = string_field "uri" document in

  let start_doc, end_doc =
    Hashtbl.(find doc_table doc_file, find completed_table doc_file) in
  doc_file, start_doc, end_doc

let mk_syminfo file (name, _path, kind, pos) : J.t =
  `Assoc [
    "name", `String name;
    "kind", `Int kind;            (* function *)
    "location", `Assoc [
                    "uri", `String file
                  ; "range", LSP.mk_range pos
                  ]
  ]

(* [file] is a plain filesystem path (as produced by
   [Library.file_of_path]), never a URI. *)
let mk_definfo file pos =
  `Assoc [
      "uri", `String ("file://" ^ file)
    ; "range", LSP.mk_range pos
        ]

(* No LSP SymbolKind matches lambdapi's notions axiom, constructor,
   definable symbol, theorem, … so we do not classify these. Symbols
   are reported as Functions and inductives are reported as Enums with
   constructors as EnumMembers *)
let function_symbolkind   = 12                           (* Function *)
let enum_symbolkind       = 10                               (* Enum *)
let enumMember_symbolkind = 22                         (* EnumMember *)

let mk_document_symbol ?(children=[]) ~name ~kind ~range ~selection_range ()
  : J.t =
  `Assoc [
    "name", `String name;
    "kind", `Int kind;
    "range", range;
    "selectionRange", selection_range;
    "children", `List children;
  ]

(** Build hierarchical [DocumentSymbol[]] from the parsed AST. Only
    declarations that introduce user-visible symbols are emitted:
    [symbol] (Function) and [inductive] (Enum with constructors as
    EnumMember children). Require/open, rules, builtins, queries,
    notations, etc. are skipped. *)
let document_symbols_of_nodes (nodes : Lp_doc.doc_node list) : J.t list =
  let open Parsing.Syntax in
  let range_or_fallback (p : Pos.popt) (fallback : J.t) =
    match p with Some p -> LSP.mk_range p | None -> fallback
  in
  (* [nodes] is stored in reverse (head = most recent); restore
     top-to-bottom order for the outline. *)
  List.concat_map (fun ({ cmd; _ } : Lp_doc.doc_node) ->
    match Pure.Command.get_pos cmd with
    | None -> []
    | Some cmd_pos ->
      let cmd_range = LSP.mk_range cmd_pos in
      match Pure.Command.get_ast_command cmd with
      | P_symbol s ->
        let selection_range = range_or_fallback s.p_sym_nam.pos cmd_range in
        [ mk_document_symbol
            ~name:s.p_sym_nam.elt ~kind:function_symbolkind
            ~range:cmd_range ~selection_range () ]
      | P_inductive (_, _, _, inds) ->
        List.map (fun (ind : p_inductive) ->
          let (iname, _, cons) = ind.Pos.elt in
          let ind_range = range_or_fallback ind.Pos.pos cmd_range in
          let selection_range = range_or_fallback iname.pos ind_range in
          let children = List.map (fun (cname, _ctyp) ->
            let child_range = range_or_fallback cname.Pos.pos ind_range in
            mk_document_symbol
              ~name:cname.Pos.elt ~kind:enumMember_symbolkind (* EnumMember *)
              ~range:child_range ~selection_range:child_range ()
          ) cons in
          mk_document_symbol
            ~name:iname.elt ~kind:enum_symbolkind                (* Enum *)
            ~range:ind_range ~selection_range ~children ()
        ) inds
      | _ -> []
  ) (List.rev nodes)

let do_symbols ofmt ~id params =
  let file, _, doc = grab_doc params in
  match doc.final with
  | None    ->
    let msg = LSP.mk_reply ~id ~result:`Null in
    LIO.send_json ofmt msg
  | Some ss ->
    let result =
      if !hierarchical_document_symbol_support then
        `List (document_symbols_of_nodes doc.Lp_doc.nodes)
      else
        let () = Pure.restore_time ss in
        let sym = Pure.get_symbols ss in
        let syms =
          Extra.StrMap.fold
            (fun _ s l ->
              let open Term in
              Option.map_default
                (fun p ->
                  mk_syminfo file
                    (s.sym_name, s.sym_path, function_symbolkind, p) :: l)
                l s.sym_pos)
            sym [] in
        `List syms
    in
    LIO.send_json ofmt (LSP.mk_reply ~id ~result)


let get_docTextPosition params =
  let document = dict_field "textDocument" params in
  let file = string_field "uri" document in
  let pos = dict_field "position" params in
  let line, character = int_field "line" pos, int_field "character" pos in
  file, line, character

let get_textPosition params =
  let pos = dict_field "position" params in
  let line, character = int_field "line" pos, int_field "character" pos in
  line, character

(** [closest_before (line, pos) objs] returns the element in [objs] with
largest position which is before [(line, pos)]*)
let closest_before : int * int -> ('a * Pos.popt) list ->
                     ('a * Pos.popt) option =
  fun (line, pos) (objs: ('a * Pos.popt) list) ->
  let objs =
    List.filter (fun (_, objpos) ->
        match objpos with
        | None -> false
        | Some objpos ->
            let open Pos in
            compare (objpos.start_line, objpos.start_col) (line, pos) <= 0)
      objs
  in
  let closer (acc: ('a * Pos.popt) option) (obj : 'a * Pos.popt) =
    let open Pos in
    match (snd obj) with
    | None -> acc
    | Some objpos ->
        match acc with
        | None -> Some obj
        | Some (_, accposopt) ->
            match accposopt with
            | None -> Some obj
            | Some accpos ->
                let comp =
                  compare (objpos.start_line, objpos.start_col)
                    (accpos.start_line, accpos.start_col)
                in
                if comp <= 0 then acc else Some obj
  in
  List.fold_left closer None objs

let in_range ?loc (line, pos) =
  match loc with
  | None -> false
  | Some Pos.{start_line; start_col; end_line; end_col; _} ->
    let line = line + 1 in
    (compare (start_line, start_col) (line, pos)) *
    (compare (end_line, end_col) (line, pos)) <= 0

let find_node_at_pos nodes line pos =
  let open Lp_doc in
  List.find_opt (fun { cmd; _ } ->
      let loc = Pure.Command.get_pos cmd in
      in_range ?loc (line,pos)
    ) nodes

let get_node_at_pos doc line pos =
  find_node_at_pos doc.Lp_doc.nodes line pos

(* --- Cursor context: proof scripts, raw tokens, tactic docs -------- *)

(* Like [get_node_at_pos], but falling back to the nodes of the last
   parse-error-free check. A mid-edit text (a partial tactic name,
   say) fails to parse, dropping the command being edited from
   [nodes] — exactly when completion and hover need its proof
   context. [good_nodes] equals [nodes] whenever the text parses, so
   the fallback only ever serves stale data while the text is broken;
   edits typically stay within a line, so line positions are usually
   still valid; this is a heuristic, not guaranteed *)
let get_context_node doc line pos =
  match get_node_at_pos doc line pos with
  | Some n -> Some n
  | None -> find_node_at_pos doc.Lp_doc.good_nodes line pos

(* Returns the byte offset of each Unicode code point in [str],
   along with the total byte length of the string as a final sentinel.
   This mapping allows positions expressed in code points to be
   translated into byte offsets, regardless of the UTF-8 encoding
   length of individual characters. Being text-based, it also works in
   regions the checker never reached (mid-edit text, code past
   a parse error). *)
let codepoint_offsets (str : string) : int array =
  let offs = ref [] and i = ref 0 in
  let n = String.length str in
  while !i < n do
    offs := !i :: !offs;
    i := !i + Uchar.utf_decode_length (String.get_utf_8_uchar str !i)
  done;
  Array.of_list (List.rev (n :: !offs))

let token_at_pos (doc : Lp_doc.t) line col : string option =
  match List.nth_opt (String.split_on_char '\n' doc.Lp_doc.text) line with
  | None -> None
  | Some str ->
    let offs = codepoint_offsets str in
    let ncp = Array.length offs - 1 in
    let is_delim k =
      match str.[offs.(k)] with
      | ' ' | '\t' | '\r' | '(' | ')' | '[' | ']' | '{' | '}'
      | ';' | ',' | '"' | '.' | ':' | '@' -> true
      | _ -> false
    in
    if col < 0 then
      let _ = LIO.log_error
        "token_at_pos"
        ("invalid position: " ^ string_of_int col)  in
      None
    else if is_delim col || col >= ncp then None
    else
      let s = ref col and e = ref col in
      while !s > 0 && not (is_delim (!s - 1)) do decr s done;
      while !e + 1 < ncp && not (is_delim (!e + 1)) do incr e done;
      Some (String.sub str offs.(!s) (offs.(!e + 1) - offs.(!s)))

(* [begin_pos_of doc node] is the position (1-based line, code point
   column) of the [begin] keyword of [node]'s command in [doc]'s current
   text, if any. [begin] is a reserved word, so the first word-delimited
   occurrence within the command's span opens the proof script. *)
let begin_pos_of (doc : Lp_doc.t) (node : Lp_doc.doc_node)
  : (int * int) option =
  match Pure.Command.get_pos node.Lp_doc.cmd with
  | None -> None
  | Some Pos.{start_line; end_line; _} ->
    let lines = String.split_on_char '\n' doc.Lp_doc.text in
    let delim c =
      match c with
      | ' ' | '\t' | '\r' | '(' | ')' | '[' | ']' | '{' | '}'
      | ';' | ',' | '"' | '.' | ':' | '@' -> true
      | _ -> false
    in
    let find_begin_in_line l =
      match List.nth_opt lines (l - 1) with
      | None -> None
      | Some str ->
        let len = String.length str in
        let rec begin_codepoint_offset i =
          if i + 5 > len then None
          else if String.sub str i 5 = "begin"
               && (i = 0 || delim str.[i - 1])
               && (i + 5 = len || delim str.[i + 5])
          then
            (* Byte index to code point column ("b" is ASCII, so it
               sits on a code point boundary). *)
            let offs = codepoint_offsets str in
            let rec cp j = if offs.(j) = i then j else cp (j + 1) in
            Some (l, cp 0)
          else begin_codepoint_offset (i + 1)
        in
        begin_codepoint_offset 0
    in
    let rec scan l =
      if l > end_line then None
      else match find_begin_in_line l with
        | Some p -> Some p
        | None -> scan (l + 1)
    in
    scan start_line

(* True iff the cursor is inside the proof script of the command at
   the cursor. Checks that the cursor is indeed at or after the
   [begin] keyword. *)
let in_proof_at (doc : Lp_doc.t) line character : bool =
  match get_context_node doc line character with
  | Some n ->
    (match Pure.Command.get_ast_command n.Lp_doc.cmd with
     | Parsing.Syntax.P_symbol {p_sym_prf = Some _; _} ->
       (match begin_pos_of doc n with
        | Some bpos -> compare bpos (line + 1, character) <= 0
        | None -> false)
     | _ -> false)
  | None -> false

(** Tactic keywords offered as completions inside a proof and documented
    on hover. Each entry has a name, a one-line [detail], full
    [documentation], and a TextMate-style [snippet]. [detail] is a
    one-line summary shown next to the completion label; [documentation]
    is the fuller text (sourced from [doc/tactics.rst],
    [doc/tacticals.rst] and [doc/equality.rst]) shown in the completion
    docs panel and on hover. [snippet] is used when the client advertises
    [snippetSupport]; otherwise, the label is inserted verbatim.
    Queries, which double as tactics ([P_tac_query]), live
    in [query_completions]. [P_tac_and] is deliberately absent because
    it has no concrete syntax (it is built internally by [eval]). *)
type completion_entry = {
  name : string;
  detail : string;
  documentation : string;
  snippet : string;
} [@@warning "-69"]

let tactic_completions : completion_entry list = [
  { name = "admit"
  ; detail = "discharge goal as axiom"
  ; documentation =
    "Adds new symbols (axioms) to the environment proving the focused goal."
  ; snippet =
    "admit"
  };

  { name = "all_hyps"
  ; detail = "apply a term to every hypothesis"
  ; documentation =
    "`all_hyps t` (with `t : Π p, Prf p → T`) applies `t _ xₙ`, …, \
   `t _ x₁` on the hypotheses `x₁ … xₙ`, ignoring failing calls; \
   fails if every call failed."
  ; snippet =
    "all_hyps ${1:term}"
  };

  { name = "apply"
  ; detail = "apply a term to the goal"
  ; documentation =
    "`apply t` refines the current goal with `t _ … _`, generating one \
   subgoal for each argument that cannot be inferred."
  ; snippet =
    "apply ${1:term}"
  };

  { name = "assume"
  ; detail = "introduce hypotheses"
  ; documentation =
    "If the focused goal is of the form `Π x₁ … xₙ, T`, then \
   `assume h₁ … hₙ` replaces it by `T` with each `xᵢ` replaced by \
   `hᵢ`."
  ; snippet =
    "assume ${1:h}"
  };

  { name = "assumption"
  ; detail = "close goal by a hypothesis"
  ; documentation =
    "Proves the current goal if it is (an instance of) a hypothesis."
  ; snippet =
    "assumption"
  };

  { name = "change"
  ; detail = "change the goal type"
  ; documentation =
    "`change t` replaces the current goal `u` by `t`, provided \
   `t ≡ u`."
  ; snippet =
    "change ${1:type}"
  };

  { name = "eval"
  ; detail = "interpret a term as a tactic"
  ; documentation =
    "`eval t` head normalizes the term `t` and interprets the result as a \
   tactic expression built from the tactic builtins."
  ; snippet =
    "eval ${1:term}"
  };

  { name = "fail"
  ; detail = "always fail"
  ; documentation =
    "Always fails. Useful to stop at a particular point while \
   developing a proof."
  ; snippet =
    "fail"
  };

  { name = "first_hyp"
  ; detail = "apply a term to hypotheses until one succeeds"
  ; documentation =
    "`first_hyp t` (with `t : Π p, Prf p → T`) applies `t _ xₙ` on the \
   last hypothesis; if the goal is not solved, tries the next \
   hypothesis, and so on, failing if none succeeds."
  ; snippet =
    "first_hyp ${1:term}"
  };

  { name = "focus"
  ; detail = "move goal n to the front"
  ; documentation =
    "`focus n` moves the n-th goal (`n ≥ 2`) to position 1."
  ; snippet =
    "focus ${1:n}"
  };

  { name = "generalize"
  ; detail = "generalize a variable"
  ; documentation =
    "If the focused goal is `x₁:A₁, …, y₁:B₁, …, yₚ:Bₚ ⊢ U`, then \
   `generalize y₁` transforms it into \
   `x₁:A₁, … ⊢ Π y₁:B₁, …, Π yₚ:Bₚ, U`."
  ; snippet =
    "generalize ${1:x}"
  };

  { name = "have"
  ; detail = "introduce an intermediate lemma"
  ; documentation =
    "`have x: t` generates a new goal for `t`, then lets you prove the \
   focused goal with the additional hypothesis `x: t`."
  ; snippet =
    "have ${1:h}: ${2:type}"
  };

  { name = "induction"
  ; detail = "structural induction"
  ; documentation =
    "If the focused goal is of the form `Π x:I, …` with `I` an \
   inductive type, refines it by applying the induction principle \
   of `I`."
  ; snippet =
    "induction"
  };

  { name = "orelse"
  ; detail = "try a tactic, else another"
  ; documentation =
    "`orelse t₁ t₂` applies `t₁`; if `t₁` fails, applies `t₂`."
  ; snippet =
    "orelse ${1:tac1} ${2:tac2}"
  };

  { name = "refine"
  ; detail = "provide a partial proof term"
  ; documentation =
    "`refine t` instantiates the focused goal by `t`, which may \
   contain underscores `_` and metavariable names `?n`; \
   metavariables that cannot be solved become new goals."
  ; snippet =
    "refine ${1:term}"
  };

  { name = "reflexivity"
  ; detail = "close goal by reflexivity"
  ; documentation =
    "Solves a goal of the form `Π x₁, …, Π xₙ, P (t = u)` when \
   `t ≡ u`."
  ; snippet =
    "reflexivity"
  };

  { name = "remove"
  ; detail = "remove a hypothesis"
  ; documentation =
    "`remove h₁ … hₙ` erases the hypotheses `h₁ … hₙ` from the \
   context; the goal and the remaining hypotheses must not depend on \
   them."
  ; snippet =
    "remove ${1:h}"
  };

  { name = "repeat"
  ; detail = "repeat a tactic"
  ; documentation =
    "`repeat t` applies `t` on the first goal until the number of \
   goals decreases."
  ; snippet =
    "repeat ${1:tac}"
  };

  { name = "rewrite"
  ; detail = "rewrite using an equation"
  ; documentation =
    "`rewrite t` rewrites the goal with an equation \
   `t : Π x₁ … xₙ, P (l = r)` from left to right; prefix with `left` \
   to rewrite right to left; an optional pattern restricts the \
   rewritten occurrences."
  ; snippet =
    "rewrite ${1:eq}"
  };

  { name = "set"
  ; detail = "define a local abbreviation"
  ; documentation =
    "`set x ≔ t` extends the current context with \
   `x ≔ t`."
  ; snippet =
    "set ${1:x} ≔ ${2:term}"
  };

  { name = "simplify"
  ; detail = "simplify the goal"
  ; documentation =
    "Normalizes the focused goal with respect to β-reduction and \
   rewriting rules; `simplify rule off` uses β-reduction only; \
   `simplify f` unfolds the definition of `f` or applies its rules."
  ; snippet =
    "simplify"
  };

  { name = "solve"
  ; detail = "simplify unification goals"
  ; documentation =
    "Simplifies unification goals as much as possible."
  ; snippet =
    "solve"
  };

  { name = "symmetry"
  ; detail = "swap sides of an equation"
  ; documentation =
    "Replaces a goal of the form `P (t = u)` by `P (u = t)`."
  ; snippet =
    "symmetry"
  };

  { name = "try"
  ; detail = "try a tactic; never fails"
  ; documentation =
    "`try t` applies `t`; if `t` fails, the goal is left unchanged."
  ; snippet =
    "try ${1:tac}"
  };

  { name = "why3"
  ; detail = "dispatch to an external prover"
  ; documentation =
    "Calls an external prover through the Why3 platform to solve the \
   current goal; `why3 \"prover\"` selects a specific prover (default \
   Alt-Ergo, or the one set with the `prover` command)."
  ; snippet =
    "why3"
  };
]

(** Documentation of a tactic keyword, if [name] is one. *)
let tactic_doc (name : string) : string option =
  List.find_map
    (fun entry ->
       if entry.name = name then Some entry.documentation else None)
    tactic_completions

(** Command keywords and symbol modifiers: offered as completions
    where the grammar accepts them (anywhere outside proofs when the
    prefix does not parse) and documented on hover anywhere in a
    document. Same named fields as
    [tactic_completions]; docs sourced from [doc/commands.rst]. *)
let keyword_completions : completion_entry list = [
  { name = "symbol"
  ; detail = "declare or define a symbol"
  ; documentation =
    "Declares or defines a symbol. Syntax: \
   `modifiers symbol id params [: type] [≔ [term]] [begin proof end] \
   ;`. Without `≔` it is a declaration (axiom); with `≔` a \
   definition or theorem."
  ; snippet =
    "symbol ${1:id} : ${2:type};"
  };

  { name = "typeclass"
  ; detail = "declare a typeclass"
  ; documentation =
    "Declares a previously defined symbol as a typeclass. The symbol \
   must have type `T → TYPE` for some type `T`."
  ; snippet =
    "typeclass ${1:id};"
  };

  { name = "inductive"
  ; detail = "define an inductive type"
  ; documentation =
    "Defines inductive types with their constructors, and generates \
   their induction principles `ind_<name>` and rules (requires the \
   `Prop` and `P` builtins). Mutually defined types are linked with \
   `with`."
  ; snippet =
    "inductive ${1:id} : ${2:type} \xe2\x89\x94\n| ${3:c} : $1;"
  };

  { name = "instance"
  ; detail = "declare a typeclass instance"
  ; documentation =
    "Declares a previously defined symbol as a typeclass instance. \
   Instances from another module are activated only when that module \
   is open."
  ; snippet =
    "instance ${1:id};"
  };

  { name = "rule"
  ; detail = "declare a rewriting rule"
  ; documentation =
    "Declares rewriting rules for definable symbols, e.g. \
   `rule add zero $n ↪ $n;`. `$`-prefixed identifiers are pattern \
   variables. Rules should form a confluent and terminating system; \
   chain several with `with`."
  ; snippet =
    "rule ${1:lhs} \xe2\x86\xaa ${2:rhs};"
  };

  { name = "with"
  ; detail = "chain rules or inductive types"
  ; documentation =
    "Chains additional rewriting rules (`rule … with …`) or links \
   mutually defined inductive types."
  ; snippet =
    "with ${1:lhs} \xe2\x86\xaa ${2:rhs}"
  };

  { name = "require"
  ; detail = "import modules"
  ; documentation =
    "Imports the non-private symbols, rules and builtins of other \
   modules, usable qualified (`Stdlib.Bool.true`); `require open` \
   also puts them in scope; `require … as …` gives the module an \
   alias."
  ; snippet =
    (* [open], [private] and module paths complete after the keyword,
     so the snippet presumes none of the alternatives. *)
    "require $0;"
  };

  { name = "open"
  ; detail = "bring module symbols into scope"
  ; documentation =
    "Puts into scope the symbols of previously required modules. \
   Non-private `open`s are transitively inherited."
  ; snippet =
    "open $0;"
  };

  { name = "builtin"
  ; detail = "map a builtin name to a symbol"
  ; documentation =
    "Maps an internal string literal to a user symbol, e.g. \
   `builtin \"P\" ≔ …;` — required by some commands, tactics and \
   notations."
  ; snippet =
    "builtin \"${1:name}\" \xe2\x89\x94 ${2:id};"
  };

  { name = "notation"
  ; detail = "set a symbol's notation"
  ; documentation =
    "Sets the notation of a symbol: `infix`/`prefix`/`postfix` with an \
   optional priority, or `quantifier`."
  ; snippet =
    (* The notation kind is completed contextually after the id, so
     the snippet does not presume one. *)
    "notation ${1:id} $0"
  };

  { name = "opaque"
  ; detail = "never unfold the definition"
  ; documentation =
    "The symbol is never reduced to its definition (typical for \
   theorems). As a command, `opaque x;` makes a previously defined \
   symbol opaque."
  ; snippet =
    "opaque"
  };

  { name = "unif_rule"
  ; detail = "declare a unification rule"
  ; documentation =
    "Declares a unification rule `t ≡ u ↪ [t₁ ≡ u₁; …]`, tried by the \
   unification engine when a problem cannot be solved by the default \
   algorithm."
  ; snippet =
    "unif_rule"
  };

  { name = "coerce_rule"
  ; detail = "declare a coercion rule"
  ; documentation =
    "Declares a coercion rule, used to automatically insert coercions \
   between types."
  ; snippet =
    "coerce_rule"
  };

  { name = "begin"
  ; detail = "start a proof script"
  ; documentation =
    "Starts a proof script solving the pending goals with tactics; \
   close it with `end`, `admitted` or `abort`."
  ; snippet =
    "begin\n  $0\nend;"
  };

  { name = "constant"
  ; detail = "modifier: no rules or definition"
  ; documentation =
    "Property modifier: no rewriting rule or definition can ever be \
   given to the symbol."
  ; snippet =
    "constant"
  };

  { name = "injective"
  ; detail = "modifier: may be considered injective"
  ; documentation =
    "Property modifier: the symbol may be considered injective, i.e. \
   if `f t₁ … tₙ ≡ f u₁ … uₙ` then `t₁ ≡ u₁`, …, `tₙ ≡ uₙ`. The \
   verification is left to the user."
  ; snippet =
    "injective"
  };

  { name = "commutative"
  ; detail = "modifier: add commutativity"
  ; documentation =
    "Property modifier: adds the equation `f t u ≡ f u t` to the \
   conversion."
  ; snippet =
    "commutative"
  };

  { name = "associative"
  ; detail = "modifier: add associativity"
  ; documentation =
    "Property modifier: adds the equation `f (f t u) v ≡ f t (f u v)` \
   to the conversion (in conjunction with `commutative` only); \
   `left`/`right` selects the canonical form."
  ; snippet =
    "associative"
  };

  { name = "private"
  ; detail = "modifier: not visible outside the module"
  ; documentation =
    "Exposition modifier: the symbol cannot be used outside the module \
   where it is defined."
  ; snippet =
    "private"
  };

  { name = "protected"
  ; detail = "modifier: only rule LHS outside the module"
  ; documentation =
    "Exposition modifier: outside its module, the symbol can only be \
   used in the left-hand side of rewriting rules."
  ; snippet =
    "protected"
  };

  { name = "sequential"
  ; detail = "modifier: try rules in declaration order"
  ; documentation =
    "Matching strategy modifier: apply the symbol's rules in \
   declaration order instead of the default order-independent \
   strategy. Warning: this can break important properties."
  ; snippet =
    "sequential"
  };
]

(** Proof-closing keywords, offered as completions inside proofs. *)
let proof_end_completions : completion_entry list = [
  { name = "end"
  ; detail = "close a finished proof"
  ; documentation =
    "Ends a proof script once all goals are solved."
  ; snippet =
    "end;"
  };

  { name = "admitted"
  ; detail = "accept the remaining goals as axioms"
  ; documentation =
    "Ends a proof accepting the remaining goals as axioms."
  ; snippet =
    "admitted;"
  };

  { name = "abort"
  ; detail = "abort the proof"
  ; documentation =
    "Aborts the proof: the symbol is not added to the environment."
  ; snippet =
    "abort;"
  };
]

(** Queries, valid both as commands and as tactics ([P_tac_query]):
    offered as completions in both contexts and documented on hover.
    Docs sourced from [doc/queries.rst]. *)
let query_completions : completion_entry list = [
  { name = "assert"
  ; detail = "check a typing or a conversion"
  ; documentation =
    "`assert x₁ … xₙ ⊢ t : A;` checks that `t` has type `A`; \
   `assert x₁ … xₙ ⊢ t ≡ u;` checks that `t` and `u` are \
   convertible. Fails if the judgment does not hold."
  ; snippet =
    "assert \xe2\x8a\xa2 ${1:term} : ${2:type}"
  };

  { name = "assertnot"
  ; detail = "check that a typing or conversion fails"
  ; documentation =
    "Like `assert`, but succeeds when the typing or conversion \
   judgment does NOT hold."
  ; snippet =
    "assertnot \xe2\x8a\xa2 ${1:term} : ${2:type}"
  };

  { name = "compute"
  ; detail = "normalize a term"
  ; documentation =
    "Computes the normal form of a term."
  ; snippet =
    "compute ${1:term}"
  };

  { name = "debug"
  ; detail = "toggle debug flags"
  ; documentation =
    "Activates (`+`) or deactivates (`-`) debug modes, each named by \
   one character, e.g. `debug +ts;`. Without argument, lists the \
   available flags."
  ; snippet =
    "debug +${1:flags}"
  };

  { name = "flag"
  ; detail = "set an option flag on/off"
  ; documentation =
    "Sets a flag `on` or `off`, e.g. `flag \"print_implicits\" on;`. \
   Most flags modify printing; only `\"eta_equality\"` changes the \
   rewrite engine. Without argument, lists the available flags."
  ; snippet =
    "flag \"${1:name}\" ${2:on}"
  };

  { name = "print"
  ; detail = "print a symbol or the goals"
  ; documentation =
    "With a symbol identifier, displays information (type, notation, \
   rules, …) about that symbol; with `unif_rule` or `coerce_rule`, \
   the corresponding rules; without argument, the current goals."
  ; snippet =
    "print"
  };

  { name = "proofterm"
  ; detail = "print the current proof term"
  ; documentation =
    "Outputs the current proof term."
  ; snippet =
    "proofterm"
  };

  { name = "prover"
  ; detail = "select the why3 prover"
  ; documentation =
    "Changes the prover used by the `why3` tactic (default \
   \"Alt-Ergo\"), e.g. `prover \"Eprover\";`."
  ; snippet =
    "prover \"${1:name}\""
  };

  { name = "prover_timeout"
  ; detail = "set the why3 timeout"
  ; documentation =
    "Changes the timeout (in seconds) of the `why3` tactic; initially \
   2s."
  ; snippet =
    "prover_timeout ${1:seconds}"
  };

  { name = "search"
  ; detail = "query the search index"
  ; documentation =
    "Runs a query (see the query language documentation) against the \
   index of the current file and its requirements, e.g. \
   `search spine >= (nat → nat);`."
  ; snippet =
    "search ${1:query}"
  };

  { name = "type"
  ; detail = "print the type of a term"
  ; documentation =
    "Displays the type of a term in the current context."
  ; snippet =
    "type ${1:term}"
  };

  { name = "verbose"
  ; detail = "set the verbosity level"
  ; documentation =
    "Takes a non-negative integer: the higher, the more details are \
   printed. Initially 1."
  ; snippet =
    "verbose ${1:level}"
  };
]

(* Argument keywords (notation kinds, sides, switches, [as]) are
   deliberately absent here: no hover docs for them, they are only
   described in their completion items. *)
let keyword_doc (name : string) : string option =
  List.find_map
    (fun entry ->
       if entry.name = name then Some entry.documentation else None)
    (keyword_completions @ proof_end_completions @ query_completions)

(** Hypotheses visible at the cursor inside a proof. Returns the
    focused goal's [(name, type_string)] list, or [[]] when no goal
    is active at that position. Goal printing prefixes hypothesis
    types with ": "; strip it so consumers get the bare type, in line
    with symbol hovers. *)
let hyps_at_cursor (doc : Lp_doc.t) line character : (string * string) list =
  match get_context_node doc line character with
  | None -> []
  | Some n ->
    let strip_type t =
      let t = String.trim t in
      if String.length t > 0 && t.[0] = ':' then
        String.trim (String.sub t 1 (String.length t - 1))
      else t
    in
    let hyps_of goals =
      match goals with
      | (hyps, _) :: _ ->
        List.map (fun (hn, ht) -> (hn, strip_type ht)) hyps
      | [] -> []
    in
    (* Goal snapshots record the state after each tactic, anchored at
       the tactic's keyword, so the snapshot at the cursor belongs to
       the tactic the cursor is in. But a tactic's arguments are
       elaborated in the state *before* it runs: the post-state may
       focus a different goal when the tactic closes the current one
       (dropping its local hypotheses), or no goal at all when it ends
       the proof. So resolve names in the pre-state — the snapshot
       preceding the anchor, not merely the start of the line, which
       skips too far back when several tactics share a line — and keep
       the post-state for names the tactic itself binds, e.g. the [x]
       of [assume x]. *)
    (match closest_before (line + 1, character) n.Lp_doc.goals with
     | None -> []
     | Some (post_goals, gpos) ->
       let post = hyps_of post_goals in
       let pre =
         match gpos with
         | Some Pos.{start_line; start_col; _} ->
           (match
              closest_before (start_line, start_col - 1) n.Lp_doc.goals
            with
            | Some (goals, _) -> hyps_of goals
            | None -> [])
         | None -> []
       in
       pre @ List.filter (fun (hn, _) -> not (List.mem_assoc hn pre)) post)

(** [get_first_error doc] returns the first error inferred from doc.logs *)
let get_first_error doc =
  List.fold_left (fun acc b ->
    let ((sev, _), bpos) = b in
    if sev != 1 then acc else
      match acc with
      | None -> Some b
      | Some ((_, _), apos) ->
        let open Pos in
        match apos with None -> Some b | Some apos ->
        match bpos with None -> acc | Some bpos ->
        if compare (apos.start_line, apos.start_col)
                   (bpos.start_line, bpos.start_col) <= 0 then
          acc else Some b) None doc.Lp_doc.logs

let rec get_goals ~doc ~line ~pos =
  let (line,pos) =
    match get_first_error doc with
    | Some ((_,_), Some errpos) ->
      let errpos = (errpos.start_line, errpos.start_col) in
      if compare errpos (line, pos) <= 0 then errpos else (line, pos)
    | _ -> (line,pos)
  in
  let node = get_node_at_pos doc line pos in
  let goals = match node with
    | None -> Some([], None)
    | Some n ->
        closest_before (line+1, pos) n.goals in
  match goals with
    | None -> begin match node with
              | None   -> None
              | Some _ -> get_goals ~doc ~line:(line-1) ~pos:0 end
    | Some (v,_) -> Some v

let get_logs ~doc ~line ~pos : string =
  let line = line+1 in
  let end_limit =
    match get_first_error doc with
    | Some ((_,_), Some errpos) ->
      let errpos = (errpos.start_line, errpos.start_col) in
      if compare errpos (line, pos) <= 0 then errpos else (line, pos)
    | _ -> (line,pos)
  in
  let logs =
    List.filter_map
      (fun ((_,msg),loc) ->
         match loc with
         | Some Pos.{start_line; start_col; _}
           when compare (start_line,start_col) end_limit <= 0 -> Some msg
         | _ -> None)
      doc.Lp_doc.logs
  in
  String.concat "" logs

let do_goals ofmt ~id params =
  let uri, line, pos = get_docTextPosition params in
  let doc = Hashtbl.find completed_table uri in
  let goals = get_goals ~doc ~line ~pos in
  let logs = get_logs ~doc ~line ~pos in
  let result = LSP.json_of_goals goals ~logs in
  let msg = LSP.mk_reply ~id ~result in
  LIO.send_json ofmt msg


let get_symbol : Range.point -> 'a RangeMap.t -> ('a * Range.t) option
= fun pos doc ->

  let open RangeMap in

  match (find pos doc) with
  | None -> None
  | Some(interval, value) -> Some (value, interval)

let do_definition ofmt ~id params =

  let _, _, doc = grab_doc params in
  match doc.final with
  | None    ->
    let msg = LSP.mk_reply ~id ~result:`Null in
    LIO.send_json ofmt msg
  | Some ss ->
    Pure.restore_time ss;
    let ln, pos = get_textPosition params in

    (* Lines sent by the client start at 0 *)
    let pt = Range.make_point (ln + 1) pos in
    (* Ghost symbols (internal symbols used e.g. for unification rules
       and string literals) have no user-facing definition site one
       could jump to. *)
    let definfo_of_sym (s : Term.sym) : J.t =
      if s.Term.sym_path = Sign.Ghost.path then `Null
      else
        let file =
          Library.(file_of_path s.Term.sym_path ^ lp_src_extension) in
        let pos = Option.get (Pos.file_start file) s.Term.sym_pos in
        mk_definfo file pos
    in
    (* Fallback when the identifier map has no resolvable entry:
       jump to the module file for a parsed require/open path;
       otherwise, look up the token under the cursor in the in-scope
       symbol table. This can resolve symbols in text not reached by
       parsing (e.g. during editing or after a parse error). *)
    let def_fallback () =
      match RangeMap.find pt doc.module_path_map with
      | Some (_, path) ->
        let file = Library.(file_of_path path ^ lp_src_extension) in
        mk_definfo file (Pos.file_start file)
      | None ->
        match token_at_pos doc ln pos with
        | None ->
          LIO.log_error "do_definition" "no symbol at point"; `Null
        | Some tok ->
          match Extra.StrMap.find_opt tok (Pure.get_symbols ss) with
          | Some s -> definfo_of_sym s
          | None ->
            LIO.log_error "do_definition" "no symbol at point"; `Null
    in
    let sym_info =
      match get_symbol pt doc.map with
      | None -> def_fallback ()
      | Some (qid, _) ->
        LIO.log_error "do_definition" (snd qid);
        match Pure.find_sym ss qid with
         | Some s -> definfo_of_sym s
         | None when fst qid = [] -> def_fallback ()
         | None -> `Null
    in
    let msg = LSP.mk_reply ~id ~result:sym_info in
    LIO.send_json ofmt msg

let hover_symInfo ofmt ~id params =
  let _, _, doc = grab_doc params in
  let ln, pos = get_textPosition params in
  let pt = Range.make_point (ln + 1) pos in
  LIO.log_error "hover_symInfo" (Range.point_to_string pt);

  let send_null () =
    LIO.send_json ofmt (LSP.mk_reply ~id ~result:`Null)
  in

  try
    let ss = match doc.final with
      | Some ss -> ss
      | None ->
        raise (Error.fatal_no_pos "Final state is missing: the document \
                                   was never successfully loaded") in
    (* Not just [restore_time]: hover prints types, and the printer's
       signature state ([Print.sig_state]) is a plain ref that time
       restoration does not cover — without this, types would render
       with whichever document's notations were installed last. *)
    Pure.set_print_state ss;

    let send_type_hover ?range sym =
      let sym_type = Format.asprintf "%a" Core.Print.sym_type sym in
      let fields = ["contents", `String sym_type] in
      let fields = match range with
        | Some r -> fields @ ["range", LSP.mk_range_of_interval r]
        | None -> fields
      in
      LIO.send_json ofmt (LSP.mk_reply ~id ~result:(`Assoc fields))
    in
    let send_contents s =
      LIO.send_json ofmt
        (LSP.mk_reply ~id ~result:(`Assoc ["contents", `String s]))
    in
    (* Token-based fallback, tried when the identifier RangeMap has no
       resolvable entry at the cursor: tactic keywords (inside proofs)
       and hypotheses of the focused goal, then command keywords and
       modifiers, then in-scope symbols. Text-based, so it also covers
       regions the checker never reached (mid-edit text, code past a
       parse error). *)
    let hover_fallback () =
      match token_at_pos doc ln pos with
      | None -> send_null ()
      | Some tok ->
        let in_proof = in_proof_at doc ln pos in
        match (if in_proof then tactic_doc tok else None) with
        | Some d -> send_contents d
        | None ->
          match
            (if in_proof then
               List.assoc_opt tok (hyps_at_cursor doc ln pos)
             else None)
          with
          | Some htype -> send_contents htype
          | None ->
            match keyword_doc tok with
            | Some d -> send_contents d
            | None ->
              match Extra.StrMap.find_opt tok (Pure.get_symbols ss) with
              | Some sym when sym.Term.sym_path <> Sign.Ghost.path ->
                send_type_hover sym
              | _ -> send_null ()
    in
    match get_symbol pt doc.map with
    | Some (qid, range) ->
      (match Pure.find_sym ss qid with
       | Some sym -> send_type_hover ~range sym
       (* Unresolvable unqualified identifier: typically a proof-local
          name (hypothesis) — try the fallback chain. *)
       | None when fst qid = [] -> hover_fallback ()
       | None -> send_null ())
    | None -> hover_fallback ()
  with e ->
    LIO.log_error "hover_symInfo" (Printexc.to_string e);
    send_null ()

let notify_fatal_error msg exn =
  Lsp_io.notify_failure
    (Printf.sprintf
       "fatal error: %s\nuncaught exception: %s\nbacktrace:\n%s"
       msg (Printexc.to_string exn) (Printexc.get_backtrace()))

(** [protect_dispatch fct_name fct params] runs function [fct] on parameters
    [params] handling exceptions if any by notifying the user with appropriate
    message and exception details. *)
let protect_dispatch fct_name fct params =
  try fct params
  with exn ->
    notify_fatal_error
      (Printf.sprintf "function %s terminated unexpectedly" fct_name) exn;
    F.pp_print_flush !LIO.debug_fmt ()

(* XXX: We could split requests and notifications but with the OCaml
   threading model there is not a lot of difference yet; something to
   think for the future. *)
let dispatch_message ofmt dict =
  (* The "id" member is kept verbatim (JSON-RPC ids may be numbers or
     strings) and echoed back as-is in replies. *)
  let id     = Option.get `Null (List.assoc_opt "id" dict) in
  let params = odict_field "params" dict in
  match string_field "method" dict with
  (* Requests *)
  | "initialize" ->
    do_initialize ofmt ~id params

  | "shutdown" ->
    do_shutdown ofmt ~id

  (* Symbols in the document *)
  | "textDocument/documentSymbol" ->
    (* XXX to investigate *)
    protect_dispatch "do_symbols"
      (do_symbols ofmt ~id) params

  | "textDocument/hover" ->
    (try hover_symInfo ofmt ~id params
     with _ -> LIO.send_json ofmt (LSP.mk_reply ~id ~result:`Null))

  | "textDocument/definition" ->
    (try do_definition ofmt ~id params
     with _ -> LIO.send_json ofmt (LSP.mk_reply ~id ~result:`Null))

  | "proof/goals" ->
    do_goals ofmt ~id params

  (* Notifications *)
  | "textDocument/didOpen" ->
    protect_dispatch "didOpen"
      (do_open ofmt) params

  | "textDocument/didChange" ->
    protect_dispatch "didChange"
      (do_change ofmt) params

  | "textDocument/didClose" ->
    protect_dispatch "didClose"
      (do_close ofmt) params

  | "exit" ->
    exit 0

  (* NOOPs *)
  | "initialized" ->
    ()
  | msg ->
    (* Requests carry an id; notifications don't. For requests we must
       reply with JSON-RPC MethodNotFound so the client doesn't wait
       forever. Notifications get logged and dropped, matching the
       spec's "no response" rule. *)
    LIO.log_error "no_handler" msg;
    if List.mem_assoc "id" dict then
      LIO.send_json ofmt
        (LSP.mk_error_reply ~id ~code:(-32601)
           ~msg:("Method not found: " ^ msg))

let process_input ofmt (com : J.t) =
  try dispatch_message ofmt (U.to_assoc com)
  with
  | U.Type_error (msg, obj) ->
    LIO.log_object msg obj
  | Not_found ->
    let bt = Printexc.get_backtrace () in
    LIO.log_error "process_input" "Document not found!";
    LIO.log_error "[BT]" bt;
  | exn ->
    notify_fatal_error "dispatch_message terminated unexpectedly" exn;
    (* Send a null reply so the client doesn't hang. Requests carry an
       "id" field; note that id 0 is a valid request id (Zed numbers
       its first request 0), so key on the field's presence. *)
    let dict = U.to_assoc com in
    match List.assoc_opt "id" dict with
    | Some id -> LIO.send_json ofmt (LSP.mk_reply ~id ~result:`Null)
    | None -> ()

let main std log_file =
  Printexc.record_backtrace true;
  LSP.std_protocol := std;
  let oc = F.std_formatter in
  let debug_oc = open_out_gen [Open_append;Open_creat] 511 log_file in
  LIO.debug_fmt := F.formatter_of_out_channel debug_oc;
  (* XXX: Capture better / per sentence. *)
  let lp_fmt = F.formatter_of_buffer Lp_doc.lp_logger in
  Console.out_fmt := lp_fmt;
  Error.err_fmt := lp_fmt;
  (* Editors display the proof state themselves, so do not attach it to
     tactic failures. *)
  Handle.Proof.state_on_error := false;
  let rec loop () =
    let com = LIO.read_request stdin in
    LIO.log_object "read" com;
    process_input oc com;
    F.pp_print_flush lp_fmt ();
    loop ()
  in
  try loop ()
  with
  | End_of_file ->
    LIO.log_error "main" "Connection closed by client. Stoping the server"
  | exn ->
    notify_fatal_error "server crashed unexpectedly" exn;
    F.pp_print_flush !LIO.debug_fmt ();
    flush_all ();
    close_out debug_oc

let default_log_file : string = "/tmp/lambdapi_lsp_log.txt"
