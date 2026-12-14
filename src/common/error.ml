(** Warnings and errors. *)

open Lplib open Base open Extra

(** [err_fmt] warning/error output formatter. *)
let err_fmt = Stdlib.ref Format.err_formatter

(** Warnings. **)
type wrn = WElpi | WIdx | WDk | WPat | WLet | WRocq | WLean | WLCR | WUnif
         | WAx | WLp | WAbort | WAdmit | WLong

let warnings =
  [ 0, WElpi, "Elpi"
  ; 1, WIdx, "Indexation"
  ; 2, WDk, "Dedukti parsing"
  ; 3, WPat, "Useless pattern or variable name"
  ; 4, WLet, "Useless let"
  ; 5, WRocq, "Rocq export"
  ; 6, WLean, "Lean export"
  ; 7, WLCR, "Critical pairs"
  ; 8, WUnif, "Unsolved unification constraints"
  ; 9, WAx, "Generated axioms"
  ; 10, WLp, "Module having both a dk and a lp file"
  ; 11, WAbort, "Aborted proof"
  ; 12, WAdmit, "Admitted proof"
  ; 13, WLong, "Command taking too long time"
  ]

module Wrn = struct type t = wrn let compare = Stdlib.compare end
module WrnSet = Set.Make(Wrn)

let all_warnings =
  List.fold_left (fun acc (_,w,_) -> WrnSet.add w acc) WrnSet.empty warnings

let default_warnings = all_warnings

let active_warnings = Stdlib.ref all_warnings

let print_warnings =
  let print_wrn(k,_,s) = Printf.sprintf "\n  %2d: %s" k s in
  String.concat "" (List.map print_wrn warnings)

(** [wrn k popt fmt] prints a yellow warning message with format [fmt], if [k]
    is active. The output is prefixed with [popt], postfixed with a newline,
    and flushed. *)
let wrn : wrn -> Pos.popt -> 'a outfmt -> 'a = fun w pos fmt ->
  Color.update_with_color !err_fmt;
  let out = if WrnSet.mem w !active_warnings then out else Format.ifprintf in
  let fmt = Color.yel (fmt ^^ "@.") in
  match pos with
  | None   -> out !err_fmt fmt
  | Some _ -> out !err_fmt (Color.yel "[%a] " ^^ fmt) Pos.pp pos

(** [no_wrn f x] disables warnings before executing [f x] and then restores
    the initial state of warnings. The result of [f x] is returned. *)
let no_wrn : ('a -> 'b) -> 'a -> 'b = fun f x ->
  if WrnSet.is_empty !active_warnings then f x
  else begin
    let w = !active_warnings in
    active_warnings := WrnSet.empty;
    try let res = f x in active_warnings := w; res
    with e -> active_warnings := w; raise e
  end

(** Exception raised in case of failure. Note that we use an optional optional
    source position. [None] is used on errors that are independent from source
    code position (e.g., errors related to command-line arguments parsing). In
    cases where positions are expected [Some None] is used to indicate the
    absence of a position. This may happen when terms are generated (e.g., by
    a form of desugaring). The last argument is used to provide an optional
    description of the error, displayed differently from the error itself. *)
exception Fatal of Pos.popt option * string * string

(** [fatal_msg fmt] may be called an arbitrary number of times to build up the
    error message of the [fatal] or [fatal_no_pos] functions prior to  calling
    them. Note that the messages are stored in a buffer that is flushed by the
    [fatal] or [fatal_no_pos] function. Hence, they must be called. *)
let fatal_msg : 'a outfmt -> 'a =
  fun fmt -> out Format.str_formatter fmt

(** [fatal popt fmt] raises the [Fatal(popt,msg,err_desc)] exception, in which
    [msg] is built from the format [fmt] (provided the necessary arguments).
    [err_desc] continues the error message and is printed in normal format
    instead of red color. *)
let fatal : Pos.popt -> ?err_desc:string -> ('a,'b) koutfmt -> 'a =
  fun pos ?(err_desc="") fmt ->
  let cont _ =
    raise (Fatal(Some(pos), Format.flush_str_formatter (), err_desc)) in
  Format.kfprintf cont Format.str_formatter fmt

(** [fatal_no_pos fmt] is similar to [fatal _ fmt], but it is used to raise an
    error that has no precise attached source code position. *)
let fatal_no_pos : ?err_desc:string -> ('a,'b) koutfmt -> 'a =
  fun ?(err_desc="") fmt ->
    let cont _ =
      raise (Fatal(None, Format.flush_str_formatter (), err_desc)) in
    Format.kfprintf cont Format.str_formatter fmt

let fatal_optional_position = function
  | None -> fatal_no_pos
  | Some p -> fatal p

let parse_warnings s =
  let parse_wrn s =
    if s = "" then raise Exit
    else match s.[0] with
      | '+' | '-' ->
        begin
          match int_of_string_opt (String.sub s 1 (String.length s - 1)) with
          | None -> raise Exit
          | Some k ->
            match List.find_opt (fun (k',_,_) -> k'=k) warnings with
            | None -> raise Exit
            | Some(_,w,_) ->
              if s.[0]='+' then
                active_warnings := WrnSet.add w !active_warnings
              else active_warnings := WrnSet.remove w !active_warnings
        end
      | _ -> raise Exit
  in
  try List.iter parse_wrn (String.split_on_char ',' s)
  with Exit -> fatal_no_pos "Invalid warning specification."
