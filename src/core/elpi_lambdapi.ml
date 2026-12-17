(** Tools to have Lambdapi interact with Elpi, including converting
    Lambdapi terms to and back from Elpi terms using a HOAS. *)
open Elpi.API

module Elpi_AUX = struct
  (** [array_map_fold f st a] is similar to [Array.map f a] but also
      using and updating the state [st] for each call to [f] *)
  let array_map_fold f st a =
    let len = Array.length a in
    let st = ref st in
    let b = Array.make len RawData.mkNil in
    for i = 0 to len-1 do
      let st', x = f !st a.(i) in
      st := st';
      b.(i) <- x
    done;
    !st, b

  (** [list_map_fold f st a] is similar to [List.map f a] but also using
      and updating the state [st] for each call to [f] *)
  let list_map_fold f s l =
    let f st x = let st, x = f st x in st, x, [] in
    let s, l, _ = Utils.map_acc f s l in
    s, l
end

module Sym_decl = struct
  type t = Data.constant list ref
  let content (decl : t) : Data.constant list = !decl

  (** [Sym_decl.init_decl()] Initializes a list of elpi declarations
      which can then be accumulated with {!term:Symb.add} *)
  let init() : t = ref []

  (** Elpi variant used to identify lambdapi symbol declarations *)
  let variant = "lp.0"

  (** [Sym_decl.single_decl s] declares a new Elpi symbol name [s] then
      returns it. *)
  let single_decl s = RawData.Constants.declare_global_symbol ~variant s

  (** [Sym_decl.add symb decl] declares a new Elpi symbol named [symb],
      adds it to the list of declarations [decl], then returns
      the new symbol. *)
  let add symb (decl : t) : Data.constant =
    let res = single_decl symb in decl := !decl @ [res]; res
end

(** Tools to convert pos/locs to allow Elpi and Lambdapi to raise errors
    about each other's files. *)
module Loc = struct
  open Ast.Loc open Common.Pos

  (** [Loc.of_pos pos] translates the Lambdapi position [pos] to Elpi *)
  let of_pos = function {fname; start_line; start_col; _} ->
    {
      source_name =
        (match fname with None -> "(.)" | Some x -> x);
      source_start = 0;
      source_stop = 0;
      line = start_line;
      line_starts_at = start_col;
      client_payload = None;
    }

  (** [Loc.of_popt pos] translates the optional Lambdapi position [pos]
      to Elpi *)
  let of_popt = function
    | None -> initial "(lambdapi)"
    | Some x -> of_pos x

  (** [Loc.to_pos loc] Translates an the Elpi localisation [loc] to
      Lambdapi *)
  let to_pos {Ast.Loc.source_name; source_start; source_stop;
    line; line_starts_at; _} =
  { Common.Pos.fname = Some (source_name)
  ; start_line       = line
  ; start_col        = line_starts_at
  ; start_offset     = 0
  ; end_line         = line
  ; end_col          = line_starts_at + source_stop - source_start
  ; end_offset       = 0
  }
end

module ElpiError = struct
  (** [ElpiError.raise err] raises Elpi error [err] in Lambdapi. *)
  let raise {Error.component; loc; message} =
    Common.Error.fatal (Option.map Loc.to_pos loc) "Elpi %s error: %s"
      component message

  (** [ElpiError.raise_all errors] raises a Lambdapi error containing
      every error message in the list [errirs] *)
  let rec raise_all errors = match errors with
  | [] -> ()
  | [final_error] -> raise final_error
  | {Error.component; message; _}::rest ->
    Common.Error.fatal_msg "Elpi %s error: %s" component message;
    raise_all rest

  (** [ElpiError.raise_warning wrn] raises Elpi warning [wrn] in Lambdapi. *)
  let raise_warning {Error.warning_id ; warning = {component; loc; message}} =
    let warning_str = match warning_id with
    | LinearVariable -> "Linear Variable"
    | UndeclaredGlobal -> "Undeclared Global"
    | FlexClause -> "Flex Clause"
    | ImplicationPrecedence -> "Implication Precedence"
    | NestedAccumulate -> "Nested Accumulate"
    in Common.Error.wrn WElpi (Option.map Loc.to_pos loc)
      "Elpi %s warning (%s): %s" component warning_str message

  (** Elpi functions (since 4.0) return a result along with warnings
      and errors encountered. [ElpiError.handle (res,errs,wrns)] raises all
      warnings and errors (if any) before returning res if there
      was no error. *)
  let handle (res, errors, warnings) =
    List.iter raise_warning warnings;
    raise_all errors;
    res

  (** Calls {!term:Elpi.API.RawQuery.compile_raw_term} and raises
      all warnings which arose before returning the result or
      raising the error that occured. *)
  let compile_raw_term prog raw_query =
    let res,warnings =
      Elpi.API.RawQuery.compile_raw_term prog raw_query
    in List.iter raise_warning warnings;
    match res with Ok query -> query | Error err -> raise err
end

(** Tools to store and read {!type:Term.sym}s in Elpi as an opaque data type
    (no syntax like int or string). APIs are provided to manipulate symbols,
    eg get their type *)
let (csym, sym) : Term.sym RawOpaqueData.cdata * Term.sym Conversion.t =
  RawOpaqueData.declare {
  OpaqueData.name = "symbol";
  doc = "A symbol";
  pp = Print.sym;
  compare = Term.Sym.compare;
  hash = Hashtbl.hash;
  hconsed = false;
  constants = [];
}

(** Waiting for a ppx to do all the work for us, we code by hand the
    conversion of Terms.term *)

(* Allocate Elpi symbols for the term constructors (type and kind are Elpi
   keywords, hence typ and kin) *)

let term_constructors = Sym_decl.init()

(** Elpi constant for the constructor {!term:Term.Type} *)
let typec = Sym_decl.add "typ" term_constructors

(** Elpi constant for the constructor {!term:Term.Kind} *)
let kindc = Sym_decl.add "kin" term_constructors

(** Elpi constant for the constructor {!term:Term.Symb} *)
let symc = Sym_decl.add "sym" term_constructors

(** Elpi constant for the constructor {!term:Term.Prod} *)
let prodc = Sym_decl.add "prod" term_constructors

(** Elpi constant for the constructor {!term:Term.Abst} *)
let abstc = Sym_decl.add "abst" term_constructors

(** Elpi constant for the constructor {!term:Term.Appl} *)
let applc = Sym_decl.add "appl" term_constructors

(* A two way map linking Elpi's unification variable and Terms.meta.
   An instance of this map is part of the Elpi state (threaded by many
   APIs) *)
module M = struct
  type t = Term.meta
  let compare m1 m2 = Stdlib.compare m1.Term.meta_key m2.Term.meta_key
  let pp = Print.meta
  let show m = Format.asprintf "%a" pp m
end
module MM = FlexibleData.Map(M)

(** A two way map linking Elpi's unification variable and Terms.meta,
    stored in the elpi state *)
let metamap : MM.t State.component = MM.uvmap

(** Elpi state component allowing to store a Lambdapi {!type:Term.problem}. *)
let pb = State.declare_component ~name:"elpi:problem"
  ~pp:(fun fmt (p : Term.problem) ->
     Format.fprintf fmt "@[<hov 2>";
     Term.MetaSet.iter (fun m ->
       Format.fprintf fmt "%d@ " m.Term.meta_key) Timed.(! p).Term.metas;
     Format.fprintf fmt "@]";
  ) ~init:Term.new_problem ~start:(fun x -> x)
  ()

(** [embed_term ?ctx pos ~depth st t] translates the Lambdapi
    {!type:Term.term} [t] to Elpi, returning the updated Elpi state [st],
    the translated Elpi term and an (I believe necessarily empty) list of
    conversion goals. [ctx] stores a map between Lambdapi free variables and
    Elpi De Bruijn indices. *)
let embed_term : ?ctx:RawData.constant Term.actxt -> Common.Pos.popt ->
  Term.term Conversion.embedding =
  fun ?(ctx=[]) pos ~depth st t ->
  let open RawData in
  let open Term in
  let gls = ref [] in
  let call f ~depth s x =
    let s, x, g = f ~depth s x in gls := g @ !gls; s, x in
  let rec aux ~depth ctx st t =
    match Term.unfold t with
    | Vari v ->
        let d = Ctxt.type_of v ctx in
        st, mkBound d
    | Type -> st, mkGlobal typec
    | Kind -> st, mkGlobal kindc
    | Symb s ->
        let st, s = call sym.Conversion.embed ~depth st s in
        st, mkApp symc s []
    | Prod (src, tgt) ->
        let st, src = aux ~depth ctx st src in
        let _,tgt,ctx = Ctxt.unbind ~keep:true ctx depth None tgt in
        let st, tgt = aux ~depth:(depth+1) ctx st tgt in
        st, mkApp prodc src [mkLam tgt]
    | Abst (ty, body) ->
        let st, ty = aux ~depth ctx st ty in
        let _,body,ctx = Ctxt.unbind ~keep:true ctx depth None body in
        let st, body = aux ~depth:(depth+1) ctx st body in
        st, mkApp abstc ty [mkLam body]
    | Appl (hd, arg) ->
        let st, hd = aux ~depth ctx st hd in
        let st, arg = aux ~depth ctx st arg in
        st, mkApp applc hd [arg]
    | Meta (meta,args) ->
        let st, flex =
          try st, MM.elpi meta (State.get metamap st)
          with Not_found ->
            let st, flex = FlexibleData.Elpi.make st in
            State.update metamap st (MM.add flex meta), flex in
        let st, args = Elpi_AUX.array_map_fold (aux ~depth ctx) st args in
        st, mkUnifVar flex ~args:(Array.to_list args) st
    | Plac _ -> Common.Error.fatal pos "embed_term: Plac not implemented"
    | Patt _ -> Common.Error.fatal pos "embed_term: Patt not implemented"
    | Wild   -> Common.Error.fatal pos "embed_term: Wild not implemented"
    | TRef _ -> Common.Error.fatal pos "embed_term: TRef not implemented"
    | LLet(_,t,b) -> aux ~depth ctx st (subst b t)
    | Bvar _ -> Common.Error.fatal pos "embed_term: Bvar not implemented"
  in
  let st, t = aux ~depth ctx st t in
  st, t, List.rev !gls

module IntMap = Map.Make(struct type t = int let compare = compare end)

(** [readback_term_box ?pp_ctx pos ~depth st t] translates the Elpi term [t]
    back to a lambdapi term, returning the updated Elpi state [st],
    the translated Elpi term and an (I believe necessarily empty)
    list of conversion goals. *)
let readback_term_box : ?pp_ctx: Data.pretty_printer_context ->
  ?ctx : Term.var IntMap.t -> Common.Pos.popt ->
    Term.term Conversion.readback =
fun ?pp_ctx ?(ctx=IntMap.empty) pos ~depth st t ->
  let open RawData in
  let open Term in
  let gls = ref [] in
  let call f ~depth s x =
    let s, x, g = f ~depth s x in gls := g @ !gls; s, x in
  let rec aux ~depth ctx st t =
    match look ~depth t with
    | Const c when c == typec -> st, mk_Type
    | Const c when c == kindc -> st, mk_Kind
    | Const (c : constant) when c >= 0 ->
        begin try
          let v = IntMap.find c ctx in
          st, mk_Vari v
        with Not_found ->
          let elpivarname = Elpi.API.RawData.Constants.show c in
          Common.Error.wrn WElpi pos "readback_term: free_variable %i" c;
          let v = new_var elpivarname in
          st, mk_Vari v end
    | App(c,s,[]) when c == symc ->
        let st, s = call sym.Conversion.readback ~depth st s in
        st, mk_Symb s
    | App(c,ty,[bo]) when c == prodc ->
        let st, ty = aux ~depth ctx st ty in
        let st, bo = aux_lam ~depth ctx st bo in
        st, mk_Prod (ty, bo)
    | App(c,ty,[bo]) when c == abstc ->
        let st, ty = aux ~depth ctx st ty in
        let st, bo = aux_lam ~depth ctx st bo in
        st, mk_Abst (ty, bo)
    | App(c,hd,[arg]) when c == applc ->
        let st, hd = aux ~depth ctx st hd in
        let st, arg = aux ~depth ctx st arg in
        st, mk_Appl (hd, arg)
    | UnifVar(flex, args) ->
        let st, meta =
          try st, MM.host flex (State.get metamap st)
          with Not_found ->
            let st, m2 = State.update_return pb st (fun pb ->
              let m1 = LibMeta.fresh pb mk_Type 0 in
              let m2 = LibMeta.fresh pb (mk_Meta (m1,[||]))
                (List.length args) in (* empty context is surely wrong *)
              pb, m2) in
            State.update metamap st (MM.add flex m2), m2
           in
        let st, args = Elpi_AUX.list_map_fold (aux ~depth ctx) st args in
        st, mk_Meta (meta, Array.of_list args)
    | _ -> begin match pp_ctx with
      | Some pp_ctx -> Common.Error.fatal pos
        "readback term, unexpected term %a" (Pp.term pp_ctx) t
      | _ -> Common.Error.fatal pos "readback term" end
  and aux_lam ~depth ctx st t =
    match look ~depth t with
    | Lam bo ->
        let v = new_var "x" in
        let ctx = IntMap.add depth v ctx in
        let st, bo = aux ~depth:(depth+1) ctx st bo in
        st, bind_var v bo
    | _ -> begin match pp_ctx with
      | Some pp_ctx -> Common.Error.fatal pos
        "readback term, unexpected term %a" (Pp.term pp_ctx) t
      | _ -> Common.Error.fatal pos "readback term" end
  in
  let st, t = aux ~depth ctx st t in
  st, t, List.rev !gls

(** [readback_term ?pp_ctx pos ~depth st t] translates the Elpi term [t]
    back to a lambdapi term, returning the updated Elpi state [st], the
    translated Elpi term and an (I believe necessarily empty)
    list of conversion goals. *)
let readback_term ?pp_ctx pos ~depth st t =
  let st, t, gls = readback_term_box ?pp_ctx pos ~depth st t in
  st, t, gls

(** Terms.term has a HOAS *)
let term : Term.term Conversion.t = {
  Conversion.ty = Conversion.TyName "term";
  pp = Print.term;
  pp_doc = (fun fmt () -> Format.fprintf fmt {|
data term.
symb typ :  term = "lp.0".
symb kin :  term = "lp.0".
symb sym :  symbol -> term = "lp.0".
symb appl:  term -> term -> term = "lp.0".
symb abst:  term -> (term -> term) -> term = "lp.0".
symb prod:  term -> (term -> term) -> term = "lp.0".
  |});
  readback = readback_term None;
  embed = embed_term ?ctx:None None;
  constants = Sym_decl.content term_constructors
}

(** Assignments to Elpi's unification variables are a spine of lambdas
    followed by an actual term. We read them back as a {!type:Term.mbinder} *)
let readback_mbinder ?pp_ctx pos st t =
  let open RawData in
  let rec aux ~depth ctx t =
    match look ~depth t with
    | Lam bo ->
      let v = Term.new_var (Printf.sprintf "x%d" depth) in
      aux ~depth:(depth+1) (IntMap.add depth v ctx) bo
    | _ ->
        let vs = Array.init depth (fun i -> IntMap.find i ctx) in
        let st, t, _ = readback_term_box ?pp_ctx ~ctx pos ~depth st t in
        st, (Term.bind_mvar vs t)
  in
    aux ~depth:0 IntMap.empty t

(** [readback_assignments ?pp_ctx pos st] reads the terms associated to
    metavariables in the elpi state [st], translates them to Lambdapi terms
    and then intantiates the associated metavariables with these terms. *)
let readback_assignments ?pp_ctx pos st =
  let mmap = State.get metamap st in
  MM.fold (fun meta _flex body st ->
    match body with
    | None -> st
    | Some t ->
        let open Timed in
        match ! (meta.meta_value) with
        | Some _ -> assert false
        | None ->
            let st, t = readback_mbinder ?pp_ctx pos st t in
            meta.Term.meta_value := Some t;
            st
    ) mmap st

(** Flag "elpi_trace". When set on, calls to elpi will write the elpi
    trace in file /tmp/rawtrace.tmp.json *)
let trace = Common.Console.register_flag "elpi_trace" false

(** If flag "elpi_trace" is on, causes elpi to write traces in file
    /tmp/rawtrace.tmp.json *)
let set_elpi_trace () = if Timed.(!trace) then let _ = Setup.trace
  ["-trace-on";"json";"/tmp/rawtrace.tmp.json";"-trace-at";
    "1";"9999";"-trace-only";"user"] in ()
