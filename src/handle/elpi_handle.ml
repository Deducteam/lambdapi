(** functions to call the typeclass instance compiler and typeclass solver
    from tcsolver.elpi. *)
open Elpi.API
open Core
open Elpi_lambdapi

(** Typeclasses are stored in the signature state, so make it available
    in the Elpi state to allow to read them *)
let ss_component : Sig_state.t State.component =
  State.declare_component ~name:"elpi:ss"
    ~pp:(fun _fmt _ -> ()) ~init:(fun () -> Sig_state.dummy)
    ~start:(fun x -> x) ()

(** Allow elpi access to the position it is called at, so it can raise
    warnings or errors *)
let pos_component : Common.Pos.popt State.component =
  State.declare_component ~name:"elpi:pos"
    ~pp:Common.Pos.pp ~init:(fun () -> None) ~start:(fun x -> x) ()

(* The following allow to quote lambdapi terms in elpi *)

(** Similar to [embed_term] but returns an Elpi.API.Ast.Term.t,
    whatever the difference might be *)
let embed_qterm
  : language:Elpi.API.Ast.Scope.language -> loc:Ast.Loc.t -> Data.state ->
    Term.term -> Elpi.API.Ast.Term.t =
  fun ~language ~loc st t ->
  let open Ast.Term in
  let open Term in
  let rec aux t =
    match Term.unfold t with
    | Vari v ->
        mkBound ~language ~loc (Ast.Name.from_string (uniq_name v))
    | Type -> mkGlobal ~loc typec
    | Kind -> mkGlobal ~loc kindc
    | Symb s ->
        let s = csym.RawOpaqueData.cino s in
        mkAppGlobal ~loc ~hdloc:loc symc (mkOpaque ~loc s) []
    | Prod (src, tgt) ->
        let src = aux src in
        let v,tgt = unbind tgt in
        let tgt = aux tgt in
        mkAppGlobal ~loc ~hdloc:loc prodc src
          [mkLam ~loc
            (Some((Ast.Name.from_string (uniq_name v),loc,language))) tgt]
    | Abst (ty, body) ->
        let src = aux ty in
        let v,tgt = unbind body in
        let tgt = aux tgt in
        mkAppGlobal ~loc ~hdloc:loc abstc src
          [mkLam ~loc
            (Some((Ast.Name.from_string (uniq_name v),loc,language))) tgt]
    | Appl (hd, arg) ->
        let hd = aux hd in
        let arg = aux arg in
        mkAppGlobal ~loc ~hdloc:loc applc hd [arg]
    | Meta _ -> assert false
    | Plac _ -> mkDiscard ~loc
    | Patt(_,name,_) ->
      Quotation.elpi ~language:Quotation.elpi_language st loc name
    | Wild   -> Common.Error.fatal (Some (Loc.to_pos loc))
                "embed_qterm: Wild not implemented"
    | TRef _ -> Common.Error.fatal (Some (Loc.to_pos loc))
                "embed_qterm: TRef not implemented"
    | LLet _ -> Common.Error.fatal (Some (Loc.to_pos loc))
                "embed_qterm: LLet not implemented"
    | Bvar _ -> Common.Error.fatal (Some (Loc.to_pos loc))
                "embed_qterm: Bvar not implemented"
  in
  aux t

let lpq : Quotation.quotation = fun ~language st loc text ->
  let open Parsing in
  let ast = Parser.Lp.parse_string loc.source_name ("type " ^ text ^ ";") in
  match ast |> Stream.next |> fun x -> x.Common.Pos.elt with
  | Syntax.P_query { Common.Pos.elt = Syntax.P_query_infer(t,_); _ } ->
      (*Printf.eprintf "Q %s\n" text;*)
      let ss = State.get ss_component st in
      let t = Scope.scope_term ~patt:true false ss [] t in
      embed_qterm ~language ~loc st t
  | _ -> assert false

let () = Quotation.set_default_quotation lpq

let goal_constructors = Sym_decl.init()

(** Elpi constant, constructor for the goal type
    holding a type and a fodder term of that type. *)
let goalc = Sym_decl.add "goal" goal_constructors

(** Elpi constant, constructor for the sealed-goal type of
    goals with a context *)
let nablac = Sym_decl.add "nabla" goal_constructors

(** Elpi constant, constructor for the sealed-goal type of
    goals with a context *)
let sealc = Sym_decl.add "seal" goal_constructors

(** [embed_goal pos ~depth st m] translates the Lambdapi type of the
    metavariable [m] to an Elpi term of type [goal], returning the updated
    Elpi state [st], the translated Elpi term and an
    (I believe necessarily empty) list of conversion goals. *)
let embed_goal : Common.Pos.popt -> Term.meta Conversion.embedding =
  fun pos ~depth st m ->
  let open Term in let open RawData in
  let ty = Timed.(!(m.meta_type)) in
  let rec aux ~depth st (c,i,args) ty =
    let nabla dom def b =
      let st, dom, gls = embed_term ~ctx:c pos ~depth st dom in
      let x,b,c = Ctxt.unbind ~keep:true c depth def b in
      let st, g, gls1 =
        aux ~depth:(depth+1) st
          (c,i,x::args) b in
      st, mkApp nablac dom [mkLam g], gls @ gls1
    in
    match unfold ty with
    | Prod (dom,b) -> nabla dom None b
    | LLet (dom,def,b) ->
      (* The definition is not visible in Elpi. *)
      nabla dom (Some def) b
    | _ ->
       let st, ty, gls = embed_term ~ctx:c pos ~depth st ty in
       let args = List.rev args |> List.map Term.mk_Vari in
       let args1,args2 = Lplib.List.cut args (i.Term.meta_arity) in
       let m = Term.add_args (mk_Meta (i, args1 |> Array.of_list)) args2 in
       let st, i, gls1 = embed_term ~ctx:c pos ~depth st m in
       st, mkApp sealc (mkApp goalc ty [i]) [], gls @ gls1
  in
  aux ~depth st ([],m,[]) ty

(** Conversion of goal metavariables between Lambdapi and Elpi.
    It currently only allows to go from lp to elpi, as its readback
    function is not implemented *)
let goal : Term.meta Conversion.t = {
  Conversion.embed = embed_goal None;
  readback = (fun ~depth:_ _ _ -> assert false);
  pp_doc = (fun fmt _ -> Format.fprintf fmt {|
data sealed-goal.
symb nabla : term -> (term -> sealed-goal) -> sealed-goal = "lp.0".
symb seal  : goal -> sealed-goal = "lp.0".

data goal.
symb goal  : term -> term -> goal = "lp.0".
  |});
  pp = Print.meta;
  ty = Conversion.TyName "sealed-goal";
  constants = Sym_decl.content goal_constructors
}

let pp2string pp x =
  let b = Buffer.create 80 in
  let fmt = Format.formatter_of_buffer b in
  Format.pp_set_margin fmt 80;
  Format.fprintf fmt "%a%!" pp x;
  Buffer.contents b

(** Elpi constant for the type class solver function [msolve]
    from tcsolver.elpi *)
let msolvec = RawData.Constants.declare_global_symbol "msolve"

(** Elpi constant for the type class instance compiler function [compile]
    from tcsolver.elpi *)
let compilec = RawData.Constants.declare_global_symbol "compile"

(** APIs (data types and predicates) exposed to Elpi.
    If changed, documentation must be updated using the
    document function. *)
let lambdapi_builtin_declarations : BuiltIn.declaration list =
  let open BuiltIn in
  let open BuiltInPredicate in
  let open BuiltInData in
  let open BuiltInPredicate.Notation in
  let open ContextualConversion in
[
  LPDoc "---- Lambdapi datatypes ----";

  MLData sym;
  MLData term;
  MLData goal;
  MLConstants [msolvec;compilec];

  LPCode
{|%tries to compile a symbol's type into a typeclass instance rule
pred compile i:symbol o:prop.

%calls the typeclass solver on a list of goals,
%instantiating elpi variables associated with them in the process
pred msolve i:list sealed-goal.|};

  LPDoc "---- Builtin predicates ----";

  MLCode(Pred("lp.sig",
    In(sym,"S",
    Out(term,"T",
    Easy "Gives the type of a symbol")),
    (fun s _ ~depth:_ -> !: (Timed.(!) s.Term.sym_type))),
    DocAbove);

  MLCode(Pred("lp.wrn",
    VariadicIn(unit_ctx, !> any, "Prints a generic warning message"),
  (fun args ~depth _hyps _constraints state ->
     let pp = RawPp.term depth in
     let pos = State.get pos_component state in
     Common.Error.wrn WElpi pos "%a" (RawPp.list ~boxed:true pp " ") args;
     state, (), []
     )),
  DocAbove);

  MLCode(Pred("lp.error",
    VariadicIn(unit_ctx, !> any, "Prints and *aborts* the program." ^
    " It is a fatal error for Elpi and Lambdapi"),
  (fun args ~depth _hyps _constraints state ->
     let pp = RawPp.term depth in
     let pos = State.get pos_component state in
     Common.Error.fatal pos "%s"
       (pp2string (RawPp.list ~boxed:true pp " ") args)
     )),
  DocAbove);

  MLCode(Pred("lp.tc?",
    In(sym,"S",
    Read (ContextualConversion.unit_ctx, "Tells if S is a type class")),
    (fun sym ~depth:_ _ _ state ->
      let s = State.get ss_component state in
      if (s.Sig_state.active_tc |> Term.SymSet.mem sym) then ()
      else raise No_clause)),
    DocAbove);

  MLCode(Pred("lp.snf",
    In(term,"X",
    Out(term,"SX",
    Read (ContextualConversion.unit_ctx, "SX is the snf of X"))),
    (fun t _ ~depth:_ _ _ _ ->
      !: (Eval.snf ~tags:[NoExpand] [] t))),
    DocAbove);

  MLCode(Pred("lp.eq_modulo",
    In(term,"X",
    In(term,"Y",
    Read (ContextualConversion.unit_ctx, "X = Y upto rewrite"))),
    (fun x y ~depth:_ _ _ _ ->
      if Eval.pure_eq_modulo [] x y then () else raise No_clause)),
    DocAbove);

  MLCode(Pred("lp.unif",
    In(term,"X",
    In(term,"Y",
    Read (ContextualConversion.unit_ctx, "unify X with Y"))),
    (fun x y ~depth:_ _ _ state ->
      let problem = State.get pb state in
      let open Timed in
      assert (List.length !problem.Term.unsolved = 0);
      problem := Term.{ !problem with to_solve =
        ([],x,y)::!problem.to_solve } ;
      if Unif.solve_noexn problem then begin
        assert (List.length !problem.Term.unsolved = 0);
        ()
      end else raise No_clause)),
    DocAbove);

  MLCode(Pred("lp.term->string",
    In(term,"T",
    Out(string,"S",
    Easy "Pretty prints a term T to the string S")),
    (fun t _ ~depth:_ -> !: (Format.asprintf "%a" Print.term t))),
    DocAbove);

  LPDoc "---- Elpi predicates ----";

] @ Elpi.Builtin.std_declarations

(** Path to the resources directory containing Elpi files (from dune-site) *)
let elpi_path =
  try List.hd Resources.Mysites.Sites.resources
  with Failure _ -> Common.Error.fatal_no_pos "path to elpi files not found"

(** File containing elpi builtin declarations. *)
let lambdapi_builtins = BuiltIn.declare ~file_name:"lambdapi-builtins.elpi"
  lambdapi_builtin_declarations

(** Run during dune build, generates the documentation of
    available builtin elpi symbols in doc/elpi/lambdapi-builtins.elpi. *)
let document_builtins() =
  BuiltIn.document_file ~header:"% automatically generated" lambdapi_builtins

(** The runtime of Elpi (we need only one I guess) *)
let elpi = ref None

(** Initialises Elpi *)
let init () =
  Elpi.Builtin.set_runtime_warn (fun ?loc ~id s ->
    let pos = Option.map Loc.to_pos loc in
    match id with
    | Error.UndeclaredGlobal -> Common.Error.fatal pos "Elpi Error: %s" s
    | _ -> Common.Error.wrn WElpi pos "%s" s);
  let e = Setup.init
    ~builtins:[lambdapi_builtins]
    ~file_resolver:(Parse.std_resolver ~paths:[elpi_path] ()) () in
  elpi := Some e

(** Sanity check + returns the Elpi setup *)
let ensure_initialized () =
  match !elpi with
  | None -> init (); Option.get !elpi
  | Some e -> e

(** The compiled content of tcsolver.elpi *)
let tc_solver_prog =
  try (
  let elpi = ensure_initialized() in
  let file = "tcsolver.elpi" in
  let ast = ElpiError.handle (Parse.program ~elpi file) in
  let flags = {Elpi.API.Compile.default_flags with max_errors=max_int} in
  match ElpiError.handle (Elpi.API.Compile.scope_ast ~flags ~elpi ast) with
  | [ x ] ->
    let base = Elpi.API.Compile.(empty_base ~elpi) in
    let unit =
      ElpiError.handle (Elpi.API.Compile.unit ~flags ~elpi ~base x)
    in ElpiError.handle (Elpi.API.Compile.extend ~flags ~base unit)
  | _ -> Common.Error.fatal_no_pos "elpi: accumulate not supported")
  with
  | Elpi.API.Parse.ParseError(loc,msg) ->
    Common.Error.fatal (Some (Loc.to_pos loc)) "%s" msg
  | Elpi.API.Error.ElpiError{component; loc; message} ->
    Common.Error.fatal (Option.map Loc.to_pos loc) "Elpi %s error: %s"
      component message

(** If the head symbol of the conclusion of the type of [sym] is a typeclass
    in [ss], [add_tc_instance ss pos sym prog] compiles and adds a rule to
    the tc solver program [prog] declaring [sym] as an instance of that
    class. Newer rules are tried first. *)
let add_tc_instance : Sig_state.t -> Common.Pos.popt -> Term.sym ->
  Elpi.API.Compile.program -> Elpi.API.Compile.program =
  fun ss pos sym base ->
  let query st =
    let open Elpi.API.RawData in
    let st = State.set ss_component st ss in
    let st = State.set pos_component st pos in
    let st, v = Elpi.API.FlexibleData.Elpi.make ~name:"Result" st in
    let v = mkUnifVar v ~args:[] st in
    let st, arg, gls = Elpi_lambdapi.sym.Conversion.embed ~depth:0 st sym in
    st, mkAppGlobal compilec arg [v], gls in
  let query = ElpiError.compile_raw_term tc_solver_prog query in
  match Execute.once (Elpi.API.Compile.optimize query) with
  | Execute.Success { pp_ctx; assignments; _} ->
      let arg1 = Elpi.API.Setup.StrMap.find "Result" assignments in
      let loc : Ast.Loc.t = Loc.of_popt pos in
      let ast = Elpi.API.Utils.clause_of_term ~pp_ctx
        ~graft:(`After,"tc-inst") ~depth:0 loc arg1
      in
      let flags = Elpi.API.Compile.default_flags in
      let elpi = ensure_initialized() in
      begin match ElpiError.handle
        (Elpi.API.Compile.scope_ast ~flags ~elpi ast) with
      | [ x ] ->
        let unit =
          ElpiError.handle (Elpi.API.Compile.unit ~flags ~elpi ~base x)
        in ElpiError.handle (Elpi.API.Compile.extend ~flags ~base unit)
      | _ -> Common.Error.fatal pos "elpi: accumulate not supported"
      end
  | Failure -> Common.Error.fatal pos "elpi: failure in add_instance"
  | NoMoreSteps -> assert false

(* we set the state, Elpi.API.Query lacks this function *)
(** [solve_with_tc ctx ss pos p] tries to solve problem [p]
    by repeatedly calling {!val:Unif.solve_noexn} and the
    typeclass solver from tcsolver.elpi until no progress can
    be made. It returns [false] if it finds a constraint it
    cannot satisfy. [ctx] holds the problem's context. *)
let solve_with_tc : Term.ctxt -> Sig_state.t ->
  Common.Pos.popt -> Term.problem -> bool =
  fun ctx ss pos p ->
    let open Timed in
    let open Term in
    let res = ref true in
    let continue = ref true in
    while !continue && !res do
    continue := false;
    if not (Unif.solve_noexn p) then res := false else begin
      let ms = !p.metas in
      let rec is_applied_tc t = match unfold t with
        | Appl(t,_) -> is_applied_tc t
        | Symb s -> SymSet.mem s ss.active_tc
        | _ -> false
      in
      let rec concl_is_tc t = match unfold t with
        | Prod(_,rest) | LLet(_,_,rest) ->
            let (_,t) = unbind rest in concl_is_tc t
        | _ ->  is_applied_tc t
      in
      let is_tc_goal m = concl_is_tc !(m.meta_type) in
      let tc = List.filter is_tc_goal (MetaSet.elements ms) in
      if tc == [] then () else
      let query st =
        let open Elpi.API.RawData in
        let st = State.set ss_component st ss in
        let st = State.set pos_component st pos in
        let st, arg, gls =
          Elpi.API.Utils.map_acc (embed_goal ~depth:0 pos) st tc in
        st, mkAppGlobalL msolvec [Elpi.API.Utils.list_to_lp_list arg], gls in
      let query =
        ElpiError.compile_raw_term (Sig_state.get_solver ss) query
      in set_elpi_trace();
      match Execute.once (Elpi.API.Compile.optimize query) with
      | Execute.Success { Data.state; pp_ctx; _} ->
          let _ = readback_assignments ~pp_ctx pos state in
          let instantiate_meta m =
            match !(m.Term.meta_value) with
            | Some b ->
              let vs = Array.map (fun s -> mk_Vari (new_var s))
                (mbinder_names b)
              in
              let res = msubst b vs in
              let c = ref ctx in
              let ty = Array.fold_left (fun ty v ->
                let vty, def, b =
                  match unfold ty with
                  | Prod(vty,b) -> vty, None, b
                  | LLet(vty,def,b) -> vty, Some def, b
                  | _ -> assert false
                in
                c := begin match v with
                  | Vari v -> (v,vty,def)::!c
                  | _ -> assert false end;
                subst b v) !(m.meta_type) vs
              in
              if Unif.instantiate p !c m vs res
              then continue := true
              else Common.Error.fatal pos
                "Typeclass solver error: %s %a with %a"
                "couldn't instanciate meta of type"
                Print.term ty Print.term res
            | _ -> ()
          in
          Term.MetaSet.iter instantiate_meta ms;
      | Failure -> Common.Error.fatal pos "elpi: typeclass solver failure"
      | NoMoreSteps -> assert false
    end done;
  !res

module Sig_state = struct
  let dummy = Sig_state.of_solver tc_solver_prog add_tc_instance
  let of_sign s =
    Sig_state.of_sign_and_solver s tc_solver_prog add_tc_instance
end
