(** Parser-level abstract syntax. *)

open Lplib open Base open Extra
open Common open Pos
open Core

(** Representation of a (located) identifier. *)
type p_ident = strloc

(** [check_notin id ids] checks that [id] does not occur in [ids]. *)
let check_notin : string -> p_ident list -> unit = fun id ->
  let rec notin = function
    | [] -> ()
    | {elt=id';pos} :: ids ->
        if id' = id then Error.fatal pos "%s already used." id
        else notin ids
  in notin

(** [check_distinct ids] checks that the elements of [ids] are pairwise
    distinct. *)
let rec check_distinct : p_ident list -> unit = function
  | [] -> ()
  | id::ids -> check_notin id.elt ids; check_distinct ids

(** [check_notin_idopts id idopts] checks that [id] does not occur in
    [idopts]. *)
let check_notin_idopts : string -> p_ident option list -> unit = fun id ->
  let rec notin = function
    | [] -> ()
    | None :: idopts -> notin idopts
    | Some {elt=id';pos} :: idopts ->
        if id' = id then Error.fatal pos "%s already used." id
        else notin idopts
  in notin

(** [check_distinct_idopts idopts] checks that the elements of [idopts] of the
    form [Some _] are pairwise distinct. *)
let rec check_distinct_idopts : p_ident option list -> unit = function
  | [] -> ()
  | None :: idopts -> check_distinct_idopts idopts
  | Some {elt=id;_} :: idopts ->
      check_notin_idopts id idopts; check_distinct_idopts idopts

(** Identifier of a metavariable. *)
type p_meta_ident = int loc

(** Representation of a module name. *)
type p_path = Path.t loc

(** Representation of a possibly qualified (and located) identifier. *)
type p_qident = Term.qident loc

(** Parser-level (located) term representation. *)
type p_term = p_term_aux loc
and p_term_aux =
  | P_Type (** TYPE constant. *)
  | P_Iden of p_qident * bool (** Identifier. The boolean indicates whether
                                 the identifier is prefixed by "@". *)
  | P_Wild (** Underscore. *)
  | P_Meta of p_meta_ident * p_term array
    (** Meta-variable with explicit substitution. *)
  | P_Patt of p_ident option * p_term array option (** Pattern. *)
  | P_Appl of p_term * p_term (** Application. *)
  | P_Arro of p_term * p_term (** Arrow. *)
  | P_Abst of p_params list * p_term (** Abstraction. *)
  | P_Prod of p_params list * p_term (** Product. *)
  | P_LLet of p_ident * p_params list * p_term option * p_term * p_term
    (** Let. *)
  | P_NLit of Path.t * string (** Integer literal. *)
  | P_SLit of string (** String literal. *)
  | P_Wrap of p_term (** Term between parentheses. *)
  | P_Expl of p_term (** Term between curly brackets. *)

(** Parser-level representation of a group of parameters. The boolean is true
    if the group is marked as implicit (i.e. between curly braces). *)
and p_params = p_ident option list * p_term option * bool

(** [nb_params ps] returns the number of parameters in a list of parameters
    [ps]. *)
let nb_params : p_params list -> int =
  List.fold_left (fun acc (ps,_,_) -> acc + List.length ps) 0

(** [get_impl_params_list l] gives the implicitness of [l]. *)
let get_impl_params_list : p_params list -> bool list =
  List.concat_map (fun (idopts, _, b) -> List.map (fun _ -> b) idopts)

(** [get_impl_term t] gives the implicitness of [t]. *)
let rec get_impl_term : p_term -> bool list = fun t -> get_impl_term_aux t.elt
and get_impl_term_aux : p_term_aux -> bool list = fun t ->
  match t with
  | P_LLet(_,_,_,_,t) -> get_impl_term t
  | P_Prod([],t) | P_Abst([],t) -> get_impl_term t
  | P_Prod((ys,_,b)::xs,t) ->
      List.map (fun _ -> b) ys @ get_impl_term_aux (P_Prod(xs,t))
  | P_Abst((ys,_,b)::xs,t) ->
      List.map (fun _ -> b) ys @ get_impl_term_aux (P_Abst(xs,t))
  | P_Arro(_,t) -> false :: get_impl_term t
  | P_Wrap(t) -> get_impl_term t
  | _ -> []

(** [p_get_args t] is like {!val:Core.Term.get_args} but on syntax-level
    terms. Note that P_Wrap's are not decomposed (important for handling infix
    symbols used in prefix notation. *)
let p_get_args : p_term -> p_term * p_term list = fun t ->
  let rec p_get_args t acc =
    match t.elt with
    | P_Appl(t, u) -> p_get_args t (u::acc)
    | _            -> t, acc
  in p_get_args t []

(** [pvars_lhs t] computes the set of pattern variable names in [t], assuming
    that [t] is a rule LHS. *)
let rec pvars_lhs : p_term -> StrSet.t = fun {elt;pos} ->
  match elt with
  | P_Type
  | P_Iden _
  | P_Wild
  | P_Patt(None,_)
  | P_NLit _
  | P_SLit _
    -> StrSet.empty
  | P_Meta _
  | P_LLet _
  | P_Arro _
  | P_Prod _
    -> assert false
  | P_Patt(Some{elt;_},_) ->
      StrSet.singleton elt
  | P_Appl(u,v) ->
      StrSet.union (pvars_lhs u) (pvars_lhs v)
  | P_Abst(_,u) (*FIXME: get pattern variables in types?*)
  | P_Wrap u
  | P_Expl u
    -> pvars_lhs u

(** Parser-level rewriting rule representation. *)
type p_rule_aux = p_term * p_term
type p_rule = p_rule_aux loc

(** Parser-level inductive type representation. *)
type p_inductive_aux = p_ident * p_term * (p_ident * p_term) list
type p_inductive = p_inductive_aux loc

(** Module to create p_term's with no positions. *)
module P  = struct

  (** [qiden p s] builds a [P_Iden] "@p.s". *)
  let qiden : Path.t -> string -> p_term = fun p s ->
    Pos.none (P_Iden(Pos.none (p, s), true))

  (** [iden s] builds a [P_Iden] "@s". *)
  let iden : string -> p_term = qiden []

  (** [var v] builds a [P_Iden] from [base_name v]. *)
  let var : Term.var -> p_term = fun v -> iden (Term.base_name v)

  (** [patt s ts] builds a [P_Patt] "$s[ts]". *)
  let patt : string -> p_term array option -> p_term = fun s ts ->
    Pos.none (P_Patt (Some (Pos.none s), ts))

  (** [patt0 s] builds a [P_Patt] "$s". *)
  let patt0 : string -> p_term = fun s -> patt s None

  (** [appl t u] builds [P_Appl(t, u)]. *)
  let appl : p_term -> p_term -> p_term = fun t u -> Pos.none (P_Appl(t, u))

  (** [appl_list t ts] iterates [appl]. *)
  let appl_list : p_term -> p_term list -> p_term = List.fold_left appl

  (** [wild] builds a [P_Wild]. *)
  let wild = Pos.none P_Wild

  (** [appl_wild t n] applies [t] to [n] underscores. *)
  let rec appl_wild : p_term -> int -> p_term = fun t i ->
      if i <= 0 then t else appl_wild (appl t wild) (i-1)

  (** [abst idopt t] builds a [P_Abst] over [t]. *)
  let abst : p_ident option -> p_term -> p_term = fun idopt t ->
    Pos.none (P_Abst([[idopt],None,false], t))

  (** [abst_list] iterates [abst]. *)
  let abst_list : p_ident option list -> p_term -> p_term = fun idopts t ->
    List.fold_right abst idopts t

  let rule : p_term -> p_term -> p_rule = fun l r -> Pos.none (l,r)

  let wrap t = Pos.none (P_Wrap t)
end

(** Rewrite selection forms based on Rocq/SSReflect, with Lambdapi binder
    terms allowed inside each term component. See "A Small Scale
    Reflection Extension for the Coq system", by Georges Gonthier,
    Assia Mahboubi and Enrico Tassi, INRIA Research Report 6455, 2016,
    @see <http://hal.inria.fr/inria-00258384>, section 8, p. 48. *)
type ('term, 'binder) rwpatt =
  | Rw_Term           of 'term
  | Rw_InTerm         of 'term
  | Rw_InIdInTerm     of 'binder
  | Rw_IdInTerm       of 'binder
  | Rw_TermInIdInTerm of 'term * 'binder
  | Rw_TermAsIdInTerm of 'term * 'binder

type p_rwpatt = (p_term, p_ident * p_term) rwpatt loc

(** Parser-level representation of an assertion. *)
type p_assertion =
  | P_assert_typing of p_term * p_term
  (** The given term should have the given type. *)
  | P_assert_conv   of p_term * p_term
  (** The two given terms should be convertible. *)

(** Search queries. *)
type side = Lhs | Rhs
type relation = Exact | Inside
type 'a where =
 | Spine of 'a
 | Conclusion of 'a
 | Hypothesis of 'a
type search_constr =
 | QType of relation option where option
 | QXhs  of relation option * side option
type search_base =
 | QName of string
 | QSearch of p_term * (*generalize:*)bool * search_constr option
type op =
 | Intersect
 | Union
type filter =
 | Path of string
 | RegExp of string
type search =
 | QBase of search_base
 | QOp of search * op * search
 | QFilter of search * filter

type print =
  | Builtin
  | Coerce_rule
  | Debug
  | Flag
  | Goal
  | Notation
  | Prover
  | Prover_timeout
  | String of string
  | Symbol of p_qident
  | Unif_rule
  | Verbose

(** Parser-level representation of a query command. *)
type p_query_aux =
  | P_query_verbose of string
  (** Sets the verbosity level. *)
  | P_query_debug of bool * string
  (** Toggles logging functions described by string according to boolean. *)
  | P_query_flag of string * bool
  (** Sets the boolean flag registered under the given name (if any). *)
  | P_query_assert of bool * p_assertion
  (** Assertion (must fail if boolean is [true]). *)
  | P_query_infer of p_term * Eval.strat
  (** Type inference command. *)
  | P_query_normalize of p_term * Eval.strat
  (** Normalisation command. *)
  | P_query_prover of string
  (** Set the prover to use inside a proof. *)
  | P_query_prover_timeout of string
  (** Set the timeout of the prover (in seconds). *)
  | P_query_print of print
  (** Print information about a symbol or the current goals. *)
  | P_query_proofterm
  (** Print the current proof term (possibly containing open goals). *)
  | P_query_search of search
  (** Runs a search query *)

type p_query = p_query_aux loc

type simp_flag =
  | SimpAll
  | SimpBetaOnly
  | SimpSym of p_qident

(** Parser-level representation of a tactic. *)
type p_tactic_aux =
  | P_tac_admit
  | P_tac_and of p_tactic * p_tactic
  | P_tac_all_hyps of p_term
  | P_tac_apply of p_term
  | P_tac_assume of p_ident option list
  | P_tac_assumption
  | P_tac_change of p_term
  | P_tac_eval of p_term
  | P_tac_fail
  | P_tac_first_hyp of p_term
  | P_tac_focus of string
  | P_tac_generalize of p_ident
  | P_tac_have of p_ident * p_term
  | P_tac_induction
  | P_tac_napply of int option * p_term
  | P_tac_orelse of p_tactic * p_tactic
  | P_tac_query of p_query
  | P_tac_refine of p_term
  | P_tac_refl
  | P_tac_remove of p_ident list
  | P_tac_repeat of p_tactic
  | P_tac_rewrite of bool * p_rwpatt option * p_term
  (* The boolean indicates if the equation is applied from left to right. *)
  | P_tac_set of p_ident * p_term
  | P_tac_simpl of simp_flag
  | P_tac_solve
  | P_tac_sym
  | P_tac_try of p_tactic
  | P_tac_why3 of string option
  | P_tac_with_goal of p_term * p_term

and p_tactic = p_tactic_aux loc

(** [is_destructive t] says whether tactic [t] changes the current goal. *)
let is_destructive {elt;_} = match elt with P_tac_have _ -> false | _ -> true

(** [query_keyword q] returns the keyword introducing query [q]. *)
let query_keyword : p_query -> string = fun {elt;_} ->
  match elt with
  | P_query_verbose _ -> "verbose"
  | P_query_debug _ -> "debug"
  | P_query_flag _ -> "flag"
  | P_query_assert(true,_) -> "assertnot"
  | P_query_assert(false,_) -> "assert"
  | P_query_infer _ -> "type"
  | P_query_normalize _ -> "compute"
  | P_query_prover _ -> "prover"
  | P_query_prover_timeout _ -> "prover_timeout"
  | P_query_print _ -> "print"
  | P_query_proofterm -> "proofterm"
  | P_query_search _ -> "search"

(** [tactic_keyword t] returns the keyword introducing tactic [t], or
    [None] for tactics that no single keyword introduces (not produced by
    the LP parser). *)
let tactic_keyword : p_tactic -> string option = fun {elt;_} ->
  match elt with
  | P_tac_admit -> Some "admit"
  | P_tac_and _ -> None
  | P_tac_all_hyps _ -> Some "all_hyps"
  | P_tac_apply _ -> Some "apply"
  | P_tac_assume _ -> Some "assume"
  | P_tac_assumption -> Some "assumption"
  | P_tac_change _ -> Some "change"
  | P_tac_eval _ -> Some "eval"
  | P_tac_fail -> Some "fail"
  | P_tac_first_hyp _ -> Some "first_hyp"
  | P_tac_focus _ -> Some "focus"
  | P_tac_generalize _ -> Some "generalize"
  | P_tac_have _ -> Some "have"
  | P_tac_induction -> Some "induction"
  | P_tac_napply _ -> Some "napply"
  | P_tac_orelse _ -> Some "orelse"
  | P_tac_query q -> Some (query_keyword q)
  | P_tac_refine _ -> Some "refine"
  | P_tac_refl -> Some "reflexivity"
  | P_tac_remove _ -> Some "remove"
  | P_tac_repeat _ -> Some "repeat"
  | P_tac_rewrite _ -> Some "rewrite"
  | P_tac_set _ -> Some "set"
  | P_tac_simpl _ -> Some "simplify"
  | P_tac_solve -> Some "solve"
  | P_tac_sym -> Some "symmetry"
  | P_tac_try _ -> Some "try"
  | P_tac_why3 _ -> Some "why3"
  | P_tac_with_goal _ -> Some "with_goal"

(** [tactic_keyword_pos t] returns the position of the keyword introducing
    tactic [t], or the position of the whole of [t] when no single keyword
    does. *)
let tactic_keyword_pos : p_tactic -> Pos.popt = fun ({pos;_} as t) ->
  match tactic_keyword t with
  | Some kw -> Pos.prefix (String.length kw) pos
  | None -> pos

(** Parser-level representation of a proof. *)
type p_subproof = p_proofstep list

and p_proofstep = Tactic of p_tactic * p_subproof list

type p_proof = p_subproof list

type p_proof_end_aux =
  | P_proof_end
  (** The proof is done and fully checked. *)
  | P_proof_admitted
  (** Give up current state and admit the theorem. *)
  | P_proof_abort
  (** Abort the proof (theorem not admitted). *)

type p_proof_end = p_proof_end_aux loc

(** Parser-level representation of modifiers. *)
type p_modifier_aux =
  | P_mstrat of Term.match_strat (** pattern matching strategy *)
  | P_expo of Term.expo (** visibility of symbol outside its modules *)
  | P_prop of Term.prop (** symbol properties: constant, definable, ... *)
  | P_opaque (** opacity *)
  | P_typeclass (** typeclass *)
  | P_instance (** typeclass instance *)

type p_modifier = p_modifier_aux loc

(* ppx ? *)
let eq_p_modifier { elt = m1; _} {elt = m2; _} =
  m1 = m2

let is_prop {elt; _} = match elt with P_prop _ -> true | _ -> false
let is_opaq {elt; _} = match elt with P_opaque -> true | _ -> false
let is_expo {elt; _} = match elt with P_expo _ -> true | _ -> false
let is_mstrat {elt; _} = match elt with P_mstrat _ -> true | _ -> false
let is_priv {elt; _} = match elt with P_expo Privat -> true | _ -> false

(** Parser-level representation of symbol declarations. *)
type p_symbol =
  { p_sym_mod : p_modifier list (** modifiers *)
  ; p_sym_kw : Pos.popt (** position of the "symbol" keyword *)
  ; p_sym_nam : p_ident (** symbol name *)
  ; p_sym_arg : p_params list (** arguments before ":" *)
  ; p_sym_typ : p_term option (** symbol type *)
  ; p_sym_trm : p_term option (** symbol definition *)
  ; p_sym_prf : (p_proof * p_proof_end) option (** proof script *)
  ; p_sym_def : bool (** is it a definition ? *) }

(** Parser-level representation of a single command. *)
type p_command_aux =
  | P_require  of (*private?*)bool (*open?*)option * p_path list
  | P_require_as of p_path * p_ident
  | P_open of (*"open" keyword position*)Pos.popt
              * (*private?*)bool * p_path list
  | P_cmd_typeclass of p_qident
  | P_cmd_instance of p_qident
  | P_symbol of p_symbol
  | P_rules of p_rule list
  | P_inductive of (*"inductive" keyword position*)Pos.popt
                   * p_modifier list * p_params list * p_inductive list
  | P_builtin of string * p_qident
  | P_notation of p_qident * string Term.notation
  | P_unif_rule of p_rule
  | P_coercion of p_rule
  | P_query of p_query
  | P_cmd_opaque of p_qident

(** Parser-level representation of a single (located) command. *)
type p_command = p_command_aux loc

(** [command_keyword_pos c] returns the position of the keyword introducing
    command [c] ("symbol", "rule", "require", …). Symbol, inductive and
    open commands record it in the AST, as modifiers or parameters may
    precede their keyword; for the other commands it is a prefix of the
    position of [c]. When no position was recorded (e.g. on Dedukti input),
    the position of the whole of [c] is returned instead. *)
let command_keyword_pos : p_command -> Pos.popt = fun {elt; pos} ->
  let prefix kw = Pos.prefix (String.length kw) pos in
  match elt with
  | P_open(kw,_,_)
  | P_inductive(kw,_,_,_)
  | P_symbol{p_sym_kw=kw;_} ->
      (match kw with Some _ -> kw | None -> pos)
  | P_require _
  | P_require_as _ -> prefix "require"
  | P_rules _ -> prefix "rule"
  | P_builtin _ -> prefix "builtin"
  | P_notation _ -> prefix "notation"
  | P_unif_rule _ -> prefix "unif_rule"
  | P_coercion _ -> prefix "coerce_rule"
  | P_query q -> prefix (query_keyword q)
  | P_cmd_opaque _ -> prefix "opaque"
  | P_cmd_typeclass _ -> prefix "typeclass"
  | P_cmd_instance _ -> prefix "instance"

(** Top level data structure returned by the parser. *)
type p_commands = p_command Stream.t

(** Equality functions on the syntactic expressions ignoring positions. *)

let eq_p_ident : p_ident eq = fun i1 i2 -> i1.elt = i2.elt

let eq_p_meta_ident : p_meta_ident eq = fun i1 i2 -> i1.elt = i2.elt

let eq_p_qident : p_qident eq = fun q1 q2 -> q1.elt = q2.elt

let eq_p_path : p_path eq = fun m1 m2 -> m1.elt = m2.elt

let rec eq_p_term : p_term eq = fun {elt=t1;_} {elt=t2;_} ->
  match t1, t2 with
  | P_Type, P_Type
  | P_Wild, P_Wild -> true
  | P_Iden(q1,b1), P_Iden(q2,b2) -> eq_p_qident q1 q2 && b1 = b2
  | P_Meta(i1,ts1), P_Meta(i2,ts2) ->
      eq_p_meta_ident i1 i2 && Array.eq eq_p_term ts1 ts2
  | P_Patt(io1,ts1), P_Patt(io2,ts2) ->
      Option.eq eq_p_ident io1 io2
      && Option.eq (Array.eq eq_p_term) ts1 ts2
  | P_Appl(t1,u1), P_Appl(t2,u2)
  | P_Arro(t1,u1), P_Arro(t2,u2) -> eq_p_term t1 t2 && eq_p_term u1 u2
  | P_Abst(xs1,t1), P_Abst(xs2,t2)
  | P_Prod(xs1,t1), P_Prod(xs2,t2) ->
      List.eq eq_p_params xs1 xs2 && eq_p_term t1 t2
  | P_LLet(i1,xs1,a1,t1,u1), P_LLet(i2,xs2,a2,t2,u2) ->
      eq_p_ident i1 i2 && List.eq eq_p_params xs1 xs2
      && Option.eq eq_p_term a1 a2 && eq_p_term t1 t2 && eq_p_term u1 u2
  | P_Wrap t1, P_Wrap t2
  | P_Expl t1, P_Expl t2 -> eq_p_term t1 t2
  | P_NLit(p1,s1), P_NLit(p2,s2) -> p1 = p2 && s1 = s2
  | P_SLit s1, P_SLit s2 -> s1 = s2
  | _,_ -> false

and eq_p_params : p_params eq = fun (i1,ao1,b1) (i2,ao2,b2) ->
  List.eq (Option.eq eq_p_ident) i1 i2
  && Option.eq eq_p_term ao1 ao2 && b1 = b2

let eq_p_rule : p_rule eq = fun {elt=(l1,r1);_} {elt=(l2,r2);_} ->
  eq_p_term l1 l2 && eq_p_term r1 r2

let eq_p_inductive : p_inductive eq =
  let eq_cons (i1,t1) (i2,t2) = eq_p_ident i1 i2 && eq_p_term t1 t2 in
  fun {elt=(i1,t1,l1);_} {elt=(i2,t2,l2);_} ->
  List.eq eq_cons ((i1,t1)::l1) ((i2,t2)::l2)

let eq_p_rwpatt : p_rwpatt eq = fun {elt=r1;_} {elt=r2;_} ->
  match r1, r2 with
  | Rw_Term t1, Rw_Term t2
  | Rw_InTerm t1, Rw_InTerm t2 -> eq_p_term t1 t2
  | Rw_InIdInTerm(i1,t1), Rw_InIdInTerm(i2,t2)
  | Rw_IdInTerm(i1,t1), Rw_IdInTerm(i2,t2) ->
      eq_p_ident i1 i2 && eq_p_term t1 t2
  | Rw_TermInIdInTerm(t1,(i1,u1)), Rw_TermInIdInTerm(t2,(i2,u2))
  | Rw_TermAsIdInTerm(t1,(i1,u1)), Rw_TermAsIdInTerm(t2,(i2,u2)) ->
      eq_p_term t1 t2 && eq_p_ident i1 i2 && eq_p_term u1 u2
  | _, _ -> false

let eq_p_assertion : p_assertion eq = fun a1 a2 ->
  match a1, a2 with
  | P_assert_typing(t1,u1), P_assert_typing(t2,u2)
  | P_assert_conv(t1,u1), P_assert_conv(t2,u2) ->
      eq_p_term t1 t2 && eq_p_term u1 u2
  | _, _ -> false

let eq_p_query : p_query eq = fun {elt=q1;_} {elt=q2;_} ->
  match q1, q2 with
  | P_query_assert(b1,a1), P_query_assert(b2,a2) ->
     b1 = b2 && eq_p_assertion a1 a2
  | P_query_infer(t1,c1), P_query_infer(t2,c2)
  | P_query_normalize(t1,c1), P_query_normalize(t2,c2) ->
      eq_p_term t1 t2 && c1 = c2
  | P_query_prover s1, P_query_prover s2 -> s1 = s2
  | P_query_prover_timeout t1, P_query_prover_timeout t2 -> t1 = t2
  | P_query_print(Symbol i1), P_query_print(Symbol i2) -> eq_p_qident i1 i2
  | P_query_print p1, P_query_print p2 -> p1 = p2
  | P_query_verbose n1, P_query_verbose n2 -> n1 = n2
  | P_query_debug (b1,s1), P_query_debug (b2,s2) -> b1 = b2 && s1 = s2
  | P_query_proofterm, P_query_proofterm -> true
  | P_query_search q1, P_query_search q2 -> q1 = q2
  | _, _ -> false

let eq_simp_flag : simp_flag eq = fun s1 s2 ->
  match s1, s2 with
  | SimpAll, SimpAll
  | SimpBetaOnly, SimpBetaOnly -> true
  | SimpSym q1, SimpSym q2 -> eq_p_qident q1 q2
  | _ -> false

let eq_p_tactic : p_tactic eq = fun {elt=t1;_} {elt=t2;_} ->
  match t1, t2 with
  | P_tac_all_hyps t1, P_tac_all_hyps t2
  | P_tac_first_hyp t1, P_tac_first_hyp t2
  | P_tac_apply t1, P_tac_apply t2
  | P_tac_refine t1, P_tac_refine t2 -> eq_p_term t1 t2
  | P_tac_have(i1,t1), P_tac_have(i2,t2) ->
      eq_p_ident i1 i2 && eq_p_term t1 t2
  | P_tac_napply (n1,t1), P_tac_napply (n2,t2) -> n1 = n2 && eq_p_term t1 t2
  | P_tac_with_goal (l1,t1), P_tac_with_goal (l2,t2) ->
      eq_p_term l1 l2 && eq_p_term t1 t2
  | P_tac_assume xs1, P_tac_assume xs2 ->
      List.eq (Option.eq eq_p_ident) xs1 xs2
  | P_tac_rewrite(b1,p1,t1), P_tac_rewrite(b2,p2,t2) ->
      b1 = b2 && Option.eq eq_p_rwpatt p1 p2 && eq_p_term t1 t2
  | P_tac_query q1, P_tac_query q2 -> eq_p_query q1 q2
  | P_tac_why3 so1, P_tac_why3 so2 -> so1 = so2
  | P_tac_simpl s1, P_tac_simpl s2 -> eq_simp_flag s1 s2
  | P_tac_generalize i1, P_tac_generalize i2 -> eq_p_ident i1 i2
  | P_tac_focus n1, P_tac_focus n2 -> n1 = n2
  | P_tac_admit, P_tac_admit
  | P_tac_assumption, P_tac_assumption
  | P_tac_induction, P_tac_induction
  | P_tac_solve, P_tac_solve
  | P_tac_fail, P_tac_fail
  | P_tac_refl, P_tac_refl
  | P_tac_sym, P_tac_sym -> true
  | _, _ -> false

let rec eq_p_subproof : p_subproof eq = fun sp1 sp2 ->
  List.eq eq_p_proofstep sp1 sp2

and eq_p_proofstep : p_proofstep eq = fun ps1 ps2 ->
  match ps1, ps2 with
  | Tactic(t1,spl1), Tactic(t2,spl2) ->
    eq_p_tactic t1 t2 && List.eq eq_p_subproof spl1 spl2

let eq_p_proof : p_proof eq = List.eq eq_p_subproof

let eq_p_sym_prf : (p_proof * p_proof_end) eq = fun (p1, pe1) (p2, pe2) ->
  pe1.elt = pe2.elt && eq_p_proof p1 p2

let eq_p_symbol : p_symbol eq = fun
  { p_sym_mod=p_sym_mod1; p_sym_kw=_; p_sym_nam=p_sym_nam1;
    p_sym_arg=p_sym_arg1; p_sym_typ=p_sym_typ1; p_sym_trm=p_sym_trm1;
    p_sym_prf=p_sym_prf1; p_sym_def=p_sym_def1}
  { p_sym_mod=p_sym_mod2; p_sym_kw=_; p_sym_nam=p_sym_nam2;
    p_sym_arg=p_sym_arg2; p_sym_typ=p_sym_typ2; p_sym_trm=p_sym_trm2;
    p_sym_prf=p_sym_prf2; p_sym_def=p_sym_def2} ->
  List.eq eq_p_modifier p_sym_mod1 p_sym_mod2
  && eq_p_ident p_sym_nam1 p_sym_nam2
  && List.eq eq_p_params p_sym_arg1 p_sym_arg2
  && Option.eq eq_p_term p_sym_typ1 p_sym_typ2
  && Option.eq eq_p_term p_sym_trm1 p_sym_trm2
  && Option.eq eq_p_sym_prf p_sym_prf1 p_sym_prf2
  && p_sym_def1 = p_sym_def2

(** [eq_command c1 c2] tells whether [c1] and [c2] are the same commands. They
    are compared up to source code positions. *)
let eq_p_command : p_command eq = fun {elt=c1;_} {elt=c2;_} ->
  match c1, c2 with
  | P_require(b1,l1), P_require(b2,l2) ->
      b1 = b2 && List.eq eq_p_path l1 l2
  | P_open(_,b1,l1), P_open(_,b2,l2) -> b1 = b2 && List.eq eq_p_path l1 l2
  | P_require_as(m1,i1), P_require_as(m2,i2) ->
      eq_p_path m1 m2 && eq_p_ident i1 i2
  | P_symbol s1, P_symbol s2 -> eq_p_symbol s1 s2
  | P_rules(r1), P_rules(r2) ->  List.eq eq_p_rule r1 r2
  | P_inductive(_,m1,xs1,l1), P_inductive(_,m2,xs2,l2) ->
      m1 = m2 && List.eq eq_p_params xs1 xs2
      && List.eq eq_p_inductive l1 l2
  | P_builtin(s1,q1), P_builtin(s2,q2) -> s1 = s2 && eq_p_qident q1 q2
  | P_notation(i1,n1), P_notation(i2,n2) -> eq_p_qident i1 i2 && n1 = n2
  | P_unif_rule r1, P_unif_rule r2 -> eq_p_rule r1 r2
  | P_coercion r1, P_coercion r2 -> eq_p_rule r1 r2
  | P_query(q1), P_query(q2) -> eq_p_query q1 q2
  | _, _ -> false

(** [fold_proof f acc p] recursively builds a value of type ['a] by starting
   from [acc] and by applying [f] to every tactic of [p]. *)
let fold_proof : ('a -> p_tactic -> int -> 'a) -> 'a -> p_proof -> 'a =
  fun f ->
  let rec subproof a sp = List.fold_left proofstep a sp
  and proofstep a (Tactic(t, spl)) =
    List.fold_left subproof (f a t (List.length spl)) spl
  in List.fold_left subproof

(** [fold_idents f a cs] allows to recursively build a value of type ['a]
    starting from [a] and by applying [f] on each identifier occurring in [cs]
    corresponding to a function symbol: variables (term variables or
    assumption names) are excluded.

NOTE: This function is incomplete if an assumption name hides a function
symbol. Example:

symbol A:TYPE;
symbol a:A;
symbol p:((A->A)->A->A)->A :=
begin
  assume h
  apply h
  // proof of A->A
  assume a
  apply a // here a is an assumption
  // proof of A
  apply a // here a is a function symbol
end; *)

let fold_idents : ('a -> p_qident -> 'a) -> 'a -> p_command list -> 'a =
  fun f ->

  let add_idopt : StrSet.t -> p_ident option -> StrSet.t = fun vs idopt ->
    match idopt with
    | None -> vs
    | Some id -> StrSet.add id.elt vs
  in

  let add_idopts = List.fold_left add_idopt in

  let rec fold_term_vars : StrSet.t -> 'a -> p_term -> 'a =
    fun vs a {elt;pos} ->
    match elt with
    | P_Iden ({elt=(mp,s);_} as qid, _) ->
        if mp = [] && StrSet.mem s vs then a else f a qid

    | P_Type
    | P_Wild
    | P_Patt (_, None)
    | P_NLit _
    | P_SLit _
      -> a

    | P_Meta (_, ts)
    | P_Patt (_, Some ts) -> Array.fold_left (fold_term_vars vs) a ts

    | P_Appl (t, u)
    | P_Arro (t, u) -> fold_term_vars vs (fold_term_vars vs a t) u

    | P_Abst ((idopts,Some t,_)::args_list, u)
    | P_Prod ((idopts,Some t,_)::args_list, u) ->
        fold_term_vars (add_idopts vs idopts) (fold_term_vars vs a t)
          (Pos.make pos (P_Abst (args_list, u)))

    | P_Abst ((idopts,None,_)::args_list, u)
    | P_Prod ((idopts,None,_)::args_list, u) ->
        fold_term_vars (add_idopts vs idopts) a
          (Pos.make pos (P_Abst (args_list, u)))

    | P_Abst ([], t)
    | P_Prod ([], t)
    | P_Wrap t
    | P_Expl t -> fold_term_vars vs a t

    | P_LLet (id, (idopts,None,_)::args_list, u, v, w) ->
        fold_term_vars (add_idopts vs idopts) a
          (Pos.make pos (P_LLet (id, args_list, u, v, w)))
    | P_LLet (id, (idopts,Some t,_)::args_list, u, v, w) ->
        fold_term_vars (add_idopts vs idopts) (fold_term_vars vs a t)
          (Pos.make pos (P_LLet (id, args_list, u, v, w)))

    | P_LLet (id, [], None, v, w) ->
        fold_term_vars (StrSet.add id.elt vs) (fold_term_vars vs a v) w
    | P_LLet (id, [], Some u, v, w) ->
        fold_term_vars (StrSet.add id.elt vs)
          (fold_term_vars vs (fold_term_vars vs a u) v) w
  in

  let fold_term : 'a -> p_term -> 'a = fold_term_vars StrSet.empty in

  let fold_rule : 'a -> p_rule -> 'a = fun a {elt=(l,r);_} ->
    fold_term (fold_term a l) r
  in

  let fold_rwpatt_vars : StrSet.t -> 'a -> p_rwpatt -> 'a = fun vs a p ->
    match p.elt with
    | Rw_Term t
    | Rw_InTerm t -> fold_term_vars vs a t
    | Rw_InIdInTerm (id, t)
    | Rw_IdInTerm (id, t) -> fold_term_vars (StrSet.add id.elt vs) a t
    | Rw_TermInIdInTerm (t, (id, u))
    | Rw_TermAsIdInTerm (t, (id, u)) ->
        fold_term_vars (StrSet.add id.elt vs) (fold_term_vars vs a t) u
  in

  let fold_query_vars : StrSet.t -> 'a -> p_query -> 'a = fun vs a q ->
    match q.elt with
    | P_query_verbose _
    | P_query_debug (_, _)
    | P_query_flag (_, _)
    | P_query_prover _
    | P_query_prover_timeout _
    | P_query_proofterm
    | P_query_search _ -> a
    | P_query_assert (_, P_assert_typing(t,u))
    | P_query_assert (_, P_assert_conv(t,u)) ->
        fold_term_vars vs (fold_term_vars vs a t) u
    | P_query_infer (t, _)
    | P_query_normalize (t, _) -> fold_term_vars vs a t
    | P_query_print(Symbol qid) -> f a qid
    | P_query_print _ -> a
  in

  let rec fold_tactic : StrSet.t * 'a -> p_tactic -> StrSet.t * 'a =
    fun (vs,a) t ->
    match t.elt with
    | P_tac_eval t
    | P_tac_refine t
    | P_tac_all_hyps t
    | P_tac_apply t
    | P_tac_change t
    | P_tac_first_hyp t
    | P_tac_rewrite (_, None, t) -> (vs, fold_term_vars vs a t)
    | P_tac_rewrite (_, Some p, t) ->
        (vs, fold_term_vars vs (fold_rwpatt_vars vs a p) t)
    | P_tac_query q -> (vs, fold_query_vars vs a q)
    | P_tac_assume idopts -> (add_idopts vs idopts, a)
    | P_tac_remove ids ->
        (List.fold_left (fun vs id -> StrSet.add id.elt vs) vs ids, a)
    | P_tac_have(id,t)
    | P_tac_set(id,t) -> (StrSet.add id.elt vs, fold_term_vars vs a t)
    | P_tac_simpl (SimpSym qid) -> (vs, f a qid)
    | P_tac_simpl _
    | P_tac_assumption
    | P_tac_admit
    | P_tac_napply _
    | P_tac_refl
    | P_tac_sym
    | P_tac_why3 _
    | P_tac_with_goal _
    | P_tac_solve
    | P_tac_fail
    | P_tac_focus _
    | P_tac_generalize _
    | P_tac_induction -> (vs, a)
    | P_tac_try t
    | P_tac_repeat t -> fold_tactic (vs,a) t
    | P_tac_orelse(t1,t2)
    | P_tac_and(t1,t2) -> fold_tactic (fold_tactic (vs,a) t1) t2
  in

  let fold_inductive_vars : StrSet.t -> 'a -> p_inductive -> 'a =
    fun vs a {elt = (id,t,cons_list); _} ->
    let fold_cons a (_,t) = fold_term_vars vs a t in
    List.fold_left fold_cons a ((id,t)::cons_list)
  in

  let fold_sym_prf : 'a -> (p_proof * p_proof_end) -> 'a = fun a (p, _) ->
    let f a t _  = fold_tactic a t in snd (fold_proof f (StrSet.empty, a) p)
  in

  let fold_args : StrSet.t * 'a -> p_params -> StrSet.t * 'a =
    fun (vs,a) (idopts, tyopt, _) ->
    add_idopts vs idopts,
    match tyopt with
    | None -> a
    | Some t -> fold_term_vars vs a t
  in

  let fold_command : 'a -> p_command -> 'a = fun a {elt;pos} ->
    match elt with
    | P_require (_, _)
    | P_require_as (_, _)
    | P_open _
    | P_cmd_typeclass _
    | P_cmd_instance _ -> a
    | P_query q -> fold_query_vars StrSet.empty a q
    | P_cmd_opaque qid
    | P_builtin (_, qid)
    | P_notation (qid, _) -> f a qid
    | P_coercion r
    | P_unif_rule r -> fold_rule a r
    | P_rules rs -> List.fold_left fold_rule a rs
    | P_inductive (_, _, xs, ind_list) ->
        let vs, a = List.fold_left fold_args (StrSet.empty, a) xs in
        List.fold_left (fold_inductive_vars vs) a ind_list
    | P_symbol {p_sym_nam;p_sym_arg;p_sym_typ;p_sym_trm;p_sym_prf;_} ->
        let d = Pos.none P_Type in
        let t = match p_sym_trm with Some t -> t | None -> d in
        Option.fold fold_sym_prf
          (fold_term a
             (Pos.make pos
                (P_LLet (p_sym_nam, p_sym_arg, p_sym_typ, t, d))))
        p_sym_prf
  in

  List.fold_left fold_command

(** [fold_paths f a ast] applies [f] to every module path occurring in
    [require], [require … as …], or [open] commands. Used by the LSP to
    offer go-to-definition on module names. *)
let fold_paths : ('a -> p_path -> 'a) -> 'a -> p_command list -> 'a =
  fun f ->
  List.fold_left (fun a {elt; _} ->
    match elt with
    | P_require (_, paths)
    | P_open (_, _, paths) -> List.fold_left f a paths
    | P_require_as (path, _) -> f a path
    | _ -> a)
