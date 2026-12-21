(** Evaluation and conversion. *)

open Lplib
open Common open Error open Debug
open Term
open Print

(** The head-structure of a term t is:
- λx:_,h if t=λx:a,u and h is the head-structure of u
- Π if t=Πx:a,u
- h _ if t=uv and h is the head-structure of u
- ? if t=?M[t1,..,tn] (and ?M is not instantiated)
- t itself otherwise (TYPE, KIND, x, f)

A term t is in head-normal form (hnf) if its head-structure is invariant by
reduction.

A term t is in weak head-normal form (whnf) if it is an abstration or if it
is in hnf. In particular, a term in head-normal form is in weak head-normal
form.

A term t is in strong normal form (snf) if it cannot be reduced further.
*)

(* Shorter name -> less clutter *)
let logged : unit -> bool = Logger.log_enabled

(** Logging function for whnf. *)
let log_whnf = Logger.make 'w' "whnf" "whnf"
let log_whnf = log_whnf.pp

(** Logging function for snf. *)
let log_snf = Logger.make 'e' "snf " "snf"
let log_snf = log_snf.pp

(** Logging function for conversion. *)
let log_conv = Logger.make 'c' "conv" "conversion"
let log_conv = log_conv.pp

(** Logging function for rewriting. *)
let log_rew = Logger.make 'q' "rewr" "rewriting"
let log_rew = log_rew.pp

(** Convert modulo eta. *)
let eta_equality : bool Timed.ref = Console.register_flag "eta_equality" false

(** Counter used to preserve physical equality in {!val:whnf}.
    We reuse the reference for AC. *)
let steps : int Stdlib.ref = Ac.steps
let incr_steps (k:string) =
  Stdlib.incr steps;
  if logged() then log_whnf "## %s step: %d" k Stdlib.(!steps)

(** {1 Define reduction functions parametrized by {!whnf}} *)

(** [hnf whnf t] computes a hnf of [t] using [whnf]. *)
let hnf : (term -> term) -> (term -> term) = fun whnf ->
  let rec hnf t =
    match whnf t with
    | Abst(a,t) -> mk_Abst(a, let x,t = unbind t in bind_var x (hnf t))
    | t -> t
  in hnf

(** [snf whnf t] computes a snf of [t] using [whnf]. *)
let snf : (term -> term) -> (term -> term) = fun whnf ->
  let rec snf t =
    if logged() then log_snf "snf %a" term t;
    let t = whnf t in
    if logged() then log_snf "whnf = %a" term t;
    match get_args t with
    | Symb s,[_;_] when is_ac s ->
        let al = get_ac s t in
        add_ac s (List.map snf al)
    | h,args ->
        add_args_map (snf_head h) snf args
  and snf_head t =
    match t with
    | Vari _
    | Type
    | Kind
    | Symb _
    | Plac _ (* may happen when reducing coercions *)
      -> t
    | Prod(a,b) ->
      mk_Prod(snf a, let x,b = unbind b in bind_var x (snf b))
    | Abst(a,b) ->
        mk_Abst(snf a, let x,b = unbind b in bind_var x (snf b))
    | Meta(m,ts) ->
        mk_Meta(m, Array.map snf ts)
    | Patt(i,n,ts) ->
        mk_Patt(i,n,Array.map snf ts)
    | Appl _ -> assert false (* not the head! *)
    | LLet _ -> assert false (* Not in whnf! *)
    | Bvar _ -> assert false
    | Wild -> assert false
    | TRef _ -> assert false
  in snf

type rw_tag = NoBeta | NoRw | NoExpand

(** Configuration of the reduction engine. *)
module Config = struct

  type t =
    { varmap : term VarMap.t (** Variable definitions. *)
    ; rewrite : bool (** Whether to apply user-defined rewriting rules. *)
    ; expand_defs : bool (** Whether to expand definitions. *)
    ; beta : bool (** Whether to beta-normalise *)
    ; dtree : sym -> dtree (** Retrieves the dtree of a symbol *) }

  (** [make ?dtree ?rewrite c] creates a new configuration with
      tags [?rewrite] (being empty if not provided), context [c] and
      dtree map [?dtree] (defaulting to getting the dtree from the symbol).
      By default, beta reduction and rewriting is enabled for all symbols. *)
  let make : ?dtree:(sym -> dtree) -> ?tags:rw_tag list -> ctxt -> t =
  fun ?(dtree=fun sym -> Timed.(!(sym.sym_dtree))) ?(tags=[]) context ->
    let beta = not @@ List.mem NoBeta tags in
    let expand_defs = not @@ List.mem NoExpand tags in
    let rewrite = not @@ List.mem NoRw tags in
    {varmap = Ctxt.to_map context; rewrite; expand_defs; beta; dtree}

  (** [unfold cfg a] unfolds [a] if it's a variable defined in the
      configuration [cfg]. *)
  let rec unfold : t -> term -> term = fun cfg a ->
    match Term.unfold a with
    | Vari x as a ->
      begin match VarMap.find_opt x cfg.varmap with
        | None -> a
        | Some v -> unfold cfg v
      end
    | a -> a

end

type config = Config.t

(** [eq_modulo norm a b] tests the convertibility of [a] and [b] by comparing
    their [norm] forms. *)
let eq_modulo :
      bool -> (config -> term -> term) -> config -> term -> term -> bool =
  fun eta_eq norm ->
  let rec eq : config -> (term * term) list -> unit = fun cfg l ->
    match l with
    | [] -> ()
    | (a,b)::l ->
    if logged() then
      log_conv "eq_modulo %a ≡ %a %a"
        term a term b (D.list (D.pair term term)) l;
    (* We first check equality modulo alpha. *)
    if LibTerm.eq_alpha a b then eq cfg l else
    (* Secondly, we check  equality modulo config *)
    let a = Config.unfold cfg a and b = Config.unfold cfg b in
    match a, b with
    | LLet(_,t,u), _ ->
      let x,u = unbind u in
      eq {cfg with varmap = VarMap.add x t cfg.varmap} ((u,b)::l)
    | _, LLet(_,t,u) ->
      let x,u = unbind u in
      eq {cfg with varmap = VarMap.add x t cfg.varmap} ((a,u)::l)
    | Patt(None,_,_), _ | _, Patt(None,_,_) -> assert false
    | Patt(Some i,_,ts), Patt(Some j,_,us) ->
      if i=j then eq cfg (List.add_array2 ts us l) else raise Exit
    | Kind, Kind
    | Type, Type -> eq cfg l
    | Vari x, Vari y -> if eq_vars x y then eq cfg l else raise Exit
    | Symb f, Symb g when f == g -> eq cfg l
    | Prod(a1,b1), Prod(a2,b2)
    | Abst(a1,b1), Abst(a2,b2) ->
      let _,b1,b2 = unbind2 b1 b2 in eq cfg ((a1,a2)::(b1,b2)::l)
    | Abst _, (Type|Kind|Prod _)
    | (Type|Kind|Prod _), Abst _ -> raise Exit
    | (Abst(_ ,b), t | t, Abst(_ ,b)) when Timed.(!eta_equality) ->
      let x,b = unbind b in eq cfg ((b, mk_Appl(t, mk_Vari x))::l)
    | Meta(m1,a1), Meta(m2,a2) when m1 == m2 ->
      eq cfg (if a1 == a2 then l else List.add_array2 a1 a2 l)
    (* cases of failure *)
    | Kind, _ | _, Kind
    | Type, _ | _, Type -> raise Exit
    | ((Symb f, (Vari _|Meta _|Prod _|Abst _))
      | ((Vari _|Meta _|Prod _|Abst _), Symb f)) when is_constant f ->
      raise Exit
    | _ ->
    (* Thirdly, we normalize both sides *)
    let a = norm cfg a and b = norm cfg b in
    if logged() then
      log_conv "eq_modulo after norm %a ≡ %a" term a term b;
    (* ... and check whether they are AC equal expressions *)
    match get_args a, get_args b with
    | (Symb f,[_;_]),(Symb g,[_;_]) when f==g && is_ac f ->
        let al = get_ac f a in
        let bl = get_ac f b in
        if logged() then
          log_conv (Color.yel "AC eq lists?:\n  %a\n  %a")
            (D.list term) al (D.list term) bl;
        if List.length al <> List.length bl then raise Exit;
        (* Here, we could avoid re-reducing the terms of al and bl *)
        eq cfg (List.rev_append2 al bl l)
    (* Non-AC case *)
    | (a,astk),(b,bstk) ->
    if List.length astk <> List.length bstk then raise Exit;
    let l = List.rev_append2 astk bstk l in
    match a, b with
    | Patt(None,_,_), _ | _, Patt(None,_,_) -> assert false
    | Patt(Some i,_,ts), Patt(Some j,_,us) ->
      if i=j then eq cfg (List.add_array2 ts us l) else raise Exit
    | Kind, Kind
    | Type, Type -> eq cfg l
    | Vari x, Vari y when eq_vars x y -> eq cfg l
    | Symb f, Symb g when f == g -> eq cfg l
    | Prod(a1,b1), Prod(a2,b2)
    | Abst(a1,b1), Abst(a2,b2) ->
      let _,b1,b2 = unbind2 b1 b2 in eq cfg ((a1,a2)::(b1,b2)::l)
    | (Abst(_ ,b), t | t, Abst(_ ,b)) when eta_eq ->
      let x,b = unbind b in eq cfg ((b, mk_Appl(t, mk_Vari x))::l)
    | Meta(m1,a1), Meta(m2,a2) when m1 == m2 ->
      eq cfg (if a1 == a2 then l else List.add_array2 a1 a2 l)
    | Bvar _, _ | _, Bvar _ -> assert false
    | Appl _, _ | _, Appl _ -> assert false
    | _ -> raise Exit
  in
  fun cfg a b ->
  try eq cfg [(a,b)]; true
  with Exit -> if logged() then log_conv "failed"; false

let eq_modulo norm cfg t =
  eq_modulo Timed.(!eta_equality) norm cfg t

(** {1 Define the main {!whnf} function that takes a {!config} as argument} *)
let depth = Stdlib.ref 0
let deep f x =
  incr depth;
  match f x with
  | v -> decr depth; v
  | exception e -> decr depth; raise e

let deep_log info f x =
  incr depth;
  if logged() then log_whnf"%aentering %s" D.depth !depth info;
  match f x with
  | v ->
      if logged() then log_whnf"%aexiting %s" D.depth !depth info;
      decr depth;
      v
  | exception e ->
      if logged() then log_whnf"%aaborting %s" D.depth !depth info;
      decr depth;
      raise e

(** Reduction procedure for pattern-matching against
    a symbol pattern. If the term is "stored" (hence this means
    there are multiple rules applicable: some with a variable pattern
    and some with a specialized pattern). The [to_tref] function is used
    to share reductions.
    E.g: if [t] is matched against patterns [x | (c (c y))] it has to be
    reduced. Assume it is of the form [c u] and that the first rule
    (the one with the [x] pattern) is applied then [x] is bound to
    the reduct of [t] of the form [c (c v)], not [t] nor [c u].
    Actually, [x] is assigned the mutable term [c u], where [u] will
    be replaced by [c v] when matched against pattern [c y].
  *)
let to_tref : term -> term = fun t ->
  match t with
  | TRef _ -> t
  | (Appl _|LLet _) -> mk_TRef(Timed.ref(Some t))
  | Symb s when s.sym_prop <> Const -> mk_TRef(Timed.ref(Some t))
  | t -> t

let whnf_matched whnf_stk store examined =
  let s = Stdlib.(!steps) in
  let (t, args) = deep (whnf_stk examined) [] in
  let args = if store then List.map to_tref args else args in
  (* If some reduction has been performed by [whnf_stk] ([steps <>
     0]), update the value of [examined] which may be stored into
     [vars]. *)
  if Stdlib.(!steps) <> s then
    begin
      match examined with
      | TRef(v) ->
          if logged() then
            log_whnf (Color.yel"update: %a ==> %a")
              (D.option term) Timed.(!v) term (add_args t args);
          Timed.(v := Some(add_args t args))
      | _       -> ()
    end;
  t, args


(** Abstract machine stack. *)
type stack = term list

(** [whnf cfg t] computes a whnf of the term [t] wrt configuration [c]. *)
let rec whnf : Ac.cfg -> config -> term -> term = fun ac cfg t ->
  let n = Stdlib.(!steps) in
  let u, stk = whnf_stk ac cfg t [] in
  if Stdlib.(!steps) <> n then add_args u stk
  else (if logged() then
          log_whnf"whnf backtrack: %a <- %a" term (add_args u stk) term t;
        unfold t)

(** [whnf_stk ac cfg t stk] computes a whnf of [add_args t stk] wrt
    configuration [cfg] and [ac].
    [ac] may disable reductions associated to a specific AC symbol. This
    flag is propagated along the head of the term and reset to Ac.ac_dflt
    when reducing in non-head position. *)
and whnf_stk : Ac.cfg -> config -> term -> stack -> term * stack =
 fun ac cfg t stk ->
(*  if Logger.log_enabled () then
    log_whnf "%awhnf_stk%a %a %a"
      D.depth !depth Ac.cfg ac term t (D.list term) stk;*)
  let t = unfold t in
  match t, stk with
  | Appl(f,u), stk -> whnf_stk ac cfg f (to_tref u::stk)
  (*| _ ->
  if Logger.log_enabled () then
    log_whnf "%awhnf_stk %a%a %a" D.depth !depth term t (D.list term) stk;
  match t, stk with*)
  | Abst(_,f), u::stk when cfg.Config.beta ->
    incr_steps "beta"; whnf_stk ac cfg (subst f u) stk
  | LLet(_,t,u), stk ->
    incr_steps "let"; whnf_stk ac cfg (subst u t) stk
  | (Symb s as h, stk) as r ->
    begin match Timed.(!(s.sym_def)) with
      (* The invariant that defined symbols are subject to no
         rewriting rules is false during indexing for websearch;
         that's the reason for the when in the next line *)
    | Some t when Tree_type.is_empty (cfg.dtree s) ->
      if Timed.(!(s.sym_opaq)) || not cfg.Config.expand_defs then r
      else (incr_steps "delta"; whnf_stk ac cfg t stk)
    | None when not cfg.Config.rewrite -> r
    (* Case of restricted AC symbol *)
    | None when Ac.is_current_ac_sym ac h -> r
    (* Case of AC symbol *)
    | None when is_ac s && List.length stk=2 ->
        Ac.ac_whnf_stk (tree_walk cfg) (fun ac -> whnf ac cfg) s stk
    | _ ->
        let stk =
          if is_c s then
            Ac.commu_stk (deep (whnf Ac.ac_dflt cfg)) stk
          else stk in
        let n = Stdlib.(!steps) in
        (match tree_walk cfg s stk with
         | None ->
             if logged() then log_whnf "%ano rule applies" D.depth !depth;
             Stdlib.(steps := n); h, stk
         | Some (t', stk') ->
             if logged() then
               log_whnf "%aapply rewrite rule for %a -> %a"
                 D.depth !depth Raw.sym s term (add_args t' stk');
           incr_steps "rw"; whnf_stk ac cfg t' stk')
    end
  | (Vari x, stk) as r ->
    begin match VarMap.find_opt x cfg.varmap with
    | Some v -> incr_steps "delta(var)"; whnf_stk ac cfg v stk
    | None -> r
    end
  | r -> r

(** {b NOTE} that in {!val:tree_walk} matching with trees involves two
    collections of terms.
    1. The argument stack [stk] of type {!type:stack} which contains the terms
       that are matched against the decision tree.
    2. An array [vars] containing subterms of the argument stack [stk] that
       are filtered by a pattern variable. These terms may be used for
       non-linearity or free-variable checks, or may be bound in the RHS.

    The [bound] array is similar to the [vars] array except that it is used to
    save terms with free variables. *)

(** {b NOTE} in the {!val:tree_walk} function, bound variables involve three
    elements:
    1. a {!constructor:Term.term.Abst} which introduces the bound variable in
       the term;
    2. a {!constructor:Term.term.Vari} which is the bound variable previously
       introduced;
    3. a {!constructor:Tree_type.TC.t.Vari} which is a simplified
       representation of a variable for trees. *)

(** [tree_walk cfg s stk] tries to apply a rewrite rule by matching the stack
    [stk] against the decision tree of [s]. The resulting state of the
    abstract machine is returned in case of success. Even if matching fails,
    the stack [stk] may be imperatively updated since a reduction step taken
    in elements of the stack is preserved (this is done using
    {!constructor:Term.term.TRef}). *)

and tree_walk : config -> sym -> stack -> (term * stack) option =
  fun cfg s stk ->
  let (lazy capacity, lazy tree) = cfg.dtree s in
  let open Tree in
  let ws = init_walk capacity stk in
  let rec walk tree ws =
    let {vars;cursor;vars_id;stk;_} = ws in
    if logged() then
      log_rew "%awalk %a %a %d %a" D.depth !depth
        sym s (D.list term) stk cursor
        (D.map VarMap.iter Raw.var "," D.int ";") vars_id;
    let open Tree_type in
    match tree with
    | Fail -> None
    | Leaf(rhs_subst, r) -> (* Apply the RHS substitution *)
        Some(walk_leaf ws rhs_subst r)
    | Cond{ok; cond=CondNL((i,vi as pi),(j,vj as pj)); fail} ->
        if logged() then
          log_rew "%aCondNL(%d[%a],%d[%a]) %a ≟ %a" D.depth !depth
            i (Array.pp D.int ",") vi j (Array.pp D.int ",") vj
            Raw.term vars.(i) Raw.term vars.(j);
        let test =
          deep_log "NL"
            (walk_cond_nl (eq_modulo (whnf Ac.ac_dflt) cfg) ws) (pi,pj) in
        if test then walk ok ws else walk fail ws
    | Cond({ok; cond=CondFV(i,xs); fail}) ->
        let test =
          walk_cond_fv (snf (whnf Ac.ac_dflt cfg)) ws (i,xs) in
        if test then walk ok ws else walk fail ws
    | Eos(l, r)                                                    ->
        let next = if stk = [] then l else r in
        walk next ws
    | Node({swap; children; store; abstraction; default; product}) ->
        let node = (swap,children,store,abstraction,default,product) in
        (match walk_node (whnf_matched (whnf_stk Ac.ac_dflt cfg)) ws node with
         | Some(next,ws') -> walk next ws'
         | None -> None)
  in
  walk tree ws

let whnf = whnf Ac.ac_dflt


(** {1 Define exposed functions}
    that take optional arguments rather than a config. *)

type 'a reducer = ?tags:rw_tag list -> ctxt -> term -> 'a

let time_reducer (x:'a) (f: 'a reducer): 'a reducer =
  let open Stdlib in let r = ref x in fun ?tags cfg t ->
    Debug.(record_time Rewriting (fun () -> r := f ?tags cfg t)); !r

(** [snf ~dtree c t] computes a snf of [t], unfolding the variables defined in
    the context [c]. The function [dtree] maps symbols to dtrees. *)
let snf_opt : ?dtree:(sym -> dtree) -> term option reducer =
  fun ?dtree ?tags c t ->
  Stdlib.(steps := 0);
  let u = snf (whnf (Config.make ?dtree ?tags c)) t in
  if Stdlib.(!steps = 0) then None else Some u

let snf_opt ?dtree = time_reducer None (snf_opt ?dtree)

let snf : ?dtree:(sym -> dtree) -> term reducer = fun ?dtree ?tags c t ->
  Stdlib.(steps := 0);
  let u = snf (whnf (Config.make ?dtree ?tags c)) t in
  if Stdlib.(!steps = 0) then unfold t else u

let snf ?dtree = time_reducer mk_Kind (snf ?dtree)

let snf_beta t = snf ~tags:[NoRw;NoExpand] [] t

(** [hnf c t] computes a hnf of [t], unfolding the variables defined in the
    context [c], and using user-defined rewrite rules. *)
let hnf : term reducer = fun ?tags c t ->
  Stdlib.(steps := 0);
  let u = hnf (whnf (Config.make ?tags c)) t in
  if Stdlib.(!steps = 0) then unfold t else u

let hnf = time_reducer mk_Kind hnf

(** [eq_modulo c a b] tests the convertibility of [a] and [b] in context
    [c]. WARNING: may have side effects in TRef's introduced by whnf. *)
let eq_modulo : ?tags:rw_tag list -> ctxt -> term -> term -> bool =
  fun ?tags c -> eq_modulo whnf (Config.make ?tags c)

let eq_modulo =
  let open Stdlib in let r = ref false in fun ?tags c t u ->
  Debug.(record_time Rewriting (fun () -> r := eq_modulo ?tags c t u)); !r

(** [pure_eq_modulo c a b] tests the convertibility of [a] and [b] in context
    [c] with no side effects. *)
let pure_eq_modulo : ?tags:rw_tag list -> ctxt -> term -> term -> bool =
  fun ?tags c a b ->
  Timed.pure_test (fun (c,a,b) -> eq_modulo ?tags c a b) (c,a,b)

(** [whnf_opt ?tags c t] returns [None] if [t] is in whnf, and [Some u] where
    [u] is some whnf of [t] otherwise. *)
let whnf_opt : term option reducer = fun ?tags c t ->
  Stdlib.(steps := 0);
  let u = whnf (Config.make ?tags c) t in
  if Stdlib.(!steps = 0) then None else Some u

let whnf_opt = time_reducer None whnf_opt

(** If [t] is headed by an AC symbol, then [partial_ac_nf t] returns its
    AC-canonical form. Otherwise, it returns [t] itself. *)
let partial_ac_nf (t:term): term =
  match get_args t with
  | Symb s, _ when is_modulo s -> cleanup t
  | _ -> unfold t

(** [whnf ?tags c t] returns a whnf of [t] that is in AC-canonical form. *)
let whnf : term reducer = fun ?tags c t ->
  Stdlib.(steps := 0);
  let u = whnf (Config.make ?tags c) t in
  if Stdlib.(!steps = 0) then partial_ac_nf t else u

let whnf = time_reducer mk_Kind whnf

(** If [s] is a non-opaque symbol having a definition, [unfold_sym s t]
   replaces in [t] all the occurrences of [s] by its definition. *)
let unfold_sym_opt : sym -> term -> term option =
  let reduced = Stdlib.ref false in
  let unfold_sym : sym -> (term list -> term) -> term -> term =
    fun s unfold_sym_app ->
    let rec unfold_sym t =
      let h, args = get_args t in
      let args = List.map unfold_sym args in
      match h with
      | Symb s' when s' == s -> Stdlib.(reduced := true); unfold_sym_app args
      | _ ->
          let h =
            match h with
            | Abst(a,b) -> mk_Abst(unfold_sym a, unfold_sym_binder b)
            | Prod(a,b) -> mk_Prod(unfold_sym a, unfold_sym_binder b)
            | Meta(m,ts) -> mk_Meta(m, Array.map unfold_sym ts)
            | LLet(a,t,u) ->
                mk_LLet(unfold_sym a, unfold_sym t, unfold_sym_binder u)
            | _ -> h
          in add_args h args
    and unfold_sym_binder b =
      let x, b = unbind b in bind_var x (unfold_sym b)
    in unfold_sym
  in
  let unfold_sym s =
    if Timed.(!(s.sym_opaq)) then fun t -> t
    else
      match Timed.(!(s.sym_def)) with
      | Some d -> unfold_sym s (add_args d)
      | None ->
          match Timed.(!(s.sym_rules)) with
          | [] -> fun t -> t
          | _ ->
              let cfg = Config.make [] in
              let unfold_sym_app args =
                match tree_walk cfg s args with
                | Some(r,ts) -> add_args r ts
                | None -> add_args (mk_Symb s) args
              in unfold_sym s unfold_sym_app
  in
  fun s t ->
  Stdlib.(reduced := false);
  let r = unfold_sym s t in
  if Stdlib.(!reduced) then Some r else None

let unfold_sym s t =
  match unfold_sym_opt s t with
  | None -> t
  | Some u -> u

(** Dedukti evaluation strategies. *)
type strategy =
  | WHNF (** Reduce to weak head-normal form. *)
  | HNF  (** Reduce to head-normal form. *)
  | SNF  (** Reduce to strong normal form. *)
  | NONE (** Do nothing. *)

type strat =
  { strategy : strategy   (** Evaluation strategy. *)
  ; steps    : int option (** Max number of steps if given. *) }

(** [eval cfg c t] evaluates the term [t] in the context [c] according to
    evaluation configuration [cfg]. *)
let eval : strat -> ctxt -> term -> term = fun s c t ->
  match s.strategy, s.steps with
  | _, Some 0
  | NONE, _ -> t
  | WHNF, None -> whnf c t
  | SNF, None -> snf c t
  | HNF, None -> hnf c t
  (* TODO implement the rest. *)
  | _, Some _ -> wrn WDk None "Number of steps not supported."; t
