(** Evaluation and conversion. *)

open Lplib open Extra
open Common open Error open Debug
open Term
open Print
let term = Ac.term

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

(** Logging function for whnf. *)
let log_whnf = Logger.make 'w' "whnf" "whnf"
let _ = Ac.logger := log_whnf (* AC reuses whnf logger *)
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

(** Counter used to preserve physical equality in {!val:whnf}. *)
let steps : int Stdlib.ref = Stdlib.ref 0
let _ = Ac.set_steps steps
let incr_steps k =
  Stdlib.incr steps;
  log_whnf "## %s step: %d" k Stdlib.(!steps)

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
    if Logger.log_enabled() then log_snf "snf %a" term t;
    let t = whnf t in
    if Logger.log_enabled() then log_snf "whnf = %a" term t;
    match t with
    | Vari _
    | Type
    | Kind
    | Symb _
    | Plac _ (* may happen when reducing coercions *)
      -> t
    | LLet(_,t,b) -> snf (subst b t)
    | Prod(a,b) ->
      mk_Prod(snf a, let x,b = unbind b in bind_var x (snf b))
    | Abst(a,b) ->
      mk_Abst(snf a, let x,b = unbind b in bind_var x (snf b))
    | Appl(t,u) -> mk_Appl(snf t, snf u)
    | Meta(m,ts) -> mk_Meta(m, Array.map snf ts)
    | Patt(i,n,ts) -> mk_Patt(i,n,Array.map snf ts)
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

(** [eq_modulo whnf a b] tests the convertibility of [a] and [b] using
    [whnf]. *)
let _eq_modulo : (config -> term -> term) -> config -> term -> term -> bool =
  fun whnf ->
  let rec eq : config -> (term * term) list -> unit = fun cfg l ->
    match l with
    | [] -> ()
    | (a,b)::l ->
    if Logger.log_enabled () then log_conv "eq: %a ≡ %a" term a term b;
    if LibTerm.eq_alpha a b then eq cfg l else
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
    let a = whnf cfg a and b = whnf cfg b in
    if Logger.log_enabled () then log_conv "whnf: %a ≡ %a" term a term b;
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
    | (Abst(_ ,b), t | t, Abst(_ ,b)) when Timed.(!eta_equality) ->
      let x,b = unbind b in eq cfg ((b, mk_Appl(t, mk_Vari x))::l)
    | Meta(m1,a1), Meta(m2,a2) when m1 == m2 ->
      eq cfg (if a1 == a2 then l else List.add_array2 a1 a2 l)
    | Appl(t1,u1), Appl(t2,u2) -> eq cfg ((u1,u2)::(t1,t2)::l)
    | Bvar _, _ | _, Bvar _ -> assert false
    | _ -> raise Exit
  in
  fun cfg a b ->
  if Logger.log_enabled () then log_conv "eq_modulo: %a ≡ %a" term a term b;
  try eq cfg [(a,b)]; true
  with Exit -> if Logger.log_enabled () then log_conv "failed"; false

let eq_modulo norm cfg t = Ac.eq_modulo Timed.(!eta_equality) (norm cfg) t

(** Abstract machine stack. *)
type stack = term list

(** [to_tref t] transforms {!constructor:Appl} into
   {!constructor:TRef}. *)
let to_tref : term -> term = fun t ->
  match t with
  | TRef _ -> t
  | (Appl _|LLet _) -> mk_TRef(Timed.ref(Some t))
  | Symb s when s.sym_prop <> Const -> mk_TRef(Timed.ref(Some t))
  | t when Ac.is_ac_whnf t -> mk_TRef(Timed.ref(Some t))
  | t -> t

(** {1 Define the main {!whnf} function that takes a {!config} as argument} *)
let depth = Stdlib.ref 0
let deep f x =
  incr depth;
  match f x with
  | v -> decr depth; v
  | exception e -> decr depth; raise e

let deep_log info f x =
  incr depth;
  log_whnf"%aentering %s" D.depth !depth info;
  match f x with
  | v ->
      log_whnf"%aexiting %s" D.depth !depth info;
      decr depth;
      v
  | exception e ->
      log_whnf"%aaborting %s" D.depth !depth info;
      decr depth;
      raise e

(** [whnf cfg t] computes a whnf of the term [t] wrt configuration [c]. *)
let rec whnf : Ac.cfg -> config -> term -> term = fun ac cfg t ->
  let n = Stdlib.(!steps) in
  let u, stk = whnf_stk ac cfg t [] in
  let t' =
    if Stdlib.(!steps) <> n then add_args u stk else unfold t in
  if Ac.is_ac_whnf t then Ac.tag_full_ac t' else t'

(** [whnf_stk cfg t stk] computes a whnf of [add_args t stk] wrt
    configuration [c]. *)
and whnf_stk : Ac.cfg -> config -> term -> stack -> term * stack =
 fun ac cfg t stk ->
  if Logger.log_enabled () then
    log_whnf "%awhnf_stk%a %a %a"
      D.depth !depth Ac.cfg ac term t (D.list term) stk;
  if Ac.is_full_ac_whnf t then t,stk else
  let n = Stdlib.(!steps) in
  let t =
    if Ac.is_ac_whnf t then
      (Ac.log_ac "%aAC already in whnf: %a"
         D.depth !depth term t;incr Ac.ac_cut; t)
    else Ac.whnf_ac ac (deep (fun ac t -> whnf ac cfg t)) t in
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
  | Symb f, stk when Ac.is_current_ac_sym ac f -> t, stk
  | (Symb s as h, stk) as r ->
    begin match Timed.(!(s.sym_def)) with
      (* The invariant that defined symbols are subject to no
         rewriting rules is false during indexing for websearch;
         that's the reason for the when in the next line *)
    | Some t when Tree_type.is_empty (cfg.dtree s) ->
      if Timed.(!(s.sym_opaq)) || not cfg.Config.expand_defs then r
      else (incr_steps "delta"; whnf_stk ac cfg t stk)
    | None when not cfg.Config.rewrite -> r
    | None when Ac.is_current_ac_sym ac s -> r
    | _ ->
        (* FIXME: steps may go back if tree_walk performed steps *)
      (match Ac.ac_walk (tree_walk cfg) s stk with
       | None -> Ac.log_ac "%ano rule applies; steps(%d) now: %d"
                   D.depth !depth n Stdlib.(!steps);
                 Stdlib.(steps := n); h, stk
       | Some (t', stk') ->
           if Logger.log_enabled () then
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
  let vars = Array.make capacity mk_Kind in (* dummy terms *)
  let bound = Array.make capacity None in
  (* [walk tree stk cursor vars_id id_vars] where [stk] is the stack of terms
     to match and [cursor] the cursor indicating where to write in the [vars]
     array described in {!module:Term} as the environment of the RHS during
     matching. [vars_id] maps the free variables contained in the term to the
     indexes defined during tree build, and [id_vars] is the inverse mapping
     of [vars_id]. *)
  let rec walk tree stk cursor vars_id id_vars =
    if Logger.log_enabled() then
      log_rew "%awalk %a %a %d %a" D.depth !depth
        sym s (D.list term) stk cursor
        (D.map VarMap.iter Raw.var "," D.int ";") vars_id;
    let open Tree_type in
    match tree with
    | Fail -> None
    | Leaf(rhs_subst, r) -> (* Apply the RHS substitution *)
        (* Allocate an environment where to place terms coming from the
           pattern variables for the action. *)
        assert (List.length rhs_subst = r.vars_nb);
        let env_len = r.vars_nb + r.xvars_nb in
        let env = Array.make env_len None in
        (* Retrieve terms needed in the action from the [vars] array. *)
        let f (pos, (slot, xs)) =
          match bound.(pos) with
          | Some(_) -> env.(slot) <- bound.(pos)
          | None    ->
              let var id = try IntMap.find id id_vars
                           with Not_found -> assert false in
              let xs = Array.map var xs in
              env.(slot) <- Some(bind_mvar xs vars.(pos))
        in
        List.iter f rhs_subst;
        (* Complete the array with fresh meta-variables if needed. *)
        for i = r.vars_nb to env_len - 1 do
          env.(i) <- Some(bind_mvar [||] (mk_Plac false))
        done;
        Some (subst_patt env r.rhs, stk)
    | Cond({ok; cond; fail})                              ->
        let next =
          match cond with
          | CondNL((i,vi), (j,vj)) ->
              if Logger.log_enabled() then
                log_rew "%aCondNL(%d[%a],%d[%a]) %a ≟ %a" D.depth !depth
                  i (Array.pp D.int ",") vi j (Array.pp D.int ",") vj
                  Raw.term vars.(i) Raw.term vars.(j);
              let var id = try IntMap.find id id_vars
                           with Not_found -> assert false in
              let vj = Array.map var vj in
              let bj = bind_mvar vj vars.(j) in
              let vi = Array.map (fun id -> mk_Vari (var id)) vi in
              let tj = msubst bj vi in
              if deep_log "NL"
                   (eq_modulo (whnf Ac.ac_dflt) cfg vars.(i)) tj then ok
              else fail
          | CondFV(i,xs) ->
              let allowed =
                (* Variables that are allowed in the term. *)
                let fn id =
                  try IntMap.find id id_vars with Not_found -> assert false
                in
                Array.map fn xs
              in
              let forbidden =
                (* Term variables forbidden in the term. *)
                IntMap.filter (fun id _ -> not (Array.mem id xs)) id_vars
              in
              (* Ensure there are no variables from [forbidden] in [b]. *)
              let no_forbidden b =
                not (IntMap.exists (fun _ x -> occur_mbinder x b)
                       forbidden)
              in
              (* We first attempt to match [vars.(i)] directly. *)
              let b = bind_mvar allowed vars.(i) in
              if no_forbidden b
              then (bound.(i) <- Some b; ok) else
              (* As a last resort we try matching the SNF. *)
              let b = bind_mvar allowed (snf (whnf Ac.ac_dflt cfg) vars.(i)) in
              if no_forbidden b
              then (bound.(i) <- Some b; ok)
              else fail
        in
        walk next stk cursor vars_id id_vars
    | Eos(l, r)                                                    ->
        let next = if stk = [] then l else r in
        walk next stk cursor vars_id id_vars
    | Node({swap; children; store; abstraction; default; product}) ->
        match List.destruct stk swap with
        | exception Not_found     -> None
        | (left, examined, right) ->
        if TCMap.is_empty children && abstraction = None && product = None
        (* If there is no specialisation tree, try directly default case. *)
        then
          let fn t =
            let cursor =
              if store then (vars.(cursor) <- examined; cursor + 1)
              else cursor
            in
            let stk = List.reconstruct left [] right in
            walk t stk cursor vars_id id_vars
          in
          Option.bind default fn
        else
          let s = Stdlib.(!steps) in
          let (t, args) = deep (whnf_stk Ac.ac_dflt cfg examined) [] in
          let args = if store then List.map to_tref args else args in
          (* If some reduction has been performed by [whnf_stk] ([steps <>
             0]), update the value of [examined] which may be stored into
             [vars]. *)
          if Stdlib.(!steps) <> s then
            begin
              match examined with
              | TRef(v) ->
                  incr Ac.shr;
                  log_whnf (Color.yel"update: %a ==> %a")
                    (D.option term) Timed.(!v) term (add_args t args);
                  Timed.(v := Some(add_args t args))
              | _       -> ()
            end;
          let cursor =
            if store then (vars.(cursor) <- add_args t args; cursor + 1)
            else cursor
          in
          (* [default ()] carries on the matching on the default branch of the
             tree. Nothing is added to the stack. *)
          let default () =
            let fn d =
              let stk = List.reconstruct left [] right in
              walk d stk cursor vars_id id_vars
            in
            Option.bind default fn
          in
          (* [walk_binder a  b  id tr]  matches  on  binder  [b]  of type  [a]
             introducing variable  [id] and branching  on tree [tr].  The type
             [a] and [b] substituted are re-inserted in the stack.*)
          let walk_binder a b id tr =
            let (bound, body) = unbind b in
            let vars_id = VarMap.add bound id vars_id in
            let id_vars = IntMap.add id bound id_vars in
            let stk = List.reconstruct left (a::body::args) right in
            walk tr stk cursor vars_id id_vars
          in
          match t with
          | Type       ->
              begin
                try
                  let matched = TCMap.find TC.Type children in
                  let stk = List.reconstruct left args right in
                  walk matched stk cursor vars_id id_vars
                with Not_found -> default ()
              end
          | Symb(s)    ->
              let cons = TC.Symb(s.sym_path, s.sym_name, List.length args) in
              begin
                try
                  (* Get the next sub-tree. *)
                  let matched = TCMap.find cons children in
                  (* Re-insert the arguments the symbol is applied to in the
                     stack. *)
                  let stk = List.reconstruct left args right in
                  walk matched stk cursor vars_id id_vars
                with Not_found -> default ()
              end
          | Vari(x)    ->
              begin
                try
                  let id = VarMap.find x vars_id in
                  let matched = TCMap.find (TC.Vari(id)) children in
                  (* Re-insert the arguments the variable is applied to in the
                     stack. *)
                  let stk = List.reconstruct left args right in
                  walk matched stk cursor vars_id id_vars
                with Not_found -> default ()
              end
          | Abst(a, b) ->
              begin
                match abstraction with
                | None        -> default ()
                | Some(id,tr) -> walk_binder a b id tr
              end
          | Prod(a, b) ->
              begin
                match product with
                | None        -> default ()
                | Some(id,tr) -> walk_binder a b id tr
              end
          | Kind
          | Patt _
          | Meta(_, _) -> default ()
          | Plac _     -> assert false
             (* Should not appear in typechecked terms. *)
          | TRef(_)    -> assert false (* Should be reduced by [whnf_stk]. *)
          | Appl(_)    -> assert false (* Should be reduced by [whnf_stk]. *)
          | LLet(_)    -> assert false (* Should be reduced by [whnf_stk]. *)
          | Bvar _     -> assert false
          | Wild       -> assert false (* Should not appear in terms. *)
  in
  walk tree stk 0 VarMap.empty IntMap.empty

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
  | _, Some _ -> wrn None "Number of steps not supported."; t
