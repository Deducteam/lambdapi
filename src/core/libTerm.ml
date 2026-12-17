(** Basic operations on terms. *)

open Term
open Lplib open Extra open Base

(** [is_kind t] tells whether [t] is of the form Π x1, .., Π xn, TYPE. *)
let rec is_kind : term -> bool = fun t ->
  match unfold t with
  | Type -> true
  | Prod(_,b) -> is_kind (subst b mk_Kind)
  | _ -> false

(** [to_var t] returns [x] if [t] is of the form [Vari x] and fails
    otherwise. *)
let to_var : term -> var = fun t ->
  match t with Vari(x) -> x | _ -> assert false

(** {b NOTE} the [Array.map to_var] function is useful when working
   with multiple binders. For example, this is the case when manipulating
   pattern variables ([Patt] constructor) or metatavariables ([Meta]
   constructor).  Remark that it is important for these constructors to hold
   an array of terms, rather than an array of variables: a variable can only
   be substituted when if it is injected in a term (using the [Vari]
   constructor). *)

(** {b NOTE} the result of {!val:to_var} can generally NOT be precomputed. A
    first reason is that we cannot know in advance what variable identifier is
    going to arise when working under binders,  for which fresh variables will
    often be generated. A second reason is that free variables should never be
    “marshaled” (e.g., by the {!module:Sign} module), as this would break the
    freshness invariant of new variables. *)

(** Given a symbol [s], [remove_impl_args s ts] returns the non-implicit
   arguments of [s] among [ts]. *)
let remove_impl_args : sym -> term list -> term list = fun s ts ->
  let rec remove bs ts =
    match (bs, ts) with
    | (true::bs , _::ts) -> remove bs ts
    | (false::bs, t::ts) -> t :: remove bs ts
    | (_        , _    ) -> ts
  in
  remove s.sym_impl ts

(* [count_non_impl_args s ts = List.length (remove_impl_args s ts)] *)
let count_non_impl_args (s:sym) (ts:term list): int =
  let rec aux acc bs ts =
    match bs, ts with
    | true::bs , _::ts -> aux acc bs ts
    | false::bs, _::ts -> aux (acc+1) bs ts
    | _ -> acc + List.length ts
  in
  aux 0 s.sym_impl ts

(* [has_non_impl_arg s ts = count_non_impl_arg s ts > 0] *)
let has_non_impl_arg s ts =
  let rec aux bs ts =
    match bs, ts with
    | true::bs , _::ts -> aux bs ts
    | _, [] -> false
    | _ -> true
  in
  aux s.sym_impl ts

(** [iter f t] applies the function [f] to every node of the term [t] with
   bound variables replaced by [Kind]. Note: [f] is called on already unfolded
   terms only. *)
let iter : (term -> unit) -> term -> unit = fun action ->
  let rec iter t =
    let t = unfold t in
    action t;
    match t with
    | Bvar _ -> assert false
    | Wild
    | Plac _
    | TRef(_)
    | Vari(_)
    | Type
    | Kind
    | Symb(_)     -> ()
    | Patt(_,_,ts)
    | Meta(_,ts)  -> Array.iter iter ts
    | Prod(a,b)
    | Abst(a,b)   -> iter a; iter (subst b mk_Kind)
    | Appl(t,u)   -> iter t; iter u
    | LLet(a,t,u) -> iter a; iter t; iter (subst u mk_Kind)
  in iter

(** [distinct_vars ctx ts] checks that the terms [ts] are distinct
   variables. If so, the variables are returned. *)
let distinct_vars : ctxt -> term array -> var array option = fun ctx ts ->
  let exception Not_unique_var in
  let open Stdlib in
  let vars = ref VarSet.empty in
  let to_var t =
    match Ctxt.unfold ctx t with
    | Vari(x) ->
        if VarSet.mem x !vars then raise Not_unique_var;
        vars := VarSet.add x !vars; x
    | _       -> raise Not_unique_var
  in
  try Some (Array.map to_var ts) with Not_unique_var -> None

(** Symbol name prefix used in [sr.ml] to replace metavariables that must not
    be instantiated when type checking the right hand-side of a rule. /!\ This
    prefix must not be a valid first character of an identifier to not clash
    with user-defined symbols. *)
let sym_meta_prefix = '$'

(** If [ts] is not made of variables or function symbols prefixed by
    [sym_meta_prefix] only, then [nl_distinct_vars ts] returns
    [None]. Otherwise, it returns a pair [(vs, map)] where [vs] is an array of
    variables (of the same size of [ts]) made of the linear variables of [ts]
    and fresh variables for the non-linear variables and the symbols prefixed
    by [sym_meta_prefix], and [map] records by which variable each linear
    symbol prefixed by [sym_meta_prefix] is replaced. *)
let nl_distinct_vars : term array -> (var array * var StrMap.t) option =
  fun ts ->
  let exception Not_a_var in
  let open Stdlib in
  let vars = ref VarSet.empty (* variables already seen (linear or not) *)
  and nl_vars = ref VarSet.empty (* variables occurring more then once *)
  and patt_vars = ref StrMap.empty in
  (* map from pattern variables to actual variables *)
  let rec to_var t =
    match unfold t with
    | Vari(v) ->
        if VarSet.mem v !vars then nl_vars := VarSet.add v !nl_vars
        else vars := VarSet.add v !vars;
        v
    | Symb(f) when f.sym_name <> "" && f.sym_name.[0] = sym_meta_prefix ->
        (* Symbols replacing pattern variables are considered as variables. *)
        let v =
          try StrMap.find f.sym_name !patt_vars
          with Not_found ->
            let v = new_var f.sym_name in
            patt_vars := StrMap.add f.sym_name v !patt_vars;
            v
        in to_var (mk_Vari v)
    | _ -> raise Not_a_var
  in
  let replace_nl_var v = if VarSet.mem v !nl_vars then new_var "_" else v in
  try
    let vs = Array.map to_var ts in
    let vs = Array.map replace_nl_var vs in
    (* We remove non-linear variables from [!patt_vars] as well. *)
    let f n v m = if VarSet.mem v !nl_vars then m else StrMap.add n v m in
    let map = StrMap.fold f !patt_vars StrMap.empty in
    Some (vs, map)
  with Not_a_var -> None

(** [sym_to_var m t] replaces in [t] every symbol [f] by a variable according
   to the map [map]. *)
let sym_to_var : var StrMap.t -> term -> term = fun map ->
  let rec to_var t =
    match unfold t with
    | Symb f -> (try mk_Vari (StrMap.find f.sym_name map) with Not_found -> t)
    | Prod(a,b) -> mk_Prod (to_var a, to_var_binder b)
    | Abst(a,b) -> mk_Abst (to_var a, to_var_binder b)
    | LLet(a,t,u) -> mk_LLet (to_var a, to_var t, to_var_binder u)
    | Appl(a,b)  -> mk_Appl(to_var a, to_var b)
    | Meta(m,ts) -> mk_Meta(m, Array.map to_var ts)
    | Patt _ -> assert false
    | TRef _ -> assert false
    | _ -> t
  and to_var_binder b =
    let (x,b) = unbind b in bind_var x (to_var b)
  in fun t -> if StrMap.is_empty map then t else to_var t

(** [eq_alpha a b] tests the equality modulo alpha of [a] and [b]. *)
let eq_alpha =
  let rec eq a b =
    match unfold a, unfold b with
    | Vari x, Vari y when Term.eq_vars x y -> ()
    | Type, Type
    | Kind, Kind -> ()
    | Symb s1, Symb s2 when s1==s2 -> ()
    | Prod(a1,b1), Prod(a2,b2)
    | Abst(a1,b1), Abst(a2,b2) ->
        eq a1 a2; let _,b1,b2 = Term.unbind2 b1 b2 in eq b1 b2
    | Appl(a1,b1), Appl(a2,b2) ->
        (match get_args a1, get_args a2 with
         | (Symb f,[_]),(Symb g,[_]) when f==g && is_ac f ->
             let al = get_ac f a in
             let bl = get_ac f b in
             if List.length al <> List.length bl then raise Exit;
             List.iter2 eq al bl
         | _ -> eq a1 a2; eq b1 b2)
    | Meta(m1,a1), Meta(m2,a2) when m1 == m2 -> Array.iter2 eq a1 a2
    | LLet(a1,t1,u1), LLet(a2,t2,u2) ->
        eq a1 a2; eq t1 t2; let _,u1,u2 = Term.unbind2 u1 u2 in eq u1 u2
    | Patt(Some i,_,ts), Patt(Some j,_,us) when i=j -> Array.iter2 eq ts us
    | Patt(None,_,_), _ | _, Patt(None,_,_) -> assert false
    | TRef _, _| _, TRef _ -> raise Exit
    | _ -> raise Exit
  in fun a b -> try eq a b; true with Exit -> false

(** [fold id t a] returns term binder [b] with binder name [id] such that
    [subst b t ≡ a]. *)
let fold (x:var) (t:term): term -> term =
  let rec aux u =
    if eq_alpha t u then mk_Vari x
    else
      match unfold u with
      | Appl(a,b) -> mk_Appl(aux a, aux b)
      | Abst(a,b) ->
          let x,b = Term.unbind b in mk_Abst(aux a, Term.bind_var x (aux b))
      | Prod(a,b) ->
          let x,b = Term.unbind b in mk_Prod(aux a, Term.bind_var x (aux b))
      | LLet(a,d,b) ->
          let x,b = Term.unbind b in
          mk_LLet(aux a, aux d, Term.bind_var x (aux b))
      | Meta(m,us) -> mk_Meta(m,Array.map aux us)
      | _ -> u
  in
  aux

(** Free variables of a term. *)
let rec free_vars (t:term): VarSet.t =
  match unfold t with
  | Vari x -> VarSet.add x VarSet.empty
  | Appl(u,v) -> VarSet.union (free_vars u) (free_vars v)
  | Abst(a,b)
  | Prod(a,b) ->
      VarSet.union (free_vars a)
        (let x,b = unbind b in VarSet.remove x (free_vars b))
  | LLet(a,t,b) ->
      VarSet.union (free_vars a)
        (VarSet.union (free_vars t)
           (let x,b = unbind b in VarSet.remove x (free_vars b)))
  | Meta(_,ts) ->
      Array.fold_right
        (fun t acc -> VarSet.union acc (free_vars t)) ts VarSet.empty
  | _ -> VarSet.empty

(** [count_products impl norm a] returns the product arity of the term [a],
    not counting implicit arguments, reducing codomains with [norm] if
    needed. *)
let count_products :
  ?impl:bool list  -> (ctxt -> term -> term) -> ctxt -> term -> int =
  fun ?(impl=[]) norm c ->
  let rec count is_norm impl acc t =
    match unfold t, impl with
    | Prod(_,b), [] -> count false [] (acc + 1) (subst b mk_Kind)
    | Prod(_,b), true::impl -> count false impl acc (subst b mk_Kind)
    | Prod(_,b), false::impl -> count false impl (acc + 1) (subst b mk_Kind)
    | _ -> if is_norm then acc else count true impl acc (norm c t)
  in count false impl 0


(** {1 A total order on terms.}
    It is stable by reduction because it compares normal forms.
    However it is not stable by instantiation (of Meta) and mutation (TRef).
    For efficiency reasons it proceeds like the conversion test:
    the normal form is computed lazily, by performing weak head
    reduction and comparing heads. If heads have the same constructor
    proceed recursively on subterms (left to right lexico order). If
    they differ, they are ordered according to the constructor tag.

    Note: bound variables are greater than free variable. Hence, in
      [λx. λy. f(x,y,z)], we have [z<x<y] because [x] becomes free before [y].

    Currently, it is not antisymmetric: instances of the same Meta are all
    equal. Patt are ordered by their position, and undefined TRefs are
    deemed equal. This should not be an issue since we cannot match against
    those constructors. *)

(** Comparing binders, with sharing when no reduction is performed *)
let cmp_binder cmp b1 b2 =
  (* [x] is always greater than the variables in [b1] and [b2],
     so the order does not depend on the choice of [x]. *)
  let (x,t1,t2) = unbind2 b1 b2 in
  let (c,t1',t2') = cmp t1 t2 in
  let b1' = if t1==t1' then b1 else bind_var x t1' in
  let b2' = if t2==t2' then b2 else bind_var x t2' in
  (c, b1', b2')

(** [norm_cmp norm a b] compares terms [a] and [b] which are {b assumed to
    be in whnf}. Both terms are split into a head and a stack of arguments.
    Arity (length of stack) is compared first, then heads are normalized and
    compared as necessary, and finally arguments are compared in a lexicographic
    order. The function returns the result of the comparison, and the
    reducts of [a] and [b] that could be discriminated. 

    {b NOTE:} Heads are compared according to the tag of their
    head constructor (cf function [cmp_tag]).

    {b NOTE:} the AC case is slightly optimized. *)
let norm_cmp norm : term effectful_comparison_function =
  let rec cmp t1 t2 = cmp_hnf (norm t1) (norm t2)

  and cmp_hnf t1 t2 =
    match get_args t1, get_args t2 with
    (* AC case *)
    | (Symb f,[_;_]),(Symb g,[_;_]) when f==g && is_ac f ->
        let l1 = get_ac f t1 in
        let l2 = get_ac f t2 in
        sharing_lex pure_compare (lex_list cmp_hnf)
          (fun _ l -> add_ac f l)
          t1 t2 (List.length l1,l1) (List.length l2,l2)
    (* Non-AC case *)
    | (h1,stk1), (h2,stk2) -> 
        (* 3-way lexico: first compare # of arguments, then the head, and
           the arguments (left to right) *)
        sharing_lex3 pure_compare cmp_head (lex_list cmp)
          (fun _ h stk -> add_args h stk)
          t1 t2 (List.length stk1, h1,stk1) (List.length stk2, h2, stk2)

  and cmp_head t1 t2 =
    match unfold t1, unfold t2 with
    (* Diagonal cases *)
    | Vari x, Vari x' -> (compare_vars x x',t1,t2)
    | Type, Type
    | Kind, Kind
    | Wild, Wild -> (0,t1,t2)
    | Symb s, Symb s' -> (Sym.compare s s', t1,t2)
    | Prod(t,u), Prod(t',u') ->
        sharing_lex cmp (cmp_binder cmp)
          (fun t u->mk_Prod(t,u)) t1 t2 (t,u) (t',u')
    | Abst(t,u), Abst(t',u') ->
        sharing_lex cmp (cmp_binder cmp)
          (fun t u->mk_Abst(t,u)) t1 t2 (t,u) (t',u')
    | LLet(a,t,u), LLet(a',t',u') ->
        sharing_lex3 cmp cmp (cmp_binder cmp)
          (fun a t u->mk_LLet(a,t,u)) t1 t2 (a,t,u) (a',t',u')
    (* Non antisymmetric case: Meta. We could compare the instances
       but it does not seem useful *)
    | Meta(m,_ts), Meta(m',_ts') -> (Meta.compare m m', t1, t2)
    | Patt(i,_,_), Patt(i',_,_) -> (Stdlib.compare i i', t1, t2)
    | TRef _, TRef _ -> (0,t1,t2)
    (* Absurd cases *)
    | Appl _, _ | _, Appl _ -> assert false
    | Bvar _, _ | _, Bvar _ -> assert false
    (* Non-diagonal cases *)
    | t, t' -> (Base.cmp_tag t t', t, t') in

 (* assuming here that t1 and t2 are normalized,
    otherwise call cmp. Maybe we can check... *)
  fun t1 t2 -> cmp_hnf t1 t2

