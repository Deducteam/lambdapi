open Core open Term
open Common
open Lplib

let dummy_symb =
  create_sym [] Privat Const Eager false (Pos.none "ring_dummy_symb")
    None mk_Kind []

let dummy_trm = mk_Symb dummy_symb

type ring_builtins = {
    mutable zint_set : sym;
    mutable trm_empty : term; mutable trm_cons : term;
    mutable sym_add : sym; mutable abst_add : term;
    mutable sym_sub : sym; mutable abst_sub : term;
    mutable sym_mul : sym; mutable abst_mul : term;
    mutable sym_opp : sym; mutable abst_opp : term;
    mutable sym_ofZ : sym;
    mutable sym_zero : sym; mutable abst_zero : term;
    mutable sym_one : sym; mutable abst_one : term;
    mutable sym_eq : sym; mutable trm_eq : term;
    mutable sym_le : sym; mutable trm_le : term;
    mutable sym_lt : sym; mutable trm_lt : term;
    mutable sym_ge : sym; mutable trm_ge : term;
    mutable sym_gt : sym; mutable trm_gt : term;
    mutable abst_cst : term; mutable abst_var : term;
    mutable var_zero : term; mutable var_succ : term;
    mutable top_i : term;
  }

let ring_builtins = {
    zint_set = dummy_symb;
    trm_empty = dummy_trm; trm_cons = dummy_trm;
    sym_add = dummy_symb; abst_add = dummy_trm;
    sym_sub = dummy_symb; abst_sub = dummy_trm;
    sym_mul = dummy_symb; abst_mul = dummy_trm;
    sym_opp = dummy_symb; abst_opp = dummy_trm;
    sym_ofZ = dummy_symb;
    sym_zero = dummy_symb; abst_zero = dummy_trm;
    sym_one = dummy_symb; abst_one = dummy_trm;
    sym_eq = dummy_symb; trm_eq = dummy_trm;
    sym_le = dummy_symb; trm_le = dummy_trm;
    sym_lt = dummy_symb; trm_lt = dummy_trm;
    sym_ge = dummy_symb; trm_ge = dummy_trm;
    sym_gt = dummy_symb; trm_gt = dummy_trm;
    abst_cst = dummy_trm; abst_var = dummy_trm;
    var_zero = dummy_trm; var_succ = dummy_trm;
    top_i = dummy_trm;
  }

(** Implicit arguments of the arithmetic operators found in the goal. They are
    empty for the operators of oring_norm.lp (on ℤ), and [R; r] for the
    generic operators of ORing.lp ([R] the carrier and [r] the
    ORing instance). *)
let ring_args : term list option ref = ref None

(** [set_ring args] records the implicit arguments [args] of an operator. *)
let set_ring : term list -> unit = fun args ->
  if !ring_args = None then ring_args := Some args

(** [ring ()] returns the implicit arguments of the operators. *)
let ring () = match !ring_args with Some a -> a | None -> []

(** [carrier ()] returns the implicit argument giving the carrier set of the
    environment list constructors (list_empty, list_cons), if any. *)
let carrier () = match ring () with [] -> [] | a :: _ -> [a]

(** [op_args s n t] returns [Some args] if [t] is the symbol [s] applied to
    its implicit arguments and to [n] explicit arguments [args], recording
    the implicit arguments. *)
let op_args : sym -> int -> term -> term list option = fun s n t ->
  match get_args t with
  | Symb s', args when s' == s ->
      begin match List.split_nlast n args with
      | Some (imp, args) -> set_ring imp; Some args
      | None -> None
      end
  | _ -> None

(** [register name] registers the builtin [name] unless it is already
    registered *)
let register: string -> unit =
  fun name ->
  if not (Hashtbl.mem Builtin.htbl name) then
    Builtin.register name Builtin.no_check

let _ =
  register "list_empty"; (* Π [a], list a *)
  register "list_cons"; (* Π [a], a → list a → list a *)
  register "zint_set"; (* representation of ℤ in Set *)
  register "zadd";  (* Z → Z → Z *)
  register "zsub";  (* Z → Z → Z *)
  register "zmul";  (* Z → Z → Z *)
  register "zopp";  (* Z → Z *)
  register "ring_ofZ"; (* optional: Π [R] [r], ℤ → R, embedding of ℤ *)
  register "ring_zero"; (* optional: Π [R] [r], R *)
  register "ring_one"; (* optional: Π [R] [r], R *)
  register "abst_zero"; (* optional: G, interpreted as ring_zero *)
  register "abst_one"; (* optional: G, interpreted as ring_one *)

  register "eq";  (* Z → Z → Prop *)

  register "abst_add"; (* G → G → G *)
  register "abst_sub"; (* G → G → G *)
  register "abst_mul"; (* G → G → G *)
  register "abst_opp"; (* G → G *)
  register "abst_var"; (* N -> G *)
  register "abst_var_zero"; (* N, index of the first variable *)
  register "abst_var_succ"; (* N -> N, next index *)
  register "abst_cst"; (* Z -> G *)
  register "⊤ᵢ"; (* ⊤ *)
  register "zle"; (* Z → Z → B *)
  register "zlt"; (* Z → Z → B *)
  register "zge"; (* Z → Z → B *)
  register "zgt"; (* Z → Z → B *)
  register "lia_goal_eq";  (* (ρ: Env) (e1 e2: AbsZ) :
  π (istrue (eqP (norm e1) (norm e2))) → π (toZ ρ e1 = toZ ρ e2) *)
  register "lia_goal_le";  (* (ρ: Env) (e1 e2: AbsZ) :
  π (istrue (pGe (norm (AbsSub e2 e1)))) → π (toZ ρ e1 ≤ toZ ρ e2) *)
  register "lia_goal_lt";  (* (ρ: Env) (e1 e2: AbsZ) :
  π (istrue (pGt (norm (AbsSub e2 e1)))) → π (toZ ρ e1 < toZ ρ e2) *)
  register "lia_goal_ge";  (* (ρ: Env) (e1 e2: AbsZ) :
  π (istrue (pGe (norm (AbsSub e1 e2)))) → π (toZ ρ e1 ≥ toZ ρ e2) *)
  register "lia_goal_gt"   (* (ρ: Env) (e1 e2: AbsZ) :
  π (istrue (pGt (norm (AbsSub e1 e2)))) → π (toZ ρ e1 > toZ ρ e2) *)

module EMAP = Hashtbl.Make(
  struct
    type t = term
    let equal x y = LibTerm.eq_alpha x y
    let hash = Hashtbl.hash
  end)

let map = EMAP.create 100 (* maps terms to environment entries (ints) *)
let rmap = Hashtbl.create 100 (* reverse map *)
let vnum = ref 0  (* number of entries *)

(** [get_var e] returns the variable number (starting from 0) associated to
    expression [e] *)
let get_var e =
  match EMAP.find_opt map e with
  | Some v -> v
  | None ->
      let v = !vnum in
      incr vnum; EMAP.add map e v; Hashtbl.add rmap v e; v

(** [lia_init ss pos] initializes hash-tables and global symbols *)
let lia_init: Sig_state.t -> Pos.popt -> unit =
  fun ss pos ->
  vnum := 0; EMAP.clear map; Hashtbl.clear rmap;
  ring_args := None;

  (* Z if present *)
  let _ = try ring_builtins.zint_set <- Builtin.get ss pos [] "zint_set"
          with _ -> () in

  (* list constructors for assembling the environment containing blackbox
     expressions *)
  ring_builtins.trm_empty <- mk_Symb (Builtin.get ss pos [] "list_empty");
  ring_builtins.trm_cons <- mk_Symb (Builtin.get ss pos [] "list_cons");

  (* representations of Z elements if present *)
  let _ = try
      ring_builtins.sym_ofZ <- Builtin.get ss pos [] "ring_ofZ"
    with Error.Fatal _ -> () in
  let _ = try
      ring_builtins.sym_zero <- Builtin.get ss pos [] "ring_zero"
    with Error.Fatal _ -> () in
  let _ = try
      ring_builtins.sym_one <- Builtin.get ss pos [] "ring_one"
    with Error.Fatal _ -> () in

  (* concrete arithmetic operators recognized in the goal *)
  ring_builtins.sym_add <- Builtin.get ss pos [] "zadd";
  ring_builtins.sym_sub <- Builtin.get ss pos [] "zsub";
  ring_builtins.sym_mul <- Builtin.get ss pos [] "zmul";
  ring_builtins.sym_opp <- Builtin.get ss pos [] "zopp";

  (* concrete relational operators recognized in the goal*)
  ring_builtins.sym_eq <- Builtin.get ss pos [] "eq";
  ring_builtins.sym_le <- Builtin.get ss pos [] "zle";
  ring_builtins.sym_lt <- Builtin.get ss pos [] "zlt";
  ring_builtins.sym_ge <- Builtin.get ss pos [] "zge";
  ring_builtins.sym_gt <- Builtin.get ss pos [] "zgt";

  (* abstraction constructors *)
  ring_builtins.abst_add <- mk_Symb (Builtin.get ss pos [] "abst_add");
  ring_builtins.abst_sub <- mk_Symb (Builtin.get ss pos [] "abst_sub");
  ring_builtins.abst_mul <- mk_Symb (Builtin.get ss pos [] "abst_mul");
  ring_builtins.abst_opp <- mk_Symb (Builtin.get ss pos [] "abst_opp");
  ring_builtins.abst_cst <- mk_Symb (Builtin.get ss pos [] "abst_cst");
  ring_builtins.abst_var <- mk_Symb (Builtin.get ss pos [] "abst_var");
  ring_builtins.var_zero <- mk_Symb (Builtin.get ss pos [] "abst_var_zero");
  ring_builtins.var_succ <- mk_Symb (Builtin.get ss pos [] "abst_var_succ");

  (* abstract representation of Z 0 and 1 *)
  let _ = try
      ring_builtins.abst_zero <- mk_Symb (Builtin.get ss pos [] "abst_zero")
    with Error.Fatal _ -> () in
  let _ = try
      ring_builtins.abst_one <- mk_Symb (Builtin.get ss pos [] "abst_one")
    with Error.Fatal _ -> () in

(* abstraction theorems for supported comparisons *)
(*for example, a "<" comparison is proved by applying the following theorem
  where e1 and e2 are the computed abstractions of the comparison arguments:

  lia_lt [R : Set] [r : ORing R] (ρ : Env R) (e1 e2 : AbsZ) :
  π (istrue (pGt (norm (AbsSub e2 e1)))) → π (toR ρ e1 < toR ρ e2)
*)
  ring_builtins.trm_eq <- mk_Symb (Builtin.get ss pos [] "lia_goal_eq");
  ring_builtins.trm_le <- mk_Symb (Builtin.get ss pos [] "lia_goal_le");
  ring_builtins.trm_lt <- mk_Symb (Builtin.get ss pos [] "lia_goal_lt");
  ring_builtins.trm_ge <- mk_Symb (Builtin.get ss pos [] "lia_goal_ge");
  ring_builtins.trm_gt <- mk_Symb (Builtin.get ss pos [] "lia_goal_gt");

  (* expected proof of reduced goal *)
  ring_builtins.top_i <- mk_Symb (Builtin.get ss pos [] "⊤ᵢ")

(* The environment constructors receive the carrier as first argument, the
   lia_goal_* lemmas the carrier and the instance. The expressions (AbsZ) do
   not depend on the carrier. *)
let unop op x = mk_Appl(op,x)
let binop op x y = mk_Appl(mk_Appl(op,x),y)
let quadop op x1 x2 x3 x4 = add_args op (ring () @ [x1; x2; x3; x4])

(** [get_env ()] returns the list of abstracted sub-expressions *)
let get_env () =
  try
    let env = ref (add_args ring_builtins.trm_empty (carrier ())) in
    for i = !vnum - 1 downto 0 do
      env := add_args ring_builtins.trm_cons
               (carrier () @ [Hashtbl.find rmap i; !env])
    done;
    !env
  with _ -> assert false

(** [var_index k] returns the unary natural number [k] (built with the
    builtins abst_var_zero and abst_var_succ), index of a variable in the
    environment. *)
let var_index : int -> term = fun k ->
  let rec aux k acc =
    if k <= 0 then acc else aux (k-1) (mk_Appl(ring_builtins.var_succ, acc))
  in aux k ring_builtins.var_zero

(** [is_int s] returns true iff [s] is in "'_'[0-9]+" *)
let is_int: string -> bool =
  fun s ->
  String.is_prefix "_" s && try
    ignore (int_of_string (String.sub s 1 (String.length s - 1)));
    true
  with
  | Failure _ -> false

(** [int_lit t] returns [Some k] if [t] is an integer literal [k], or the
    embedding [ofZ k] of an integer literal [k] in a ring. *)
let int_lit : term -> term option = fun t ->
  match unfold t with
  | Symb s as k when is_int s.sym_name -> Some k
  | t -> if ring_builtins.sym_ofZ == dummy_symb then None
         else
          match op_args ring_builtins.sym_ofZ 1 t with
          | Some [k] ->
              begin match unfold k with
              | Symb s as k when is_int s.sym_name -> Some k
              | _ -> None
              end
          | _ -> None

(** [ring_cst t] returns [Some c] if [t] is the zero or the unit of a ring,
    [c] being the corresponding abstract expression. *)
let ring_cst : term -> term option = fun t ->
  let test sym abst =
    if sym == dummy_symb || abst == dummy_trm then None
    else match op_args sym 0 t with Some [] -> Some abst | _ -> None
  in
  match test ring_builtins.sym_zero ring_builtins.abst_zero with
  | Some a -> Some a
  | None -> test ring_builtins.sym_one ring_builtins.abst_one

(** [abst_exp e] converts the term [e] into an abstract expression *)
let abst_exp: (int -> term) -> term -> (term -> term) =
  fun as_int ->
  let rec abst_exp: term -> (term -> term) =
    fun e ->
    let e = unfold e in
    match op_args ring_builtins.sym_add 2 e,
          op_args ring_builtins.sym_sub 2 e,
          op_args ring_builtins.sym_opp 1 e,
          op_args ring_builtins.sym_mul 2 e with
    | Some [l; r], _, _, _ ->
        let l' = abst_exp l and r' = abst_exp r in
        fun env -> binop ring_builtins.abst_add (l' env) (r' env)
    | _, Some [l; r], _, _ ->
        let l' = abst_exp l and r' = abst_exp r in
        fun env -> binop ring_builtins.abst_sub (l' env) (r' env)
    | _, _, Some [a], _ ->
        let a' = abst_exp a in
        fun env -> unop ring_builtins.abst_opp (a' env)
    | _, _, _, Some [l; r] ->
        let l' = abst_exp l and r' = abst_exp r in
        fun env -> binop ring_builtins.abst_mul (l' env) (r' env)
    | _ ->
        match int_lit e with
        | Some c -> fun _env -> unop ring_builtins.abst_cst c
        | None ->
            match ring_cst e with
            | Some c -> fun _env -> c
            | None -> let e' = as_int (get_var e) in
                      fun _env -> unop ring_builtins.abst_var e'
  in abst_exp

(** [is_zint t] checks if [t] is the representation of ℤ in Set *)
let is_zint: term -> bool =
  fun a ->
  if ring_builtins.zint_set == dummy_symb then
    true (* generic operators: the carrier is not fixed *)
  else
    match unfold a with Symb s -> s == ring_builtins.zint_set | _ -> false

let abst_prop: (int -> term) -> term -> term =
  fun as_int p ->
  let abst_prop: term -> (term -> term) =
    fun p ->
    let p = unfold p in
    let cmp s = Option.map (fun a -> s, a) (op_args s 2 p) in
    match get_args p with
    | Symb s, [a; l; r] when s == ring_builtins.sym_eq && is_zint a ->
        let l' = abst_exp as_int l and r' = abst_exp as_int r in
        if ring_builtins.zint_set == dummy_symb && !ring_args = None then
          failwith "oring: no ring operation in the goal";
        fun env -> quadop ring_builtins.trm_eq env (l' env) (r' env)
                     ring_builtins.top_i
    | _ ->
    match List.find_map Fun.id
            [cmp ring_builtins.sym_le;
             cmp ring_builtins.sym_lt;
             cmp ring_builtins.sym_ge;
             cmp ring_builtins.sym_gt] with
    | Some (s, [l; r]) ->
        let l' = abst_exp as_int l and r' = abst_exp as_int r in
        let op =
          if s == ring_builtins.sym_le then ring_builtins.trm_le
          else if s == ring_builtins.sym_lt then ring_builtins.trm_lt
          else if s == ring_builtins.sym_gt then ring_builtins.trm_gt
          else if s == ring_builtins.sym_ge then ring_builtins.trm_ge
          else assert false in
        fun env -> quadop op env (l' env) (r' env) ring_builtins.top_i
    | _ -> fun _env -> failwith "Not an arithmetic goal equality"
  in
  match unfold p with
    Appl(_,p') ->
    let abs = abst_prop p' in
    abs (get_env ())
  | p -> p
