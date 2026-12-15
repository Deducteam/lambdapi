open Core open Term
open Common
open Lplib

let dummy_sym =
  create_sym [] Privat (AC true) Eager false (Pos.none "@@") None mk_Kind []

let dummy_trm = mk_Symb dummy_sym

let zint_set : sym option ref = ref None
let trm_empty = ref dummy_trm
let trm_cons = ref dummy_trm
let sym_add, abst_add = ref dummy_sym, ref dummy_trm
let sym_sub, abst_sub = ref dummy_sym, ref dummy_trm
let sym_mul, abst_lmul, abst_rmul = ref dummy_sym,ref dummy_trm,ref dummy_trm
let sym_opp, abst_opp = ref dummy_sym, ref dummy_trm
let sym_ofZ : sym option ref = ref None
let sym_zero : sym option ref = ref None
let sym_one : sym option ref = ref None
let abst_zero : term option ref = ref None
let abst_one : term option ref = ref None
let sym_eq = ref dummy_sym
let sym_lt = ref dummy_sym and sym_le = ref dummy_sym
let sym_gt = ref dummy_sym and sym_ge = ref dummy_sym
let abst_cst = ref dummy_trm
let abst_var = ref dummy_trm
let lia_eq = ref dummy_trm
let lia_le = ref dummy_trm
let lia_lt = ref dummy_trm
let lia_ge = ref dummy_trm
let lia_gt = ref dummy_trm
let top_i = ref dummy_trm

(** Implicit arguments of the arithmetic operators found in the goal. They are
    empty for the operators of lia.lp (on ℤ), and [R; r] for the generic
    operators of ORing.lp ([R] the carrier and [r] the ORing instance). *)
let ring_args : term list option ref = ref None

(** [set_ring args] records the implicit arguments [args] of an operator. *)
let set_ring : term list -> unit = fun args ->
  if !ring_args = None then ring_args := Some args

(** [ring ()] returns the implicit arguments of the operators. *)
let ring () = match !ring_args with Some a -> a | None -> []

(** [carrier ()] returns the implicit argument giving the carrier set of the
    generic environment constructors (enil, econs), if any. *)
let carrier () = match ring () with [] -> [] | a :: _ -> [a]

(** [split_last n l] returns [Some (p, s)] where [s] are the last [n]
    elements of [l] and [p] the others, or [None] if [l] is too short. *)
let split_last : int -> 'a list -> ('a list * 'a list) option = fun n l ->
  let k = List.length l - n in
  if k < 0 then None
  else Some (List.filteri (fun i _ -> i < k) l,
             List.filteri (fun i _ -> i >= k) l)

(** [op_args s n t] returns [Some args] if [t] is the symbol [s] applied to
    its implicit arguments and to [n] explicit arguments [args], recording
    the implicit arguments. *)
let op_args : sym -> int -> term -> term list option = fun s n t ->
  match get_args t with
  | Symb s', args when s' == s ->
      begin match split_last n args with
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
  register "abst_lmul"; (* Z → Z → G : coefficient, expression *)
  register "abst_rmul"; (* Z → Z → G : expression, coefficient *)
  register "abst_opp"; (* G → G *)
  register "abst_var"; (* Z -> G *)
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
    let equal x y = Term.cmp x y = 0
    let hash = Hashtbl.hash
  end)

let map = EMAP.create 100
let rmap = Hashtbl.create 100
let vnum = ref 0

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
  zint_set :=
    (try Some (Builtin.get ss pos [] "zint_set") with Error.Fatal _ -> None);
  trm_empty := mk_Symb (Builtin.get ss pos [] "list_empty");
  trm_cons := mk_Symb (Builtin.get ss pos [] "list_cons");
  sym_add := Builtin.get ss pos [] "zadd";
  sym_sub := Builtin.get ss pos [] "zsub";
  sym_mul := Builtin.get ss pos [] "zmul";
  sym_opp := Builtin.get ss pos [] "zopp";
  let opt name =
    try Some (Builtin.get ss pos [] name) with Error.Fatal _ -> None in
  sym_ofZ := opt "ring_ofZ";
  sym_zero := opt "ring_zero";
  sym_one := opt "ring_one";
  abst_zero := Option.map mk_Symb (opt "abst_zero");
  abst_one := Option.map mk_Symb (opt "abst_one");
  sym_eq := Builtin.get ss pos [] "eq";
  sym_le := Builtin.get ss pos [] "zle";
  sym_lt := Builtin.get ss pos [] "zlt";
  sym_ge := Builtin.get ss pos [] "zge";
  sym_gt := Builtin.get ss pos [] "zgt";

  abst_add := mk_Symb (Builtin.get ss pos [] "abst_add");
  abst_sub := mk_Symb (Builtin.get ss pos [] "abst_sub");
  abst_lmul := mk_Symb (Builtin.get ss pos [] "abst_lmul");
  abst_rmul := mk_Symb (Builtin.get ss pos [] "abst_rmul");
  abst_opp := mk_Symb (Builtin.get ss pos [] "abst_opp");
  abst_cst := mk_Symb (Builtin.get ss pos [] "abst_cst");
  abst_var := mk_Symb (Builtin.get ss pos [] "abst_var");
  lia_eq := mk_Symb (Builtin.get ss pos [] "lia_goal_eq");
  lia_le := mk_Symb (Builtin.get ss pos [] "lia_goal_le");
  lia_lt := mk_Symb (Builtin.get ss pos [] "lia_goal_lt");
  lia_ge := mk_Symb (Builtin.get ss pos [] "lia_goal_ge");
  lia_gt := mk_Symb (Builtin.get ss pos [] "lia_goal_gt");
  top_i := mk_Symb (Builtin.get ss pos [] "⊤ᵢ")

(* The environment constructors receive the carrier as first argument, the
   lia_goal_* lemmas the carrier and the instance. The expressions (AbsZ) do
   not depend on the carrier. *)
let unop op x = mk_Appl(op,x)
let binop op x y = mk_Appl(mk_Appl(op,x),y)
let quadop op x1 x2 x3 x4 = add_args op (ring () @ [x1; x2; x3; x4])

(** [get_env ()] returns the list of abstracted sub-expressions *)
let get_env () =
  let env = ref (add_args !trm_empty (carrier ())) in
  for i = !vnum - 1 downto 0 do
    env := add_args !trm_cons (carrier () @ [Hashtbl.find rmap i; !env])
  done;
  !env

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
  | t ->
      match !sym_ofZ with
      | None -> None
      | Some ofz ->
          match op_args ofz 1 t with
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
    match !sym, !abst with
    | Some s, Some a -> begin
        match op_args s 0 t with Some [] -> Some a | _ -> None
      end
    | _ -> None
  in
  match test sym_zero abst_zero with
  | Some a -> Some a
  | None -> test sym_one abst_one

(** [abst_exp e] converts the term [e] into an abstract expression *)
let abst_exp: (int -> term) -> term -> (term -> term) =
  fun as_int ->
  let rec abst_exp: term -> (term -> term) =
    fun e ->
    let e = unfold e in
    match op_args !sym_add 2 e, op_args !sym_sub 2 e,
          op_args !sym_opp 1 e, op_args !sym_mul 2 e with
    | Some [l; r], _, _, _ ->
        let l' = abst_exp l and r' = abst_exp r in
        fun env -> binop !abst_add (l' env) (r' env)
    | _, Some [l; r], _, _ ->
        let l' = abst_exp l and r' = abst_exp r in
        fun env -> binop !abst_sub (l' env) (r' env)
    | _, _, Some [a], _ ->
        let a' = abst_exp a in
        fun env -> unop !abst_opp (a' env)
    | _, _, _, Some [l; r] when int_lit l <> None ->
        let k = match int_lit l with Some k -> k | None -> assert false in
        let r' = as_int (get_var r) in
        fun _env -> binop !abst_lmul k r'
    | _, _, _, Some [l; r] when int_lit r <> None ->
        let k = match int_lit r with Some k -> k | None -> assert false in
        let l' = as_int (get_var l) in
        fun _env -> binop !abst_rmul l' k
    | _ ->
    match int_lit e with
    | Some c -> fun _env -> unop !abst_cst c
    | None ->
    match ring_cst e with
    | Some c -> fun _env -> c
    | None ->
    match e with
    | Symb _ as s -> begin (* non utilisé? *)
      try
        let c = ignore (Print.int_of_term s); s in
        fun _env -> unop !abst_cst c
      with Print.Not_a_nat ->
        let e' = as_int (get_var s) in
        fun _env -> unop !abst_var e'
      end
    | e ->
        let e' = as_int (get_var e) in
        fun _env -> unop !abst_var e'
  in abst_exp

(** [is_zint t] checks if [t] is the representation of ℤ in Set *)
let is_zint: term -> bool =
  fun a ->
  match !zint_set with
  | None -> true (* generic operators: the carrier is not fixed *)
  | Some z -> match unfold a with Symb s -> s == z | _ -> false

let abst_prop: (int -> term) -> term -> term =
  fun as_int p ->
  let abst_prop: term -> (term -> term) =
    fun p ->
    let p = unfold p in
    let cmp s = Option.map (fun a -> s, a) (op_args s 2 p) in
    match get_args p with
    | Symb s, [a; l; r] when s == !sym_eq && is_zint a ->
        let l' = abst_exp as_int l and r' = abst_exp as_int r in
        if !zint_set = None && !ring_args = None then
          failwith "lia_simpl: no ring operation in the goal";
        fun env -> quadop !lia_eq env (l' env) (r' env) !top_i
    | _ ->
    match List.find_map Fun.id
            [cmp !sym_le; cmp !sym_lt; cmp !sym_ge; cmp !sym_gt] with
    | Some (s, [l; r]) ->
        let l' = abst_exp as_int l and r' = abst_exp as_int r in
        let op =
          if s == !sym_le then !lia_le
          else if s == !sym_lt then !lia_lt
          else if s == !sym_gt then !lia_gt
          else if s == !sym_ge then !lia_ge
          else assert false in
        fun env -> quadop op env (l' env) (r' env) !top_i
    | _ -> fun _env -> failwith "Not an arithmetic goal equality"
  in
  match unfold p with
    Appl(_,p') ->
    let abs = abst_prop p' in
    abs (get_env ())
  | p -> p
