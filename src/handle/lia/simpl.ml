open Core open Term
open Common
open Lplib

let dummy_sym =
  create_sym [] Privat (AC true) Eager false (Pos.none "@@") None mk_Kind []

let dummy_trm = mk_Symb dummy_sym

let zint_set = ref dummy_sym
let trm_empty = ref dummy_trm
let trm_cons = ref dummy_trm
let sym_add, abst_add = ref dummy_sym, ref dummy_trm
let sym_sub, abst_sub = ref dummy_sym, ref dummy_trm
let sym_mul, abst_lmul, abst_rmul = ref dummy_sym,ref dummy_trm,ref dummy_trm
let sym_opp, abst_opp = ref dummy_sym, ref dummy_trm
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
  zint_set := Builtin.get ss pos [] "zint_set";
  trm_empty := mk_Symb (Builtin.get ss pos [] "list_empty");
  trm_cons := mk_Symb (Builtin.get ss pos [] "list_cons");
  sym_add := Builtin.get ss pos [] "zadd";
  sym_sub := Builtin.get ss pos [] "zsub";
  sym_mul := Builtin.get ss pos [] "zmul";
  sym_opp := Builtin.get ss pos [] "zopp";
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

let unop op x = mk_Appl(op,x)
let binop op x y = mk_Appl(mk_Appl(op,x),y)
let quadop op x1 x2 x3 x4 = mk_Appl(mk_Appl(mk_Appl(mk_Appl(op,x1),x2),x3),x4)

(** [get_env ()] returns the list of abstracted sub-expressions *)
let get_env () =
  let env = ref !trm_empty in
  for i = !vnum - 1 downto 0 do
    env := binop !trm_cons (Hashtbl.find rmap i) !env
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

(** [abst_exp e] converts the term [e] into an abstract expression *)
let abst_exp: (int -> term) -> term -> (term -> term) =
  fun as_int ->
  let rec abst_exp: term -> (term -> term) =
    fun e ->
    match unfold e with
    | Appl(Appl(Symb s, l), r) when s == !sym_add ->
        let l' = abst_exp l and r' = abst_exp r in
        fun env -> binop !abst_add (l' env) (r' env)
    | Appl(Appl(Symb s, l), r) when s == !sym_sub ->
        let l' = abst_exp l and r' = abst_exp r in
        fun env -> binop !abst_sub (l' env) (r' env)
    | Appl(Symb s, a) when s == !sym_opp ->
        let a' = abst_exp a in
        fun env -> unop !abst_opp (a' env)
    | Appl(Appl(Symb s, (Symb sl as l)), r)
         when s == !sym_mul && is_int sl.sym_name ->
        let r' = as_int (get_var r) in
        fun _env -> binop !abst_lmul l r'
    | Appl(Appl(Symb s, l), (Symb sr as r))
         when s == !sym_mul && is_int sr.sym_name ->
        let l' = as_int (get_var l) in
        fun _env -> binop !abst_rmul l' r
    | Symb sc as c when is_int sc.sym_name ->
        fun _env -> unop !abst_cst c
    | Symb _ as s -> begin (* non utilisé? *)
      try
        let c = as_int (Print.int_of_term s) in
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
  fun a -> match unfold a with Symb s -> s == !zint_set | _ -> false

let abst_prop: (int -> term) -> term -> term =
  fun as_int p ->
  let abst_prop: term -> (term -> term) =
    fun p ->
    match unfold p with
    | Appl(Appl(Appl(Symb s, a), l), r) when s == !sym_eq && is_zint a ->
        let l' = abst_exp as_int l and r' = abst_exp as_int r in
        fun env -> quadop !lia_eq env (l' env) (r' env) !top_i
    | Appl(Appl(Symb s, l), r)
         when s == !sym_le || s == !sym_lt || s == !sym_ge || s == !sym_gt ->
        let l' = abst_exp as_int l and r' = abst_exp as_int r in
        let op =
          if s == !sym_le then !lia_le
          else if s == !sym_lt then !lia_lt
          else if s == !sym_gt then !lia_gt
          else if s == !sym_ge then !lia_ge
          else if s == !sym_gt then !lia_gt
          else assert false in
        fun env -> quadop op env (l' env) (r' env) !top_i
    | _ -> fun _env -> failwith "Not an arithmetic goal equality"
  in
  match unfold p with
    Appl(_,p') ->
    let abs = abst_prop p' in
    abs (get_env ())
  | p -> p
