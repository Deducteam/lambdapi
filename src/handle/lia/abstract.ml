(** Proof reconstruction for the lia tactic with equalities
    (see [Solver_optim2]). *)

open Core open Term
open Common
open Lplib
open Solver

type linear_constraint = int array * int
type le_proof = {
    le_left: term;
    le_right: term;
    le_prf:term; (* proof of le_left <= le_right *)
}

let dummy_sym =
  create_sym [] Privat (AC true) Eager false (Pos.none "@@") None mk_Kind []

let dummy_trm = mk_Symb dummy_sym

let trm_top_i = ref dummy_trm
let zint_typ = ref dummy_sym
let zint_set = ref dummy_sym
let trm_0 = ref dummy_trm
let trm_1 = ref dummy_trm
let sym_le, trm_le = ref dummy_sym, ref dummy_trm
let sym_lt, trm_lt = ref dummy_sym, ref dummy_trm
let sym_ge, trm_ge = ref dummy_sym, ref dummy_trm
let sym_gt, trm_gt = ref dummy_sym, ref dummy_trm
let sym_add, trm_add = ref dummy_sym, ref dummy_trm
let sym_sub, trm_sub = ref dummy_sym, ref dummy_trm
let sym_mul, trm_mul = ref dummy_sym, ref dummy_trm
let sym_opp, trm_opp = ref dummy_sym, ref dummy_trm
let trm_lt2le = ref dummy_trm
let trm_ge2le = ref dummy_trm
let trm_gt2le = ref dummy_trm
let trm_le_scale = ref dummy_trm
let trm_le_add2 = ref dummy_trm
let trm_le_sub = ref dummy_trm
let trm_eq2le = ref dummy_trm
let trm_eq2ge = ref dummy_trm
let sym_eq = ref dummy_sym
let trm_nle = ref dummy_trm
let trm_nlt = ref dummy_trm
let trm_nge = ref dummy_trm
let trm_ngt = ref dummy_trm
let sym_not = ref None
let sym_imp = ref None
let sym_bot = ref None
let trm_le_norm = ref dummy_trm
let trm_le_round = ref dummy_trm

module EMAP = Hashtbl.Make(
  struct
    type t = term
    let equal x y = Term.cmp x y = 0
    let hash = Hashtbl.hash
  end)

let map = EMAP.create 100
let rmap = Hashtbl.create 100
let vnum = ref 0

(* arithmetic lemmas used to build the contradictory hypothesis *)

(** [register name] registers the builtin [name] unless it is already
    registered *)
let register: string -> unit =
  fun name ->
  if not (Hashtbl.mem Builtin.htbl name) then
    Builtin.register name Builtin.no_check

let _ =
  register "zlt2le";  (* x < y -> x+1 <= y *)
  register "zge2le";  (* x >= y -> y <= x *)
  register "zgt2le";  (* x > y -> y+1 <= x *)
  register "zle_scale"; (* x <= y -> k*x <= k*y *)
  register "zle_add2";  (* x1<=y1->x2<=y2 -> x1+x2<=y1+y2 *)
  register "zle_sub";   (* x<=y->x-y<=0 *)
  register "zle_norm";  (* e <= 0 -> ⇓(⇑ e) <= 0 *)
  register "zle_round"; (* 0<k -> 0<r -> ⇓(⇑(r + k*a)) <= 0 -> a+1 <= 0 *)
  register "zeq2le"; (* x = y -> x <= y *)
  register "zeq2ge"; (* x = y -> y <= x *)
  register "zint_set"; (* code of ℤ in Set *)
  register "znle"; (* ¬ (x ≤ y) -> y + 1 ≤ x *)
  register "znlt"; (* ¬ (x < y) -> y ≤ x *)
  register "znge"; (* ¬ (x ≥ y) -> x + 1 ≤ y *)
  register "zngt"  (* ¬ (x > y) -> x ≤ y *)

(** [lia_init ss pos] initializes hash-tables and global symbols *)
let lia_init: Sig_state.t -> Pos.popt -> unit =
  fun ss pos ->
  EMAP.clear map;
  Hashtbl.clear rmap;
  vnum := 0;
  zint_typ := Builtin.get ss pos [] "zint";
  zint_set := Builtin.get ss pos [] "zint_set";
  trm_0 := mk_Symb (Builtin.get ss pos [] "z0");
  trm_1 := mk_Symb (Builtin.get ss pos [] "z1");
  sym_le := Builtin.get ss pos [] "zle"; trm_le := mk_Symb !sym_le;
  sym_lt := Builtin.get ss pos [] "zlt"; trm_lt := mk_Symb !sym_lt;
  sym_ge := Builtin.get ss pos [] "zge"; trm_ge := mk_Symb !sym_ge;
  sym_gt := Builtin.get ss pos [] "zgt"; trm_gt := mk_Symb !sym_gt;
  sym_add := Builtin.get ss pos [] "zadd"; trm_add := mk_Symb !sym_add;
  sym_sub := Builtin.get ss pos [] "zsub"; trm_sub := mk_Symb !sym_sub;
  sym_mul := Builtin.get ss pos [] "zmul"; trm_mul := mk_Symb !sym_mul;
  sym_opp := Builtin.get ss pos [] "zopp"; trm_opp := mk_Symb !sym_opp;
  trm_lt2le := Term.mk_Symb (Builtin.get ss pos [] "zlt2le");
  trm_ge2le := Term.mk_Symb (Builtin.get ss pos [] "zge2le");
  trm_gt2le := Term.mk_Symb (Builtin.get ss pos [] "zgt2le");
  trm_le_scale := Term.mk_Symb (Builtin.get ss pos [] "zle_scale");
  trm_le_add2 := Term.mk_Symb (Builtin.get ss pos [] "zle_add2");
  trm_le_sub := Term.mk_Symb (Builtin.get ss pos [] "zle_sub");
  trm_top_i := Term.mk_Symb (Builtin.get ss pos [] "⊤ᵢ");
  trm_le_norm := mk_Symb (Builtin.get ss pos [] "zle_norm");
  trm_le_round := mk_Symb (Builtin.get ss pos [] "zle_round");
  trm_eq2le := mk_Symb (Builtin.get ss pos [] "zeq2le");
  trm_eq2ge := mk_Symb (Builtin.get ss pos [] "zeq2ge");
  trm_nle := mk_Symb (Builtin.get ss pos [] "znle");
  trm_nlt := mk_Symb (Builtin.get ss pos [] "znlt");
  trm_nge := mk_Symb (Builtin.get ss pos [] "znge");
  trm_ngt := mk_Symb (Builtin.get ss pos [] "zngt");
  sym_eq := Builtin.get ss pos [] "eq";
  (* optional symbols *)
  let find s = Extra.StrMap.find_opt s ss.Sig_state.builtins in
  sym_not := find "not"; sym_imp := find "imp"; sym_bot := find "bot"

(** term building functions *)
(* do not make eta-reduction *)
let binop op x y = mk_Appl(mk_Appl(op,x),y)
let mk_add x y = binop !trm_add x y
let mk_sub x y = binop !trm_sub x y
let mk_mul x y = binop !trm_mul x y
let mk_le x y = binop !trm_le x y
let mk_incr x = binop !trm_add x !trm_1
let mk_opp x = mk_Appl (!trm_opp, x)

(** [get_var e] returns the variable number associated to expression [e] *)
let get_var e =
  match EMAP.find_opt map e with
  | Some v -> v
  | None -> incr vnum; EMAP.add map e !vnum; Hashtbl.add rmap !vnum e; !vnum

(** an expression is represented by a list of ordered pairs
    (coefficient, variable number). If variable number is 0, the expression
    is a constant. Its value is the coefficient.
*)
type exp = (int * int) list

(** [abst_addm e (n,v)] adds monom [n,v] to abstract expression [e] *)
let rec abst_addm: exp -> (int*int) -> exp =
  fun e ((n,v) as x) ->
  match e with
    [] -> [n,v]
  | (m,v')::e when v=v' -> (m+n,v)::e
  | y::e -> y::abst_addm e x

(** [abst_add e1 e2] adds the two abstract expressions [e1] and [e2] *)
let abst_add: exp -> exp -> exp =
  fun e1 e2 -> List.fold_left abst_addm e2 e1

(** [abst_opp e] computes the opposite of an abstract expression *)
let abst_opp: exp -> exp =
  fun e -> List.map (fun (n,v) -> (-n,v)) e

(** [abst_sub e1 e2] computes the difference of two abstract expressions *)
let abst_sub: exp -> exp -> exp =
  fun e1 e2 -> abst_add e1 (abst_opp e2)

(** [is_int s] returns true iff [s] is in "'_'[0-9]+" *)
let is_int: string -> bool =
  fun s ->
  String.is_prefix "_" s && try
    ignore (int_of_string (String.sub s 1 (String.length s - 1)));
    true
  with
  | Failure _ -> false

(** [abst_exp e] converts the term [e] into an abstract expression *)
let rec abst_exp: term -> exp =
  fun e ->
  match unfold e with
  | Appl (Appl(Symb s, l), r) when s == !sym_add ->
    abst_add (abst_exp l) (abst_exp r)
  | Appl (Appl(Symb s, l), r) when s == !sym_sub ->
    abst_sub (abst_exp l) (abst_exp r)
  | Appl (Appl(Symb s, l), r) as e when s == !sym_mul ->
    begin
      let r1 = abst_exp l and r2 = abst_exp r in
      match r1,r2 with
      | [v1,0],[v2,0] -> [v1*v2,0]
      | [v1,0],_ -> List.map (fun (x,y) -> (v1*x,y)) r2
      | _,[v2,0] -> List.map (fun (x,y) -> (v2*x,y)) r1
      | _,_ -> let v = get_var e in [1,v]
    end
  | Appl(Symb s, a) when s == !sym_opp -> abst_opp (abst_exp a)
  | Symb s when is_int s.sym_name ->
      let s = s.sym_name in
      [int_of_string (String.sub s 1 (String.length s - 1)),0]
  | Symb _ as s -> begin  (* unused - always fails *)
      try [Print.int_of_term s,0]
      with Print.Not_a_nat -> let v = get_var e in [1,v]
    end
  | e -> let v = get_var e in [1,v]

(** [mk_ctr e n] builds a constraint from an abstract expression
    and the number of abstract variables *)
let mk_ctr: exp -> int -> linear_constraint =
  fun e n ->
  let r = Array.make n 0 in
  let c = ref 0 in
  List.iter (fun (n,x) -> if x=0 then c := n else Array.set r (x-1) n) e;
  (r,!c)

(** [mk_ctrs l] builds constraints from all abstracted expressions of [l] *)
let mk_ctrs l = List.map (fun (p,c) -> (p,mk_ctr c !vnum)) l

(** proof term builders *)

(** [apply3 f x y z] applies the global function [f] on the 3 given
    arguments. *)
let apply3: term -> term -> term -> term -> term =
  fun f x y z -> mk_Appl(mk_Appl(mk_Appl(f,x),y),z)

(** [scale k p] with [p == (h:l<=r)] returns [h': k*l <= k*r])
  where [h':π(k*l <= k*r)] *)
let scale: term -> le_proof -> le_proof =
  fun k {le_prf=h;le_left=l;le_right=r} ->
  let l' = mk_mul k l and r' = mk_mul k r in
  {le_prf=add_args !trm_le_scale [k;!trm_top_i;l;r;h];le_left=l';le_right=r'}

(** [le_add2 (x1,y1,h1) (x2,y2,h2)] with [h1:π(x1<=y1)] and [h2:π(x2<=y2)]
    returns [x1+x2,y1+y2,h] where [h:π(x1+x2<=y1+y2)] *)
let le_add2: le_proof -> le_proof -> le_proof =
  fun {le_left=x1;le_right=y1;le_prf=h1} {le_left=x2;le_right=y2;le_prf=h2} ->
  {le_prf=add_args !trm_le_add2 [x1;y1;x2;y2;h1;h2];
   le_left=mk_add x1 x2;le_right=mk_add y1 y2}

(** [le_sub (x,y,h)] with [h:π(x<=y)]
    returns [x-y,0,h'] where [h':π(x-y<=0)] *)
let le_sub: le_proof -> le_proof =
  fun {le_left=x;le_right=y;le_prf=h} ->
  {le_prf=apply3 !trm_le_sub x y h;le_left=mk_sub x y;le_right= !trm_0}

(** [get_arith_ineq (_,(h,e,_))] where [h:e] returns [Some (l,r,h',abs)]
    where [e <=> l <= r] and [h':π(l<=r)] and [abs] is the abstraction of [e]
    or [None] if the hypothesis is not a supported arithmetic constraint
*)
let get_arith_ineq: ('a * (var*term*'b)) -> (le_proof*exp) option =
  fun (_, (h,p,_)) ->
  let h = mk_Vari h in
  match unfold p with
  | Appl(_, Appl(Appl(Symb s, l), r)) when s == !sym_le ->
    Some ({le_left=l;le_right=r;le_prf=h}, abst_sub (abst_exp l) (abst_exp r))
  | Appl(_, Appl(Appl(Symb s, l), r)) when s == !sym_ge ->
    Some ({le_left=r;le_right=l;le_prf=apply3 !trm_ge2le l r h},
          abst_sub (abst_exp r) (abst_exp l))
  | Appl(_, Appl(Appl(Symb s, l), r)) when s == !sym_lt ->
    Some ({le_left=mk_incr l;le_right=r;le_prf=apply3 !trm_lt2le l r h},
          abst_sub (abst_exp (mk_incr l)) (abst_exp r))
  | Appl(_, Appl(Appl(Symb s, l), r)) when s == !sym_gt ->
    Some ({le_left=mk_incr r;le_right=l;le_prf=apply3 !trm_gt2le l r h},
          abst_sub (abst_exp (mk_incr r)) (abst_exp l))
  | _ -> None

(** [mk_lin as_int nvars cs q] builds the term [cs.x + q] where [cs] holds
    the coefficients of the last [Array.length cs] of the [nvars]
    abstract variables. [as_int n] builds the literal [n >= 0]. *)
let mk_lin: (int -> term) -> int -> int array -> int -> term =
  fun as_int nvars cs q ->
  let mk_int n = if n < 0 then mk_opp (as_int (- n)) else as_int n in
  let offset = nvars - Array.length cs in
  let acc = ref (mk_int q) in
  for i = Array.length cs - 1 downto 0 do
    let c = cs.(i) in
    if c <> 0 then
      let x = Hashtbl.find rmap (offset + i + 1) in
      let m = if c < 0 then mk_opp (mk_mul (as_int (- c)) x)
        else mk_mul (as_int c) x in
      acc := mk_add m !acc
  done;
  !acc

(** arithmetic hypothesis *)
type hyp =
  | Ineq of le_proof * exp
  | Eq of (le_proof * exp) * (le_proof * exp)
  (** the two inequalities [l <= r] and [r <= l] of [l = r] *)

(** [is_sym r t] tells if [t] is the symbol in the option [r] *)
let is_sym: sym option ref -> term -> bool =
  fun r t ->
  match !r, unfold t with Some s, Symb s' -> s == s' | _ -> false

(** [get_neg p] returns [Some q] if [p] is [¬ q] or [q ⇒ ⊥] *)
let get_neg: term -> term option =
  fun p ->
  match unfold p with
  | Appl(n, q) when is_sym sym_not n -> Some q
  | Appl(Appl(i, q), b) when is_sym sym_imp i && is_sym sym_bot b -> Some q
  | _ -> None

(** [is_zint t] checks if [t] is the representation of ℤ in Set *)
let is_zint: term -> bool =
  fun a -> match unfold a with Symb s -> s == !zint_set | _ -> false

(** [get_arith (_,(h,e,_))] where [h:e] returns the arithmetic hypothesis
    corresponding to [e], or [None] if it is not supported *)
let get_arith: ('a * (var*term*'b)) -> hyp option =
  fun ((_, (h,p,_)) as hyp) ->
  match get_arith_ineq hyp with
  | Some (p, e) -> Some (Ineq (p, e))
  | None ->
    match unfold p with
    | Appl(_, Appl(Appl(Appl(Symb s, a), l), r))
      when s == !sym_eq && is_zint a ->
      let h = mk_Vari h in
      let el = abst_exp l and er = abst_exp r in
      Some (Eq (({le_left=l; le_right=r;
                  le_prf=apply3 !trm_eq2le l r h}, abst_sub el er),
                ({le_left=r; le_right=l;
                  le_prf=apply3 !trm_eq2ge l r h}, abst_sub er el)))
    | Appl(_, q) ->
      begin match Option.map unfold (get_neg q) with
      | Some (Appl(Appl(Symb s, l), r)) ->
        let h = mk_Vari h in
        (* [mk lemma l' r'] for [h': l' <= r'] *)
        let mk lem l' r' =
          Some (Ineq ({le_left=l'; le_right=r'; le_prf=apply3 lem l r h},
                      abst_sub (abst_exp l') (abst_exp r'))) in
        if s == !sym_le then mk !trm_nle (mk_incr r) l
        else if s == !sym_lt then mk !trm_nlt r l
        else if s == !sym_ge then mk !trm_nge (mk_incr l) r
        else if s == !sym_gt then mk !trm_ngt l r
        else None
      | _ -> None
      end
    | _ -> None

module DMAP = Hashtbl.Make(struct
    type t = deriv
    let equal = (==)
    let hash = Hashtbl.hash
  end)

(** [prove as_int hyps d] builds a proof of [e <= 0] following the
    derivation [d]. [hyps.(i)] is the proof of the [i]th hypothesis. *)
let prove: (int -> term) -> le_proof array -> deriv -> le_proof =
  fun as_int hyps d ->
  let memo = DMAP.create 17 in
  let scale w p = if w = 1 then p else scale (as_int w) p in
  let rec prove d =
    match DMAP.find_opt memo d with
    | Some p -> p
    | None ->
      let p =
        match d with
        | Hyp i -> le_sub hyps.(i)
        | Comb (w1, d1, w2, d2) ->
          le_sub (le_add2 (scale w1 (prove d1)) (scale w2 (prove d2)))
        | Round (k, r, q, cs, d) ->
          let {le_left=e; le_prf=h; _} = prove d in
          let a = mk_lin as_int (Array.length cs) cs q in
          let h = add_args !trm_le_norm [e; h] in
          {le_prf = add_args !trm_le_round
               [as_int k; as_int r; a; !trm_top_i; !trm_top_i; h];
           le_left = mk_incr a; le_right = !trm_0}
      in
      DMAP.add memo d p; p
  in
  prove d

(** [find_contradiction ss pos as_int hyps] returns a proof of [e <= 0]
    where [e] normalizes to a positive constant, built from the arithmetic
    hypotheses among [hyps]. *)
let find_contradiction:
  Sig_state.t -> Pos.popt -> (int -> term) -> ('a * (var*term*'b)) list
  -> le_proof =
  fun ss pos as_int hyps ->
  lia_init ss pos;
  let hs = List.filter_map get_arith hyps in
  let nvars = !vnum in
  (* abstract constraints, in reverse order *)
  let proofs = ref [] and lines = ref [] and pairs = ref [] and n = ref 0 in
  let add (p, e) =
    proofs := p :: !proofs; lines := mk_ctr e nvars :: !lines;
    incr n; !n - 1 in
  List.iter (function
      | Ineq (p, e) -> ignore (add (p, e))
      | Eq (h1, h2) ->
        let i = add h1 in let j = add h2 in pairs := (i, j) :: !pairs) hs;
  let proofs = Array.of_list (List.rev !proofs) in
  match Solver.solve_system nvars (List.rev !lines) !pairs with
  | None -> Error.fatal pos "lia failed - no contradiction found"
  | Some d ->
    if Logger.log_enabled () then
      Format.eprintf "lia derivation: %a@." Solver.PRT.deriv d;
    prove as_int proofs d
