open Core open Term
open Common
open Lplib open Base

type linear_constraint = int array * int
type le_proof = {
    le_left: term;
    le_right: term;
    le_prf:term; (* proof of le_left <= le_right *)
}

let dummy_sym =
  create_sym [] Privat (AC true) Eager false (Pos.none "+") None mk_Kind []

let dummy_trm = mk_Symb dummy_sym

let trm_top_i = ref dummy_trm
let zint = ref dummy_sym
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

module EMAP = Hashtbl.Make(
  struct
    type t = term
    let equal x y = Term.cmp x y = 0
    let hash = Hashtbl.hash
  end)

let map = EMAP.create 100
let rmap = Hashtbl.create 100
let vnum = ref 0

(** registers arithmetic lemmas used to build the contradictory hypothesis *)
let _ =
  let no_check _ _ _ = () in
  Builtin.register "zlt2le" no_check;  (* x < y -> x+1 <= y *)
  Builtin.register "zge2le" no_check;  (* x >= y -> y <= x *)
  Builtin.register "zgt2le" no_check;  (* x > y -> y+1 <= x *)
  Builtin.register "zle_scale" no_check; (* x <= y -> k*x <= k*y *)
  Builtin.register "zle_add2" no_check;  (* x1<=y1->x2<=y2 -> x1+x2<=y1+y2 *)
  Builtin.register "zle_sub" no_check  (* x<=y->x-y<=0 *)

(** [lia_init ss pos] initializes hash-tables and global symbols *)
let lia_init: Sig_state.t -> Pos.popt -> unit =
  fun ss pos ->
  EMAP.clear map;
  Hashtbl.clear rmap;
  vnum := 0;
  zint := Builtin.get ss pos [] "zint";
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
  trm_top_i := Term.mk_Symb (Builtin.get ss pos [] "⊤ᵢ")

(** term building functions *)
(* do not make eta-reduction *)
let binop op x y = mk_Appl(mk_Appl(op,x),y)
let mk_add x y = binop !trm_add x y
let mk_sub x y = binop !trm_sub x y
let mk_mul x y = binop !trm_mul x y
let mk_le x y = binop !trm_le x y
let mk_incr x = binop !trm_add x !trm_1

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

(** [get_arith (_,(h,e,_))] where [h:e] returns [Some (l,r,h',abs)]
    where [e <=> l <= r] and [h':π(l<=r)] and [abs] is the abstraction of [e]
    or [None] if the hypothesis is not a supported arithmetic constraint
*)
let get_arith: ('a * (var*term*'b)) -> (le_proof*exp) option =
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

(** pretty-printing functions *)
module PRT = struct
  (* abstract monoms *)
  let elem = fun ppf (n,v) ->
    if v=0 then out ppf "%d" n
    else if n=0 then out ppf "0"
    else out ppf "%d * %d:[%a]" n v Print.term (Hashtbl.find rmap v)

  (* abstracted expression *)
  let exp = fun ppf l -> List.pp elem "+" ppf l

  (* le_proof *)
  let le_proof = fun ppf {le_prf=h;le_left=l;le_right=r} ->
    out ppf "%a: %a <= %a" Print.term h Print.term l Print.term r

  (* constraint *)
  let ctr = fun ppf (k,c) -> out ppf "%a + %d <= 0" (Array.pp elem "+")
      (Array.mapi (fun i c -> (c,i+1)) k) c

  (* constraint list *)
  let ctrl = fun ppf l -> List.pp ctr ";" ppf l
end
