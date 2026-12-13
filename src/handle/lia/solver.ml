(** Integer Fourier-Motzkin elimination with rounding and equalities.

    Constraint lines are [coeffs.cols + const <= 0] where the columns
    [cols] are linear combinations of the abstract variables (atoms) given
    by a unimodular basis matrix. Each line carries a derivation explaining
    how it is obtained from the hypotheses (see [deriv]).

    Equalities [e = 0] are represented by two derivations, one for
    [e <= 0] and one for [-e <= 0]. They are eliminated before
    inequalities:
    - normalization: if the gcd [k] of the coefficients does not divide the
      constant, rounding both halves yields a contradiction;
    - if a coefficient is [±1], the variable is substituted everywhere;
    - otherwise, a unimodular change of variables decreases the smallest
      coefficient (Euclid's algorithm), until a [±1] coefficient appears.
    Then Fourier-Motzkin elimination is applied to inequalities. Pairs of
    opposite inequalities are turned into equalities.

    Proof steps only need positive linear combinations ([Comb]) and integer
    rounding ([Round]). *)

open Lplib open Base

(** derivation of a constraint [e <= 0] *)
type deriv =
  | Hyp of int
  (** the [i]th initial constraint *)
  | Comb of int * deriv * int * deriv
  (** [Comb(w1,d1,w2,d2)]: [w1.e1 + w2.e2] with [w1,w2 > 0] *)
  | Round of int * int * int * int array * deriv
  (** [Round(k,r,q,a,d)]: [d] proves [e <= 0] where
      [e = r + k.(a.atoms + q)], [k > 0], [r > 0]. It deduces
      [a.atoms + q + 1 <= 0]. [a] is given w.r.t. the atoms (abstract
      variables), not the columns. *)

(** inequality [coeffs.cols + const <= 0] *)
type line = { coeffs : int array; const : int; deriv : deriv }

(** equality [ecoeffs.cols + econst = 0] *)
type equality = {
  ecoeffs : int array;
  econst : int;
  dpos : deriv; (* proves ecoeffs.cols + econst <= 0 *)
  dneg : deriv; (* proves - ecoeffs.cols - econst <= 0 *)
}

(** raised with the derivation of [c <= 0] with [c > 0] *)
exception Contradiction of deriv

(** [gcd n m] Computes the greatest common divisor of [n] and [m] *)
let rec gcd: int -> int -> int =
  fun a b -> if b = 0 then abs a else gcd b (a mod b)

(** [cdiv c k] with [k > 0] computes [ceil (c / k)] *)
let cdiv: int -> int -> int =
  fun c k -> if c >= 0 then (c + k - 1) / k else - ((- c) / k)

(** [ndiv b a] with [a <> 0] computes [q] such that [|b - a.q| <= |a|/2] *)
let ndiv: int -> int -> int =
  fun b a ->
  let q = b / a in
  let r = b - a * q in
  if 2 * abs r > abs a then (if (r > 0) = (a > 0) then q + 1 else q - 1)
  else q

let is_zero: int array -> bool = Array.for_all ((=) 0)

(** [lin w1 a1 w2 a2] computes [w1.a1 + w2.a2] *)
let lin: int -> int array -> int -> int array -> int array =
  fun w1 a1 w2 a2 -> Array.map2 (fun x y -> w1 * x + w2 * y) a1 a2

(** [to_atoms basis cs] expresses [cs.cols] w.r.t. atoms *)
let to_atoms: int array array -> int array -> int array =
  fun basis cs ->
  let n = Array.length cs in
  let v = Array.make n 0 in
  Array.iteri (fun j c ->
      if c <> 0 then
        Array.iteri (fun i b -> v.(i) <- v.(i) + c * b) basis.(j)) cs;
  v

(** Divides the coefficients by their gcd [k] and rounds the constant:
    [c = r + k.q] with [q = ceil(c/k) - 1] so that [0 < r <= k]; the new
    constant is [q + 1 = ceil(c/k)]. *)
let simplify: int array array -> line -> line =
  fun basis l ->
  let k = Array.fold_left gcd 0 l.coeffs in
  if k <= 1 then l
  else
    let q1 = cdiv l.const k in
    let q = q1 - 1 in
    let r = l.const - k * q in
    let coeffs = Array.map (fun c -> c / k) l.coeffs in
    { coeffs; const = q1;
      deriv = Round (k, r, q, to_atoms basis coeffs, l.deriv) }

(** [comb basis w1 l1 w2 l2] with [w1,w2 > 0] computes [w1.l1 + w2.l2] *)
let comb: int array array -> int -> line -> int -> line -> line =
  fun basis w1 l1 w2 l2 ->
  assert (w1 > 0 && w2 > 0);
  simplify basis
    { coeffs = lin w1 l1.coeffs w2 l2.coeffs;
      const = w1 * l1.const + w2 * l2.const;
      deriv = Comb (w1, l1.deriv, w2, l2.deriv) }

(** the two halves of an equality *)
let pos_line e = { coeffs = e.ecoeffs; const = e.econst; deriv = e.dpos }
let neg_line e =
  { coeffs = Array.map (~-) e.ecoeffs; const = - e.econst; deriv = e.dneg }

(** [add_eq basis l w e] computes [l + w.e] for any [w] *)
let add_eq: int array array -> line -> int -> equality -> line =
  fun basis l w e ->
  if w = 0 then l
  else if w > 0 then comb basis 1 l w (pos_line e)
  else comb basis 1 l (- w) (neg_line e)

(** [mk_eq basis p n] builds the equality whose halves are [p] and [n]
    (with [n.coeffs = - p.coeffs]), normalized by rounding. Returns [None]
    if it is trivial, raises [Contradiction] if it is unsatisfiable. *)
let mk_eq: int array array -> line -> line -> equality option =
  fun basis p n ->
  if is_zero p.coeffs then begin
    if p.const > 0 then raise (Contradiction p.deriv);
    if n.const > 0 then raise (Contradiction n.deriv);
    None
  end else
    let p = simplify basis p and n = simplify basis n in
    (* p.const + n.const is 0 or 1 *)
    if p.const + n.const > 0 then
      raise (Contradiction (Comb (1, p.deriv, 1, n.deriv)));
    Some { ecoeffs = p.coeffs; econst = p.const;
           dpos = p.deriv; dneg = n.deriv }

(** removes trivial inequalities, detects contradictory ones *)
let check_ineqs: line list -> line list =
  List.filter (fun l ->
      if is_zero l.coeffs then begin
        if l.const > 0 then raise (Contradiction l.deriv);
        false
      end else true)

(** keeps only the strongest inequality for a given vector of coefficients
    and returns the first pair of opposite inequalities [e <= 0] and
    [-e <= 0], if any. *)
let dedup_and_find_pair: line list -> line list * (line * line) option =
  fun ineqs ->
  let tbl = Hashtbl.create 31 in
  List.iter (fun l ->
      match Hashtbl.find_opt tbl l.coeffs with
      | Some l' when l'.const >= l.const -> ()
      | _ -> Hashtbl.replace tbl l.coeffs l) ineqs;
  let lines = Hashtbl.fold (fun _ l acc -> l :: acc) tbl [] in
  let pair = List.find_map (fun l ->
      match Hashtbl.find_opt tbl (Array.map (~-) l.coeffs) with
      | Some m ->
        let s = l.const + m.const in
        if s > 0 then raise (Contradiction (Comb (1, l.deriv, 1, m.deriv)));
        if s = 0 then Some (l, m) else None
      | None -> None) lines in
  match pair with
  | None -> lines, None
  | Some (l, m) -> List.filter (fun x -> x != l && x != m) lines, pair

(** [eq_pivot eqs] returns an equality, a column and its coefficient, such
    that the absolute value of the coefficient is minimal *)
let eq_pivot: equality list -> equality * int * int =
  fun eqs ->
  let best = ref None in
  List.iter (fun e ->
      Array.iteri (fun j a ->
          if a <> 0 then
            match !best with
            | Some (_, _, b) when abs b <= abs a -> ()
            | _ -> best := Some (e, j, a)) e.ecoeffs) eqs;
  match !best with Some b -> b | None -> assert false

(** solver state *)
type state = {
  basis : int array array; (* basis.(j): column [j] w.r.t. atoms *)
  mutable ineqs : line list;
  mutable eqs : equality list;
}

(** [substitute st e j] eliminates column [j] using equality [e] whose
    coefficient on [j] is [±1] *)
let substitute: state -> equality -> int -> unit =
  fun st e j ->
  let s = e.ecoeffs.(j) in
  let w c = - c.(j) * s in
  st.ineqs <- List.map (fun l -> add_eq st.basis l (w l.coeffs) e) st.ineqs;
  st.eqs <- List.filter_map (fun f ->
      if f == e then None
      else
        let w = w f.ecoeffs in
        if w = 0 then Some f
        else mk_eq st.basis (add_eq st.basis (pos_line f) w e)
            (add_eq st.basis (neg_line f) (- w) e)) st.eqs

(** [change_var st e j] with [a] the coefficient of column [j] in [e]
    replaces column [j] (variable [x]) by [t = x + Σ q_i.y_i] where
    [q_i = ndiv b_i a], so that the coefficients of [e] become
    [b_i - a.q_i], of absolute value at most [|a|/2] *)
let change_var: state -> equality -> int -> unit =
  fun st e j ->
  let a = e.ecoeffs.(j) in
  let q = Array.mapi (fun i b -> if i = j then 0 else ndiv b a) e.ecoeffs in
  let tr c =
    let cj = c.(j) in
    if cj = 0 then c else Array.mapi (fun i ci -> ci - cj * q.(i)) c in
  Array.iteri (fun i qi ->
      if qi <> 0 then
        Array.iteri (fun k b -> st.basis.(j).(k) <- st.basis.(j).(k) + qi * b)
          st.basis.(i)) q;
  st.ineqs <- List.map (fun l -> { l with coeffs = tr l.coeffs }) st.ineqs;
  st.eqs <- List.filter_map (fun f ->
      let c = tr f.ecoeffs in
      mk_eq st.basis
        { coeffs = c; const = f.econst; deriv = f.dpos }
        { coeffs = Array.map (~-) c; const = - f.econst; deriv = f.dneg })
      st.eqs

(** one step of Fourier-Motzkin elimination. Returns [false] if no
    variable remains. *)
let fm_step: state -> bool =
  fun st ->
  match st.ineqs with
  | [] -> false
  | l :: _ ->
    let n = Array.length l.coeffs in
    (* number of lines where j occurs positively, resp. negatively *)
    let pos_cnt = Array.make n 0 and neg_cnt = Array.make n 0 in
    List.iter (fun l ->
        Array.iteri (fun j c ->
            if c > 0 then pos_cnt.(j) <- pos_cnt.(j) + 1
            else if c < 0 then neg_cnt.(j) <- neg_cnt.(j) + 1) l.coeffs)
      st.ineqs;
    (* minimal non-zero product *)
    let (_, best) =
      Array.fold_left (fun (j, best) p ->
          let m = neg_cnt.(j) in
          let best =
            if p + m = 0 then best else
              match best with
              | Some (_, c) when c <= p * m -> best
              | _ -> Some (j, p * m) in
          (j + 1, best)) (0, None) pos_cnt in
    match best with
    | None -> false
    | Some (j, _) -> (* eliminate column j in all pairs pos/neg *)
      let pos = List.filter (fun l -> l.coeffs.(j) > 0) st.ineqs
      and neg = List.filter (fun l -> l.coeffs.(j) < 0) st.ineqs
      and zero = List.filter (fun l -> l.coeffs.(j) = 0) st.ineqs in
      let combined =
        List.concat_map (fun l1 ->
            List.map (fun l2 ->
                let c1 = l1.coeffs.(j) and c2 = l2.coeffs.(j) in
                let g = gcd c1 c2 in
                comb st.basis (- c2 / g) l1 (c1 / g) l2) neg) pos in
      st.ineqs <- zero @ combined;
      true

(** main loop: returns [Some d] with [d] the derivation of a contradiction,
    or [None] *)
let rec loop: state -> deriv option =
  fun st ->
  st.ineqs <- check_ineqs st.ineqs;
  match st.eqs with
  | _ :: _ ->
    let (e, j, a) = eq_pivot st.eqs in
    if abs a = 1 then substitute st e j else change_var st e j;
    loop st
  | [] ->
    let ineqs, pair = dedup_and_find_pair st.ineqs in
    st.ineqs <- ineqs;
    match pair with
    | Some (p, n) ->
      st.eqs <- Option.to_list (mk_eq st.basis p n);
      loop st
    | None -> if fm_step st then loop st else None

(** [solve_system nvars lines pairs]: [lines] are the initial constraints
    [coeffs.atoms + const <= 0] (the [i]th one is [Hyp i]), [pairs] gives
    the indices [(i,j)] of lines that are the two halves of an equality.
    Returns the derivation of a contradiction, or [None]. *)
let solve_system:
  int -> (int array * int) list -> (int * int) list -> deriv option =
  fun nvars lines pairs ->
  let basis = Array.init nvars (fun j ->
      Array.init nvars (fun i -> if i = j then 1 else 0)) in
  let lines = Array.of_list lines in
  let line i = let (coeffs, const) = lines.(i) in
    { coeffs = Array.copy coeffs; const; deriv = Hyp i } in
  let in_pair = Array.make (Array.length lines) false in
  List.iter (fun (i, j) -> in_pair.(i) <- true; in_pair.(j) <- true) pairs;
  try
    let eqs = List.filter_map (fun (i, j) -> mk_eq basis (line i) (line j))
        pairs in
    let ineqs = List.filter_map (fun i ->
        if in_pair.(i) then None else Some (simplify basis (line i)))
        (List.init (Array.length lines) (fun i -> i)) in
    loop { basis; ineqs; eqs }
  with Contradiction d -> Some d

(* pretty printers *)
module PRT = struct
  let rec deriv ppf = function
    | Hyp i -> out ppf "H%d" i
    | Comb (w1, d1, w2, d2) ->
      out ppf "(%d.%a + %d.%a)" w1 deriv d1 w2 deriv d2
    | Round (k, r, q, cs, d) ->
      out ppf "round(%d,%d,%d,[%a],%a)" k r q (Array.pp Base.int ",") cs
        deriv d
end
