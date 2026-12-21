(** Standard library extension (mostly). *)

(** Type of pretty-printing functions. *)
type 'a pp = Format.formatter -> 'a -> unit

(** Short name for a standard formatter. *)
type 'a outfmt = ('a, Format.formatter, unit) format

(** Short name for a standard formatter with continuation. *)
type ('a, 'b) koutfmt = ('a, Format.formatter, unit, unit, unit, 'b) format6

let out = Format.fprintf
let std = Format.std_formatter
let sout fmt = out std fmt

let (++) (p1: 'a pp) (p2: 'b pp) : ('a * 'b) pp = fun ppf (arg1, arg2) ->
  out ppf "%a%a" p1 arg1 p2 arg2

let (|+) p1 p2 : 'a pp = fun ppf arg -> (p1 ++ p2) ppf ((), arg)
let (+|) p1 p2 : 'a pp = fun ppf arg -> (p1 ++ p2) ppf (arg, ())

let int : int pp = Format.pp_print_int
let char : char pp = Format.pp_print_char
let string : string pp = Format.pp_print_string
let float : float pp = fun ppf -> out ppf "%f"
let unit : unit outfmt -> unit pp = fun fmt ppf () -> out ppf fmt
let sep : string -> unit pp = fun s ff () -> string ff s

let pp_if : bool -> 'a pp -> 'a pp = fun b pp ppf arg ->
  if b then out ppf "%a" pp arg

let prefix : string -> 'a pp -> 'a pp = fun s pp ppf x ->
  out ppf "%s%a" s pp x
let suffix : 'a pp -> string -> 'a pp = fun pp s ppf x ->
  out ppf "%a%s" pp x s

(** Type of comparison functions. *)
type 'a cmp = 'a -> 'a -> int

(** Comparison function through a map. *)
let cmp_map : 'b cmp -> ('a -> 'b) -> 'a cmp = fun cmpb f a1 a2 ->
  cmpb (f a1) (f a2)

(** Tag comparison function. *)
let cmp_tag : 'a cmp = fun t t' ->
  cmp_map Stdlib.compare (fun t -> Obj.tag (Obj.repr t)) t t'

(** Lexicographic comparison. *)
let lex : 'a cmp -> 'b cmp -> ('a * 'b) cmp = fun cmpa cmpb (a1,b1) (a2,b2) ->
  match cmpa a1 a2 with
  | 0 -> cmpb b1 b2
  | n -> n

let lex3 : 'a cmp -> 'b cmp -> 'c cmp -> ('a * 'b * 'c) cmp =
  fun cmpa cmpb cmpc (a1,b1,c1) (a2,b2,c2) ->
  lex cmpa (lex cmpb cmpc) (a1,(b1,c1)) (a2,(b2,c2))

(** Type of equality functions. *)
type 'a eq = 'a -> 'a -> bool

let eq_of_cmp : 'a cmp -> 'a eq = fun cmp x y -> cmp x y = 0

module Int = struct
  type t = int
  let compare = ( - )
end

(** A small library of comparison functions with effect:
    given two objects [a] and [b], they may be computed to [a'] and [b'] so
    they can be discriminated. The function returns the result of comparison
    and the computed forms [a'] and [b'] *)
type 'a effectful_comparison_function = 'a -> 'a -> int * 'a *  'a

(** Case when objects can be discriminated without any computation *)
let pure cmp a b = (cmp a b, a, b)

let pure_compare a b = pure Stdlib.compare a b

(** Lexicographic order with sharing: assuming [a = mk a1 a2] and
    [b = mk b1 b2], orders [a] and [b] as the lexicographic order [f1,f2]
    of [(a1,a2}] and [(b1,b2)]. The computations on [a1,a2,b1,b2] are
    propagated on [a] and [b]. [mk] is called only when some progress has
    been made. *)
let sharing_lex f1 f2 mk a b =
  fun (a1,a2) (b1,b2) ->
  let cmp1,a1',b1' = f1 a1 b1 in
  if cmp1 <> 0 then
    let a' = if a1==a1' then a else mk a1' a2 in
    let b' = if b1==b1' then b else mk b1' b2 in
    (cmp1, a', b')
  else
    let cmp2,a2',b2' = f2 a2 b2 in
    let a' = if a1==a1' && a2==a2' then a else mk a1' a2' in
    let b' = if b1==b1' && b2==b2' then b else mk b1' b2' in
    (cmp2, a', b')

(** A slightly improved implementation of a 3-way lexicographic order *)
let sharing_lex3 f1 f2 f3 mk a b =
  fun (a1,a2,a3) (b1,b2,b3) ->
  let cmp1,a1',b1' = f1 a1 b1 in
  if cmp1 <> 0 then
    let a' = if a1==a1' then a else mk a1' a2 a3 in
    let b' = if b1==b1' then b else mk b1' b2 b3 in
    (cmp1, a', b')
  else
    let cmp2,a2',b2' = f2 a2 b2 in
    if cmp2 <> 0 then
      let a' = if a1==a1' && a2==a2' then a else mk a1' a2' a3 in
      let b' = if b1==b1' && b2==b2' then b else mk b1' b2' b3 in
      (cmp2, a', b')
    else
      let cmp3,a3',b3' = f3 a3 b3 in
      let a' = if a1==a1' && a2==a2' && a3==a3' then a else mk a1' a2' a3' in
      let b' = if b1==b1' && b2==b2' && b3==b3' then b else mk b1' b2' b3' in
      (cmp3, a', b')

(** Left to right (head first) lexicographic order on list. A list [l] is
    smaller than [l++l'].
    {b NOTE:} It is generally preferred to first compare list sizes and
    then call [lex_list] on lists of same length because this may avoid
    computing the list elements.
 *)
let rec lex_list cmp al bl =
  match al,bl with
    | a::al', b::bl' ->
       sharing_lex cmp (lex_list cmp) (fun x l -> x::l) al bl (a,al') (b,bl')
    | [], [] -> (0,[],[])
    | [], _::_ -> (-1, al, bl)
    | _::_, [] -> (1, al, bl)
