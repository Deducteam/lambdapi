(* AC specific functions *)

open Lplib open Base
open Common open Debug
open Term
open Print

let iflog msg =
  if Logger.log_enabled() then Lazy.force msg

let log_ac = Logger.make 'j' "AC  " "ac"
let log_ac = log_ac.pp

let rsteps : int ref ref = ref (ref 0)
let set_steps r = rsteps := r
let incr_steps k = (* steps ref not exported *)
  Stdlib.incr !rsteps;
  iflog(lazy(log_ac "## %s step: %d" k !(!rsteps)))

(** Counters and stats *)
let counter, reset =
  let l = Stdlib.ref [] in
  (fun () ->
    let r = Stdlib.ref 0 in
    l := r :: !l;
    r),
  (fun () -> List.iter (fun r -> r := 0) !l)

let perm = counter()
let ac = counter()
let comp = counter()
let ac_match = counter()
let generic = counter () (*general purpose counter*)

let incr_perm() =
  incr perm;
  incr_steps "perm"

let stat() =
  out Stdlib.(!Error.err_fmt)
    "ac: %d\tac_match: %d\tcmp: %d\tperm: %d\tgeneric: %d\n"
    !ac !ac_match !comp !perm !generic;
  reset()

let _ = at_exit stat

(** {1 Simple term manipulations related to AC *)

let on_ac_side s ~(left:'a->'b) ~(right:'a->'b) (x:'a) : 'b =
  match s.sym_prop with
  | AC true(*Left*) -> left x
  | AC false(*Right*) -> right x
  | _ -> assert false

let get_ac f t =
  let rec aliens acc ts =
    match ts with
    | [] -> List.rev acc
    | t::ts -> aux acc t ts
  and aux acc t ts =
    match get_args t with
    | Symb g, [u1;u2] when g == f -> aux acc u1 (u2::ts)
    | _ -> aliens (t::acc) ts in
  aux [] t []

(* Checks whether [t1] and [t2] are both AC expressions (over the same
   operation),
   assuming that both [t1] and [t2] are in whnf
   In case of success [ac] is called with both alien lists,
   otherwise [nonac] is called with both heads and arguments.
*)
let get2_args_or_ac t1 t2 ~ac ~nonac =
  match get_args t1, get_args t2 with
  | (Symb f,[_;_]),(Symb g,[_;_]) when f==g && is_ac f ->
     ac f (get_ac f t1) (get_ac f t2)
  | (h1,stk1),(h2,stk2) -> nonac h1 stk1 h2 stk2


(** [app2 s t1 t2] builds the application of [s] to [t1] and [t2]. *)
let app2 s t1 t2 = mk_Appl(mk_Appl(mk_Symb s, t1), t2)

(** [left_comb (+) [t1;t2;t3]] generates [((t1+t2)+t3)]. *)
let left_comb s =
  let rec comb acc ts =
    match ts with
    | [] -> acc
    | t::ts -> comb (app2 s acc t) ts
  in
  function
  | [] -> assert false
  | t::ts -> comb t ts

(** [right_comb (+) [t1;t2;t3]] generates [(t1+(t2+t3))]. *)
let right_comb s =
  let rec comb ts acc =
    match ts with
    | [] -> acc
    | t::ts -> comb ts (app2 s t acc)
  in
  fun ts ->
  match List.rev ts with
  | [] -> assert false
  | t::ts -> comb ts t

(** [comb s norm ts] computes the [norm]-form of the comb obtained by applying
    [s] to [ts]. *)
let add_ac s =
  on_ac_side s ~left:left_comb ~right:right_comb s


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

    Currently, it is not antisymmetric (Meta and Patt cases). This should
    not be an issue since we cannot match against those constructors. *)

(** First a little library of comparison functions with effect *)

type 'a effectful_comparison_function = 'a -> 'a -> int * 'a *  'a

(* Case when [f] has no effect on its input *)
let fpure f a b = (f a b, a, b)

let _lexf f1 f2 c (a1,a2) (b1,b2) =
  let cmp1,a1',b1' = f1 a1 b1 in
  if cmp1 <> 0 then (cmp1, c a1' a2, c b1' b2)
  else
    let cmp2,a2',b2' = f2 a2 b2 in
    (cmp2, c a1' a2', c b1' b2')

let _lex3f f1 f2 f3 c (a1,a2,a3) (b1,b2,b3) =
  let cmp1,a1',b1' = f1 a1 b1 in
  if cmp1 <> 0 then (cmp1, c a1' a2 a3, c b1' b2 b3)
  else
    let cmp2,a2',b2' = f2 a2 b2 in
    if cmp2 <> 0 then (cmp2, c a1' a2' a3, c b1' b2' b3)
    else
      let cmp3,a3',b3' = f3 a3 b3 in
      (cmp3, c a1' a2' a3', c b1' b2' b3')

(* Same as [lexf] but avoids using [mk] when [f1] and [f2] have no effect.
   It Assumes [c a1 a2] is equal to [a] and [c b1 b2] is equal to [b]. *)
let sharing_lexf f1 f2 mk a b =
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

let sharing_lex3f f1 f2 f3 mk a b =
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

(* Left to right lexicogrpahic order on list, assuming
   lists of same length *)
let rec flist f al bl =
  match al,bl with
    | a::al', b::bl' ->
       sharing_lexf f (flist f) (fun x l -> x::l) al bl (a,al') (b,bl')
    | [], [] -> (0,[],[])
    | _ -> assert false


(* t1 and t2 are aliens in whnf *)
let norm_cmp norm : term effectful_comparison_function =
  let rec cmp t1 t2 = cmp_nf (norm t1) (norm t2)
  and cmp_nf t1 t2 =
    get2_args_or_ac t1 t2
      ~ac:(fun f l1 l2 ->
        sharing_lexf (fpure Stdlib.compare) (flist cmp_nf)
          (fun _ l -> add_ac f l)
          t1 t2 (List.length l1,l1) (List.length l2,l2))
      ~nonac:(fun h1 stk1 h2 stk2 ->
        (* 3-way lexico: first compare # of arguments, then the head, and
           the arguments (left to right) *)
        sharing_lex3f (fpure Stdlib.compare) cmp_head (flist cmp)
          (fun _ h stk -> add_args h stk)
          t1 t2 (List.length stk1, h1,stk1) (List.length stk2, h2, stk2))
  and cmp_head t1 t2 =
  match unfold t1, unfold t2 with
  (* Diagonal cases *)
  | Vari x, Vari x' -> (compare_vars x x',t1,t2)
  | Type, Type
  | Kind, Kind
  | Wild, Wild -> (0,t1,t2)
  | Symb s, Symb s' -> Sym.compare s s', t1,t2
  | Prod(t,u), Prod(t',u') ->
     sharing_lexf cmp cmp_binder (fun t u->mk_Prod(t,u)) t1 t2 (t,u) (t',u')
  | Abst(t,u), Abst(t',u') ->
     sharing_lexf cmp cmp_binder (fun t u->mk_Abst(t,u)) t1 t2 (t,u) (t',u')
  | LLet(a,t,u), LLet(a',t',u') ->
     sharing_lex3f cmp cmp cmp_binder
       (fun a t u->mk_LLet(a,t,u)) t1 t2 (a,t,u) (a',t',u')
  (* Non antisymmetric cases (Meta and Patt could be improved): *)
  | Meta(m,_ts), Meta(m',_ts') -> (Meta.compare m m', t1, t2)
  | Patt(i,_,_), Patt(i',_,_) -> (Stdlib.compare i i', t1, t2)
  | TRef _, TRef _ -> (0, t1, t2)
  (* Absurd cases *)
  | Appl _, _ | _, Appl _ -> assert false
  | Bvar _, _ | _, Bvar _ -> assert false
  (* Non-diagonal cases *)
  | t, t' -> (cmp_tag t t', t, t')
  and cmp_binder b1 b2 =
    (* [x] is always greater than the variables in [b1] and [b2],
       so the order does not depend on the choice of [x]. *)
    let (x,t1,t2) = unbind2 b1 b2 in
    let (c,t1',t2') = cmp t1 t2 in
    (c, bind_var x t1', bind_var x t2') in
 (* assuming here that t1 and t2 are normalized,
    otherwise call cmp. Maybe we can check... *)
  fun t1 t2 -> incr comp; cmp_nf t1 t2



(** Insert [a] in [rbef] which is sorted in reverse order.
    We could try to be a little more lazy with insert_rev.
 *)
let rec insert_rev order rbef a =
  (*log_ac "insert_rev %a <= %a" (D.list term) rbef term a;*)
  match rbef with
  | [] -> [a]
  | (b::rbef) ->
     let (c,b',a') = order b a in
     (*log_ac "insert_rev comparison: %d (%a / %a)" c term a' term b';*)
     (* if b > a... insert a in rbef *)
     if c > 0 then (incr_perm(); b'::insert_rev order rbef a')
     (* ... otherwise we are done *)
     else
       ((*log_ac "insert_rev done: %a" (D.list term) (a'::b'::rbef);*)
        a'::b'::rbef)

(** [asymm_merge order al bl acc] merges [al] *into* [acc] and [bl].
    Assuming that [List.rev acc @ bl] and [al] are sorted, it returns
    [rbef,aft] such that [List.rev rbef @ aft] is sorted and [aft] is
    a prefix of [bl]. *)
let rec asymm_merge order al bl acc =
  match al,bl with
  | [], _ -> acc, bl
  | a::al, [] ->
      asymm_merge order al [] (insert_rev order acc a)
  | a::al, b::bl ->
     let (c,a',b') = order a b in
     (* if a > b, b can be inserted directly in acc *)
     if c > 0 then (incr_perm(); asymm_merge order (a'::al) bl (b'::acc))
     (* Otherwise a may have to be inserted anywhere in acc *)
     else asymm_merge order al (b'::bl) (insert_rev order acc a')


(** Merging 2 sorted lists, with an accumulator.
    The accumulator [acc] is a reverse sorted list that contains elements
    smaller than both [al] and [bl].
    Regarding permutation counting, we suppose [al] occurs before [bl],
    so a permutation is required only when an element of [bl] is added
    to [acc]
 *)
let rec merge2 order al bl acc =
  match al,bl with
  | [], _ -> List.rev_append acc bl
  | _, [] -> List.rev_append acc al
  | a::al, b::bl ->
     let (c,a',b') = order a b in
     if c > 0 then (incr_perm(); merge2 order (a'::al) bl (b'::acc))
     else merge2 order al (b'::bl) (a'::acc)

(** Merge sort utils *)

let merge_list order l =
  let rec of_list :term list list -> term list -> term list list =
    fun acc l ->
    match l,acc with
    | [], _ -> acc
    | a::l, [] -> of_list [[a]] l
    | a::l, (b::l')::ll ->
        let (c,a',b') = order a b in
        if c>0 then of_list ([a']::(b'::l')::ll) l
        else of_list ((a'::b'::l')::ll) l
    | _::_, []::_ -> assert false in
  let ll = of_list [] (List.rev l) in
  (*log_ac "merge_list first round: %a" (D.list (D.list term)) ll;*)
  let rec step acc ll =
    match ll with
      []|[_] -> (match List.rev (List.append ll acc) with
                   [] -> [] | [l] -> l
                   | ll ->
                       (*log_ac "merge_list next round: %a"
                         (D.list (D.list term)) ll;*)
                       step [] ll)
      | l1::l2::ll -> step (merge2 order l1 l2 []::acc) ll in
  let l' = step [] ll in
  (*log_ac "merge_list %a\n   ==> %a" (D.list term) l (D.list term) l';*)
  l'


(* End of merge sort *)

(** {1 AC normalization} *)

(* Determines whether [t] reduces to [f t1 t2] and call [ac], otherwise
   call [nonac] with the reduced form of [t]. *)
let dest_ac f t ~ac ~nonac =
  (match get_args t with
   | Symb g, [t1;t2] when f==g -> ac t1 t2
   | _ -> nonac t)


(* /!\ right subterms [rts] (out spine) in regular order
   [racc] aliens in rverse order *)
let red_left_aliens norm f t =
  let rec proc out_spine t1 rts racc =
    dest_ac f (norm t1)
      ~ac:(fun t11 t12 ->
        if out_spine then incr_steps "assoc";
        proc out_spine t11 (t12::rts) racc)
      ~nonac:(fun t1' ->
        let racc' = t1'::racc in
        (match rts with
          [] -> List.rev racc'
        | t2::rts -> proc true t2 rts racc'))
  in proc false t [] []

(* /!\ left subterms [rlts] in reverse order
   [acc] aliens in regular order *)
let red_right_aliens norm f t =
  let rec proc out_spine rlts t2 acc =
    dest_ac f (norm t2)
      ~ac:(fun t21 t22 ->
        if out_spine then incr_steps "assoc";
        proc out_spine (t21::rlts) t22 acc)
    ~nonac:(fun t2' ->
      let acc' = t2'::acc in
      (match rlts with
        [] -> acc'
      | t1::rlts -> proc true rlts t1 acc'))
  in proc false [] t []

let get_sorted_aliens norm f t =
  let al =
    on_ac_side f ~left:red_left_aliens ~right:red_right_aliens
      (norm(Some f)) f t in
  iflog(lazy(log_ac
    (Color.yel"AC unsorted aliens: %a = %a") term t (D.list term) al));
  (*let operm = !perm in*)
  let al' = merge_list (norm_cmp (norm None)) al in
  (*log_ac
    (Color.yel"AC sorting: perms %d -> %d\n  %a\n   ==> %a")
    operm !perm (D.list term) al (D.list term) al';*)
  al'


type cfg = sym option
let ac_dflt : cfg = None

let cfg ppf c =
  match c with
  | None -> ()
  | Some s -> out ppf "-{%a}" Raw.sym s


let is_current_ac_sym aco f =
  match aco with
  | Some g when f==g -> true
  | _ -> false


let commu_stk norm stk =
  match stk with
    [t1;t2] ->
     iflog(lazy(log_ac (Color.yel"C checking order: %a %a") term t1 term t2));
     let (c,t1,t2) = norm_cmp norm (norm t1) (norm t2) in
     if c>0 then begin (* t1>t2 => swap t1 and t2 *)
         incr_steps "comm"; [t2;t1]
       end
     else ((*log_ac "C: no swap";*) stk)
  | _ -> stk (* Only binary syms can be declared commutative *)

let ac_match match_here norm s al =
  let rec proc_bkwd rbef al =
    match rbef,al with
    | [],[] -> assert false
    | [],_ -> al
    | a::rbef, [] -> proc_bkwd rbef [a]
    | a::rbef, _::_ -> (* [al] is not empty *)
       iflog(lazy(log_ac (Color.yel"AC matching(pos:%d) on %a")
         (List.length rbef) term (add_ac s (a::al))));
       incr ac_match;
       (match match_here s (a::al) with
        | Some(rhs,al) ->
           incr_steps "acrw";
           iflog(lazy(log_ac (Color.yel"AC rewrite(pos:%d) -> %a @[%a]")
             (List.length rbef) term rhs (D.list term) al));
           (* reduce rhs to a sorted list of aliens... *)
           let rhs = get_sorted_aliens norm s rhs in
           let (rbef,al) = asymm_merge (norm_cmp (norm None)) rhs al rbef in
           (* /!\ al may become empty here *)
           proc_bkwd rbef al
        | None ->
           iflog(lazy(log_ac (Color.yel"AC no match(pos:%d): %a")
             (List.length rbef) term (add_ac s (a::al))));
           proc_bkwd rbef (a::al)) in
  let al = proc_bkwd (List.rev al) [] in
  iflog(lazy(log_ac (Color.yel"AC matching done: %a") term (add_ac s al)));
  get_args (add_ac s al)


let ac_whnf_stk match_here norm s stk =
  match stk with
  | [t1;t2] ->
     incr ac;
     (* Extracting aliens... *)
     iflog(lazy(log_ac (Color.yel"AC<- %a") term (app2 s t1 t2)));
     (* Sorting aliens... *)
     let al = get_sorted_aliens norm s (app2 s t1 t2) in
     iflog(lazy(log_ac (Color.yel"AC sorted -> %a => %a")
         term (app2 s t1 t2) (D.list term) al));
     (* Now try to apply rewrite rules... *)
     ac_match match_here norm s al
  | _ -> assert false


(******************)

let conv_logger = ref {Logger.pp = fun _ -> assert false}
let log_conv fmt = !conv_logger.pp fmt

(** [eq_modulo norm a b] tests the convertibility of [a] and [b] by comparing
    their [norm] forms. *)
let eq_modulo : bool -> (term -> term) -> term eq = fun eta_eq norm ->
  let rec eq : (term * term) list -> unit = fun l ->
    match l with
    | [] -> ()
    | (a,b)::l ->
    iflog(lazy(log_conv "eq_modulo %a ≡ %a %a"
        term a term b (D.list (D.pair term term)) l));
    (* We first check equality modulo alpha. *)
    if LibTerm.eq_alpha a b then eq l else
    (* FIXME? Instead of computing the norm of each side right away, we could
       perhaps do it more incrementally (the reduction of beta-redexes, let's
       and local definitions as done in whnf could be integrated here) and,
       when both heads are function symbols, use an heuristic like in Matita
       to decide which side to unfold first. *)
    let a = norm a and b = norm b in
    iflog(lazy(
      log_conv "eq_modulo after norm %a ≡ %a" term a term b));
    get2_args_or_ac a b
      (* AC case *)
      ~ac:(fun _f al bl ->
        iflog(lazy(log_conv (Color.yel "AC eq lists?:\n  %a\n  %a")
                     (D.list term) al (D.list term) bl));
        if List.length al <> List.length bl then raise Exit;
        (* Here, we could avoid re-reducing the terms of al and bl *)
        eq (List.rev_append2 al bl l))
      ~nonac:(fun a astk b bstk ->
        (* Non-AC case *)
    if List.length astk <> List.length bstk then raise Exit;
    let l = List.rev_append2 astk bstk l in
    match a, b with
    | Patt(None,_,_), _ | _, Patt(None,_,_) -> assert false
    | Patt(Some i,_,ts), Patt(Some j,_,us) ->
      if i=j then eq (List.add_array2 ts us l) else raise Exit
    | Kind, Kind
    | Type, Type -> eq l
    | Vari x, Vari y when eq_vars x y -> eq l
    | Symb f, Symb g when f == g -> eq l
    | Prod(a1,b1), Prod(a2,b2)
    | Abst(a1,b1), Abst(a2,b2) ->
      let _,b1,b2 = unbind2 b1 b2 in eq ((a1,a2)::(b1,b2)::l)
    | (Abst(_ ,b), t | t, Abst(_ ,b)) when eta_eq(*Timed.(!eta_equality)*) ->
      let x,b = unbind b in eq ((b, mk_Appl(t, mk_Vari x))::l)
    | Meta(m1,a1), Meta(m2,a2) when m1 == m2 ->
      eq (if a1 == a2 then l else List.add_array2 a1 a2 l)
    | Bvar _, _ | _, Bvar _ -> assert false
    | Appl _, _ | _, Appl _ -> assert false
    | _ -> raise Exit)
  in
  fun a b ->
  try eq [(a,b)]; true
  with Exit -> iflog(lazy(log_conv "failed")); false

