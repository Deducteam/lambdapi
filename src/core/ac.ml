(* AC specific functions *)

open Lplib open Base
open Common open Debug
open Term
open Print

(* Shorter name -> less clutter *)
let logged = Logger.log_enabled

let log_ac = Logger.make 'j' "AC  " "ac"
let log_ac = log_ac.pp

let steps : int ref = ref 0
let incr_steps (k:string) =
  Stdlib.incr steps;
  if logged() then log_ac "## %s step: %d" k !steps

(** Counters and stats *)
let counter, reset =
  let l = Stdlib.ref [] in
  (fun () ->
    let r = Stdlib.ref 0 in
    l := r :: !l;
    r),
  (fun () -> List.iter (fun r -> r := 0) !l)

(** Number of permutations when sorting aliens.
    They are not permutations of adjacent elements (otherwise
    sorting would be quadratic).
*)
let perm = counter()

(** Number of calls to the main AC normalization procedure *)
let ac = counter()

(** Number of comparison performed *)
let comp = counter()

(** Number of calls to matching on an AC spine *)
let ac_match = counter()

let generic = counter () (*general purpose counter*)

let incr_perm() =
  incr perm;
  incr_steps "perm"

let _stat() =
  out Stdlib.(!Error.err_fmt)
    "ac: %d\tac_match: %d\tcmp: %d\tperm: %d\tgeneric: %d\n"
    !ac !ac_match !comp !perm !generic;
  reset()

(* Displaying counters when lambdapi exits. Used for performance
   analysis. *)
(*let _ = at_exit _stat*)

(** {1 Sorting alien lists} *)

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

(** Merge sort.
    In the first step, we form the lists of longest ordered sequences.
    This is to ensure that merge sort is linear on ordered inputs.
    We take care to keep the order of the input list, so we can track
    any permutation, and decide whether progress has been made. *)
let merge_list order l =
  let rec of_list :term list list -> term list -> term list list =
    fun acc l ->
    match l,acc with
    | [], _ -> acc
    | a::l, [] -> of_list [[a]] l
    | a::l, (b::l')::ll ->
        let (c,a',b') = order a b in
        (* If [a > b] then start a new list *)
        if c>0 then of_list ([a']::(b'::l')::ll) l
        (* Otherwise cons [a] to the first list of [acc] *)
        else of_list ((a'::b'::l')::ll) l
    | _::_, []::_ -> assert false in
  (* We split [l] into [ll=[l1;..;ln]] such that [l=l1++..++ln]
     and all [li] are sorted. If [l] is sorted, then [ll=[l]]. *)
  let ll = of_list [] (List.rev l) in
  (*log_ac "merge_list first round: %a" (D.list (D.list term)) ll;*)
  let rec step acc ll =
    match ll with
    | [] | [_] ->
        (match List.rev (List.append ll acc) with
         | [] -> [] | [l] -> l
         | ll -> step [] ll)
      | l1::l2::ll -> step (merge2 order l1 l2 []::acc) ll in
  let l' = step [] ll in
  (*log_ac "merge_list %a\n   ==> %a" (D.list term) l (D.list term) l';*)
  l'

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

(** [asymm_merge order rbef al bl] merges [al] *into* [rbef] and [bl].
    Assuming that [List.rev bef @ bl] and [al] are sorted, it returns
    [rbef',aft] such that [List.rev rbef' @ aft] is [al++bl++rbef] sorted
    and [aft] is a prefix of [bl] (meaning that [bl = l ++ aft] for
    some [l]). *)
let rec asymm_merge order rbef al bl =
  match al,bl with
  | [], _ -> rbef, bl
  | a::al, [] ->
      asymm_merge order (insert_rev order rbef a) al []
  | a::al, b::bl ->
     let (c,a',b') = order a b in
     (* if a > b, b can be inserted directly in acc *)
     if c > 0 then (incr_perm(); asymm_merge order (b'::rbef) (a'::al) bl)
     (* Otherwise a may have to be inserted anywhere in acc *)
     else asymm_merge order (insert_rev order rbef a') al (b'::bl)

(** {1 AC normalization} *)

(* Determines whether [t] reduces to [f t1 t2] and call [ac], otherwise
   call [nonac] with the reduced form of [t]. *)
let dest_ac f t ~ac ~nonac =
  (match get_args t with
   | h, [t1;t2] when is_symb f h -> ac t1 t2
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


let norm_cmp norm t1 t2 =
  incr comp;
  LibTerm.norm_cmp norm t1 t2

let get_sorted_aliens norm f t =
  let al =
    on_ac_side f ~left:red_left_aliens ~right:red_right_aliens
      (norm(Some f)) f t in
  if logged() then
    log_ac (Color.yel"AC unsorted aliens: %a = %a") term t (D.list term) al;
  merge_list (norm_cmp (norm None)) al


type cfg = sym option
let ac_dflt : cfg = None

let cfg ppf c =
  match c with
  | None -> ()
  | Some s -> out ppf "-{%a}" Raw.sym s


let is_current_ac_sym aco t =
  match aco with
  | Some f -> is_symb f t
  | _ -> false

type stack = term list

let commu_stk norm stk =
  match stk with
    [t1;t2] ->
     if logged() then
       log_ac (Color.yel"C checking order: %a %a") term t1 term t2;
     let (c,t1,t2) = norm_cmp norm (norm t1) (norm t2) in
     if c>0 then begin (* t1>t2 => swap t1 and t2 *)
         incr_steps "comm"; [t2;t1]
       end
     else ((*log_ac "C: no swap";*) stk)
  | _ -> stk (* Only binary syms can be declared commutative *)

let ac_match match_fun norm s al =
  let rec proc_bkwd rbef al =
    match rbef,al with
    | [],[] -> assert false
    | [],_ -> al
    | a::rbef, [] -> proc_bkwd rbef [a]
    | a::rbef, _::_ -> (* [al] is not empty *)
       if logged() then
         log_ac (Color.yel"AC matching(pos:%d) on %a")
           (List.length rbef) term (add_ac s (a::al));
       incr ac_match;
       (match match_fun s (a::al) with
        | Some(rhs,aft) ->
           incr_steps "acrw";
           if logged() then
             log_ac(Color.yel"AC rewrite(pos:%d) -> %a @[%a]")
               (List.length rbef) term rhs (D.list term) aft;
           (* reduce rhs to a sorted list of aliens... *)
           let rhs = get_sorted_aliens norm s rhs in
           let (rbef,aft) = asymm_merge (norm_cmp (norm None)) rbef rhs aft in
           (* /!\ al may become empty here *)
           proc_bkwd rbef aft
        | None ->
            if logged() then
              log_ac (Color.yel"AC no match(pos:%d): %a")
                (List.length rbef) term (add_ac s (a::al));
           proc_bkwd rbef (a::al)) in
  let al = proc_bkwd (List.rev al) [] in
  if logged() then
    log_ac (Color.yel"AC matching done: %a") term (add_ac s al);
  get_args (add_ac s al)


let ac_whnf_stk match_fun norm s stk =
  match stk with
  | [t1;t2] ->
     incr ac;
     if logged() then
       log_ac (Color.yel"AC<- %a") term (add_ac s [t1;t2]);
     (* Extracting  and sorting aliens... *)
     let al = get_sorted_aliens norm s (add_ac s [t1;t2]) in
     if logged() then
       log_ac (Color.yel"AC sorted -> %a => %a")
         term (add_ac s [t1;t2]) (D.list term) al;
     (* Now try to apply rewrite rules... *)
     ac_match match_fun norm s al
  | _ -> assert false
