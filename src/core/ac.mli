open Lplib open Base
open Term

(** Logging performed steps: this command instructs Ac which reference
    counts steps to check for progress. *)
val set_steps : int ref -> unit

(** Controlling reduction for AC needs. 
    For the efficiency of the algorithms described below, it is
    important to stop reducing as soon as the expected AC symbols 
    appears. E.g. when computing the aliens of [s t1 t2], and [t1]
    reduces to [s u1 u2], it would not make sense to apply rewrite
    rules of [s] on [s u1 u2] alone. It is better to gather *all*
    the aliens of both [t1] and [t2], because some aliens of [t2]
    may interact with [u1] and [u2] *)
type cfg
val cfg : cfg pp

(** [ac_dflt] is the default value, it corresponds to unrestricted
    reduction. *)
val ac_dflt : cfg

(** [is_current_ac_sym cfg t] tells whether [t] is an AC symbol which
    reduction is restricted as described above. Always returns [true]
    when [cfg=ac_dflt].
 *)
val is_current_ac_sym : cfg -> term -> bool

(** AC algorithms *)

type stack = term list

(** [commu_stk whnf stk] normalizes a stack w.r.t commutativity.
    If [stk] is of the form [t1;t2] then both [t1] and [t2] are
    normalized with [whnf]. Then the normal form are compared and
    if the nf of [t1] is greater than the nf of [t2], they are 
    swapped.
    The order on terms only applies to head noral forms (as returned
    by [whnf]). There is an unspecified order on head kind (abstractions,
    products, symbols, variables). When both head kinds are the same,
    the subterms are compared lexicographically, left to right.
    Head normalization is lazy: it is applied at a given depth
    only when the nfs at higher levels are the same. *)
val commu_stk : (term -> term) -> stack -> stack

(** [ac_whnf_stk match_fun whnf s [t1;t2]] performs weak head
    normalization of [s t1 t2], by applying AC rules which means
    that [t1] and [t2] are reduced to check whether they are built
    on [s]. [whnf] is used for that purpose.
    This process is repeated recursively to eventually get 
    a list of "aliens" [a1..an] such that none of them reduces to an
    [s u1 u2]. 
    Then this list is sorted according to the order described above.
    Finally [match_fun] is applied to each prefix (of length >=2) to
    check whether a rewrite rule applies.
    We start with [an-1;an] consider adding previous aliens one by one
    as long as no rule applies.
    If a rule applies on [ak..an], such that [s(ak..ak+i-1)]
    rewrite to [rhs] ([i] being the arity of the rule), then [rhs]
    is reduced to a sorted list of aliens (as described above) [b1..bm].
    Then [b1..bm] is inserted in [a1..ak-1;ak+i..an], yielding a list [l'].
    Matching resumes on this list at the longest common prefix of  [l']
    and [ak+i..an].

    Note regarding reduction restriction: when computing aliens, 
    reduction has to be restricted. However, when sorting aliens, we
    use unrestricted reduction. *)
val ac_whnf_stk :
  (sym -> term list -> (term * stack) option) ->
  (cfg -> term -> term) -> sym -> stack -> term * stack
