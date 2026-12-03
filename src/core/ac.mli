open Lplib open Base
open Common
open Term

(** Logging *)
val logger : Logger.logger_pp ref
val log_ac : 'a outfmt -> 'a
val set_steps : int ref -> unit
val term : term pp

(** Counters *)
val shr : int ref
val ac_cut : int ref

(** AC functions *)
type cfg
val ac_dflt : cfg
val cfg : cfg pp


val is_c : sym -> bool
val is_ac : sym -> bool
val get_ac : sym -> term -> term list
val comb : sym -> term list -> term


val commu_stk : (term -> term) -> term list -> term list
val ac_whnf_stk :
  (sym->term list->(term*term list)option) ->
  (cfg -> term -> term) -> sym -> term list -> term * term list

val is_ac_whnf : term -> bool
val is_full_ac_whnf : term -> bool
val tag_full_ac : term -> term
val is_current_ac_sym : cfg -> sym -> bool

val eq_modulo : bool -> (term -> term) -> term eq
val whnf_ac : cfg -> (cfg -> term -> term) -> term -> term
