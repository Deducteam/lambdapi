open Lplib open Base
open Common
open Term

(** Logging *)
val conv_logger : Logger.logger_pp ref
val log_ac : 'a outfmt -> 'a
val set_steps : int ref -> unit

(** AC functions *)
type cfg
val ac_dflt : cfg
val is_current_ac_sym : cfg -> sym -> bool
val cfg : cfg pp

(* Basic term auxiliary functions *)
val get_ac : sym -> term -> term list
val add_ac : sym -> term list -> term

(* AC algorithms *)
val eq_modulo : bool -> (term -> term) -> term eq
val commu_stk : (term -> term) -> term list -> term list
val ac_whnf_stk :
  (sym->term list->(term*term list)option) ->
  (cfg -> term -> term) -> sym -> term list -> term * term list
