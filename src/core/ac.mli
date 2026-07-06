open Lplib open Base
open Common
open Term

(** Logging *)
val logger : Logger.logger_pp ref
val log_ac : 'a outfmt -> 'a
val set_steps : int ref -> unit

(** Counters *)
val shr : int ref
val ac_cut : int ref

(** AC functions *)
type cfg
val ac_dflt : cfg
val cfg : cfg pp

val is_ac_whnf : term -> bool
val is_current_ac_sym : cfg -> sym -> bool

val eq_modulo : bool -> (term -> term) -> term eq
val whnf_ac : cfg -> (cfg -> term -> term) -> term -> term
