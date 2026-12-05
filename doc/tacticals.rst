Tacticals
=========

The BNF grammar of tactics is in `lambdapi.bnf <https://raw.githubusercontent.com/Deducteam/lambdapi/master/doc/lambdapi.bnf>`__.

.. _all_hyps:

``all_hyps``
-------------

``all_hyps`` takes as argument a term of type ``(Π [l] [a:U l], η a → T) → T`` (see the ``eval`` tactical). In a context with ``n`` assumptions ``x₁:A₁``, …, ``xₙ:Aₙ``, ``all_hyps t`` applies in sequence ``eval (t _ _ xₙ)``, …, ``eval(t _ _ x₁)``, ignoring failing calls, but fails if all ``eval``'s fail.

.. _eval:

``eval``
--------

``eval`` takes as argument a term which, after normalization, can be interpreted as a tactic expression using the following builtins:

::

   builtin "String" ≔ …; // : TYPE
   builtin "Level" ≔ …; // : TYPE, written L below
   builtin "Univ" ≔ … // : L → TYPE, written U below
   builtin "Type" ≔ … // : Π [l:L], U l → TYPE, written η below
   builtin "Tactic" ≔ …; // : TYPE, written T below
   builtin "admit" ≔ …; // : T
   builtin "abstract" ≔ … // : Π [l l':L] [a:U l] (e: η a) (P:U l'), 
                   (Π Q:η a → U l', (η P → η (Q e)) → Tactic) → Tactic;
   builtin "all_hyps" ≔ …; // : (Π [l] [a:U l], η a → T) → T
   builtin "apply" ≔ …; // : Π [l] [a:U l], η a → T
   builtin "assume" ≔ …; // : String → Π [l] [a:U l], (η a → T) → T
   builtin "assumption" ≔ …; // : T
   builtin "change" := …; // : Π [l] [a:U l], η a → T
   builtin "compose" ≔ …; // : T → T → T (stands for ";")
   builtin "fail" ≔ …; // : T
   builtin "first_hyp" ≔ …; // : (Π [l] [a:U l], η a → T) → T
   builtin "focus" ≔ …; // : String -> T
   builtin "generalize" ≔ …; // : Π [l] [a:U l], η a → T
   builtin "have" ≔ …; // : String → Π [l] [a:U l], η a → T  
   builtin "induction" ≔ …; // : T
   builtin "orelse" ≔ …; // : T → T → T
   builtin "print" ≔ …; // : String → T
   builtin "refine" ≔ …; // : String → T
   builtin "reflexivity" ≔ …; // : T
   builtin "remove" ≔ …; // : Π [l] [a:U l], η a → T
   builtin "repeat" ≔ …; // : T → T
   builtin "rewrite" ≔ …; // : String → String → Π [l] [a:U l], η a → T
   builtin "set" ≔ …; // : String → Π [l] [a:U l], η a → T
   builtin "simplify" ≔ …; // : T
   builtin "simplify rule off" ≔ …; // : T
   builtin "solve" ≔ …; // : T
   builtin "symmetry" ≔ …; // : T
   builtin "try" ≔ …; // : T → T
   builtin "why3" ≔ …; // : T
   builtin "with_goal" ≔ …; // Π [l], (U l → T) → T

 - The tactics taking a string as argument need the ``"String"`` :ref:`builtin` to be set.

 - The string argument of ``refine`` is parsed as a term, and thus can contain underscores.

 - ``compose t u`` applies ``t`` and, in case of success, it applies ``u``.

 - ``with_goal [l] t`` calls the parameterized tactic ``t`` with current goal as parameter.

 - All other symbols are interpreted by the corresponding tactics.

An example of use is given in `Tactic.lp <https://github.com/Deducteam/lambdapi/blob/master/tests/OK/Tactic.lp>`__:

::

   symbol do_nothing ≔ #try #fail;

   require open tests.OK.Nat;

   symbol * : ℕ → Tactic → Tactic;
   notation * infix 20;

   rule 0 * _ ↪ do_nothing
   with $n +1 * $t ↪ $t & ($n * $t);

   require open tests.OK.Eq;

   symbol lemma x y z t : π (((x + y) + z) + t = x + (y + (z + t))) ≔
   begin
     assume x y z t;
     eval 2 * #rewrite "" "" addnA & #reflexivity
   end;

.. _first_hyp:

``first_hyp``
-------------

``first_hyp`` takes as argument a term of type ``(Π [l] [a:U l], η a → T) → T`` (see ``eval``). In a context with ``n`` assumptions ``x₁:A₁``, …, ``xₙ:Aₙ``, ``first_hyp t``,  applies ``eval (t _ _ xₙ)``. If the goal is solved, then it stops. Otherwise, it tries with the next assumption, and so on, until one succeeds, or else it fails.

.. _orelse:

``orelse``
----------

``orelse t1 t2`` applies ``t1``. If ``t1`` succeeds, then ``orelse t1 t2`` stops. Otherwise, ``orelse t1 t2`` applies ``t2``.

.. _repeat:

``repeat``
----------

``repeat t`` applies ``t`` on the first goal until the number of goals decreases.

.. _try:

``try``
-------

``try t`` applies ``t``. If ``t`` fails, then ``try t`` leaves the goal unchanged.

