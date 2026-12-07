Tacticals
=========

Except ``orelse``, ``repeat`` and ``try``, the other tacticals require
the following :ref:`builtins <builtin>` to be defined:

::

   builtin "String" ≔ …; // : TYPE
   builtin "Level" ≔ …; // : TYPE, written L below
   builtin "Univ" ≔ … // : L → TYPE, written U below
   builtin "Type" ≔ … // : Π [l:L], U l → TYPE, written η below
   builtin "Tactic" ≔ …; // : TYPE, written T below

.. _all_hyps:

``all_hyps``
-------------

``all_hyps`` takes as argument a term of type ``(Π [l] [a:U l], η a
→ T) → T`` (see the ``eval`` tactical). In a context with ``n``
assumptions ``x₁:A₁``, …, ``xₙ:Aₙ``, ``all_hyps t`` applies in
sequence ``eval (t _ _ xₙ)``, …, ``eval(t _ _ x₁)``, ignoring failing
calls, but fails if all ``eval``'s fail.

.. _eval:

``eval``
--------

``eval`` takes as argument a term of type ``T`` which, after head
normalization, is interpreted as a :ref:`tactic` using the following
builtins:

::

   builtin "admit" ≔ …; // : T
   builtin "all_hyps" ≔ …; // : (Π [l] [a:U l], η a → T) → T
   builtin "apply" ≔ …; // : Π [l] [a:U l], η a → T
   builtin "assume" ≔ …; // : String → Π [l] [a:U l], (η a → T) → T
   builtin "assumption" ≔ …; // : T
   builtin "change" := …; // : Π [l], U l → T
   builtin "compose" ≔ …; // : T → T → T (stands for ";")
   builtin "fail" ≔ …; // : T
   builtin "first_hyp" ≔ …; // : (Π [l] [a:U l], η a → T) → T
   builtin "focus" ≔ …; // : String -> T
   builtin "generalize" ≔ …; // : Π [l] [a:U l], η a → T
   builtin "have" ≔ …; // : String → Π [l] [a:U l], η a → T  
   builtin "induction" ≔ …; // : T
   builtin "napply" ≔ …; // : String → Π [l] [a:U l], η a → T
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

See for instance `Tactic.lp <https://github.com/Deducteam/lambdapi/blob/master/tests/OK/Tactic.lp>`__.

In the following, we denote by ``#t`` the user-defined symbol
associated to the builtin ``"t"``, e.g. ``#refine`` for ``refine``.

Remarks:

 - The string argument of ``#refine`` is parsed as a term, and thus
   can contain underscores.

 - ``#compose t u`` first applies ``t`` and, in case of success,
   applies ``u`` on the resulting goal.

 - ``#with_goal t`` reduces to ``t g`` where ``g`` is the current goal.

 - ``#change a`` is interpreted as ``change (η a)``.

 - ``#napply "" a`` is interpreted as ``napply a``.

 - ``#napply "n" a`` acts as ``apply a`` except that the number of inserted meta-variables is exactly ``n``.

 - All other symbols are interpreted by the corresponding :ref:`tactic`.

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

``first_hyp`` takes as argument a term of type ``(Π [l] [a:U l], η a → T) → T``. In a context with ``n`` assumptions ``x₁:A₁``, …, ``xₙ:Aₙ``, ``first_hyp t``,  applies ``eval (t _ _ xₙ)``. If the goal is solved, then it stops. Otherwise, it tries with the next assumption, and so on, until one succeeds, or else it fails.

.. _orelse:

``orelse``
----------

``orelse t1 t2`` applies ``t1``. If ``t1`` succeeds, then ``orelse t1
t2`` stops. Otherwise, ``orelse t1 t2`` applies ``t2``.

.. _repeat:

``repeat``
----------

``repeat t`` applies ``t`` on the first goal until the number of goals
decreases.

.. _try:

``try``
-------

``try t`` applies ``t``. If ``t`` fails, then ``try t`` leaves the
goal unchanged.

