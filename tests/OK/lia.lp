require open tests.OK.Prop tests.OK.Set tests.OK.Bool tests.OK.FOL
             tests.OK.Eq tests.OK.Comp tests.OK.ORing;
require tests.OK.Z as Int;

/* Simplification of linear expressions in an ordered ring (tests.OK.ORing),
   by reflection.

   Variables are numbered by (non-negative) integers.
   Normal forms are sparse lists of monomials `pcons k i p` (coefficient k
   in the ring, index i of the variable), ended by `pnil` or by a constant
   `pcst k`, with the invariant

     (I1) every coefficient k, and the constant k of pcst k, is non-zero,
     (I2) the indices are strictly increasing.

   All the functions building normal forms (cstNZ, consNZ, mono, addP)
   preserve this invariant, so that equal linear forms have syntactically
   equal normal forms: comparing them (eqP) is a structural test. The
   invariant is only needed for this completeness; the soundness lemmas below
   do not use it.

   The indices of the variables are in ℤ (module tests.OK.Z, imported as Int
   and not opened, so that its notations do not clash with those of ORing).
   The arithmetic lemmas used below are in tests.OK.ORing.

   The file is organised as follows:
     1. boolean equalities
     2. the abstract model: normal forms, operations, evaluation, soundness
     3. the syntax of expressions, normalisation and its soundness
     4. the builtins of the tactic lia_simpl

   Examples, on the instance of ℤ (tests.OK.ZasORing), are in
   tests.OK.simpl_test.                                                    */

/* ------------------------------------------------------------------------
   1. Boolean equalities
   ------------------------------------------------------------------------ */

opaque symbol isEq_Eq c : π (istrue (isEq c) ⇒ c = Eq) ≔
begin
  induction
  { assume h; reflexivity }
  { assume h; apply ⊥ₑ h }
  { assume h; apply ⊥ₑ h }
end;

// on the ring
symbol eqR [R : Set] [r : ORing R] (a b : τ R) ≔ isEq (a ≐ b);

opaque symbol eqR_sound [R : Set] [r : ORing R] (a b : τ R) :
  π (istrue (eqR a b)) → π (a = b) ≔
begin
  assume R r a b h; apply ≐_decides a b; apply isEq_Eq (a ≐ b) h
end;

// on the indices
symbol eqI (a b : Int.ℤ) ≔ isEq (Int.≐ a b);

opaque symbol eqI_sound a b : π (istrue (eqI a b)) → π (a = b) ≔
begin
  assume a b h; apply Int.≐_decides a b; apply isEq_Eq (Int.≐ a b) h
end;

/* ------------------------------------------------------------------------
   2. The abstract model
   ------------------------------------------------------------------------ */

// Environments: the value of the variable i ≥ 0 is nth ρ i (zero if out of
// range)
(R: Set) inductive Env : TYPE ≔
| enil : Env R
| econs : τ R → Env R → Env R;

symbol nth [R : Set] [r : ORing R] : Env R → Int.ℤ → τ R;
rule @nth $R $r enil _ ↪ @zero $R $r
with @nth $R $r (econs $x $ρ) $i
  ↪ case_Comp (Int.≐ $i 0) $x (@zero $R $r) (@nth $R $r $ρ (Int.- $i 1));

// Normal forms: pcons k i p is k * x_i + p, pcst k is the constant k
(R: Set) inductive Poly : TYPE ≔
| pnil : Poly R
| pcst : τ R → Poly R
| pcons : τ R → Int.ℤ → Poly R → Poly R;

symbol poly : Set → Set;
rule τ (poly $R) ↪ Poly $R;

// cstNZ k: the constant k, pnil if k = 0 (keeps I1)
symbol cstC [R : Set] : Comp → τ R → Poly R;
rule cstC Eq _ ↪ pnil
with cstC Lt $k ↪ pcst $k
with cstC Gt $k ↪ pcst $k;

symbol cstNZ [R : Set] [r : ORing R] (k : τ R) : Poly R ≔ cstC (k ≐ zero) k;

// consNZ k i p: pcons k i p, unless k = 0 (keeps I1)
symbol consC [R : Set] : Comp → τ R → Int.ℤ → Poly R → Poly R;
rule consC Eq _ _ $p ↪ $p
with consC Lt $k $i $p ↪ pcons $k $i $p
with consC Gt $k $i $p ↪ pcons $k $i $p;

symbol consNZ [R : Set] [r : ORing R] (k : τ R) (i : Int.ℤ) (p : Poly R)
  : Poly R ≔ consC (k ≐ zero) k i p;

// mono k i: the monomial k * x_i
symbol mono [R : Set] [r : ORing R] (k : τ R) (i : Int.ℤ) : Poly R ≔
  consNZ k i pnil;

// addP: merge of two sorted lists, adding the coefficients of equal indices
// and the constants, dropping the null ones; the constant stays at the end
// (keeps I1 and I2)
symbol addP [R : Set] [r : ORing R] : Poly R → Poly R → Poly R;
symbol addM [R : Set] [r : ORing R] :
  Comp → τ R → Int.ℤ → Poly R → τ R → Int.ℤ → Poly R → Poly R;
rule @addP $R $r pnil $q ↪ $q
with @addP $R $r (pcst $a) pnil ↪ pcst $a
with @addP $R $r (pcst $a) (pcst $b) ↪ @cstNZ $R $r (@+ $R $r $a $b)
with @addP $R $r (pcst $a) (pcons $b $j $q)
  ↪ pcons $b $j (@addP $R $r (pcst $a) $q)
with @addP $R $r (pcons $a $i $p) pnil ↪ pcons $a $i $p
with @addP $R $r (pcons $a $i $p) (pcst $b)
  ↪ pcons $a $i (@addP $R $r $p (pcst $b))
with @addP $R $r (pcons $a $i $p) (pcons $b $j $q)
  ↪ @addM $R $r (Int.≐ $i $j) $a $i $p $b $j $q
with @addM $R $r Eq $a $i $p $b _ $q
  ↪ @consNZ $R $r (@+ $R $r $a $b) $i (@addP $R $r $p $q)
with @addM $R $r Lt $a $i $p $b $j $q
  ↪ pcons $a $i (@addP $R $r $p (pcons $b $j $q))
with @addM $R $r Gt $a $i $p $b $j $q
  ↪ pcons $b $j (@addP $R $r (pcons $a $i $p) $q);

// Structural (boolean) equality of normal forms
symbol eqP [R : Set] [r : ORing R] : Poly R → Poly R → 𝔹;
rule @eqP _ _ pnil pnil ↪ true
with @eqP _ _ pnil (pcst _) ↪ false
with @eqP _ _ pnil (pcons _ _ _) ↪ false
with @eqP _ _ (pcst _) pnil ↪ false
with @eqP $R $r (pcst $a) (pcst $b) ↪ @eqR $R $r $a $b
with @eqP _ _ (pcst _) (pcons _ _ _) ↪ false
with @eqP _ _ (pcons _ _ _) pnil ↪ false
with @eqP _ _ (pcons _ _ _) (pcst _) ↪ false
with @eqP $R $r (pcons $a $i $p) (pcons $b $j $q)
  ↪ @eqR $R $r $a $b and (eqI $i $j and @eqP $R $r $p $q);

// Evaluation
symbol evalP [R : Set] [r : ORing R] : Env R → Poly R → τ R;
rule @evalP $R $r _ pnil ↪ @zero $R $r
with @evalP _ _ _ (pcst $k) ↪ $k
with @evalP $R $r $ρ (pcons $k $i $p)
  ↪ @+ $R $r (@* $R $r $k (@nth $R $r $ρ $i)) (@evalP $R $r $ρ $p);

// Soundness of the operations of the model

opaque symbol cstNZ_sound [R : Set] [r : ORing R] (ρ : Env R) (k : τ R) :
  π (evalP ρ (cstNZ k) = k) ≔
begin
  assume R r ρ k;
  refine ind_Comp (λ c, (k ≐ zero) = c ⇒ evalP ρ (cstC c k) = k)
           _ _ _ (k ≐ zero) (eq_refl (k ≐ zero))
  { assume h; symmetry; apply ≐_decides k zero h }
  { assume h; reflexivity }
  { assume h; reflexivity }
end;

opaque symbol consNZ_sound [R : Set] [r : ORing R] (ρ : Env R) (k : τ R)
  (i : Int.ℤ) (p : Poly R) :
  π (evalP ρ (consNZ k i p) = k * nth ρ i + evalP ρ p) ≔
begin
  assume R r ρ k i p;
  refine ind_Comp (λ c, (k ≐ zero) = c ⇒
                        evalP ρ (consC c k i p) = k * nth ρ i + evalP ρ p)
           _ _ _ (k ≐ zero) (eq_refl (k ≐ zero))
  { assume h; rewrite ≐_decides k zero h; rewrite *_0_l; symmetry; apply 0_+ }
  { assume h; reflexivity }
  { assume h; reflexivity }
end;

opaque symbol mono_sound [R : Set] [r : ORing R] (ρ : Env R) (k : τ R)
  (i : Int.ℤ) : π (evalP ρ (mono k i) = k * nth ρ i) ≔
begin
  assume R r ρ k i;
  have e: π (evalP ρ (consNZ k i pnil) = k * nth ρ i)
  { rewrite consNZ_sound ρ k i pnil; apply +_0 };
  refine e
end;

opaque symbol addP_sound [R : Set] [r : ORing R] (ρ : Env R) (p q : Poly R) :
  π (evalP ρ (addP p q) = evalP ρ p + evalP ρ q) ≔
begin
  assume R r ρ;
  induction
  // pnil
  { assume q; symmetry; apply 0_+ }
  // pcst a
  { assume a;
    induction
    // pnil
    { symmetry; apply +_0 }
    // pcst b
    { assume b; apply cstNZ_sound ρ (a + b) }
    // pcons b j q
    { assume b j q ihq;
      have e: π (b * nth ρ j + evalP ρ (addP (pcst a) q)
                 = a + (b * nth ρ j + evalP ρ q))
      { rewrite ihq; apply +_left_comm (b * nth ρ j) a (evalP ρ q) };
      refine e } }
  // pcons a i p
  { assume a i p ih;
    induction
    // pnil
    { symmetry; apply +_0 }
    // pcst b
    { assume b;
      have e: π (a * nth ρ i + evalP ρ (addP p (pcst b))
                 = (a * nth ρ i + evalP ρ p) + b)
      { rewrite ih (pcst b); symmetry; apply +_assoc (a * nth ρ i) (evalP ρ p) b };
      refine e }
    // pcons b j q
    { assume b j q ihq;
      refine ind_Comp
        (λ c, (Int.≐ i j) = c ⇒ evalP ρ (addM c a i p b j q)
                             = (a * nth ρ i + evalP ρ p) + (b * nth ρ j + evalP ρ q))
        _ _ _ (Int.≐ i j) (eq_refl (Int.≐ i j))
      // Eq: same variable
      { assume h; rewrite left Int.≐_decides i j h;
        have e: π (evalP ρ (consNZ (a + b) i (addP p q))
                   = (a * nth ρ i + evalP ρ p) + (b * nth ρ i + evalP ρ q))
        { rewrite consNZ_sound ρ (a + b) i (addP p q); rewrite ih q;
          rewrite *_distr_r;
          apply add4 (a * nth ρ i) (b * nth ρ i) (evalP ρ p) (evalP ρ q) };
        refine e }
      // Lt
      { assume h;
        have e: π (a * nth ρ i + evalP ρ (addP p (pcons b j q))
                   = (a * nth ρ i + evalP ρ p) + (b * nth ρ j + evalP ρ q))
        { rewrite ih (pcons b j q);
          symmetry;
          apply +_assoc (a * nth ρ i) (evalP ρ p) (b * nth ρ j + evalP ρ q) };
        refine e }
      // Gt
      { assume h;
        have e: π (b * nth ρ j + evalP ρ (addP (pcons a i p) q)
                   = (a * nth ρ i + evalP ρ p) + (b * nth ρ j + evalP ρ q))
        { rewrite ihq;
          apply +_left_comm (b * nth ρ j) (a * nth ρ i + evalP ρ p) (evalP ρ q) };
        refine e } } }
end;

opaque symbol eqP_sound [R : Set] [r : ORing R] (ρ : Env R) (p q : Poly R) :
  π (istrue (eqP p q)) → π (evalP ρ p = evalP ρ q) ≔
begin
  assume R r ρ;
  induction
  // pnil
  { induction
    { assume h; reflexivity }
    { assume b h; apply ⊥ₑ h }
    { assume b j q ihq h; apply ⊥ₑ h } }
  // pcst a
  { assume a;
    induction
    { assume h; apply ⊥ₑ h }
    { assume b h; apply eqR_sound a b h }
    { assume b j q ihq h; apply ⊥ₑ h } }
  // pcons a i p
  { assume a i p ih;
    induction
    { assume h; apply ⊥ₑ h }
    { assume b h; apply ⊥ₑ h }
    { assume b j q ihq h;
      have hab: π (istrue (eqR a b))
      { apply @andₑ₁ (eqR a b) (eqI i j and eqP p q) h };
      have hr: π (istrue (eqI i j and eqP p q))
      { apply @andₑ₂ (eqR a b) (eqI i j and eqP p q) h };
      have e: π (a * nth ρ i + evalP ρ p = b * nth ρ j + evalP ρ q)
      { rewrite eqR_sound a b hab;
        rewrite eqI_sound i j (@andₑ₁ (eqI i j) (eqP p q) hr);
        rewrite ih q (@andₑ₂ (eqI i j) (eqP p q) hr);
        reflexivity };
      refine e } }
end;

/* ------------------------------------------------------------------------
   3. Expressions, normalisation and its soundness
   ------------------------------------------------------------------------ */

(R: Set) inductive Coeff: TYPE ≔
  CNone: Coeff R
| CLeft: τ R → Coeff R
| CRight: τ R → Coeff R;

(R: Set) inductive AbsR : TYPE ≔
| AbsAdd: AbsR R → AbsR R → AbsR R
| AbsSub: AbsR R → AbsR R → AbsR R
| AbsOpp: AbsR R → AbsR R
| AbsExp: Coeff R → Int.ℤ → AbsR R  // abstracted expression
| AbsCst: τ R → AbsR R;   // constant

symbol absR : Set → Set;
rule τ (absR $R) ↪ AbsR $R;

symbol cmul [R : Set] [r : ORing R] : τ R → Coeff R → τ R;
rule @cmul _ _ $k CNone ↪ $k
with @cmul $R $r $k (CLeft $k') ↪ @* $R $r $k $k'
with @cmul $R $r $k (CRight $k') ↪ @* $R $r $k $k';

/* Unlike in tests.OK.lia, mul has no special rule for k = 0: the null
   coefficients are anyway removed by cstNZ and consNZ. */
symbol mul [R : Set] [r : ORing R] : τ R → AbsR R → Poly R;
rule @mul $R $r $k (AbsAdd $e1 $e2)
  ↪ @addP $R $r (@mul $R $r $k $e1) (@mul $R $r $k $e2)
with @mul $R $r $k (AbsSub $e1 $e2)
  ↪ @addP $R $r (@mul $R $r $k $e1) (@mul $R $r (@— $R $r $k) $e2)
with @mul $R $r $k (AbsOpp $e) ↪ @mul $R $r (@— $R $r $k) $e
with @mul $R $r $k (AbsCst $k') ↪ @cstNZ $R $r (@* $R $r $k $k')
with @mul $R $r $k (AbsExp $c $e) ↪ @mono $R $r (@cmul $R $r $k $c) $e;

symbol norm [R : Set] [r : ORing R] (e: AbsR R): Poly R ≔ mul one e;

// Interpretation of expressions in an environment ρ
symbol toR [R : Set] [r : ORing R] : Env R → AbsR R → τ R;
rule @toR $R $r $ρ (AbsAdd $e1 $e2)
  ↪ @+ $R $r (@toR $R $r $ρ $e1) (@toR $R $r $ρ $e2)
with @toR $R $r $ρ (AbsSub $e1 $e2)
  ↪ @- $R $r (@toR $R $r $ρ $e1) (@toR $R $r $ρ $e2)
with @toR $R $r $ρ (AbsOpp $e) ↪ @— $R $r (@toR $R $r $ρ $e)
with @toR _ _ _ (AbsCst $k) ↪ $k
with @toR $R $r $ρ (AbsExp CNone $n) ↪ @nth $R $r $ρ $n
with @toR $R $r $ρ (AbsExp (CLeft $k) $n) ↪ @* $R $r $k (@nth $R $r $ρ $n)
with @toR $R $r $ρ (AbsExp (CRight $k) $n) ↪ @* $R $r (@nth $R $r $ρ $n) $k;

// Soundness of mul

opaque symbol cmul_toR [R : Set] [r : ORing R] (ρ : Env R) (k : τ R)
  (c : Coeff R) (n : Int.ℤ) :
  π (cmul k c * nth ρ n = k * toR ρ (AbsExp c n)) ≔
begin
  assume R r ρ k;
  induction
  { assume n; reflexivity }
  { assume k' n; apply *_assoc k k' (nth ρ n) }
  { assume k' n;
    have e: π ((k * k') * nth ρ n = k * (nth ρ n * k'))
    { rewrite *_assoc; rewrite *_com k' (nth ρ n); reflexivity };
    refine e }
end;

opaque symbol mul_sound [R : Set] [r : ORing R] (ρ : Env R) (e : AbsR R)
  (k : τ R) : π (evalP ρ (mul k e) = k * toR ρ e) ≔
begin
  assume R r ρ;
  induction
  // AbsAdd
  { assume e1 h1 e2 h2 k;
    have e: π (evalP ρ (addP (mul k e1) (mul k e2)) = k * (toR ρ e1 + toR ρ e2))
    { rewrite addP_sound; rewrite h1 k; rewrite h2 k; symmetry;
      apply *_distr_l k (toR ρ e1) (toR ρ e2) };
    refine e }
  // AbsSub
  { assume e1 h1 e2 h2 k;
    have e: π (evalP ρ (addP (mul k e1) (mul (— k) e2))
               = k * (toR ρ e1 - toR ρ e2))
    { rewrite addP_sound; rewrite h1 k; rewrite h2 (— k); rewrite -_def;
      rewrite *_distr_l; rewrite left neg_mul_l; rewrite neg_mul_r; reflexivity };
    refine e }
  // AbsOpp
  { assume e1 h1 k;
    have e: π (evalP ρ (mul (— k) e1) = k * — toR ρ e1)
    { rewrite h1 (— k); rewrite left neg_mul_l; apply neg_mul_r k (toR ρ e1) };
    refine e }
  // AbsExp
  { assume c n k;
    have e: π (evalP ρ (mono (cmul k c) n) = k * toR ρ (AbsExp c n))
    { rewrite mono_sound; apply cmul_toR ρ k c n };
    refine e }
  // AbsCst
  { assume c k; apply cstNZ_sound ρ (k * c) }
end;

opaque symbol norm_sound [R : Set] [r : ORing R] (ρ : Env R) (e : AbsR R) :
  π (evalP ρ (norm e) = toR ρ e) ≔
begin
  assume R r ρ e;
  have h: π (evalP ρ (mul one e) = one * toR ρ e) { apply mul_sound ρ e one };
  rewrite left *_one_l (toR ρ e); refine h
end;

opaque symbol lia_eq [R : Set] [r : ORing R] (ρ: Env R) (e1 e2: AbsR R) :
  π (istrue (eqP (norm e1) (norm e2))) → π (toR ρ e1 = toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  rewrite left norm_sound ρ e1;
  rewrite left norm_sound ρ e2;
  apply eqP_sound ρ (norm e1) (norm e2) h
end;

// Sign tests on normal forms

symbol pLe [R : Set] [r : ORing R] : Poly R → 𝔹;
rule @pLe _ _ pnil ↪ true
with @pLe $R $r (pcst $k) ↪ isLe (@≐ $R $r $k (@zero $R $r))
with @pLe _ _ (pcons _ _ _) ↪ false;

symbol pGe [R : Set] [r : ORing R] : Poly R → 𝔹;
rule @pGe _ _ pnil ↪ true
with @pGe $R $r (pcst $k) ↪ isLe (@≐ $R $r (@zero $R $r) $k)
with @pGe _ _ (pcons _ _ _) ↪ false;

opaque symbol pGe_sound [R : Set] [r : ORing R] (ρ : Env R) (e : Poly R) :
  π (istrue (pGe e)) → π (evalP ρ e ≥ zero) ≔
begin
  assume R r ρ;
  induction
  { assume h; simplify; rewrite ≐_refl zero; refine ⊤ᵢ }
  { assume c h; refine h }
  { assume x1 x2 x3 h1 h2; refine ⊥ₑ h2 }
end;

symbol pGt [R : Set] [r : ORing R] : Poly R → 𝔹;
rule @pGt _ _ pnil ↪ false
with @pGt $R $r (pcst $k) ↪ isLt (@≐ $R $r (@zero $R $r) $k)
with @pGt _ _ (pcons _ _ _) ↪ false;

opaque symbol pGt_sound [R : Set] [r : ORing R] (ρ : Env R) (e : Poly R) :
  π (istrue (pGt e)) → π (evalP ρ e > zero) ≔
begin
  assume R r ρ;
  induction
  { assume h; refine ⊥ₑ h }
  { assume c h; refine h }
  { assume x1 x2 x3 h1 h2; refine ⊥ₑ h2 }
end;

symbol pLt [R : Set] [r : ORing R] : Poly R → 𝔹;
rule @pLt _ _ pnil ↪ false
with @pLt $R $r (pcst $k) ↪ isLt (@≐ $R $r $k (@zero $R $r))
with @pLt _ _ (pcons _ _ _) ↪ false;

opaque symbol lia_le [R : Set] [r : ORing R] (ρ: Env R) (e1 e2: AbsR R) :
  π (istrue (pGe (norm (AbsSub e2 e1)))) → π (toR ρ e1 ≤ toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  refine sub_≤ (toR ρ e1) (toR ρ e2) _;
  change (π (toR ρ (AbsSub e2 e1) ≥ zero));
  rewrite left norm_sound ρ (AbsSub e2 e1);
  refine pGe_sound ρ (norm (AbsSub e2 e1)) h
end;

opaque symbol lia_lt [R : Set] [r : ORing R] (ρ: Env R) (e1 e2: AbsR R) :
  π (istrue (pGt (norm (AbsSub e2 e1)))) → π (toR ρ e1 < toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  refine sub_< (toR ρ e1) (toR ρ e2) _;
  change (π (toR ρ (AbsSub e2 e1) > zero));
  rewrite left norm_sound ρ (AbsSub e2 e1);
  refine pGt_sound ρ (norm (AbsSub e2 e1)) h
end;

opaque symbol lia_ge [R : Set] [r : ORing R] (ρ: Env R) (e1 e2: AbsR R) :
  π (istrue (pGe (norm (AbsSub e1 e2)))) → π (toR ρ e1 ≥ toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  refine sub_≥ (toR ρ e1) (toR ρ e2) _;
  change (π (toR ρ (AbsSub e1 e2) ≥ zero));
  rewrite left norm_sound ρ (AbsSub e1 e2);
  refine pGe_sound ρ (norm (AbsSub e1 e2)) h
end;

opaque symbol lia_gt [R : Set] [r : ORing R] (ρ: Env R) (e1 e2: AbsR R) :
  π (istrue (pGt (norm (AbsSub e1 e2)))) → π (toR ρ e1 > toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  refine sub_> (toR ρ e1) (toR ρ e2) _;
  change (π (toR ρ (AbsSub e1 e2) > zero));
  rewrite left norm_sound ρ (AbsSub e1 e2);
  refine pGt_sound ρ (norm (AbsSub e1 e2)) h
end;

/* ------------------------------------------------------------------------
   4. Builtins for the tactic lia_simpl

   The tactic recognises the generic operators applied to their implicit
   arguments R and r, and passes R to the constructors (enil, econs, AbsAdd,
   ...) and R, r to the lemmas lia_goal_*. The coefficients recognised by the
   tactic are the integer literals of tests.OK.Z: it applies to rings whose
   carrier is ℤ (see tests.OK.ZasORing). "zint_set" is not declared: the
   carrier is not fixed.
   ------------------------------------------------------------------------ */

symbol abst_lmul [R : Set] (k : τ R) (e : Int.ℤ) : AbsR R ≔ AbsExp (CLeft k) e;
symbol abst_rmul [R : Set] (e : Int.ℤ) (k : τ R) : AbsR R ≔ AbsExp (CRight k) e;
symbol abst_var [R : Set] (e : Int.ℤ) : AbsR R ≔ AbsExp CNone e;

builtin "zadd" ≔ +;
builtin "zsub" ≔ -;
builtin "zmul" ≔ *;
builtin "zopp" ≔ —;

builtin "abst_add" ≔ AbsAdd;
builtin "abst_sub" ≔ AbsSub;
builtin "abst_var" ≔ abst_var;
builtin "abst_lmul" ≔ abst_lmul;
builtin "abst_rmul" ≔ abst_rmul;
builtin "abst_opp" ≔ AbsOpp;
builtin "abst_cst" ≔ AbsCst;

builtin "list_empty" ≔ enil;
builtin "list_cons" ≔ econs;

builtin "lia_goal_eq" ≔ lia_eq;
builtin "lia_goal_le" ≔ lia_le;
builtin "lia_goal_lt" ≔ lia_lt;
builtin "lia_goal_ge" ≔ lia_ge;
builtin "lia_goal_gt" ≔ lia_gt;

builtin "zle" ≔ ≤;
builtin "zlt" ≔ <;
builtin "zge" ≔ ≥;
builtin "zgt" ≔ >;

builtin "⊤ᵢ" ≔ ⊤ᵢ;
