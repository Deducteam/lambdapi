require open tests.OK.Prop tests.OK.Set tests.OK.Bool tests.OK.FOL
             tests.OK.Eq tests.OK.Comp tests.OK.ORing;
require tests.OK.Z as Int;

/* Simplification of linear expressions in an ordered ring (tests.OK.ORing),
   by reflection.

   Variables are numbered by (non-negative) integers.
   Normal forms are sparse lists of monomials `pcons k i p` (integer
   coefficient k, index i of the variable), ended by `pnil` or by a constant
   `pcst k`, with the invariant

     (I1) every coefficient k, and the constant k of pcst k, is non-zero,
     (I2) the indices are strictly increasing.

   All the functions building normal forms (cstNZ, consNZ, mono, addP)
   preserve this invariant, so that equal linear forms have syntactically
   equal normal forms: comparing them (eqP) is a structural test. The
   invariant is only needed for this completeness; the soundness lemmas below
   do not use it.

   The coefficients and the indices are integers of tests.OK.Z (imported as
   Int and not opened, so that its notations do not clash with those of
   ORing): normal forms and expressions do not depend on the ring, and the
   normalisation and the tests on normal forms compute in ℤ, whatever the
   ring. Only the evaluation depends on the ring, the coefficient k being
   interpreted as ofZ k (k times the unit). The arithmetic lemmas used below
   are in tests.OK.ORing.

   The file is organised as follows:
     1. boolean equality on ℤ
     2. the abstract model: normal forms, operations, evaluation, soundness
     3. the syntax of expressions, normalisation and its soundness
     4. the builtins of the tactic lia_simpl

   Examples, on the instance of ℤ (tests.OK.ZasORing), are in
   tests.OK.simpl_test.                                                    */

/* ------------------------------------------------------------------------
   1. Boolean equality on ℤ
   ------------------------------------------------------------------------ */

opaque symbol isEq_Eq c : π (istrue (isEq c) ⇒ c = Eq) ≔
begin
  induction
  { assume h; reflexivity }
  { assume h; apply ⊥ₑ h }
  { assume h; apply ⊥ₑ h }
end;

symbol eqZ (a b : Int.ℤ) ≔ isEq (Int.≐ a b);

opaque symbol eqZ_sound a b : π (istrue (eqZ a b)) → π (a = b) ≔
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
inductive Poly : TYPE ≔
| pnil : Poly
| pcst : Int.ℤ → Poly
| pcons : Int.ℤ → Int.ℤ → Poly → Poly;

symbol poly : Set;
rule τ poly ↪ Poly;

// cstNZ k: the constant k, pnil if k = 0 (keeps I1)
symbol cstNZ : Int.ℤ → Poly;
rule cstNZ Int.Z0 ↪ pnil
with cstNZ (Int.Zpos $k) ↪ pcst (Int.Zpos $k)
with cstNZ (Int.Zneg $k) ↪ pcst (Int.Zneg $k);

// consNZ k i p: pcons k i p, unless k = 0 (keeps I1)
symbol consNZ : Int.ℤ → Int.ℤ → Poly → Poly;
rule consNZ Int.Z0 _ $p ↪ $p
with consNZ (Int.Zpos $k) $i $p ↪ pcons (Int.Zpos $k) $i $p
with consNZ (Int.Zneg $k) $i $p ↪ pcons (Int.Zneg $k) $i $p;

// mono k i: the monomial k * x_i
symbol mono (k i : Int.ℤ) : Poly ≔ consNZ k i pnil;

// addP: merge of two sorted lists, adding the coefficients of equal indices
// and the constants, dropping the null ones; the constant stays at the end
// (keeps I1 and I2)
symbol addP : Poly → Poly → Poly;
symbol addM : Comp → Int.ℤ → Int.ℤ → Poly → Int.ℤ → Int.ℤ → Poly → Poly;
rule addP pnil $q ↪ $q
with addP (pcst $a) pnil ↪ pcst $a
with addP (pcst $a) (pcst $b) ↪ cstNZ (Int.+ $a $b)
with addP (pcst $a) (pcons $b $j $q) ↪ pcons $b $j (addP (pcst $a) $q)
with addP (pcons $a $i $p) pnil ↪ pcons $a $i $p
with addP (pcons $a $i $p) (pcst $b) ↪ pcons $a $i (addP $p (pcst $b))
with addP (pcons $a $i $p) (pcons $b $j $q) ↪ addM (Int.≐ $i $j) $a $i $p $b $j $q
with addM Eq $a $i $p $b _ $q ↪ consNZ (Int.+ $a $b) $i (addP $p $q)
with addM Lt $a $i $p $b $j $q ↪ pcons $a $i (addP $p (pcons $b $j $q))
with addM Gt $a $i $p $b $j $q ↪ pcons $b $j (addP (pcons $a $i $p) $q);

// Structural (boolean) equality of normal forms
symbol eqP : Poly → Poly → 𝔹;
rule eqP pnil pnil ↪ true
with eqP pnil (pcst _) ↪ false
with eqP pnil (pcons _ _ _) ↪ false
with eqP (pcst _) pnil ↪ false
with eqP (pcst $a) (pcst $b) ↪ eqZ $a $b
with eqP (pcst _) (pcons _ _ _) ↪ false
with eqP (pcons _ _ _) pnil ↪ false
with eqP (pcons _ _ _) (pcst _) ↪ false
with eqP (pcons $a $i $p) (pcons $b $j $q) ↪ eqZ $a $b and (eqZ $i $j and eqP $p $q);

// Evaluation in a ring
symbol evalP [R : Set] [r : ORing R] : Env R → Poly → τ R;
rule @evalP $R $r _ pnil ↪ @zero $R $r
with @evalP $R $r _ (pcst $k) ↪ @ofZ $R $r $k
with @evalP $R $r $ρ (pcons $k $i $p)
  ↪ @+ $R $r (@* $R $r (@ofZ $R $r $k) (@nth $R $r $ρ $i)) (@evalP $R $r $ρ $p);

// Soundness of the operations of the model

opaque symbol cstNZ_sound [R : Set] [r : ORing R] (ρ : Env R) (k : Int.ℤ) :
  π (evalP ρ (cstNZ k) = ofZ k) ≔
begin
  assume R r ρ;
  induction
  { symmetry; apply @ofZ_0 R r }
  { assume k; reflexivity }
  { assume k; reflexivity }
end;

opaque symbol consNZ_sound [R : Set] [r : ORing R] (ρ : Env R) (k i : Int.ℤ)
  (p : Poly) : π (evalP ρ (consNZ k i p) = ofZ k * nth ρ i + evalP ρ p) ≔
begin
  assume R r ρ;
  induction
  { assume i p; rewrite @ofZ_0 R r; rewrite *_0_l (nth ρ i); symmetry;
    apply 0_+ (evalP ρ p) }
  { assume k i p; reflexivity }
  { assume k i p; reflexivity }
end;

opaque symbol mono_sound [R : Set] [r : ORing R] (ρ : Env R) (k i : Int.ℤ) :
  π (evalP ρ (mono k i) = ofZ k * nth ρ i) ≔
begin
  assume R r ρ k i;
  have e: π (evalP ρ (consNZ k i pnil) = ofZ k * nth ρ i)
  { rewrite consNZ_sound ρ k i pnil; apply +_0 (ofZ k * nth ρ i) };
  refine e
end;

opaque symbol addP_sound [R : Set] [r : ORing R] (ρ : Env R) (p q : Poly) :
  π (evalP ρ (addP p q) = evalP ρ p + evalP ρ q) ≔
begin
  assume R r ρ;
  induction
  // pnil
  { assume q; symmetry; apply 0_+ (evalP ρ q) }
  // pcst a
  { assume a;
    induction
    // pnil
    { symmetry; apply +_0 (ofZ a) }
    // pcst b
    { assume b;
      have e: π (evalP ρ (cstNZ (Int.+ a b)) = ofZ a + ofZ b)
      { rewrite cstNZ_sound ρ (Int.+ a b); apply ofZ_add a b };
      refine e }
    // pcons b j q
    { assume b j q ihq;
      have e: π (ofZ b * nth ρ j + evalP ρ (addP (pcst a) q)
                 = ofZ a + (ofZ b * nth ρ j + evalP ρ q))
      { rewrite ihq; apply +_left_comm (ofZ b * nth ρ j) (ofZ a) (evalP ρ q) };
      refine e } }
  // pcons a i p
  { assume a i p ih;
    induction
    // pnil
    { symmetry; apply +_0 (ofZ a * nth ρ i + evalP ρ p) }
    // pcst b
    { assume b;
      have e: π (ofZ a * nth ρ i + evalP ρ (addP p (pcst b))
                 = (ofZ a * nth ρ i + evalP ρ p) + ofZ b)
      { rewrite ih (pcst b); symmetry;
        apply +_assoc (ofZ a * nth ρ i) (evalP ρ p) (ofZ b) };
      refine e }
    // pcons b j q
    { assume b j q ihq;
      refine ind_Comp
        (λ c, (Int.≐ i j) = c ⇒ evalP ρ (addM c a i p b j q)
                 = (ofZ a * nth ρ i + evalP ρ p) + (ofZ b * nth ρ j + evalP ρ q))
        _ _ _ (Int.≐ i j) (eq_refl (Int.≐ i j))
      // Eq: same variable
      { assume h; rewrite left Int.≐_decides i j h;
        have e: π (evalP ρ (consNZ (Int.+ a b) i (addP p q))
                   = (ofZ a * nth ρ i + evalP ρ p) + (ofZ b * nth ρ i + evalP ρ q))
        { rewrite consNZ_sound ρ (Int.+ a b) i (addP p q); rewrite ih q;
          rewrite ofZ_add a b; rewrite *_distr_r (ofZ a) (ofZ b) (nth ρ i);
          apply add4 (ofZ a * nth ρ i) (ofZ b * nth ρ i) (evalP ρ p) (evalP ρ q) };
        refine e }
      // Lt
      { assume h;
        have e: π (ofZ a * nth ρ i + evalP ρ (addP p (pcons b j q))
                   = (ofZ a * nth ρ i + evalP ρ p) + (ofZ b * nth ρ j + evalP ρ q))
        { rewrite ih (pcons b j q);
          symmetry;
          apply +_assoc (ofZ a * nth ρ i) (evalP ρ p) (ofZ b * nth ρ j + evalP ρ q) };
        refine e }
      // Gt
      { assume h;
        have e: π (ofZ b * nth ρ j + evalP ρ (addP (pcons a i p) q)
                   = (ofZ a * nth ρ i + evalP ρ p) + (ofZ b * nth ρ j + evalP ρ q))
        { rewrite ihq;
          apply +_left_comm (ofZ b * nth ρ j) (ofZ a * nth ρ i + evalP ρ p) (evalP ρ q) };
        refine e } } }
end;

opaque symbol eqP_sound [R : Set] [r : ORing R] (ρ : Env R) (p q : Poly) :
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
    { assume b h;
      have e: π (ofZ a = ofZ b) { rewrite eqZ_sound a b h; reflexivity };
      refine e }
    { assume b j q ihq h; apply ⊥ₑ h } }
  // pcons a i p
  { assume a i p ih;
    induction
    { assume h; apply ⊥ₑ h }
    { assume b h; apply ⊥ₑ h }
    { assume b j q ihq h;
      have hab: π (istrue (eqZ a b))
      { apply @andₑ₁ (eqZ a b) (eqZ i j and eqP p q) h };
      have hr: π (istrue (eqZ i j and eqP p q))
      { apply @andₑ₂ (eqZ a b) (eqZ i j and eqP p q) h };
      have e: π (ofZ a * nth ρ i + evalP ρ p = ofZ b * nth ρ j + evalP ρ q)
      { rewrite eqZ_sound a b hab;
        rewrite eqZ_sound i j (@andₑ₁ (eqZ i j) (eqP p q) hr);
        rewrite ih q (@andₑ₂ (eqZ i j) (eqP p q) hr);
        reflexivity };
      refine e } }
end;

/* ------------------------------------------------------------------------
   3. Expressions, normalisation and its soundness
   ------------------------------------------------------------------------ */

inductive Coeff: TYPE ≔
  CNone: Coeff
| CLeft: Int.ℤ → Coeff
| CRight: Int.ℤ → Coeff;

inductive AbsZ : TYPE ≔
| AbsAdd: AbsZ → AbsZ → AbsZ
| AbsSub: AbsZ → AbsZ → AbsZ
| AbsOpp: AbsZ → AbsZ
| AbsExp: Coeff → Int.ℤ → AbsZ  // abstracted expression
| AbsCst: Int.ℤ → AbsZ   // constant ofZ k
| AbsZero: AbsZ          // zero of the ring
| AbsOne: AbsZ;          // unit of the ring

symbol absZ : Set;
rule τ absZ ↪ AbsZ;

symbol cmul : Int.ℤ → Coeff → Int.ℤ;
rule cmul $k CNone ↪ $k
with cmul $k (CLeft $k') ↪ Int.* $k $k'
with cmul $k (CRight $k') ↪ Int.* $k $k';

/* Unlike in the first version of this file, mul has no special rule for
   k = 0: the null coefficients are anyway removed by cstNZ and consNZ. */
symbol mul : Int.ℤ → AbsZ → Poly;
rule mul $k (AbsAdd $e1 $e2) ↪ addP (mul $k $e1) (mul $k $e2)
with mul $k (AbsSub $e1 $e2) ↪ addP (mul $k $e1) (mul (Int.— $k) $e2)
with mul $k (AbsOpp $e) ↪ mul (Int.— $k) $e
with mul $k (AbsCst $k') ↪ cstNZ (Int.* $k $k')
with mul $k (AbsExp $c $e) ↪ mono (cmul $k $c) $e
with mul _ AbsZero ↪ pnil
with mul $k AbsOne ↪ cstNZ $k;

symbol norm (e : AbsZ) : Poly ≔ mul 1 e;

// Interpretation of expressions in a ring, in an environment ρ
symbol toR [R : Set] [r : ORing R] : Env R → AbsZ → τ R;
rule @toR $R $r $ρ (AbsAdd $e1 $e2)
  ↪ @+ $R $r (@toR $R $r $ρ $e1) (@toR $R $r $ρ $e2)
with @toR $R $r $ρ (AbsSub $e1 $e2)
  ↪ @- $R $r (@toR $R $r $ρ $e1) (@toR $R $r $ρ $e2)
with @toR $R $r $ρ (AbsOpp $e) ↪ @— $R $r (@toR $R $r $ρ $e)
with @toR $R $r _ (AbsCst $k) ↪ @ofZ $R $r $k
with @toR $R $r $ρ (AbsExp CNone $n) ↪ @nth $R $r $ρ $n
with @toR $R $r $ρ (AbsExp (CLeft $k) $n)
  ↪ @* $R $r (@ofZ $R $r $k) (@nth $R $r $ρ $n)
with @toR $R $r $ρ (AbsExp (CRight $k) $n)
  ↪ @* $R $r (@nth $R $r $ρ $n) (@ofZ $R $r $k)
with @toR $R $r _ AbsZero ↪ @zero $R $r
with @toR $R $r _ AbsOne ↪ @one $R $r;

// Soundness of mul

opaque symbol cmul_toR [R : Set] [r : ORing R] (ρ : Env R) (k : Int.ℤ)
  (c : Coeff) (n : Int.ℤ) :
  π (ofZ (cmul k c) * nth ρ n = ofZ k * toR ρ (AbsExp c n)) ≔
begin
  assume R r ρ k;
  induction
  { assume n; reflexivity }
  { assume k' n;
    have e: π (ofZ (Int.* k k') * nth ρ n = ofZ k * (ofZ k' * nth ρ n))
    { rewrite ofZ_mul k k'; apply *_assoc (ofZ k) (ofZ k') (nth ρ n) };
    refine e }
  { assume k' n;
    have e: π (ofZ (Int.* k k') * nth ρ n = ofZ k * (nth ρ n * ofZ k'))
    { rewrite ofZ_mul k k'; rewrite *_assoc (ofZ k) (ofZ k') (nth ρ n);
      rewrite *_com (ofZ k') (nth ρ n); reflexivity };
    refine e }
end;

opaque symbol mul_sound [R : Set] [r : ORing R] (ρ : Env R) (e : AbsZ)
  (k : Int.ℤ) : π (evalP ρ (mul k e) = ofZ k * toR ρ e) ≔
begin
  assume R r ρ;
  induction
  // AbsAdd
  { assume e1 h1 e2 h2 k;
    have e: π (evalP ρ (addP (mul k e1) (mul k e2))
               = ofZ k * (toR ρ e1 + toR ρ e2))
    { rewrite addP_sound ρ (mul k e1) (mul k e2); rewrite h1 k; rewrite h2 k;
      symmetry; apply *_distr_l (ofZ k) (toR ρ e1) (toR ρ e2) };
    refine e }
  // AbsSub
  { assume e1 h1 e2 h2 k;
    have e: π (evalP ρ (addP (mul k e1) (mul (Int.— k) e2))
               = ofZ k * (toR ρ e1 - toR ρ e2))
    { rewrite addP_sound ρ (mul k e1) (mul (Int.— k) e2);
      rewrite h1 k; rewrite h2 (Int.— k); rewrite ofZ_opp k;
      rewrite -_def (toR ρ e1) (toR ρ e2);
      rewrite *_distr_l (ofZ k) (toR ρ e1) (— toR ρ e2);
      rewrite left neg_mul_l (ofZ k) (toR ρ e2);
      rewrite neg_mul_r (ofZ k) (toR ρ e2); reflexivity };
    refine e }
  // AbsOpp
  { assume e1 h1 k;
    have e: π (evalP ρ (mul (Int.— k) e1) = ofZ k * — toR ρ e1)
    { rewrite h1 (Int.— k); rewrite ofZ_opp k;
      rewrite left neg_mul_l (ofZ k) (toR ρ e1);
      apply neg_mul_r (ofZ k) (toR ρ e1) };
    refine e }
  // AbsExp
  { assume c n k;
    have e: π (evalP ρ (mono (cmul k c) n) = ofZ k * toR ρ (AbsExp c n))
    { rewrite mono_sound ρ (cmul k c) n; apply cmul_toR ρ k c n };
    refine e }
  // AbsCst
  { assume c k;
    have e: π (evalP ρ (cstNZ (Int.* k c)) = ofZ k * ofZ c)
    { rewrite cstNZ_sound ρ (Int.* k c); apply ofZ_mul k c };
    refine e }
  // AbsZero
  { assume k; symmetry; apply *_0_r (ofZ k) }
  // AbsOne
  { assume k;
    have e: π (evalP ρ (cstNZ k) = ofZ k * one)
    { rewrite *_1 (ofZ k); apply cstNZ_sound ρ k };
    refine e }
end;

opaque symbol norm_sound [R : Set] [r : ORing R] (ρ : Env R) (e : AbsZ) :
  π (evalP ρ (norm e) = toR ρ e) ≔
begin
  assume R r ρ e;
  have h: π (evalP ρ (mul 1 e) = ofZ 1 * toR ρ e) { apply mul_sound ρ e 1 };
  rewrite left *_one_l (toR ρ e); rewrite left @ofZ_1 R r; refine h
end;

opaque symbol lia_eq [R : Set] [r : ORing R] (ρ : Env R) (e1 e2 : AbsZ) :
  π (istrue (eqP (norm e1) (norm e2))) → π (toR ρ e1 = toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  rewrite left norm_sound ρ e1;
  rewrite left norm_sound ρ e2;
  apply eqP_sound ρ (norm e1) (norm e2) h
end;

// Sign tests on normal forms (computed in ℤ)

symbol pLe : Poly → 𝔹;
rule pLe pnil ↪ true
with pLe (pcst $k) ↪ isLe (Int.≐ $k 0)
with pLe (pcons _ _ _) ↪ false;

symbol pGe : Poly → 𝔹;
rule pGe pnil ↪ true
with pGe (pcst $k) ↪ isLe (Int.≐ 0 $k)
with pGe (pcons _ _ _) ↪ false;

opaque symbol pGe_sound [R : Set] [r : ORing R] (ρ : Env R) (e : Poly) :
  π (istrue (pGe e)) → π (evalP ρ e ≥ zero) ≔
begin
  assume R r ρ;
  induction
  { assume h; simplify; rewrite ≐_refl (@zero R r); refine ⊤ᵢ }
  { assume c h; refine ofZ_≤ c h }
  { assume x1 x2 x3 h1 h2; refine ⊥ₑ h2 }
end;

symbol pGt : Poly → 𝔹;
rule pGt pnil ↪ false
with pGt (pcst $k) ↪ isLt (Int.≐ 0 $k)
with pGt (pcons _ _ _) ↪ false;

opaque symbol pGt_sound [R : Set] [r : ORing R] (ρ : Env R) (e : Poly) :
  π (istrue (pGt e)) → π (evalP ρ e > zero) ≔
begin
  assume R r ρ;
  induction
  { assume h; refine ⊥ₑ h }
  { assume c h; refine ofZ_< c h }
  { assume x1 x2 x3 h1 h2; refine ⊥ₑ h2 }
end;

symbol pLt : Poly → 𝔹;
rule pLt pnil ↪ false
with pLt (pcst $k) ↪ isLt (Int.≐ $k 0)
with pLt (pcons _ _ _) ↪ false;

opaque symbol lia_le [R : Set] [r : ORing R] (ρ : Env R) (e1 e2 : AbsZ) :
  π (istrue (pGe (norm (AbsSub e2 e1)))) → π (toR ρ e1 ≤ toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  refine sub_≤ (toR ρ e1) (toR ρ e2) _;
  change (π (toR ρ (AbsSub e2 e1) ≥ zero));
  rewrite left norm_sound ρ (AbsSub e2 e1);
  refine pGe_sound ρ (norm (AbsSub e2 e1)) h
end;

opaque symbol lia_lt [R : Set] [r : ORing R] (ρ : Env R) (e1 e2 : AbsZ) :
  π (istrue (pGt (norm (AbsSub e2 e1)))) → π (toR ρ e1 < toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  refine sub_< (toR ρ e1) (toR ρ e2) _;
  change (π (toR ρ (AbsSub e2 e1) > zero));
  rewrite left norm_sound ρ (AbsSub e2 e1);
  refine pGt_sound ρ (norm (AbsSub e2 e1)) h
end;

opaque symbol lia_ge [R : Set] [r : ORing R] (ρ : Env R) (e1 e2 : AbsZ) :
  π (istrue (pGe (norm (AbsSub e1 e2)))) → π (toR ρ e1 ≥ toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  refine sub_≥ (toR ρ e1) (toR ρ e2) _;
  change (π (toR ρ (AbsSub e1 e2) ≥ zero));
  rewrite left norm_sound ρ (AbsSub e1 e2);
  refine pGe_sound ρ (norm (AbsSub e1 e2)) h
end;

opaque symbol lia_gt [R : Set] [r : ORing R] (ρ : Env R) (e1 e2 : AbsZ) :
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
   arguments R and r, and passes R to the environment (enil, econs) and R, r
   to the lemmas lia_goal_*. The coefficients and constants recognised by the
   tactic are the terms ofZ k, and, when the carrier is ℤ (as in
   tests.OK.ZasORing, where ofZ k reduces to k), the integer literals k of
   tests.OK.Z. zero and one are also recognised as constants (AbsZero,
   AbsOne), but not as coefficients. "zint_set" is not declared: the carrier is not fixed.
   ------------------------------------------------------------------------ */

symbol abst_lmul (k e : Int.ℤ) : AbsZ ≔ AbsExp (CLeft k) e;
symbol abst_rmul (e k : Int.ℤ) : AbsZ ≔ AbsExp (CRight k) e;
symbol abst_var (e : Int.ℤ) : AbsZ ≔ AbsExp CNone e;

builtin "zadd" ≔ +;
builtin "zsub" ≔ -;
builtin "zmul" ≔ *;
builtin "zopp" ≔ —;
builtin "ring_ofZ" ≔ ofZ;
builtin "ring_zero" ≔ zero;
builtin "ring_one" ≔ one;

builtin "abst_add" ≔ AbsAdd;
builtin "abst_sub" ≔ AbsSub;
builtin "abst_var" ≔ abst_var;
builtin "abst_lmul" ≔ abst_lmul;
builtin "abst_rmul" ≔ abst_rmul;
builtin "abst_opp" ≔ AbsOpp;
builtin "abst_cst" ≔ AbsCst;
builtin "abst_zero" ≔ AbsZero;
builtin "abst_one" ≔ AbsOne;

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
