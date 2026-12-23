// tests.OK.List must be opened before tests.OK.ORing: List opens
// tests.OK.Nat, whose +, *, -, ≤ and < (on ℕ) would otherwise hide those of
// ORing.
require open tests.OK.List;
require open tests.OK.Bool tests.OK.FOL
             tests.OK.Eq tests.OK.Comp tests.OK.ORing;
require tests.OK.Z as Z;

/* Simplification of polynomial expressions in an ordered commutative ring
   (tests.OK.ORing), by reflection.

   Variables are numbered by natural numbers (ℕ of tests.OK.Nat, the type of
   the indices of nth in tests.OK.List). A monomial is a sorted
   list of variable indices (with repetitions: x_0 * x_0 * x_2 is
   (0 ⸬ 0 ⸬ 2 ⸬ □), the empty monomial □ standing for
   the unit. Normal forms are sparse lists of terms `pcons k m p` (integer
   coefficient k, monomial m), ended by `pnil`, with the invariant

     (I1) every coefficient k is non-zero,
     (I2) the monomials are strictly increasing for the lexicographic order
          cmpM, and each monomial is sorted.

   All the functions building normal forms (consNZ, mono, addP, mulMono,
   mulMP, mulP) preserve this invariant, so that polynomials equal in every
   commutative ring have syntactically equal normal forms: comparing them
   (eqP) is a structural test. The invariant is only needed for this
   completeness; the soundness lemmas below do not use it.

   The tactic thus uses the associativity, commutativity and unit of + and *,
   the distributivity of * over +, and the opposite.

   The coefficients and the indices are integers of tests.OK.Z (imported as
   Int and not opened, so that its notations do not clash with those of
   ORing): normal forms and expressions do not depend on the ring, and the
   normalisation and the tests on normal forms compute in ℤ, whatever the
   ring. Only the evaluation depends on the ring, the coefficient k being
   interpreted as ofZ k (k times the unit). The arithmetic lemmas used below
   are in tests.OK.ORing.

   The file is organised as follows:
     1. boolean equality on ℤ
     2. the abstract model: monomials, normal forms, operations, evaluation,
        soundness
     3. the syntax of expressions, normalisation and its soundness
     4. the builtins of the tactic oring

   Examples, on the instance of ℤ (tests.OK.ZasORing), are in
   tests.OK.oring_test.                                                    */

/* ------------------------------------------------------------------------
   1. Boolean equality on ℤ, comparison on ℕ
   ------------------------------------------------------------------------ */

opaque symbol isEq_Eq c : π (istrue (isEq c) ⇒ c = Eq) ≔
begin
  induction
  { assume h; reflexivity }
  { assume h; apply ⊥ₑ h }
  { assume h; apply ⊥ₑ h }
end;

symbol eqZ (a b : Z.ℤ) ≔ isEq (Z.≐ a b);

opaque symbol eqZ_sound a b : π (istrue (eqZ a b)) → π (a = b) ≔
begin
  assume a b h; apply Z.≐_decides a b; apply isEq_Eq (Z.≐ a b) h
end;

/* ------------------------------------------------------------------------
   2. The abstract model
   ------------------------------------------------------------------------ */

// Monomials (of type 𝕃 nat): (i ⸬ m) is x_i * m, □ is the unit

// Lexicographic comparison of monomials
symbol cmpM : 𝕃 nat → 𝕃 nat → Comp;
symbol cmpMC : Comp → 𝕃 nat → 𝕃 nat → Comp;
rule cmpM □ □ ↪ Eq
with cmpM □ (_ ⸬ _) ↪ Lt
with cmpM (_ ⸬ _) □ ↪ Gt
with cmpM ($i ⸬ $m) ($j ⸬ $n) ↪ cmpMC (compare $i $j) $m $n
with cmpMC Eq $m $n ↪ cmpM $m $n
with cmpMC Lt _ _ ↪ Lt
with cmpMC Gt _ _ ↪ Gt;

opaque symbol cmpM_Eq (m n : 𝕃 nat) : π (cmpM m n = Eq) → π (m = n) ≔
begin
  induction
  // mnil
  { induction
    { assume h; reflexivity }
    { assume j n ihn h; apply ⊥ₑ (Lt≠Eq h) } }
  // i ⸬ m
  { assume i m ih;
    induction
    { assume h; apply ⊥ₑ (Gt≠Eq h) }
    { assume j n ihn;
      refine ind_Comp
        (λ c, (compare i j) = c ⇒ cmpMC c m n = Eq ⇒ i ⸬ m = j ⸬ n)
        _ _ _ (compare i j) (eq_refl (compare i j))
      { assume e h; rewrite compare_Eq i j e; rewrite ih n h; reflexivity }
      { assume e h; apply ⊥ₑ (Lt≠Eq h) }
      { assume e h; apply ⊥ₑ (Gt≠Eq h) } } }
end;

// Product of monomials: merge of two sorted lists
symbol mulMono : 𝕃 nat → 𝕃 nat → 𝕃 nat;
symbol mulMC : Comp → ℕ → 𝕃 nat → ℕ → 𝕃 nat → 𝕃 nat;
rule mulMono □ $n ↪ $n
with mulMono ($i ⸬ $m) □ ↪ $i ⸬ $m
with mulMono ($i ⸬ $m) ($j ⸬ $n) ↪ mulMC (compare $i $j) $i $m $j $n
with mulMC Eq $i $m $j $n ↪ $i ⸬ (mulMono $m ($j ⸬ $n))
with mulMC Lt $i $m $j $n ↪ $i ⸬ (mulMono $m ($j ⸬ $n))
with mulMC Gt $i $m $j $n ↪ $j ⸬ (mulMono ($i ⸬ $m) $n);

// Evaluation of a monomial: the variable x_i is the i-th element of the
// environment ρ (zero if ρ is too short)
symbol evalM [R : Set] [r : ORing R] : 𝕃 R → 𝕃 nat → τ R;
rule @evalM $R $r _ □ ↪ @one $R $r
with @evalM $R $r $ρ ($i ⸬ $m)
  ↪ @* $R $r (@nth $R (@zero $R $r) $ρ $i) (@evalM $R $r $ρ $m);

opaque symbol mulMono_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (m n : 𝕃 nat) :
  π (evalM ρ (mulMono m n) = evalM ρ m * evalM ρ n) ≔
begin
  assume R r ρ;
  induction
  // □
  { assume n; symmetry; apply *_one_l (evalM ρ n) }
  // i ⸬ m
  { assume i m ih;
    induction
    // □
    { symmetry; apply *_1 (nth zero ρ i * evalM ρ m) }
    // j ⸬ n
    { assume j n ihn;
      refine ind_Comp
        (λ c, (compare i j) = c ⇒ evalM ρ (mulMC c i m j n)
                 = (nth zero ρ i * evalM ρ m) * (nth zero ρ j * evalM ρ n))
        _ _ _ (compare i j) (eq_refl (compare i j))
      // Eq
      { assume h;
        have e: π (nth zero ρ i * evalM ρ (mulMono m (j ⸬ n))
                   = (nth zero ρ i * evalM ρ m) * (nth zero ρ j * evalM ρ n))
        { rewrite ih (j ⸬ n); symmetry;
          apply *_assoc (nth zero ρ i) (evalM ρ m) (nth zero ρ j * evalM ρ n) };
        refine e }
      // Lt
      { assume h;
        have e: π (nth zero ρ i * evalM ρ (mulMono m (j ⸬ n))
                   = (nth zero ρ i * evalM ρ m) * (nth zero ρ j * evalM ρ n))
        { rewrite ih (j ⸬ n); symmetry;
          apply *_assoc (nth zero ρ i) (evalM ρ m) (nth zero ρ j * evalM ρ n) };
        refine e }
      // Gt
      { assume h;
        have e: π (nth zero ρ j * evalM ρ (mulMono (i ⸬ m) n)
                   = (nth zero ρ i * evalM ρ m) * (nth zero ρ j * evalM ρ n))
        { rewrite ihn;
          apply *_left_comm (nth zero ρ j) (nth zero ρ i * evalM ρ m) (evalM ρ n) };
        refine e } } }
end;

// Normal forms: pcons k m p is k * m + p
inductive Poly : TYPE ≔
| pnil : Poly
| pcons : Z.ℤ → 𝕃 nat → Poly → Poly;

symbol poly : Set;
rule τ poly ↪ Poly;

// consNZ k m p: pcons k m p, unless k = 0 (keeps I1)
symbol consNZ : Z.ℤ → 𝕃 nat → Poly → Poly;
rule consNZ Z.Z0 _ $p ↪ $p
with consNZ (Z.Zpos $k) $m $p ↪ pcons (Z.Zpos $k) $m $p
with consNZ (Z.Zneg $k) $m $p ↪ pcons (Z.Zneg $k) $m $p;

// mono k m: the term k * m
symbol mono (k : Z.ℤ) (m : 𝕃 nat) : Poly ≔ consNZ k m pnil;

// addP: merge of two sorted lists, adding the coefficients of equal
// monomials, dropping the null ones (keeps I1 and I2)
symbol addP : Poly → Poly → Poly;
symbol addM : Comp → Z.ℤ → 𝕃 nat → Poly → Z.ℤ → 𝕃 nat → Poly → Poly;
rule addP pnil $q ↪ $q
with addP (pcons $a $m $p) pnil ↪ pcons $a $m $p
with addP (pcons $a $m $p) (pcons $b $n $q) ↪ addM (cmpM $m $n) $a $m $p $b $n $q
with addM Eq $a $m $p $b _ $q ↪ consNZ (Z.+ $a $b) $m (addP $p $q)
with addM Lt $a $m $p $b $n $q ↪ pcons $a $m (addP $p (pcons $b $n $q))
with addM Gt $a $m $p $b $n $q ↪ pcons $b $n (addP (pcons $a $m $p) $q);

// mulMP k m p: product of p by the term k * m (the products of the terms of
// p by m are added one by one, so that the result is sorted)
symbol mulMP : Z.ℤ → 𝕃 nat → Poly → Poly;
rule mulMP _ _ pnil ↪ pnil
with mulMP $k $m (pcons $k' $m' $q)
  ↪ addP (mono (Z.* $k $k') (mulMono $m $m')) (mulMP $k $m $q);

// Product of normal forms
symbol mulP : Poly → Poly → Poly;
rule mulP pnil _ ↪ pnil
with mulP (pcons $k $m $p) $q ↪ addP (mulMP $k $m $q) (mulP $p $q);

// Structural (boolean) equality of normal forms
symbol eqP : Poly → Poly → 𝔹;
rule eqP pnil pnil ↪ true
with eqP pnil (pcons _ _ _) ↪ false
with eqP (pcons _ _ _) pnil ↪ false
with eqP (pcons $a $m $p) (pcons $b $n $q)
  ↪ eqZ $a $b and (isEq (cmpM $m $n) and eqP $p $q);

// Evaluation in a ring
symbol evalP [R : Set] [r : ORing R] : 𝕃 R → Poly → τ R;
rule @evalP $R $r _ pnil ↪ @zero $R $r
with @evalP $R $r $ρ (pcons $k $m $p)
  ↪ @+ $R $r (@* $R $r (@ofZ $R $r $k) (@evalM $R $r $ρ $m)) (@evalP $R $r $ρ $p);

// Soundness of the operations of the model

opaque symbol consNZ_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (k : Z.ℤ)
  (m : 𝕃 nat) (p : Poly) :
  π (evalP ρ (consNZ k m p) = ofZ k * evalM ρ m + evalP ρ p) ≔
begin
  assume R r ρ;
  induction
  { assume m p; rewrite @ofZ_0 R r; rewrite *_0_l (evalM ρ m); symmetry;
    apply 0_+ (evalP ρ p) }
  { assume k m p; reflexivity }
  { assume k m p; reflexivity }
end;

opaque symbol mono_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (k : Z.ℤ)
  (m : 𝕃 nat) : π (evalP ρ (mono k m) = ofZ k * evalM ρ m) ≔
begin
  assume R r ρ k m;
  have e: π (evalP ρ (consNZ k m pnil) = ofZ k * evalM ρ m)
  { rewrite consNZ_sound ρ k m pnil; apply +_0 (ofZ k * evalM ρ m) };
  refine e
end;

opaque symbol addP_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (p q : Poly) :
  π (evalP ρ (addP p q) = evalP ρ p + evalP ρ q) ≔
begin
  assume R r ρ;
  induction
  // pnil
  { assume q; symmetry; apply 0_+ (evalP ρ q) }
  // pcons a m p
  { assume a m p ih;
    induction
    // pnil
    { symmetry; apply +_0 (ofZ a * evalM ρ m + evalP ρ p) }
    // pcons b n q
    { assume b n q ihq;
      refine ind_Comp
        (λ c, (cmpM m n) = c ⇒ evalP ρ (addM c a m p b n q)
                 = (ofZ a * evalM ρ m + evalP ρ p) + (ofZ b * evalM ρ n + evalP ρ q))
        _ _ _ (cmpM m n) (eq_refl (cmpM m n))
      // Eq: same monomial
      { assume h; rewrite left cmpM_Eq m n h;
        have e: π (evalP ρ (consNZ (Z.+ a b) m (addP p q))
                   = (ofZ a * evalM ρ m + evalP ρ p) + (ofZ b * evalM ρ m + evalP ρ q))
        { rewrite consNZ_sound ρ (Z.+ a b) m (addP p q); rewrite ih q;
          rewrite ofZ_add a b; rewrite *_distr_r (ofZ a) (ofZ b) (evalM ρ m);
          apply add4 (ofZ a * evalM ρ m) (ofZ b * evalM ρ m) (evalP ρ p) (evalP ρ q) };
        refine e }
      // Lt
      { assume h;
        have e: π (ofZ a * evalM ρ m + evalP ρ (addP p (pcons b n q))
                   = (ofZ a * evalM ρ m + evalP ρ p) + (ofZ b * evalM ρ n + evalP ρ q))
        { rewrite ih (pcons b n q);
          symmetry;
          apply +_assoc (ofZ a * evalM ρ m) (evalP ρ p) (ofZ b * evalM ρ n + evalP ρ q) };
        refine e }
      // Gt
      { assume h;
        have e: π (ofZ b * evalM ρ n + evalP ρ (addP (pcons a m p) q)
                   = (ofZ a * evalM ρ m + evalP ρ p) + (ofZ b * evalM ρ n + evalP ρ q))
        { rewrite ihq;
          apply +_left_comm (ofZ b * evalM ρ n) (ofZ a * evalM ρ m + evalP ρ p) (evalP ρ q) };
        refine e } } }
end;

opaque symbol mulMP_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (p : Poly)
  (k : Z.ℤ) (m : 𝕃 nat) :
  π (evalP ρ (mulMP k m p) = (ofZ k * evalM ρ m) * evalP ρ p) ≔
begin
  assume R r ρ;
  induction
  // pnil
  { assume k m; symmetry; apply *_0_r (ofZ k * evalM ρ m) }
  // pcons k' m' q
  { assume k' m' q ih k m;
    have e: π (evalP ρ (addP (mono (Z.* k k') (mulMono m m')) (mulMP k m q))
               = (ofZ k * evalM ρ m) * (ofZ k' * evalM ρ m' + evalP ρ q))
    { rewrite addP_sound ρ (mono (Z.* k k') (mulMono m m')) (mulMP k m q);
      rewrite mono_sound ρ (Z.* k k') (mulMono m m');
      rewrite ih k m;
      rewrite ofZ_mul k k'; rewrite mulMono_sound ρ m m';
      rewrite *_distr_l (ofZ k * evalM ρ m) (ofZ k' * evalM ρ m') (evalP ρ q);
      rewrite mul4 (ofZ k) (evalM ρ m) (ofZ k') (evalM ρ m'); reflexivity };
    refine e }
end;

opaque symbol mulP_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (p q : Poly) :
  π (evalP ρ (mulP p q) = evalP ρ p * evalP ρ q) ≔
begin
  assume R r ρ;
  induction
  // pnil
  { assume q; symmetry; apply *_0_l (evalP ρ q) }
  // pcons k m p
  { assume k m p ih q;
    have e: π (evalP ρ (addP (mulMP k m q) (mulP p q))
               = (ofZ k * evalM ρ m + evalP ρ p) * evalP ρ q)
    { rewrite addP_sound ρ (mulMP k m q) (mulP p q);
      rewrite mulMP_sound ρ q k m; rewrite ih q; symmetry;
      apply *_distr_r (ofZ k * evalM ρ m) (evalP ρ p) (evalP ρ q) };
    refine e }
end;

opaque symbol eqP_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (p q : Poly) :
  π (istrue (eqP p q)) → π (evalP ρ p = evalP ρ q) ≔
begin
  assume R r ρ;
  induction
  // pnil
  { induction
    { assume h; reflexivity }
    { assume b n q ihq h; apply ⊥ₑ h } }
  // pcons a m p
  { assume a m p ih;
    induction
    { assume h; apply ⊥ₑ h }
    { assume b n q ihq h;
      have hab: π (istrue (eqZ a b))
      { apply @andₑ₁ (eqZ a b) (isEq (cmpM m n) and eqP p q) h };
      have hr: π (istrue (isEq (cmpM m n) and eqP p q))
      { apply @andₑ₂ (eqZ a b) (isEq (cmpM m n) and eqP p q) h };
      have hmn: π (m = n)
      { apply cmpM_Eq m n;
        apply isEq_Eq (cmpM m n) (@andₑ₁ (isEq (cmpM m n)) (eqP p q) hr) };
      have e: π (ofZ a * evalM ρ m + evalP ρ p = ofZ b * evalM ρ n + evalP ρ q)
      { rewrite eqZ_sound a b hab;
        rewrite hmn;
        rewrite ih q (@andₑ₂ (isEq (cmpM m n)) (eqP p q) hr);
        reflexivity };
      refine e } }
end;

/* ------------------------------------------------------------------------
   3. Expressions, normalisation and its soundness
   ------------------------------------------------------------------------ */

inductive AbsZ : TYPE ≔
| AbsAdd: AbsZ → AbsZ → AbsZ
| AbsSub: AbsZ → AbsZ → AbsZ
| AbsOpp: AbsZ → AbsZ
| AbsMul: AbsZ → AbsZ → AbsZ
| AbsVar: ℕ → AbsZ     // abstracted expression (variable)
| AbsCst: Z.ℤ → AbsZ   // constant ofZ k
| AbsZero: AbsZ          // zero of the ring
| AbsOne: AbsZ;          // unit of the ring

symbol absZ : Set;
rule τ absZ ↪ AbsZ;

// mul k e: normal form of k * e
symbol mul : Z.ℤ → AbsZ → Poly;
rule mul $k (AbsAdd $e1 $e2) ↪ addP (mul $k $e1) (mul $k $e2)
with mul $k (AbsSub $e1 $e2) ↪ addP (mul $k $e1) (mul (Z.— $k) $e2)
with mul $k (AbsOpp $e) ↪ mul (Z.— $k) $e
with mul $k (AbsMul $e1 $e2) ↪ mulP (mul $k $e1) (mul 1 $e2)
with mul $k (AbsVar $n) ↪ mono $k ($n ⸬ □)
with mul $k (AbsCst $k') ↪ mono (Z.* $k $k') □
with mul _ AbsZero ↪ pnil
with mul $k AbsOne ↪ mono $k □;

symbol norm (e : AbsZ) : Poly ≔ mul 1 e;

// Interpretation of expressions in a ring, in an environment ρ
symbol toR [R : Set] [r : ORing R] : 𝕃 R → AbsZ → τ R;
rule @toR $R $r $ρ (AbsAdd $e1 $e2)
  ↪ @+ $R $r (@toR $R $r $ρ $e1) (@toR $R $r $ρ $e2)
with @toR $R $r $ρ (AbsSub $e1 $e2)
  ↪ @- $R $r (@toR $R $r $ρ $e1) (@toR $R $r $ρ $e2)
with @toR $R $r $ρ (AbsOpp $e) ↪ @— $R $r (@toR $R $r $ρ $e)
with @toR $R $r $ρ (AbsMul $e1 $e2)
  ↪ @* $R $r (@toR $R $r $ρ $e1) (@toR $R $r $ρ $e2)
with @toR $R $r $ρ (AbsVar $n) ↪ @nth $R (@zero $R $r) $ρ $n
with @toR $R $r _ (AbsCst $k) ↪ @ofZ $R $r $k
with @toR $R $r _ AbsZero ↪ @zero $R $r
with @toR $R $r _ AbsOne ↪ @one $R $r;

// Soundness of mul

opaque symbol mul_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (e : AbsZ)
  (k : Z.ℤ) : π (evalP ρ (mul k e) = ofZ k * toR ρ e) ≔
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
    have e: π (evalP ρ (addP (mul k e1) (mul (Z.— k) e2))
               = ofZ k * (toR ρ e1 - toR ρ e2))
    { rewrite addP_sound ρ (mul k e1) (mul (Z.— k) e2);
      rewrite h1 k; rewrite h2 (Z.— k); rewrite ofZ_opp k;
      rewrite -_def (toR ρ e1) (toR ρ e2);
      rewrite *_distr_l (ofZ k) (toR ρ e1) (— toR ρ e2);
      rewrite left neg_mul_l (ofZ k) (toR ρ e2);
      rewrite neg_mul_r (ofZ k) (toR ρ e2); reflexivity };
    refine e }
  // AbsOpp
  { assume e1 h1 k;
    have e: π (evalP ρ (mul (Z.— k) e1) = ofZ k * — toR ρ e1)
    { rewrite h1 (Z.— k); rewrite ofZ_opp k;
      rewrite left neg_mul_l (ofZ k) (toR ρ e1);
      apply neg_mul_r (ofZ k) (toR ρ e1) };
    refine e }
  // AbsMul
  { assume e1 h1 e2 h2 k;
    have e: π (evalP ρ (mulP (mul k e1) (mul 1 e2))
               = ofZ k * (toR ρ e1 * toR ρ e2))
    { rewrite mulP_sound ρ (mul k e1) (mul 1 e2); rewrite h1 k; rewrite h2 1;
      rewrite @ofZ_1 R r; rewrite *_one_l (toR ρ e2);
      apply *_assoc (ofZ k) (toR ρ e1) (toR ρ e2) };
    refine e }
  // AbsVar
  { assume n k;
    have e: π (evalP ρ (mono k (n ⸬ □)) = ofZ k * nth zero ρ n)
    { rewrite mono_sound ρ k (n ⸬ □);
      change (π (ofZ k * (nth zero ρ n * one) = ofZ k * nth zero ρ n));
      rewrite *_1 (nth zero ρ n); reflexivity };
    refine e }
  // AbsCst
  { assume c k;
    have e: π (evalP ρ (mono (Z.* k c) □) = ofZ k * ofZ c)
    { rewrite mono_sound ρ (Z.* k c) □;
      change (π (ofZ (Z.* k c) * one = ofZ k * ofZ c));
      rewrite *_1 (ofZ (Z.* k c)); apply ofZ_mul k c };
    refine e }
  // AbsZero
  { assume k; symmetry; apply *_0_r (ofZ k) }
  // AbsOne
  { assume k;
    have e: π (evalP ρ (mono k □) = ofZ k * one)
    { rewrite mono_sound ρ k □; reflexivity };
    refine e }
end;

opaque symbol norm_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (e : AbsZ) :
  π (evalP ρ (norm e) = toR ρ e) ≔
begin
  assume R r ρ e;
  have h: π (evalP ρ (mul 1 e) = ofZ 1 * toR ρ e) { apply mul_sound ρ e 1 };
  rewrite left *_one_l (toR ρ e); rewrite left @ofZ_1 R r; refine h
end;

opaque symbol lia_eq [R : Set] [r : ORing R] (ρ : 𝕃 R) (e1 e2 : AbsZ) :
  π (istrue (eqP (norm e1) (norm e2))) → π (toR ρ e1 = toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  rewrite left norm_sound ρ e1;
  rewrite left norm_sound ρ e2;
  apply eqP_sound ρ (norm e1) (norm e2) h
end;

// Sign tests on normal forms (computed in ℤ): only the constant normal
// forms (pnil or a single term on the unit □) are tested

symbol pGe : Poly → 𝔹;
symbol pGeM : Z.ℤ → 𝕃 nat → Poly → 𝔹;
rule pGe pnil ↪ true
with pGe (pcons $k $m $p) ↪ pGeM $k $m $p
with pGeM $k □ pnil ↪ isLe (Z.≐ 0 $k)
with pGeM _ □ (pcons _ _ _) ↪ false
with pGeM _ (_ ⸬ _) _ ↪ false;

opaque symbol pGeM_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (m : 𝕃 nat)
  (p : Poly) (k : Z.ℤ) :
  π (istrue (pGeM k m p)) → π (evalP ρ (pcons k m p) ≥ zero) ≔
begin
  assume R r ρ;
  induction
  // □
  { induction
    { assume k h;
      have e: π (ofZ k * one + zero ≥ zero)
      { rewrite +_0 (ofZ k * one); rewrite *_1 (ofZ k); refine ofZ_≤ k h };
      refine e }
    { assume k' m' q ihq k h; refine ⊥ₑ h } }
  // i ⸬ m
  { assume i m ih p k h; refine ⊥ₑ h }
end;

opaque symbol pGe_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (e : Poly) :
  π (istrue (pGe e)) → π (evalP ρ e ≥ zero) ≔
begin
  assume R r ρ;
  induction
  { assume h; refine ≤_refl (@zero R r) }
  { assume k m p ih h; refine pGeM_sound ρ m p k h }
end;

symbol pGt : Poly → 𝔹;
symbol pGtM : Z.ℤ → 𝕃 nat → Poly → 𝔹;
rule pGt pnil ↪ false
with pGt (pcons $k $m $p) ↪ pGtM $k $m $p
with pGtM $k □ pnil ↪ isLt (Z.≐ 0 $k)
with pGtM _ □ (pcons _ _ _) ↪ false
with pGtM _ (_ ⸬ _) _ ↪ false;

opaque symbol pGtM_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (m : 𝕃 nat)
  (p : Poly) (k : Z.ℤ) :
  π (istrue (pGtM k m p)) → π (evalP ρ (pcons k m p) > zero) ≔
begin
  assume R r ρ;
  induction
  // □
  { induction
    { assume k h;
      have e: π (ofZ k * one + zero > zero)
      { rewrite +_0 (ofZ k * one); rewrite *_1 (ofZ k); refine ofZ_< k h };
      refine e }
    { assume k' m' q ihq k h; refine ⊥ₑ h } }
  // i ⸬ m
  { assume i m ih p k h; refine ⊥ₑ h }
end;

opaque symbol pGt_sound [R : Set] [r : ORing R] (ρ : 𝕃 R) (e : Poly) :
  π (istrue (pGt e)) → π (evalP ρ e > zero) ≔
begin
  assume R r ρ;
  induction
  { assume h; refine ⊥ₑ h }
  { assume k m p ih h; refine pGtM_sound ρ m p k h }
end;

opaque symbol lia_le [R : Set] [r : ORing R] (ρ : 𝕃 R) (e1 e2 : AbsZ) :
  π (istrue (pGe (norm (AbsSub e2 e1)))) → π (toR ρ e1 ≤ toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  refine sub_≤ (toR ρ e1) (toR ρ e2) _;
  change (π (toR ρ (AbsSub e2 e1) ≥ zero));
  rewrite left norm_sound ρ (AbsSub e2 e1);
  refine pGe_sound ρ (norm (AbsSub e2 e1)) h
end;

opaque symbol lia_lt [R : Set] [r : ORing R] (ρ : 𝕃 R) (e1 e2 : AbsZ) :
  π (istrue (pGt (norm (AbsSub e2 e1)))) → π (toR ρ e1 < toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  refine sub_< (toR ρ e1) (toR ρ e2) _;
  change (π (toR ρ (AbsSub e2 e1) > zero));
  rewrite left norm_sound ρ (AbsSub e2 e1);
  refine pGt_sound ρ (norm (AbsSub e2 e1)) h
end;

opaque symbol lia_ge [R : Set] [r : ORing R] (ρ : 𝕃 R) (e1 e2 : AbsZ) :
  π (istrue (pGe (norm (AbsSub e1 e2)))) → π (toR ρ e1 ≥ toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  refine sub_≥ (toR ρ e1) (toR ρ e2) _;
  change (π (toR ρ (AbsSub e1 e2) ≥ zero));
  rewrite left norm_sound ρ (AbsSub e1 e2);
  refine pGe_sound ρ (norm (AbsSub e1 e2)) h
end;

opaque symbol lia_gt [R : Set] [r : ORing R] (ρ : 𝕃 R) (e1 e2 : AbsZ) :
  π (istrue (pGt (norm (AbsSub e1 e2)))) → π (toR ρ e1 > toR ρ e2) ≔
begin
  assume R r ρ e1 e2 h;
  refine sub_> (toR ρ e1) (toR ρ e2) _;
  change (π (toR ρ (AbsSub e1 e2) > zero));
  rewrite left norm_sound ρ (AbsSub e1 e2);
  refine pGt_sound ρ (norm (AbsSub e1 e2)) h
end;


/* ------------------------------------------------------------------------
   4. Builtins for the tactic oring

   The tactic recognises the generic operators applied to their implicit
   arguments R and r, and passes R to the environment and R, r
   to the lemmas lia_goal_*. The constants recognised by the tactic are the
   terms ofZ k, and, when the carrier is ℤ (as in tests.OK.ZasORing, where
   ofZ k reduces to k), the integer literals k of tests.OK.Z. zero and one
   are also recognised as constants (AbsZero, AbsOne). "zint_set" is not
   declared: the carrier is not fixed.
   ------------------------------------------------------------------------ */

builtin "zadd" ≔ +;
builtin "zsub" ≔ -;
builtin "zmul" ≔ *;
builtin "zopp" ≔ —;
builtin "ring_ofZ" ≔ ofZ;
builtin "ring_zero" ≔ zero;
builtin "ring_one" ≔ one;

builtin "abst_add" ≔ AbsAdd;
builtin "abst_sub" ≔ AbsSub;
builtin "abst_mul" ≔ AbsMul;
builtin "abst_var" ≔ AbsVar;
builtin "abst_var_zero" ≔ _0;   // indices of the variables (ℕ)
builtin "abst_var_succ" ≔ +1;
builtin "abst_opp" ≔ AbsOpp;
builtin "abst_cst" ≔ AbsCst;
builtin "abst_zero" ≔ AbsZero;
builtin "abst_one" ≔ AbsOne;

builtin "list_empty" ≔ □;
builtin "list_cons" ≔ ⸬;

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
