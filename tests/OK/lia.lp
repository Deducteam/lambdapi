require open tests.OK.Prop tests.OK.Set tests.OK.FOL tests.OK.Eq tests.OK.Bool
  tests.OK.Comp tests.OK.Z;

/* Simplification of linear integer expressions by reflection.

   Variables are numbered by (non-negative) integers.
   Normal forms are sparse lists of monomials `pcons k i p` (coefficient k,
   index i of the variable), ended by `pnil` or by a constant `pcst k`,
   with the invariant

     (I1) every coefficient k, and the constant k of pcst k, is non-zero,
     (I2) the indices are strictly increasing.

   All the functions building normal forms (cstNZ, consNZ, mono, addP)
   preserve this invariant, so that equal linear forms have syntactically
   equal normal forms: comparing them (eqP) is a structural test. The
   invariant is only needed for this completeness; the soundness lemmas below
   do not use it.

   The file is organised as follows:
     1. arithmetic lemmas on ℤ
     2. the abstract model: normal forms, operations, evaluation, soundness
     3. the syntax of expressions, normalisation and its soundness
     4. an example                                                         */

/* ------------------------------------------------------------------------
   1. Arithmetic lemmas
   ------------------------------------------------------------------------ */

opaque symbol *_one_l x : π (1 * x = x) ≔
begin
  assume x; rewrite *_com; apply *_neutral
end;

opaque symbol *_mone_l x : π ((— 1) * x = — x) ≔
begin
  assume x; rewrite left neg_mul_l; rewrite *_one_l; reflexivity
end;

opaque symbol +_left_comm a b c : π (a + (b + c) = b + (a + c)) ≔
begin
  assume a b c; rewrite left +_assoc a b c; rewrite +_com a b; apply +_assoc b a c
end;

opaque symbol add4 a b c d : π ((a + b) + (c + d) = (a + c) + (b + d)) ≔
begin
  assume a b c d;
  rewrite +_assoc a b (c + d); rewrite +_assoc a c (b + d);
  rewrite +_left_comm b c d; reflexivity
end;

opaque symbol isEq_Eq c : π (istrue (isEq c) ⇒ c = Eq) ≔
begin
  induction
  { assume h; reflexivity }
  { assume h; apply ⊥ₑ h }
  { assume h; apply ⊥ₑ h }
end;

// Boolean equality on ℤ
symbol eqZ (a b: ℤ) ≔ isEq (a ≐ b);

opaque symbol eqZ_sound a b : π (istrue (eqZ a b)) → π (a = b) ≔
begin
  assume a b h; apply ≐_decides a b; apply isEq_Eq (a ≐ b) h
end;

/* ------------------------------------------------------------------------
   2. The abstract model
   ------------------------------------------------------------------------ */

// Environments: the value of the variable i ≥ 0 is nth ρ i (0 if out of range)
inductive Env : TYPE ≔
| enil : Env
| econs : ℤ → Env → Env;

symbol nth : Env → ℤ → ℤ;
rule nth enil _ ↪ 0
with nth (econs $x $ρ) $i ↪ case_Comp ($i ≐ 0) $x 0 (nth $ρ ($i - 1));

// Normal forms: pcons k i p is k * x_i + p, pcst k is the constant k
inductive Poly : TYPE ≔
| pnil : Poly
| pcst : ℤ → Poly
| pcons : ℤ → ℤ → Poly → Poly;

symbol poly : Set;
rule τ poly ↪ Poly;

// cstNZ k: the constant k, pnil if k = 0 (keeps I1)
symbol cstNZ : ℤ → Poly;
rule cstNZ Z0 ↪ pnil
with cstNZ (Zpos $k) ↪ pcst (Zpos $k)
with cstNZ (Zneg $k) ↪ pcst (Zneg $k);

// consNZ k i p: pcons k i p, unless k = 0 (keeps I1)
symbol consNZ : ℤ → ℤ → Poly → Poly;
rule consNZ Z0 _ $p ↪ $p
with consNZ (Zpos $k) $i $p ↪ pcons (Zpos $k) $i $p
with consNZ (Zneg $k) $i $p ↪ pcons (Zneg $k) $i $p;

// mono k i: the monomial k * x_i
symbol mono (k: ℤ) (i: ℤ) : Poly ≔ consNZ k i pnil;

// addP: merge of two sorted lists, adding the coefficients of equal indices
// and the constants, dropping the null ones; the constant stays at the end
// (keeps I1 and I2)
symbol addP : Poly → Poly → Poly;
symbol addM : Comp → ℤ → ℤ → Poly → ℤ → ℤ → Poly → Poly;
rule addP pnil $q ↪ $q
with addP (pcst $a) pnil ↪ pcst $a
with addP (pcst $a) (pcst $b) ↪ cstNZ ($a + $b)
with addP (pcst $a) (pcons $b $j $q) ↪ pcons $b $j (addP (pcst $a) $q)
with addP (pcons $a $i $p) pnil ↪ pcons $a $i $p
with addP (pcons $a $i $p) (pcst $b) ↪ pcons $a $i (addP $p (pcst $b))
with addP (pcons $a $i $p) (pcons $b $j $q) ↪ addM ($i ≐ $j) $a $i $p $b $j $q
with addM Eq $a $i $p $b _ $q ↪ consNZ ($a + $b) $i (addP $p $q)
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

// Evaluation
symbol evalP : Env → Poly → ℤ;
rule evalP _ pnil ↪ 0
with evalP _ (pcst $k) ↪ $k
with evalP $ρ (pcons $k $i $p) ↪ $k * nth $ρ $i + evalP $ρ $p;

// Soundness of the operations of the model

opaque symbol cstNZ_sound ρ k : π (evalP ρ (cstNZ k) = k) ≔
begin
  assume ρ;
  induction
  { reflexivity }
  { assume k; reflexivity }
  { assume k; reflexivity }
end;

opaque symbol consNZ_sound ρ k i p :
  π (evalP ρ (consNZ k i p) = k * nth ρ i + evalP ρ p) ≔
begin
  assume ρ;
  induction
  { assume i p; reflexivity }
  { assume k i p; reflexivity }
  { assume k i p; reflexivity }
end;

opaque symbol mono_sound ρ k i : π (evalP ρ (mono k i) = k * nth ρ i) ≔
begin
  assume ρ k i;
  have e: π (evalP ρ (consNZ k i pnil) = k * nth ρ i)
  { rewrite consNZ_sound ρ k i pnil; apply +Z0 };
  refine e
end;

opaque symbol addP_sound ρ p q : π (evalP ρ (addP p q) = evalP ρ p + evalP ρ q) ≔
begin
  assume ρ;
  induction
  // pnil
  { assume q; reflexivity }
  // pcst a
  { assume a;
    induction
    // pnil
    { symmetry; apply +Z0 }
    // pcst b
    { assume b; apply cstNZ_sound ρ (a + b) }
    // pcons b j q
    { assume b j q ihq;
      have e: π (b * nth ρ j + evalP ρ (addP (pcst a) q) = a + (b * nth ρ j + evalP ρ q))
      { rewrite ihq; apply +_left_comm (b * nth ρ j) a (evalP ρ q) };
      refine e } }
  // pcons a i p
  { assume a i p ih;
    induction
    // pnil
    { symmetry; apply +Z0 }
    // pcst b
    { assume b;
      have e: π (a * nth ρ i + evalP ρ (addP p (pcst b)) = (a * nth ρ i + evalP ρ p) + b)
      { rewrite ih (pcst b); symmetry; apply +_assoc (a * nth ρ i) (evalP ρ p) b };
      refine e }
    // pcons b j q
    { assume b j q ihq;
      refine ind_Comp
        (λ c, (i ≐ j) = c ⇒ evalP ρ (addM c a i p b j q)
                             = (a * nth ρ i + evalP ρ p) + (b * nth ρ j + evalP ρ q))
        _ _ _ (i ≐ j) (eq_refl (i ≐ j))
      // Eq: same variable
      { assume h; rewrite left ≐_decides i j h;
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
          symmetry; apply +_assoc (a * nth ρ i) (evalP ρ p) (b * nth ρ j + evalP ρ q) };
        refine e }
      // Gt
      { assume h;
        have e: π (b * nth ρ j + evalP ρ (addP (pcons a i p) q)
                   = (a * nth ρ i + evalP ρ p) + (b * nth ρ j + evalP ρ q))
        { rewrite ihq;
          apply +_left_comm (b * nth ρ j) (a * nth ρ i + evalP ρ p) (evalP ρ q) };
        refine e } } }
end;

opaque symbol eqP_sound ρ p q : π (istrue (eqP p q)) → π (evalP ρ p = evalP ρ q) ≔
begin
  assume ρ;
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
    { assume b h; apply eqZ_sound a b h }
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
      have e: π (a * nth ρ i + evalP ρ p = b * nth ρ j + evalP ρ q)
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
| CLeft: ℤ → Coeff
| CRight: ℤ → Coeff;

inductive AbsZ : TYPE ≔
| AbsAdd: AbsZ → AbsZ → AbsZ
| AbsSub: AbsZ → AbsZ → AbsZ
| AbsOpp: AbsZ → AbsZ
| AbsExp: Coeff → ℤ → AbsZ  // abstracted expression
| AbsCst: ℤ → AbsZ;   // constant

symbol abst_lmul k e ≔ AbsExp (CLeft k) e;
symbol abst_rmul e k ≔ AbsExp (CRight k) e;
symbol abst_var e ≔ AbsExp CNone e;

builtin "zint_set" ≔ int;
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

symbol absZ: Set;
rule τ absZ ↪ AbsZ;

symbol cmul: ℤ → Coeff → ℤ;
rule cmul $k CNone ↪ $k
with cmul $k (CLeft $k') ↪ $k * $k'
with cmul $k (CRight $k') ↪ $k * $k';

sequential symbol mul: ℤ → AbsZ → Poly;
rule mul Z0 _ ↪ pnil
with mul $k (AbsAdd $e1 $e2) ↪ addP (mul $k $e1) (mul $k $e2)
with mul $k (AbsSub $e1 $e2) ↪ addP (mul $k $e1) (mul (— $k) $e2)
with mul $k (AbsOpp $e) ↪ mul (— $k) $e
with mul $k (AbsCst $k') ↪ cstNZ ($k * $k')
with mul $k (AbsExp $c $e) ↪ mono (cmul $k $c) $e;

symbol norm (e: AbsZ): Poly ≔ mul 1 e;

// Interpretation of expressions in an environment ρ
symbol toZ: Env → AbsZ → ℤ;
rule toZ $ρ (AbsAdd $e1 $e2) ↪ toZ $ρ $e1 + toZ $ρ $e2
with toZ $ρ (AbsSub $e1 $e2) ↪ toZ $ρ $e1 - toZ $ρ $e2
with toZ $ρ (AbsOpp $e) ↪ — (toZ $ρ $e)
with toZ _ (AbsCst $k) ↪ $k
with toZ $ρ (AbsExp CNone $n) ↪ nth $ρ $n
with toZ $ρ (AbsExp (CLeft $k) $n) ↪ $k * nth $ρ $n
with toZ $ρ (AbsExp (CRight $k) $n) ↪ nth $ρ $n * $k;


// Soundness of mul, one lemma per constructor (by case on k, since the first
// rule of mul only applies when k is Z0)

opaque symbol mul_add ρ k e1 e2 :
  π (evalP ρ (mul k (AbsAdd e1 e2)) = evalP ρ (mul k e1) + evalP ρ (mul k e2)) ≔
begin
  assume ρ;
  induction
  { assume e1 e2; reflexivity }
  { assume k e1 e2; apply addP_sound ρ (mul (Zpos k) e1) (mul (Zpos k) e2) }
  { assume k e1 e2; apply addP_sound ρ (mul (Zneg k) e1) (mul (Zneg k) e2) }
end;

opaque symbol mul_sub ρ k e1 e2 :
  π (evalP ρ (mul k (AbsSub e1 e2))
     = evalP ρ (mul k e1) + evalP ρ (mul (— k) e2)) ≔
begin
  assume ρ;
  induction
  { assume e1 e2; reflexivity }
  { assume k e1 e2; apply addP_sound ρ (mul (Zpos k) e1) (mul (Zneg k) e2) }
  { assume k e1 e2; apply addP_sound ρ (mul (Zneg k) e1) (mul (Zpos k) e2) }
end;

opaque symbol mul_opp ρ k e :
  π (evalP ρ (mul k (AbsOpp e)) = evalP ρ (mul (— k) e)) ≔
begin
  assume ρ;
  induction
  { assume e; reflexivity }
  { assume k e; reflexivity }
  { assume k e; reflexivity }
end;

opaque symbol mul_cst ρ k c : π (evalP ρ (mul k (AbsCst c)) = k * c) ≔
begin
  assume ρ;
  induction
  { assume c; reflexivity }
  { assume k c; apply cstNZ_sound ρ (Zpos k * c) }
  { assume k c; apply cstNZ_sound ρ (Zneg k * c) }
end;

opaque symbol cmul_Z0 c x : π (cmul 0 c * x = 0) ≔
begin
  induction
  { assume x; reflexivity }
  { assume k x; reflexivity }
  { assume k x; reflexivity }
end;

opaque symbol mul_exp ρ c n k :
  π (evalP ρ (mul k (AbsExp c n)) = cmul k c * nth ρ n) ≔
begin
  assume ρ c n;
  induction
  { symmetry; apply cmul_Z0 c (nth ρ n) }
  { assume k; apply mono_sound ρ (cmul (Zpos k) c) n }
  { assume k; apply mono_sound ρ (cmul (Zneg k) c) n }
end;

opaque symbol cmul_toZ ρ k c n :
  π (cmul k c * nth ρ n = k * toZ ρ (AbsExp c n)) ≔
begin
  assume ρ k;
  induction
  { assume n; reflexivity }
  { assume k' n; apply *_assoc k k' (nth ρ n) }
  { assume k' n;
    have e: π ((k * k') * nth ρ n = k * (nth ρ n * k'))
    { rewrite *_assoc; rewrite *_com k' (nth ρ n); reflexivity };
    refine e }
end;

opaque symbol mul_sound ρ e k : π (evalP ρ (mul k e) = k * toZ ρ e) ≔
begin
  assume ρ;
  induction
  // AbsAdd
  { assume e1 h1 e2 h2 k;
    have e: π (evalP ρ (mul k e1) + evalP ρ (mul k e2)
               = k * (toZ ρ e1 + toZ ρ e2))
    { rewrite h1 k; rewrite h2 k; symmetry; apply *_distr_l k (toZ ρ e1) (toZ ρ e2) };
    rewrite mul_add; refine e }
  // AbsSub
  { assume e1 h1 e2 h2 k;
    have e: π (evalP ρ (mul k e1) + evalP ρ (mul (— k) e2)
               = k * (toZ ρ e1 + — toZ ρ e2))
    { rewrite h1 k; rewrite h2 (— k); rewrite *_distr_l;
      rewrite left neg_mul_l; rewrite neg_mul_r; reflexivity };
    rewrite mul_sub; refine e }
  // AbsOpp
  { assume e1 h1 k;
    have e: π (evalP ρ (mul (— k) e1) = k * — toZ ρ e1)
    { rewrite h1 (— k); rewrite left neg_mul_l; apply neg_mul_r k (toZ ρ e1) };
    rewrite mul_opp; refine e }
  // AbsExp
  { assume c n k; rewrite mul_exp; apply cmul_toZ ρ k c n }
  // AbsCst
  { assume c k; apply mul_cst ρ k c }
end;

opaque symbol norm_sound ρ e : π (evalP ρ (norm e) = toZ ρ e) ≔
begin
  assume ρ e;
  have h: π (evalP ρ (mul 1 e) = 1 * toZ ρ e) { apply mul_sound ρ e 1 };
  rewrite left *_one_l (toZ ρ e); refine h
end;

opaque symbol lia_eq (ρ: Env) (e1 e2: AbsZ) :
  π (istrue (eqP (norm e1) (norm e2))) → π (toZ ρ e1 = toZ ρ e2) ≔
begin
  assume ρ e1 e2 h;
  rewrite left norm_sound ρ e1;
  rewrite left norm_sound ρ e2;
  apply eqP_sound ρ (norm e1) (norm e2) h
end;

symbol pLe: Poly → 𝔹;
rule pLe pnil ↪ true
with pLe (pcst $k) ↪ isLe ($k ≐ 0)
with pLe (pcons _ _ _) ↪ false;

symbol pGe: Poly → 𝔹;
rule pGe pnil ↪ true
with pGe (pcst $k) ↪ isGe ($k ≐ 0)
with pGe (pcons _ _ _) ↪ false;

opaque symbol pGe_sound ρ e: π (istrue (pGe e)) → π (evalP ρ e ≥ 0) ≔
begin
  assume ρ;
  induction {assume h; refine ⊤ᵢ}{assume c h; refine h;}
    {assume x1 x2 x3 h1 h2; refine ⊥ₑ h2;};
end;

symbol pGt: Poly → 𝔹;
rule pGt pnil ↪ false
with pGt (pcst $k) ↪ isGt ($k ≐ 0)
with pGt (pcons _ _ _) ↪ false;

opaque symbol pGt_sound ρ e: π (istrue (pGt e)) → π (evalP ρ e > 0) ≔
begin
  assume ρ;
  induction {assume h; refine ⊥ₑ h}{assume c h; refine h;}
    {assume x1 x2 x3 h1 h2; refine ⊥ₑ h2;};
end;

symbol pLt: Poly → 𝔹;
rule pLt pnil ↪ false
with pLt (pcst $k) ↪ isLt ($k ≐ 0)
with pLt (pcons _ _ _) ↪ false;

opaque symbol lia_le (ρ: Env) (e1 e2: AbsZ) :
  π (istrue (pGe (norm (AbsSub e2 e1)))) → π (toZ ρ e1 ≤ toZ ρ e2) ≔
begin
  assume ρ e1 e2 h;
  refine sub_≤ (toZ ρ e1) (toZ ρ e2) _;
  change (π (toZ ρ (AbsSub e2 e1) ≥ 0));
  rewrite left norm_sound ρ (AbsSub e2 e1);
  refine pGe_sound ρ (norm (AbsSub e2 e1)) h;
end;

opaque symbol lia_lt (ρ: Env) (e1 e2: AbsZ) :
  π (istrue (pGt (norm (AbsSub e2 e1)))) → π (toZ ρ e1 < toZ ρ e2) ≔
begin
  assume ρ e1 e2 h;
  refine sub_< (toZ ρ e1) (toZ ρ e2) _;
  change (π (toZ ρ (AbsSub e2 e1) > 0));
  rewrite left norm_sound ρ (AbsSub e2 e1);
  refine pGt_sound ρ (norm (AbsSub e2 e1)) h;
end;

opaque symbol lia_ge (ρ: Env) (e1 e2: AbsZ) :
  π (istrue (pGe (norm (AbsSub e1 e2)))) → π (toZ ρ e1 ≥ toZ ρ e2) ≔
begin
  assume ρ e1 e2 h;
  refine sub_≥ (toZ ρ e1) (toZ ρ e2) _;
  change (π (toZ ρ (AbsSub e1 e2) ≥ 0));
  rewrite left norm_sound ρ (AbsSub e1 e2);
  refine pGe_sound ρ (norm (AbsSub e1 e2)) h;
end;

opaque symbol lia_gt (ρ: Env) (e1 e2: AbsZ) :
  π (istrue (pGt (norm (AbsSub e1 e2)))) → π (toZ ρ e1 > toZ ρ e2) ≔
begin
  assume ρ e1 e2 h;
  refine sub_> (toZ ρ e1) (toZ ρ e2) _;
  change (π (toZ ρ (AbsSub e1 e2) > 0));
  rewrite left norm_sound ρ (AbsSub e1 e2);
  refine pGt_sound ρ (norm (AbsSub e1 e2)) h;
end;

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

/* ------------------------------------------------------------------------
   4. Example
   ------------------------------------------------------------------------ */

symbol thm x y: π (((2 * x + 3 * y) - y) - x - 2 * y - 1 * x ≤ 1) ≔
begin
  assume x y;
  refine lia_le
         (econs x (econs y enil))
         (AbsSub (AbsSub (AbsSub (AbsSub (AbsAdd (AbsExp (CLeft 2) 0) (AbsExp (CLeft 3) 1))
                                                 (AbsExp CNone 1))
                                         (AbsExp CNone 0))
                                 (AbsExp (CLeft 2) 1))
                         (AbsExp (CLeft 1) 0))
         (AbsCst 1)
         ⊤ᵢ
end;
