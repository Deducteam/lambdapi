require open tests.OK.FOL tests.OK.Eq;

require tests.OK.Pos as Pos;
require tests.OK.Z as Z;

constant symbol real : Set;

symbol ℝ ≔ τ real;

symbol ≤ : ℝ → ℝ → Prop;
notation ≤ infix 10;

// The other comparisons, from ≤ (total: see le_total).
symbol ≥ (x y : ℝ) : Prop ≔ y ≤ x;
notation ≥ infix 10;

symbol < (x y : ℝ) : Prop ≔ ¬ (y ≤ x);
notation < infix 10;

symbol > (x y : ℝ) : Prop ≔ y < x;
notation > infix 10;

// supremum of a (nonempty, bounded) real set.
symbol sup : (ℝ → Prop) → ℝ;

symbol + : ℝ → ℝ → ℝ;
notation + infix right 20;

symbol _0 : ℝ;

symbol — : ℝ → ℝ;
notation — prefix 24;

symbol * : ℝ → ℝ → ℝ;
notation * infix right 22;

symbol _1 : ℝ;

symbol ⁻¹ : ℝ → ℝ;
notation ⁻¹ postfix 26;

// Subtraction
symbol - x y ≔ x + — y;
notation - infix left 20;

// Equality as the preorder equivalence
symbol eq (x y : ℝ) : Prop ≔ x ≤ y ∧ y ≤ x;

// Set of upper bounds of a real set.
symbol ↑ (E : ℝ → Prop) : ℝ → Prop ≔ λ z, `∀ y, E y ⇒ y ≤ z;
notation ↑ prefix 24;

// Downward closure of E: (↓ E) x ⟺ x ≤ y for some y such that E y.
symbol ↓ (E : ℝ → Prop) : ℝ → Prop ≔ λ x, `∃ y, E y ∧ x ≤ y;
notation ↓ prefix 24;

// === Real set supremum existence condition =====

symbol nonempty (E : ℝ → Prop) : Prop ≔ `∃ x, E x;

symbol has_ub (E : ℝ → Prop) : Prop ≔ nonempty (↑ E);

symbol has_sup (E : ℝ → Prop) : Prop ≔ nonempty E ∧ has_ub E;


// =====

// the complete-ordered-field axioms

// ≤ is a preorder.
symbol le_reflexive (x : ℝ) : π (x ≤ x);
symbol le_transitive (x y z : ℝ) : π (x ≤ y ⇒ y ≤ z ⇒ x ≤ z);

// sup is the least upper bound.  sup_total is the constructive minimality
// axiom that (in Rocq) forces the excluded middle and totality of the order.
symbol sup_upper_bound (E : ℝ → Prop) : π (has_sup E ⇒ (↑ E) (sup E));

symbol sup_total (E : ℝ → Prop) (x : ℝ) :
  π (has_sup E ⇒ ((↓ E) x ∨ sup E ≤ x));

symbol add_monotone (x y z : ℝ) : π (y ≤ z) → π (x + y ≤ x + z);

symbol add_commutative (x y : ℝ) : π (eq (x + y) (y + x));

symbol add_associative (x y z : ℝ) : π (eq (x + (y + z)) ((x + y) + z));

symbol add_0_left (x : ℝ) : π (eq (_0 + x) x);

symbol add_opposite_right (x : ℝ) : π (eq (x + — x) _0);

symbol mul_monotone (x y z : ℝ) :
  π (_0 ≤ x ⇒ y ≤ z ⇒ x * y ≤ x * z);

symbol mul_commutative (x y : ℝ) : π (eq (x * y) (y * x));

symbol mul_associative (x y z : ℝ) :
  π (eq (x * (y * z)) ((x * y) * z));

symbol mul_distributive_right (x y z : ℝ) :
  π (eq (x * (y + z)) ((x * y) + (x * z)));

symbol mul_1_left (x : ℝ) : π (eq (_1 * x) x);

symbol mul_inverse_right (x : ℝ) :
  π (¬ (eq x _0) ⇒ eq (x * x ⁻¹) _1);

symbol _1_non_0 : π (¬ (eq _1 _0));

// Antisymmetry of ≤ with respect to Leibniz equality.  This is the only
// axiom relating the setoid equality `eq` to `=`: it is not derivable from
// the axioms above, which constrain the structure only up to `eq` (a model
// that duplicates each real into two `eq`-equivalent copies satisfies all
// of them), but it holds in the standard model ℝ (cf. Rocq's Rle_antisym).
// https://rocq-prover.org/doc/V9.0.0/stdlib/Stdlib.Reals.RIneq.html#Rle_antisym
symbol le_antisymmetric (x y : ℝ) : π (x ≤ y ⇒ y ≤ x ⇒ x = y);

// ===========================================================================
// A. order / eq combinators   (fully explicit arguments)
// ===========================================================================

symbol eq_le x y : π (eq x y) → π (x ≤ y) ≔ λ h, ∧ₑ₁ h;
symbol eq_ge x y : π (eq x y) → π (y ≤ x) ≔ λ h, ∧ₑ₂ h;

symbol eq_refl' x : π (eq x x) ≔ ∧ᵢ (le_reflexive x) (le_reflexive x);

symbol eq_sym' x y : π (eq x y) → π (eq y x) ≔ λ h, ∧ᵢ (∧ₑ₂ h) (∧ₑ₁ h);

symbol eq_tr x y z : π (eq x y) → π (eq y z) → π (eq x z) ≔
  λ h1 h2, ∧ᵢ (le_transitive x y z (∧ₑ₁ h1) (∧ₑ₁ h2))
              (le_transitive z y x (∧ₑ₂ h2) (∧ₑ₂ h1));

symbol le_eq_tr x y z : π (x ≤ y) → π (eq y z) → π (x ≤ z) ≔
  λ h e, le_transitive x y z h (∧ₑ₁ e);
symbol eq_le_tr x y z : π (eq x y) → π (y ≤ z) → π (x ≤ z) ≔
  λ e h, le_transitive x y z (∧ₑ₁ e) h;

// `eq` coincides with Leibniz equality: `le_antisymmetric` gives the forward
// direction; the converse is transport along `ind_eq` (no axiom needed).
symbol leibniz_of_eq x y : π (eq x y) → π (x = y) ≔
  λ h, le_antisymmetric x y (∧ₑ₁ h) (∧ₑ₂ h);

symbol eq_of_leibniz x y : π (x = y) → π (eq x y) ≔
  λ h, ind_eq h (λ z, eq z y) (eq_refl' y);

symbol eq_iff_leibniz x y : π (eq x y ⇔ x = y) ≔
  ∧ᵢ (leibniz_of_eq x y) (eq_of_leibniz x y);

// ===========================================================================
// B. The field laws as Leibniz equalities
//
// The axioms constrain the reals up to `eq`; by `eq_iff_leibniz` they also
// hold for `=`, which `rewrite` can use. From here on, lemmas are stated and
// proved with `=`.
// ===========================================================================

opaque symbol add_com x y : π (x + y = y + x) ≔
begin
  assume x y; refine leibniz_of_eq _ _ (add_commutative x y)
end;

opaque symbol add_assoc x y z : π ((x + y) + z = x + (y + z)) ≔
begin
  assume x y z; symmetry; refine leibniz_of_eq _ _ (add_associative x y z)
end;

opaque symbol add_0_l x : π (_0 + x = x) ≔
begin
  assume x; refine leibniz_of_eq _ _ (add_0_left x)
end;

opaque symbol add_opp_r x : π (x + — x = _0) ≔
begin
  assume x; refine leibniz_of_eq _ _ (add_opposite_right x)
end;

opaque symbol mul_com x y : π (x * y = y * x) ≔
begin
  assume x y; refine leibniz_of_eq _ _ (mul_commutative x y)
end;

opaque symbol mul_assoc x y z : π ((x * y) * z = x * (y * z)) ≔
begin
  assume x y z; symmetry; refine leibniz_of_eq _ _ (mul_associative x y z)
end;

opaque symbol mul_distr_l x y z : π (x * (y + z) = (x * y) + (x * z)) ≔
begin
  assume x y z; refine leibniz_of_eq _ _ (mul_distributive_right x y z)
end;

opaque symbol mul_1_l x : π (_1 * x = x) ≔
begin
  assume x; refine leibniz_of_eq _ _ (mul_1_left x)
end;

opaque symbol _1≠_0 : π (_1 ≠ _0) ≔
begin
  assume h; refine _1_non_0 (eq_of_leibniz _1 _0 h)
end;

// ===========================================================================
// Ring lemmas
// ===========================================================================

opaque symbol add_0_r x : π (x + _0 = x) ≔
begin
  assume x; rewrite add_com x _0; refine add_0_l x
end;

opaque symbol add_opp_l x : π ((— x) + x = _0) ≔
begin
  assume x; rewrite add_com (— x) x; refine add_opp_r x
end;

opaque symbol add_opp_cancel_l z x : π ((— z) + (z + x) = x) ≔
begin
  assume z x; rewrite left add_assoc (— z) z x; rewrite add_opp_l z; refine add_0_l x
end;

opaque symbol add_cancel_l z x y : π (z + x = z + y) → π (x = y) ≔
begin
  assume z x y h;
  rewrite left add_opp_cancel_l z x; rewrite left add_opp_cancel_l z y;
  rewrite h; reflexivity
end;

opaque symbol eq_opp_of_add_0 a b : π (a + b = _0) → π (a = — b) ≔
begin
  assume a b h;
  rewrite left add_0_r a; rewrite left add_opp_r b; rewrite left add_assoc a b (— b);
  rewrite h; refine add_0_l (— b)
end;

opaque symbol opp_opp x : π (— (— x) = x) ≔
begin
  assume x; symmetry; refine eq_opp_of_add_0 x (— x) (add_opp_r x)
end;

opaque symbol opp__0 : π (— _0 = _0) ≔
begin
  symmetry; refine eq_opp_of_add_0 _0 _0 (add_0_l _0)
end;

opaque symbol mul_1_r x : π (x * _1 = x) ≔
begin
  assume x; rewrite mul_com x _1; refine mul_1_l x
end;

opaque symbol mul_distr_r x y z : π ((x + y) * z = (x * z) + (y * z)) ≔
begin
  assume x y z;
  rewrite mul_com (x + y) z; rewrite mul_com x z; rewrite mul_com y z;
  refine mul_distr_l z x y
end;

opaque symbol mul_0_r x : π (x * _0 = _0) ≔
begin
  assume x;
  refine add_cancel_l (x * _0) (x * _0) _0 _;
  rewrite left mul_distr_l x _0 _0; rewrite add_0_l _0;
  rewrite add_0_r (x * _0); reflexivity
end;

opaque symbol mul_0_l x : π (_0 * x = _0) ≔
begin
  assume x; rewrite mul_com _0 x; refine mul_0_r x
end;

opaque symbol neg_mul a b : π ((— a) * b = — (a * b)) ≔
begin
  assume a b;
  refine eq_opp_of_add_0 ((— a) * b) (a * b) _;
  rewrite left mul_distr_r (— a) a b; rewrite add_opp_l a; refine mul_0_l b
end;

opaque symbol mul_neg_r a b : π (a * — b = — (a * b)) ≔
begin
  assume a b; rewrite mul_com a (— b); rewrite neg_mul b a; rewrite mul_com b a; reflexivity
end;

opaque symbol mul_opp_opp a b : π ((— a) * (— b) = a * b) ≔
begin
  assume a b; rewrite neg_mul a (— b); rewrite mul_neg_r a b; refine opp_opp (a * b)
end;

opaque symbol add4 a b c d : π ((a + b) + (c + d) = (a + c) + (b + d)) ≔
begin
  assume a b c d;
  rewrite add_assoc a b (c + d); rewrite left add_assoc b c d;
  rewrite add_com b c; rewrite add_assoc c b d;
  rewrite add_assoc a c (b + d); reflexivity
end;

opaque symbol opp_add a b : π (— (a + b) = — a + — b) ≔
begin
  assume a b; symmetry; refine eq_opp_of_add_0 (— a + — b) (a + b) _;
  rewrite add4 (— a) (— b) a b; rewrite add_opp_l a; rewrite add_opp_l b;
  refine add_0_l _0
end;

opaque symbol opp_add_cancel_r a b : π (— (a + b) + b = — a) ≔
begin
  assume a b;
  rewrite opp_add a b; rewrite add_assoc (— a) (— b) b; rewrite add_opp_l b;
  refine add_0_r (— a)
end;

// ===========================================================================
// D. Order lemmas
// ===========================================================================

// totality: derived from `sup_total` applied to the down-set {w | w ≤ y}.
opaque symbol le_total x y : π (x ≤ y ∨ y ≤ x) ≔
begin
  assume x y;
  have hs : π (has_sup (λ w, w ≤ y))
  { refine ∧ᵢ (∃ᵢ y (le_reflexive y)) (∃ᵢ y (λ w hw, hw)) };
  refine ∨ₑ (sup_total (λ w, w ≤ y) x hs) _ _
  { assume hd; refine ∃ₑ hd _; assume w hw;
    refine ∨ᵢ₁ (le_transitive x w y (∧ₑ₂ hw) (∧ₑ₁ hw)) }
  { assume hle;
    refine ∨ᵢ₂ (le_transitive y (sup (λ w, w ≤ y)) x
                  (sup_upper_bound (λ w, w ≤ y) hs y (le_reflexive y)) hle) }
end;

opaque symbol add_le_mono_r z x y : π (x ≤ y) → π (x + z ≤ y + z) ≔
begin
  assume z x y h; rewrite add_com x z; rewrite add_com y z; refine add_monotone z x y h
end;

opaque symbol add_le_cancel_l z x y : π (z + x ≤ z + y) → π (x ≤ y) ≔
begin
  assume z x y h;
  rewrite left add_opp_cancel_l z x; rewrite left add_opp_cancel_l z y;
  refine add_monotone (— z) (z + x) (z + y) h
end;

// — reverses ≤
opaque symbol opp_le u v : π (u ≤ v) → π (— v ≤ — u) ≔
begin
  assume u v h;
  have l : π (u + ((— u) + (— v)) = — v)
  { rewrite left add_assoc u (— u) (— v); rewrite add_opp_r u; refine add_0_l (— v) };
  have r : π (v + ((— u) + (— v)) = — u)
  { rewrite add_com (— u) (— v); rewrite left add_assoc v (— v) (— u);
    rewrite add_opp_r v; refine add_0_l (— u) };
  rewrite left l; rewrite left .[X in _ ≤ X] r;
  refine add_le_mono_r ((— u) + (— v)) u v h
end;

opaque symbol neg_of_nonpos x : π (x ≤ _0) → π (_0 ≤ — x) ≔
begin
  assume x h; rewrite left .[X in X ≤ _] opp__0; refine opp_le x _0 h
end;

opaque symbol mul_nonneg a b : π (_0 ≤ a) → π (_0 ≤ b) → π (_0 ≤ a * b) ≔
begin
  assume a b ha hb; rewrite left mul_0_r a; refine mul_monotone a _0 b ha hb
end;

opaque symbol square_nonneg x : π (_0 ≤ x * x) ≔
begin
  assume x;
  refine ∨ₑ (le_total _0 x) _ _
  // case 0 ≤ x
  { assume h; refine mul_nonneg x x h h }
  // case x ≤ 0
  { assume h; rewrite left mul_opp_opp x x;
    refine mul_nonneg (— x) (— x) (neg_of_nonpos x h) (neg_of_nonpos x h) }
end;

// monotonicity of squaring on the nonnegative reals
// constants

// 0 ≤ 1·1 = 1
opaque symbol _0_le_1 : π (_0 ≤ _1) ≔
begin
  rewrite left mul_1_l _1; refine square_nonneg _1
end;

opaque symbol not_one_le__0 : π (_1 ≤ _0) → π ⊥ ≔
begin
  assume h; refine _1≠_0 (le_antisymmetric _1 _0 h _0_le_1)
end;

// ===========================================================================
// F. Embedding of the integers into the reals
//
//   of_pos  : ℙ → real        by the binary structure (O p ↦ p + p, I p ↦ p + p + 1)
//   of_int  : ℤ → real        a morphism of rings (of_int_add, of_int_mul)
// ===========================================================================

// ℙ → real
symbol of_pos : Pos.ℙ → ℝ;
rule of_pos Pos.H ↪ _1
with of_pos (Pos.O $p) ↪ of_pos $p + of_pos $p
with of_pos (Pos.I $p) ↪ (of_pos $p + of_pos $p) + _1;

opaque symbol of_pos_succ p : π (of_pos (Pos.succ p) = of_pos p + _1) ≔
begin
  induction
  // case I
  { assume p prec; simplify; rewrite prec;
    rewrite add4 (of_pos p) _1 (of_pos p) _1;
    rewrite add_assoc (of_pos p + of_pos p) _1; reflexivity }
  // case O
  { assume p prec; reflexivity }
  // case H
  { reflexivity }
end;

opaque symbol of_pos_add p q : π (of_pos (Pos.add p q) = of_pos p + of_pos q) ≔
begin
  assume p q;
  refine Pos.ind_ℙeano (λ p, of_pos (Pos.add p q) = of_pos p + of_pos q) _ _ p
  // case H
  { change π (of_pos (Pos.add Pos.H q) = _1 + of_pos q);
    rewrite Pos.addHn q; rewrite of_pos_succ q; refine add_com (of_pos q) _1 }
  // case succ
  { assume x xrec;
    rewrite Pos.add_succ x q; rewrite of_pos_succ (Pos.add x q); rewrite of_pos_succ x; rewrite xrec;
    rewrite add_assoc (of_pos x) (of_pos q) _1; rewrite add_com (of_pos q) _1;
    rewrite add_assoc (of_pos x) _1 (of_pos q); reflexivity }
end;

opaque symbol of_pos_mul p q : π (of_pos (Pos.mul p q) = of_pos p * of_pos q) ≔
begin
  assume p q;
  refine Pos.ind_ℙeano (λ p, of_pos (Pos.mul p q) = of_pos p * of_pos q) _ _ p
  // case H
  { simplify; symmetry; refine mul_1_l (of_pos q) }
  // case succ
  { assume x xrec;
    rewrite Pos.mul_succ x q; rewrite of_pos_add (Pos.mul x q) q; rewrite xrec;
    rewrite of_pos_succ x; rewrite mul_distr_r (of_pos x) _1 (of_pos q);
    rewrite mul_1_l (of_pos q); reflexivity }
end;

opaque symbol one_le_of_pos p : π (_1 ≤ of_pos p) ≔
begin
  assume p;
  refine Pos.ind_ℙeano (λ p, _1 ≤ of_pos p) (le_reflexive _1) _ p;
  assume x xrec; rewrite of_pos_succ x; rewrite left .[X in X ≤ _] add_0_l _1;
  refine add_le_mono_r _1 _0 (of_pos x) (le_transitive _0 _1 (of_pos x) _0_le_1 xrec)
end;

symbol of_int : Z.ℤ → ℝ;
rule of_int Z.Z0 ↪ _0
with of_int (tests.OK.Z.Zpos $p) ↪ of_pos $p
with of_int (tests.OK.Z.Zneg $p) ↪ — (of_pos $p);

opaque symbol of_int_mul a b : π (of_int (a Z.* b) = of_int a * of_int b) ≔
begin
  induction
  // case Z0
  { assume b; symmetry; refine mul_0_l (of_int b) }
  // case Zpos
  { assume p;
    induction
    { symmetry; refine mul_0_r (of_pos p) }
    { assume q; refine of_pos_mul p q }
    { assume q; simplify; rewrite of_pos_mul p q; symmetry; refine mul_neg_r (of_pos p) (of_pos q) } }
  // case Zneg
  { assume p;
    induction
    { symmetry; refine mul_0_r (— (of_pos p)) }
    { assume q; simplify; rewrite of_pos_mul p q; symmetry; refine neg_mul (of_pos p) (of_pos q) }
    { assume q; simplify; rewrite of_pos_mul p q; symmetry; refine mul_opp_opp (of_pos p) (of_pos q) } }
end;

// of_int is additive: by induction on a positive summand, then by negation.
opaque symbol of_int_opp z : π (of_int (Z.— z) = — of_int z) ≔
begin
  induction
  { symmetry; refine opp__0 }
  { assume p; reflexivity }
  { assume p; symmetry; refine opp_opp (of_pos p) }
end;

opaque symbol of_pos_ppd p : π (of_pos (Pos.pos_pred_double p) + _1 = of_pos p + of_pos p) ≔
begin
  assume p; rewrite left of_pos_succ (Pos.pos_pred_double p); rewrite Pos.succ_pos_pred_double p;
  reflexivity
end;

opaque symbol of_int_succ x : π (of_int (x Z.+ Z.Zpos Pos.H) = of_int x + _1) ≔
begin
  induction
  // case Z0
  { symmetry; refine add_0_l _1 }
  // case Zpos
  { assume p; refine of_pos_add p Pos.H }
  // case Zneg: Zneg p + 1 is sub H p
  { induction
    { assume q h;
      change π (— (of_pos q + of_pos q) = — ((of_pos q + of_pos q) + _1) + _1);
      symmetry; refine opp_add_cancel_r (of_pos q + of_pos q) _1 }
    { assume q h;
      change π (— of_pos (Pos.pos_pred_double q) = — (of_pos q + of_pos q) + _1);
      rewrite left of_pos_ppd q; symmetry; refine opp_add_cancel_r (of_pos (Pos.pos_pred_double q)) _1 }
    { symmetry; refine add_opp_l _1 } }
end;

opaque symbol of_int_add_pos x q : π (of_int (x Z.+ Z.Zpos q) = of_int x + of_pos q) ≔
begin
  assume x q;
  refine Pos.ind_ℙeano (λ q, of_int (x Z.+ Z.Zpos q) = of_int x + of_pos q) (of_int_succ x) _ q;
  assume r h;
  rewrite Z.add_Zpos_succ x r; rewrite of_int_succ (x Z.+ Z.Zpos r); rewrite h;
  rewrite of_pos_succ r; refine add_assoc (of_int x) (of_pos r) _1
end;

opaque symbol of_int_add x y : π (of_int (x Z.+ y) = of_int x + of_int y) ≔
begin
  assume x;
  induction
  { rewrite Z.+Z0 x; symmetry; refine add_0_r (of_int x) }
  { assume q; refine of_int_add_pos x q }
  { assume q;
    have e : π (x Z.+ Z.Zneg q = Z.— (Z.— x Z.+ Z.Zpos q))
    { rewrite Z.distr_—_+ (Z.— x) (Z.Zpos q); rewrite Z.—_idem x; reflexivity };
  rewrite e; rewrite of_int_opp (Z.— x Z.+ Z.Zpos q);
  rewrite of_int_add_pos (Z.— x) q;
  rewrite of_int_opp x; rewrite opp_add (— of_int x) (of_pos q);
  rewrite opp_opp (of_int x);
    reflexivity }
end;

// ===========================================================================
// G. The properties needed to declare the reals an ordered ring
//    (tests.OK.RealasORing)
// ===========================================================================

opaque symbol lt_add_mono_r z x y : π (x < y) → π (x + z < y + z) ≔
begin
  assume z x y h h2; refine h (add_le_cancel_l z y x _);
  rewrite add_com z y; rewrite add_com z x; refine h2
end;

opaque symbol of_int_le k : π (0 Z.≤ k ⇒ _0 ≤ of_int k) ≔
begin
  induction
  { assume h; refine le_reflexive _0 }
  { assume p h; refine le_transitive _0 _1 (of_pos p) _0_le_1 (one_le_of_pos p) }
  { assume p h; refine ⊥ₑ h }
end;

opaque symbol of_int_lt k : π (0 Z.< k ⇒ _0 < of_int k) ≔
begin
  induction
  { assume h; refine ⊥ₑ h }
  { assume p h h2;
    refine not_one_le__0 (le_transitive _1 (of_pos p) _0 (one_le_of_pos p) h2) }
  { assume p h; refine ⊥ₑ h }
end;
