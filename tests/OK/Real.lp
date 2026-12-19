require open tests.OK.Set tests.OK.Prop tests.OK.FOL tests.OK.Eq tests.OK.Pos
  tests.OK.Z;

constant symbol real : Set;

symbol ≤ᵣ : τ real → τ real → Prop;
notation ≤ᵣ infix 10;

// The other comparisons, from ≤ᵣ (total: see le_total).
symbol ≥ᵣ (x y : τ real) : Prop ≔ y ≤ᵣ x;
notation ≥ᵣ infix 10;

symbol <ᵣ (x y : τ real) : Prop ≔ ¬ (y ≤ᵣ x);
notation <ᵣ infix 10;

symbol >ᵣ (x y : τ real) : Prop ≔ y <ᵣ x;
notation >ᵣ infix 10;

// supremum of a (nonempty, bounded) real set.
symbol sup : (τ real → Prop) → τ real;

// ＋ is the fullwidth plus sign (U+FF0B): `+` followed by a lowercase letter
// is read by the lexer as a debug flag.
symbol ＋ᵣ : τ real → τ real → τ real;
notation ＋ᵣ infix right 20;

symbol zero : τ real;

symbol —ᵣ : τ real → τ real;
notation —ᵣ prefix 24;

symbol *ᵣ : τ real → τ real → τ real;
notation *ᵣ infix right 22;

symbol one : τ real;

symbol ⁻¹ : τ real → τ real;
notation ⁻¹ postfix 26;

// Subtraction; − is the minus sign (U+2212), not the ASCII hyphen.
symbol −ᵣ x y ≔ x ＋ᵣ —ᵣ y;
notation −ᵣ infix left 20;

// Equality as the preorder equivalence
symbol eq (x y : τ real) : Prop ≔ x ≤ᵣ y ∧ y ≤ᵣ x;

// Set of upper bounds of a real set.
symbol ↑ᵣ (E : τ real → Prop) : τ real → Prop ≔ λ z, `∀ y, E y ⇒ y ≤ᵣ z;
notation ↑ᵣ prefix 24;

// Downward closure of E: (↓ᵣ E) x ⟺ x ≤ᵣ y for some y such that E y.
symbol ↓ᵣ (E : τ real → Prop) : τ real → Prop ≔ λ x, `∃ y, E y ∧ x ≤ᵣ y;
notation ↓ᵣ prefix 24;

// === Real set supremum existence condition =====

symbol nonempty (E : τ real → Prop) : Prop ≔ `∃ x, E x;

symbol has_ub (E : τ real → Prop) : Prop ≔ nonempty (↑ᵣ E);

symbol has_sup (E : τ real → Prop) : Prop ≔ nonempty E ∧ has_ub E;


// =====

// the complete-ordered-field axioms

// ≤ᵣ is a preorder.
symbol le_reflexive (x : τ real) : π (x ≤ᵣ x);
symbol le_transitive (x y z : τ real) : π (x ≤ᵣ y ⇒ y ≤ᵣ z ⇒ x ≤ᵣ z);

// sup is the least upper bound.  sup_total is the constructive minimality
// axiom that (in Rocq) forces the excluded middle and totality of the order.
symbol sup_upper_bound (E : τ real → Prop) : π (has_sup E ⇒ (↑ᵣ E) (sup E));

symbol sup_total (E : τ real → Prop) (x : τ real) :
  π (has_sup E ⇒ ((↓ᵣ E) x ∨ sup E ≤ᵣ x));

symbol add_monotone (x y z : τ real) : π (y ≤ᵣ z) → π (x ＋ᵣ y ≤ᵣ x ＋ᵣ z);

symbol add_commutative (x y : τ real) : π (eq (x ＋ᵣ y) (y ＋ᵣ x));

symbol add_associative (x y z : τ real) : π (eq (x ＋ᵣ (y ＋ᵣ z)) ((x ＋ᵣ y) ＋ᵣ z));

symbol add_zero_left (x : τ real) : π (eq (zero ＋ᵣ x) x);

symbol add_opposite_right (x : τ real) : π (eq (x ＋ᵣ —ᵣ x) zero);

symbol mul_monotone (x y z : τ real) :
  π (zero ≤ᵣ x ⇒ y ≤ᵣ z ⇒ x *ᵣ y ≤ᵣ x *ᵣ z);

symbol mul_commutative (x y : τ real) : π (eq (x *ᵣ y) (y *ᵣ x));

symbol mul_associative (x y z : τ real) :
  π (eq (x *ᵣ (y *ᵣ z)) ((x *ᵣ y) *ᵣ z));

symbol mul_distributive_right (x y z : τ real) :
  π (eq (x *ᵣ (y ＋ᵣ z)) ((x *ᵣ y) ＋ᵣ (x *ᵣ z)));

symbol mul_one_left (x : τ real) : π (eq (one *ᵣ x) x);

symbol mul_inverse_right (x : τ real) :
  π (¬ (eq x zero) ⇒ eq (x *ᵣ x ⁻¹) one);

symbol one_nonzero : π (¬ (eq one zero));

// Antisymmetry of ≤ᵣ with respect to Leibniz equality.  This is the only
// axiom relating the setoid equality `eq` to `=`: it is not derivable from
// the axioms above, which constrain the structure only up to `eq` (a model
// that duplicates each real into two `eq`-equivalent copies satisfies all
// of them), but it holds in the standard model ℝ (cf. Rocq's Rle_antisym).
// https://rocq-prover.org/doc/V9.0.0/stdlib/Stdlib.Reals.RIneq.html#Rle_antisym
symbol le_antisymmetric (x y : τ real) : π (x ≤ᵣ y ⇒ y ≤ᵣ x ⇒ x = y);

// ===========================================================================
// A. order / eq combinators   (fully explicit arguments)
// ===========================================================================

symbol le_refl x : π (x ≤ᵣ x) ≔ le_reflexive x;

symbol le_tr x y z : π (x ≤ᵣ y) → π (y ≤ᵣ z) → π (x ≤ᵣ z) ≔
  λ h1 h2, le_transitive x y z h1 h2;

symbol eq_le x y : π (eq x y) → π (x ≤ᵣ y) ≔ λ h, ∧ₑ₁ h;
symbol eq_ge x y : π (eq x y) → π (y ≤ᵣ x) ≔ λ h, ∧ₑ₂ h;

symbol eq_refl' x : π (eq x x) ≔ ∧ᵢ (le_refl x) (le_refl x);

symbol eq_sym' x y : π (eq x y) → π (eq y x) ≔ λ h, ∧ᵢ (∧ₑ₂ h) (∧ₑ₁ h);

symbol eq_tr x y z : π (eq x y) → π (eq y z) → π (eq x z) ≔
  λ h1 h2, ∧ᵢ (le_transitive x y z (∧ₑ₁ h1) (∧ₑ₁ h2))
              (le_transitive z y x (∧ₑ₂ h2) (∧ₑ₂ h1));

symbol le_eq_tr x y z : π (x ≤ᵣ y) → π (eq y z) → π (x ≤ᵣ z) ≔
  λ h e, le_transitive x y z h (∧ₑ₁ e);
symbol eq_le_tr x y z : π (eq x y) → π (y ≤ᵣ z) → π (x ≤ᵣ z) ≔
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

opaque symbol add_com x y : π (x ＋ᵣ y = y ＋ᵣ x) ≔
begin
  assume x y; refine leibniz_of_eq _ _ (add_commutative x y)
end;

opaque symbol add_assoc x y z : π ((x ＋ᵣ y) ＋ᵣ z = x ＋ᵣ (y ＋ᵣ z)) ≔
begin
  assume x y z; symmetry; refine leibniz_of_eq _ _ (add_associative x y z)
end;

opaque symbol add_zero_l x : π (zero ＋ᵣ x = x) ≔
begin
  assume x; refine leibniz_of_eq _ _ (add_zero_left x)
end;

opaque symbol add_opp_r x : π (x ＋ᵣ —ᵣ x = zero) ≔
begin
  assume x; refine leibniz_of_eq _ _ (add_opposite_right x)
end;

opaque symbol mul_com x y : π (x *ᵣ y = y *ᵣ x) ≔
begin
  assume x y; refine leibniz_of_eq _ _ (mul_commutative x y)
end;

opaque symbol mul_assoc x y z : π ((x *ᵣ y) *ᵣ z = x *ᵣ (y *ᵣ z)) ≔
begin
  assume x y z; symmetry; refine leibniz_of_eq _ _ (mul_associative x y z)
end;

opaque symbol mul_distr_l x y z : π (x *ᵣ (y ＋ᵣ z) = (x *ᵣ y) ＋ᵣ (x *ᵣ z)) ≔
begin
  assume x y z; refine leibniz_of_eq _ _ (mul_distributive_right x y z)
end;

opaque symbol mul_one_l x : π (one *ᵣ x = x) ≔
begin
  assume x; refine leibniz_of_eq _ _ (mul_one_left x)
end;

opaque symbol one≠zero : π (one ≠ zero) ≔
begin
  assume h; refine one_nonzero (eq_of_leibniz one zero h)
end;

// ===========================================================================
// Ring lemmas
// ===========================================================================

opaque symbol add_zero_r x : π (x ＋ᵣ zero = x) ≔
begin
  assume x; rewrite add_com x zero; refine add_zero_l x
end;

opaque symbol add_opp_l x : π ((—ᵣ x) ＋ᵣ x = zero) ≔
begin
  assume x; rewrite add_com (—ᵣ x) x; refine add_opp_r x
end;

opaque symbol add_opp_cancel_l z x : π ((—ᵣ z) ＋ᵣ (z ＋ᵣ x) = x) ≔
begin
  assume z x; rewrite left add_assoc (—ᵣ z) z x; rewrite add_opp_l z; refine add_zero_l x
end;

opaque symbol add_cancel_l z x y : π (z ＋ᵣ x = z ＋ᵣ y) → π (x = y) ≔
begin
  assume z x y h;
  rewrite left add_opp_cancel_l z x; rewrite left add_opp_cancel_l z y;
  rewrite h; reflexivity
end;

opaque symbol eq_opp_of_add_zero a b : π (a ＋ᵣ b = zero) → π (a = —ᵣ b) ≔
begin
  assume a b h;
  rewrite left add_zero_r a; rewrite left add_opp_r b; rewrite left add_assoc a b (—ᵣ b);
  rewrite h; refine add_zero_l (—ᵣ b)
end;

opaque symbol opp_opp x : π (—ᵣ (—ᵣ x) = x) ≔
begin
  assume x; symmetry; refine eq_opp_of_add_zero x (—ᵣ x) (add_opp_r x)
end;

opaque symbol opp_zero : π (—ᵣ zero = zero) ≔
begin
  symmetry; refine eq_opp_of_add_zero zero zero (add_zero_l zero)
end;

opaque symbol mul_one_r x : π (x *ᵣ one = x) ≔
begin
  assume x; rewrite mul_com x one; refine mul_one_l x
end;

opaque symbol mul_distr_r x y z : π ((x ＋ᵣ y) *ᵣ z = (x *ᵣ z) ＋ᵣ (y *ᵣ z)) ≔
begin
  assume x y z;
  rewrite mul_com (x ＋ᵣ y) z; rewrite mul_com x z; rewrite mul_com y z;
  refine mul_distr_l z x y
end;

opaque symbol mul_zero_r x : π (x *ᵣ zero = zero) ≔
begin
  assume x;
  refine add_cancel_l (x *ᵣ zero) (x *ᵣ zero) zero _;
  rewrite left mul_distr_l x zero zero; rewrite add_zero_l zero;
  rewrite add_zero_r (x *ᵣ zero); reflexivity
end;

opaque symbol mul_zero_l x : π (zero *ᵣ x = zero) ≔
begin
  assume x; rewrite mul_com zero x; refine mul_zero_r x
end;

opaque symbol neg_mul a b : π ((—ᵣ a) *ᵣ b = —ᵣ (a *ᵣ b)) ≔
begin
  assume a b;
  refine eq_opp_of_add_zero ((—ᵣ a) *ᵣ b) (a *ᵣ b) _;
  rewrite left mul_distr_r (—ᵣ a) a b; rewrite add_opp_l a; refine mul_zero_l b
end;

opaque symbol mul_neg_r a b : π (a *ᵣ —ᵣ b = —ᵣ (a *ᵣ b)) ≔
begin
  assume a b; rewrite mul_com a (—ᵣ b); rewrite neg_mul b a; rewrite mul_com b a; reflexivity
end;

opaque symbol mul_opp_opp a b : π ((—ᵣ a) *ᵣ (—ᵣ b) = a *ᵣ b) ≔
begin
  assume a b; rewrite neg_mul a (—ᵣ b); rewrite mul_neg_r a b; refine opp_opp (a *ᵣ b)
end;

opaque symbol add4 a b c d : π ((a ＋ᵣ b) ＋ᵣ (c ＋ᵣ d) = (a ＋ᵣ c) ＋ᵣ (b ＋ᵣ d)) ≔
begin
  assume a b c d;
  rewrite add_assoc a b (c ＋ᵣ d); rewrite left add_assoc b c d;
  rewrite add_com b c; rewrite add_assoc c b d;
  rewrite add_assoc a c (b ＋ᵣ d); reflexivity
end;

opaque symbol opp_add a b : π (—ᵣ (a ＋ᵣ b) = —ᵣ a ＋ᵣ —ᵣ b) ≔
begin
  assume a b; symmetry; refine eq_opp_of_add_zero (—ᵣ a ＋ᵣ —ᵣ b) (a ＋ᵣ b) _;
  rewrite add4 (—ᵣ a) (—ᵣ b) a b; rewrite add_opp_l a; rewrite add_opp_l b;
  refine add_zero_l zero
end;

opaque symbol opp_add_cancel_r a b : π (—ᵣ (a ＋ᵣ b) ＋ᵣ b = —ᵣ a) ≔
begin
  assume a b;
  rewrite opp_add a b; rewrite add_assoc (—ᵣ a) (—ᵣ b) b; rewrite add_opp_l b;
  refine add_zero_r (—ᵣ a)
end;

// ===========================================================================
// D. Order lemmas
// ===========================================================================

// totality: derived from `sup_total` applied to the down-set {w | w ≤ y}.
opaque symbol le_total x y : π (x ≤ᵣ y ∨ y ≤ᵣ x) ≔
begin
  assume x y;
  have hs : π (has_sup (λ w, w ≤ᵣ y))
  { refine ∧ᵢ (∃ᵢ y (le_refl y)) (∃ᵢ y (λ w hw, hw)) };
  refine ∨ₑ (sup_total (λ w, w ≤ᵣ y) x hs) _ _
  { assume hd; refine ∃ₑ hd _; assume w hw;
    refine ∨ᵢ₁ (le_tr x w y (∧ₑ₂ hw) (∧ₑ₁ hw)) }
  { assume hle;
    refine ∨ᵢ₂ (le_tr y (sup (λ w, w ≤ᵣ y)) x
                  (sup_upper_bound (λ w, w ≤ᵣ y) hs y (le_refl y)) hle) }
end;

opaque symbol add_le_mono_r z x y : π (x ≤ᵣ y) → π (x ＋ᵣ z ≤ᵣ y ＋ᵣ z) ≔
begin
  assume z x y h; rewrite add_com x z; rewrite add_com y z; refine add_monotone z x y h
end;

opaque symbol add_le_cancel_l z x y : π (z ＋ᵣ x ≤ᵣ z ＋ᵣ y) → π (x ≤ᵣ y) ≔
begin
  assume z x y h;
  rewrite left add_opp_cancel_l z x; rewrite left add_opp_cancel_l z y;
  refine add_monotone (—ᵣ z) (z ＋ᵣ x) (z ＋ᵣ y) h
end;

// —ᵣ reverses ≤ᵣ
opaque symbol opp_le u v : π (u ≤ᵣ v) → π (—ᵣ v ≤ᵣ —ᵣ u) ≔
begin
  assume u v h;
  have l : π (u ＋ᵣ ((—ᵣ u) ＋ᵣ (—ᵣ v)) = —ᵣ v)
  { rewrite left add_assoc u (—ᵣ u) (—ᵣ v); rewrite add_opp_r u; refine add_zero_l (—ᵣ v) };
  have r : π (v ＋ᵣ ((—ᵣ u) ＋ᵣ (—ᵣ v)) = —ᵣ u)
  { rewrite add_com (—ᵣ u) (—ᵣ v); rewrite left add_assoc v (—ᵣ v) (—ᵣ u);
    rewrite add_opp_r v; refine add_zero_l (—ᵣ u) };
  rewrite left l; rewrite left .[X in _ ≤ᵣ X] r;
  refine add_le_mono_r ((—ᵣ u) ＋ᵣ (—ᵣ v)) u v h
end;

opaque symbol neg_of_nonpos x : π (x ≤ᵣ zero) → π (zero ≤ᵣ —ᵣ x) ≔
begin
  assume x h; rewrite left .[X in X ≤ᵣ _] opp_zero; refine opp_le x zero h
end;

opaque symbol mul_nonneg a b : π (zero ≤ᵣ a) → π (zero ≤ᵣ b) → π (zero ≤ᵣ a *ᵣ b) ≔
begin
  assume a b ha hb; rewrite left mul_zero_r a; refine mul_monotone a zero b ha hb
end;

opaque symbol square_nonneg x : π (zero ≤ᵣ x *ᵣ x) ≔
begin
  assume x;
  refine ∨ₑ (le_total zero x) _ _
  // case 0 ≤ x
  { assume h; refine mul_nonneg x x h h }
  // case x ≤ 0
  { assume h; rewrite left mul_opp_opp x x;
    refine mul_nonneg (—ᵣ x) (—ᵣ x) (neg_of_nonpos x h) (neg_of_nonpos x h) }
end;

// monotonicity of squaring on the nonnegative reals
// constants

// 0 ≤ 1·1 = 1
opaque symbol zero_le_one : π (zero ≤ᵣ one) ≔
begin
  rewrite left mul_one_l one; refine square_nonneg one
end;

opaque symbol not_one_le_zero : π (one ≤ᵣ zero) → π ⊥ ≔
begin
  assume h; refine one≠zero (le_antisymmetric one zero h zero_le_one)
end;

// ===========================================================================
// F. Embedding of the integers into the reals
//
//   of_pos  : ℙ → real        by the binary structure (O p ↦ p + p, I p ↦ p + p + 1)
//   of_int  : ℤ → real        a morphism of rings (of_int_add, of_int_mul)
// ===========================================================================

// ℙ → real
symbol of_pos : ℙ → τ real;
rule of_pos H ↪ one
with of_pos (O $p) ↪ of_pos $p ＋ᵣ of_pos $p
with of_pos (I $p) ↪ (of_pos $p ＋ᵣ of_pos $p) ＋ᵣ one;

opaque symbol of_pos_succ p : π (of_pos (succ p) = of_pos p ＋ᵣ one) ≔
begin
  induction
  // case I
  { assume p prec; simplify; rewrite prec;
    rewrite add4 (of_pos p) one (of_pos p) one;
    rewrite add_assoc (of_pos p ＋ᵣ of_pos p) one one; reflexivity }
  // case O
  { assume p prec; reflexivity }
  // case H
  { reflexivity }
end;

opaque symbol of_pos_add p q : π (of_pos (add p q) = of_pos p ＋ᵣ of_pos q) ≔
begin
  assume p q;
  refine ind_ℙeano (λ p, of_pos (add p q) = of_pos p ＋ᵣ of_pos q) _ _ p
  // case H
  { change π (of_pos (add H q) = one ＋ᵣ of_pos q);
    rewrite addHn q; rewrite of_pos_succ q; refine add_com (of_pos q) one }
  // case succ
  { assume x xrec;
    rewrite add_succ x q; rewrite of_pos_succ (add x q); rewrite of_pos_succ x; rewrite xrec;
    rewrite add_assoc (of_pos x) (of_pos q) one; rewrite add_com (of_pos q) one;
    rewrite add_assoc (of_pos x) one (of_pos q); reflexivity }
end;

opaque symbol of_pos_mul p q : π (of_pos (mul p q) = of_pos p *ᵣ of_pos q) ≔
begin
  assume p q;
  refine ind_ℙeano (λ p, of_pos (mul p q) = of_pos p *ᵣ of_pos q) _ _ p
  // case H
  { simplify; symmetry; refine mul_one_l (of_pos q) }
  // case succ
  { assume x xrec;
    rewrite mul_succ x q; rewrite of_pos_add (mul x q) q; rewrite xrec;
    rewrite of_pos_succ x; rewrite mul_distr_r (of_pos x) one (of_pos q);
    rewrite mul_one_l (of_pos q); reflexivity }
end;

opaque symbol one_le_of_pos p : π (one ≤ᵣ of_pos p) ≔
begin
  assume p;
  refine ind_ℙeano (λ p, one ≤ᵣ of_pos p) (le_refl one) _ p;
  assume x xrec; rewrite of_pos_succ x; rewrite left .[X in X ≤ᵣ _] add_zero_l one;
  refine add_le_mono_r one zero (of_pos x) (le_tr zero one (of_pos x) zero_le_one xrec)
end;

symbol of_int : ℤ → τ real;
rule of_int Z0 ↪ zero
with of_int (Zpos $p) ↪ of_pos $p
with of_int (Zneg $p) ↪ —ᵣ (of_pos $p);

opaque symbol of_int_mul a b : π (of_int (a * b) = of_int a *ᵣ of_int b) ≔
begin
  induction
  // case Z0
  { assume b; symmetry; refine mul_zero_l (of_int b) }
  // case Zpos
  { assume p;
    induction
    { symmetry; refine mul_zero_r (of_pos p) }
    { assume q; refine of_pos_mul p q }
    { assume q; simplify; rewrite of_pos_mul p q; symmetry; refine mul_neg_r (of_pos p) (of_pos q) } }
  // case Zneg
  { assume p;
    induction
    { symmetry; refine mul_zero_r (—ᵣ (of_pos p)) }
    { assume q; simplify; rewrite of_pos_mul p q; symmetry; refine neg_mul (of_pos p) (of_pos q) }
    { assume q; simplify; rewrite of_pos_mul p q; symmetry; refine mul_opp_opp (of_pos p) (of_pos q) } }
end;

// of_int is additive: by induction on a positive summand, then by negation.
opaque symbol of_int_opp z : π (of_int (— z) = —ᵣ of_int z) ≔
begin
  induction
  { symmetry; refine opp_zero }
  { assume p; reflexivity }
  { assume p; symmetry; refine opp_opp (of_pos p) }
end;

opaque symbol of_pos_ppd p : π (of_pos (pos_pred_double p) ＋ᵣ one = of_pos p ＋ᵣ of_pos p) ≔
begin
  assume p; rewrite left of_pos_succ (pos_pred_double p); rewrite succ_pos_pred_double p;
  reflexivity
end;

opaque symbol of_int_succ x : π (of_int (x + Zpos H) = of_int x ＋ᵣ one) ≔
begin
  induction
  // case Z0
  { symmetry; refine add_zero_l one }
  // case Zpos
  { assume p; refine of_pos_add p H }
  // case Zneg: Zneg p + 1 is sub H p
  { induction
    { assume q h;
      change π (—ᵣ (of_pos q ＋ᵣ of_pos q) = —ᵣ ((of_pos q ＋ᵣ of_pos q) ＋ᵣ one) ＋ᵣ one);
      symmetry; refine opp_add_cancel_r (of_pos q ＋ᵣ of_pos q) one }
    { assume q h;
      change π (—ᵣ of_pos (pos_pred_double q) = —ᵣ (of_pos q ＋ᵣ of_pos q) ＋ᵣ one);
      rewrite left of_pos_ppd q; symmetry; refine opp_add_cancel_r (of_pos (pos_pred_double q)) one }
    { symmetry; refine add_opp_l one } }
end;

opaque symbol of_int_add_pos x q : π (of_int (x + Zpos q) = of_int x ＋ᵣ of_pos q) ≔
begin
  assume x q;
  refine ind_ℙeano (λ q, of_int (x + Zpos q) = of_int x ＋ᵣ of_pos q) (of_int_succ x) _ q;
  assume r h;
  rewrite add_Zpos_succ x r; rewrite of_int_succ (x + Zpos r); rewrite h;
  rewrite of_pos_succ r; refine add_assoc (of_int x) (of_pos r) one
end;

opaque symbol of_int_add x y : π (of_int (x + y) = of_int x ＋ᵣ of_int y) ≔
begin
  assume x;
  induction
  { rewrite +Z0 x; symmetry; refine add_zero_r (of_int x) }
  { assume q; refine of_int_add_pos x q }
  { assume q;
    have e : π (x + Zneg q = — (— x + Zpos q))
    { rewrite distr_—_+ (— x) (Zpos q); rewrite —_idem x; reflexivity };
    rewrite e; rewrite of_int_opp (— x + Zpos q); rewrite of_int_add_pos (— x) q;
    rewrite of_int_opp x; rewrite opp_add (—ᵣ of_int x) (of_pos q); rewrite opp_opp (of_int x);
    reflexivity }
end;

// ===========================================================================
// G. The properties needed to make the reals an ordered ring
//    (tests.OK.RealasORing)
// ===========================================================================

opaque symbol lt_add_mono_r z x y : π (x <ᵣ y) → π (x ＋ᵣ z <ᵣ y ＋ᵣ z) ≔
begin
  assume z x y h h2; refine h (add_le_cancel_l z y x _);
  rewrite add_com z y; rewrite add_com z x; refine h2
end;

opaque symbol of_int_le k : π (0 ≤ k ⇒ zero ≤ᵣ of_int k) ≔
begin
  induction
  { assume h; refine le_refl zero }
  { assume p h; refine le_tr zero one (of_pos p) zero_le_one (one_le_of_pos p) }
  { assume p h; refine ⊥ₑ h }
end;

opaque symbol of_int_lt k : π (0 < k ⇒ zero <ᵣ of_int k) ≔
begin
  induction
  { assume h; refine ⊥ₑ h }
  { assume p h h2;
    refine not_one_le_zero (le_tr one (of_pos p) zero (one_le_of_pos p) h2) }
  { assume p h; refine ⊥ₑ h }
end;
