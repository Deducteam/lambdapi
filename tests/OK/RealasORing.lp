require open tests.OK.Prop tests.OK.Set tests.OK.Bool tests.OK.FOL
             tests.OK.Eq tests.OK.ORing;
require tests.OK.Z as Int;
require tests.OK.Real as Re;

/* The axiomatic reals of tests.OK.Real as an instance of ORing.

   tests.OK.Real and tests.OK.Z are not opened: the notations + - * — ≤ < ≥ >
   used below are those of ORing, resolved by the typeclass mechanism to the
   operations of tests.OK.Real. The integers are embedded by Re.of_int. */

instance symbol ℝ_ORing : ORing Re.real ≔
  mk_ORing (λ x y, Re.＋ᵣ x y) (λ x y, Re.−ᵣ x y) (λ x y, Re.*ᵣ x y)
    (λ x, Re.—ᵣ x) (λ x y, Re.≤ᵣ x y) (λ x y, Re.<ᵣ x y)
    Re.zero Re.one (λ k, Re.of_int k)
    Re.add_com Re.add_assoc Re.add_zero_r Re.add_opp_r
    (λ x y, eq_refl (Re.−ᵣ x y))
    Re.mul_com Re.mul_assoc Re.mul_one_r Re.mul_distr_l
    Re.le_refl (λ x y z, Re.add_le_mono_r z x y) (λ x y z, Re.lt_add_mono_r z x y)
    (eq_refl Re.zero) (eq_refl Re.one) Re.of_int_add Re.of_int_mul
    Re.of_int_le Re.of_int_lt;

// The generic operations compute to those of tests.OK.Real

assert (x y : τ Re.real) ⊢ x + y ≡ Re.＋ᵣ x y;
assert (x y : τ Re.real) ⊢ x - y ≡ Re.＋ᵣ x (Re.—ᵣ y);
assert (x y : τ Re.real) ⊢ x ≤ y ≡ Re.≤ᵣ x y;
assert (x y : τ Re.real) ⊢ x < y ≡ Re.<ᵣ x y;
assert ⊢ @ofZ Re.real ℝ_ORing 3 ≡ Re.＋ᵣ (Re.＋ᵣ Re.one Re.one) Re.one;
