require open tests.OK.Prop tests.OK.Set tests.OK.Bool tests.OK.FOL
             tests.OK.Eq tests.OK.ORing;
require tests.OK.Z as Int;
require tests.OK.Real as Re;

/* The axiomatic reals of tests.OK.Real as an instance of ORing.

   tests.OK.Real and tests.OK.Z are not opened: the notations + - * — ≤ < ≥ >
   used below are those of ORing, resolved by the typeclass mechanism to the
   operations of tests.OK.Real. The integers are embedded by Re.of_int. */

instance symbol ℝ_ORing : ORing Re.real ≔
  mk_ORing (λ x y, Re.+ x y) (λ x y, Re.- x y) (λ x y, Re.* x y)
    (λ x, Re.— x) (λ x y, Re.≤ x y) (λ x y, Re.< x y)
    Re._0 Re._1 (λ k, Re.of_int k)
    Re.add_com Re.add_assoc Re.add_0_r Re.add_opp_r
    (λ x y, eq_refl (Re.- x y))
    Re.mul_com Re.mul_assoc Re.mul_1_r Re.mul_distr_l
    Re.le_reflexive (λ x y z, Re.add_le_mono_r z x y) (λ x y z, Re.lt_add_mono_r z x y)
    (eq_refl Re._0) (eq_refl Re._1) Re.of_int_add Re.of_int_mul
    Re.of_int_le Re.of_int_lt;

// The generic operations compute to those of tests.OK.Real

assert (x y : τ Re.real) ⊢ x + y ≡ Re.+ x y;
assert (x y : τ Re.real) ⊢ x - y ≡ Re.+ x (Re.— y);
assert (x y : τ Re.real) ⊢ x ≤ y ≡ Re.≤ x y;
assert (x y : τ Re.real) ⊢ x < y ≡ Re.< x y;
assert ⊢ @ofZ Re.real ℝ_ORing 3 ≡ Re.+ (Re.+ Re._1 Re._1) Re._1;
