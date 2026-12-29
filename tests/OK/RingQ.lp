require open tests.OK.Prop tests.OK.Set tests.OK.Bool tests.OK.FOL
             tests.OK.Eq tests.OK.Comp tests.OK.ORing;
require tests.OK.Z as Int;
require tests.OK.Q as Q;
require tests.OK.Pos as Pos;

/* The rationals of tests.OK.Q as an instance of ORing.

   tests.OK.Q and tests.OK.Z are not opened: the notations + - * — ≤ < ≥ >
   used below are those of ORing, resolved by the typeclass mechanism to the
   operations of tests.OK.Q. The type of the rationals must be written
   τ Q.rat, and not Q.ℚ (defined as τ rat), for the instance to be found. */

instance symbol ℚ_ORing : ORing Q.rat ≔
  mk_ORing (λ x y, Q.+ x y) (λ x y, Q.- x y) (λ x y, Q.* x y)
    (λ x, Q.— x) (λ x y, Q.≤ x y) (λ x y, Q.< x y) Q.0⫽1 Q.1⫽1 (λ k, Q.inj_z k)
    Q.+_com Q.+_assoc Q.+_neutral_r Q.+_opp_r
    (λ x y, eq_refl (Q.- x y))
    Q.*_com Q.*_assoc Q.*_neutral_r Q.distr*+
    Q.≤_refl Q.≤_compat_add Q.<_compat_add
    (eq_refl Q.0⫽1) (eq_refl Q.1⫽1) Q.inj_z_add Q.inj_z_mul Q.inj_z_≤ Q.inj_z_<;

// The generic operations compute to those of tests.OK.Q

assert (x y : τ Q.rat) ⊢ x + y ≡ Q.+ x y;
assert (x y : τ Q.rat) ⊢ x - y ≡ Q.+ x (Q.— y);
assert (x y : τ Q.rat) ⊢ x ≤ y ≡ Q.≤ x y;
assert (k : Int.ℤ) ⊢ @ofZ Q.rat ℚ_ORing k ≡ Q.inj_z k;

// a half, and a comparison of constants that computes
symbol half : τ Q.rat ≔ Q./ 1 (Pos.O Pos.H);
assert ⊢ half + half ≡ Q./ 4 (Pos.O (Pos.O Pos.H));
assert ⊢ zero < half ≡ ⊤;
