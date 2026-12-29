require open tests.OK.Prop tests.OK.Set tests.OK.Bool tests.OK.FOL
             tests.OK.Eq tests.OK.Comp tests.OK.ORing;
require tests.OK.Z as Int;

/* The integers of tests.OK.Z as an instance of ORing.

   tests.OK.Z is not opened: the notations + - * — ≤ < ≥ > used below are
   those of ORing, resolved by the typeclass mechanism to the operations of
   tests.OK.Z. */

instance symbol ℤ_ORing : ORing Int.int ≔
  mk_ORing (λ x y, Int.+ x y) (λ x y, Int.- x y) (λ x y, Int.* x y)
    (λ x, Int.— x) (λ x y, Int.≤ x y) (λ x y, Int.< x y) 0 1 (λ k, k)
    Int.+_com Int.+_assoc Int.+Z0 Int.-_same
    (λ x y, eq_refl (Int.- x y))
    Int.*_com Int.*_assoc Int.*_neutral Int.*_distr_l
    Int.≤_refl Int.≤_compat_add Int.<_compat_add
    (eq_refl 0) (eq_refl 1)
    (λ a b, eq_refl (Int.+ a b)) (λ a b, eq_refl (Int.* a b))
    (λ k h, h) (λ k h, h);
