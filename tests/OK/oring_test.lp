// tests.OK.List first: it opens tests.OK.Nat, whose operators on ℕ would
// otherwise hide those of tests.OK.ORing
require open tests.OK.List;
require open tests.OK.Prop tests.OK.Set tests.OK.ORing tests.OK.RingZ
             tests.OK.RingQ tests.OK.RingR;
require tests.OK.Z as Int;
require tests.OK.Q as Q;
require tests.OK.Real as Re;
require open tests.OK.oring_norm;

// A goal proved by applying the lemmas of tests.OK.oring_norm on the instance of ℤ
// of ORing (tests.OK.ZasORing)

symbol thm_refine (x y : Int.ℤ) : π (((2 * x + 3 * y) - y) - x - 2 * y - 1 * x ≤ 1) ≔
begin
  assume x y;
// the oring tactic builds the next refine call
  refine lia_le
         (x ⸬ y ⸬ □)
         (AbsSub (AbsSub (AbsSub (AbsSub (AbsAdd (AbsMul (AbsCst 2) (AbsVar _0))
                                                         (AbsMul (AbsCst 3) (AbsVar (_0 +1))))
                                                 (AbsVar (_0 +1)))
                                         (AbsVar _0))
                                 (AbsMul (AbsCst 2) (AbsVar (_0 +1))))
                         (AbsMul (AbsCst 1) (AbsVar _0)))
         (AbsCst 1)
         ⊤ᵢ
end;

// The tactic oring on the same instance

symbol thm (x y : Int.ℤ) : π (((2 * x + 3 * y) - y) - x - 2 * y < x * 1 + 1) ≔
begin
  assume x y;
  oring;
end;

symbol thm_le (x y : Int.ℤ) : π (((2 * x + 3 * y) - y) - x - 2 * y - 1 * x ≤ 1) ≔
begin
  assume x y; oring
end;

symbol thm_eq (x y : Int.ℤ) : π (2 * x + 2 * y - — x = 3 * x + y * 2) ≔
begin
  assume x y; oring
end;

symbol thm_ge (x y : Int.ℤ) : π (3 * x + 3 * y ≥ x + 2 * x + y * 3 - 5) ≔
begin
  assume x y; oring
end;

symbol thm_gt (x y : Int.ℤ) : π (x - (y - 2) > 1 + x - y) ≔
begin
  assume x y; oring
end;

// ofZ k is recognised as the constant k, also as a coefficient
symbol thm_ofZ (x y : Int.ℤ) : π (ofZ 2 * x + y - x * 2 ≤ y + ofZ 1) ≔
begin
  assume x y; oring
end;

// The tactic oring in an arbitrary ordered ring

symbol gen_le [R : Set] [r : ORing R] (x y : τ R) :
  π (ofZ 2 * x + ofZ 3 * y - y - x * ofZ 2 ≤ ofZ 2 * y + ofZ 1) ≔
begin
  assume R r x y; oring
end;

symbol gen_lt [R : Set] [r : ORing R] (x y : τ R) :
  π (x - (y - ofZ 2) > ofZ 1 + x - y) ≔
begin
  assume R r x y; oring
end;

symbol gen_eq [R : Set] [r : ORing R] (x y : τ R) :
  π (ofZ 2 * x + ofZ 2 * y - — x = ofZ 3 * x + y * ofZ 2) ≔
begin
  assume R r x y; oring
end;

// zero and one are recognised as constants

symbol gen_one [R : Set] [r : ORing R] (x : τ R) : π (x < x + one) ≔
begin
  assume R r x; oring
end;

symbol gen_zero_one [R : Set] [r : ORing R] (x y : τ R) :
  π (ofZ 2 * x + one + one - zero = x + (x + ofZ 2)) ≔
begin
  assume R r x y; oring
end;

symbol gen_ge [R : Set] [r : ORing R] (x : τ R) : π (x + one + one ≥ x - — one + zero) ≔
begin
  assume R r x; oring
end;

// The tactic oring on the instance of ℚ (tests.OK.QasORing)

symbol q_le (x y : τ Q.rat) : π (ofZ 2 * x + y - x ≤ x + y + one) ≔
begin
  assume x y; oring
end;

symbol q_eq (x : τ Q.rat) : π (x + half - ofZ 3 * half = x - ofZ 2 * half) ≔
begin
  assume x; oring
end;

symbol q_lt (x y : τ Q.rat) : π (x - y < x - y + ofZ 1 + zero) ≔
begin
  assume x y; oring
end;

// The tactic oring on the axiomatic reals (tests.OK.RealasORing)

symbol r_le (x y : τ Re.real) : π (ofZ 2 * x + y - x ≤ x + y + one) ≔
begin
  assume x y; oring
end;

symbol r_lt (x y : τ Re.real) : π (x - (y - ofZ 2) > one + x - y) ≔
begin
  assume x y; oring
end;

symbol r_eq (x c : τ Re.real) : π (x + c - ofZ 3 * c = x - ofZ 2 * c) ≔
begin
  assume x c; oring
end;

// Non-linear goals: associativity, commutativity and unit of *,
// distributivity of * over +

symbol nl_com (x y : Int.ℤ) : π (x * y = y * x) ≔
begin
  assume x y; oring
end;

symbol nl_assoc (x y z : Int.ℤ) : π ((x * y) * z = y * (z * x)) ≔
begin
  assume x y z; oring
end;

symbol nl_distr (x y z : Int.ℤ) : π (x * (y + z) - z * x = y * x) ≔
begin
  assume x y z; oring
end;

symbol nl_square (x y : Int.ℤ) :
  π ((x + y) * (x + y) = x * x + 2 * (x * y) + y * y) ≔
begin
  assume x y; oring
end;

symbol nl_diff_squares (x y : Int.ℤ) : π ((x - y) * (x + y) = x * x - y * y) ≔
begin
  assume x y; oring
end;

symbol nl_le (x y : Int.ℤ) : π (x * (y + 1) ≤ y * x + x + 1) ≔
begin
  assume x y; oring
end;

symbol nl_coeffs (x y : Int.ℤ) : π (2 * x * 3 * y = 6 * (y * x)) ≔
begin
  assume x y; oring
end;

symbol gen_cube [R : Set] [r : ORing R] (a b : τ R) :
  π ((a + b) * (a + b) * (a + b)
     = a * a * a + ofZ 3 * a * a * b + ofZ 3 * a * b * b + b * b * b) ≔
begin
  assume R r a b; oring
end;

symbol gen_gt [R : Set] [r : ORing R] (a b : τ R) :
  π ((a + one) * (b + one) > a * b + a + b) ≔
begin
  assume R r a b; oring
end;

symbol q_nl (x y : τ Q.rat) : π ((x + half) * y = half * y + y * x) ≔
begin
  assume x y; oring
end;

symbol r_nl (x y : τ Re.real) : π ((x - y) * (x - y) + ofZ 2 * x * y = x * x + y * y) ≔
begin
  assume x y; oring
end;

// Function applications are abstracted as variables

symbol f : Int.ℤ → Int.ℤ → Int.ℤ;
symbol fun_le (x y : Int.ℤ) : π (2 * (f x y) - f x y ≤ f x y + 1) ≔
begin
  assume x y; oring
end;

symbol fun_nl (x y : Int.ℤ) : π (f x y * (x + f y x) = x * f x y + f y x * f x y) ≔
begin
  assume x y; oring
end;

symbol fun_arg (x y : Int.ℤ) : π (f (x + y) y * 2 ≤ f (x + y) y + f (x + y) y) ≔
begin
  assume x y; oring
end;

symbol gen_fun [R : Set] [r : ORing R] (g : τ R → τ R) (x : τ R) :
  π (ofZ 2 * g x - g x ≤ g x + one) ≔
begin
  assume R r g x; oring
end;
