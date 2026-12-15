require open tests.OK.Prop tests.OK.Set tests.OK.ORing tests.OK.ZasORing
             tests.OK.QasORing tests.OK.RealasORing;
require tests.OK.Z as Int;
require tests.OK.Q as Q;
require tests.OK.Real as Re;
require open tests.OK.lia;

// A goal proved by applying the lemmas of tests.OK.lia on the instance of ℤ
// of ORing (tests.OK.ZasORing)

symbol thm_refine (x y : Int.ℤ) : π (((2 * x + 3 * y) - y) - x - 2 * y - 1 * x ≤ 1) ≔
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

// The tactic lia_simpl on the same instance

symbol thm (x y : Int.ℤ) : π (((2 * x + 3 * y) - y) - x - 2 * y < x * 1 + 1) ≔
begin
  assume x y;
  lia_simpl;
end;

symbol thm_le (x y : Int.ℤ) : π (((2 * x + 3 * y) - y) - x - 2 * y - 1 * x ≤ 1) ≔
begin
  assume x y; lia_simpl
end;

symbol thm_eq (x y : Int.ℤ) : π (2 * x + 2 * y - — x = 3 * x + y * 2) ≔
begin
  assume x y; lia_simpl
end;

symbol thm_ge (x y : Int.ℤ) : π (3 * x + 3 * y ≥ x + 2 * x + y * 3 - 5) ≔
begin
  assume x y; lia_simpl
end;

symbol thm_gt (x y : Int.ℤ) : π (x - (y - 2) > 1 + x - y) ≔
begin
  assume x y; lia_simpl
end;

// ofZ k is recognised as the constant k, also as a coefficient
symbol thm_ofZ (x y : Int.ℤ) : π (ofZ 2 * x + y - x * 2 ≤ y + ofZ 1) ≔
begin
  assume x y; lia_simpl
end;

// The tactic lia_simpl in an arbitrary ordered ring

symbol gen_le [R : Set] [r : ORing R] (x y : τ R) :
  π (ofZ 2 * x + ofZ 3 * y - y - x * ofZ 2 ≤ ofZ 2 * y + ofZ 1) ≔
begin
  assume R r x y; lia_simpl
end;

symbol gen_lt [R : Set] [r : ORing R] (x y : τ R) :
  π (x - (y - ofZ 2) > ofZ 1 + x - y) ≔
begin
  assume R r x y; lia_simpl
end;

symbol gen_eq [R : Set] [r : ORing R] (x y : τ R) :
  π (ofZ 2 * x + ofZ 2 * y - — x = ofZ 3 * x + y * ofZ 2) ≔
begin
  assume R r x y; lia_simpl
end;

// zero and one are recognised as constants

symbol gen_one [R : Set] [r : ORing R] (x : τ R) : π (x < x + one) ≔
begin
  assume R r x; lia_simpl
end;

symbol gen_zero_one [R : Set] [r : ORing R] (x y : τ R) :
  π (ofZ 2 * x + one + one - zero = x + (x + ofZ 2)) ≔
begin
  assume R r x y; lia_simpl
end;

symbol gen_ge [R : Set] [r : ORing R] (x : τ R) : π (x + one + one ≥ x - — one + zero) ≔
begin
  assume R r x; lia_simpl
end;

// The tactic lia_simpl on the instance of ℚ (tests.OK.QasORing)

symbol q_le (x y : τ Q.rat) : π (ofZ 2 * x + y - x ≤ x + y + one) ≔
begin
  assume x y; lia_simpl
end;

symbol q_eq (x : τ Q.rat) : π (x + half - ofZ 3 * half = x - ofZ 2 * half) ≔
begin
  assume x; lia_simpl
end;

symbol q_lt (x y : τ Q.rat) : π (x - y < x - y + ofZ 1 + zero) ≔
begin
  assume x y; lia_simpl
end;

// The tactic lia_simpl on the axiomatic reals (tests.OK.RealasORing)

symbol r_le (x y : τ Re.real) : π (ofZ 2 * x + y - x ≤ x + y + one) ≔
begin
  assume x y; lia_simpl
end;

symbol r_lt (x y : τ Re.real) : π (x - (y - ofZ 2) > one + x - y) ≔
begin
  assume x y; lia_simpl
end;

symbol r_eq (x c : τ Re.real) : π (x + c - ofZ 3 * c = x - ofZ 2 * c) ≔
begin
  assume x c; lia_simpl
end;
