require open tests.OK.Prop tests.OK.Set tests.OK.ORing tests.OK.ZasORing;
require tests.OK.Z as Int;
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
