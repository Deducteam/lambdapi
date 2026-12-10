require open tests.OK.Z tests.OK.Prop tests.OK.Eq tests.OK.Univ tests.OK.String;
require tests.OK.ZAbs tests.OK.lia;
require open tests.OK.Tactic;

symbol lhs: Prop → ℤ;
rule lhs ($l ≤ _ ⇒ _) ↪ $l;

symbol rhs: Prop → ℤ;
rule rhs (_ ≤ $r ⇒ _) ↪ $r;

// rationally satisfiable (x = 1/2), refuted by rounding
symbol parity (x: ℤ): π (1 ≤ 2 * x) → π (2 * x ≤ 1) → π ⊥ ≔
begin
  assume x h1 h2;
  lia_find;
  change (π (_ ⇒ ⊥));
  rewrite .[l in l ≤ _] tests.OK.ZAbs.⇓⇑;
  refine (λ x:π ⊥,x);
end;

// equalities: 2x - 3y = 1, y = 0
symbol mix (x y: ℤ): π (2 * x - 3 * y = 1) → π (y = 0) → π ⊥ ≔
begin
  assume x y h1 h2;
  lia_find;
  change (π (_ ⇒ ⊥));
  rewrite .[l in l ≤ _] tests.OK.ZAbs.⇓⇑;
  refine (λ x:π ⊥,x);
end;

// no coefficient ±1: change of variables
symbol bezout (x y: ℤ):
  π (3 * x + 5 * y = 1) → π (0 ≤ x) → π (x ≤ 1) → π (0 ≤ y) → π (y ≤ 1) → π ⊥ ≔
begin
  assume x y h1 h2 h3 h4 h5;
  lia_find;
  change (π (_ ⇒ ⊥));
  rewrite .[l in l ≤ _] tests.OK.ZAbs.⇓⇑;
  refine (λ x:π ⊥,x);
end;

// gcd of an equality does not divide its constant
symbol gcd_eq (x y: ℤ): π (6 * x + 10 * y = 1) → π ⊥ ≔
begin
  assume x y h1;
  lia_find;
  change (π (_ ⇒ ⊥));
  rewrite .[l in l ≤ _] tests.OK.ZAbs.⇓⇑;
  refine (λ x:π ⊥,x);
end;

// chain of equalities
symbol chain (x y z: ℤ): π (x = y) → π (y = z) → π (x < z) → π ⊥ ≔
begin
  assume x y z h1 h2 h3;
  lia_find;
  change (π (_ ⇒ ⊥));
  rewrite .[l in l ≤ _] tests.OK.ZAbs.⇓⇑;
  refine (λ x:π ⊥,x);
end;

symbol test (x y: ℤ): π ((3 * x - x * 2) + y + 76 - 76 ≤ — x + 12 + y) → π (29 < 3 * x) → π ⊥ ≔
begin
  assume x y h1 h2;
  lia_find;
  change (π (_ ⇒ ⊥));
  rewrite .[l in l ≤ _] tests.OK.ZAbs.⇓⇑;
  refine (λ x:π ⊥,x);
end;

// negations of arithmetic constraints
symbol neg_le (x y: ℤ): π (¬ (x ≤ y)) → π (x ≤ y + 1) → π (¬ (x > y + 1 - 1)) → π ⊥ ≔
begin
  assume x y h1 h2 h3;
  lia_find;
  change (π (_ ⇒ ⊥));
  rewrite .[l in l ≤ _] tests.OK.ZAbs.⇓⇑;
  refine (λ x:π ⊥,x);
end;

// x = y is deduced from the two negations
symbol neg_lt_ge (x y: ℤ): π (¬ (x < y)) → π (¬ (x ≥ y + 1)) → π (2 * y + 1 ≤ 2 * x) → π ⊥ ≔
begin
  assume x y h1 h2 h3;
  lia_find;
  change (π (_ ⇒ ⊥));
  rewrite .[l in l ≤ _] tests.OK.ZAbs.⇓⇑;
  refine (λ x:π ⊥,x);
end;

// negation written as an implication to ⊥
symbol neg_imp (x: ℤ): π ((x ≤ 0) ⇒ ⊥) → π (x < 1) → π ⊥ ≔
begin
  assume x h1 h2;
  lia_find;
  change (π (_ ⇒ ⊥));
  rewrite .[l in l ≤ _] tests.OK.ZAbs.⇓⇑;
  refine (λ x:π ⊥,x);
end;
