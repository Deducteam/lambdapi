// Additional lemmas for the lia tactic with equalities (lia_optim2).
require open tests.OK.Z tests.OK.Prop tests.OK.Eq tests.OK.Set tests.OK.Bool
  tests.OK.Comp;

builtin "zint" ≔ ℤ;
builtin "zint_set" ≔ int; // ℤ as a Set
builtin "z0" ≔ Z0;
builtin "z1" ≔ _1;
builtin "zle" ≔ ≤;
builtin "zlt" ≔ <;
builtin "zge" ≔ ≥;
builtin "zgt" ≔ >;
builtin "zadd" ≔ +;
builtin "zsub" ≔ -;
builtin "zmul" ≔ *;
builtin "zopp" ≔ —;

opaque symbol zge2le (x y: ℤ): π (x ≥ y) → π (y ≤ x) ≔
  begin assume x y h; refine ∧ₑ₁ (≥_≤ x y) h; end;
opaque symbol zgt2le (x y: ℤ): π (x > y) → π (y + 1 ≤ x) ≔
  begin assume x y h; refine succ_<_≤ y x _; refine ∧ₑ₂ (<_> y x) h;
  end;
opaque symbol zle_scale (k:ℤ):
  π (Z0 ≤ k) → Π (x y: ℤ), π (x ≤ y) → π (k * x ≤ k * y) ≔
begin assume k h1 x y h2; refine ≤_compat_mul_pos_swap x y k h1 h2; end;

builtin "zlt2le" ≔ succ_<_≤; // x < y ⇒ x+1 ≤ y
builtin "zge2le" ≔ zge2le; // x ≥ y ⇒ y ≤ x
builtin "zgt2le" ≔ zgt2le; // x > y ⇒ y + 1 ≤ x
builtin "zle_scale" ≔ zle_scale; // 0 ≤ k ∧ x ≤ y ⇒ k*x ≤ k*y
builtin "zle_add2" ≔ ≤_compat_add2; // x1 ≤ y1 ∧ x2 ≤ y2 ⇒ x1+x2 ≤ y1+y2
builtin "zle_sub" ≔ ≤_sub_≤; // x ≤ y ⇒ x - y ≤ 0
builtin "⊤" ≔ ⊤;
builtin "⊤ᵢ" ≔ ⊤ᵢ;

opaque symbol zeq2le (x y: ℤ): π (x = y) → π (x ≤ y) ≔
begin assume x y h; refine =_≤ x y h end;

opaque symbol zeq2ge (x y: ℤ): π (x = y) → π (y ≤ x) ≔
begin assume x y h; refine =_≤ y x (eq_sym h) end;

builtin "zeq2le" ≔ zeq2le; // x = y ⇒ x ≤ y
builtin "zeq2ge" ≔ zeq2ge; // x = y ⇒ y ≤ x

// negations of arithmetic constraints

opaque symbol znlt x y : π (¬ (x < y) ⇒ x ≥ y) ≔
begin
  assume x y;
  refine ind_Comp (λ c, ¬ (istrue (isLt c)) ⇒ istrue (isGe c)) _ _ _ (x ≐ y)
  { assume h; refine ⊤ᵢ }
  { assume h; refine h ⊤ᵢ }
  { assume h; refine ⊤ᵢ }
end;

opaque symbol zngt x y : π (¬ (x > y) ⇒ x ≤ y) ≔
begin
  assume x y;
  refine ind_Comp (λ c, ¬ (istrue (isGt c)) ⇒ istrue (isLe c)) _ _ _ (x ≐ y)
  { assume h; refine ⊤ᵢ }
  { assume h; refine ⊤ᵢ }
  { assume h; refine h ⊤ᵢ }
end;

opaque symbol znle (x y: ℤ): π (¬ (x ≤ y)) → π (y + 1 ≤ x) ≔
begin assume x y h; refine zgt2le x y (¬_≤_> x y h) end;

opaque symbol znge (x y: ℤ): π (¬ (x ≥ y)) → π (x + 1 ≤ y) ≔
begin assume x y h; refine succ_<_≤ x y (¬_≥_< x y h) end;

builtin "znle" ≔ znle; // ¬ (x ≤ y) ⇒ y + 1 ≤ x
builtin "znlt" ≔ znlt; // ¬ (x < y) ⇒ y ≤ x
builtin "znge" ≔ znge; // ¬ (x ≥ y) ⇒ x + 1 ≤ y
builtin "zngt" ≔ zngt; // ¬ (x > y) ⇒ x ≤ y


require open tests.OK.ZAbs;
// e ≤ 0 ⇒ ⇓(⇑ e) ≤ 0 : the result type is convertible with any
// f ≤ 0 such that ⇑ e and ⇑ f have the same normal form.
opaque symbol zle_norm (e: ℤ): π (e ≤ 0) → π (⇓ (⇑ e) ≤ 0) ≔
begin
  assume e h; rewrite left ⇓⇑ e; refine h;
end;

// Rounding: 0 < k, 0 < r, r + k*a ≤ 0 ⇒ a + 1 ≤ 0.
// No division nor gcd: k, r and a are given by the solver.
opaque symbol zle_round (k r a: ℤ):
  π (Z0 < k) → π (Z0 < r) → π (⇓ (⇑ (r + k * a)) ≤ 0) → π (a + 1 ≤ 0) ≔
begin
  assume k r a hk hr h;
  have h1: π (r + k * a ≤ 0) { rewrite ⇓⇑ (r + k * a); refine h };
  have h2: π (Z0 + k * a < r + k * a) {
    refine <_compat_add Z0 r (k * a) hr };
  have h3: π (k * a < 0) { refine <_trans_1 (k * a) (r + k * a) 0 h2 h1 };
  have h4: π (a * k < Z0 * k) { rewrite *_com a k; refine h3 };
  have h5: π (a < 0) { refine ∧ₑ₂ (<_compat_mul_pos k hk a Z0) h4 };
  refine succ_<_≤ a 0 h5;
end;

builtin "zle_norm" ≔ zle_norm;
builtin "zle_round" ≔ zle_round;
