require open tests.OK.Z tests.OK.Prop tests.OK.Univ tests.OK.String;
require tests.OK.ZAbs;

builtin "zint" ≔ ℤ;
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
