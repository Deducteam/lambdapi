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

opaque symbol zlt2le (x y: ℤ): π (x < y) → π (x + 1 ≤ y) ≔
  begin refine succ_<_≤; end;
opaque symbol zge2le (x y: ℤ): π (x ≥ y) → π (y ≤ x) ≔
  begin assume x y h; refine ∧ₑ₁ (≥_≤ x y) h; end;
opaque symbol zgt2le (x y: ℤ): π (x > y) → π (y + 1 ≤ x) ≔
  begin assume x y h; refine succ_<_≤ y x _; refine ∧ₑ₂ (<_> y x) h;
  end;
opaque symbol zle_scale (k:ℤ): 
  π (Z0 ≤ k) → Π (x y: ℤ), π (x ≤ y) → π (k * x ≤ k * y) ≔
begin assume k h1 x y h2; refine ≤_compat_mul_pos_swap x y k h1 h2; end;
opaque symbol zle_add2 (x1 y1 x2 y2: ℤ): 
  π (x1 ≤ y1) → π (x2 ≤ y2) → π (x1 + x2 ≤ y1 + y2) ≔
begin refine ≤_compat_add2; end;
opaque symbol zle_sub (x y: ℤ): π (x ≤ y) → π (x - y ≤ 0) ≔
begin refine ≤_sub_≤; end;

builtin "zlt2le" ≔ zlt2le;
builtin "zge2le" ≔ zge2le;
builtin "zgt2le" ≔ zgt2le;
builtin "zle_scale" ≔ zle_scale;
builtin "zle_add2" ≔ zle_add2;
builtin "zle_sub" ≔ zle_sub;
builtin "⊤" ≔ ⊤;
builtin "⊤ᵢ" ≔ ⊤ᵢ;
