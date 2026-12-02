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

symbol zlt2le (x y: ℤ): π (x < y) → π (x + 1 ≤ y);
symbol zge2le (x y: ℤ): π (x ≥ y) → π (y ≤ x);
symbol zgt2le (x y: ℤ): π (x > y) → π (y + 1 ≤ x);
symbol zle_scale (k:ℤ): π (Z0 ≤ k) → Π (x y: ℤ), π (x ≤ y) → π (k * x ≤ k * y);
symbol zle_add2 (x1 y1 x2 y2: ℤ): π (x1 ≤ y1) → π (x2 ≤ y2) → π (x1 + x2 ≤ y1 + y2);
symbol zle_sub (x y: ℤ): π (x ≤ y) → π (x - y ≤ 0);

builtin "zlt2le" ≔ zlt2le;
builtin "zge2le" ≔ zge2le;
builtin "zgt2le" ≔ zgt2le;
builtin "zle_scale" ≔ zle_scale;
builtin "zle_add2" ≔ zle_add2;
builtin "zle_sub" ≔ zle_sub;
builtin "⊤" ≔ ⊤;
builtin "⊤ᵢ" ≔ ⊤ᵢ;

symbol test (x y: ℤ): π ((3 * x - x * 2) + y ≤ — x + 12 + y) → π (29 < 3 * x) → π ⊥ ≔
begin
  assume x y h1 h2;
  lia_find;
  change (π (_ ⇒ ⊥));
  rewrite .[l in l ≤ _] tests.OK.ZAbs.⇓⇑;
  refine (λ x:π ⊥,x);
end;
