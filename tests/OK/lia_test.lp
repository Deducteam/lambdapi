require open tests.OK.Z tests.OK.Prop tests.OK.Univ tests.OK.String;
require tests.OK.ZAbs tests.OK.lia;

symbol test (x y: ℤ): π ((3 * x - x * 2) + y + 76 - 76 ≤ — x + 12 + y) → π (29 < 3 * x) → π ⊥ ≔
begin
  assume x y h1 h2;
  lia_find;
  change (π (_ ⇒ ⊥));
  rewrite .[l in l ≤ _] tests.OK.ZAbs.⇓⇑;
  refine (λ x:π ⊥,x);
end;
