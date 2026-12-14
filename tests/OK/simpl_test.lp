require open tests.OK.Univ tests.OK.Prop tests.OK.Z;
require tests.OK.lia;

symbol thm x y: π (((2 * x + 3 * y) - y) - x - 2 * y < x * 1 + 1) ≔
begin
  assume x y;
  lia_simpl;
end;
