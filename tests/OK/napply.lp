require open tests.OK.Tactic;

symbol p1: TYPE;
symbol p2: TYPE;
symbol p3: TYPE;

symbol axm: p1 → p2 → p3;

opaque symbol thm: p1 → p2 → p3 ≔
begin
  assume h1;
  napply axm; // apply does not expect "→" in the goal
  refine h1;
end;

symbol thm': p1 → p2 → p3 ≔
begin
  assume h1;
  eval #napply "" axm; // default strategy
  refine h1;
end;

symbol thm'': p1 → p2 → p3 ≔
begin
  assume h1;
  eval #napply "1" axm; // adds one argument
  refine h1;
end;
