require open tests.OK.Tactic;

symbol A : Prop;
symbol B ≔ A;
symbol b:π B;

symbol l:π A ≔
begin
  eval #change B;
  refine b;
end;
