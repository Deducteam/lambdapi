require open tests.OK.Prop tests.OK.Set tests.OK.Univ tests.OK.Tactic;

constant symbol T: Set;
constant symbol T': Set;
constant symbol P: τ T → τ T' → Prop;

symbol x : τ T;
symbol e : τ T';
symbol pr x: π (P x e);

symbol test x: π (P x e) ≔
begin
  eval (#assume "e" (λ e', #apply (pr e')));
end;
