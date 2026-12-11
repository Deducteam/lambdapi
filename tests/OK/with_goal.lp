require open tests.OK.Prop tests.OK.Set tests.OK.FOL tests.OK.Univ
  tests.OK.Tactic;

constant symbol T: Set;
constant symbol P: τ T → Prop;

sequential symbol prove: Prop → Tactic;
rule prove (@∀ $T $P) ↪ #assume "x" (λ x: τ $T, prove ($P x))
with prove ($P ⇒ $Q) ↪ #assume "h" (λ h: π $P, prove $Q)
with prove _ ↪ #assumption;

symbol test : Π x,  π (P x) → π (P x) ≔
begin
  eval #with_goal (λ g, #set "g1" g & prove g);
end;
