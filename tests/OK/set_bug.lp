// The tactic set must solve the typeclass constraints of its argument,
// including when the context contains local definitions.

constant symbol Set : TYPE;
injective symbol τ : Set → TYPE;
constant symbol nat : Set;
constant symbol zero : τ nat;

typeclass symbol Pointed : Set → TYPE;
constant instance symbol nat_pointed : Pointed nat;

symbol point [a : Set] [p : Pointed a] : τ a → τ a;

// The goal Pointed nat used to be left to the user.
symbol test_set : τ nat ≔
begin
  set x ≔ point zero;
  refine x
end;

// Instances were not found in a context with a local definition.
symbol test_set_set : τ nat ≔
begin
  set x ≔ point zero;
  set y ≔ point x;
  refine y
end;

symbol test_set_refine : τ nat ≔
begin
  set x ≔ zero;
  refine point x
end;
