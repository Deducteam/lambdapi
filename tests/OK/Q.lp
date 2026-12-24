/*
  ℚ as a quotient type (tests.OK.Quotient). A fraction is a pair `n ‚ d` of
  a numerator n : ℤ and a denominator d : ℙ, and two fractions are the same
  rational when they cross-multiply to the same integer:
    n₁/d₁ = n₂/d₂   iff   n₁ * d₂ = n₂ * d₁.

  This file only defines the operations and proves the properties needed to
  make ℚ an instance of ORing (tests.OK.QasORing). The operations are defined
  by rules on the classes, without reducing their result (no gcd is needed:
  the equality is that of the quotient); the lemmas *_compat show that they
  respect ≅.
*/

require open tests.OK.Bool tests.OK.Prop tests.OK.Prod
             tests.OK.Quotient tests.OK.Comp;

require tests.OK.Pos as Pos;
require tests.OK.Z as Z;

symbol ≅ (x y: τ (Z.int × Pos.pos)) ≔ 
  (x ₁) Z.* Z.Zpos (y ₂) = (y ₁) Z.* Z.Zpos (x ₂);

notation ≅ infix 10;

opaque symbol ≅_refl x : π (x ≅ x) ≔
begin
  assume x; reflexivity
end;

opaque symbol ≅_sym x y : π (x ≅ y) → π (y ≅ x) ≔
begin
  assume x y h; symmetry; refine h
end;

opaque symbol ≅_trans x y z : π (x ≅ y) → π (y ≅ z) → π (x ≅ z) ≔
begin
  induction; assume a p; induction; assume b q; induction; assume c r;
  change π (a Z.* Z.Zpos q = b Z.* Z.Zpos p) → π (b Z.* Z.Zpos r = c Z.* Z.Zpos q) → π (a Z.* Z.Zpos r = c Z.* Z.Zpos p);
  assume hab hbc;
  refine Z.*_reg_r (a Z.* Z.Zpos r) (c Z.* Z.Zpos p) (Z.Zpos q) (Z.Zpos≠Z0 q) _;
  rewrite Z.*_assoc a (Z.Zpos r) (Z.Zpos q);
  rewrite Z.*_com (Z.Zpos r) (Z.Zpos q);
  rewrite left Z.*_assoc a (Z.Zpos q) (Z.Zpos r);
  rewrite hab;
  rewrite Z.*_assoc b (Z.Zpos p) (Z.Zpos r);
  rewrite Z.*_com (Z.Zpos p) (Z.Zpos r);
  rewrite left Z.*_assoc b (Z.Zpos r) (Z.Zpos p);
  rewrite hbc;
  rewrite Z.*_assoc c (Z.Zpos q) (Z.Zpos p);
  rewrite Z.*_assoc c (Z.Zpos p) (Z.Zpos q);
  rewrite Z.*_com (Z.Zpos q) (Z.Zpos p);
  reflexivity
end;

symbol rat : Set ≔ (Z.int × Pos.pos) ⫽ (≅);
symbol ℚ : TYPE ≔ τ rat;

// The rational n/d, for a positive denominator d.
symbol / (n : Z.ℤ) (d : Pos.ℙ) : ℚ ≔ class (≅) (n ‚ d); notation / infix right 30;

symbol 0⫽1 : ℚ ≔ 0 / Pos.H;
symbol 1⫽1 : ℚ ≔ 1 / Pos.H;

symbol inj_z (x : Z.ℤ) : ℚ ≔ x / Pos.H;

/* ------------------------------------------------------------------------
   Operations on ℚ
   ------------------------------------------------------------------------ */

symbol + : ℚ → ℚ → ℚ; notation + infix right 20;
rule (cl $x) + (cl $y) ↪ class (≅) ((($x ₁) Z.* Z.Zpos ($y ₂) Z.+ ($y ₁) Z.* Z.Zpos ($x ₂)) ‚ Pos.mul ($x ₂) ($y ₂));

symbol * : ℚ → ℚ → ℚ; notation * infix right 22;
rule (cl $x) * (cl $y) ↪ class (≅) ((($x ₁) Z.* ($y ₁)) ‚ Pos.mul ($x ₂) ($y ₂));

symbol — : ℚ → ℚ; notation — prefix 24;
rule — (cl $x) ↪ class (≅) ((Z.— ($x ₁)) ‚ ($x ₂));

symbol - (x y : ℚ) : ℚ ≔ x + — y; notation - infix left 20;

symbol ≐ : ℚ → ℚ → Comp; notation ≐ infix 10;
rule (cl $x) ≐ (cl $y) ↪ ($x ₁) Z.* Z.Zpos ($y ₂) Z.≐ ($y ₁) Z.* Z.Zpos ($x ₂);

opaque symbol +_compat x x' : π (x ≅ x') → Π y y', π (y ≅ y') →
  π (cl x + cl y = cl x' + cl y') ≔
begin
  induction; assume a p; induction; assume a' p' rx;
  induction; assume b q; induction; assume b' q' ry;
  have hx : π (a Z.* Z.Zpos p' = a' Z.* Z.Zpos p) { refine rx };
  have hy : π (b Z.* Z.Zpos q' = b' Z.* Z.Zpos q) { refine ry };
  apply sound;
  change π ((a Z.* Z.Zpos q Z.+ b Z.* Z.Zpos p) Z.* (Z.Zpos p' Z.* Z.Zpos q')
            = (a' Z.* Z.Zpos q' Z.+ b' Z.* Z.Zpos p') Z.* (Z.Zpos p Z.* Z.Zpos q));
  rewrite Z.*_distr_r (a Z.* Z.Zpos q) (b Z.* Z.Zpos p) (Z.Zpos p' Z.* Z.Zpos q');
  rewrite Z.*_distr_r (a' Z.* Z.Zpos q') (b' Z.* Z.Zpos p') (Z.Zpos p Z.* Z.Zpos q);
  rewrite Z.*_swap a (Z.Zpos q) (Z.Zpos p') (Z.Zpos q');
  rewrite Z.*_com (Z.Zpos p') (Z.Zpos q');
  rewrite Z.*_swap b (Z.Zpos p) (Z.Zpos q') (Z.Zpos p');
  rewrite Z.*_swap a' (Z.Zpos q') (Z.Zpos p) (Z.Zpos q);
  rewrite Z.*_com (Z.Zpos q') (Z.Zpos q);
  rewrite Z.*_com (Z.Zpos p) (Z.Zpos q);
  rewrite Z.*_swap b' (Z.Zpos p') (Z.Zpos q) (Z.Zpos p);
  rewrite Z.*_com (Z.Zpos p') (Z.Zpos p);
  rewrite hx; rewrite hy; reflexivity
end;

opaque symbol *_compat x x' : π (x ≅ x') → Π y y', π (y ≅ y') →
  π (cl x * cl y = cl x' * cl y') ≔
begin
  induction; assume a p; induction; assume a' p' rx;
  induction; assume b q; induction; assume b' q' ry;
  have hx : π (a Z.* Z.Zpos p' = a' Z.* Z.Zpos p) { refine rx };
  have hy : π (b Z.* Z.Zpos q' = b' Z.* Z.Zpos q) { refine ry };
  apply sound;
  change π ((a Z.* b) Z.* (Z.Zpos p' Z.* Z.Zpos q') = (a' Z.* b') Z.* (Z.Zpos p Z.* Z.Zpos q));
  rewrite Z.*_swap a b (Z.Zpos p') (Z.Zpos q');
  rewrite Z.*_swap a' b' (Z.Zpos p) (Z.Zpos q);
  rewrite hx; rewrite hy; reflexivity
end;

opaque symbol —_compat x x' : π (x ≅ x') → π (— cl x = — cl x') ≔
begin
  induction; assume a p; induction; assume a' p' rx;
  have hx : π (a Z.* Z.Zpos p' = a' Z.* Z.Zpos p) { refine rx };
  apply sound;
  change π ((Z.— a) Z.* Z.Zpos p' = (Z.— a') Z.* Z.Zpos p);
  rewrite left Z.neg_mul_l a (Z.Zpos p');
  rewrite left Z.neg_mul_l a' (Z.Zpos p);
  rewrite hx; reflexivity
end;

opaque symbol ≐_compat x x' : π (x ≅ x') → Π y y', π (y ≅ y') →
  π ((cl x ≐ cl y) = (cl x' ≐ cl y')) ≔
begin
  induction; assume a p; induction; assume a' p' rx;
  induction; assume b q; induction; assume b' q' ry;
  have hx : π (a Z.* Z.Zpos p' = a' Z.* Z.Zpos p) { refine rx };
  have hy : π (b Z.* Z.Zpos q' = b' Z.* Z.Zpos q) { refine ry };
  change π ((a Z.* Z.Zpos q Z.≐ b Z.* Z.Zpos p) = (a' Z.* Z.Zpos q' Z.≐ b' Z.* Z.Zpos p'));
  rewrite Z.≐_compat_mul (a Z.* Z.Zpos q) (b Z.* Z.Zpos p) (Pos.mul p' q');
  rewrite Z.≐_compat_mul (a' Z.* Z.Zpos q') (b' Z.* Z.Zpos p') (Pos.mul p q);
  change π (((a Z.* Z.Zpos q) Z.* (Z.Zpos p' Z.* Z.Zpos q') Z.≐ (b Z.* Z.Zpos p) Z.* (Z.Zpos p' Z.* Z.Zpos q'))
          = ((a' Z.* Z.Zpos q') Z.* (Z.Zpos p Z.* Z.Zpos q) Z.≐ (b' Z.* Z.Zpos p') Z.* (Z.Zpos p Z.* Z.Zpos q)));
  rewrite Z.*_swap a (Z.Zpos q) (Z.Zpos p') (Z.Zpos q');
  rewrite Z.*_com (Z.Zpos p') (Z.Zpos q');
  rewrite Z.*_swap b (Z.Zpos p) (Z.Zpos q') (Z.Zpos p');
  rewrite Z.*_swap a' (Z.Zpos q') (Z.Zpos p) (Z.Zpos q);
  rewrite Z.*_com (Z.Zpos q') (Z.Zpos q);
  rewrite Z.*_com (Z.Zpos p) (Z.Zpos q);
  rewrite Z.*_swap b' (Z.Zpos p') (Z.Zpos q) (Z.Zpos p);
  rewrite Z.*_com (Z.Zpos p') (Z.Zpos p);
  rewrite hx; rewrite hy; reflexivity
end;

// Comparison operators, from ≐ (as in tests.OK.Z). x/p ≤ y/q compares
// x * q with y * p, so they need no compatibility lemma of their own: ≐
// already computes on the classes.

symbol ≤ x y ≔ istrue (isLe (x ≐ y));
notation ≤ infix 10;

symbol < x y ≔ istrue (isLt (x ≐ y));
notation < infix 10;

// Ring laws

opaque symbol +_com (x y : τ rat) : π (x + y = y + x) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  change π (class (≅) ((a Z.* Z.Zpos q Z.+ b Z.* Z.Zpos p) ‚ Pos.mul p q)
            = class (≅) ((b Z.* Z.Zpos p Z.+ a Z.* Z.Zpos q) ‚ Pos.mul q p));
  rewrite Z.+_com (a Z.* Z.Zpos q) (b Z.* Z.Zpos p);
  rewrite Pos.mul_com p q;
  reflexivity
end;

opaque symbol +_assoc (x y z : τ rat) : π ((x + y) + z = x + (y + z)) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  induction; induction; assume c r;
  change π (class (≅) (((a Z.* Z.Zpos q Z.+ b Z.* Z.Zpos p) Z.* Z.Zpos r Z.+ c Z.* (Z.Zpos p Z.* Z.Zpos q)) ‚ Pos.mul (Pos.mul p q) r)
            = class (≅) ((a Z.* (Z.Zpos q Z.* Z.Zpos r) Z.+ (b Z.* Z.Zpos r Z.+ c Z.* Z.Zpos q) Z.* Z.Zpos p) ‚ Pos.mul p (Pos.mul q r)));
  rewrite Pos.mul_assoc p q r;
  rewrite Z.*_distr_r (a Z.* Z.Zpos q) (b Z.* Z.Zpos p) (Z.Zpos r);
  rewrite Z.+_assoc ((a Z.* Z.Zpos q) Z.* Z.Zpos r) ((b Z.* Z.Zpos p) Z.* Z.Zpos r) (c Z.* (Z.Zpos p Z.* Z.Zpos q));
  rewrite Z.*_distr_r (b Z.* Z.Zpos r) (c Z.* Z.Zpos q) (Z.Zpos p);
  rewrite Z.*_assoc a (Z.Zpos q) (Z.Zpos r);
  rewrite Z.*_assoc b (Z.Zpos p) (Z.Zpos r);
  rewrite Z.*_assoc b (Z.Zpos r) (Z.Zpos p);
  rewrite Z.*_com (Z.Zpos r) (Z.Zpos p);
  rewrite Z.*_assoc c (Z.Zpos q) (Z.Zpos p);
  rewrite Z.*_com (Z.Zpos q) (Z.Zpos p);
  reflexivity
end;

opaque symbol +_neutral_l (x : τ rat) : π (0⫽1 + x = x) ≔
begin
  induction; induction; assume a p;
  change π (class (≅) ((a Z.* Z.Zpos Pos.H) ‚ p) = class (≅) (a ‚ p));
  rewrite Z.*_neutral a; reflexivity
end;

opaque symbol +_neutral_r (x : τ rat) : π (x + 0⫽1 = x) ≔
begin
  assume x; rewrite +_com x 0⫽1; refine +_neutral_l x
end;

opaque symbol +_opp_r (x : τ rat) : π (x + (— x) = 0⫽1) ≔
begin
  induction; induction; assume a p; apply sound;
  change π ((a Z.* Z.Zpos p Z.+ (Z.— a) Z.* Z.Zpos p) Z.* Z.Zpos Pos.H = Z.Z0);
  rewrite left Z.neg_mul_l a (Z.Zpos p);
  rewrite Z.-_same (a Z.* Z.Zpos p);
  reflexivity
end;

opaque symbol *_com (x y : τ rat) : π (x * y = y * x) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  change π (class (≅) ((a Z.* b) ‚ Pos.mul p q) = class (≅) ((b Z.* a) ‚ Pos.mul q p));
  rewrite Z.*_com a b; rewrite Pos.mul_com p q; reflexivity
end;

opaque symbol *_assoc (x y z : τ rat) : π ((x * y) * z = x * (y * z)) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  induction; induction; assume c r;
  change π (class (≅) (((a Z.* b) Z.* c) ‚ Pos.mul (Pos.mul p q) r)
            = class (≅) ((a Z.* (b Z.* c)) ‚ Pos.mul p (Pos.mul q r)));
  rewrite Z.*_assoc a b c; rewrite Pos.mul_assoc p q r; reflexivity
end;

opaque symbol *_neutral_r (x : τ rat) : π (x * 1⫽1 = x) ≔
begin
  induction; induction; assume a p;
  change π (class (≅) ((a Z.* Z.Zpos Pos.H) ‚ Pos.mul p Pos.H) = class (≅) (a ‚ p));
  rewrite Z.*_neutral a; rewrite Pos.mul_H_right p; reflexivity
end;

opaque symbol distr*+ (x y z : τ rat) : π (x * (y + z) = x * y + x * z) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  induction; induction; assume c r;
  apply sound;
  change π ((a Z.* (b Z.* Z.Zpos r Z.+ c Z.* Z.Zpos q)) Z.* ((Z.Zpos p Z.* Z.Zpos q) Z.* (Z.Zpos p Z.* Z.Zpos r))
            = ((a Z.* b) Z.* (Z.Zpos p Z.* Z.Zpos r) Z.+ (a Z.* c) Z.* (Z.Zpos p Z.* Z.Zpos q)) Z.* (Z.Zpos p Z.* (Z.Zpos q Z.* Z.Zpos r)));
  rewrite Z.*_com (a Z.* b) (Z.Zpos p Z.* Z.Zpos r);
  rewrite Z.*_assoc (Z.Zpos p) (Z.Zpos r) (a Z.* b);
  rewrite Z.*_com (Z.Zpos r) (a Z.* b);
  rewrite Z.*_assoc a b (Z.Zpos r);
  rewrite Z.*_com (a Z.* c) (Z.Zpos p Z.* Z.Zpos q);
  rewrite Z.*_assoc (Z.Zpos p) (Z.Zpos q) (a Z.* c);
  rewrite Z.*_com (Z.Zpos q) (a Z.* c);
  rewrite Z.*_assoc a c (Z.Zpos q);
  rewrite left Z.*_distr_l (Z.Zpos p) (a Z.* (b Z.* Z.Zpos r)) (a Z.* (c Z.* Z.Zpos q));
  rewrite left Z.*_distr_l a (b Z.* Z.Zpos r) (c Z.* Z.Zpos q);
  rewrite Z.*_swap (Z.Zpos p) (Z.Zpos q) (Z.Zpos p) (Z.Zpos r);
  rewrite Z.*_assoc (Z.Zpos p) (Z.Zpos p) (Z.Zpos q Z.* Z.Zpos r);
  rewrite left Z.*_assoc (a Z.* (b Z.* Z.Zpos r Z.+ c Z.* Z.Zpos q)) (Z.Zpos p) (Z.Zpos p Z.* (Z.Zpos q Z.* Z.Zpos r));
  rewrite Z.*_com (a Z.* (b Z.* Z.Zpos r Z.+ c Z.* Z.Zpos q)) (Z.Zpos p);
  reflexivity
end;

/* ------------------------------------------------------------------------
   Order on ℚ: the properties of the comparison ≐ needed by ORing
   ------------------------------------------------------------------------ */

opaque symbol ≐_refl (x : τ rat) : π ((x ≐ x) = Eq) ≔
begin
  induction; induction; assume a p; refine Z.≐_refl (a Z.* Z.Zpos p)
end;

opaque symbol ≤_refl (x : τ rat) : π (x ≤ x) ≔
begin
  assume x; change π (istrue (isLe (x ≐ x))); rewrite ≐_refl x; refine ⊤ᵢ
end;

opaque symbol ≐_compat_add (x y z : τ rat) : π ((x ≐ y) = (x + z ≐ y + z)) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  induction; induction; assume c r;
  change π ((a Z.* Z.Zpos q Z.≐ b Z.* Z.Zpos p)
            = ((a Z.* Z.Zpos r Z.+ c Z.* Z.Zpos p) Z.* (Z.Zpos q Z.* Z.Zpos r)
               Z.≐ (b Z.* Z.Zpos r Z.+ c Z.* Z.Zpos q) Z.* (Z.Zpos p Z.* Z.Zpos r)));
  rewrite Z.*_distr_r (a Z.* Z.Zpos r) (c Z.* Z.Zpos p) (Z.Zpos q Z.* Z.Zpos r);
  rewrite Z.*_distr_r (b Z.* Z.Zpos r) (c Z.* Z.Zpos q) (Z.Zpos p Z.* Z.Zpos r);
  rewrite Z.*_swap a (Z.Zpos r) (Z.Zpos q) (Z.Zpos r);
  rewrite Z.*_swap b (Z.Zpos r) (Z.Zpos p) (Z.Zpos r);
  rewrite Z.*_swap c (Z.Zpos q) (Z.Zpos p) (Z.Zpos r);
  rewrite Z.≐_compat_mul (a Z.* Z.Zpos q) (b Z.* Z.Zpos p) (Pos.mul r r);
  rewrite Z.≐_compat_add ((a Z.* Z.Zpos q) Z.* Z.Zpos (Pos.mul r r)) ((b Z.* Z.Zpos p) Z.* Z.Zpos (Pos.mul r r))
                       ((c Z.* Z.Zpos p) Z.* (Z.Zpos q Z.* Z.Zpos r));
  reflexivity
end;

opaque symbol ≤_compat_add (x y z : τ rat) : π (x ≤ y) → π (x + z ≤ y + z) ≔
begin
  assume x y z h; change π (istrue (isLe (x + z ≐ y + z)));
  rewrite left ≐_compat_add x y z; refine h
end;

opaque symbol <_compat_add (x y z : τ rat) : π (x < y) → π (x + z < y + z) ≔
begin
  assume x y z h; change π (istrue (isLt (x + z ≐ y + z)));
  rewrite left ≐_compat_add x y z; refine h
end;

/* ------------------------------------------------------------------------
   The embedding of ℤ: a morphism of rings, preserving the signs
   ------------------------------------------------------------------------ */

opaque symbol inj_z_add a b : π (inj_z (a Z.+ b) = inj_z a + inj_z b) ≔
begin
  assume a b;
  change π (class (≅) ((a Z.+ b) ‚ Pos.H) = class (≅) ((a Z.* Z.Zpos Pos.H Z.+ b Z.* Z.Zpos Pos.H) ‚ Pos.H));
  rewrite Z.*_neutral a; rewrite Z.*_neutral b; reflexivity
end;

opaque symbol inj_z_mul a b : π (inj_z (a Z.* b) = inj_z a * inj_z b) ≔
begin
  assume a b; reflexivity
end;

opaque symbol inj_z_≤ k : π (0 Z.≤ k ⇒ 0⫽1 ≤ inj_z k) ≔
begin
  assume k h; change π (istrue (isLe (Z.Z0 Z.* Z.Zpos Pos.H Z.≐ k Z.* Z.Zpos Pos.H)));
  rewrite Z.*_neutral k; refine h
end;

opaque symbol inj_z_< k : π (0 Z.< k ⇒ 0⫽1 < inj_z k) ≔
begin
  assume k h; change π (istrue (isLt (Z.Z0 Z.* Z.Zpos Pos.H Z.≐ k Z.* Z.Zpos Pos.H)));
  rewrite Z.*_neutral k; refine h
end;
