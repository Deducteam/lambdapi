require open tests.OK.Prop tests.OK.Set tests.OK.Bool tests.OK.FOL
             tests.OK.Eq tests.OK.Comp;

/* Ordered commutative rings.

   The file is organised as follows:
     0. the structure ORing and its projections
     1. arithmetic lemmas derived from the axioms of ORing
     2. a test instance

   The instance of the integers of tests.OK.Z is in tests.OK.ZasORing, and
   the simplification of linear expressions in an ordered ring, used by the
   tactic lia_simpl, in tests.OK.lia. */

/* ------------------------------------------------------------------------
   0. The structure
   ------------------------------------------------------------------------ */

/* The fields are the operations of the ring, a comparison function cmp,
   from which the order is defined (as in tests.OK.Z), and the basic
   properties of ℤ used in the proofs of tests.OK.lia (named after the
   corresponding lemmas of tests.OK.Z):

     add_com    +_com           mul_com    *_com
     add_assoc  +_assoc         mul_assoc  *_assoc
     add_0      +Z0             mul_1      *_neutral
     add_opp    -_same          mul_distr  *_distr_l
     sub_def    definition of -
     cmp_eq     ≐_decides       cmp_refl   ≐_refl
     le_add     ≤_compat_add    lt_add     <_compat_add

   The other properties used in tests.OK.lia (neg_mul_l, *_distr_r,
   sub_≤, ...) are derived from these ones in section 1. */

(R: Set) inductive
  ORing: TYPE ≔ mk_ORing
    (add : τ R → τ R → τ R)
    (sub : τ R → τ R → τ R)
    (mul : τ R → τ R → τ R)
    (opp : τ R → τ R)
    (cmp : τ R → τ R → Comp)
    (_0 : τ R)
    (_1 : τ R)
    (add_com : π (`∀ x: τ R, `∀ y: τ R, add x y = add y x))
    (add_assoc : π (`∀ x: τ R, `∀ y: τ R, `∀ z: τ R,
                      add (add x y) z = add x (add y z)))
    (add_0 : π (`∀ x: τ R, add x _0 = x))
    (add_opp : π (`∀ x: τ R, add x (opp x) = _0))
    (sub_def : π (`∀ x: τ R, `∀ y: τ R, sub x y = add x (opp y)))
    (mul_com : π (`∀ x: τ R, `∀ y: τ R, mul x y = mul y x))
    (mul_assoc : π (`∀ x: τ R, `∀ y: τ R, `∀ z: τ R,
                      mul (mul x y) z = mul x (mul y z)))
    (mul_1 : π (`∀ x: τ R, mul x _1 = x))
    (mul_distr : π (`∀ z: τ R, `∀ x: τ R, `∀ y: τ R,
                      mul z (add x y) = add (mul z x) (mul z y)))
    (cmp_eq : π (`∀ x: τ R, `∀ y: τ R, cmp x y = Eq ⇒ x = y))
    (cmp_refl : π (`∀ x: τ R, cmp x x = Eq))
    (le_add : π (`∀ x: τ R, `∀ y: τ R, `∀ z: τ R,
                   istrue (isLe (cmp x y)) ⇒ istrue (isLe (cmp (add x z) (add y z)))))
    (lt_add : π (`∀ x: τ R, `∀ y: τ R, `∀ z: τ R,
                   istrue (isLt (cmp x y)) ⇒ istrue (isLt (cmp (add x z) (add y z))))):
    ORing R;

typeclass ORing;

// Operations, resolved by the typeclass ORing

symbol + [R : Set] [r : ORing R] : τ R → τ R → τ R;
rule @+ _ (@mk_ORing _ $p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ↪ $p;
notation + infix left 20;

symbol - [R : Set] [r : ORing R] : τ R → τ R → τ R;
rule @- _ (@mk_ORing _ _ $p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ↪ $p;
notation - infix left 20;

symbol * [R : Set] [r : ORing R] : τ R → τ R → τ R;
rule @* _ (@mk_ORing _ _ _ $p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ↪ $p;
notation * infix left 30;

symbol — [R : Set] [r : ORing R] : τ R → τ R;
rule @— _ (@mk_ORing _ _ _ _ $p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ↪ $p;
notation — prefix 40;

symbol ≐ [R : Set] [r : ORing R] : τ R → τ R → Comp;
rule @≐ _ (@mk_ORing _ _ _ _ _ $p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ↪ $p;
notation ≐ infix 12;

symbol zero [R : Set] [r : ORing R] : τ R;
rule @zero _ (@mk_ORing _ _ _ _ _ _ $p _ _ _ _ _ _ _ _ _ _ _ _ _ _) ↪ $p;

symbol one [R : Set] [r : ORing R] : τ R;
rule @one _ (@mk_ORing _ _ _ _ _ _ _ $p _ _ _ _ _ _ _ _ _ _ _ _ _) ↪ $p;

// Order, defined from the comparison as in tests.OK.Z

symbol ≤ [R : Set] [r : ORing R] (x y : τ R) ≔ istrue (isLe (x ≐ y));
notation ≤ infix 10;

symbol < [R : Set] [r : ORing R] (x y : τ R) ≔ istrue (isLt (x ≐ y));
notation < infix 10;

symbol ≥ [R : Set] [r : ORing R] (x y : τ R) ≔ y ≤ x;
notation ≥ infix 10;

symbol > [R : Set] [r : ORing R] (x y : τ R) ≔ y < x;
notation > infix 10;

// Axioms

symbol +_com [R : Set] [r : ORing R] (x y : τ R) : π (x + y = y + x);
rule @+_com _ (@mk_ORing _ _ _ _ _ _ _ _ $h _ _ _ _ _ _ _ _ _ _ _ _) $x $y
  ↪ $h $x $y;

symbol +_assoc [R : Set] [r : ORing R] (x y z : τ R) :
  π ((x + y) + z = x + (y + z));
rule @+_assoc _ (@mk_ORing _ _ _ _ _ _ _ _ _ $h _ _ _ _ _ _ _ _ _ _ _) $x $y $z
  ↪ $h $x $y $z;

symbol +_0 [R : Set] [r : ORing R] (x : τ R) : π (x + zero = x);
rule @+_0 _ (@mk_ORing _ _ _ _ _ _ _ _ _ _ $h _ _ _ _ _ _ _ _ _ _) $x ↪ $h $x;

symbol +_opp [R : Set] [r : ORing R] (x : τ R) : π (x + — x = zero);
rule @+_opp _ (@mk_ORing _ _ _ _ _ _ _ _ _ _ _ $h _ _ _ _ _ _ _ _ _) $x ↪ $h $x;

symbol -_def [R : Set] [r : ORing R] (x y : τ R) : π (x - y = x + — y);
rule @-_def _ (@mk_ORing _ _ _ _ _ _ _ _ _ _ _ _ $h _ _ _ _ _ _ _ _) $x $y
  ↪ $h $x $y;

symbol *_com [R : Set] [r : ORing R] (x y : τ R) : π (x * y = y * x);
rule @*_com _ (@mk_ORing _ _ _ _ _ _ _ _ _ _ _ _ _ $h _ _ _ _ _ _ _) $x $y
  ↪ $h $x $y;

symbol *_assoc [R : Set] [r : ORing R] (x y z : τ R) :
  π ((x * y) * z = x * (y * z));
rule @*_assoc _ (@mk_ORing _ _ _ _ _ _ _ _ _ _ _ _ _ _ $h _ _ _ _ _ _) $x $y $z
  ↪ $h $x $y $z;

symbol *_1 [R : Set] [r : ORing R] (x : τ R) : π (x * one = x);
rule @*_1 _ (@mk_ORing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $h _ _ _ _ _) $x ↪ $h $x;

symbol *_distr_l [R : Set] [r : ORing R] (z x y : τ R) :
  π (z * (x + y) = z * x + z * y);
rule @*_distr_l _ (@mk_ORing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $h _ _ _ _) $z $x $y
  ↪ $h $z $x $y;

symbol ≐_decides [R : Set] [r : ORing R] (x y : τ R) : π (x ≐ y = Eq ⇒ x = y);
rule @≐_decides _ (@mk_ORing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $h _ _ _) $x $y
  ↪ $h $x $y;

symbol ≐_refl [R : Set] [r : ORing R] (x : τ R) : π (x ≐ x = Eq);
rule @≐_refl _ (@mk_ORing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $h _ _) $x ↪ $h $x;

symbol ≤_compat_add [R : Set] [r : ORing R] (x y a : τ R) :
  π (x ≤ y ⇒ x + a ≤ y + a);
rule @≤_compat_add _ (@mk_ORing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $h _)
  $x $y $a ↪ $h $x $y $a;

symbol <_compat_add [R : Set] [r : ORing R] (x y a : τ R) :
  π (x < y ⇒ x + a < y + a);
rule @<_compat_add _ (@mk_ORing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $h)
  $x $y $a ↪ $h $x $y $a;

/* ------------------------------------------------------------------------
   1. Arithmetic lemmas
   ------------------------------------------------------------------------ */

opaque symbol 0_+ [R : Set] [r : ORing R] (x : τ R) : π (zero + x = x) ≔
begin
  assume R r x; rewrite +_com; apply +_0
end;

opaque symbol +_left_comm [R : Set] [r : ORing R] (a b c : τ R) :
  π (a + (b + c) = b + (a + c)) ≔
begin
  assume R r a b c; rewrite left +_assoc a b c; rewrite +_com a b;
  apply +_assoc b a c
end;

opaque symbol add4 [R : Set] [r : ORing R] (a b c d : τ R) :
  π ((a + b) + (c + d) = (a + c) + (b + d)) ≔
begin
  assume R r a b c d;
  rewrite +_assoc a b (c + d); rewrite +_assoc a c (b + d);
  rewrite +_left_comm b c d; reflexivity
end;

// (x - y) + y = x
opaque symbol simpl_inv_right [R : Set] [r : ORing R] (x y : τ R) :
  π ((x - y) + y = x) ≔
begin
  assume R r x y;
  rewrite -_def; rewrite +_assoc; rewrite +_com (— y) y; rewrite +_opp;
  apply +_0
end;

// uniqueness of the opposite
opaque symbol opp_unique [R : Set] [r : ORing R] (a b : τ R) :
  π (a + b = zero ⇒ b = — a) ≔
begin
  assume R r a b h;
  have e: π (b = (b + a) + — a)
  { rewrite +_assoc; rewrite +_opp; symmetry; apply +_0 };
  rewrite e; rewrite +_com b a; rewrite h; apply 0_+
end;

opaque symbol +_idem [R : Set] [r : ORing R] (y : τ R) :
  π (y + y = y ⇒ y = zero) ≔
begin
  assume R r y h;
  have h2: π ((y + y) + — y = y + — y) { rewrite h; reflexivity };
  rewrite left +_opp y; rewrite left h2; rewrite +_assoc; rewrite +_opp;
  symmetry; apply +_0
end;

opaque symbol *_distr_r [R : Set] [r : ORing R] (x y z : τ R) :
  π ((x + y) * z = x * z + y * z) ≔
begin
  assume R r x y z;
  rewrite *_com (x + y) z; rewrite *_com x z; rewrite *_com y z;
  apply *_distr_l z x y
end;

opaque symbol *_0_l [R : Set] [r : ORing R] (x : τ R) : π (zero * x = zero) ≔
begin
  assume R r x;
  refine +_idem (zero * x) _;
  rewrite left *_distr_r; rewrite +_0; reflexivity
end;

opaque symbol neg_mul_l [R : Set] [r : ORing R] (a b : τ R) :
  π (— (a * b) = (— a) * b) ≔
begin
  assume R r a b; symmetry;
  refine opp_unique (a * b) ((— a) * b) _;
  rewrite left *_distr_r; rewrite +_opp; apply *_0_l b
end;

opaque symbol neg_mul_r [R : Set] [r : ORing R] (a b : τ R) :
  π (— (a * b) = a * — b) ≔
begin
  assume R r a b;
  rewrite *_com a b; rewrite neg_mul_l; apply *_com (— b) a
end;

opaque symbol *_one_l [R : Set] [r : ORing R] (x : τ R) : π (one * x = x) ≔
begin
  assume R r x; rewrite *_com; apply *_1 x
end;

opaque symbol *_mone_l [R : Set] [r : ORing R] (x : τ R) :
  π ((— one) * x = — x) ≔
begin
  assume R r x; rewrite left neg_mul_l; rewrite *_one_l; reflexivity
end;

// Subtraction and comparisons

opaque symbol sub_≤ [R : Set] [r : ORing R] (s t : τ R) :
  π (t - s ≥ zero ⇒ s ≤ t) ≔
begin
  assume R r s t h;
  have H2: π (zero + s ≤ (t - s) + s) { refine ≤_compat_add zero (t - s) s h };
  have H3: π (s ≤ t) { rewrite left 0_+ s; rewrite left simpl_inv_right t s; refine H2 };
  refine H3
end;

opaque symbol sub_< [R : Set] [r : ORing R] (s t : τ R) :
  π (t - s > zero ⇒ s < t) ≔
begin
  assume R r s t h;
  have H2: π (zero + s < (t - s) + s) { refine <_compat_add zero (t - s) s h };
  have H3: π (s < t) { rewrite left 0_+ s; rewrite left simpl_inv_right t s; refine H2 };
  refine H3
end;

opaque symbol sub_≥ [R : Set] [r : ORing R] (t s : τ R) :
  π (t - s ≥ zero ⇒ t ≥ s) ≔
begin
  assume R r t s; refine sub_≤ s t
end;

opaque symbol sub_> [R : Set] [r : ORing R] (t s : τ R) :
  π (t - s > zero ⇒ t > s) ≔
begin
  assume R r t s; refine sub_< s t
end;
