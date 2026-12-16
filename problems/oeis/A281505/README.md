# oeis-a281505

[Left to Solve](https://lefttosolve.com/p/oeis-a281505) · [OEIS A281505](https://oeis.org/A281505)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T14:03:13Z
- Time spent · 4 min
- Outcome · released (known_barrier)

**Approach.** Invert the increasing enumeration at k+1, where k counts P-values strictly below X, and map these values to distinct odd legs of integral right triangles with prime hypotenuse.

**Where it broke.** The upper estimate for a(n) would settle the odd-leg case of the Chow–Pomerance sharpness conjecture. It implies A(X) ≥ X / ((log X)^c (log log X)^D) eventually with D = max(E,0)+1. Theorem 1.2 and the discussion after it give a lower bound with exponent log 4 − 1 + o(1), which is insufficient. A lower estimate at c for distinct products uv with u²+v² twice a prime remains missing.

**Salvage.** `A281505.prime_not_sq`, `A281505.ordered_squares`, `A281505.infinite_P`, `A281505.oddLeg_of_P`, `A281505.product_iff`, `A281505.c_pos`, `A281505.next_index`, `A281505.count_tendsto`, `A281505.loglog_large`, `A281505.scale_le`, `A281505.lower_of_upper`, `A281505.odd_leg_barrier`

**Closeness (self-estimate).** 5/100

**Recorded Lean result.** No Lean error in the implication. A281505.odd_leg_barrier takes the exact assertion as a hypothesis. The unconditional counting lower bound is unproved.

**Dead-end summary.**

DEAD END: The proposed bound implies the conjectured Chow–Pomerance lower estimate for the number A(X) of distinct odd legs at most X of integral right triangles with prime hypotenuse.

In [Chow and Pomerance, Triangles with prime hypotenuse](https://arxiv.org/abs/1703.10953), see the abstract, §1 following Theorem 1.2, and §4. The exponent obtained for the lower bound is log 4 − 1 + o(1), approximately 0.386. Sharpness up to powers of log log X calls for the exponent c ≈ 0.086 with only a power of log log X lost. The numbered bounds are stated for C(N) = B(2N) for even legs, and the authors discuss their counterparts for A(N) for odd legs. [Sabuncu, Theorem 1.1](https://arxiv.org/abs/2401.16334) treats even legs and permits five prime factors in the hypotenuse.

The Lean theorem A281505.odd_leg_barrier proves the following implication. Write k for the number of P-values strictly below X. The set is infinite by the two-squares theorem applied to arbitrarily large primes congruent to 1 modulo 4. Its values give distinct odd legs by the identity (y²−x²)²+(2xy)²=(x²+y²)². With n=k+1 we have X ≤ a(n), n ≤ X, and eventually n ≤ 2A(X). Therefore the proposed upper bound for a(n) forces

A(X) ≥ X / ((log X)^c (log log X)^(max(E,0)+1))

for all sufficiently large X. This argument requires neither the proposed lower bound for a(n) nor any comparison with the even legs. The missing estimate is the lower bound for distinct products uv ≤ X with u²+v² twice a prime. The restricted first-moment consequence in proof.md follows by excluding products with unusually many distinct prime factors.

**Logged details.**

- 2026-12-14T14:03:13Z · released · 4m

**Lean files.** [`base.lean`](lean/base.lean), [`body.lean`](lean/unverified/body.lean), [`checks.lean`](lean/unverified/checks.lean), [`Salvage.lean`](lean/Salvage.lean), [`test.lean`](lean/test.lean)

## Lemma index

### [`base.lean`](lean/base.lean)

**verified.**

No named theorems or lemmas found.

### [`body.lean`](lean/unverified/body.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Prime`

- `prime_not_sq` · line 2 · unverified · axioms unavailable

```lean
theorem prime_not_sq {b : ℕ} (h : Nat.Prime (b^2)) : False
```

- `ordered_squares` · line 6 · unverified · axioms unavailable

```lean
theorem ordered_squares {p : ℕ} (hp : Nat.Prime p) (h4 : p % 4 = 1) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x ^ 2 + y ^ 2 = p
```

- `infinite_P` · line 23 · unverified · axioms unavailable

```lean
theorem infinite_P : (Set.ofPred P).Infinite
```

- `oddLeg_of_P` · line 41 · unverified · axioms unavailable

```lean
theorem oddLeg_of_P {m : ℕ} (hm : P m) : OddLeg m
```

- `product_iff` · line 50 · unverified · axioms unavailable

```lean
theorem product_iff {m : ℕ} : P m ↔
    ∃ u v p : ℕ, 0 < u ∧ u < v ∧ m = u*v ∧ u^2 + v^2 = 2*p ∧ p.Prime
```

- `c_pos` · line 78 · unverified · axioms unavailable

```lean
theorem c_pos : 0 < c
```

- `next_index` · line 88 · unverified · axioms unavailable

```lean
theorem next_index (X : ℕ) (hX : 0 < X) :
    Nat.count P X + 1 ≤ X ∧ X ≤ a (Nat.count P X + 1) ∧ Nat.count P X ≤ A X
```

- `count_tendsto` · line 97 · unverified · axioms unavailable

```lean
theorem count_tendsto : Tendsto (Nat.count P) atTop atTop
```

- `loglog_large` · line 102 · unverified · axioms unavailable

```lean
theorem loglog_large : ∀ᶠ n : ℕ in atTop, 2 ≤ log (log n)
```

- `scale_le` · line 107 · unverified · axioms unavailable

```lean
theorem scale_le {E : ℝ} {n X B : ℕ}
    (hn : 1 < n) (hnX : n ≤ X) (hnB : n ≤ 2 * B)
    (hll : 2 ≤ log (log n)) :
    (n : ℝ) * log n ^ c * log (log n) ^ E ≤
      (B : ℝ) * (log X ^ c * log (log X) ^ (max E 0 + 1))
```

- `lower_of_upper` · line 131 · unverified · axioms unavailable

```lean
theorem lower_of_upper {E : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (n : ℝ) * log n ^ c * log (log n) ^ E) :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ) / (log X ^ c * log (log X) ^ (max E 0 + 1)) ≤ (A X : ℝ)
```

- `odd_leg_barrier` · line 147 · unverified · axioms unavailable

```lean
theorem odd_leg_barrier
    (h : ∃ E : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * Real.log n ^ c / Real.log (Real.log n) ^ E ≤ (a n : ℝ) ∧
        (a n : ℝ) ≤ (n : ℝ) * Real.log n ^ c * Real.log (Real.log n) ^ E) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ X : ℕ in atTop,
      (X : ℝ) / (log X ^ c * log (log X) ^ D) ≤ (A X : ℝ)
```

### [`checks.lean`](lean/unverified/checks.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Prime.not_isSquare`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A281505.prime_not_sq` · line 36 · verified · axioms `propext`

```lean
A281505.prime_not_sq {b : ℕ} (h : Nat.Prime (b ^ 2)) : False
```

- `A281505.ordered_squares` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.ordered_squares {p : ℕ} (hp : Nat.Prime p) (h4 : p % 4 = 1) : ∃ x y, 0 < x ∧ x < y ∧ x ^ 2 + y ^ 2 = p
```

- `A281505.infinite_P` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.infinite_P : (Set.ofPred OMA.S_oeis_a281505.P).Infinite
```

- `A281505.oddLeg_of_P` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.oddLeg_of_P {m : ℕ} (hm : OMA.S_oeis_a281505.P m) : A281505.OddLeg m
```

- `A281505.product_iff` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.product_iff {m : ℕ} :
  OMA.S_oeis_a281505.P m ↔ ∃ u v p, 0 < u ∧ u < v ∧ m = u * v ∧ u ^ 2 + v ^ 2 = 2 * p ∧ Nat.Prime p
```

- `A281505.c_pos` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.c_pos : 0 < OMA.S_oeis_a281505.c
```

- `A281505.next_index` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.next_index (X : ℕ) (hX : 0 < X) :
  Nat.count OMA.S_oeis_a281505.P X + 1 ≤ X ∧
    X ≤ OMA.S_oeis_a281505.a (Nat.count OMA.S_oeis_a281505.P X + 1) ∧ Nat.count OMA.S_oeis_a281505.P X ≤ A281505.A X
```

- `A281505.count_tendsto` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.count_tendsto : Filter.Tendsto (Nat.count OMA.S_oeis_a281505.P) Filter.atTop Filter.atTop
```

- `A281505.loglog_large` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.loglog_large : ∀ᶠ (n : ℕ) in Filter.atTop, 2 ≤ Real.log (Real.log ↑n)
```

- `A281505.scale_le` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.scale_le {E : ℝ} {n X B : ℕ} (hn : 1 < n) (hnX : n ≤ X) (hnB : n ≤ 2 * B) (hll : 2 ≤ Real.log (Real.log ↑n)) :
  ↑n * Real.log ↑n ^ OMA.S_oeis_a281505.c * Real.log (Real.log ↑n) ^ E ≤
    ↑B * (Real.log ↑X ^ OMA.S_oeis_a281505.c * Real.log (Real.log ↑X) ^ (max E 0 + 1))
```

- `A281505.lower_of_upper` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.lower_of_upper {E : ℝ}
  (h :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      ↑(OMA.S_oeis_a281505.a n) ≤ ↑n * Real.log ↑n ^ OMA.S_oeis_a281505.c * Real.log (Real.log ↑n) ^ E) :
  ∀ᶠ (X : ℕ) in Filter.atTop,
    ↑X / (Real.log ↑X ^ OMA.S_oeis_a281505.c * Real.log (Real.log ↑X) ^ (max E 0 + 1)) ≤ ↑(A281505.A X)
```

- `A281505.odd_leg_barrier` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.odd_leg_barrier
  (h :
    ∃ E,
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ↑n * Real.log ↑n ^ OMA.S_oeis_a281505.c / Real.log (Real.log ↑n) ^ E ≤ ↑(OMA.S_oeis_a281505.a n) ∧
          ↑(OMA.S_oeis_a281505.a n) ≤ ↑n * Real.log ↑n ^ OMA.S_oeis_a281505.c * Real.log (Real.log ↑n) ^ E) :
  ∃ D,
    0 ≤ D ∧
      ∀ᶠ (X : ℕ) in Filter.atTop,
        ↑X / (Real.log ↑X ^ OMA.S_oeis_a281505.c * Real.log (Real.log ↑X) ^ D) ≤ ↑(A281505.A X)
```

### [`test.lean`](lean/test.lean)

**verified.**

- `A281505.prime_not_sq` · line 36 · verified · axioms `propext`

```lean
A281505.prime_not_sq {b : ℕ} (h : Nat.Prime (b ^ 2)) : False
```

- `A281505.ordered_squares` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.ordered_squares {p : ℕ} (hp : Nat.Prime p) (h4 : p % 4 = 1) : ∃ x y, 0 < x ∧ x < y ∧ x ^ 2 + y ^ 2 = p
```

- `A281505.infinite_P` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.infinite_P : (Set.ofPred OMA.S_oeis_a281505.P).Infinite
```

- `A281505.oddLeg_of_P` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.oddLeg_of_P {m : ℕ} (hm : OMA.S_oeis_a281505.P m) : A281505.OddLeg m
```

- `A281505.product_iff` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.product_iff {m : ℕ} :
  OMA.S_oeis_a281505.P m ↔ ∃ u v p, 0 < u ∧ u < v ∧ m = u * v ∧ u ^ 2 + v ^ 2 = 2 * p ∧ Nat.Prime p
```

- `A281505.c_pos` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.c_pos : 0 < OMA.S_oeis_a281505.c
```

- `A281505.next_index` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.next_index (X : ℕ) (hX : 0 < X) :
  Nat.count OMA.S_oeis_a281505.P X + 1 ≤ X ∧
    X ≤ OMA.S_oeis_a281505.a (Nat.count OMA.S_oeis_a281505.P X + 1) ∧ Nat.count OMA.S_oeis_a281505.P X ≤ A281505.A X
```

- `A281505.count_tendsto` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.count_tendsto : Filter.Tendsto (Nat.count OMA.S_oeis_a281505.P) Filter.atTop Filter.atTop
```

- `A281505.loglog_large` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.loglog_large : ∀ᶠ (n : ℕ) in Filter.atTop, 2 ≤ Real.log (Real.log ↑n)
```

- `A281505.scale_le` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.scale_le {E : ℝ} {n X B : ℕ} (hn : 1 < n) (hnX : n ≤ X) (hnB : n ≤ 2 * B) (hll : 2 ≤ Real.log (Real.log ↑n)) :
  ↑n * Real.log ↑n ^ OMA.S_oeis_a281505.c * Real.log (Real.log ↑n) ^ E ≤
    ↑B * (Real.log ↑X ^ OMA.S_oeis_a281505.c * Real.log (Real.log ↑X) ^ (max E 0 + 1))
```

- `A281505.lower_of_upper` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.lower_of_upper {E : ℝ}
  (h :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      ↑(OMA.S_oeis_a281505.a n) ≤ ↑n * Real.log ↑n ^ OMA.S_oeis_a281505.c * Real.log (Real.log ↑n) ^ E) :
  ∀ᶠ (X : ℕ) in Filter.atTop,
    ↑X / (Real.log ↑X ^ OMA.S_oeis_a281505.c * Real.log (Real.log ↑X) ^ (max E 0 + 1)) ≤ ↑(A281505.A X)
```

- `A281505.odd_leg_barrier` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A281505.odd_leg_barrier
  (h :
    ∃ E,
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ↑n * Real.log ↑n ^ OMA.S_oeis_a281505.c / Real.log (Real.log ↑n) ^ E ≤ ↑(OMA.S_oeis_a281505.a n) ∧
          ↑(OMA.S_oeis_a281505.a n) ≤ ↑n * Real.log ↑n ^ OMA.S_oeis_a281505.c * Real.log (Real.log ↑n) ^ E) :
  ∃ D,
    0 ≤ D ∧
      ∀ᶠ (X : ℕ) in Filter.atTop,
        ↑X / (Real.log ↑X ^ OMA.S_oeis_a281505.c * Real.log (Real.log ↑X) ^ D) ≤ ↑(A281505.A X)
```

## Beaten and unfiled work

- [`oeis-a281505.lean`](unfiled/oeis-a281505.lean) · unfiled · Proof attempt for oeis-a281505 · `type_of% @OMA.S_oeis_a281505.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
