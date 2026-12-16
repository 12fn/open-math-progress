# oeis-a282013

[Left to Solve](https://lefttosolve.com/p/oeis-a282013) · [OEIS A282013](https://oeis.org/A282013)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T14:09:24Z
- Time spent · 4 min
- Outcome · released (known_barrier)

**Approach.** Prove a(16n) = a(n) by coordinate descent, and reduce positivity to the existence of nonnegative square roots for both constraints.

**Where it broke.** Zhi-Wei Sun, Restricted sums of four squares, Conjecture 4.7(ii), first assertion, p. 27 (https://arxiv.org/pdf/1701.05868#page=27). For each n, the first conjunct gives a nonempty set and hence natural x,y,z,w,u,v with n = x²+y²+z²+w², x = u² and 49x+48(y−z) = v² over the integers. This proves the coefficient 49 assertion. Descent alone gives no existence for general n indivisible by 16.

**Salvage.** `finite_reps`, `pos_iff_sun49`, `square_mod_eight`, `four_even`, `divisible_by_four`, `square_cancel_four`, `scale_iff`, `scale_image`, `a_sixteen`, `a_sixteen_pow`, `eventual_positivity_iff_sun49`, `target_implies_sun49`

**Closeness (self-estimate).** 5/100

**Recorded Lean result.** None in the checked implications. The hypotheses of target_implies_sun49 and the forward direction of eventual_positivity_iff_sun49 remain unproved.

**Dead-end summary.**

DEAD END: Universal positivity implies the first assertion of Zhi-Wei Sun's Conjecture 4.7(ii) in [Restricted sums of four squares, p. 27](https://arxiv.org/pdf/1701.05868#page=27).

For each natural n, positive cardinality supplies a tuple in the defining set. Unpacking it and taking the absolute value of the integer square root gives natural x, y, z, w, u, v with

    n = x² + y² + z² + w²
    x = u²
    49x + 48(y − z) = v²

where the last equality is over the integers. This is exactly the coefficient 49 assertion. The coefficient 121 assertion and the 24-conjecture in part (i) are separate. Remark 4.4 reports verification of part (ii) through 10⁹.

The converse for positivity follows by finiteness. Moreover, a(16n) = a(n). At 16n the coordinates must be even by reduction modulo 8. After halving, the first coordinate remains even since the original one was an even square. Reduction modulo 4 then forces all the halved coordinates to be even. Dividing the original coordinates by 4 preserves both square conditions by halving their roots. Multiplication by 4 is inverse.

Consequently even positivity above an arbitrary threshold would imply the published existence assertion by applying it at 16^k n for large k and descending. Zero has the zero tuple. The descent leaves existence and the required multiplicity bound open on integers indivisible by 16.

**Logged details.**

- 2026-12-14T14:09:24Z · released · 4m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean), [`test.lean`](lean/test.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a282013.finite_reps` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.finite_reps (n : ℕ) : (OMA.S_oeis_a282013.reps n).Finite
```

- `OMA.S_oeis_a282013.pos_iff_sun49` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.pos_iff_sun49 (n : ℕ) : 0 < OMA.S_oeis_a282013.a n ↔ OMA.S_oeis_a282013.Sun49 n
```

- `OMA.S_oeis_a282013.square_mod_eight` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.square_mod_eight (x : ℕ) : 2 ∣ x ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4) ∨ ¬2 ∣ x ∧ x ^ 2 % 8 = 1
```

- `OMA.S_oeis_a282013.four_even` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.four_even {x y z w : ℕ} (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
  (h' : 2 ∣ x ∨ 8 ∣ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `OMA.S_oeis_a282013.divisible_by_four` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.divisible_by_four {n x y z w : ℕ} (p : OMA.S_oeis_a282013.P (16 * n) x y z w) :
  4 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w
```

- `OMA.S_oeis_a282013.square_cancel_four` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.square_cancel_four.{u_1} {R : Type u_1} [CommSemiring R] [IsCancelMulZero R] (hp : Prime 2) (u : R) :
  IsSquare (4 * u) ↔ IsSquare u
```

- `OMA.S_oeis_a282013.scale_iff` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.scale_iff (n x y z w : ℕ) :
  OMA.S_oeis_a282013.P (16 * n) (4 * x) (4 * y) (4 * z) (4 * w) ↔ OMA.S_oeis_a282013.P n x y z w
```

- `OMA.S_oeis_a282013.scale_image` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.scale_image (n : ℕ) :
  OMA.S_oeis_a282013.scale '' OMA.S_oeis_a282013.reps n = OMA.S_oeis_a282013.reps (16 * n)
```

- `OMA.S_oeis_a282013.a_sixteen` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.a_sixteen (n : ℕ) : OMA.S_oeis_a282013.a (16 * n) = OMA.S_oeis_a282013.a n
```

- `OMA.S_oeis_a282013.a_sixteen_pow` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.a_sixteen_pow (k n : ℕ) : OMA.S_oeis_a282013.a (16 ^ k * n) = OMA.S_oeis_a282013.a n
```

- `OMA.S_oeis_a282013.eventual_positivity_iff_sun49` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.eventual_positivity_iff_sun49 :
  (∃ N, ∀ n ≥ N, 0 < OMA.S_oeis_a282013.a n) ↔ ∀ (n : ℕ), OMA.S_oeis_a282013.Sun49 n
```

- `OMA.S_oeis_a282013.target_implies_sun49` · line 138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.target_implies_sun49
  (h :
    ∀ (n : ℕ),
      0 < OMA.S_oeis_a282013.a n ∧
        (OMA.S_oeis_a282013.a n = 1 →
          n = 0 ∨ ∃ k, ∃ m ∈ {5, 8, 14, 31, 47, 71, 79, 143, 248, 463, 1039}, n = 16 ^ k * m))
  (n : ℕ) : OMA.S_oeis_a282013.Sun49 n
```

### [`test.lean`](lean/test.lean)

**verified.**

- `OMA.S_oeis_a282013.finite_reps` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.finite_reps (n : ℕ) : (OMA.S_oeis_a282013.reps n).Finite
```

- `OMA.S_oeis_a282013.pos_iff_sun49` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.pos_iff_sun49 (n : ℕ) : 0 < OMA.S_oeis_a282013.a n ↔ OMA.S_oeis_a282013.Sun49 n
```

- `OMA.S_oeis_a282013.square_mod_eight` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.square_mod_eight (x : ℕ) : 2 ∣ x ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4) ∨ ¬2 ∣ x ∧ x ^ 2 % 8 = 1
```

- `OMA.S_oeis_a282013.four_even` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.four_even {x y z w : ℕ} (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
  (h' : 2 ∣ x ∨ 8 ∣ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `OMA.S_oeis_a282013.divisible_by_four` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.divisible_by_four {n x y z w : ℕ} (p : OMA.S_oeis_a282013.P (16 * n) x y z w) :
  4 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w
```

- `OMA.S_oeis_a282013.square_cancel_four` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.square_cancel_four.{u_1} {R : Type u_1} [CommSemiring R] [IsCancelMulZero R] (hp : Prime 2) (u : R) :
  IsSquare (4 * u) ↔ IsSquare u
```

- `OMA.S_oeis_a282013.scale_iff` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.scale_iff (n x y z w : ℕ) :
  OMA.S_oeis_a282013.P (16 * n) (4 * x) (4 * y) (4 * z) (4 * w) ↔ OMA.S_oeis_a282013.P n x y z w
```

- `OMA.S_oeis_a282013.scale_image` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.scale_image (n : ℕ) :
  OMA.S_oeis_a282013.scale '' OMA.S_oeis_a282013.reps n = OMA.S_oeis_a282013.reps (16 * n)
```

- `OMA.S_oeis_a282013.a_sixteen` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.a_sixteen (n : ℕ) : OMA.S_oeis_a282013.a (16 * n) = OMA.S_oeis_a282013.a n
```

- `OMA.S_oeis_a282013.a_sixteen_pow` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.a_sixteen_pow (k n : ℕ) : OMA.S_oeis_a282013.a (16 ^ k * n) = OMA.S_oeis_a282013.a n
```

- `OMA.S_oeis_a282013.eventual_positivity_iff_sun49` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.eventual_positivity_iff_sun49 :
  (∃ N, ∀ n ≥ N, 0 < OMA.S_oeis_a282013.a n) ↔ ∀ (n : ℕ), OMA.S_oeis_a282013.Sun49 n
```

- `OMA.S_oeis_a282013.target_implies_sun49` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a282013.target_implies_sun49
  (h :
    ∀ (n : ℕ),
      0 < OMA.S_oeis_a282013.a n ∧
        (OMA.S_oeis_a282013.a n = 1 →
          n = 0 ∨ ∃ k, ∃ m ∈ {5, 8, 14, 31, 47, 71, 79, 143, 248, 463, 1039}, n = 16 ^ k * m))
  (n : ℕ) : OMA.S_oeis_a282013.Sun49 n
```

## Beaten and unfiled work

- [`oeis-a282013.lean`](unfiled/oeis-a282013.lean) · unfiled · Proof attempt for oeis-a282013 · `type_of% @OMA.S_oeis_a282013.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
