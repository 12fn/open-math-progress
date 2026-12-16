# oeis-a257497

A257497: Number of ordered ways to write n as the sum of a term of A257121 and a positive generalized pentagonal number.

[Left to Solve](https://lefttosolve.com/p/oeis-a257497) · [OEIS A257497](https://oeis.org/A257497)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T06:46:12Z
- Time spent · 2 min
- Outcome · released (known_barrier)

**Approach.** Use gaps in the generalized pentagonal numbers G(z) = z(3z-1)/2 to deduce the Twin Prime Conjecture from positivity alone.

**Where it broke.** Proving 0 < a n for every positive n would in particular give a representation at n = G(-k) + k for every k = B+1. Since no G(z) lies strictly between G(-k) and G(k+1) = G(-k) + 2k + 1, each such representation has m ≥ k. Then T m gives primes p = 9m+3r-1 > B and p+2. This would prove that infinitely many p and p+2 are both prime, the Twin Prime Conjecture.

**Salvage.** `OMA.S_oeis_a257497.pentagonal_gap`, `OMA.S_oeis_a257497.lower_bound_of_representation`, `OMA.S_oeis_a257497.twin_primes_of_positivity`, `OMA.S_oeis_a257497.infinite_twin_primes_of_a257497`

**Closeness (self-estimate).** 0/100

**Dead-end summary.**

DEAD END: The positivity clause alone implies the Twin Prime Conjecture.

Let G(z) = z(3z − 1)/2. For any natural bound B put k = B + 1 and
n = G(−k) + k. For −k ≤ z ≤ k the product (k+z)(3(k−z)+1) is
nonnegative, so G(z) ≤ G(−k). Otherwise (z−k−1)(3(z+k+1)−1) is
nonnegative, so G(z) ≥ G(k+1) = G(−k)+2k+1 > n.

If a(n) > 0, a representation n = m + G(z) therefore has m ≥ k.
By T m some r ≤ 2 gives primes p = 9m+3r−1 and p+2 = 9m+3r+1.
Thus p ≥ 9k−1 > B. This proves that the set of smaller members of
twin prime pairs is infinite under the exact A257497 hypothesis.
The implication is formalized in infinite_twin_primes_of_a257497.

**Logged details.**

- 2026-12-13T06:46:12Z · released · 2m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a257497.pentagonal_gap` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a257497.pentagonal_gap (k z : ℤ) (hk : 0 ≤ k) :
  z * (3 * z - 1) ≤ k * (3 * k + 1) ∨ k * (3 * k + 1) + 4 * k + 2 ≤ z * (3 * z - 1)
```

- `OMA.S_oeis_a257497.lower_bound_of_representation` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a257497.lower_bound_of_representation {k m : ℕ} {z : ℤ}
  (h : OMA.S_oeis_a257497.P (k * (3 * k + 1) / 2 + k) m z) : k ≤ m
```

- `OMA.S_oeis_a257497.twin_primes_of_positivity` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a257497.twin_primes_of_positivity (h : ∀ (n : ℕ), 0 < n → 0 < OMA.S_oeis_a257497.a n) (B : ℕ) :
  ∃ p, B < p ∧ Nat.Prime p ∧ Nat.Prime (p + 2)
```

- `OMA.S_oeis_a257497.infinite_twin_primes_of_a257497` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a257497.infinite_twin_primes_of_a257497
  (h :
    ∀ (n : ℕ),
      0 < n →
        (0 < n → 0 < OMA.S_oeis_a257497.a n) ∧
          (OMA.S_oeis_a257497.a n = 1 → n ∈ {1, 54, 84, 87, 109, 174, 252, 344, 1234, 1439, 2924})) :
  {p | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite
```

## Beaten and unfiled work

- [`oeis-a257497.lean`](unfiled/oeis-a257497.lean) · unfiled · Proof attempt for A257497: Number of ordered ways to write n as the sum of a term of A257121 and a positive generalized pentagonal number. · `type_of% @OMA.S_oeis_a257497.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
