# oeis-a257474

A257474: Number of unordered ways to write n = a + b, where a and b are distinct elements of the set {floor(x/3): 3*x-1 and 3*x+1 are twin

[Left to Solve](https://lefttosolve.com/p/oeis-a257474) · [OEIS A257474](https://oeis.org/A257474)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T06:43:11Z
- Time spent · 2 min
- Outcome · released (known_barrier)

**Approach.** Restrict positivity to n = 4k for k positive. Both summands must be even. Bound the larger one and use its defining prime pair to obtain twin primes in a prescribed interval.

**Where it broke.** Proving a(4k) > 0 for every k > 0 would give, for each such k, a prime p with p + 2 prime, 18k + 17 ≤ p ≤ 36k + 5 and p congruent to 5 or 17 modulo 18. This implies the twin prime conjecture by taking k greater than any proposed finite upper bound.

**Salvage.** `A257474Barrier.larger_summand`, `A257474Barrier.twin_in_interval`, `A257474Barrier.twin_primes_of_main`

**Closeness (self-estimate).** 0/100

**Dead-end summary.**

DEAD END: Positivity at multiples of four implies the twin prime conjecture.

For k > 0, a(4k) > 0 gives u < v with u + v = 4k. Both are even because at least one is even. Thus 2k + 2 ≤ v ≤ 4k. A witness x for S v satisfies 6k + 6 ≤ x ≤ 12k + 2. Consequently p = 3x − 1 and p + 2 are prime with 18k + 17 ≤ p ≤ 36k + 5. Since p is odd, x is even and hence is 3v or 3v + 2. This gives p ≡ 17 or 5 modulo 18.

A finite set of smaller twin primes would have a bound B. The interval for k = B + 1 contradicts that bound. The uniqueness clause is unused.

The Lean lemmas A257474Barrier.larger_summand, A257474Barrier.twin_in_interval and A257474Barrier.twin_primes_of_main establish the reduction. Direct enumeration through 20,000 gives no zero counts and exactly the listed indices of count one.

**Logged details.**

- 2026-12-13T06:43:11Z · released · 2m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean), [`standalone.lean`](lean/standalone.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A257474Barrier.larger_summand` · line 7 · verified · axioms `Quot.sound`, `propext`

```lean
A257474Barrier.larger_summand {k u v : ℕ} (h : OMA.S_oeis_a257474.P (4 * k) u v) : 2 * k + 2 ≤ v ∧ v ≤ 4 * k ∧ Even v
```

- `A257474Barrier.twin_in_interval` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A257474Barrier.twin_in_interval {k : ℕ} (ha : 0 < OMA.S_oeis_a257474.a (4 * k)) :
  ∃ p, Nat.Prime p ∧ Nat.Prime (p + 2) ∧ 18 * k + 17 ≤ p ∧ p ≤ 36 * k + 5 ∧ (p % 18 = 5 ∨ p % 18 = 17)
```

- `A257474Barrier.twin_primes_of_main` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A257474Barrier.twin_primes_of_main
  (h :
    ∀ (n : ℕ),
      0 < n →
        (0 < n → 0 < OMA.S_oeis_a257474.a n) ∧
          (OMA.S_oeis_a257474.a n = 1 →
            n ∈
              {1, 2, 4, 39, 44, 65, 76, 82, 86, 108, 110, 123, 154, 175, 178, 196, 205, 221, 284, 308, 621, 735,
                4655})) :
  {p | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite
```

### [`standalone.lean`](lean/standalone.lean)

**verified.**

- `A257474Barrier.larger_summand` · line 49 · verified · axioms `Quot.sound`, `propext`

```lean
A257474Barrier.larger_summand {k u v : ℕ} (h : OMA.S_oeis_a257474.P (4 * k) u v) : 2 * k + 2 ≤ v ∧ v ≤ 4 * k ∧ Even v
```

- `A257474Barrier.twin_in_interval` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A257474Barrier.twin_in_interval {k : ℕ} (ha : 0 < OMA.S_oeis_a257474.a (4 * k)) :
  ∃ p, Nat.Prime p ∧ Nat.Prime (p + 2) ∧ 18 * k + 17 ≤ p ∧ p ≤ 36 * k + 5 ∧ (p % 18 = 5 ∨ p % 18 = 17)
```

- `A257474Barrier.twin_primes_of_main` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A257474Barrier.twin_primes_of_main
  (h :
    ∀ (n : ℕ),
      0 < n →
        (0 < n → 0 < OMA.S_oeis_a257474.a n) ∧
          (OMA.S_oeis_a257474.a n = 1 →
            n ∈
              {1, 2, 4, 39, 44, 65, 76, 82, 86, 108, 110, 123, 154, 175, 178, 196, 205, 221, 284, 308, 621, 735,
                4655})) :
  {p | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite
```

## Beaten and unfiled work

- [`oeis-a257474.lean`](unfiled/oeis-a257474.lean) · unfiled · Proof attempt for A257474: Number of unordered ways to write n = a + b, where a and b are distinct elements of the set {floor(x/3): 3*x-1 and 3*x+1 are twin · `type_of% @OMA.S_oeis_a257474.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
