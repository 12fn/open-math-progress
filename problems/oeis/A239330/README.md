# oeis-a239330

A239330: Number of odd primes p <= n with pi(n*(p+1)/2) - pi(n*(p-1)/2) prime, where pi(x) denotes the number of primes not exceeding x.

[Left to Solve](https://lefttosolve.com/p/oeis-a239330) · [OEIS A239330](https://oeis.org/A239330)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T07:16:50Z
- Time spent · 7 min
- Outcome · released (known_barrier)

**Approach.** Write p = 2j+1. For j = 1,2 prove that C(j,n) = π((j+1)n) − π(jn) takes every integer value ≥ 2 by bounding upward steps and applying the Chebyshev lower bound.

**Where it broke.** The first conjunct alone implies the odd-prime assertion of Zhi-Wei Sun, Problems on combinatorial properties of primes, Conjecture 2.8(i), https://arxiv.org/html/1402.6641#S2.Thmconjecture8. For every n > 3 take p from the nonempty filter. Then p ≥ 3 is an odd prime ≤ n, and exact division gives the prime count π(((p+1)/2)n) − π(((p−1)/2)n). The proved interpolation instead chooses n after j and the desired count. It gives neither a witness for every prescribed n nor two distinct ones for each n > 17.

**Salvage.** `A239330.hit_iff`, `A239330.hit_odd`, `A239330.positive_iff_sun`, `A239330.implies_sun`, `A239330.hit_beyond_three`, `A239330.two_pow_bound`, `A239330.cube_le_exp`, `A239330.block_unbounded`, `A239330.pc_step`, `A239330.pc_two`, `A239330.block_step`, `A239330.block_surjective`, `A239330.arbitrarily_large_hit`, `A239330.closedCount_eq`, `A239330.empty_third`, `A239330.parity_or_gap`, `A239330.hits_15`

**Closeness (self-estimate).** 5/100

**Recorded Lean result.** No errors in the checked lemmas. The missing assertion is ∀ n > 17, 1 < a n, requiring simultaneous witnesses at fixed n.

**Dead-end summary.**

DEAD END: The first conjunct is equivalent to the odd-prime assertion of Zhi-Wei Sun's Conjecture 2.8(i) in [Problems on combinatorial properties of primes](https://arxiv.org/html/1402.6641#S2.Thmconjecture8). The implication from the full statement is A239330.implies_sun in salvage.lean.

Indeed, for each n > 3, positivity gives an element p of the filter. Being a prime at least 3, it has the form 2j+1. The divisions in the endpoints are exact. Thus 2j+1 ≤ n and π((j+1)n) − π(jn) is prime, exactly the required odd-prime witness. Conversely every such witness belongs to the filter. This covers the second assertion in part (i) only. The other assertion asks for a prime upper multiplier and does not follow from this calculation.

There is an unconditional infinite family. For each of j = 1 and j = 2 separately, the count C(j,n) = π((j+1)n) − π(jn) assumes every value q ≥ 2 for some n ≥ 5. It can increase by at most one in a step because the new upper endpoint is composite and at most one of the other new integers can be prime. A uniform bound B would imply π(8x) ≤ π(4x) + 2B by covering (4x,8x] with at most two such intervals. Iteration contradicts Chebyshev's lower bound at 2^(2B+10). The first crossing of q gives equality. A239330.block_surjective and A239330.arbitrarily_large_hit formalize this.

The order of quantifiers is the obstruction. The resulting n depends on j and q. At n = 15 the exact witness set is {7,11,13} by A239330.hits_15. For n > 17 the full claim requires two distinct witnesses at that same n. In particular one would have j ≥ 2. The closed interval [jn,(j+1)n] would then contain an odd number of primes or exactly two. In the latter case one of three disjoint subintervals of length floor(n/3) is prime-free. A239330.parity_or_gap proves this dichotomy. The possibility of exactly two prevents inferring an unconditional odd count by this argument.

**Logged details.**

- 2026-12-14T07:16:50Z · released · 7m

**Lean files.** [`check.lean`](lean/unverified/check.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`check.lean`](lean/unverified/check.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.exists_le_of_le_pow`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A239330.hit_iff` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.hit_iff (n j : ℕ) :
  2 * j + 1 ∈ A239330.hits n ↔ 1 ≤ j ∧ 2 * j + 1 ≤ n ∧ Nat.Prime (2 * j + 1) ∧ Nat.Prime (A239330.C j n)
```

- `A239330.hit_odd` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.hit_odd {p n : ℕ} (hp : p ∈ A239330.hits n) : Odd p
```

- `A239330.positive_iff_sun` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.positive_iff_sun : (∀ (n : ℕ), 3 < n → 0 < OMA.S_oeis_a239330.a n) ↔ A239330.SunOdd
```

- `A239330.implies_sun` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.implies_sun (h : A239330.Claim) : A239330.SunOdd
```

- `A239330.hit_beyond_three` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.hit_beyond_three (h : A239330.Claim) {n : ℕ} (hn : 17 < n) :
  ∃ j, 2 ≤ j ∧ 2 * j + 1 ≤ n ∧ Nat.Prime (2 * j + 1) ∧ Nat.Prime (A239330.C j n)
```

- `A239330.two_pow_bound` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.two_pow_bound (k : ℕ) (hk : 0 < k) : 2 ^ k ≤ k * (2 ^ k).primeCounting + k + 1
```

- `A239330.cube_le_exp` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.cube_le_exp (k : ℕ) (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k
```

- `A239330.block_unbounded` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.block_unbounded {j : ℕ} (hj : j = 1 ∨ j = 2) (B : ℕ) : ∃ n, B < A239330.C j n
```

- `A239330.pc_step` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.pc_step (x : ℕ) : (x + 1).primeCounting = x.primeCounting + if Nat.Prime (x + 1) then 1 else 0
```

- `A239330.pc_two` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.pc_two (x : ℕ) (hx : 2 ≤ x) : (x + 2).primeCounting ≤ x.primeCounting + 1
```

- `A239330.block_step` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.block_step {j n : ℕ} (hj : j = 1 ∨ j = 2) (hn : 5 ≤ n) : A239330.C j (n + 1) ≤ A239330.C j n + 1
```

- `A239330.block_surjective` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.block_surjective {j : ℕ} (hj : j = 1 ∨ j = 2) (q : ℕ) (hq : 2 ≤ q) : ∃ n, 5 ≤ n ∧ A239330.C j n = q
```

- `A239330.arbitrarily_large_hit` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.arbitrarily_large_hit {j : ℕ} (hj : j = 1 ∨ j = 2) (L : ℕ) :
  ∃ n, L < n ∧ 2 * j + 1 ∈ A239330.hits n ∧ 0 < OMA.S_oeis_a239330.a n
```

- `A239330.closedCount_eq` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.closedCount_eq {j n : ℕ} (hj : 2 ≤ j) (hn : 17 < n) : A239330.closedCount (j * n) ((j + 1) * n) = A239330.C j n
```

- `A239330.empty_third` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.empty_third {x n : ℕ} (h : A239330.closedCount x (x + n) = 2) :
  ∃ y, x ≤ y ∧ y + n / 3 ≤ x + n ∧ ∀ (p : ℕ), y < p → p ≤ y + n / 3 → ¬Nat.Prime p
```

- `A239330.parity_or_gap` · line 245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.parity_or_gap (h : A239330.Claim) {n : ℕ} (hn : 17 < n) :
  ∃ j,
    2 ≤ j ∧
      2 * j + 1 ≤ n ∧
        Nat.Prime (2 * j + 1) ∧
          (Odd (A239330.closedCount (j * n) ((j + 1) * n)) ∨
            A239330.closedCount (j * n) ((j + 1) * n) = 2 ∧
              ∃ y, j * n ≤ y ∧ y + n / 3 ≤ (j + 1) * n ∧ ∀ (p : ℕ), y < p → p ≤ y + n / 3 → ¬Nat.Prime p)
```

- `A239330.hits_15` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239330.hits_15 : A239330.hits 15 = {7, 11, 13}
```

## Beaten and unfiled work

- [`oeis-a239330.lean`](unfiled/oeis-a239330.lean) · unfiled · Proof attempt for A239330: Number of odd primes p <= n with pi(n*(p+1)/2) - pi(n*(p-1)/2) prime, where pi(x) denotes the number of primes not exceeding x. · `type_of% @OMA.S_oeis_a239330.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
