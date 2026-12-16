# oeis-a254687

A254687: Number of decompositions of 2n into sums of two primes p1 < p2 such that p2-p1-1 is also a prime.

[Left to Solve](https://lefttosolve.com/p/oeis-a254687) · [OEIS A254687](https://oeis.org/A254687)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T04:21:37Z
- Time spent · 2 min
- Outcome · released (known_barrier)

**Approach.** Extract a prime pair from the nonempty finite set counted by a(n), then prove that the exact zero-set conjecture implies the full strong (binary) Goldbach conjecture.

**Where it broke.** An unconditional proof that a(n) is nonzero for every positive n outside {1,2,3,4,6,18,79} would establish strong Goldbach. For such n a counted p yields primes p and q=2*n-p with p+q=2*n. For the remaining n>=2 use 4=2+2, 6=3+3, 8=3+5, 12=5+7, 36=17+19, and 158=7+151. Thus no finite exception remains in the implication.

**Salvage.** `OMA.S_oeis_a254687.witness_of_nonzero: a(n) != 0 supplies primes p<q with p+q=2*n and q-p-1 prime.`, `OMA.S_oeis_a254687.exceptional_goldbach: every listed exceptional n>=2 has an explicit Goldbach decomposition.`, `OMA.S_oeis_a254687.target_implies_goldbach: the exact target implies every 2*n with n>=2 is a sum of two primes.`, `OMA.S_oeis_a254687.target_implies_strong_goldbach: the exact target implies every even m>=4 is a sum of two primes.`

**Closeness (self-estimate).** A complete kernel-checked implication to a specific well-known open conjecture; no unconditional proof or counterexample of the target.

**Recorded Lean result.** None in salvage.lean: all four lemmas compile, and each axiom report is exactly [propext, Classical.choice, Quot.sound]. The target itself remains unproved.

**Dead-end summary.**

DEAD END: The exact A254687 zero-set conjecture implies the full strong Goldbach conjecture.

For n>=2 outside {1,2,3,4,6,18,79}, the target gives a(n)!=0.
A member p of the finite set counted by a(n) supplies primes p and
q=2*n-p with p+q=2*n. The six remaining n>=2 have the explicit
prime decompositions 4=2+2, 6=3+3, 8=3+5, 12=5+7, 36=17+19,
and 158=7+151. The case n=1 is outside Goldbach's range.
Consequently every even integer m>=4 is a sum of two primes.

This implication is proved in salvage.lean as
OMA.S_oeis_a254687.target_implies_strong_goldbach, with helper lemmas
witness_of_nonzero, exceptional_goldbach, and target_implies_goldbach.
All four declarations compile and depend only on propext,
Classical.choice, and Quot.sound. The exact definition of a is copied;
the conjecture is a hypothesis, and no unproved declaration is invoked.

The strong (binary) Goldbach conjecture is the specific known barrier.
See section 4 of https://www.cs.umd.edu/~gasarch/open/bb.pdf.
No converse implication or proof of the A254687 conjecture is asserted.

An exact sieve computation for 1<=n<=10000 gives zero set
{1,2,3,4,6,18,79}, with the first forty terms matching OEIS.
This finite evidence does not settle the universal prime-existence claim.

**Logged details.**

- 2026-12-09T04:21:37Z · released · 2m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a254687.witness_of_nonzero` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a254687.witness_of_nonzero {n : ℕ} (h : OMA.S_oeis_a254687.a n ≠ 0) :
  ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = 2 * n ∧ Nat.Prime (q - p - 1)
```

- `OMA.S_oeis_a254687.exceptional_goldbach` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a254687.exceptional_goldbach {n : ℕ} (hn : 2 ≤ n) (he : n ∈ {1, 2, 3, 4, 6, 18, 79}) :
  ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n
```

- `OMA.S_oeis_a254687.target_implies_goldbach` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a254687.target_implies_goldbach
  (H : ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a254687.a n = 0 ↔ n ∈ {1, 2, 3, 4, 6, 18, 79})) (n : ℕ) :
  2 ≤ n → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n
```

- `OMA.S_oeis_a254687.target_implies_strong_goldbach` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a254687.target_implies_strong_goldbach
  (H : ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a254687.a n = 0 ↔ n ∈ {1, 2, 3, 4, 6, 18, 79})) (m : ℕ) :
  4 ≤ m → Even m → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m
```

## Beaten and unfiled work

- [`oeis-a254687.lean`](unfiled/oeis-a254687.lean) · unfiled · Proof attempt for A254687: Number of decompositions of 2n into sums of two primes p1 < p2 such that p2-p1-1 is also a prime. · `type_of% @OMA.S_oeis_a254687.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
