# oeis-a391805

A391805: a(n) = greatest prime less than prime(n)*prime(n+1).

[Left to Solve](https://lefttosolve.com/p/oeis-a391805) · [OEIS A391805](https://oeis.org/A391805)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T11:24:59Z
- Time spent · 2 min
- Outcome · released (known_barrier)

**Approach.** Specialize the proposed infinitude to k = 6 and prove that the lower bracketing primes are unbounded.

**Where it broke.** An unconditional proof would establish the gap-six case of de Polignac's conjecture: infinitely many primes p have p + 6 as their next prime. Even the weaker infinitude of pairs of primes p and p + 6 is open.

**Salvage.** `OMA.S_oeis_a391805.index_le_primeProduct`, `OMA.S_oeis_a391805.infinite_gap_starts_of_bracketing`, `OMA.S_oeis_a391805.gap_six_of_target`

**Closeness (self-estimate).** The implication from the exact target to the open problem is proved. The target itself remains open.

**Recorded Lean result.** No error in the conditional implication.

**Dead-end summary.**

DEAD END: The target implies the gap-six case of de Polignac’s conjecture.

For any B, the k = 6 specialization supplies an index n > B + 6. Write p and q for its bracketing primes. The nth prime is at least n and the next prime is positive, so p + 6 = q > primeProduct n ≥ n > B + 6. Thus p > B. The definition of the gap excludes primes strictly between p and p + 6. This gives infinitely many distinct consecutive prime pairs six apart, and hence infinitely many pairs of primes p and p + 6.

The formal implication is `OMA.S_oeis_a391805.gap_six_of_target` in `salvage.lean`. For the status of the weaker prescribed-difference conjecture, see [Keith Conrad, Prime Patterns, §3](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/prime-patterns-1.pdf).

**Logged details.**

- 2026-12-09T11:24:59Z · released · 2m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a391805.index_le_primeProduct` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a391805.index_le_primeProduct (n : ℕ) : n ≤ OMA.S_oeis_a391805.primeProduct n
```

- `OMA.S_oeis_a391805.infinite_gap_starts_of_bracketing` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a391805.infinite_gap_starts_of_bracketing {d : ℕ}
  (h : {n | OMA.S_oeis_a391805.hasBracketingGap (OMA.S_oeis_a391805.primeProduct n) ↑d}.Infinite) :
  {p | Nat.Prime p ∧ Nat.Prime (p + d) ∧ ∀ (r : ℕ), p < r → r < p + d → ¬Nat.Prime r}.Infinite
```

- `OMA.S_oeis_a391805.gap_six_of_target` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a391805.gap_six_of_target
  (h :
    ∀ (k : ℤ),
      Even k → 4 < k → {n | OMA.S_oeis_a391805.hasBracketingGap (OMA.S_oeis_a391805.primeProduct n) k}.Infinite) :
  {p | Nat.Prime p ∧ Nat.Prime (p + 6) ∧ ∀ (r : ℕ), p < r → r < p + 6 → ¬Nat.Prime r}.Infinite
```

## Beaten and unfiled work

- [`oeis-a391805.lean`](unfiled/oeis-a391805.lean) · unfiled · Proof attempt for A391805: a(n) = greatest prime less than prime(n)*prime(n+1). · `type_of% @OMA.S_oeis_a391805.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
