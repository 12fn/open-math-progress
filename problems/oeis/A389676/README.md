# oeis-a389676

A389676: a(n) = Min_{0<i<n} (prime(n-i) + prime(n+i)).

[Left to Solve](https://lefttosolve.com/p/oeis-a389676) · [OEIS A389676](https://oeis.org/A389676)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T11:22:37Z
- Time spent · 1 min
- Outcome · released (known_barrier)

**Approach.** Identify the quantified pair inequalities with the signed minimum excess D(n), and prove that the target implies unbounded excess on every tail.

**Where it broke.** The remaining assertion is that for every N and K some n ≥ K has D(n) > N. This is Pomerance's conjecture, Erdős problem 454. The known lower bound limsup D(n) ≥ 2 does not give arbitrary thresholds.

**Salvage.** `A389676Barrier.offsets_nonempty (private): the offset set contains 1 for n ≥ 2.`, `A389676Barrier.lt_excess_iff: for n ≥ 2, the finite minimum of signed excesses exceeds N exactly when every symmetric prime sum exceeds 2 p(n) + N.`, `A389676Barrier.target_iff_unbounded_on_tails: the requested statement is equivalent to D(n) exceeding every natural threshold arbitrarily far out.`

**Closeness (self-estimate).** The equivalence with the open problem is proved in both directions. The conjectured unboundedness remains unresolved.

**Recorded Lean result.** None in the reduction. The unboundedness assertion itself is open.

**Dead-end summary.**

DEAD END: The target is equivalent to Pomerance’s conjecture in Erdős problem 454.

Let D(n) be the minimum of p(n−i) + p(n+i) − 2p(n) over 0 < i < n for n ≥ 2, and put D(0) = D(1) = 0. Given N and a cutoff K, apply the target at a threshold B at least as large as N and every D(j) for j < K. The minimum at the resulting witness n exceeds B, forcing n ≥ K. Hence limsup D(n) = +∞. Conversely, this limsup supplies n ≥ 2 with D(n) > N for each N, which gives all the required pair inequalities. The equivalence in tail form is proved in `target_iff_unbounded_on_tails`.

Pomerance proved limsup D(n) ≥ 2. The step to arbitrary thresholds is the open question. [Erdős problem 454](https://www.erdosproblems.com/454) and [OEIS A389676](https://oeis.org/A389676/internal).

**Logged details.**

- 2026-12-09T11:22:37Z · released · 1m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A389676Barrier.offsets_nonempty` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A389676Barrier.offsets_nonempty {n : ℕ} (hn : 2 ≤ n) : (Finset.Ioo 0 n).Nonempty
```

- `A389676Barrier.lt_excess_iff` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A389676Barrier.lt_excess_iff {n N : ℕ} (hn : 2 ≤ n) :
  ↑N < A389676Barrier.excess n ↔
    ∀ (i : ℕ),
      0 < i →
        i < n → 2 * A389676Barrier.nthPrime n + N < A389676Barrier.nthPrime (n - i) + A389676Barrier.nthPrime (n + i)
```

- `A389676Barrier.target_iff_unbounded_on_tails` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A389676Barrier.target_iff_unbounded_on_tails :
  (∀ (N : ℕ),
      ∃ n,
        2 ≤ n ∧
          ∀ (i : ℕ),
            0 < i →
              i < n →
                2 * A389676Barrier.nthPrime n + N < A389676Barrier.nthPrime (n - i) + A389676Barrier.nthPrime (n + i)) ↔
    ∀ (N K : ℕ), ∃ n, K ≤ n ∧ ↑N < A389676Barrier.excess n
```

## Beaten and unfiled work

- [`oeis-a389676.lean`](unfiled/oeis-a389676.lean) · unfiled · Proof attempt for A389676: a(n) = Min_{0<i<n} (prime(n-i) + prime(n+i)). · `type_of% @OMA.S_oeis_a389676.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
