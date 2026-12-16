# OeisA40.conjecture.R1.H2

[Left to Solve](https://lefttosolve.com/p/OeisA40.conjecture.R1.H2) · [OEIS A000040](https://oeis.org/A000040)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-15T11:04:59Z
- Time spent · 3 min
- Outcome · released (known_barrier)

**Approach.** Prove a necessary uniform prime-gap bound by applying log t ≤ t − 1 to log p/log q and p/q, then bound q via Chebyshev's ψ at q − 1.

**Where it broke.** H2 implies Cramér's open prime-gap conjecture. For the one-based primes p = p_n and q = p_(n+1), it implies q − p < (3/2)(log p)^2 for every n > 3000000. In particular primeGap k = O((log (Nat.nth Nat.Prime k))^2) as k tends to infinity. The missing step is unconditional control of every gap at the sharper threshold q < exp(exp(1/n) log p).

**Salvage.** `OrdowskiBarrier.sub_le_mul_log_sub_log`, `OrdowskiBarrier.nth_prime_upper`, `OrdowskiBarrier.gap_of_loglog`, `OrdowskiBarrier.gap_bound_of_H2`, `OrdowskiBarrier.cramer_of_H2`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** None in the implication. OrdowskiBarrier.cramer_of_H2 uses only propext, Classical.choice and Quot.sound. H2 is its hypothesis.

**Dead-end summary.**

DEAD END: H2 implies Cramér’s conjecture on consecutive prime gaps. The implication is kernel-checked as `OrdowskiBarrier.cramer_of_H2` in `salvage.lean`.

Let \(p=p_n, q=p_{n+1}\) with one-based indices and \(n>3{,}000{,}000\). Apply \(y-x\le y(\log y-\log x)\) to \((\log p,\log q)\) and \((p,q)\). H2 gives
\[
\log q-\log p<\frac{\log q}{n},\qquad
q-p<\frac{q\log q}{n}.
\]
Thus \(\log q\le1.01\log p\). Since \(\pi(q-1)=n\), Chebyshev’s bounds give
\[
(q-1)\log 2-\log q\le\psi(q-1)\le n\log q.
\]
It follows that \(q\log 2\le(n+2)\log q\) and hence \(q\le1.46n\log q\). Combining the inequalities yields
\[
q-p<1.46(1.01)^2(\log p)^2<\tfrac32(\log p)^2.
\]
This proves the big-O form of Cramér’s conjecture conditional on H2. With the prime number theorem the same argument even gives \(\limsup (q-p)/(\log p)^2\le1\). A bound on the density of exceptions cannot supply the required estimate for every gap.

**Logged details.**

- 2026-12-15T11:04:59Z · released · 3m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean), [`test.lean`](lean/test.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OrdowskiBarrier.sub_le_mul_log_sub_log` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OrdowskiBarrier.sub_le_mul_log_sub_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : y - x ≤ y * (Real.log y - Real.log x)
```

- `OrdowskiBarrier.nth_prime_upper` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OrdowskiBarrier.nth_prime_upper {n : ℕ} (hn : 1000 ≤ ↑n) :
  ↑(Nat.nth Nat.Prime n) ≤ 1.46 * ↑n * Real.log ↑(Nat.nth Nat.Prime n)
```

- `OrdowskiBarrier.gap_of_loglog` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OrdowskiBarrier.gap_of_loglog {p q n : ℝ} (hp : 1 < p) (hq : 1 < q) (hn : 1000 ≤ n) (hcount : q ≤ 1.46 * n * Real.log q)
  (h : Real.log (Real.log q) - Real.log (Real.log p) < 1 / n) : q - p < 3 / 2 * Real.log p ^ 2
```

- `OrdowskiBarrier.gap_bound_of_H2` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OrdowskiBarrier.gap_bound_of_H2 (h : OMA.R_OeisA40_conjecture_R1.H2) (k : ℕ) (hk : 3000000 ≤ k) :
  ↑(primeGap k) < 3 / 2 * Real.log ↑(Nat.nth Nat.Prime k) ^ 2
```

- `OrdowskiBarrier.cramer_of_H2` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OrdowskiBarrier.cramer_of_H2 (h : OMA.R_OeisA40_conjecture_R1.H2) :
  (fun k => ↑(primeGap k)) =O[Filter.atTop] fun k => Real.log ↑(Nat.nth Nat.Prime k) ^ 2
```

### [`test.lean`](lean/test.lean)

**verified.**

No named theorems or lemmas found.

## Beaten and unfiled work

- [`OeisA40.conjecture.R1.H2.lean`](unfiled/OeisA40.conjecture.R1.H2.lean) · unfiled · Proof attempt for OeisA40.conjecture.R1.H2 · `OMA.R_OeisA40_conjecture_R1.H2` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
