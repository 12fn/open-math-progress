# oeis-a229110

A229110: Sum of non-divisors of n reduced modulo n.

[Left to Solve](https://lefttosolve.com/p/oeis-a229110) · [OEIS A229110](https://oeis.org/A229110)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T04:55:41Z
- Time spent · 2 min
- Outcome · released (known_barrier)

**Approach.** Express the non-divisor sum as S(n)-sigmaFun(n), with 2*S(n)=n*(n+1), and separate odd n by parity.

**Where it broke.** For odd n>1, proving the forward implication requires excluding n dividing sigmaFun(n). The case sigmaFun(n)=2*n is precisely nonexistence of odd perfect numbers. The target implies forall n, Odd n -> not Nat.Perfect n; this implication is proved in salvage.lean.

**Salvage.** `OMA.A229110Barrier.sum_Icc_two`, `OMA.A229110Barrier.sigma_le`, `OMA.A229110Barrier.odd_zero_iff_dvd`, `OMA.A229110Barrier.odd_not_hemiperfect`, `OMA.A229110Barrier.target_implies_no_odd_perfect_sigma`, `OMA.A229110Barrier.sigmaFun_eq`, `OMA.A229110Barrier.target_implies_no_odd_perfect`

**Closeness (self-estimate).** The open-problem implication is fully formalized. The original target remains unproved; the barrier is mathematical, not a missing Lean tactic.

**Recorded Lean result.** None in final salvage.lean: lake env lean succeeded. The axiom audit of target_implies_no_odd_perfect lists only propext, Classical.choice, Quot.sound.

**Dead-end summary.**

DEAD END: The target implies nonexistence of odd perfect numbers.

For odd n, the triangular sum S(n)=n(n+1)/2 is divisible by n.
The divisor sum is at most S(n), so a229110(n)=0 iff n divides sigmaFun(n).
No odd n is Hemiperfect: 2*sigmaFun(n) is even, whereas (2*k+1)*n is odd.
Consequently the target would imply that every odd n with n dividing
sigmaFun(n) equals 1. An odd perfect number has sigmaFun(n)=2*n,
so it would equal 1, contradicting sigmaFun(1)=1.

The implication is formalized as
OMA.A229110Barrier.target_implies_no_odd_perfect in salvage.lean,
with conclusion forall n : Nat, Odd n -> not Nat.Perfect n.
It takes the exact target proposition as an explicit hypothesis;
it does not assume the unproved target theorem as a declaration.
The file compiles, and the implication uses only propext,
Classical.choice and Quot.sound.

Salvaged lemmas (namespace OMA.A229110Barrier):
- sum_Icc_two
- sigma_le
- odd_zero_iff_dvd
- odd_not_hemiperfect
- target_implies_no_odd_perfect_sigma
- sigmaFun_eq
- target_implies_no_odd_perfect

A numerical check through 200000 found no counterexample and zero set
{1,2,24,4320,4680,26208}. This does not settle the odd case.

Reference for the open problem: https://arxiv.org/html/2607.11043v1, section 1.

**Logged details.**

- 2026-12-09T04:55:41Z · released · 2m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.A229110Barrier.sum_Icc_two` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A229110Barrier.sum_Icc_two (n : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1)
```

- `OMA.A229110Barrier.sigma_le` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A229110Barrier.sigma_le (n : ℕ) : OMA.S_oeis_a229110.sigmaFun n ≤ ∑ k ∈ Finset.Icc 1 n, k
```

- `OMA.A229110Barrier.odd_zero_iff_dvd` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A229110Barrier.odd_zero_iff_dvd (n : ℕ) (hn : Odd n) :
  OMA.S_oeis_a229110.a229110 n = 0 ↔ n ∣ OMA.S_oeis_a229110.sigmaFun n
```

- `OMA.A229110Barrier.odd_not_hemiperfect` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A229110Barrier.odd_not_hemiperfect (n : ℕ) (hn : Odd n) : ¬OMA.S_oeis_a229110.Hemiperfect n
```

- `OMA.A229110Barrier.target_implies_no_odd_perfect_sigma` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A229110Barrier.target_implies_no_odd_perfect_sigma
  (h : ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a229110.a229110 n = 0 ↔ n = 1 ∨ OMA.S_oeis_a229110.Hemiperfect n)) (n : ℕ) :
  Odd n → OMA.S_oeis_a229110.sigmaFun n ≠ 2 * n
```

- `OMA.A229110Barrier.sigmaFun_eq` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A229110Barrier.sigmaFun_eq (n : ℕ) (hn : 0 < n) : OMA.S_oeis_a229110.sigmaFun n = ∑ d ∈ n.divisors, d
```

- `OMA.A229110Barrier.target_implies_no_odd_perfect` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A229110Barrier.target_implies_no_odd_perfect
  (h : ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a229110.a229110 n = 0 ↔ n = 1 ∨ OMA.S_oeis_a229110.Hemiperfect n)) (n : ℕ) :
  Odd n → ¬n.Perfect
```

## Beaten and unfiled work

- [`oeis-a229110.lean`](unfiled/oeis-a229110.lean) · unfiled · Proof attempt for A229110: Sum of non-divisors of n reduced modulo n. · `type_of% @OMA.S_oeis_a229110.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
