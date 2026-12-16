# oeis-a254688

A254688: Number of decompositions of 2n into sums of two primes p1 < p2 such that p2-p1+1 is also a prime.

[Left to Solve](https://lefttosolve.com/p/oeis-a254688) · [OEIS A254688](https://oeis.org/A254688)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T04:21:16Z
- Time spent · 1 min
- Outcome · released (known_barrier)

**Approach.** Prove that the exact A254688 claim implies the full strong (binary) Goldbach conjecture, by dropping the order and prime-difference conditions and proving the exceptional cases explicitly.

**Where it broke.** The unconditional existence of prime p and q with p+q=2*n for every n>=2 is the strong Goldbach conjecture. A254688 supplies this for every n outside {1,2,3,7,19,31,139}; n=1 is irrelevant, and the other six cases are 4=2+2, 6=3+3, 14=3+11, 38=7+31, 62=3+59, 278=7+271. Consequently a proof of A254688 would settle strong Goldbach for every even integer greater than two.

**Salvage.** `A254688Barrier.exceptional_goldbach: explicit Goldbach decompositions for every excluded index n>=2.`, `A254688Barrier.claim_implies_goldbach_doubles: Claim -> forall n>=2, exists prime p q with p+q=2*n.`, `A254688Barrier.claim_implies_strong_goldbach: Claim -> forall m, Even m -> 2<m -> exists prime p q with p+q=m.`

**Closeness (self-estimate).** The reduction to a specific well-known open problem is fully proved in Lean. No unconditional proof or counterexample to the target is obtained.

**Recorded Lean result.** None in salvage.lean: all three lemmas compile. Their printed axiom dependencies are exactly propext, Classical.choice, and Quot.sound. The original A254688 target remains unproved.

**Dead-end summary.**

DEAD END: A254688 implies the full strong Goldbach conjecture.

For n >= 2 outside {1,2,3,7,19,31,139}, the asserted primes already sum to 2n. Discard the strict inequality and the condition that their difference plus one is prime. For the excluded indices relevant to Goldbach, use 4=2+2, 6=3+3, 14=3+11, 38=7+31, 62=3+59, and 278=7+271. All summands are prime. Every even m>2 has m=2n with n>=2, so these cases together prove the precise implication from A254688 to strong Goldbach.

The implication is kernel-checked in salvage.lean:
- A254688Barrier.exceptional_goldbach
- A254688Barrier.claim_implies_goldbach_doubles
- A254688Barrier.claim_implies_strong_goldbach

All three compile and depend only on propext, Classical.choice, and Quot.sound. The proposition Claim is copied exactly from the requested target; the lemmas do not use the unproved main theorem. No target proof or refutation is claimed.

Independent sieve computation for every 1<=n<=10000 found exactly the zeros {1,2,3,7,19,31,139}. This finite check is consistent with the conjecture but does not resolve the infinite quantifier.

References: https://oeis.org/A254688/internal; https://sweet.ua.pt/tos/goldbach.html (strong Goldbach stated as an unsolved problem).

**Logged details.**

- 2026-12-09T04:21:16Z · released · 1m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A254688Barrier.exceptional_goldbach` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A254688Barrier.exceptional_goldbach (n : ℕ) (hn : 2 ≤ n) (he : n ∈ {1, 2, 3, 7, 19, 31, 139}) :
  ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n
```

- `A254688Barrier.claim_implies_goldbach_doubles` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A254688Barrier.claim_implies_goldbach_doubles (h : A254688Barrier.Claim) (n : ℕ) :
  2 ≤ n → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n
```

- `A254688Barrier.claim_implies_strong_goldbach` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A254688Barrier.claim_implies_strong_goldbach (h : A254688Barrier.Claim) (m : ℕ) :
  Even m → 2 < m → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m
```

## Beaten and unfiled work

- [`oeis-a254688.lean`](unfiled/oeis-a254688.lean) · unfiled · Proof attempt for A254688: Number of decompositions of 2n into sums of two primes p1 < p2 such that p2-p1+1 is also a prime. · `type_of% @OMA.S_oeis_a254688.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
