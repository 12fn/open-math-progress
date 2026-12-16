# oeis-a242720

A242720: Smallest even k such that the pair {k-3,k-1} is not a twin prime pair and lpf(k-1) > lpf(k-3) >= prime(n), where lpf = least prime

[Left to Solve](https://lefttosolve.com/p/oeis-a242720) · [OEIS A242720](https://oeis.org/A242720)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T12:34:18Z
- Time spent · 8 min
- Outcome · started → released (gap)

**Approach.** Reduce to: for every prime p >= 3 there are primes p <= q <= r with q*r + 2 prime and q*r + 3 <= p^4 (then k = q*r + 3 works, since lpf(q*r) = q < q*r + 2 = lpf(q*r + 2) and q*r is composite). The reduction and the cases p <= 13 are kernel-checked; the existence statement for all p was then attacked by sieve reasoning and by algebraic families.

**Where it broke.** The existence step for arbitrary p. Any witness has k - 3 = q*t with q = lpf >= p, t > 1 free of primes < q, and q*t + 2 free of primes <= q, all below p^4: two simultaneous roughness conditions at level z = p on a range of length z^3 (dimension-2 sieve, u = 3 < sifting limit 4.27), or, with q*t + 2 prime, the linear sieve on shifted primes at s = 2 where the lower bound vanishes. Algebraic families do not remove a condition (q^2 + 2 is divisible by 3 for q != 3; q^a, x^2 - 1 etc. still need a second rough value). No effective theorem covering every p exists on paper, and none of the needed sieve machinery is in Mathlib.

**Salvage.** `A242720Salvage.witness_of_semiprime`, `A242720Salvage.pr_prime`, `A242720Salvage.three_le_pr`, `A242720Salvage.main_of_semiprime_shift`, `A242720Salvage.small_thresholds`

**Closeness (self-estimate).** 5/100

**Recorded Lean result.** none: the remaining hypothesis H of main_of_semiprime_shift (forall prime p >= 3, exists primes p <= q <= r, (q*r+2).Prime and q*r+3 <= p^4) is unproved

**Dead-end summary.**

DEAD END: the quartic bound a(n) <= prime(n)^4 for all n reduces (kernel-checked) to: for every prime p >= 3 there are primes p <= q <= r with q*r + 2 prime and q*r + 3 <= p^4. More generally every witness is k = q*t + 3 with q = lpf(k-3) >= p, t > 1 free of primes < q and q*t + 2 free of primes <= q. That is two simultaneous roughness conditions at level p on numbers below p^4: a dimension-2 sieve with u = 3 (sifting limit about 4.27), or a linear sieve on shifted primes at s = 2 where the lower bound vanishes. No algebraic family removes one condition (q^2 + 2 is divisible by 3 for q != 3). Numerically the claim holds with exponent about 2.27 for all primes p < 20000. Kernel-checked salvage (salvage.lean): witness_of_semiprime, pr_prime, three_le_pr, main_of_semiprime_shift, small_thresholds (p <= 13). Missing: an effective existence theorem for every p; not available on paper or in Mathlib.

**Logged details.**

- 2026-12-09T12:34:18Z · started · fable-arm
- 2026-12-09T12:43:18Z · released · 8m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A242720Salvage.witness_of_semiprime` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242720Salvage.witness_of_semiprime {p q r B : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r) (hq3 : 3 ≤ q) (hpq : p ≤ q)
  (hqr : q ≤ r) (hP : Nat.Prime (q * r + 2)) (hB : q * r + 3 ≤ B) :
  ∃ k, Even k ∧ k ≤ B ∧ ¬(Nat.Prime (k - 3) ∧ Nat.Prime (k - 1)) ∧ (k - 3).minFac < (k - 1).minFac ∧ p ≤ (k - 3).minFac
```

- `A242720Salvage.pr_prime` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242720Salvage.pr_prime (n : ℕ) : Nat.Prime (A242720Salvage.pr n)
```

- `A242720Salvage.three_le_pr` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242720Salvage.three_le_pr {n : ℕ} (hn : 2 ≤ n) : 3 ≤ A242720Salvage.pr n
```

- `A242720Salvage.main_of_semiprime_shift` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242720Salvage.main_of_semiprime_shift
  (H :
    ∀ (p : ℕ),
      Nat.Prime p →
        3 ≤ p → ∃ q r, Nat.Prime q ∧ Nat.Prime r ∧ p ≤ q ∧ q ≤ r ∧ Nat.Prime (q * r + 2) ∧ q * r + 3 ≤ p ^ 4)
  (n : ℕ) :
  2 ≤ n →
    ∃ k,
      Even k ∧
        k ≤ A242720Salvage.pr n ^ 4 ∧
          ¬(Nat.Prime (k - 3) ∧ Nat.Prime (k - 1)) ∧
            (k - 3).minFac < (k - 1).minFac ∧ A242720Salvage.pr n ≤ (k - 3).minFac
```

- `A242720Salvage.small_thresholds` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242720Salvage.small_thresholds (p : ℕ) (hp : Nat.Prime p) (h3 : 3 ≤ p) (h13 : p ≤ 13) :
  ∃ q r, Nat.Prime q ∧ Nat.Prime r ∧ p ≤ q ∧ q ≤ r ∧ Nat.Prime (q * r + 2) ∧ q * r + 3 ≤ p ^ 4
```

## Beaten and unfiled work

- [`oeis-a242720.lean`](unfiled/oeis-a242720.lean) · unfiled · Proof attempt for A242720: Smallest even k such that the pair {k-3,k-1} is not a twin prime pair and lpf(k-1) > lpf(k-3) >= prime(n), where lpf = least prime · `type_of% @OMA.S_oeis_a242720.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
