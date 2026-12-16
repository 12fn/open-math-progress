# oeis-a268081

A268081: Least positive integer k such that 3^n-1 and k^n-1 are relatively prime.

[Left to Solve](https://lefttosolve.com/p/oeis-a268081) · [OEIS A268081](https://oeis.org/A268081)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T18:54:24Z
- Time spent · 2 min
- Outcome · released (known_barrier)

**Approach.** Prove that the set of positive n with a(n) = 2 equals the set of positive n with gcd(2^n - 1, 3^n - 1) = 1.

**Where it broke.** The remaining statement is the (2,3) case of the integer Ailon–Rudnick conjecture. If a(n) = 2, the defining set is nonempty since its empty infimum would be 0. Thus 2 belongs to the defining set and gcd(2^n - 1, 3^n - 1) = 1. Infinitely many such n would prove this open case. Conversely, for n ≥ 1, k = 1 gives gcd 3^n - 1 ≥ 2, so gcd 1 at k = 2 forces a(n) = 2.

**Salvage.** `OMA.S_oeis_a268081.gcd_eq_one_of_a_eq_two`, `OMA.S_oeis_a268081.a_eq_two_of_gcd_eq_one`, `OMA.S_oeis_a268081.a268081_set_eq_a086892`, `OMA.S_oeis_a268081.a268081_iff_ailon_rudnick_two_three`

**Closeness (self-estimate).** 5/100

**Dead-end summary.**

DEAD END: The infinitude claim is equivalent to the (2,3) case of the integer Ailon–Rudnick conjecture.

For n ≥ 1, let S be the defining set for a(n). If inf S = 2, then S is nonempty since inf ∅ = 0 in ℕ. Hence 2 ∈ S, giving gcd(2^n − 1, 3^n − 1) = 1. Conversely, gcd 1 puts 2 in S and 1 is excluded since gcd(3^n − 1, 0) = 3^n − 1 ≥ 2. Thus the two sets of positive exponents coincide. The Lean theorem `a268081_iff_ailon_rudnick_two_three` proves the equivalence.

The bases are multiplicatively independent by unique factorization and gcd(2 − 1, 3 − 1) = 1. The missing infinitude statement is precisely the special case identified in [Levin’s discussion](https://www.math.columbia.edu/~goldfeld/JNT-ALevin.pdf#page=14) of the [Ailon–Rudnick conjecture](https://arxiv.org/abs/math/0202102) and in [A086892](https://oeis.org/A086892). Restriction to prime exponents alone does not force coprimality. For example, n = 11 gives gcd 23.

**Logged details.**

- 2026-12-13T18:54:24Z · released · 2m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a268081.gcd_eq_one_of_a_eq_two` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a268081.gcd_eq_one_of_a_eq_two {n : ℕ} (h : OMA.S_oeis_a268081.a n = 2) : (2 ^ n - 1).gcd (3 ^ n - 1) = 1
```

- `OMA.S_oeis_a268081.a_eq_two_of_gcd_eq_one` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a268081.a_eq_two_of_gcd_eq_one {n : ℕ} (hn : 1 ≤ n) (h : (2 ^ n - 1).gcd (3 ^ n - 1) = 1) :
  OMA.S_oeis_a268081.a n = 2
```

- `OMA.S_oeis_a268081.a268081_set_eq_a086892` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a268081.a268081_set_eq_a086892 :
  {n | 1 ≤ n ∧ OMA.S_oeis_a268081.a n = 2} = {n | 1 ≤ n ∧ (2 ^ n - 1).gcd (3 ^ n - 1) = 1}
```

- `OMA.S_oeis_a268081.a268081_iff_ailon_rudnick_two_three` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a268081.a268081_iff_ailon_rudnick_two_three :
  {n | 1 ≤ n ∧ OMA.S_oeis_a268081.a n = 2}.Infinite ↔ {n | 1 ≤ n ∧ (2 ^ n - 1).gcd (3 ^ n - 1) = 1}.Infinite
```

## Beaten and unfiled work

- [`oeis-a268081.lean`](unfiled/oeis-a268081.lean) · unfiled · Proof attempt for A268081: Least positive integer k such that 3^n-1 and k^n-1 are relatively prime. · `type_of% @OMA.S_oeis_a268081.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
