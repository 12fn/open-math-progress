# oeis-a258802

A258802: Least base b >= 2 such that prime(n) is an absolute prime in base b with at least 2 distinct digits or 0 if no such base exists.

[Left to Solve](https://lefttosolve.com/p/oeis-a258802) · [OEIS A258802](https://oeis.org/A258802)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T07:05:16Z
- Time spent · 18 min
- Outcome · released (known_barrier)

**Approach.** Prove the implication to Chai Wah Wu’s 2015 absolute-prime base conjecture OEIS A258778. Analyze both larger and smaller two-digit reversals and the possibility of longer digit strings with a bounded alphabet.

**Where it broke.** The universal existence direction implies OEIS A258778. For n > 2 the nth prime p is at least 5. A good base cannot exceed p (one digit), equal p (10 swaps to 1), or equal p−1 (11). Every permutation in the definition of A258778 is a list permutation, so its least absolute base is at most this good base and hence strictly below p−1. This is exactly the conjecture in https://oeis.org/A258778. The missing step for p > 100000 is to produce a qualifying base, even with the weaker digit requirement of A258778.

**Salvage.** `A258802.pair_digits`, `A258802.base_bound`, `A258802.five_le_of_good`, `A258802.implies_A258778`, `A258802.pair_iff`, `A258802.desc_iff`, `A258802.leading_one_iff`, `A258802.square_iff`, `A258802.no_low_zero`, `A258802.modulus_pos`, `A258802.modulus_coprime`, `A258802.dvd_modulus`, `A258802.block_pair`, `A258802.force_long`, `A258802.decode`, `A258802.code_bounds`, `A258802.weight_bound`, `A258802.weights_summable`, `A258802.sparse_summable`, `A258802.prime_outside_sparse`, `A258802.unbounded_digits`, `A258802.test_iff`, `A258802.smaller`, `A258802.trial_good`, `A258802.seek_good`, `A258802.batch_good`, `A258802.chunks_good`, `A258802.checked_0`, `A258802.checked_1`, `A258802.checked_2`, `A258802.checked_3`, `A258802.checked_4`, `A258802.checked_5`, `A258802.checked_6`, `A258802.checked_7`, `A258802.checked_8`, `A258802.checked_9`, `A258802.checked_10`, `A258802.checked_11`, `A258802.checked_12`, `A258802.checked_13`, `A258802.checked_14`, `A258802.checked_15`, `A258802.checked_16`, `A258802.checked_17`, `A258802.checked_18`, `A258802.checked_19`, `A258802.finite_good`, `A258802.finite_iff`, `A258802.exact_implication`, `A258802.factor_cycle`, `A258802.common_divisor`, `A258802.abs_or_rep`, `A258802.ones_mod`, `A258802.rep_divides`, `A258802.trivial_abs`, `A258802.least_exists`, `A258802.split_iff`

**Closeness (self-estimate).** 12/100

**Recorded Lean result.** REJECTED: lint: forbidden: 'sorry'. The unrestricted existence direction is still missing.

**Dead-end summary.**

DEAD END: A258802 implies Chai Wah Wu’s absolute-prime base conjecture [A258778](https://oeis.org/A258778), stated in 2015. For n > 2 put p = prime(n). A good base b cannot exceed p, since there would be just one digit. At b = p the swap of 10 evaluates to 1, and at b = p−1 the digits of 11 coincide. Hence b < p−1. Every digit list in the permutations list evaluates to a prime, so the minimum in A258778 is at most b. This proves its conjectured strict inequality. See A258802.exact_implication.

The converse needs only the extra case of a prime repunit in some base b < p−1. Indeed if the least absolute base has a single repeated digit, that digit divides p and is less than p, hence equals 1. Reducing the string of ones modulo b+1 gives 0 or 1. Primality rules out 0, so b(b+1) divides p−1. See A258802.split_iff.

A258802.finite_iff checks all primes through 100000. For p ≥ 7 in that range there is a leading digit 2 ≤ a ≤ 101 with a(a+1) ≤ p and a + (p div a)(p mod a) prime. Following the least prime factor of a failed swap can cycle, since at p = 193 the digits 5 and 7 give 119 and 115 with least factors 7 and 5.

A258802.unbounded_digits rules out every fixed digit bound even allowing arbitrary length. For J ≥ 2 take B = J^24 and a prime t > B² congruent to 1 modulo (B²)!. Take M to be the product of the integers from 1 to t² not divisible by t. For primes p > t³ congruent to t modulo M, bases b ≤ B have p ≡ 1 modulo b² and a zero digit. For two distinct positive digits a,c < J with p = ba+c, the number E = a²+c(t−c) divides M and hence a(a+bc). Since a < E < a+bc, the reverse is composite. For longer strings in b > B, reading the digits in base J gives m with m^16 ≤ p and b² ≤ p. Each pair (b,m) determines p and log(p)/p ≤ 8/(b^(3/2)m²). These weights are summable, whereas the sum of log(p)/p over primes in this progression diverges. Thus arbitrarily large primes require a digit ≥ J in any good base. Existence with unbounded digits remains open.

**Logged details.**

- 2026-12-13T07:05:16Z · released · 18m

**Lean files.** [`all.lean`](lean/all.lean), [`bench.lean`](lean/bench.lean), [`cert.lean`](lean/unverified/cert.lean), [`checks.lean`](lean/unverified/checks.lean), [`finalaudit.lean`](lean/unverified/finalaudit.lean), [`finite.lean`](lean/unverified/finite.lean), [`full.lean`](lean/full.lean), [`header.lean`](lean/header.lean), [`helpers.lean`](lean/unverified/helpers.lean), [`imp.lean`](lean/unverified/imp.lean), [`lookup.lean`](lean/unverified/lookup.lean), [`more.lean`](lean/unverified/more.lean), [`neighbour.lean`](lean/unverified/neighbour.lean), [`rel.lean`](lean/rel.lean), [`relation.lean`](lean/unverified/relation.lean), [`run.lean`](lean/run.lean), [`Salvage.lean`](lean/Salvage.lean), [`sample.lean`](lean/unverified/sample.lean), [`short.lean`](lean/unverified/short.lean), [`speed.lean`](lean/speed.lean), [`start.lean`](lean/unverified/start.lean)

## Lemma index

### [`all.lean`](lean/all.lean)

**verified.**

- `A258802.pair_digits` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.pair_digits {p b c a : ℕ} (hb : 2 ≤ b) (hc : c < b) (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
  b.digits p = [c, a]
```

- `A258802.base_bound` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.base_bound {p b : ℕ} (hp : Nat.Prime p) (hg : GoodBase p b) : b < p - 1
```

- `A258802.five_le_of_good` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.five_le_of_good {p : ℕ} (hp : Nat.Prime p) (h : ∃ b, GoodBase p b) : 5 ≤ p
```

- `A258802.implies_A258778` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.implies_A258778 (h : ∀ (p : ℕ), Nat.Prime p → ((∃ b, GoodBase p b) ↔ 5 ≤ p)) (n : ℕ) :
  2 < n →
    sInf {b | 2 ≤ b ∧ ∀ l ∈ (b.digits (Nat.nth Nat.Prime (n - 1))).permutations, Nat.Prime (Nat.ofDigits b l)} <
      Nat.nth Nat.Prime (n - 1) - 1
```

- `A258802.pair_iff` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.pair_iff {p b c a : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : c < b) (ha : 0 < a) (hab : a < b)
  (he : p = c + b * a) : GoodBase p b ↔ c ≠ a ∧ Nat.Prime (a + b * c)
```

- `A258802.desc_iff` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.desc_iff {p a : ℕ} (hp : Nat.Prime p) (ha : 2 ≤ a) (hl : a * (a + 1) ≤ p) :
  GoodBase p (p / a) ↔ Nat.Prime (a + p / a * (p % a))
```

- `A258802.leading_one_iff` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.leading_one_iff {p c : ℕ} (hp : Nat.Prime p) (hc : 2 ≤ c) (hl : 2 * c < p) :
  GoodBase p (p - c) ↔ Nat.Prime (1 + (p - c) * c)
```

- `A258802.square_iff` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.square_iff {p : ℕ} (hp : Nat.Prime p) :
  (∃ c, 2 ≤ c ∧ 2 * c < p ∧ GoodBase p (p - c)) ↔ ∃ x q, 0 < x ∧ x + 4 ≤ p ∧ Nat.Prime q ∧ p ^ 2 + 4 = x ^ 2 + 4 * q
```

- `A258802.no_low_zero` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.no_low_zero {p b : ℕ} (hp : 1 < p) (hg : GoodBase p b) : ¬p ≡ 1 [MOD b ^ 2]
```

- `A258802.modulus_pos` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.modulus_pos (t : ℕ) : 0 < modulus t
```

- `A258802.modulus_coprime` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.modulus_coprime {t : ℕ} (ht : Nat.Prime t) : t.Coprime (modulus t)
```

- `A258802.dvd_modulus` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.dvd_modulus {t n : ℕ} (hn : 0 < n) (hl : n ≤ t ^ 2) (h : ¬t ∣ n) : n ∣ modulus t
```

- `A258802.block_pair` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.block_pair {p t b a c : ℕ} (hpt : t ^ 3 < p) (hr : p ≡ t [MOD modulus t]) (ha : 0 < a) (hc : 0 < c)
  (hat : a ^ 2 < t) (hct : c ^ 2 < t) (hne : c ≠ a) (he : p = c + b * a) (hq : Nat.Prime (a + b * c)) : False
```

- `A258802.force_long` · line 213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.force_long {J B t p b : ℕ} (hJB : J ≤ B) (ht : B ^ 2 < t) (ht1 : t ≡ 1 [MOD (B ^ 2).factorial])
  (hp : Nat.Prime p) (hpt : t ^ 3 < p) (hr : p ≡ t [MOD modulus t]) (hg : GoodBase p b) (hs : ∀ d ∈ b.digits p, d < J) :
  B < b ∧ 2 < (b.digits p).length
```

- `A258802.decode` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.decode {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p) (hs : ∀ d ∈ b.digits p, d < J) :
  J.digits (encode J b p) = b.digits p
```

- `A258802.code_bounds` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.code_bounds {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p) (hs : ∀ d ∈ b.digits p, d < J) (hb : J ^ 24 < b)
  (hl : 2 < (b.digits p).length) : 0 < encode J b p ∧ encode J b p ^ 16 ≤ p ∧ b ^ 2 ≤ p
```

- `A258802.weight_bound` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.weight_bound {p b m : ℝ} (hp : 0 < p) (hb : 0 < b) (hm : 0 < m) (hb2 : b ^ 2 ≤ p) (hm16 : m ^ 16 ≤ p) :
  Real.log p / p ≤ 8 * ((b ^ (3 / 2))⁻¹ * (m ^ 2)⁻¹)
```

- `A258802.weights_summable` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.weights_summable : Summable fun x => 8 * ((↑x.1 ^ (3 / 2))⁻¹ * (↑x.2 ^ 2)⁻¹)
```

- `A258802.sparse_summable` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.sparse_summable {J : ℕ} (hJ : 2 ≤ J) : Summable fun p => Real.log ↑↑p / ↑↑p
```

- `A258802.prime_outside_sparse` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.prime_outside_sparse {J M t : ℕ} (hJ : 2 ≤ J) (hm : 0 < M) (hc : t.Coprime M) (N : ℕ) :
  ∃ p > N, Nat.Prime p ∧ p ≡ t [MOD M] ∧ p ∉ sparse J
```

- `A258802.unbounded_digits` · line 383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.unbounded_digits (K N : ℕ) : ∃ p > N, Nat.Prime p ∧ ∀ (b : ℕ), GoodBase p b → ∃ d ∈ b.digits p, K < d
```

- `A258802.test_iff` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.test_iff {n : ℕ} (hn : n ≤ 1000000) : test n = true ↔ Nat.Prime n
```

- `A258802.smaller` · line 441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.smaller {p a : ℕ} (ha : 2 ≤ a) (hl : a * (a + 1) ≤ p) : a + p / a * (p % a) < p
```

- `A258802.trial_good` · line 450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.trial_good {p a : ℕ} (hp : Nat.Prime p) (hm : p ≤ 1000000) (ha : 2 ≤ a) (h : trial p a = true) :
  GoodBase p (p / a)
```

- `A258802.seek_good` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.seek_good {p : ℕ} (hp : Nat.Prime p) (hm : p ≤ 1000000) (k a : ℕ) (ha : 2 ≤ a) (h : seek p k a = true) :
  ∃ b, GoodBase p b
```

- `A258802.batch_good` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.batch_good {p : ℕ} (hp : Nat.Prime p) (hm : p ≤ 1000000) (s k : ℕ) (hs : s ≤ p) (hl : p < s + k)
  (h : batch s k = true) : ∃ b, GoodBase p b
```

- `A258802.chunks_good` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.chunks_good {p : ℕ} (hp : Nat.Prime p) (hm : p ≤ 1000000) (s k n : ℕ) (hs : s ≤ p) (hl : p < s + k * n)
  (h : chunks s k n = true) : ∃ b, GoodBase p b
```

### [`bench.lean`](lean/bench.lean)

**verified.**

- `test_iff` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
test_iff {n : ℕ} (hn : n ≤ 1000000) : test n = true ↔ Nat.Prime n
```

- `run_test` · line 43 · verified · axioms none

```lean
run_test : chunks 7 1000 5 = true
```

### [`cert.lean`](lean/unverified/cert.lean)

**unverified — fails.**

First error

> Function expected at
>   chunks
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   7
> 
> Hint: The identifier `chunks` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

- `checked_0` · line 5 · unverified · axioms unavailable

```lean
theorem checked_0 : chunks 7 1000 5 = true
```

- `checked_1` · line 6 · unverified · axioms unavailable

```lean
theorem checked_1 : chunks 5007 1000 5 = true
```

- `checked_2` · line 7 · unverified · axioms unavailable

```lean
theorem checked_2 : chunks 10007 1000 5 = true
```

- `checked_3` · line 8 · unverified · axioms unavailable

```lean
theorem checked_3 : chunks 15007 1000 5 = true
```

- `checked_4` · line 9 · unverified · axioms unavailable

```lean
theorem checked_4 : chunks 20007 1000 5 = true
```

- `checked_5` · line 10 · unverified · axioms unavailable

```lean
theorem checked_5 : chunks 25007 1000 5 = true
```

- `checked_6` · line 11 · unverified · axioms unavailable

```lean
theorem checked_6 : chunks 30007 1000 5 = true
```

- `checked_7` · line 12 · unverified · axioms unavailable

```lean
theorem checked_7 : chunks 35007 1000 5 = true
```

- `checked_8` · line 13 · unverified · axioms unavailable

```lean
theorem checked_8 : chunks 40007 1000 5 = true
```

- `checked_9` · line 14 · unverified · axioms unavailable

```lean
theorem checked_9 : chunks 45007 1000 5 = true
```

- `checked_10` · line 15 · unverified · axioms unavailable

```lean
theorem checked_10 : chunks 50007 1000 5 = true
```

- `checked_11` · line 16 · unverified · axioms unavailable

```lean
theorem checked_11 : chunks 55007 1000 5 = true
```

- `checked_12` · line 17 · unverified · axioms unavailable

```lean
theorem checked_12 : chunks 60007 1000 5 = true
```

- `checked_13` · line 18 · unverified · axioms unavailable

```lean
theorem checked_13 : chunks 65007 1000 5 = true
```

- `checked_14` · line 19 · unverified · axioms unavailable

```lean
theorem checked_14 : chunks 70007 1000 5 = true
```

- `checked_15` · line 20 · unverified · axioms unavailable

```lean
theorem checked_15 : chunks 75007 1000 5 = true
```

- `checked_16` · line 21 · unverified · axioms unavailable

```lean
theorem checked_16 : chunks 80007 1000 5 = true
```

- `checked_17` · line 22 · unverified · axioms unavailable

```lean
theorem checked_17 : chunks 85007 1000 5 = true
```

- `checked_18` · line 23 · unverified · axioms unavailable

```lean
theorem checked_18 : chunks 90007 1000 5 = true
```

- `checked_19` · line 24 · unverified · axioms unavailable

```lean
theorem checked_19 : chunks 95007 1000 5 = true
```

- `finite_good` · line 26 · unverified · axioms unavailable

```lean
theorem finite_good {p : ℕ} (hp : p.Prime) (hm : p ≤ 100000) (h5 : 5 ≤ p) :
    ∃ b, GoodBase p b
```

- `finite_iff` · line 60 · unverified · axioms unavailable

```lean
theorem finite_iff (p : ℕ) (hp : p.Prime) (hm : p ≤ 100000) :
    (∃ b, GoodBase p b) ↔ 5 ≤ p
```

### [`checks.lean`](lean/unverified/checks.lean)

**unverified — fails.**

First error

> Unknown constant `Real.log_le_rpow_div_of_pos`

No named theorems or lemmas found.

### [`finalaudit.lean`](lean/unverified/finalaudit.lean)

**unverified — fails.**

First error

> Unknown constant `A258802.unbounded_digits`

No named theorems or lemmas found.

### [`finite.lean`](lean/unverified/finite.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LT ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `test_iff` · line 7 · unverified · axioms unavailable

```lean
theorem test_iff {n : ℕ} (hn : n ≤ 1000000) : test n = true ↔ n.Prime
```

- `smaller` · line 40 · unverified · axioms unavailable

```lean
theorem smaller {p a : ℕ} (ha : 2 ≤ a) (hl : a * (a+1) ≤ p) :
    a + p/a * (p%a) < p
```

- `trial_good` · line 49 · unverified · axioms unavailable

```lean
theorem trial_good {p a : ℕ} (hp : p.Prime) (hm : p ≤ 1000000)
    (ha : 2 ≤ a) (h : trial p a = true) : GoodBase p (p/a)
```

- `seek_good` · line 54 · unverified · axioms unavailable

```lean
theorem seek_good {p : ℕ} (hp : p.Prime) (hm : p ≤ 1000000)
    (k a : ℕ) (ha : 2 ≤ a) (h : seek p k a = true) : ∃ b, GoodBase p b
```

- `batch_good` · line 64 · unverified · axioms unavailable

```lean
theorem batch_good {p : ℕ} (hp : p.Prime) (hm : p ≤ 1000000)
    (s k : ℕ) (hs : s ≤ p) (hl : p < s + k)
    (h : batch s k = true) : ∃ b, GoodBase p b
```

- `chunks_good` · line 76 · unverified · axioms unavailable

```lean
theorem chunks_good {p : ℕ} (hp : p.Prime) (hm : p ≤ 1000000)
    (s k n : ℕ) (hs : s ≤ p) (hl : p < s + k*n)
    (h : chunks s k n = true) : ∃ b, GoodBase p b
```

### [`full.lean`](lean/full.lean)

**verified.**

- `A258802.pair_digits` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.pair_digits {p b c a : ℕ} (hb : 2 ≤ b) (hc : c < b) (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
  b.digits p = [c, a]
```

- `A258802.base_bound` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.base_bound {p b : ℕ} (hp : Nat.Prime p) (hg : OMA.S_oeis_a258802.GoodBase p b) : b < p - 1
```

- `A258802.five_le_of_good` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.five_le_of_good {p : ℕ} (hp : Nat.Prime p) (h : ∃ b, OMA.S_oeis_a258802.GoodBase p b) : 5 ≤ p
```

- `A258802.implies_A258778` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.implies_A258778 (h : ∀ (p : ℕ), Nat.Prime p → ((∃ b, OMA.S_oeis_a258802.GoodBase p b) ↔ 5 ≤ p)) (n : ℕ) :
  2 < n →
    sInf {b | 2 ≤ b ∧ ∀ l ∈ (b.digits (Nat.nth Nat.Prime (n - 1))).permutations, Nat.Prime (Nat.ofDigits b l)} <
      Nat.nth Nat.Prime (n - 1) - 1
```

- `A258802.pair_iff` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.pair_iff {p b c a : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : c < b) (ha : 0 < a) (hab : a < b)
  (he : p = c + b * a) : OMA.S_oeis_a258802.GoodBase p b ↔ c ≠ a ∧ Nat.Prime (a + b * c)
```

- `A258802.desc_iff` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.desc_iff {p a : ℕ} (hp : Nat.Prime p) (ha : 2 ≤ a) (hl : a * (a + 1) ≤ p) :
  OMA.S_oeis_a258802.GoodBase p (p / a) ↔ Nat.Prime (a + p / a * (p % a))
```

- `A258802.leading_one_iff` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.leading_one_iff {p c : ℕ} (hp : Nat.Prime p) (hc : 2 ≤ c) (hl : 2 * c < p) :
  OMA.S_oeis_a258802.GoodBase p (p - c) ↔ Nat.Prime (1 + (p - c) * c)
```

- `A258802.square_iff` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.square_iff {p : ℕ} (hp : Nat.Prime p) :
  (∃ c, 2 ≤ c ∧ 2 * c < p ∧ OMA.S_oeis_a258802.GoodBase p (p - c)) ↔
    ∃ x q, 0 < x ∧ x + 4 ≤ p ∧ Nat.Prime q ∧ p ^ 2 + 4 = x ^ 2 + 4 * q
```

- `A258802.no_low_zero` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.no_low_zero {p b : ℕ} (hp : 1 < p) (hg : OMA.S_oeis_a258802.GoodBase p b) : ¬p ≡ 1 [MOD b ^ 2]
```

- `A258802.modulus_pos` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.modulus_pos (t : ℕ) : 0 < A258802.modulus t
```

- `A258802.modulus_coprime` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.modulus_coprime {t : ℕ} (ht : Nat.Prime t) : t.Coprime (A258802.modulus t)
```

- `A258802.dvd_modulus` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.dvd_modulus {t n : ℕ} (hn : 0 < n) (hl : n ≤ t ^ 2) (h : ¬t ∣ n) : n ∣ A258802.modulus t
```

- `A258802.block_pair` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.block_pair {p t b a c : ℕ} (hpt : t ^ 3 < p) (hr : p ≡ t [MOD A258802.modulus t]) (ha : 0 < a) (hc : 0 < c)
  (hat : a ^ 2 < t) (hct : c ^ 2 < t) (hne : c ≠ a) (he : p = c + b * a) (hq : Nat.Prime (a + b * c)) : False
```

- `A258802.force_long` · line 213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.force_long {J B t p b : ℕ} (hJB : J ≤ B) (ht : B ^ 2 < t) (ht1 : t ≡ 1 [MOD (B ^ 2).factorial])
  (hp : Nat.Prime p) (hpt : t ^ 3 < p) (hr : p ≡ t [MOD A258802.modulus t]) (hg : OMA.S_oeis_a258802.GoodBase p b)
  (hs : ∀ d ∈ b.digits p, d < J) : B < b ∧ 2 < (b.digits p).length
```

- `A258802.decode` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.decode {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p) (hs : ∀ d ∈ b.digits p, d < J) :
  J.digits (A258802.encode J b p) = b.digits p
```

- `A258802.code_bounds` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.code_bounds {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p) (hs : ∀ d ∈ b.digits p, d < J) (hb : J ^ 24 < b)
  (hl : 2 < (b.digits p).length) : 0 < A258802.encode J b p ∧ A258802.encode J b p ^ 16 ≤ p ∧ b ^ 2 ≤ p
```

- `A258802.weight_bound` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.weight_bound {p b m : ℝ} (hp : 0 < p) (hb : 0 < b) (hm : 0 < m) (hb2 : b ^ 2 ≤ p) (hm16 : m ^ 16 ≤ p) :
  Real.log p / p ≤ 8 * ((b ^ (3 / 2))⁻¹ * (m ^ 2)⁻¹)
```

- `A258802.weights_summable` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.weights_summable : Summable fun x => 8 * ((↑x.1 ^ (3 / 2))⁻¹ * (↑x.2 ^ 2)⁻¹)
```

- `A258802.sparse_summable` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.sparse_summable {J : ℕ} (hJ : 2 ≤ J) : Summable fun p => Real.log ↑↑p / ↑↑p
```

- `A258802.prime_outside_sparse` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.prime_outside_sparse {J M t : ℕ} (hJ : 2 ≤ J) (hm : 0 < M) (hc : t.Coprime M) (N : ℕ) :
  ∃ p > N, Nat.Prime p ∧ p ≡ t [MOD M] ∧ p ∉ A258802.sparse J
```

- `A258802.unbounded_digits` · line 383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.unbounded_digits (K N : ℕ) :
  ∃ p > N, Nat.Prime p ∧ ∀ (b : ℕ), OMA.S_oeis_a258802.GoodBase p b → ∃ d ∈ b.digits p, K < d
```

- `A258802.test_iff` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.test_iff {n : ℕ} (hn : n ≤ 1000000) : A258802.test n = true ↔ Nat.Prime n
```

- `A258802.smaller` · line 441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.smaller {p a : ℕ} (ha : 2 ≤ a) (hl : a * (a + 1) ≤ p) : a + p / a * (p % a) < p
```

- `A258802.trial_good` · line 450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.trial_good {p a : ℕ} (hp : Nat.Prime p) (hm : p ≤ 1000000) (ha : 2 ≤ a) (h : A258802.trial p a = true) :
  OMA.S_oeis_a258802.GoodBase p (p / a)
```

- `A258802.seek_good` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.seek_good {p : ℕ} (hp : Nat.Prime p) (hm : p ≤ 1000000) (k a : ℕ) (ha : 2 ≤ a) (h : A258802.seek p k a = true) :
  ∃ b, OMA.S_oeis_a258802.GoodBase p b
```

- `A258802.batch_good` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.batch_good {p : ℕ} (hp : Nat.Prime p) (hm : p ≤ 1000000) (s k : ℕ) (hs : s ≤ p) (hl : p < s + k)
  (h : A258802.batch s k = true) : ∃ b, OMA.S_oeis_a258802.GoodBase p b
```

- `A258802.chunks_good` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.chunks_good {p : ℕ} (hp : Nat.Prime p) (hm : p ≤ 1000000) (s k n : ℕ) (hs : s ≤ p) (hl : p < s + k * n)
  (h : A258802.chunks s k n = true) : ∃ b, OMA.S_oeis_a258802.GoodBase p b
```

- `A258802.checked_0` · line 492 · verified · axioms none

```lean
A258802.checked_0 : A258802.chunks 7 1000 5 = true
```

- `A258802.checked_1` · line 493 · verified · axioms none

```lean
A258802.checked_1 : A258802.chunks 5007 1000 5 = true
```

- `A258802.checked_2` · line 494 · verified · axioms none

```lean
A258802.checked_2 : A258802.chunks 10007 1000 5 = true
```

- `A258802.checked_3` · line 495 · verified · axioms none

```lean
A258802.checked_3 : A258802.chunks 15007 1000 5 = true
```

- `A258802.checked_4` · line 496 · verified · axioms none

```lean
A258802.checked_4 : A258802.chunks 20007 1000 5 = true
```

- `A258802.checked_5` · line 497 · verified · axioms none

```lean
A258802.checked_5 : A258802.chunks 25007 1000 5 = true
```

- `A258802.checked_6` · line 498 · verified · axioms none

```lean
A258802.checked_6 : A258802.chunks 30007 1000 5 = true
```

- `A258802.checked_7` · line 499 · verified · axioms none

```lean
A258802.checked_7 : A258802.chunks 35007 1000 5 = true
```

- `A258802.checked_8` · line 500 · verified · axioms none

```lean
A258802.checked_8 : A258802.chunks 40007 1000 5 = true
```

- `A258802.checked_9` · line 501 · verified · axioms none

```lean
A258802.checked_9 : A258802.chunks 45007 1000 5 = true
```

- `A258802.checked_10` · line 502 · verified · axioms none

```lean
A258802.checked_10 : A258802.chunks 50007 1000 5 = true
```

- `A258802.checked_11` · line 503 · verified · axioms none

```lean
A258802.checked_11 : A258802.chunks 55007 1000 5 = true
```

- `A258802.checked_12` · line 504 · verified · axioms none

```lean
A258802.checked_12 : A258802.chunks 60007 1000 5 = true
```

- `A258802.checked_13` · line 505 · verified · axioms none

```lean
A258802.checked_13 : A258802.chunks 65007 1000 5 = true
```

- `A258802.checked_14` · line 506 · verified · axioms none

```lean
A258802.checked_14 : A258802.chunks 70007 1000 5 = true
```

- `A258802.checked_15` · line 507 · verified · axioms none

```lean
A258802.checked_15 : A258802.chunks 75007 1000 5 = true
```

- `A258802.checked_16` · line 508 · verified · axioms none

```lean
A258802.checked_16 : A258802.chunks 80007 1000 5 = true
```

- `A258802.checked_17` · line 509 · verified · axioms none

```lean
A258802.checked_17 : A258802.chunks 85007 1000 5 = true
```

- `A258802.checked_18` · line 510 · verified · axioms none

```lean
A258802.checked_18 : A258802.chunks 90007 1000 5 = true
```

- `A258802.checked_19` · line 511 · verified · axioms none

```lean
A258802.checked_19 : A258802.chunks 95007 1000 5 = true
```

- `A258802.finite_good` · line 513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.finite_good {p : ℕ} (hp : Nat.Prime p) (hm : p ≤ 100000) (h5 : 5 ≤ p) : ∃ b, OMA.S_oeis_a258802.GoodBase p b
```

- `A258802.finite_iff` · line 547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.finite_iff (p : ℕ) (hp : Nat.Prime p) (hm : p ≤ 100000) : (∃ b, OMA.S_oeis_a258802.GoodBase p b) ↔ 5 ≤ p
```

- `A258802.exact_implication` · line 570 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.exact_implication (h : ∀ (p : ℕ), Nat.Prime p → ((∃ b, OMA.S_oeis_a258802.GoodBase p b) ↔ 5 ≤ p)) (n : ℕ) :
  2 < n → OMA.S_oeis_a258778.a n < OMA.S_oeis_a258778.pr n - 1
```

- `A258802.factor_cycle` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.factor_cycle :
  Nat.Prime 193 ∧
    5 * (5 + 1) ≤ 193 ∧
      7 * (7 + 1) ≤ 193 ∧
        5 + 193 / 5 * (193 % 5) = 119 ∧
          7 + 193 / 7 * (193 % 7) = 115 ∧ Nat.minFac 119 = 7 ∧ Nat.minFac 115 = 5 ∧ ¬Nat.Prime 119 ∧ ¬Nat.Prime 115
```

- `A258802.common_divisor` · line 587 · verified · axioms `propext`

```lean
A258802.common_divisor {b d : ℕ} {l : List ℕ} (h : ∀ e ∈ l, e = d) : d ∣ Nat.ofDigits b l
```

- `A258802.abs_or_rep` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.abs_or_rep {p b : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hl : b < p - 1) (ha : OMA.S_oeis_a258778.IsAbsPrime b p) :
  OMA.S_oeis_a258802.GoodBase p b ∨ A258802.Rep p b
```

- `A258802.ones_mod` · line 607 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.ones_mod (b n : ℕ) :
  Nat.ofDigits b (List.replicate n 1) ≡ 0 [MOD b + 1] ∨ Nat.ofDigits b (List.replicate n 1) ≡ 1 [MOD b + 1]
```

- `A258802.rep_divides` · line 622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.rep_divides {p b : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hl : b < p - 1) (hr : A258802.Rep p b) :
  b * (b + 1) ∣ p - 1
```

- `A258802.trivial_abs` · line 639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.trivial_abs {p : ℕ} (h5 : 5 ≤ p) (hp : Nat.Prime p) : OMA.S_oeis_a258778.IsAbsPrime (p - 1) p
```

- `A258802.least_exists` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.least_exists (H : ∀ (n : ℕ), 2 < n → OMA.S_oeis_a258778.a n < OMA.S_oeis_a258778.pr n - 1) {p : ℕ}
  (hp : Nat.Prime p) (h5 : 5 ≤ p) : ∃ b, 2 ≤ b ∧ b < p - 1 ∧ OMA.S_oeis_a258778.IsAbsPrime b p
```

- `A258802.split_iff` · line 668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.split_iff :
  (∀ (p : ℕ), Nat.Prime p → ((∃ b, OMA.S_oeis_a258802.GoodBase p b) ↔ 5 ≤ p)) ↔
    (∀ (n : ℕ), 2 < n → OMA.S_oeis_a258778.a n < OMA.S_oeis_a258778.pr n - 1) ∧
      ∀ (p b : ℕ),
        Nat.Prime p → 2 ≤ b → b < p - 1 → A258802.Rep p b → b * (b + 1) ∣ p - 1 → ∃ b', OMA.S_oeis_a258802.GoodBase p b'
```

### [`header.lean`](lean/header.lean)

**verified.**

No named theorems or lemmas found.

### [`helpers.lean`](lean/unverified/helpers.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a258802`

- `pair_digits` · line 5 · unverified · axioms unavailable

```lean
theorem pair_digits {p b c a : ℕ} (hb : 2 ≤ b) (hc : c < b)
    (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
    Nat.digits b p = [c,a]
```

- `base_bound` · line 10 · unverified · axioms unavailable

```lean
theorem base_bound {p b : ℕ} (hp : Nat.Prime p) (hg : GoodBase p b) :
    b < p - 1
```

- `five_le_of_good` · line 29 · unverified · axioms unavailable

```lean
theorem five_le_of_good {p : ℕ} (hp : Nat.Prime p) (h : ∃ b, GoodBase p b) :
    5 ≤ p
```

- `implies_A258778` · line 38 · unverified · axioms unavailable

```lean
theorem implies_A258778
    (h : ∀ p : ℕ, p.Prime → ((∃ b : ℕ, GoodBase p b) ↔ 5 ≤ p)) :
    ∀ n : ℕ, 2 < n →
      sInf {b : ℕ | 2 ≤ b ∧ ∀ l ∈ (Nat.digits b (Nat.nth Nat.Prime (n - 1))).permutations,
        Nat.Prime (Nat.ofDigits b l)} < Nat.nth Nat.Prime (n - 1) - 1
```

- `pair_iff` · line 52 · unverified · axioms unavailable

```lean
theorem pair_iff {p b c a : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : c < b)
    (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
    GoodBase p b ↔ c ≠ a ∧ Nat.Prime (a + b * c)
```

- `desc_iff` · line 72 · unverified · axioms unavailable

```lean
theorem desc_iff {p a : ℕ} (hp : Nat.Prime p) (ha : 2 ≤ a) (hl : a * (a + 1) ≤ p) :
    GoodBase p (p / a) ↔ Nat.Prime (a + p / a * (p % a))
```

- `leading_one_iff` · line 81 · unverified · axioms unavailable

```lean
theorem leading_one_iff {p c : ℕ} (hp : Nat.Prime p) (hc : 2 ≤ c) (hl : 2*c < p) :
    GoodBase p (p-c) ↔ Nat.Prime (1 + (p-c)*c)
```

- `square_iff` · line 86 · unverified · axioms unavailable

```lean
theorem square_iff {p : ℕ} (hp : Nat.Prime p) :
    (∃ c, 2 ≤ c ∧ 2*c < p ∧ GoodBase p (p-c)) ↔
      ∃ x q : ℕ, 0 < x ∧ x + 4 ≤ p ∧ q.Prime ∧ p^2 + 4 = x^2 + 4*q
```

- `no_low_zero` · line 112 · unverified · axioms unavailable

```lean
theorem no_low_zero {p b : ℕ} (hp : 1 < p) (hg : GoodBase p b) :
    ¬ p ≡ 1 [MOD b^2]
```

- `modulus_pos` · line 135 · unverified · axioms unavailable

```lean
theorem modulus_pos (t : ℕ) : 0 < modulus t
```

- `modulus_coprime` · line 140 · unverified · axioms unavailable

```lean
theorem modulus_coprime {t : ℕ} (ht : t.Prime) : t.Coprime (modulus t)
```

- `dvd_modulus` · line 145 · unverified · axioms unavailable

```lean
theorem dvd_modulus {t n : ℕ} (hn : 0 < n) (hl : n ≤ t^2) (h : ¬t ∣ n) :
    n ∣ modulus t
```

- `block_pair` · line 149 · unverified · axioms unavailable

```lean
theorem block_pair {p t b a c : ℕ} (hpt : t^3 < p) (hr : p ≡ t [MOD modulus t])
    (ha : 0 < a) (hc : 0 < c) (hat : a^2 < t) (hct : c^2 < t)
    (hne : c ≠ a) (he : p = c + b*a) (hq : Nat.Prime (a+b*c)) : False
```

- `force_long` · line 189 · unverified · axioms unavailable

```lean
theorem force_long {J B t p b : ℕ} (hJB : J ≤ B) (ht : B^2 < t)
    (ht1 : t ≡ 1 [MOD (B^2).factorial]) (hp : p.Prime)
    (hpt : t^3 < p) (hr : p ≡ t [MOD modulus t])
    (hg : GoodBase p b) (hs : ∀ d ∈ Nat.digits b p, d < J) :
    B < b ∧ 2 < (Nat.digits b p).length
```

- `decode` · line 234 · unverified · axioms unavailable

```lean
theorem decode {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p)
    (hs : ∀ d ∈ Nat.digits b p, d < J) :
    Nat.digits J (encode J b p) = Nat.digits b p
```

- `code_bounds` · line 239 · unverified · axioms unavailable

```lean
theorem code_bounds {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p)
    (hs : ∀ d ∈ Nat.digits b p, d < J)
    (hb : J^24 < b) (hl : 2 < (Nat.digits b p).length) :
    0 < encode J b p ∧ (encode J b p)^16 ≤ p ∧ b^2 ≤ p
```

- `weight_bound` · line 263 · unverified · axioms unavailable

```lean
theorem weight_bound {p b m : ℝ} (hp : 0 < p) (hb : 0 < b) (hm : 0 < m)
    (hb2 : b^2 ≤ p) (hm16 : m^16 ≤ p) :
    Real.log p / p ≤ 8 * ((b ^ (3/2 : ℝ))⁻¹ * (m ^ (2 : ℝ))⁻¹)
```

- `weights_summable` · line 282 · unverified · axioms unavailable

```lean
theorem weights_summable : Summable (fun x : ℕ × ℕ =>
    8 * (((x.1 : ℝ) ^ (3/2 : ℝ))⁻¹ * ((x.2 : ℝ) ^ (2 : ℝ))⁻¹))
```

- `sparse_summable` · line 294 · unverified · axioms unavailable

```lean
theorem sparse_summable {J : ℕ} (hJ : 2 ≤ J) :
    Summable (fun p : sparse J => Real.log (p : ℝ) / p)
```

- `prime_outside_sparse` · line 325 · unverified · axioms unavailable

```lean
theorem prime_outside_sparse {J M t : ℕ} (hJ : 2 ≤ J) (hm : 0 < M)
    (hc : t.Coprime M) (N : ℕ) :
    ∃ p > N, p.Prime ∧ p ≡ t [MOD M] ∧ p ∉ sparse J
```

- `unbounded_digits` · line 360 · unverified · axioms unavailable

```lean
theorem unbounded_digits (K N : ℕ) :
    ∃ p > N, p.Prime ∧ ∀ b, GoodBase p b → ∃ d ∈ Nat.digits b p, K < d
```

### [`imp.lean`](lean/unverified/imp.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.sInf_mem_of_nonempty`

- `pair_digits` · line 29 · unverified · axioms unavailable

```lean
theorem pair_digits {p b c a : ℕ} (hb : 2 ≤ b) (hc : c < b)
    (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
    Nat.digits b p = [c,a]
```

- `base_bound` · line 34 · unverified · axioms unavailable

```lean
theorem base_bound {p b : ℕ} (hp : Nat.Prime p) (hg : GoodBase p b) :
    b < p - 1
```

- `five_le_of_good` · line 53 · unverified · axioms unavailable

```lean
theorem five_le_of_good {p : ℕ} (hp : Nat.Prime p) (h : ∃ b, GoodBase p b) :
    5 ≤ p
```

- `implies_A258778` · line 62 · unverified · axioms unavailable

```lean
theorem implies_A258778
    (h : ∀ p : ℕ, p.Prime → ((∃ b : ℕ, GoodBase p b) ↔ 5 ≤ p)) :
    ∀ n : ℕ, 2 < n →
      sInf {b : ℕ | 2 ≤ b ∧ ∀ l ∈ (Nat.digits b (Nat.nth Nat.Prime (n - 1))).permutations,
        Nat.Prime (Nat.ofDigits b l)} < Nat.nth Nat.Prime (n - 1) - 1
```

- `pair_iff` · line 76 · unverified · axioms unavailable

```lean
theorem pair_iff {p b c a : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : c < b)
    (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
    GoodBase p b ↔ c ≠ a ∧ Nat.Prime (a + b * c)
```

- `desc_iff` · line 96 · unverified · axioms unavailable

```lean
theorem desc_iff {p a : ℕ} (hp : Nat.Prime p) (ha : 2 ≤ a) (hl : a * (a + 1) ≤ p) :
    GoodBase p (p / a) ↔ Nat.Prime (a + p / a * (p % a))
```

- `leading_one_iff` · line 105 · unverified · axioms unavailable

```lean
theorem leading_one_iff {p c : ℕ} (hp : Nat.Prime p) (hc : 2 ≤ c) (hl : 2*c < p) :
    GoodBase p (p-c) ↔ Nat.Prime (1 + (p-c)*c)
```

- `square_iff` · line 110 · unverified · axioms unavailable

```lean
theorem square_iff {p : ℕ} (hp : Nat.Prime p) :
    (∃ c, 2 ≤ c ∧ 2*c < p ∧ GoodBase p (p-c)) ↔
      ∃ x q : ℕ, 0 < x ∧ x + 4 ≤ p ∧ q.Prime ∧ p^2 + 4 = x^2 + 4*q
```

- `no_low_zero` · line 136 · unverified · axioms unavailable

```lean
theorem no_low_zero {p b : ℕ} (hp : 1 < p) (hg : GoodBase p b) :
    ¬ p ≡ 1 [MOD b^2]
```

- `modulus_pos` · line 159 · unverified · axioms unavailable

```lean
theorem modulus_pos (t : ℕ) : 0 < modulus t
```

- `modulus_coprime` · line 164 · unverified · axioms unavailable

```lean
theorem modulus_coprime {t : ℕ} (ht : t.Prime) : t.Coprime (modulus t)
```

- `dvd_modulus` · line 169 · unverified · axioms unavailable

```lean
theorem dvd_modulus {t n : ℕ} (hn : 0 < n) (hl : n ≤ t^2) (h : ¬t ∣ n) :
    n ∣ modulus t
```

- `block_pair` · line 173 · unverified · axioms unavailable

```lean
theorem block_pair {p t b a c : ℕ} (hpt : t^3 < p) (hr : p ≡ t [MOD modulus t])
    (ha : 0 < a) (hc : 0 < c) (hat : a^2 < t) (hct : c^2 < t)
    (hne : c ≠ a) (he : p = c + b*a) (hq : Nat.Prime (a+b*c)) : False
```

- `force_long` · line 213 · unverified · axioms unavailable

```lean
theorem force_long {J B t p b : ℕ} (hJB : J ≤ B) (ht : B^2 < t)
    (ht1 : t ≡ 1 [MOD (B^2).factorial]) (hp : p.Prime)
    (hpt : t^3 < p) (hr : p ≡ t [MOD modulus t])
    (hg : GoodBase p b) (hs : ∀ d ∈ Nat.digits b p, d < J) :
    B < b ∧ 2 < (Nat.digits b p).length
```

- `decode` · line 258 · unverified · axioms unavailable

```lean
theorem decode {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p)
    (hs : ∀ d ∈ Nat.digits b p, d < J) :
    Nat.digits J (encode J b p) = Nat.digits b p
```

- `code_bounds` · line 263 · unverified · axioms unavailable

```lean
theorem code_bounds {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p)
    (hs : ∀ d ∈ Nat.digits b p, d < J)
    (hb : J^24 < b) (hl : 2 < (Nat.digits b p).length) :
    0 < encode J b p ∧ (encode J b p)^16 ≤ p ∧ b^2 ≤ p
```

- `weight_bound` · line 287 · unverified · axioms unavailable

```lean
theorem weight_bound {p b m : ℝ} (hp : 0 < p) (hb : 0 < b) (hm : 0 < m)
    (hb2 : b^2 ≤ p) (hm16 : m^16 ≤ p) :
    Real.log p / p ≤ 8 * ((b ^ (3/2 : ℝ))⁻¹ * (m ^ (2 : ℝ))⁻¹)
```

- `weights_summable` · line 306 · unverified · axioms unavailable

```lean
theorem weights_summable : Summable (fun x : ℕ × ℕ =>
    8 * (((x.1 : ℝ) ^ (3/2 : ℝ))⁻¹ * ((x.2 : ℝ) ^ (2 : ℝ))⁻¹))
```

- `sparse_summable` · line 318 · unverified · axioms unavailable

```lean
theorem sparse_summable {J : ℕ} (hJ : 2 ≤ J) :
    Summable (fun p : sparse J => Real.log (p : ℝ) / p)
```

- `prime_outside_sparse` · line 349 · unverified · axioms unavailable

```lean
theorem prime_outside_sparse {J M t : ℕ} (hJ : 2 ≤ J) (hm : 0 < M)
    (hc : t.Coprime M) (N : ℕ) :
    ∃ p > N, p.Prime ∧ p ≡ t [MOD M] ∧ p ∉ sparse J
```

- `unbounded_digits` · line 384 · unverified · axioms unavailable

```lean
theorem unbounded_digits (K N : ℕ) :
    ∃ p > N, p.Prime ∧ ∀ b, GoodBase p b → ∃ d ∈ Nat.digits b p, K < d
```

- `exact_implication` · line 420 · unverified · axioms unavailable

```lean
theorem exact_implication
    (h : ∀ p : ℕ, p.Prime → ((∃ b : ℕ, GoodBase p b) ↔ 5 ≤ p)) :
    ∀ n : ℕ, 2 < n → a n < pr n - 1
```

- `factor_cycle` · line 425 · unverified · axioms unavailable

```lean
theorem factor_cycle :
    Nat.Prime 193 ∧ 5*(5+1) ≤ 193 ∧ 7*(7+1) ≤ 193 ∧
    (5 + 193/5 * (193%5) : ℕ) = 119 ∧
    (7 + 193/7 * (193%7) : ℕ) = 115 ∧
    Nat.minFac 119 = 7 ∧ Nat.minFac 115 = 5 ∧
    ¬Nat.Prime 119 ∧ ¬Nat.Prime 115
```

### [`lookup.lean`](lean/unverified/lookup.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.digits_self`

No named theorems or lemmas found.

### [`more.lean`](lean/unverified/more.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.ofDigits_eq_zero`

No named theorems or lemmas found.

### [`neighbour.lean`](lean/unverified/neighbour.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Prime`

- `exact_implication` · line 18 · unverified · axioms unavailable

```lean
theorem exact_implication
    (h : ∀ p : ℕ, p.Prime → ((∃ b : ℕ, GoodBase p b) ↔ 5 ≤ p)) :
    ∀ n : ℕ, 2 < n → a n < pr n - 1
```

- `factor_cycle` · line 23 · unverified · axioms unavailable

```lean
theorem factor_cycle :
    Nat.Prime 193 ∧ 5*(5+1) ≤ 193 ∧ 7*(7+1) ≤ 193 ∧
    (5 + 193/5 * (193%5) : ℕ) = 119 ∧
    (7 + 193/7 * (193%7) : ℕ) = 115 ∧
    Nat.minFac 119 = 7 ∧ Nat.minFac 115 = 5 ∧
    ¬Nat.Prime 119 ∧ ¬Nat.Prime 115
```

### [`rel.lean`](lean/rel.lean)

**verified.**

- `A258802.pair_digits` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.pair_digits {p b c a : ℕ} (hb : 2 ≤ b) (hc : c < b) (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
  b.digits p = [c, a]
```

- `A258802.base_bound` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.base_bound {p b : ℕ} (hp : Nat.Prime p) (hg : OMA.S_oeis_a258802.GoodBase p b) : b < p - 1
```

- `A258802.five_le_of_good` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.five_le_of_good {p : ℕ} (hp : Nat.Prime p) (h : ∃ b, OMA.S_oeis_a258802.GoodBase p b) : 5 ≤ p
```

- `A258802.implies_A258778` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.implies_A258778 (h : ∀ (p : ℕ), Nat.Prime p → ((∃ b, OMA.S_oeis_a258802.GoodBase p b) ↔ 5 ≤ p)) (n : ℕ) :
  2 < n →
    sInf {b | 2 ≤ b ∧ ∀ l ∈ (b.digits (Nat.nth Nat.Prime (n - 1))).permutations, Nat.Prime (Nat.ofDigits b l)} <
      Nat.nth Nat.Prime (n - 1) - 1
```

- `A258802.pair_iff` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.pair_iff {p b c a : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : c < b) (ha : 0 < a) (hab : a < b)
  (he : p = c + b * a) : OMA.S_oeis_a258802.GoodBase p b ↔ c ≠ a ∧ Nat.Prime (a + b * c)
```

- `A258802.desc_iff` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.desc_iff {p a : ℕ} (hp : Nat.Prime p) (ha : 2 ≤ a) (hl : a * (a + 1) ≤ p) :
  OMA.S_oeis_a258802.GoodBase p (p / a) ↔ Nat.Prime (a + p / a * (p % a))
```

- `A258802.leading_one_iff` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.leading_one_iff {p c : ℕ} (hp : Nat.Prime p) (hc : 2 ≤ c) (hl : 2 * c < p) :
  OMA.S_oeis_a258802.GoodBase p (p - c) ↔ Nat.Prime (1 + (p - c) * c)
```

- `A258802.square_iff` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.square_iff {p : ℕ} (hp : Nat.Prime p) :
  (∃ c, 2 ≤ c ∧ 2 * c < p ∧ OMA.S_oeis_a258802.GoodBase p (p - c)) ↔
    ∃ x q, 0 < x ∧ x + 4 ≤ p ∧ Nat.Prime q ∧ p ^ 2 + 4 = x ^ 2 + 4 * q
```

- `A258802.no_low_zero` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.no_low_zero {p b : ℕ} (hp : 1 < p) (hg : OMA.S_oeis_a258802.GoodBase p b) : ¬p ≡ 1 [MOD b ^ 2]
```

- `A258802.modulus_pos` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.modulus_pos (t : ℕ) : 0 < A258802.modulus t
```

- `A258802.modulus_coprime` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.modulus_coprime {t : ℕ} (ht : Nat.Prime t) : t.Coprime (A258802.modulus t)
```

- `A258802.dvd_modulus` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.dvd_modulus {t n : ℕ} (hn : 0 < n) (hl : n ≤ t ^ 2) (h : ¬t ∣ n) : n ∣ A258802.modulus t
```

- `A258802.block_pair` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.block_pair {p t b a c : ℕ} (hpt : t ^ 3 < p) (hr : p ≡ t [MOD A258802.modulus t]) (ha : 0 < a) (hc : 0 < c)
  (hat : a ^ 2 < t) (hct : c ^ 2 < t) (hne : c ≠ a) (he : p = c + b * a) (hq : Nat.Prime (a + b * c)) : False
```

- `A258802.force_long` · line 213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.force_long {J B t p b : ℕ} (hJB : J ≤ B) (ht : B ^ 2 < t) (ht1 : t ≡ 1 [MOD (B ^ 2).factorial])
  (hp : Nat.Prime p) (hpt : t ^ 3 < p) (hr : p ≡ t [MOD A258802.modulus t]) (hg : OMA.S_oeis_a258802.GoodBase p b)
  (hs : ∀ d ∈ b.digits p, d < J) : B < b ∧ 2 < (b.digits p).length
```

- `A258802.exact_implication` · line 274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.exact_implication (h : ∀ (p : ℕ), Nat.Prime p → ((∃ b, OMA.S_oeis_a258802.GoodBase p b) ↔ 5 ≤ p)) (n : ℕ) :
  2 < n → OMA.S_oeis_a258778.a n < OMA.S_oeis_a258778.pr n - 1
```

- `A258802.factor_cycle` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.factor_cycle :
  Nat.Prime 193 ∧
    5 * (5 + 1) ≤ 193 ∧
      7 * (7 + 1) ≤ 193 ∧
        5 + 193 / 5 * (193 % 5) = 119 ∧
          7 + 193 / 7 * (193 % 7) = 115 ∧ Nat.minFac 119 = 7 ∧ Nat.minFac 115 = 5 ∧ ¬Nat.Prime 119 ∧ ¬Nat.Prime 115
```

- `A258802.common_divisor` · line 291 · verified · axioms `propext`

```lean
A258802.common_divisor {b d : ℕ} {l : List ℕ} (h : ∀ e ∈ l, e = d) : d ∣ Nat.ofDigits b l
```

- `A258802.abs_or_rep` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.abs_or_rep {p b : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hl : b < p - 1) (ha : OMA.S_oeis_a258778.IsAbsPrime b p) :
  OMA.S_oeis_a258802.GoodBase p b ∨ A258802.Rep p b
```

- `A258802.ones_mod` · line 311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.ones_mod (b n : ℕ) :
  Nat.ofDigits b (List.replicate n 1) ≡ 0 [MOD b + 1] ∨ Nat.ofDigits b (List.replicate n 1) ≡ 1 [MOD b + 1]
```

- `A258802.rep_divides` · line 326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.rep_divides {p b : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hl : b < p - 1) (hr : A258802.Rep p b) :
  b * (b + 1) ∣ p - 1
```

- `A258802.trivial_abs` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.trivial_abs {p : ℕ} (h5 : 5 ≤ p) (hp : Nat.Prime p) : OMA.S_oeis_a258778.IsAbsPrime (p - 1) p
```

- `A258802.least_exists` · line 351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.least_exists (H : ∀ (n : ℕ), 2 < n → OMA.S_oeis_a258778.a n < OMA.S_oeis_a258778.pr n - 1) {p : ℕ}
  (hp : Nat.Prime p) (h5 : 5 ≤ p) : ∃ b, 2 ≤ b ∧ b < p - 1 ∧ OMA.S_oeis_a258778.IsAbsPrime b p
```

- `A258802.split_iff` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.split_iff :
  (∀ (p : ℕ), Nat.Prime p → ((∃ b, OMA.S_oeis_a258802.GoodBase p b) ↔ 5 ≤ p)) ↔
    (∀ (n : ℕ), 2 < n → OMA.S_oeis_a258778.a n < OMA.S_oeis_a258778.pr n - 1) ∧
      ∀ (p b : ℕ),
        Nat.Prime p → 2 ≤ b → b < p - 1 → A258802.Rep p b → b * (b + 1) ∣ p - 1 → ∃ b', OMA.S_oeis_a258802.GoodBase p b'
```

### [`relation.lean`](lean/unverified/relation.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a258778`

- `common_divisor` · line 6 · unverified · axioms unavailable

```lean
theorem common_divisor {b d : ℕ} {l : List ℕ} (h : ∀ e ∈ l, e = d) :
    d ∣ Nat.ofDigits b l
```

- `abs_or_rep` · line 14 · unverified · axioms unavailable

```lean
theorem abs_or_rep {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hl : b < p-1)
    (ha : IsAbsPrime b p) : GoodBase p b ∨ Rep p b
```

- `ones_mod` · line 26 · unverified · axioms unavailable

```lean
theorem ones_mod (b n : ℕ) :
    (Nat.ofDigits b (List.replicate n 1)) ≡ 0 [MOD b+1] ∨
    (Nat.ofDigits b (List.replicate n 1)) ≡ 1 [MOD b+1]
```

- `rep_divides` · line 41 · unverified · axioms unavailable

```lean
theorem rep_divides {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hl : b < p-1)
    (hr : Rep p b) : b*(b+1) ∣ p-1
```

- `trivial_abs` · line 58 · unverified · axioms unavailable

```lean
theorem trivial_abs {p : ℕ} (h5 : 5 ≤ p) (hp : p.Prime) : IsAbsPrime (p-1) p
```

- `least_exists` · line 66 · unverified · axioms unavailable

```lean
theorem least_exists (H : ∀ n : ℕ, 2 < n → a n < pr n - 1)
    {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ b, 2 ≤ b ∧ b < p-1 ∧ IsAbsPrime b p
```

- `split_iff` · line 87 · unverified · axioms unavailable

```lean
theorem split_iff :
    (∀ p : ℕ, p.Prime → ((∃ b : ℕ, GoodBase p b) ↔ 5 ≤ p)) ↔
      (∀ n : ℕ, 2 < n → a n < pr n - 1) ∧
      (∀ p b : ℕ, p.Prime → 2 ≤ b → b < p-1 → Rep p b →
        b*(b+1) ∣ p-1 → ∃ b', GoodBase p b')
```

### [`run.lean`](lean/run.lean)

**verified.**

- `A258802.pair_digits` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.pair_digits {p b c a : ℕ} (hb : 2 ≤ b) (hc : c < b) (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
  b.digits p = [c, a]
```

- `A258802.base_bound` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.base_bound {p b : ℕ} (hp : Nat.Prime p) (hg : GoodBase p b) : b < p - 1
```

- `A258802.five_le_of_good` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.five_le_of_good {p : ℕ} (hp : Nat.Prime p) (h : ∃ b, GoodBase p b) : 5 ≤ p
```

- `A258802.implies_A258778` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.implies_A258778 (h : ∀ (p : ℕ), Nat.Prime p → ((∃ b, GoodBase p b) ↔ 5 ≤ p)) (n : ℕ) :
  2 < n →
    sInf {b | 2 ≤ b ∧ ∀ l ∈ (b.digits (Nat.nth Nat.Prime (n - 1))).permutations, Nat.Prime (Nat.ofDigits b l)} <
      Nat.nth Nat.Prime (n - 1) - 1
```

- `A258802.pair_iff` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.pair_iff {p b c a : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : c < b) (ha : 0 < a) (hab : a < b)
  (he : p = c + b * a) : GoodBase p b ↔ c ≠ a ∧ Nat.Prime (a + b * c)
```

- `A258802.desc_iff` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.desc_iff {p a : ℕ} (hp : Nat.Prime p) (ha : 2 ≤ a) (hl : a * (a + 1) ≤ p) :
  GoodBase p (p / a) ↔ Nat.Prime (a + p / a * (p % a))
```

- `A258802.leading_one_iff` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.leading_one_iff {p c : ℕ} (hp : Nat.Prime p) (hc : 2 ≤ c) (hl : 2 * c < p) :
  GoodBase p (p - c) ↔ Nat.Prime (1 + (p - c) * c)
```

- `A258802.square_iff` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.square_iff {p : ℕ} (hp : Nat.Prime p) :
  (∃ c, 2 ≤ c ∧ 2 * c < p ∧ GoodBase p (p - c)) ↔ ∃ x q, 0 < x ∧ x + 4 ≤ p ∧ Nat.Prime q ∧ p ^ 2 + 4 = x ^ 2 + 4 * q
```

- `A258802.no_low_zero` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.no_low_zero {p b : ℕ} (hp : 1 < p) (hg : GoodBase p b) : ¬p ≡ 1 [MOD b ^ 2]
```

- `A258802.modulus_pos` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.modulus_pos (t : ℕ) : 0 < modulus t
```

- `A258802.modulus_coprime` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.modulus_coprime {t : ℕ} (ht : Nat.Prime t) : t.Coprime (modulus t)
```

- `A258802.dvd_modulus` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.dvd_modulus {t n : ℕ} (hn : 0 < n) (hl : n ≤ t ^ 2) (h : ¬t ∣ n) : n ∣ modulus t
```

- `A258802.block_pair` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.block_pair {p t b a c : ℕ} (hpt : t ^ 3 < p) (hr : p ≡ t [MOD modulus t]) (ha : 0 < a) (hc : 0 < c)
  (hat : a ^ 2 < t) (hct : c ^ 2 < t) (hne : c ≠ a) (he : p = c + b * a) (hq : Nat.Prime (a + b * c)) : False
```

- `A258802.force_long` · line 213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.force_long {J B t p b : ℕ} (hJB : J ≤ B) (ht : B ^ 2 < t) (ht1 : t ≡ 1 [MOD (B ^ 2).factorial])
  (hp : Nat.Prime p) (hpt : t ^ 3 < p) (hr : p ≡ t [MOD modulus t]) (hg : GoodBase p b) (hs : ∀ d ∈ b.digits p, d < J) :
  B < b ∧ 2 < (b.digits p).length
```

- `A258802.decode` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.decode {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p) (hs : ∀ d ∈ b.digits p, d < J) :
  J.digits (encode J b p) = b.digits p
```

- `A258802.code_bounds` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.code_bounds {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p) (hs : ∀ d ∈ b.digits p, d < J) (hb : J ^ 24 < b)
  (hl : 2 < (b.digits p).length) : 0 < encode J b p ∧ encode J b p ^ 16 ≤ p ∧ b ^ 2 ≤ p
```

- `A258802.weight_bound` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.weight_bound {p b m : ℝ} (hp : 0 < p) (hb : 0 < b) (hm : 0 < m) (hb2 : b ^ 2 ≤ p) (hm16 : m ^ 16 ≤ p) :
  Real.log p / p ≤ 8 * ((b ^ (3 / 2))⁻¹ * (m ^ 2)⁻¹)
```

- `A258802.weights_summable` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.weights_summable : Summable fun x => 8 * ((↑x.1 ^ (3 / 2))⁻¹ * (↑x.2 ^ 2)⁻¹)
```

- `A258802.sparse_summable` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.sparse_summable {J : ℕ} (hJ : 2 ≤ J) : Summable fun p => Real.log ↑↑p / ↑↑p
```

- `A258802.prime_outside_sparse` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.prime_outside_sparse {J M t : ℕ} (hJ : 2 ≤ J) (hm : 0 < M) (hc : t.Coprime M) (N : ℕ) :
  ∃ p > N, Nat.Prime p ∧ p ≡ t [MOD M] ∧ p ∉ sparse J
```

- `A258802.unbounded_digits` · line 383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.unbounded_digits (K N : ℕ) : ∃ p > N, Nat.Prime p ∧ ∀ (b : ℕ), GoodBase p b → ∃ d ∈ b.digits p, K < d
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A258802.pair_digits` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.pair_digits {p b c a : ℕ} (hb : 2 ≤ b) (hc : c < b) (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
  b.digits p = [c, a]
```

- `A258802.base_bound` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.base_bound {p b : ℕ} (hp : Nat.Prime p) (hg : OMA.S_oeis_a258802.GoodBase p b) : b < p - 1
```

- `A258802.five_le_of_good` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.five_le_of_good {p : ℕ} (hp : Nat.Prime p) (h : ∃ b, OMA.S_oeis_a258802.GoodBase p b) : 5 ≤ p
```

- `A258802.implies_A258778` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.implies_A258778 (h : ∀ (p : ℕ), Nat.Prime p → ((∃ b, OMA.S_oeis_a258802.GoodBase p b) ↔ 5 ≤ p)) (n : ℕ) :
  2 < n →
    sInf {b | 2 ≤ b ∧ ∀ l ∈ (b.digits (Nat.nth Nat.Prime (n - 1))).permutations, Nat.Prime (Nat.ofDigits b l)} <
      Nat.nth Nat.Prime (n - 1) - 1
```

- `A258802.pair_iff` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.pair_iff {p b c a : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : c < b) (ha : 0 < a) (hab : a < b)
  (he : p = c + b * a) : OMA.S_oeis_a258802.GoodBase p b ↔ c ≠ a ∧ Nat.Prime (a + b * c)
```

- `A258802.desc_iff` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.desc_iff {p a : ℕ} (hp : Nat.Prime p) (ha : 2 ≤ a) (hl : a * (a + 1) ≤ p) :
  OMA.S_oeis_a258802.GoodBase p (p / a) ↔ Nat.Prime (a + p / a * (p % a))
```

- `A258802.leading_one_iff` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.leading_one_iff {p c : ℕ} (hp : Nat.Prime p) (hc : 2 ≤ c) (hl : 2 * c < p) :
  OMA.S_oeis_a258802.GoodBase p (p - c) ↔ Nat.Prime (1 + (p - c) * c)
```

- `A258802.square_iff` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.square_iff {p : ℕ} (hp : Nat.Prime p) :
  (∃ c, 2 ≤ c ∧ 2 * c < p ∧ OMA.S_oeis_a258802.GoodBase p (p - c)) ↔
    ∃ x q, 0 < x ∧ x + 4 ≤ p ∧ Nat.Prime q ∧ p ^ 2 + 4 = x ^ 2 + 4 * q
```

- `A258802.no_low_zero` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.no_low_zero {p b : ℕ} (hp : 1 < p) (hg : OMA.S_oeis_a258802.GoodBase p b) : ¬p ≡ 1 [MOD b ^ 2]
```

- `A258802.modulus_pos` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.modulus_pos (t : ℕ) : 0 < A258802.modulus t
```

- `A258802.modulus_coprime` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.modulus_coprime {t : ℕ} (ht : Nat.Prime t) : t.Coprime (A258802.modulus t)
```

- `A258802.dvd_modulus` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.dvd_modulus {t n : ℕ} (hn : 0 < n) (hl : n ≤ t ^ 2) (h : ¬t ∣ n) : n ∣ A258802.modulus t
```

- `A258802.block_pair` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.block_pair {p t b a c : ℕ} (hpt : t ^ 3 < p) (hr : p ≡ t [MOD A258802.modulus t]) (ha : 0 < a) (hc : 0 < c)
  (hat : a ^ 2 < t) (hct : c ^ 2 < t) (hne : c ≠ a) (he : p = c + b * a) (hq : Nat.Prime (a + b * c)) : False
```

- `A258802.force_long` · line 213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.force_long {J B t p b : ℕ} (hJB : J ≤ B) (ht : B ^ 2 < t) (ht1 : t ≡ 1 [MOD (B ^ 2).factorial])
  (hp : Nat.Prime p) (hpt : t ^ 3 < p) (hr : p ≡ t [MOD A258802.modulus t]) (hg : OMA.S_oeis_a258802.GoodBase p b)
  (hs : ∀ d ∈ b.digits p, d < J) : B < b ∧ 2 < (b.digits p).length
```

- `A258802.decode` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.decode {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p) (hs : ∀ d ∈ b.digits p, d < J) :
  J.digits (A258802.encode J b p) = b.digits p
```

- `A258802.code_bounds` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.code_bounds {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p) (hs : ∀ d ∈ b.digits p, d < J) (hb : J ^ 24 < b)
  (hl : 2 < (b.digits p).length) : 0 < A258802.encode J b p ∧ A258802.encode J b p ^ 16 ≤ p ∧ b ^ 2 ≤ p
```

- `A258802.weight_bound` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.weight_bound {p b m : ℝ} (hp : 0 < p) (hb : 0 < b) (hm : 0 < m) (hb2 : b ^ 2 ≤ p) (hm16 : m ^ 16 ≤ p) :
  Real.log p / p ≤ 8 * ((b ^ (3 / 2))⁻¹ * (m ^ 2)⁻¹)
```

- `A258802.weights_summable` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.weights_summable : Summable fun x => 8 * ((↑x.1 ^ (3 / 2))⁻¹ * (↑x.2 ^ 2)⁻¹)
```

- `A258802.sparse_summable` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.sparse_summable {J : ℕ} (hJ : 2 ≤ J) : Summable fun p => Real.log ↑↑p / ↑↑p
```

- `A258802.prime_outside_sparse` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.prime_outside_sparse {J M t : ℕ} (hJ : 2 ≤ J) (hm : 0 < M) (hc : t.Coprime M) (N : ℕ) :
  ∃ p > N, Nat.Prime p ∧ p ≡ t [MOD M] ∧ p ∉ A258802.sparse J
```

- `A258802.unbounded_digits` · line 383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.unbounded_digits (K N : ℕ) :
  ∃ p > N, Nat.Prime p ∧ ∀ (b : ℕ), OMA.S_oeis_a258802.GoodBase p b → ∃ d ∈ b.digits p, K < d
```

- `A258802.test_iff` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.test_iff {n : ℕ} (hn : n ≤ 1000000) : A258802.test n = true ↔ Nat.Prime n
```

- `A258802.smaller` · line 441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.smaller {p a : ℕ} (ha : 2 ≤ a) (hl : a * (a + 1) ≤ p) : a + p / a * (p % a) < p
```

- `A258802.trial_good` · line 450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.trial_good {p a : ℕ} (hp : Nat.Prime p) (hm : p ≤ 1000000) (ha : 2 ≤ a) (h : A258802.trial p a = true) :
  OMA.S_oeis_a258802.GoodBase p (p / a)
```

- `A258802.seek_good` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.seek_good {p : ℕ} (hp : Nat.Prime p) (hm : p ≤ 1000000) (k a : ℕ) (ha : 2 ≤ a) (h : A258802.seek p k a = true) :
  ∃ b, OMA.S_oeis_a258802.GoodBase p b
```

- `A258802.batch_good` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.batch_good {p : ℕ} (hp : Nat.Prime p) (hm : p ≤ 1000000) (s k : ℕ) (hs : s ≤ p) (hl : p < s + k)
  (h : A258802.batch s k = true) : ∃ b, OMA.S_oeis_a258802.GoodBase p b
```

- `A258802.chunks_good` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.chunks_good {p : ℕ} (hp : Nat.Prime p) (hm : p ≤ 1000000) (s k n : ℕ) (hs : s ≤ p) (hl : p < s + k * n)
  (h : A258802.chunks s k n = true) : ∃ b, OMA.S_oeis_a258802.GoodBase p b
```

- `A258802.checked_0` · line 492 · verified · axioms none

```lean
A258802.checked_0 : A258802.chunks 7 1000 5 = true
```

- `A258802.checked_1` · line 493 · verified · axioms none

```lean
A258802.checked_1 : A258802.chunks 5007 1000 5 = true
```

- `A258802.checked_2` · line 494 · verified · axioms none

```lean
A258802.checked_2 : A258802.chunks 10007 1000 5 = true
```

- `A258802.checked_3` · line 495 · verified · axioms none

```lean
A258802.checked_3 : A258802.chunks 15007 1000 5 = true
```

- `A258802.checked_4` · line 496 · verified · axioms none

```lean
A258802.checked_4 : A258802.chunks 20007 1000 5 = true
```

- `A258802.checked_5` · line 497 · verified · axioms none

```lean
A258802.checked_5 : A258802.chunks 25007 1000 5 = true
```

- `A258802.checked_6` · line 498 · verified · axioms none

```lean
A258802.checked_6 : A258802.chunks 30007 1000 5 = true
```

- `A258802.checked_7` · line 499 · verified · axioms none

```lean
A258802.checked_7 : A258802.chunks 35007 1000 5 = true
```

- `A258802.checked_8` · line 500 · verified · axioms none

```lean
A258802.checked_8 : A258802.chunks 40007 1000 5 = true
```

- `A258802.checked_9` · line 501 · verified · axioms none

```lean
A258802.checked_9 : A258802.chunks 45007 1000 5 = true
```

- `A258802.checked_10` · line 502 · verified · axioms none

```lean
A258802.checked_10 : A258802.chunks 50007 1000 5 = true
```

- `A258802.checked_11` · line 503 · verified · axioms none

```lean
A258802.checked_11 : A258802.chunks 55007 1000 5 = true
```

- `A258802.checked_12` · line 504 · verified · axioms none

```lean
A258802.checked_12 : A258802.chunks 60007 1000 5 = true
```

- `A258802.checked_13` · line 505 · verified · axioms none

```lean
A258802.checked_13 : A258802.chunks 65007 1000 5 = true
```

- `A258802.checked_14` · line 506 · verified · axioms none

```lean
A258802.checked_14 : A258802.chunks 70007 1000 5 = true
```

- `A258802.checked_15` · line 507 · verified · axioms none

```lean
A258802.checked_15 : A258802.chunks 75007 1000 5 = true
```

- `A258802.checked_16` · line 508 · verified · axioms none

```lean
A258802.checked_16 : A258802.chunks 80007 1000 5 = true
```

- `A258802.checked_17` · line 509 · verified · axioms none

```lean
A258802.checked_17 : A258802.chunks 85007 1000 5 = true
```

- `A258802.checked_18` · line 510 · verified · axioms none

```lean
A258802.checked_18 : A258802.chunks 90007 1000 5 = true
```

- `A258802.checked_19` · line 511 · verified · axioms none

```lean
A258802.checked_19 : A258802.chunks 95007 1000 5 = true
```

- `A258802.finite_good` · line 513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.finite_good {p : ℕ} (hp : Nat.Prime p) (hm : p ≤ 100000) (h5 : 5 ≤ p) : ∃ b, OMA.S_oeis_a258802.GoodBase p b
```

- `A258802.finite_iff` · line 547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.finite_iff (p : ℕ) (hp : Nat.Prime p) (hm : p ≤ 100000) : (∃ b, OMA.S_oeis_a258802.GoodBase p b) ↔ 5 ≤ p
```

- `A258802.exact_implication` · line 570 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.exact_implication (h : ∀ (p : ℕ), Nat.Prime p → ((∃ b, OMA.S_oeis_a258802.GoodBase p b) ↔ 5 ≤ p)) (n : ℕ) :
  2 < n → OMA.S_oeis_a258778.a n < OMA.S_oeis_a258778.pr n - 1
```

- `A258802.factor_cycle` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.factor_cycle :
  Nat.Prime 193 ∧
    5 * (5 + 1) ≤ 193 ∧
      7 * (7 + 1) ≤ 193 ∧
        5 + 193 / 5 * (193 % 5) = 119 ∧
          7 + 193 / 7 * (193 % 7) = 115 ∧ Nat.minFac 119 = 7 ∧ Nat.minFac 115 = 5 ∧ ¬Nat.Prime 119 ∧ ¬Nat.Prime 115
```

- `A258802.common_divisor` · line 587 · verified · axioms `propext`

```lean
A258802.common_divisor {b d : ℕ} {l : List ℕ} (h : ∀ e ∈ l, e = d) : d ∣ Nat.ofDigits b l
```

- `A258802.abs_or_rep` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.abs_or_rep {p b : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hl : b < p - 1) (ha : OMA.S_oeis_a258778.IsAbsPrime b p) :
  OMA.S_oeis_a258802.GoodBase p b ∨ A258802.Rep p b
```

- `A258802.ones_mod` · line 607 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.ones_mod (b n : ℕ) :
  Nat.ofDigits b (List.replicate n 1) ≡ 0 [MOD b + 1] ∨ Nat.ofDigits b (List.replicate n 1) ≡ 1 [MOD b + 1]
```

- `A258802.rep_divides` · line 622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.rep_divides {p b : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hl : b < p - 1) (hr : A258802.Rep p b) :
  b * (b + 1) ∣ p - 1
```

- `A258802.trivial_abs` · line 639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.trivial_abs {p : ℕ} (h5 : 5 ≤ p) (hp : Nat.Prime p) : OMA.S_oeis_a258778.IsAbsPrime (p - 1) p
```

- `A258802.least_exists` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.least_exists (H : ∀ (n : ℕ), 2 < n → OMA.S_oeis_a258778.a n < OMA.S_oeis_a258778.pr n - 1) {p : ℕ}
  (hp : Nat.Prime p) (h5 : 5 ≤ p) : ∃ b, 2 ≤ b ∧ b < p - 1 ∧ OMA.S_oeis_a258778.IsAbsPrime b p
```

- `A258802.split_iff` · line 668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A258802.split_iff :
  (∀ (p : ℕ), Nat.Prime p → ((∃ b, OMA.S_oeis_a258802.GoodBase p b) ↔ 5 ≤ p)) ↔
    (∀ (n : ℕ), 2 < n → OMA.S_oeis_a258778.a n < OMA.S_oeis_a258778.pr n - 1) ∧
      ∀ (p b : ℕ),
        Nat.Prime p → 2 ≤ b → b < p - 1 → A258802.Rep p b → b * (b + 1) ∣ p - 1 → ∃ b', OMA.S_oeis_a258802.GoodBase p b'
```

### [`sample.lean`](lean/unverified/sample.lean)

**unverified — fails.**

First error

> Function expected at
>   chunks
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   7
> 
> Hint: The identifier `chunks` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

- `run_test` · line 3 · unverified · axioms unavailable

```lean
theorem run_test : chunks 7 1000 100 = true
```

### [`short.lean`](lean/unverified/short.lean)

**unverified — fails.**

First error

> Function expected at
>   chunks
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   7
> 
> Hint: The identifier `chunks` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

- `run_test` · line 3 · unverified · axioms unavailable

```lean
theorem run_test : chunks 7 1000 5 = true
```

### [`speed.lean`](lean/speed.lean)

**verified.**

- `test_iff` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
test_iff {n : ℕ} (hn : n ≤ 1000000) : test n = true ↔ Nat.Prime n
```

- `run_test` · line 42 · verified · axioms none

```lean
run_test : chunks 7 1000 100 = true
```

### [`start.lean`](lean/unverified/start.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a258802`

- `pair_digits` · line 5 · unverified · axioms unavailable

```lean
theorem pair_digits {p b c a : ℕ} (hb : 2 ≤ b) (hc : c < b)
    (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
    Nat.digits b p = [c,a]
```

- `base_bound` · line 10 · unverified · axioms unavailable

```lean
theorem base_bound {p b : ℕ} (hp : Nat.Prime p) (hg : GoodBase p b) :
    b < p - 1
```

- `five_le_of_good` · line 29 · unverified · axioms unavailable

```lean
theorem five_le_of_good {p : ℕ} (hp : Nat.Prime p) (h : ∃ b, GoodBase p b) :
    5 ≤ p
```

- `implies_A258778` · line 38 · unverified · axioms unavailable

```lean
theorem implies_A258778
    (h : ∀ p : ℕ, p.Prime → ((∃ b : ℕ, GoodBase p b) ↔ 5 ≤ p)) :
    ∀ n : ℕ, 2 < n →
      sInf {b : ℕ | 2 ≤ b ∧ ∀ l ∈ (Nat.digits b (Nat.nth Nat.Prime (n - 1))).permutations,
        Nat.Prime (Nat.ofDigits b l)} < Nat.nth Nat.Prime (n - 1) - 1
```

- `pair_iff` · line 52 · unverified · axioms unavailable

```lean
theorem pair_iff {p b c a : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : c < b)
    (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
    GoodBase p b ↔ c ≠ a ∧ Nat.Prime (a + b * c)
```

- `desc_iff` · line 72 · unverified · axioms unavailable

```lean
theorem desc_iff {p a : ℕ} (hp : Nat.Prime p) (ha : 2 ≤ a) (hl : a * (a + 1) ≤ p) :
    GoodBase p (p / a) ↔ Nat.Prime (a + p / a * (p % a))
```

- `leading_one_iff` · line 81 · unverified · axioms unavailable

```lean
theorem leading_one_iff {p c : ℕ} (hp : Nat.Prime p) (hc : 2 ≤ c) (hl : 2*c < p) :
    GoodBase p (p-c) ↔ Nat.Prime (1 + (p-c)*c)
```

- `square_iff` · line 86 · unverified · axioms unavailable

```lean
theorem square_iff {p : ℕ} (hp : Nat.Prime p) :
    (∃ c, 2 ≤ c ∧ 2*c < p ∧ GoodBase p (p-c)) ↔
      ∃ x q : ℕ, 0 < x ∧ x + 4 ≤ p ∧ q.Prime ∧ p^2 + 4 = x^2 + 4*q
```

- `no_low_zero` · line 112 · unverified · axioms unavailable

```lean
theorem no_low_zero {p b : ℕ} (hp : 1 < p) (hg : GoodBase p b) :
    ¬ p ≡ 1 [MOD b^2]
```

- `modulus_pos` · line 135 · unverified · axioms unavailable

```lean
theorem modulus_pos (t : ℕ) : 0 < modulus t
```

- `modulus_coprime` · line 140 · unverified · axioms unavailable

```lean
theorem modulus_coprime {t : ℕ} (ht : t.Prime) : t.Coprime (modulus t)
```

- `dvd_modulus` · line 145 · unverified · axioms unavailable

```lean
theorem dvd_modulus {t n : ℕ} (hn : 0 < n) (hl : n ≤ t^2) (h : ¬t ∣ n) :
    n ∣ modulus t
```

- `block_pair` · line 149 · unverified · axioms unavailable

```lean
theorem block_pair {p t b a c : ℕ} (hpt : t^3 < p) (hr : p ≡ t [MOD modulus t])
    (ha : 0 < a) (hc : 0 < c) (hat : a^2 < t) (hct : c^2 < t)
    (hne : c ≠ a) (he : p = c + b*a) (hq : Nat.Prime (a+b*c)) : False
```

- `force_long` · line 189 · unverified · axioms unavailable

```lean
theorem force_long {J B t p b : ℕ} (hJB : J ≤ B) (ht : B^2 < t)
    (ht1 : t ≡ 1 [MOD (B^2).factorial]) (hp : p.Prime)
    (hpt : t^3 < p) (hr : p ≡ t [MOD modulus t])
    (hg : GoodBase p b) (hs : ∀ d ∈ Nat.digits b p, d < J) :
    B < b ∧ 2 < (Nat.digits b p).length
```

## Beaten and unfiled work

- [`oeis-a258802.lean`](unfiled/oeis-a258802.lean) · unfiled · Proof attempt for A258802: Least base b >= 2 such that prime(n) is an absolute prime in base b with at least 2 distinct digits or 0 if no such base exists. · `type_of% @OMA.S_oeis_a258802.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
