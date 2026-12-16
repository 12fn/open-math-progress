# oeis-a225775

A225775: Numbers k such that antisigma(x) = antisigma(x+1) = k has solution.

[Left to Solve](https://lefttosolve.com/p/oeis-a225775) · [OEIS A225775](https://oeis.org/A225775)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T12:44:56Z
- Time spent · 148 min
- Outcome · released (gap)

**Approach.** Set A(n)=n(n+1)/2-sigma(n), prove the exact collision equation, and try the stronger assertion that every positive collision is consecutive. Develop divisor-sum bounds, finite fiber and distance bounds, parity and 2-adic restrictions, prime-power classifications, and prime-factor searches. Also retain a finite-window criterion that would refute the actual equivalence if a distant collision without any consecutive witness were found.

**Where it broke.** The universal reverse implication remains unproved. From n>=1, d>=2 and 2*sigma(n+d)=2*sigma(n)+d*(2*n+d+1), no argument constructs x>=1 with A(x)=A(x+1)=A(n), and no argument excludes all such equations. Even in the restricted regime n>=5 and sigma(n+d)<=3*(n+d), the remaining necessary case is d=2, n prime, and sigma(n+2)=3*(n+2)-2. The bounds on the possible distance depend on n and do not yield a uniform finite verification.

**Salvage.** `OMA.A225775.consecutive_implies_repeat`, `OMA.A225775.sigma_le_tri`, `OMA.A225775.antisigma_add_sigma`, `OMA.A225775.two_mul_tri`, `OMA.A225775.equal_iff_sigma_equation`, `OMA.A225775.equal_gap_iff`, `OMA.A225775.sigma_ge_self`, `OMA.A225775.sigma_ge_succ`, `OMA.A225775.collision_gap_bound`, `OMA.A225775.sigma_le_self_add_half_tri`, `OMA.A225775.antisigma_grows_past_double`, `OMA.A225775.equal_input_le_double`, `OMA.A225775.odd_sigma_prime_pow_exponent`, `OMA.A225775.power_square_or_twice`, `OMA.A225775.odd_sigma_square_or_twice`, `OMA.A225775.gap_two_forces_square`, `OMA.A225775.input_le_antisigma_add_one`, `OMA.A225775.fiber_bound`, `OMA.A225775.antisigma_eq_zero_iff`, `OMA.A225775.dyadic_reciprocal_sum_bound`, `OMA.A225775.sigma_le_dyadic_bound`, `OMA.A225775.collision_gap_lt_two_mul`, `OMA.A225775.equal_gap_lt_dyadic`, `OMA.A225775.mod_four_mul_two`, `OMA.A225775.sigma_prime_pow_mod_two`, `OMA.A225775.sigma_two_pow_odd`, `OMA.A225775.mod_four_sigma_prime_pow`, `OMA.A225775.prime_square_mul_square`, `OMA.A225775.sigma_mod_four_two_prime_square`, `OMA.A225775.gap_four_prime_square`, `OMA.A225775.equal_input_near`, `OMA.A225775.disproof_of_finite_window`, `OMA.A225775.sigma_two_pow_add_one`, `OMA.A225775.prime_consecutive_only_five`, `OMA.A225775.small_collisions_fin`, `OMA.A225775.small_collisions`, `OMA.A225775.main_small_values`, `OMA.A225775.main_of_no_far_collisions`, `OMA.A225775.sigma_four_mul_prime`, `OMA.A225775.four_prime_gap_four_iff`, `OMA.A225775.prime_gap_two_iff`, `OMA.A225775.even_gap_power_two_divisibility`, `OMA.A225775.even_gap_sigma_obstruction`, `OMA.A225775.collision_larger_not_abundant`, `OMA.A225775.sigma_prime_power_le`, `OMA.A225775.prime_power_collision`, `OMA.A225775.prime_add_one_dvd_odd_sigma`, `OMA.A225775.odd_square_mod_eight`, `OMA.A225775.odd_power_mod_eight`, `OMA.A225775.sigma_odd_prime_power_residue`, `OMA.A225775.sigmaOddResidue_mod`, `OMA.A225775.sigmaOddResidue_mul_fin`, `OMA.A225775.sigmaOddResidue_mul`, `OMA.A225775.sigma_odd_residue`, `OMA.A225775.sigma_mod_eight_of_seven`, `OMA.A225775.gap_two_mod_eight`, `OMA.A225775.sigma_le_add_three_prime`, `OMA.A225775.low_abundance_far_collision`, `OMA.A225775.triperfect_no_far_collision`

**Closeness (self-estimate).** The forward implication and the exact target for every k<=100 are proved. The global reverse implication is still a mathematical gap. The conditional theorem main_of_no_far_collisions explicitly assumes the missing stronger assertion.

**Recorded Lean result.** All 59 declarations in salvage.lean passed Lean checking and the axiom audit. OMA.solution has no completed proof; the target check reports REJECTED: lint: forbidden: 'sorry'.

**Dead-end summary.**

DEAD END: the universal reverse implication remains unresolved.

Write A(n)=n(n+1)/2-sigma(n). For positive n and d, equality A(n)=A(n+d) is equivalent to

2*sigma(n+d)=2*sigma(n)+d*(2*n+d+1).

The missing step is to construct a consecutive witness of A(n) from every repeated value, or to exclude all solutions of this equation with d>=2. Excluding distant collisions would be sufficient, but is stronger than the stated equivalence.

The 59 checked lemmas in salvage.lean prove the forward implication, the exact equivalence for k<=100, finite fiber and distance bounds, square/twice-square parity restrictions, modulo-four and modulo-eight restrictions, and prime-power and abundance classifications. A prime p with A(p)=A(p+1) must be 5. If n>=5, d>=2, A(n)=A(n+d), and sigma(n+d)<=3*(n+d), then d=2, n is prime, and sigma(n+2)=3*(n+2)-2. This remaining case has not been excluded for unbounded n. Triperfect larger inputs cannot give distant collisions.

The finite-window bound confines every positive input sharing A(n) to a computable neighborhood of n, but its radius depends on n. It supports checking a proposed counterexample; it does not turn the universal assertion into one finite check. The lemma main_of_no_far_collisions retains its explicit unproved hypothesis.

The monotonicity approach fails: A(1678)=1406161>A(1680)=1406088, and A(332637)=55323409683>A(332640)=55323399600. Neither pair gives equal values.

No counterexample was found. The documented finite reductions and searches exclude distant collisions through larger input 10^18 computationally; that finite computation is not kernel-certified. The final corrected structured square search examined 6,075,226,604 cases and rejected every candidate, including five final cases with independently verified factor/primality certificates. Further structured searches are described in computation.md. These searches leave unbounded inputs and unrestricted factorizations.

All salvage declarations passed the axiom audit with only propext, Classical.choice and Quot.sound. The full target remains unproved and its placeholder is rejected by the target check. No implication to a separate well-known open problem was established.

**Logged details.**

- 2026-12-09T12:44:56Z · released · 148m

**Lean files.** [`abundance.lean`](lean/abundance.lean), [`bounds.lean`](lean/bounds.lean), [`check_names.lean`](lean/check_names.lean), [`checks.lean`](lean/unverified/checks.lean), [`helpers.lean`](lean/helpers.lean), [`helpers_extended.lean`](lean/helpers_extended.lean), [`modfour.lean`](lean/modfour.lean), [`nonmonotonic.lean`](lean/unverified/nonmonotonic.lean), [`parity.lean`](lean/parity.lean), [`prime_case.lean`](lean/prime_case.lean), [`prime_checks.lean`](lean/unverified/prime_checks.lean), [`prime_gap_cases.lean`](lean/prime_gap_cases.lean), [`Salvage.lean`](lean/Salvage.lean), [`salvage_mod8.lean`](lean/salvage_mod8.lean), [`sigma_mod8.lean`](lean/sigma_mod8.lean), [`small_values.lean`](lean/small_values.lean), [`triperfect.lean`](lean/triperfect.lean), [`valuation.lean`](lean/valuation.lean)

## Lemma index

### [`abundance.lean`](lean/abundance.lean)

**verified.**

- `OMA.A225775.consecutive_implies_repeat` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.consecutive_implies_repeat (k : ℕ)
  (h : ∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) :
  ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_le_tri` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n * (n + 1) / 2
```

- `OMA.A225775.antisigma_add_sigma` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_add_sigma (n : ℕ) :
  OMA.S_oeis_a225775.antisigma n + (ArithmeticFunction.sigma 1) n = n * (n + 1) / 2
```

- `OMA.A225775.two_mul_tri` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1)
```

- `OMA.A225775.equal_iff_sigma_equation` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_iff_sigma_equation (n m : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m ↔
    n * (n + 1) + 2 * (ArithmeticFunction.sigma 1) m = m * (m + 1) + 2 * (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.equal_gap_iff` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_iff (n d : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d) ↔
    2 * (ArithmeticFunction.sigma 1) (n + d) = 2 * (ArithmeticFunction.sigma 1) n + d * (2 * n + d + 1)
```

- `OMA.A225775.sigma_ge_self` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_self (n : ℕ) : n ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.sigma_ge_succ` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_succ {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.collision_gap_bound` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  3 * (n + d) ≤ (ArithmeticFunction.sigma 1) (n + d) + 3
```

- `OMA.A225775.sigma_le_self_add_half_tri` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_self_add_half_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n + n / 2 * (n / 2 + 1) / 2
```

- `OMA.A225775.antisigma_grows_past_double` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_grows_past_double {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n < m) :
  OMA.S_oeis_a225775.antisigma n < OMA.S_oeis_a225775.antisigma m
```

- `OMA.A225775.equal_input_le_double` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_le_double {n m : ℕ} (hn : 1 ≤ n)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) : m ≤ 2 * n
```

- `OMA.A225775.odd_sigma_prime_pow_exponent` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_prime_pow_exponent {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2)
  (h : Odd ((ArithmeticFunction.sigma 1) (p ^ e))) : Even e
```

- `OMA.A225775.power_square_or_twice` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.power_square_or_twice (p e : ℕ) (h : p = 2 ∨ Even e) : ∃ a, p ^ e = a * a ∨ p ^ e = 2 * a * a
```

- `OMA.A225775.odd_sigma_square_or_twice` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_square_or_twice (n : ℕ) (h : Odd ((ArithmeticFunction.sigma 1) n)) :
  ∃ a, n = a * a ∨ n = 2 * a * a
```

- `OMA.A225775.gap_two_forces_square` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_forces_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (∃ a, n = a * a ∨ n = 2 * a * a) ∨ ∃ a, n + 2 = a * a ∨ n + 2 = 2 * a * a
```

- `OMA.A225775.input_le_antisigma_add_one` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.input_le_antisigma_add_one {n : ℕ} (hn : 3 ≤ n) : n ≤ OMA.S_oeis_a225775.antisigma n + 1
```

- `OMA.A225775.fiber_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.fiber_bound {n k : ℕ} (h : OMA.S_oeis_a225775.antisigma n = k) : n ≤ k + 2
```

- `OMA.A225775.antisigma_eq_zero_iff` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_eq_zero_iff (n : ℕ) : OMA.S_oeis_a225775.antisigma n = 0 ↔ n ≤ 2
```

- `OMA.A225775.dyadic_reciprocal_sum_bound` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.dyadic_reciprocal_sum_bound (n L : ℕ) : ∑ d ∈ Finset.Ico 1 (2 ^ L), n / d ≤ L * n
```

- `OMA.A225775.sigma_le_dyadic_bound` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_dyadic_bound {n L : ℕ} (hn : n < 2 ^ L) : (ArithmeticFunction.sigma 1) n ≤ L * n
```

- `OMA.A225775.collision_gap_lt_two_mul` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_lt_two_mul {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d))
  (hs : (ArithmeticFunction.sigma 1) (n + d) ≤ L * (n + d)) : d < 2 * L
```

- `OMA.A225775.equal_gap_lt_dyadic` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_lt_dyadic {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) (hL : n + d < 2 ^ L) : d < 2 * L
```

- `OMA.A225775.mod_four_mul_two` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_mul_two (a b : ℕ) (h : a * b % 4 = 2) : a % 4 = 2 ∧ Odd b ∨ Odd a ∧ b % 4 = 2
```

- `OMA.A225775.sigma_prime_pow_mod_two` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_prime_pow_mod_two {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (p ^ e) % 2 = (e + 1) % 2
```

- `OMA.A225775.sigma_two_pow_odd` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_odd (e : ℕ) : Odd ((ArithmeticFunction.sigma 1) (2 ^ e))
```

- `OMA.A225775.mod_four_sigma_prime_pow` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_sigma_prime_pow {p e : ℕ} (hp : Nat.Prime p) (h : (ArithmeticFunction.sigma 1) (p ^ e) % 4 = 2) :
  ∃ a, p ^ e = p * a * a
```

- `OMA.A225775.prime_square_mul_square` · line 277 · verified · axioms `propext`

```lean
OMA.A225775.prime_square_mul_square {n m : ℕ} (hn : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a))
  (hm : ∃ a, m = a * a ∨ m = 2 * a * a) : ∃ p a, Nat.Prime p ∧ (n * m = p * a * a ∨ n * m = 2 * p * a * a)
```

- `OMA.A225775.sigma_mod_four_two_prime_square` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_mod_four_two_prime_square (n : ℕ) (h : (ArithmeticFunction.sigma 1) n % 4 = 2) :
  ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.gap_four_prime_square` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_four_prime_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 4))
  (hσ : (ArithmeticFunction.sigma 1) (n + 4) % 4 = 0) : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.equal_input_near` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_near {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L) :
  n < m + 2 * L ∧ m < n + 2 * L
```

- `OMA.A225775.disproof_of_finite_window` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.disproof_of_finite_window {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m)
  (heq : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L)
  (hcheck :
    ∀ x ∈ Finset.Ico (n - 2 * L + 1) (n + 2 * L),
      OMA.S_oeis_a225775.antisigma x ≠ OMA.S_oeis_a225775.antisigma n ∨
        OMA.S_oeis_a225775.antisigma (x + 1) ≠ OMA.S_oeis_a225775.antisigma n) :
  ¬∀ (k : ℕ),
      (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
        ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_two_pow_add_one` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_add_one (e : ℕ) : (ArithmeticFunction.sigma 1) (2 ^ e) + 1 = 2 * 2 ^ e
```

- `OMA.A225775.prime_consecutive_only_five` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_consecutive_only_five {p : ℕ} (hp : Nat.Prime p)
  (h : OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 1)) : p = 5
```

- `OMA.A225775.small_collisions_fin` · line 428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions_fin (n m : Fin 103) :
  1 ≤ ↑n →
    1 ≤ ↑m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma ↑n = OMA.S_oeis_a225775.antisigma ↑m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.small_collisions` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions (n m : ℕ) (hn : n ≤ 102) (hm : m ≤ 102) :
  1 ≤ n →
    1 ≤ m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.main_small_values` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_small_values (k : ℕ) (hk : k ≤ 100) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.main_of_no_far_collisions` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_of_no_far_collisions
  (hfar : ∀ (n d : ℕ), 1 ≤ n → 2 ≤ d → OMA.S_oeis_a225775.antisigma n ≠ OMA.S_oeis_a225775.antisigma (n + d)) (k : ℕ) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_four_mul_prime` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_four_mul_prime {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (4 * p) = 7 * (p + 1)
```

- `OMA.A225775.four_prime_gap_four_iff` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.four_prime_gap_four_iff {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  OMA.S_oeis_a225775.antisigma (4 * p) = OMA.S_oeis_a225775.antisigma (4 * p + 4) ↔
    4 * (ArithmeticFunction.sigma 1) (4 * p + 4) + 24 = 23 * (4 * p + 4)
```

- `OMA.A225775.prime_gap_two_iff` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_gap_two_iff {p : ℕ} (hp : Nat.Prime p) :
  OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 2) ↔
    (ArithmeticFunction.sigma 1) (p + 2) + 2 = 3 * (p + 2)
```

- `OMA.A225775.even_gap_power_two_divisibility` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.even_gap_power_two_divisibility {n d r : ℕ} (hd : Even d) (hnσ : 2 ^ r ∣ (ArithmeticFunction.sigma 1) n)
  (hmσ : 2 ^ r ∣ (ArithmeticFunction.sigma 1) (n + d))
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) : 2 ^ (r + 1) ∣ d
```

- `OMA.A225775.even_gap_sigma_obstruction` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.even_gap_sigma_obstruction {n d r : ℕ} (hd : Even d) (hnot : ¬2 ^ (r + 1) ∣ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  ¬2 ^ r ∣ (ArithmeticFunction.sigma 1) n ∨ ¬2 ^ r ∣ (ArithmeticFunction.sigma 1) (n + d)
```

- `OMA.A225775.collision_larger_not_abundant` · line 524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_larger_not_abundant {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hmσ : (ArithmeticFunction.sigma 1) m ≤ 2 * m) :
  n = 1 ∧ m = 2 ∨ n = 5 ∧ m = 6
```

- `OMA.A225775.sigma_prime_power_le` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_prime_power_le {p e : ℕ} (hp : Nat.Prime p) : (ArithmeticFunction.sigma 1) (p ^ e) + 1 ≤ 2 * p ^ e
```

- `OMA.A225775.prime_power_collision` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_power_collision {n p e : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) (hnm : n < p ^ e)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (p ^ e)) : n = 1 ∧ p ^ e = 2
```

### [`bounds.lean`](lean/bounds.lean)

**verified.**

- `dyadic_reciprocal_sum_bound` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
dyadic_reciprocal_sum_bound (n L : ℕ) : ∑ d ∈ Ico 1 (2 ^ L), n / d ≤ L * n
```

- `sigma_le_dyadic_bound` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
sigma_le_dyadic_bound {n L : ℕ} (hn : n < 2 ^ L) : (ArithmeticFunction.sigma 1) n ≤ L * n
```

### [`check_names.lean`](lean/check_names.lean)

**verified.**

No named theorems or lemmas found.

### [`checks.lean`](lean/unverified/checks.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.div_add_div_same`

No named theorems or lemmas found.

### [`helpers.lean`](lean/helpers.lean)

**verified.**

- `OMA.A225775.consecutive_implies_repeat` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.consecutive_implies_repeat (k : ℕ)
  (h : ∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) :
  ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_le_tri` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n * (n + 1) / 2
```

- `OMA.A225775.antisigma_add_sigma` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_add_sigma (n : ℕ) :
  OMA.S_oeis_a225775.antisigma n + (ArithmeticFunction.sigma 1) n = n * (n + 1) / 2
```

- `OMA.A225775.two_mul_tri` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1)
```

- `OMA.A225775.equal_iff_sigma_equation` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_iff_sigma_equation (n m : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m ↔
    n * (n + 1) + 2 * (ArithmeticFunction.sigma 1) m = m * (m + 1) + 2 * (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.equal_gap_iff` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_iff (n d : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d) ↔
    2 * (ArithmeticFunction.sigma 1) (n + d) = 2 * (ArithmeticFunction.sigma 1) n + d * (2 * n + d + 1)
```

- `OMA.A225775.sigma_ge_self` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_self (n : ℕ) : n ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.sigma_ge_succ` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_succ {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.collision_gap_bound` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  3 * (n + d) ≤ (ArithmeticFunction.sigma 1) (n + d) + 3
```

- `OMA.A225775.sigma_le_self_add_half_tri` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_self_add_half_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n + n / 2 * (n / 2 + 1) / 2
```

- `OMA.A225775.antisigma_grows_past_double` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_grows_past_double {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n < m) :
  OMA.S_oeis_a225775.antisigma n < OMA.S_oeis_a225775.antisigma m
```

- `OMA.A225775.equal_input_le_double` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_le_double {n m : ℕ} (hn : 1 ≤ n)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) : m ≤ 2 * n
```

- `OMA.A225775.odd_sigma_prime_pow_exponent` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_prime_pow_exponent {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2)
  (h : Odd ((ArithmeticFunction.sigma 1) (p ^ e))) : Even e
```

- `OMA.A225775.power_square_or_twice` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.power_square_or_twice (p e : ℕ) (h : p = 2 ∨ Even e) : ∃ a, p ^ e = a * a ∨ p ^ e = 2 * a * a
```

- `OMA.A225775.odd_sigma_square_or_twice` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_square_or_twice (n : ℕ) (h : Odd ((ArithmeticFunction.sigma 1) n)) :
  ∃ a, n = a * a ∨ n = 2 * a * a
```

- `OMA.A225775.gap_two_forces_square` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_forces_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (∃ a, n = a * a ∨ n = 2 * a * a) ∨ ∃ a, n + 2 = a * a ∨ n + 2 = 2 * a * a
```

- `OMA.A225775.input_le_antisigma_add_one` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.input_le_antisigma_add_one {n : ℕ} (hn : 3 ≤ n) : n ≤ OMA.S_oeis_a225775.antisigma n + 1
```

- `OMA.A225775.fiber_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.fiber_bound {n k : ℕ} (h : OMA.S_oeis_a225775.antisigma n = k) : n ≤ k + 2
```

- `OMA.A225775.antisigma_eq_zero_iff` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_eq_zero_iff (n : ℕ) : OMA.S_oeis_a225775.antisigma n = 0 ↔ n ≤ 2
```

- `OMA.A225775.dyadic_reciprocal_sum_bound` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.dyadic_reciprocal_sum_bound (n L : ℕ) : ∑ d ∈ Finset.Ico 1 (2 ^ L), n / d ≤ L * n
```

- `OMA.A225775.sigma_le_dyadic_bound` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_dyadic_bound {n L : ℕ} (hn : n < 2 ^ L) : (ArithmeticFunction.sigma 1) n ≤ L * n
```

- `OMA.A225775.collision_gap_lt_two_mul` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_lt_two_mul {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d))
  (hs : (ArithmeticFunction.sigma 1) (n + d) ≤ L * (n + d)) : d < 2 * L
```

- `OMA.A225775.equal_gap_lt_dyadic` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_lt_dyadic {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) (hL : n + d < 2 ^ L) : d < 2 * L
```

### [`helpers_extended.lean`](lean/helpers_extended.lean)

**verified.**

- `OMA.A225775.consecutive_implies_repeat` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.consecutive_implies_repeat (k : ℕ)
  (h : ∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) :
  ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_le_tri` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n * (n + 1) / 2
```

- `OMA.A225775.antisigma_add_sigma` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_add_sigma (n : ℕ) :
  OMA.S_oeis_a225775.antisigma n + (ArithmeticFunction.sigma 1) n = n * (n + 1) / 2
```

- `OMA.A225775.two_mul_tri` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1)
```

- `OMA.A225775.equal_iff_sigma_equation` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_iff_sigma_equation (n m : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m ↔
    n * (n + 1) + 2 * (ArithmeticFunction.sigma 1) m = m * (m + 1) + 2 * (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.equal_gap_iff` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_iff (n d : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d) ↔
    2 * (ArithmeticFunction.sigma 1) (n + d) = 2 * (ArithmeticFunction.sigma 1) n + d * (2 * n + d + 1)
```

- `OMA.A225775.sigma_ge_self` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_self (n : ℕ) : n ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.sigma_ge_succ` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_succ {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.collision_gap_bound` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  3 * (n + d) ≤ (ArithmeticFunction.sigma 1) (n + d) + 3
```

- `OMA.A225775.sigma_le_self_add_half_tri` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_self_add_half_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n + n / 2 * (n / 2 + 1) / 2
```

- `OMA.A225775.antisigma_grows_past_double` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_grows_past_double {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n < m) :
  OMA.S_oeis_a225775.antisigma n < OMA.S_oeis_a225775.antisigma m
```

- `OMA.A225775.equal_input_le_double` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_le_double {n m : ℕ} (hn : 1 ≤ n)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) : m ≤ 2 * n
```

- `OMA.A225775.odd_sigma_prime_pow_exponent` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_prime_pow_exponent {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2)
  (h : Odd ((ArithmeticFunction.sigma 1) (p ^ e))) : Even e
```

- `OMA.A225775.power_square_or_twice` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.power_square_or_twice (p e : ℕ) (h : p = 2 ∨ Even e) : ∃ a, p ^ e = a * a ∨ p ^ e = 2 * a * a
```

- `OMA.A225775.odd_sigma_square_or_twice` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_square_or_twice (n : ℕ) (h : Odd ((ArithmeticFunction.sigma 1) n)) :
  ∃ a, n = a * a ∨ n = 2 * a * a
```

- `OMA.A225775.gap_two_forces_square` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_forces_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (∃ a, n = a * a ∨ n = 2 * a * a) ∨ ∃ a, n + 2 = a * a ∨ n + 2 = 2 * a * a
```

- `OMA.A225775.input_le_antisigma_add_one` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.input_le_antisigma_add_one {n : ℕ} (hn : 3 ≤ n) : n ≤ OMA.S_oeis_a225775.antisigma n + 1
```

- `OMA.A225775.fiber_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.fiber_bound {n k : ℕ} (h : OMA.S_oeis_a225775.antisigma n = k) : n ≤ k + 2
```

- `OMA.A225775.antisigma_eq_zero_iff` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_eq_zero_iff (n : ℕ) : OMA.S_oeis_a225775.antisigma n = 0 ↔ n ≤ 2
```

- `OMA.A225775.dyadic_reciprocal_sum_bound` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.dyadic_reciprocal_sum_bound (n L : ℕ) : ∑ d ∈ Finset.Ico 1 (2 ^ L), n / d ≤ L * n
```

- `OMA.A225775.sigma_le_dyadic_bound` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_dyadic_bound {n L : ℕ} (hn : n < 2 ^ L) : (ArithmeticFunction.sigma 1) n ≤ L * n
```

- `OMA.A225775.collision_gap_lt_two_mul` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_lt_two_mul {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d))
  (hs : (ArithmeticFunction.sigma 1) (n + d) ≤ L * (n + d)) : d < 2 * L
```

- `OMA.A225775.equal_gap_lt_dyadic` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_lt_dyadic {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) (hL : n + d < 2 ^ L) : d < 2 * L
```

- `OMA.A225775.mod_four_mul_two` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_mul_two (a b : ℕ) (h : a * b % 4 = 2) : a % 4 = 2 ∧ Odd b ∨ Odd a ∧ b % 4 = 2
```

- `OMA.A225775.sigma_prime_pow_mod_two` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_prime_pow_mod_two {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (p ^ e) % 2 = (e + 1) % 2
```

- `OMA.A225775.sigma_two_pow_odd` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_odd (e : ℕ) : Odd ((ArithmeticFunction.sigma 1) (2 ^ e))
```

- `OMA.A225775.mod_four_sigma_prime_pow` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_sigma_prime_pow {p e : ℕ} (hp : Nat.Prime p) (h : (ArithmeticFunction.sigma 1) (p ^ e) % 4 = 2) :
  ∃ a, p ^ e = p * a * a
```

- `OMA.A225775.prime_square_mul_square` · line 277 · verified · axioms `propext`

```lean
OMA.A225775.prime_square_mul_square {n m : ℕ} (hn : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a))
  (hm : ∃ a, m = a * a ∨ m = 2 * a * a) : ∃ p a, Nat.Prime p ∧ (n * m = p * a * a ∨ n * m = 2 * p * a * a)
```

- `OMA.A225775.sigma_mod_four_two_prime_square` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_mod_four_two_prime_square (n : ℕ) (h : (ArithmeticFunction.sigma 1) n % 4 = 2) :
  ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.gap_four_prime_square` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_four_prime_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 4))
  (hσ : (ArithmeticFunction.sigma 1) (n + 4) % 4 = 0) : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.equal_input_near` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_near {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L) :
  n < m + 2 * L ∧ m < n + 2 * L
```

- `OMA.A225775.disproof_of_finite_window` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.disproof_of_finite_window {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m)
  (heq : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L)
  (hcheck :
    ∀ x ∈ Finset.Ico (n - 2 * L + 1) (n + 2 * L),
      OMA.S_oeis_a225775.antisigma x ≠ OMA.S_oeis_a225775.antisigma n ∨
        OMA.S_oeis_a225775.antisigma (x + 1) ≠ OMA.S_oeis_a225775.antisigma n) :
  ¬∀ (k : ℕ),
      (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
        ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

### [`modfour.lean`](lean/modfour.lean)

**verified.**

- `mod_four_mul_two` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
mod_four_mul_two (a b : ℕ) (h : a * b % 4 = 2) : a % 4 = 2 ∧ Odd b ∨ Odd a ∧ b % 4 = 2
```

- `sigma_prime_pow_mod_two` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
sigma_prime_pow_mod_two {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) : (sigma 1) (p ^ e) % 2 = (e + 1) % 2
```

- `sigma_two_pow_odd` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
sigma_two_pow_odd (e : ℕ) : Odd ((sigma 1) (2 ^ e))
```

- `mod_four_sigma_prime_pow` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
mod_four_sigma_prime_pow {p e : ℕ} (hp : Nat.Prime p) (h : (sigma 1) (p ^ e) % 4 = 2) : ∃ a, p ^ e = p * a * a
```

### [`nonmonotonic.lean`](lean/unverified/nonmonotonic.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `sigma_prime_eval` · line 7 · unverified · axioms unavailable

```lean
lemma sigma_prime_eval {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1
```

- `sigma_1678` · line 9 · unverified · axioms unavailable

```lean
lemma sigma_1678 : sigma 1 1678 = 2520
```

- `sigma_1680` · line 13 · unverified · axioms unavailable

```lean
lemma sigma_1680 : sigma 1 1680 = 5952
```

- `sigma_332637` · line 28 · unverified · axioms unavailable

```lean
lemma sigma_332637 : sigma 1 332637 = 443520
```

- `sigma_332640` · line 33 · unverified · axioms unavailable

```lean
lemma sigma_332640 : sigma 1 332640 = 1451520
```

- `nonmonotone_gap_two` · line 53 · unverified · axioms unavailable

```lean
lemma nonmonotone_gap_two : antisigma 1680 < antisigma 1678
```

- `nonmonotone_gap_three` · line 57 · unverified · axioms unavailable

```lean
lemma nonmonotone_gap_three : antisigma 332640 < antisigma 332637
```

### [`parity.lean`](lean/parity.lean)

**verified.**

- `OMA.A225775.odd_sigma_prime_pow_exponent` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_prime_pow_exponent {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2)
  (h : Odd ((ArithmeticFunction.sigma 1) (p ^ e))) : Even e
```

- `OMA.A225775.power_square_or_twice` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.power_square_or_twice (p e : ℕ) (h : p = 2 ∨ Even e) : ∃ a, p ^ e = a * a ∨ p ^ e = 2 * a * a
```

- `OMA.A225775.odd_sigma_square_or_twice` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_square_or_twice (n : ℕ) (h : Odd ((ArithmeticFunction.sigma 1) n)) :
  ∃ a, n = a * a ∨ n = 2 * a * a
```

### [`prime_case.lean`](lean/prime_case.lean)

**verified.**

- `OMA.A225775.consecutive_implies_repeat` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.consecutive_implies_repeat (k : ℕ)
  (h : ∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) :
  ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_le_tri` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n * (n + 1) / 2
```

- `OMA.A225775.antisigma_add_sigma` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_add_sigma (n : ℕ) :
  OMA.S_oeis_a225775.antisigma n + (ArithmeticFunction.sigma 1) n = n * (n + 1) / 2
```

- `OMA.A225775.two_mul_tri` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1)
```

- `OMA.A225775.equal_iff_sigma_equation` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_iff_sigma_equation (n m : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m ↔
    n * (n + 1) + 2 * (ArithmeticFunction.sigma 1) m = m * (m + 1) + 2 * (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.equal_gap_iff` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_iff (n d : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d) ↔
    2 * (ArithmeticFunction.sigma 1) (n + d) = 2 * (ArithmeticFunction.sigma 1) n + d * (2 * n + d + 1)
```

- `OMA.A225775.sigma_ge_self` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_self (n : ℕ) : n ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.sigma_ge_succ` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_succ {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.collision_gap_bound` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  3 * (n + d) ≤ (ArithmeticFunction.sigma 1) (n + d) + 3
```

- `OMA.A225775.sigma_le_self_add_half_tri` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_self_add_half_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n + n / 2 * (n / 2 + 1) / 2
```

- `OMA.A225775.antisigma_grows_past_double` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_grows_past_double {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n < m) :
  OMA.S_oeis_a225775.antisigma n < OMA.S_oeis_a225775.antisigma m
```

- `OMA.A225775.equal_input_le_double` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_le_double {n m : ℕ} (hn : 1 ≤ n)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) : m ≤ 2 * n
```

- `OMA.A225775.odd_sigma_prime_pow_exponent` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_prime_pow_exponent {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2)
  (h : Odd ((ArithmeticFunction.sigma 1) (p ^ e))) : Even e
```

- `OMA.A225775.power_square_or_twice` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.power_square_or_twice (p e : ℕ) (h : p = 2 ∨ Even e) : ∃ a, p ^ e = a * a ∨ p ^ e = 2 * a * a
```

- `OMA.A225775.odd_sigma_square_or_twice` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_square_or_twice (n : ℕ) (h : Odd ((ArithmeticFunction.sigma 1) n)) :
  ∃ a, n = a * a ∨ n = 2 * a * a
```

- `OMA.A225775.gap_two_forces_square` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_forces_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (∃ a, n = a * a ∨ n = 2 * a * a) ∨ ∃ a, n + 2 = a * a ∨ n + 2 = 2 * a * a
```

- `OMA.A225775.input_le_antisigma_add_one` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.input_le_antisigma_add_one {n : ℕ} (hn : 3 ≤ n) : n ≤ OMA.S_oeis_a225775.antisigma n + 1
```

- `OMA.A225775.fiber_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.fiber_bound {n k : ℕ} (h : OMA.S_oeis_a225775.antisigma n = k) : n ≤ k + 2
```

- `OMA.A225775.antisigma_eq_zero_iff` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_eq_zero_iff (n : ℕ) : OMA.S_oeis_a225775.antisigma n = 0 ↔ n ≤ 2
```

- `OMA.A225775.dyadic_reciprocal_sum_bound` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.dyadic_reciprocal_sum_bound (n L : ℕ) : ∑ d ∈ Finset.Ico 1 (2 ^ L), n / d ≤ L * n
```

- `OMA.A225775.sigma_le_dyadic_bound` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_dyadic_bound {n L : ℕ} (hn : n < 2 ^ L) : (ArithmeticFunction.sigma 1) n ≤ L * n
```

- `OMA.A225775.collision_gap_lt_two_mul` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_lt_two_mul {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d))
  (hs : (ArithmeticFunction.sigma 1) (n + d) ≤ L * (n + d)) : d < 2 * L
```

- `OMA.A225775.equal_gap_lt_dyadic` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_lt_dyadic {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) (hL : n + d < 2 ^ L) : d < 2 * L
```

- `OMA.A225775.mod_four_mul_two` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_mul_two (a b : ℕ) (h : a * b % 4 = 2) : a % 4 = 2 ∧ Odd b ∨ Odd a ∧ b % 4 = 2
```

- `OMA.A225775.sigma_prime_pow_mod_two` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_prime_pow_mod_two {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (p ^ e) % 2 = (e + 1) % 2
```

- `OMA.A225775.sigma_two_pow_odd` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_odd (e : ℕ) : Odd ((ArithmeticFunction.sigma 1) (2 ^ e))
```

- `OMA.A225775.mod_four_sigma_prime_pow` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_sigma_prime_pow {p e : ℕ} (hp : Nat.Prime p) (h : (ArithmeticFunction.sigma 1) (p ^ e) % 4 = 2) :
  ∃ a, p ^ e = p * a * a
```

- `OMA.A225775.prime_square_mul_square` · line 277 · verified · axioms `propext`

```lean
OMA.A225775.prime_square_mul_square {n m : ℕ} (hn : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a))
  (hm : ∃ a, m = a * a ∨ m = 2 * a * a) : ∃ p a, Nat.Prime p ∧ (n * m = p * a * a ∨ n * m = 2 * p * a * a)
```

- `OMA.A225775.sigma_mod_four_two_prime_square` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_mod_four_two_prime_square (n : ℕ) (h : (ArithmeticFunction.sigma 1) n % 4 = 2) :
  ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.gap_four_prime_square` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_four_prime_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 4))
  (hσ : (ArithmeticFunction.sigma 1) (n + 4) % 4 = 0) : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.equal_input_near` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_near {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L) :
  n < m + 2 * L ∧ m < n + 2 * L
```

- `OMA.A225775.disproof_of_finite_window` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.disproof_of_finite_window {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m)
  (heq : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L)
  (hcheck :
    ∀ x ∈ Finset.Ico (n - 2 * L + 1) (n + 2 * L),
      OMA.S_oeis_a225775.antisigma x ≠ OMA.S_oeis_a225775.antisigma n ∨
        OMA.S_oeis_a225775.antisigma (x + 1) ≠ OMA.S_oeis_a225775.antisigma n) :
  ¬∀ (k : ℕ),
      (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
        ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_two_pow_add_one` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_add_one (e : ℕ) : (ArithmeticFunction.sigma 1) (2 ^ e) + 1 = 2 * 2 ^ e
```

- `OMA.A225775.prime_consecutive_only_five` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_consecutive_only_five {p : ℕ} (hp : Nat.Prime p)
  (h : OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 1)) : p = 5
```

### [`prime_checks.lean`](lean/unverified/prime_checks.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.coprime_self_succ`

No named theorems or lemmas found.

### [`prime_gap_cases.lean`](lean/prime_gap_cases.lean)

**verified.**

- `OMA.A225775.consecutive_implies_repeat` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.consecutive_implies_repeat (k : ℕ)
  (h : ∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) :
  ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_le_tri` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n * (n + 1) / 2
```

- `OMA.A225775.antisigma_add_sigma` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_add_sigma (n : ℕ) :
  OMA.S_oeis_a225775.antisigma n + (ArithmeticFunction.sigma 1) n = n * (n + 1) / 2
```

- `OMA.A225775.two_mul_tri` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1)
```

- `OMA.A225775.equal_iff_sigma_equation` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_iff_sigma_equation (n m : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m ↔
    n * (n + 1) + 2 * (ArithmeticFunction.sigma 1) m = m * (m + 1) + 2 * (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.equal_gap_iff` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_iff (n d : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d) ↔
    2 * (ArithmeticFunction.sigma 1) (n + d) = 2 * (ArithmeticFunction.sigma 1) n + d * (2 * n + d + 1)
```

- `OMA.A225775.sigma_ge_self` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_self (n : ℕ) : n ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.sigma_ge_succ` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_succ {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.collision_gap_bound` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  3 * (n + d) ≤ (ArithmeticFunction.sigma 1) (n + d) + 3
```

- `OMA.A225775.sigma_le_self_add_half_tri` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_self_add_half_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n + n / 2 * (n / 2 + 1) / 2
```

- `OMA.A225775.antisigma_grows_past_double` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_grows_past_double {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n < m) :
  OMA.S_oeis_a225775.antisigma n < OMA.S_oeis_a225775.antisigma m
```

- `OMA.A225775.equal_input_le_double` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_le_double {n m : ℕ} (hn : 1 ≤ n)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) : m ≤ 2 * n
```

- `OMA.A225775.odd_sigma_prime_pow_exponent` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_prime_pow_exponent {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2)
  (h : Odd ((ArithmeticFunction.sigma 1) (p ^ e))) : Even e
```

- `OMA.A225775.power_square_or_twice` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.power_square_or_twice (p e : ℕ) (h : p = 2 ∨ Even e) : ∃ a, p ^ e = a * a ∨ p ^ e = 2 * a * a
```

- `OMA.A225775.odd_sigma_square_or_twice` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_square_or_twice (n : ℕ) (h : Odd ((ArithmeticFunction.sigma 1) n)) :
  ∃ a, n = a * a ∨ n = 2 * a * a
```

- `OMA.A225775.gap_two_forces_square` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_forces_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (∃ a, n = a * a ∨ n = 2 * a * a) ∨ ∃ a, n + 2 = a * a ∨ n + 2 = 2 * a * a
```

- `OMA.A225775.input_le_antisigma_add_one` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.input_le_antisigma_add_one {n : ℕ} (hn : 3 ≤ n) : n ≤ OMA.S_oeis_a225775.antisigma n + 1
```

- `OMA.A225775.fiber_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.fiber_bound {n k : ℕ} (h : OMA.S_oeis_a225775.antisigma n = k) : n ≤ k + 2
```

- `OMA.A225775.antisigma_eq_zero_iff` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_eq_zero_iff (n : ℕ) : OMA.S_oeis_a225775.antisigma n = 0 ↔ n ≤ 2
```

- `OMA.A225775.dyadic_reciprocal_sum_bound` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.dyadic_reciprocal_sum_bound (n L : ℕ) : ∑ d ∈ Finset.Ico 1 (2 ^ L), n / d ≤ L * n
```

- `OMA.A225775.sigma_le_dyadic_bound` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_dyadic_bound {n L : ℕ} (hn : n < 2 ^ L) : (ArithmeticFunction.sigma 1) n ≤ L * n
```

- `OMA.A225775.collision_gap_lt_two_mul` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_lt_two_mul {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d))
  (hs : (ArithmeticFunction.sigma 1) (n + d) ≤ L * (n + d)) : d < 2 * L
```

- `OMA.A225775.equal_gap_lt_dyadic` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_lt_dyadic {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) (hL : n + d < 2 ^ L) : d < 2 * L
```

- `OMA.A225775.mod_four_mul_two` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_mul_two (a b : ℕ) (h : a * b % 4 = 2) : a % 4 = 2 ∧ Odd b ∨ Odd a ∧ b % 4 = 2
```

- `OMA.A225775.sigma_prime_pow_mod_two` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_prime_pow_mod_two {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (p ^ e) % 2 = (e + 1) % 2
```

- `OMA.A225775.sigma_two_pow_odd` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_odd (e : ℕ) : Odd ((ArithmeticFunction.sigma 1) (2 ^ e))
```

- `OMA.A225775.mod_four_sigma_prime_pow` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_sigma_prime_pow {p e : ℕ} (hp : Nat.Prime p) (h : (ArithmeticFunction.sigma 1) (p ^ e) % 4 = 2) :
  ∃ a, p ^ e = p * a * a
```

- `OMA.A225775.prime_square_mul_square` · line 277 · verified · axioms `propext`

```lean
OMA.A225775.prime_square_mul_square {n m : ℕ} (hn : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a))
  (hm : ∃ a, m = a * a ∨ m = 2 * a * a) : ∃ p a, Nat.Prime p ∧ (n * m = p * a * a ∨ n * m = 2 * p * a * a)
```

- `OMA.A225775.sigma_mod_four_two_prime_square` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_mod_four_two_prime_square (n : ℕ) (h : (ArithmeticFunction.sigma 1) n % 4 = 2) :
  ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.gap_four_prime_square` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_four_prime_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 4))
  (hσ : (ArithmeticFunction.sigma 1) (n + 4) % 4 = 0) : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.equal_input_near` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_near {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L) :
  n < m + 2 * L ∧ m < n + 2 * L
```

- `OMA.A225775.disproof_of_finite_window` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.disproof_of_finite_window {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m)
  (heq : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L)
  (hcheck :
    ∀ x ∈ Finset.Ico (n - 2 * L + 1) (n + 2 * L),
      OMA.S_oeis_a225775.antisigma x ≠ OMA.S_oeis_a225775.antisigma n ∨
        OMA.S_oeis_a225775.antisigma (x + 1) ≠ OMA.S_oeis_a225775.antisigma n) :
  ¬∀ (k : ℕ),
      (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
        ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_two_pow_add_one` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_add_one (e : ℕ) : (ArithmeticFunction.sigma 1) (2 ^ e) + 1 = 2 * 2 ^ e
```

- `OMA.A225775.prime_consecutive_only_five` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_consecutive_only_five {p : ℕ} (hp : Nat.Prime p)
  (h : OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 1)) : p = 5
```

- `OMA.A225775.small_collisions_fin` · line 428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions_fin (n m : Fin 103) :
  1 ≤ ↑n →
    1 ≤ ↑m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma ↑n = OMA.S_oeis_a225775.antisigma ↑m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.small_collisions` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions (n m : ℕ) (hn : n ≤ 102) (hm : m ≤ 102) :
  1 ≤ n →
    1 ≤ m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.main_small_values` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_small_values (k : ℕ) (hk : k ≤ 100) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.main_of_no_far_collisions` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_of_no_far_collisions
  (hfar : ∀ (n d : ℕ), 1 ≤ n → 2 ≤ d → OMA.S_oeis_a225775.antisigma n ≠ OMA.S_oeis_a225775.antisigma (n + d)) (k : ℕ) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_four_mul_prime` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_four_mul_prime {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (4 * p) = 7 * (p + 1)
```

- `OMA.A225775.four_prime_gap_four_iff` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.four_prime_gap_four_iff {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  OMA.S_oeis_a225775.antisigma (4 * p) = OMA.S_oeis_a225775.antisigma (4 * p + 4) ↔
    4 * (ArithmeticFunction.sigma 1) (4 * p + 4) + 24 = 23 * (4 * p + 4)
```

- `OMA.A225775.prime_gap_two_iff` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_gap_two_iff {p : ℕ} (hp : Nat.Prime p) :
  OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 2) ↔
    (ArithmeticFunction.sigma 1) (p + 2) + 2 = 3 * (p + 2)
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.A225775.consecutive_implies_repeat` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.consecutive_implies_repeat (k : ℕ)
  (h : ∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) :
  ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_le_tri` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n * (n + 1) / 2
```

- `OMA.A225775.antisigma_add_sigma` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_add_sigma (n : ℕ) :
  OMA.S_oeis_a225775.antisigma n + (ArithmeticFunction.sigma 1) n = n * (n + 1) / 2
```

- `OMA.A225775.two_mul_tri` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1)
```

- `OMA.A225775.equal_iff_sigma_equation` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_iff_sigma_equation (n m : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m ↔
    n * (n + 1) + 2 * (ArithmeticFunction.sigma 1) m = m * (m + 1) + 2 * (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.equal_gap_iff` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_iff (n d : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d) ↔
    2 * (ArithmeticFunction.sigma 1) (n + d) = 2 * (ArithmeticFunction.sigma 1) n + d * (2 * n + d + 1)
```

- `OMA.A225775.sigma_ge_self` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_self (n : ℕ) : n ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.sigma_ge_succ` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_succ {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.collision_gap_bound` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  3 * (n + d) ≤ (ArithmeticFunction.sigma 1) (n + d) + 3
```

- `OMA.A225775.sigma_le_self_add_half_tri` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_self_add_half_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n + n / 2 * (n / 2 + 1) / 2
```

- `OMA.A225775.antisigma_grows_past_double` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_grows_past_double {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n < m) :
  OMA.S_oeis_a225775.antisigma n < OMA.S_oeis_a225775.antisigma m
```

- `OMA.A225775.equal_input_le_double` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_le_double {n m : ℕ} (hn : 1 ≤ n)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) : m ≤ 2 * n
```

- `OMA.A225775.odd_sigma_prime_pow_exponent` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_prime_pow_exponent {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2)
  (h : Odd ((ArithmeticFunction.sigma 1) (p ^ e))) : Even e
```

- `OMA.A225775.power_square_or_twice` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.power_square_or_twice (p e : ℕ) (h : p = 2 ∨ Even e) : ∃ a, p ^ e = a * a ∨ p ^ e = 2 * a * a
```

- `OMA.A225775.odd_sigma_square_or_twice` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_square_or_twice (n : ℕ) (h : Odd ((ArithmeticFunction.sigma 1) n)) :
  ∃ a, n = a * a ∨ n = 2 * a * a
```

- `OMA.A225775.gap_two_forces_square` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_forces_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (∃ a, n = a * a ∨ n = 2 * a * a) ∨ ∃ a, n + 2 = a * a ∨ n + 2 = 2 * a * a
```

- `OMA.A225775.input_le_antisigma_add_one` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.input_le_antisigma_add_one {n : ℕ} (hn : 3 ≤ n) : n ≤ OMA.S_oeis_a225775.antisigma n + 1
```

- `OMA.A225775.fiber_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.fiber_bound {n k : ℕ} (h : OMA.S_oeis_a225775.antisigma n = k) : n ≤ k + 2
```

- `OMA.A225775.antisigma_eq_zero_iff` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_eq_zero_iff (n : ℕ) : OMA.S_oeis_a225775.antisigma n = 0 ↔ n ≤ 2
```

- `OMA.A225775.dyadic_reciprocal_sum_bound` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.dyadic_reciprocal_sum_bound (n L : ℕ) : ∑ d ∈ Finset.Ico 1 (2 ^ L), n / d ≤ L * n
```

- `OMA.A225775.sigma_le_dyadic_bound` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_dyadic_bound {n L : ℕ} (hn : n < 2 ^ L) : (ArithmeticFunction.sigma 1) n ≤ L * n
```

- `OMA.A225775.collision_gap_lt_two_mul` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_lt_two_mul {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d))
  (hs : (ArithmeticFunction.sigma 1) (n + d) ≤ L * (n + d)) : d < 2 * L
```

- `OMA.A225775.equal_gap_lt_dyadic` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_lt_dyadic {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) (hL : n + d < 2 ^ L) : d < 2 * L
```

- `OMA.A225775.mod_four_mul_two` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_mul_two (a b : ℕ) (h : a * b % 4 = 2) : a % 4 = 2 ∧ Odd b ∨ Odd a ∧ b % 4 = 2
```

- `OMA.A225775.sigma_prime_pow_mod_two` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_prime_pow_mod_two {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (p ^ e) % 2 = (e + 1) % 2
```

- `OMA.A225775.sigma_two_pow_odd` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_odd (e : ℕ) : Odd ((ArithmeticFunction.sigma 1) (2 ^ e))
```

- `OMA.A225775.mod_four_sigma_prime_pow` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_sigma_prime_pow {p e : ℕ} (hp : Nat.Prime p) (h : (ArithmeticFunction.sigma 1) (p ^ e) % 4 = 2) :
  ∃ a, p ^ e = p * a * a
```

- `OMA.A225775.prime_square_mul_square` · line 277 · verified · axioms `propext`

```lean
OMA.A225775.prime_square_mul_square {n m : ℕ} (hn : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a))
  (hm : ∃ a, m = a * a ∨ m = 2 * a * a) : ∃ p a, Nat.Prime p ∧ (n * m = p * a * a ∨ n * m = 2 * p * a * a)
```

- `OMA.A225775.sigma_mod_four_two_prime_square` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_mod_four_two_prime_square (n : ℕ) (h : (ArithmeticFunction.sigma 1) n % 4 = 2) :
  ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.gap_four_prime_square` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_four_prime_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 4))
  (hσ : (ArithmeticFunction.sigma 1) (n + 4) % 4 = 0) : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.equal_input_near` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_near {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L) :
  n < m + 2 * L ∧ m < n + 2 * L
```

- `OMA.A225775.disproof_of_finite_window` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.disproof_of_finite_window {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m)
  (heq : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L)
  (hcheck :
    ∀ x ∈ Finset.Ico (n - 2 * L + 1) (n + 2 * L),
      OMA.S_oeis_a225775.antisigma x ≠ OMA.S_oeis_a225775.antisigma n ∨
        OMA.S_oeis_a225775.antisigma (x + 1) ≠ OMA.S_oeis_a225775.antisigma n) :
  ¬∀ (k : ℕ),
      (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
        ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_two_pow_add_one` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_add_one (e : ℕ) : (ArithmeticFunction.sigma 1) (2 ^ e) + 1 = 2 * 2 ^ e
```

- `OMA.A225775.prime_consecutive_only_five` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_consecutive_only_five {p : ℕ} (hp : Nat.Prime p)
  (h : OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 1)) : p = 5
```

- `OMA.A225775.small_collisions_fin` · line 428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions_fin (n m : Fin 103) :
  1 ≤ ↑n →
    1 ≤ ↑m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma ↑n = OMA.S_oeis_a225775.antisigma ↑m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.small_collisions` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions (n m : ℕ) (hn : n ≤ 102) (hm : m ≤ 102) :
  1 ≤ n →
    1 ≤ m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.main_small_values` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_small_values (k : ℕ) (hk : k ≤ 100) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.main_of_no_far_collisions` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_of_no_far_collisions
  (hfar : ∀ (n d : ℕ), 1 ≤ n → 2 ≤ d → OMA.S_oeis_a225775.antisigma n ≠ OMA.S_oeis_a225775.antisigma (n + d)) (k : ℕ) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_four_mul_prime` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_four_mul_prime {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (4 * p) = 7 * (p + 1)
```

- `OMA.A225775.four_prime_gap_four_iff` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.four_prime_gap_four_iff {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  OMA.S_oeis_a225775.antisigma (4 * p) = OMA.S_oeis_a225775.antisigma (4 * p + 4) ↔
    4 * (ArithmeticFunction.sigma 1) (4 * p + 4) + 24 = 23 * (4 * p + 4)
```

- `OMA.A225775.prime_gap_two_iff` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_gap_two_iff {p : ℕ} (hp : Nat.Prime p) :
  OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 2) ↔
    (ArithmeticFunction.sigma 1) (p + 2) + 2 = 3 * (p + 2)
```

- `OMA.A225775.even_gap_power_two_divisibility` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.even_gap_power_two_divisibility {n d r : ℕ} (hd : Even d) (hnσ : 2 ^ r ∣ (ArithmeticFunction.sigma 1) n)
  (hmσ : 2 ^ r ∣ (ArithmeticFunction.sigma 1) (n + d))
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) : 2 ^ (r + 1) ∣ d
```

- `OMA.A225775.even_gap_sigma_obstruction` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.even_gap_sigma_obstruction {n d r : ℕ} (hd : Even d) (hnot : ¬2 ^ (r + 1) ∣ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  ¬2 ^ r ∣ (ArithmeticFunction.sigma 1) n ∨ ¬2 ^ r ∣ (ArithmeticFunction.sigma 1) (n + d)
```

- `OMA.A225775.collision_larger_not_abundant` · line 524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_larger_not_abundant {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hmσ : (ArithmeticFunction.sigma 1) m ≤ 2 * m) :
  n = 1 ∧ m = 2 ∨ n = 5 ∧ m = 6
```

- `OMA.A225775.sigma_prime_power_le` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_prime_power_le {p e : ℕ} (hp : Nat.Prime p) : (ArithmeticFunction.sigma 1) (p ^ e) + 1 ≤ 2 * p ^ e
```

- `OMA.A225775.prime_power_collision` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_power_collision {n p e : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) (hnm : n < p ^ e)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (p ^ e)) : n = 1 ∧ p ^ e = 2
```

- `OMA.A225775.prime_add_one_dvd_odd_sigma` · line 584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_add_one_dvd_odd_sigma (p k : ℕ) : p + 1 ∣ ∑ i ∈ Finset.range (2 * k + 2), p ^ i
```

- `OMA.A225775.odd_square_mod_eight` · line 597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_square_mod_eight {p : ℕ} (hp : Odd p) : p ^ 2 % 8 = 1
```

- `OMA.A225775.odd_power_mod_eight` · line 603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_power_mod_eight {p k : ℕ} (hp : Odd p) : p ^ (2 * k + 1) % 8 = p % 8
```

- `OMA.A225775.sigma_odd_prime_power_residue` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_odd_prime_power_residue {p e : ℕ} (hp : Nat.Prime p) (hodd : Odd (p ^ e)) :
  OMA.A225775.SigmaOddResidue (p ^ e) ((ArithmeticFunction.sigma 1) (p ^ e))
```

- `OMA.A225775.sigmaOddResidue_mod` · line 644 · verified · axioms `propext`

```lean
OMA.A225775.sigmaOddResidue_mod (n s : ℕ) :
  OMA.A225775.SigmaOddResidue n s ↔ OMA.A225775.SigmaOddResidue (n % 8) (s % 8)
```

- `OMA.A225775.sigmaOddResidue_mul_fin` · line 652 · verified · axioms none

```lean
OMA.A225775.sigmaOddResidue_mul_fin (a b s t : Fin 8) :
  OMA.A225775.SigmaOddResidue ↑a ↑s →
    OMA.A225775.SigmaOddResidue ↑b ↑t → OMA.A225775.SigmaOddResidue (↑a * ↑b) (↑s * ↑t)
```

- `OMA.A225775.sigmaOddResidue_mul` · line 658 · verified · axioms `propext`

```lean
OMA.A225775.sigmaOddResidue_mul {a b s t : ℕ} (ha : OMA.A225775.SigmaOddResidue a s)
  (hb : OMA.A225775.SigmaOddResidue b t) : OMA.A225775.SigmaOddResidue (a * b) (s * t)
```

- `OMA.A225775.sigma_odd_residue` · line 668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_odd_residue (n : ℕ) (hn : Odd n) : OMA.A225775.SigmaOddResidue n ((ArithmeticFunction.sigma 1) n)
```

- `OMA.A225775.sigma_mod_eight_of_seven` · line 677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_mod_eight_of_seven {n : ℕ} (hn : n % 8 = 7) : (ArithmeticFunction.sigma 1) n % 8 = 0
```

- `OMA.A225775.gap_two_mod_eight` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_mod_eight {n : ℕ} (hn : (n + 2) % 8 = 1)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (ArithmeticFunction.sigma 1) (n + 2) % 8 = 1
```

- `OMA.A225775.sigma_le_add_three_prime` · line 692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_add_three_prime {n : ℕ} (hn : 5 ≤ n) (hs : (ArithmeticFunction.sigma 1) n ≤ n + 3) : Nat.Prime n
```

- `OMA.A225775.low_abundance_far_collision` · line 722 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.low_abundance_far_collision {n d : ℕ} (hn : 5 ≤ n) (hd : 2 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d))
  (hs : (ArithmeticFunction.sigma 1) (n + d) ≤ 3 * (n + d)) :
  d = 2 ∧ Nat.Prime n ∧ (ArithmeticFunction.sigma 1) (n + d) + 2 = 3 * (n + d)
```

- `OMA.A225775.triperfect_no_far_collision` · line 739 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.triperfect_no_far_collision {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
  (hs : (ArithmeticFunction.sigma 1) (n + d) = 3 * (n + d)) :
  OMA.S_oeis_a225775.antisigma n ≠ OMA.S_oeis_a225775.antisigma (n + d)
```

### [`salvage_mod8.lean`](lean/salvage_mod8.lean)

**verified.**

- `OMA.A225775.consecutive_implies_repeat` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.consecutive_implies_repeat (k : ℕ)
  (h : ∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) :
  ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_le_tri` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n * (n + 1) / 2
```

- `OMA.A225775.antisigma_add_sigma` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_add_sigma (n : ℕ) :
  OMA.S_oeis_a225775.antisigma n + (ArithmeticFunction.sigma 1) n = n * (n + 1) / 2
```

- `OMA.A225775.two_mul_tri` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1)
```

- `OMA.A225775.equal_iff_sigma_equation` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_iff_sigma_equation (n m : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m ↔
    n * (n + 1) + 2 * (ArithmeticFunction.sigma 1) m = m * (m + 1) + 2 * (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.equal_gap_iff` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_iff (n d : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d) ↔
    2 * (ArithmeticFunction.sigma 1) (n + d) = 2 * (ArithmeticFunction.sigma 1) n + d * (2 * n + d + 1)
```

- `OMA.A225775.sigma_ge_self` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_self (n : ℕ) : n ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.sigma_ge_succ` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_succ {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.collision_gap_bound` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  3 * (n + d) ≤ (ArithmeticFunction.sigma 1) (n + d) + 3
```

- `OMA.A225775.sigma_le_self_add_half_tri` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_self_add_half_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n + n / 2 * (n / 2 + 1) / 2
```

- `OMA.A225775.antisigma_grows_past_double` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_grows_past_double {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n < m) :
  OMA.S_oeis_a225775.antisigma n < OMA.S_oeis_a225775.antisigma m
```

- `OMA.A225775.equal_input_le_double` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_le_double {n m : ℕ} (hn : 1 ≤ n)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) : m ≤ 2 * n
```

- `OMA.A225775.odd_sigma_prime_pow_exponent` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_prime_pow_exponent {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2)
  (h : Odd ((ArithmeticFunction.sigma 1) (p ^ e))) : Even e
```

- `OMA.A225775.power_square_or_twice` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.power_square_or_twice (p e : ℕ) (h : p = 2 ∨ Even e) : ∃ a, p ^ e = a * a ∨ p ^ e = 2 * a * a
```

- `OMA.A225775.odd_sigma_square_or_twice` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_square_or_twice (n : ℕ) (h : Odd ((ArithmeticFunction.sigma 1) n)) :
  ∃ a, n = a * a ∨ n = 2 * a * a
```

- `OMA.A225775.gap_two_forces_square` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_forces_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (∃ a, n = a * a ∨ n = 2 * a * a) ∨ ∃ a, n + 2 = a * a ∨ n + 2 = 2 * a * a
```

- `OMA.A225775.input_le_antisigma_add_one` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.input_le_antisigma_add_one {n : ℕ} (hn : 3 ≤ n) : n ≤ OMA.S_oeis_a225775.antisigma n + 1
```

- `OMA.A225775.fiber_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.fiber_bound {n k : ℕ} (h : OMA.S_oeis_a225775.antisigma n = k) : n ≤ k + 2
```

- `OMA.A225775.antisigma_eq_zero_iff` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_eq_zero_iff (n : ℕ) : OMA.S_oeis_a225775.antisigma n = 0 ↔ n ≤ 2
```

- `OMA.A225775.dyadic_reciprocal_sum_bound` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.dyadic_reciprocal_sum_bound (n L : ℕ) : ∑ d ∈ Finset.Ico 1 (2 ^ L), n / d ≤ L * n
```

- `OMA.A225775.sigma_le_dyadic_bound` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_dyadic_bound {n L : ℕ} (hn : n < 2 ^ L) : (ArithmeticFunction.sigma 1) n ≤ L * n
```

- `OMA.A225775.collision_gap_lt_two_mul` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_lt_two_mul {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d))
  (hs : (ArithmeticFunction.sigma 1) (n + d) ≤ L * (n + d)) : d < 2 * L
```

- `OMA.A225775.equal_gap_lt_dyadic` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_lt_dyadic {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) (hL : n + d < 2 ^ L) : d < 2 * L
```

- `OMA.A225775.mod_four_mul_two` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_mul_two (a b : ℕ) (h : a * b % 4 = 2) : a % 4 = 2 ∧ Odd b ∨ Odd a ∧ b % 4 = 2
```

- `OMA.A225775.sigma_prime_pow_mod_two` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_prime_pow_mod_two {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (p ^ e) % 2 = (e + 1) % 2
```

- `OMA.A225775.sigma_two_pow_odd` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_odd (e : ℕ) : Odd ((ArithmeticFunction.sigma 1) (2 ^ e))
```

- `OMA.A225775.mod_four_sigma_prime_pow` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_sigma_prime_pow {p e : ℕ} (hp : Nat.Prime p) (h : (ArithmeticFunction.sigma 1) (p ^ e) % 4 = 2) :
  ∃ a, p ^ e = p * a * a
```

- `OMA.A225775.prime_square_mul_square` · line 277 · verified · axioms `propext`

```lean
OMA.A225775.prime_square_mul_square {n m : ℕ} (hn : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a))
  (hm : ∃ a, m = a * a ∨ m = 2 * a * a) : ∃ p a, Nat.Prime p ∧ (n * m = p * a * a ∨ n * m = 2 * p * a * a)
```

- `OMA.A225775.sigma_mod_four_two_prime_square` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_mod_four_two_prime_square (n : ℕ) (h : (ArithmeticFunction.sigma 1) n % 4 = 2) :
  ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.gap_four_prime_square` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_four_prime_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 4))
  (hσ : (ArithmeticFunction.sigma 1) (n + 4) % 4 = 0) : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.equal_input_near` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_near {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L) :
  n < m + 2 * L ∧ m < n + 2 * L
```

- `OMA.A225775.disproof_of_finite_window` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.disproof_of_finite_window {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m)
  (heq : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L)
  (hcheck :
    ∀ x ∈ Finset.Ico (n - 2 * L + 1) (n + 2 * L),
      OMA.S_oeis_a225775.antisigma x ≠ OMA.S_oeis_a225775.antisigma n ∨
        OMA.S_oeis_a225775.antisigma (x + 1) ≠ OMA.S_oeis_a225775.antisigma n) :
  ¬∀ (k : ℕ),
      (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
        ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_two_pow_add_one` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_add_one (e : ℕ) : (ArithmeticFunction.sigma 1) (2 ^ e) + 1 = 2 * 2 ^ e
```

- `OMA.A225775.prime_consecutive_only_five` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_consecutive_only_five {p : ℕ} (hp : Nat.Prime p)
  (h : OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 1)) : p = 5
```

- `OMA.A225775.small_collisions_fin` · line 428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions_fin (n m : Fin 103) :
  1 ≤ ↑n →
    1 ≤ ↑m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma ↑n = OMA.S_oeis_a225775.antisigma ↑m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.small_collisions` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions (n m : ℕ) (hn : n ≤ 102) (hm : m ≤ 102) :
  1 ≤ n →
    1 ≤ m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.main_small_values` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_small_values (k : ℕ) (hk : k ≤ 100) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.main_of_no_far_collisions` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_of_no_far_collisions
  (hfar : ∀ (n d : ℕ), 1 ≤ n → 2 ≤ d → OMA.S_oeis_a225775.antisigma n ≠ OMA.S_oeis_a225775.antisigma (n + d)) (k : ℕ) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_four_mul_prime` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_four_mul_prime {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (4 * p) = 7 * (p + 1)
```

- `OMA.A225775.four_prime_gap_four_iff` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.four_prime_gap_four_iff {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  OMA.S_oeis_a225775.antisigma (4 * p) = OMA.S_oeis_a225775.antisigma (4 * p + 4) ↔
    4 * (ArithmeticFunction.sigma 1) (4 * p + 4) + 24 = 23 * (4 * p + 4)
```

- `OMA.A225775.prime_gap_two_iff` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_gap_two_iff {p : ℕ} (hp : Nat.Prime p) :
  OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 2) ↔
    (ArithmeticFunction.sigma 1) (p + 2) + 2 = 3 * (p + 2)
```

- `OMA.A225775.even_gap_power_two_divisibility` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.even_gap_power_two_divisibility {n d r : ℕ} (hd : Even d) (hnσ : 2 ^ r ∣ (ArithmeticFunction.sigma 1) n)
  (hmσ : 2 ^ r ∣ (ArithmeticFunction.sigma 1) (n + d))
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) : 2 ^ (r + 1) ∣ d
```

- `OMA.A225775.even_gap_sigma_obstruction` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.even_gap_sigma_obstruction {n d r : ℕ} (hd : Even d) (hnot : ¬2 ^ (r + 1) ∣ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  ¬2 ^ r ∣ (ArithmeticFunction.sigma 1) n ∨ ¬2 ^ r ∣ (ArithmeticFunction.sigma 1) (n + d)
```

- `OMA.A225775.collision_larger_not_abundant` · line 524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_larger_not_abundant {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hmσ : (ArithmeticFunction.sigma 1) m ≤ 2 * m) :
  n = 1 ∧ m = 2 ∨ n = 5 ∧ m = 6
```

- `OMA.A225775.sigma_prime_power_le` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_prime_power_le {p e : ℕ} (hp : Nat.Prime p) : (ArithmeticFunction.sigma 1) (p ^ e) + 1 ≤ 2 * p ^ e
```

- `OMA.A225775.prime_power_collision` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_power_collision {n p e : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) (hnm : n < p ^ e)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (p ^ e)) : n = 1 ∧ p ^ e = 2
```

- `OMA.A225775.prime_add_one_dvd_odd_sigma` · line 584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_add_one_dvd_odd_sigma (p k : ℕ) : p + 1 ∣ ∑ i ∈ Finset.range (2 * k + 2), p ^ i
```

- `OMA.A225775.odd_square_mod_eight` · line 597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_square_mod_eight {p : ℕ} (hp : Odd p) : p ^ 2 % 8 = 1
```

- `OMA.A225775.odd_power_mod_eight` · line 603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_power_mod_eight {p k : ℕ} (hp : Odd p) : p ^ (2 * k + 1) % 8 = p % 8
```

- `OMA.A225775.sigma_odd_prime_power_residue` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_odd_prime_power_residue {p e : ℕ} (hp : Nat.Prime p) (hodd : Odd (p ^ e)) :
  OMA.A225775.SigmaOddResidue (p ^ e) ((ArithmeticFunction.sigma 1) (p ^ e))
```

- `OMA.A225775.sigmaOddResidue_mod` · line 644 · verified · axioms `propext`

```lean
OMA.A225775.sigmaOddResidue_mod (n s : ℕ) :
  OMA.A225775.SigmaOddResidue n s ↔ OMA.A225775.SigmaOddResidue (n % 8) (s % 8)
```

- `OMA.A225775.sigmaOddResidue_mul_fin` · line 652 · verified · axioms none

```lean
OMA.A225775.sigmaOddResidue_mul_fin (a b s t : Fin 8) :
  OMA.A225775.SigmaOddResidue ↑a ↑s →
    OMA.A225775.SigmaOddResidue ↑b ↑t → OMA.A225775.SigmaOddResidue (↑a * ↑b) (↑s * ↑t)
```

- `OMA.A225775.sigmaOddResidue_mul` · line 658 · verified · axioms `propext`

```lean
OMA.A225775.sigmaOddResidue_mul {a b s t : ℕ} (ha : OMA.A225775.SigmaOddResidue a s)
  (hb : OMA.A225775.SigmaOddResidue b t) : OMA.A225775.SigmaOddResidue (a * b) (s * t)
```

- `OMA.A225775.sigma_odd_residue` · line 668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_odd_residue (n : ℕ) (hn : Odd n) : OMA.A225775.SigmaOddResidue n ((ArithmeticFunction.sigma 1) n)
```

- `OMA.A225775.sigma_mod_eight_of_seven` · line 677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_mod_eight_of_seven {n : ℕ} (hn : n % 8 = 7) : (ArithmeticFunction.sigma 1) n % 8 = 0
```

- `OMA.A225775.gap_two_mod_eight` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_mod_eight {n : ℕ} (hn : (n + 2) % 8 = 1)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (ArithmeticFunction.sigma 1) (n + 2) % 8 = 1
```

### [`sigma_mod8.lean`](lean/sigma_mod8.lean)

**verified.**

- `OMA.A225775.prime_add_one_dvd_odd_sigma` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_add_one_dvd_odd_sigma (p k : ℕ) : p + 1 ∣ ∑ i ∈ Finset.range (2 * k + 2), p ^ i
```

- `OMA.A225775.odd_square_mod_eight` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_square_mod_eight {p : ℕ} (hp : Odd p) : p ^ 2 % 8 = 1
```

- `OMA.A225775.odd_power_mod_eight` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_power_mod_eight {p k : ℕ} (hp : Odd p) : p ^ (2 * k + 1) % 8 = p % 8
```

- `OMA.A225775.sigma_odd_prime_power_residue` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_odd_prime_power_residue {p e : ℕ} (hp : Nat.Prime p) (hodd : Odd (p ^ e)) :
  OMA.A225775.SigmaOddResidue (p ^ e) ((ArithmeticFunction.sigma 1) (p ^ e))
```

- `OMA.A225775.sigmaOddResidue_mod` · line 69 · verified · axioms `propext`

```lean
OMA.A225775.sigmaOddResidue_mod (n s : ℕ) :
  OMA.A225775.SigmaOddResidue n s ↔ OMA.A225775.SigmaOddResidue (n % 8) (s % 8)
```

- `OMA.A225775.sigmaOddResidue_mul_fin` · line 77 · verified · axioms none

```lean
OMA.A225775.sigmaOddResidue_mul_fin (a b s t : Fin 8) :
  OMA.A225775.SigmaOddResidue ↑a ↑s →
    OMA.A225775.SigmaOddResidue ↑b ↑t → OMA.A225775.SigmaOddResidue (↑a * ↑b) (↑s * ↑t)
```

- `OMA.A225775.sigmaOddResidue_mul` · line 83 · verified · axioms `propext`

```lean
OMA.A225775.sigmaOddResidue_mul {a b s t : ℕ} (ha : OMA.A225775.SigmaOddResidue a s)
  (hb : OMA.A225775.SigmaOddResidue b t) : OMA.A225775.SigmaOddResidue (a * b) (s * t)
```

- `OMA.A225775.sigma_odd_residue` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_odd_residue (n : ℕ) (hn : Odd n) : OMA.A225775.SigmaOddResidue n ((ArithmeticFunction.sigma 1) n)
```

- `OMA.A225775.sigma_mod_eight_of_seven` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_mod_eight_of_seven {n : ℕ} (hn : n % 8 = 7) : (ArithmeticFunction.sigma 1) n % 8 = 0
```

### [`small_values.lean`](lean/small_values.lean)

**verified.**

- `OMA.A225775.consecutive_implies_repeat` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.consecutive_implies_repeat (k : ℕ)
  (h : ∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) :
  ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_le_tri` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n * (n + 1) / 2
```

- `OMA.A225775.antisigma_add_sigma` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_add_sigma (n : ℕ) :
  OMA.S_oeis_a225775.antisigma n + (ArithmeticFunction.sigma 1) n = n * (n + 1) / 2
```

- `OMA.A225775.two_mul_tri` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1)
```

- `OMA.A225775.equal_iff_sigma_equation` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_iff_sigma_equation (n m : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m ↔
    n * (n + 1) + 2 * (ArithmeticFunction.sigma 1) m = m * (m + 1) + 2 * (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.equal_gap_iff` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_iff (n d : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d) ↔
    2 * (ArithmeticFunction.sigma 1) (n + d) = 2 * (ArithmeticFunction.sigma 1) n + d * (2 * n + d + 1)
```

- `OMA.A225775.sigma_ge_self` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_self (n : ℕ) : n ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.sigma_ge_succ` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_succ {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.collision_gap_bound` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  3 * (n + d) ≤ (ArithmeticFunction.sigma 1) (n + d) + 3
```

- `OMA.A225775.sigma_le_self_add_half_tri` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_self_add_half_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n + n / 2 * (n / 2 + 1) / 2
```

- `OMA.A225775.antisigma_grows_past_double` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_grows_past_double {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n < m) :
  OMA.S_oeis_a225775.antisigma n < OMA.S_oeis_a225775.antisigma m
```

- `OMA.A225775.equal_input_le_double` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_le_double {n m : ℕ} (hn : 1 ≤ n)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) : m ≤ 2 * n
```

- `OMA.A225775.odd_sigma_prime_pow_exponent` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_prime_pow_exponent {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2)
  (h : Odd ((ArithmeticFunction.sigma 1) (p ^ e))) : Even e
```

- `OMA.A225775.power_square_or_twice` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.power_square_or_twice (p e : ℕ) (h : p = 2 ∨ Even e) : ∃ a, p ^ e = a * a ∨ p ^ e = 2 * a * a
```

- `OMA.A225775.odd_sigma_square_or_twice` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_square_or_twice (n : ℕ) (h : Odd ((ArithmeticFunction.sigma 1) n)) :
  ∃ a, n = a * a ∨ n = 2 * a * a
```

- `OMA.A225775.gap_two_forces_square` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_forces_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (∃ a, n = a * a ∨ n = 2 * a * a) ∨ ∃ a, n + 2 = a * a ∨ n + 2 = 2 * a * a
```

- `OMA.A225775.input_le_antisigma_add_one` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.input_le_antisigma_add_one {n : ℕ} (hn : 3 ≤ n) : n ≤ OMA.S_oeis_a225775.antisigma n + 1
```

- `OMA.A225775.fiber_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.fiber_bound {n k : ℕ} (h : OMA.S_oeis_a225775.antisigma n = k) : n ≤ k + 2
```

- `OMA.A225775.antisigma_eq_zero_iff` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_eq_zero_iff (n : ℕ) : OMA.S_oeis_a225775.antisigma n = 0 ↔ n ≤ 2
```

- `OMA.A225775.small_collisions_fin` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions_fin (n m : Fin 103) :
  1 ≤ ↑n →
    1 ≤ ↑m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma ↑n = OMA.S_oeis_a225775.antisigma ↑m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.small_collisions` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions (n m : ℕ) (hn : n ≤ 102) (hm : m ≤ 102) :
  1 ≤ n →
    1 ≤ m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.main_small_values` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_small_values (k : ℕ) (hk : k ≤ 100) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

### [`triperfect.lean`](lean/triperfect.lean)

**verified.**

- `OMA.A225775.consecutive_implies_repeat` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.consecutive_implies_repeat (k : ℕ)
  (h : ∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) :
  ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_le_tri` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n * (n + 1) / 2
```

- `OMA.A225775.antisigma_add_sigma` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_add_sigma (n : ℕ) :
  OMA.S_oeis_a225775.antisigma n + (ArithmeticFunction.sigma 1) n = n * (n + 1) / 2
```

- `OMA.A225775.two_mul_tri` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1)
```

- `OMA.A225775.equal_iff_sigma_equation` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_iff_sigma_equation (n m : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m ↔
    n * (n + 1) + 2 * (ArithmeticFunction.sigma 1) m = m * (m + 1) + 2 * (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.equal_gap_iff` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_iff (n d : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d) ↔
    2 * (ArithmeticFunction.sigma 1) (n + d) = 2 * (ArithmeticFunction.sigma 1) n + d * (2 * n + d + 1)
```

- `OMA.A225775.sigma_ge_self` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_self (n : ℕ) : n ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.sigma_ge_succ` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_succ {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.collision_gap_bound` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  3 * (n + d) ≤ (ArithmeticFunction.sigma 1) (n + d) + 3
```

- `OMA.A225775.sigma_le_self_add_half_tri` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_self_add_half_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n + n / 2 * (n / 2 + 1) / 2
```

- `OMA.A225775.antisigma_grows_past_double` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_grows_past_double {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n < m) :
  OMA.S_oeis_a225775.antisigma n < OMA.S_oeis_a225775.antisigma m
```

- `OMA.A225775.equal_input_le_double` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_le_double {n m : ℕ} (hn : 1 ≤ n)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) : m ≤ 2 * n
```

- `OMA.A225775.odd_sigma_prime_pow_exponent` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_prime_pow_exponent {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2)
  (h : Odd ((ArithmeticFunction.sigma 1) (p ^ e))) : Even e
```

- `OMA.A225775.power_square_or_twice` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.power_square_or_twice (p e : ℕ) (h : p = 2 ∨ Even e) : ∃ a, p ^ e = a * a ∨ p ^ e = 2 * a * a
```

- `OMA.A225775.odd_sigma_square_or_twice` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_square_or_twice (n : ℕ) (h : Odd ((ArithmeticFunction.sigma 1) n)) :
  ∃ a, n = a * a ∨ n = 2 * a * a
```

- `OMA.A225775.gap_two_forces_square` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_forces_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (∃ a, n = a * a ∨ n = 2 * a * a) ∨ ∃ a, n + 2 = a * a ∨ n + 2 = 2 * a * a
```

- `OMA.A225775.input_le_antisigma_add_one` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.input_le_antisigma_add_one {n : ℕ} (hn : 3 ≤ n) : n ≤ OMA.S_oeis_a225775.antisigma n + 1
```

- `OMA.A225775.fiber_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.fiber_bound {n k : ℕ} (h : OMA.S_oeis_a225775.antisigma n = k) : n ≤ k + 2
```

- `OMA.A225775.antisigma_eq_zero_iff` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_eq_zero_iff (n : ℕ) : OMA.S_oeis_a225775.antisigma n = 0 ↔ n ≤ 2
```

- `OMA.A225775.dyadic_reciprocal_sum_bound` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.dyadic_reciprocal_sum_bound (n L : ℕ) : ∑ d ∈ Finset.Ico 1 (2 ^ L), n / d ≤ L * n
```

- `OMA.A225775.sigma_le_dyadic_bound` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_dyadic_bound {n L : ℕ} (hn : n < 2 ^ L) : (ArithmeticFunction.sigma 1) n ≤ L * n
```

- `OMA.A225775.collision_gap_lt_two_mul` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_lt_two_mul {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d))
  (hs : (ArithmeticFunction.sigma 1) (n + d) ≤ L * (n + d)) : d < 2 * L
```

- `OMA.A225775.equal_gap_lt_dyadic` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_lt_dyadic {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) (hL : n + d < 2 ^ L) : d < 2 * L
```

- `OMA.A225775.mod_four_mul_two` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_mul_two (a b : ℕ) (h : a * b % 4 = 2) : a % 4 = 2 ∧ Odd b ∨ Odd a ∧ b % 4 = 2
```

- `OMA.A225775.sigma_prime_pow_mod_two` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_prime_pow_mod_two {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (p ^ e) % 2 = (e + 1) % 2
```

- `OMA.A225775.sigma_two_pow_odd` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_odd (e : ℕ) : Odd ((ArithmeticFunction.sigma 1) (2 ^ e))
```

- `OMA.A225775.mod_four_sigma_prime_pow` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_sigma_prime_pow {p e : ℕ} (hp : Nat.Prime p) (h : (ArithmeticFunction.sigma 1) (p ^ e) % 4 = 2) :
  ∃ a, p ^ e = p * a * a
```

- `OMA.A225775.prime_square_mul_square` · line 277 · verified · axioms `propext`

```lean
OMA.A225775.prime_square_mul_square {n m : ℕ} (hn : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a))
  (hm : ∃ a, m = a * a ∨ m = 2 * a * a) : ∃ p a, Nat.Prime p ∧ (n * m = p * a * a ∨ n * m = 2 * p * a * a)
```

- `OMA.A225775.sigma_mod_four_two_prime_square` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_mod_four_two_prime_square (n : ℕ) (h : (ArithmeticFunction.sigma 1) n % 4 = 2) :
  ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.gap_four_prime_square` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_four_prime_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 4))
  (hσ : (ArithmeticFunction.sigma 1) (n + 4) % 4 = 0) : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.equal_input_near` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_near {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L) :
  n < m + 2 * L ∧ m < n + 2 * L
```

- `OMA.A225775.disproof_of_finite_window` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.disproof_of_finite_window {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m)
  (heq : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L)
  (hcheck :
    ∀ x ∈ Finset.Ico (n - 2 * L + 1) (n + 2 * L),
      OMA.S_oeis_a225775.antisigma x ≠ OMA.S_oeis_a225775.antisigma n ∨
        OMA.S_oeis_a225775.antisigma (x + 1) ≠ OMA.S_oeis_a225775.antisigma n) :
  ¬∀ (k : ℕ),
      (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
        ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_two_pow_add_one` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_add_one (e : ℕ) : (ArithmeticFunction.sigma 1) (2 ^ e) + 1 = 2 * 2 ^ e
```

- `OMA.A225775.prime_consecutive_only_five` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_consecutive_only_five {p : ℕ} (hp : Nat.Prime p)
  (h : OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 1)) : p = 5
```

- `OMA.A225775.small_collisions_fin` · line 428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions_fin (n m : Fin 103) :
  1 ≤ ↑n →
    1 ≤ ↑m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma ↑n = OMA.S_oeis_a225775.antisigma ↑m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.small_collisions` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions (n m : ℕ) (hn : n ≤ 102) (hm : m ≤ 102) :
  1 ≤ n →
    1 ≤ m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.main_small_values` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_small_values (k : ℕ) (hk : k ≤ 100) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.main_of_no_far_collisions` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_of_no_far_collisions
  (hfar : ∀ (n d : ℕ), 1 ≤ n → 2 ≤ d → OMA.S_oeis_a225775.antisigma n ≠ OMA.S_oeis_a225775.antisigma (n + d)) (k : ℕ) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_four_mul_prime` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_four_mul_prime {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (4 * p) = 7 * (p + 1)
```

- `OMA.A225775.four_prime_gap_four_iff` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.four_prime_gap_four_iff {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  OMA.S_oeis_a225775.antisigma (4 * p) = OMA.S_oeis_a225775.antisigma (4 * p + 4) ↔
    4 * (ArithmeticFunction.sigma 1) (4 * p + 4) + 24 = 23 * (4 * p + 4)
```

- `OMA.A225775.prime_gap_two_iff` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_gap_two_iff {p : ℕ} (hp : Nat.Prime p) :
  OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 2) ↔
    (ArithmeticFunction.sigma 1) (p + 2) + 2 = 3 * (p + 2)
```

- `OMA.A225775.even_gap_power_two_divisibility` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.even_gap_power_two_divisibility {n d r : ℕ} (hd : Even d) (hnσ : 2 ^ r ∣ (ArithmeticFunction.sigma 1) n)
  (hmσ : 2 ^ r ∣ (ArithmeticFunction.sigma 1) (n + d))
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) : 2 ^ (r + 1) ∣ d
```

- `OMA.A225775.even_gap_sigma_obstruction` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.even_gap_sigma_obstruction {n d r : ℕ} (hd : Even d) (hnot : ¬2 ^ (r + 1) ∣ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  ¬2 ^ r ∣ (ArithmeticFunction.sigma 1) n ∨ ¬2 ^ r ∣ (ArithmeticFunction.sigma 1) (n + d)
```

- `OMA.A225775.collision_larger_not_abundant` · line 524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_larger_not_abundant {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hmσ : (ArithmeticFunction.sigma 1) m ≤ 2 * m) :
  n = 1 ∧ m = 2 ∨ n = 5 ∧ m = 6
```

- `OMA.A225775.sigma_prime_power_le` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_prime_power_le {p e : ℕ} (hp : Nat.Prime p) : (ArithmeticFunction.sigma 1) (p ^ e) + 1 ≤ 2 * p ^ e
```

- `OMA.A225775.prime_power_collision` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_power_collision {n p e : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) (hnm : n < p ^ e)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (p ^ e)) : n = 1 ∧ p ^ e = 2
```

- `OMA.A225775.prime_add_one_dvd_odd_sigma` · line 584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_add_one_dvd_odd_sigma (p k : ℕ) : p + 1 ∣ ∑ i ∈ Finset.range (2 * k + 2), p ^ i
```

- `OMA.A225775.odd_square_mod_eight` · line 597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_square_mod_eight {p : ℕ} (hp : Odd p) : p ^ 2 % 8 = 1
```

- `OMA.A225775.odd_power_mod_eight` · line 603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_power_mod_eight {p k : ℕ} (hp : Odd p) : p ^ (2 * k + 1) % 8 = p % 8
```

- `OMA.A225775.sigma_odd_prime_power_residue` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_odd_prime_power_residue {p e : ℕ} (hp : Nat.Prime p) (hodd : Odd (p ^ e)) :
  OMA.A225775.SigmaOddResidue (p ^ e) ((ArithmeticFunction.sigma 1) (p ^ e))
```

- `OMA.A225775.sigmaOddResidue_mod` · line 644 · verified · axioms `propext`

```lean
OMA.A225775.sigmaOddResidue_mod (n s : ℕ) :
  OMA.A225775.SigmaOddResidue n s ↔ OMA.A225775.SigmaOddResidue (n % 8) (s % 8)
```

- `OMA.A225775.sigmaOddResidue_mul_fin` · line 652 · verified · axioms none

```lean
OMA.A225775.sigmaOddResidue_mul_fin (a b s t : Fin 8) :
  OMA.A225775.SigmaOddResidue ↑a ↑s →
    OMA.A225775.SigmaOddResidue ↑b ↑t → OMA.A225775.SigmaOddResidue (↑a * ↑b) (↑s * ↑t)
```

- `OMA.A225775.sigmaOddResidue_mul` · line 658 · verified · axioms `propext`

```lean
OMA.A225775.sigmaOddResidue_mul {a b s t : ℕ} (ha : OMA.A225775.SigmaOddResidue a s)
  (hb : OMA.A225775.SigmaOddResidue b t) : OMA.A225775.SigmaOddResidue (a * b) (s * t)
```

- `OMA.A225775.sigma_odd_residue` · line 668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_odd_residue (n : ℕ) (hn : Odd n) : OMA.A225775.SigmaOddResidue n ((ArithmeticFunction.sigma 1) n)
```

- `OMA.A225775.sigma_mod_eight_of_seven` · line 677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_mod_eight_of_seven {n : ℕ} (hn : n % 8 = 7) : (ArithmeticFunction.sigma 1) n % 8 = 0
```

- `OMA.A225775.gap_two_mod_eight` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_mod_eight {n : ℕ} (hn : (n + 2) % 8 = 1)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (ArithmeticFunction.sigma 1) (n + 2) % 8 = 1
```

- `OMA.A225775.sigma_le_add_three_prime` · line 692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_add_three_prime {n : ℕ} (hn : 5 ≤ n) (hs : (ArithmeticFunction.sigma 1) n ≤ n + 3) : Nat.Prime n
```

- `OMA.A225775.low_abundance_far_collision` · line 722 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.low_abundance_far_collision {n d : ℕ} (hn : 5 ≤ n) (hd : 2 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d))
  (hs : (ArithmeticFunction.sigma 1) (n + d) ≤ 3 * (n + d)) :
  d = 2 ∧ Nat.Prime n ∧ (ArithmeticFunction.sigma 1) (n + d) + 2 = 3 * (n + d)
```

- `OMA.A225775.triperfect_no_far_collision` · line 739 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.triperfect_no_far_collision {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
  (hs : (ArithmeticFunction.sigma 1) (n + d) = 3 * (n + d)) :
  OMA.S_oeis_a225775.antisigma n ≠ OMA.S_oeis_a225775.antisigma (n + d)
```

### [`valuation.lean`](lean/valuation.lean)

**verified.**

- `OMA.A225775.consecutive_implies_repeat` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.consecutive_implies_repeat (k : ℕ)
  (h : ∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) :
  ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_le_tri` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n * (n + 1) / 2
```

- `OMA.A225775.antisigma_add_sigma` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_add_sigma (n : ℕ) :
  OMA.S_oeis_a225775.antisigma n + (ArithmeticFunction.sigma 1) n = n * (n + 1) / 2
```

- `OMA.A225775.two_mul_tri` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1)
```

- `OMA.A225775.equal_iff_sigma_equation` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_iff_sigma_equation (n m : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m ↔
    n * (n + 1) + 2 * (ArithmeticFunction.sigma 1) m = m * (m + 1) + 2 * (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.equal_gap_iff` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_iff (n d : ℕ) :
  OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d) ↔
    2 * (ArithmeticFunction.sigma 1) (n + d) = 2 * (ArithmeticFunction.sigma 1) n + d * (2 * n + d + 1)
```

- `OMA.A225775.sigma_ge_self` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_self (n : ℕ) : n ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.sigma_ge_succ` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_ge_succ {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ (ArithmeticFunction.sigma 1) n
```

- `OMA.A225775.collision_gap_bound` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  3 * (n + d) ≤ (ArithmeticFunction.sigma 1) (n + d) + 3
```

- `OMA.A225775.sigma_le_self_add_half_tri` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_self_add_half_tri (n : ℕ) : (ArithmeticFunction.sigma 1) n ≤ n + n / 2 * (n / 2 + 1) / 2
```

- `OMA.A225775.antisigma_grows_past_double` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_grows_past_double {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n < m) :
  OMA.S_oeis_a225775.antisigma n < OMA.S_oeis_a225775.antisigma m
```

- `OMA.A225775.equal_input_le_double` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_le_double {n m : ℕ} (hn : 1 ≤ n)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) : m ≤ 2 * n
```

- `OMA.A225775.odd_sigma_prime_pow_exponent` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_prime_pow_exponent {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2)
  (h : Odd ((ArithmeticFunction.sigma 1) (p ^ e))) : Even e
```

- `OMA.A225775.power_square_or_twice` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.power_square_or_twice (p e : ℕ) (h : p = 2 ∨ Even e) : ∃ a, p ^ e = a * a ∨ p ^ e = 2 * a * a
```

- `OMA.A225775.odd_sigma_square_or_twice` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.odd_sigma_square_or_twice (n : ℕ) (h : Odd ((ArithmeticFunction.sigma 1) n)) :
  ∃ a, n = a * a ∨ n = 2 * a * a
```

- `OMA.A225775.gap_two_forces_square` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_two_forces_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 2)) :
  (∃ a, n = a * a ∨ n = 2 * a * a) ∨ ∃ a, n + 2 = a * a ∨ n + 2 = 2 * a * a
```

- `OMA.A225775.input_le_antisigma_add_one` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.input_le_antisigma_add_one {n : ℕ} (hn : 3 ≤ n) : n ≤ OMA.S_oeis_a225775.antisigma n + 1
```

- `OMA.A225775.fiber_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.fiber_bound {n k : ℕ} (h : OMA.S_oeis_a225775.antisigma n = k) : n ≤ k + 2
```

- `OMA.A225775.antisigma_eq_zero_iff` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.antisigma_eq_zero_iff (n : ℕ) : OMA.S_oeis_a225775.antisigma n = 0 ↔ n ≤ 2
```

- `OMA.A225775.dyadic_reciprocal_sum_bound` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.dyadic_reciprocal_sum_bound (n L : ℕ) : ∑ d ∈ Finset.Ico 1 (2 ^ L), n / d ≤ L * n
```

- `OMA.A225775.sigma_le_dyadic_bound` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_le_dyadic_bound {n L : ℕ} (hn : n < 2 ^ L) : (ArithmeticFunction.sigma 1) n ≤ L * n
```

- `OMA.A225775.collision_gap_lt_two_mul` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.collision_gap_lt_two_mul {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d))
  (hs : (ArithmeticFunction.sigma 1) (n + d) ≤ L * (n + d)) : d < 2 * L
```

- `OMA.A225775.equal_gap_lt_dyadic` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_gap_lt_dyadic {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) (hL : n + d < 2 ^ L) : d < 2 * L
```

- `OMA.A225775.mod_four_mul_two` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_mul_two (a b : ℕ) (h : a * b % 4 = 2) : a % 4 = 2 ∧ Odd b ∨ Odd a ∧ b % 4 = 2
```

- `OMA.A225775.sigma_prime_pow_mod_two` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_prime_pow_mod_two {p e : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (p ^ e) % 2 = (e + 1) % 2
```

- `OMA.A225775.sigma_two_pow_odd` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_odd (e : ℕ) : Odd ((ArithmeticFunction.sigma 1) (2 ^ e))
```

- `OMA.A225775.mod_four_sigma_prime_pow` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.mod_four_sigma_prime_pow {p e : ℕ} (hp : Nat.Prime p) (h : (ArithmeticFunction.sigma 1) (p ^ e) % 4 = 2) :
  ∃ a, p ^ e = p * a * a
```

- `OMA.A225775.prime_square_mul_square` · line 277 · verified · axioms `propext`

```lean
OMA.A225775.prime_square_mul_square {n m : ℕ} (hn : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a))
  (hm : ∃ a, m = a * a ∨ m = 2 * a * a) : ∃ p a, Nat.Prime p ∧ (n * m = p * a * a ∨ n * m = 2 * p * a * a)
```

- `OMA.A225775.sigma_mod_four_two_prime_square` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_mod_four_two_prime_square (n : ℕ) (h : (ArithmeticFunction.sigma 1) n % 4 = 2) :
  ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.gap_four_prime_square` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.gap_four_prime_square {n : ℕ} (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + 4))
  (hσ : (ArithmeticFunction.sigma 1) (n + 4) % 4 = 0) : ∃ p a, Nat.Prime p ∧ (n = p * a * a ∨ n = 2 * p * a * a)
```

- `OMA.A225775.equal_input_near` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.equal_input_near {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L) :
  n < m + 2 * L ∧ m < n + 2 * L
```

- `OMA.A225775.disproof_of_finite_window` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.disproof_of_finite_window {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m)
  (heq : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m) (hL : 2 * n < 2 ^ L)
  (hcheck :
    ∀ x ∈ Finset.Ico (n - 2 * L + 1) (n + 2 * L),
      OMA.S_oeis_a225775.antisigma x ≠ OMA.S_oeis_a225775.antisigma n ∨
        OMA.S_oeis_a225775.antisigma (x + 1) ≠ OMA.S_oeis_a225775.antisigma n) :
  ¬∀ (k : ℕ),
      (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
        ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_two_pow_add_one` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_two_pow_add_one (e : ℕ) : (ArithmeticFunction.sigma 1) (2 ^ e) + 1 = 2 * 2 ^ e
```

- `OMA.A225775.prime_consecutive_only_five` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_consecutive_only_five {p : ℕ} (hp : Nat.Prime p)
  (h : OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 1)) : p = 5
```

- `OMA.A225775.small_collisions_fin` · line 428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions_fin (n m : Fin 103) :
  1 ≤ ↑n →
    1 ≤ ↑m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma ↑n = OMA.S_oeis_a225775.antisigma ↑m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.small_collisions` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.small_collisions (n m : ℕ) (hn : n ≤ 102) (hm : m ≤ 102) :
  1 ≤ n →
    1 ≤ m →
      n ≠ m →
        OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma m →
          n = 1 ∧ m = 2 ∨ n = 2 ∧ m = 1 ∨ n = 5 ∧ m = 6 ∨ n = 6 ∧ m = 5
```

- `OMA.A225775.main_small_values` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_small_values (k : ℕ) (hk : k ≤ 100) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.main_of_no_far_collisions` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.main_of_no_far_collisions
  (hfar : ∀ (n d : ℕ), 1 ≤ n → 2 ≤ d → OMA.S_oeis_a225775.antisigma n ≠ OMA.S_oeis_a225775.antisigma (n + d)) (k : ℕ) :
  (∃ x, 1 ≤ x ∧ OMA.S_oeis_a225775.antisigma x = k ∧ OMA.S_oeis_a225775.antisigma (x + 1) = k) ↔
    ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ OMA.S_oeis_a225775.antisigma n = k ∧ OMA.S_oeis_a225775.antisigma m = k
```

- `OMA.A225775.sigma_four_mul_prime` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.sigma_four_mul_prime {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  (ArithmeticFunction.sigma 1) (4 * p) = 7 * (p + 1)
```

- `OMA.A225775.four_prime_gap_four_iff` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.four_prime_gap_four_iff {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
  OMA.S_oeis_a225775.antisigma (4 * p) = OMA.S_oeis_a225775.antisigma (4 * p + 4) ↔
    4 * (ArithmeticFunction.sigma 1) (4 * p + 4) + 24 = 23 * (4 * p + 4)
```

- `OMA.A225775.prime_gap_two_iff` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.prime_gap_two_iff {p : ℕ} (hp : Nat.Prime p) :
  OMA.S_oeis_a225775.antisigma p = OMA.S_oeis_a225775.antisigma (p + 2) ↔
    (ArithmeticFunction.sigma 1) (p + 2) + 2 = 3 * (p + 2)
```

- `OMA.A225775.even_gap_power_two_divisibility` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.even_gap_power_two_divisibility {n d r : ℕ} (hd : Even d) (hnσ : 2 ^ r ∣ (ArithmeticFunction.sigma 1) n)
  (hmσ : 2 ^ r ∣ (ArithmeticFunction.sigma 1) (n + d))
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) : 2 ^ (r + 1) ∣ d
```

- `OMA.A225775.even_gap_sigma_obstruction` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A225775.even_gap_sigma_obstruction {n d r : ℕ} (hd : Even d) (hnot : ¬2 ^ (r + 1) ∣ d)
  (h : OMA.S_oeis_a225775.antisigma n = OMA.S_oeis_a225775.antisigma (n + d)) :
  ¬2 ^ r ∣ (ArithmeticFunction.sigma 1) n ∨ ¬2 ^ r ∣ (ArithmeticFunction.sigma 1) (n + d)
```

## Beaten and unfiled work

- [`oeis-a225775.lean`](unfiled/oeis-a225775.lean) · unfiled · Proof attempt for A225775: Numbers k such that antisigma(x) = antisigma(x+1) = k has solution. · `type_of% @OMA.S_oeis_a225775.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
