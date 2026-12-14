# oeis-a244644

A244644: Consider the method used by Archimedes to determine the value of Pi (A000796). This sequence denotes the number of iterations of h

[Left to Solve](https://lefttosolve.com/p/oeis-a244644) · [OEIS A244644](https://oeis.org/A244644)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T13:11:43Z
- Time spent · 106 min
- Outcome · capacity → released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-09T13:13:16Z · released · 106m

**Lean files.** [`Algebraic.lean`](lean/unverified/Algebraic.lean), [`BakerApplication.lean`](lean/unverified/BakerApplication.lean), [`BakerSource.lean`](lean/unverified/BakerSource.lean), [`BinaryLog.lean`](lean/unverified/BinaryLog.lean), [`Block.lean`](lean/unverified/Block.lean), [`Convergents.lean`](lean/unverified/Convergents.lean), [`Core.lean`](lean/unverified/Core.lean), [`Cube.lean`](lean/unverified/Cube.lean), [`Digits.lean`](lean/unverified/Digits.lean), [`Dyadic.lean`](lean/unverified/Dyadic.lean), [`Estimates.lean`](lean/unverified/Estimates.lean), [`Exact.lean`](lean/unverified/Exact.lean), [`Finite8.lean`](lean/unverified/Finite8.lean), [`Finite900.lean`](lean/unverified/Finite900.lean), [`Increments.lean`](lean/unverified/Increments.lean), [`Large10000.lean`](lean/unverified/Large10000.lean), [`LocalBalance.lean`](lean/unverified/LocalBalance.lean), [`Machin.lean`](lean/unverified/Machin.lean), [`Names.lean`](lean/unverified/Names.lean), [`Perturb.lean`](lean/unverified/Perturb.lean), [`PiSource.lean`](lean/unverified/PiSource.lean), [`Prefix.lean`](lean/unverified/Prefix.lean), [`Probe.lean`](lean/unverified/Probe.lean), [`Radical.lean`](lean/unverified/Radical.lean), [`RationalBlock.lean`](lean/unverified/RationalBlock.lean), [`RationalWitness.lean`](lean/unverified/RationalWitness.lean), [`Recurrent.lean`](lean/unverified/Recurrent.lean), [`Rotation.lean`](lean/unverified/Rotation.lean), [`Smooth.lean`](lean/unverified/Smooth.lean), [`Spacing.lean`](lean/unverified/Spacing.lean), [`Tail10000.lean`](lean/unverified/Tail10000.lean), [`Unique.lean`](lean/unverified/Unique.lean), [`Salvage.lean`](lean/Salvage.lean), [`starter.lean`](lean/unverified/starter.lean)

## Lemma index

### [`Algebraic.lean`](lean/unverified/Algebraic.lean)

**unverified (not standalone, imports `Increments.lean`, `PiSource.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PiSource'

- `pi_not_algebraic` · line 7 · unverified · axioms unavailable

```lean
theorem pi_not_algebraic : Transcendental ℚ Real.pi
```

- `sqrt_mem_alg` · line 13 · unverified · axioms unavailable

```lean
private theorem sqrt_mem_alg {x : ℝ} (hx : x ∈ alg) : Real.sqrt x ∈ alg
```

- `polygon_algebraic` · line 22 · unverified · axioms unavailable

```lean
theorem polygon_algebraic (k : ℕ) : IsAlgebraic ℚ (pairSeq k).1 ∧ IsAlgebraic ℚ (pairSeq k).2
```

- `perimeter_avoids_threshold` · line 35 · unverified · axioms unavailable

```lean
theorem perimeter_avoids_threshold (n k : ℕ) : upp k - Real.pi ≠ 1/(10:ℝ)^n
```

- `polygon_approaches` · line 42 · unverified · axioms unavailable

```lean
theorem polygon_approaches {x : ℝ} (hx : Real.pi < x) : ∃ l : ℕ, upp l < x
```

- `false_iff_polygon_witness` · line 54 · unverified · axioms unavailable

```lean
theorem false_iff_polygon_witness : (¬ (type_of% @OMA.S_oeis_a244644.main)) ↔
    ∃ n k l : ℕ, (upp l)^3 * 10^n < 108*(4:ℝ)^k ∧ (upp k-upp l)*10^n > 1
```

### [`BakerApplication.lean`](lean/unverified/BakerApplication.lean)

**unverified (not standalone, imports `BakerSource.lean`, `LocalBalance.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BakerSource'

- `alpha_lt_two` · line 7 · unverified · axioms unavailable

```lean
theorem alpha_lt_two : α < 2
```

- `rotation_measure` · line 12 · unverified · axioms unavailable

```lean
theorem rotation_measure : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (d : ℕ) (m : ℤ), 0 < d → |(d:ℝ)*α-m| < 1 →
    c * (5*((d:ℝ)+1))^(-C) ≤ |(d:ℝ)*α-m|
```

- `exponential_exclusion` · line 47 · unverified · axioms unavailable

```lean
theorem exponential_exclusion : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n d : ℕ, 0 < d →
    ((a n ≠ K n ∧ a (n+d) ≠ K (n+d)) ∨ a (n+d) < a n + ⌊(d:ℝ)*α⌋₊) →
    c*10^n < (5*((d:ℝ)+1))^C
```

### [`BakerSource.lean`](lean/unverified/BakerSource.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `hasse_map_aux` · line 8 · unverified · axioms unavailable

```lean
private theorem hasse_map_aux {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    {k : ℕ} {p : R[X]} : hasseDeriv k (p.map f) = (hasseDeriv k p).map f
```

- `pow_le_two_pow_eventually` · line 15 · unverified · axioms unavailable

```lean
lemma pow_le_two_pow_eventually (d C : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ C * m ^ d ≤ 2 ^ m
```

- `sum_int_mul_log_ne_zero` · line 47 · unverified · axioms unavailable

```lean
lemma sum_int_mul_log_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {b : ℕ → ℤ} (hne : ∃ p ∈ S, b p ≠ 0) :
    ∑ p ∈ S, (b p : ℝ) * Real.log (p : ℝ) ≠ 0
```

- `siegel_lemma` · line 140 · unverified · axioms unavailable

```lean
lemma siegel_lemma {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : κ → ι → ℤ) (H : ℕ) (hH : ∀ j i, (A j i).natAbs ≤ H)
    (hcard : 0 < Fintype.card ι) (h2 : 2 * Fintype.card κ ≤ Fintype.card ι) :
    ∃ x : ι → ℤ, (∃ i, x i ≠ 0) ∧
      (∀ i, (x i).natAbs ≤ 2 * Fintype.card ι * H + 1) ∧
      (∀ j, ∑ i, A j i * x i = 0)
```

- `deltaPoly_zero` · line 248 · unverified · axioms unavailable

```lean
lemma deltaPoly_zero : deltaPoly 0 = 1
```

- `binomPoly_zero` · line 251 · unverified · axioms unavailable

```lean
lemma binomPoly_zero : binomPoly 0 = 1
```

- `natDegree_deltaPoly` · line 254 · unverified · axioms unavailable

```lean
lemma natDegree_deltaPoly (a : ℕ) : (deltaPoly a).natDegree = a
```

- `deltaPoly_ne_zero` · line 261 · unverified · axioms unavailable

```lean
lemma deltaPoly_ne_zero (a : ℕ) : deltaPoly a ≠ 0
```

- `natDegree_feldmanPoly` · line 268 · unverified · axioms unavailable

```lean
lemma natDegree_feldmanPoly {k : ℕ} (_hk : 0 < k) (l₀ : ℕ) :
    (feldmanPoly k l₀).natDegree = l₀
```

- `feldmanPoly_ne_zero` · line 276 · unverified · axioms unavailable

```lean
lemma feldmanPoly_ne_zero (k l₀ : ℕ) : feldmanPoly k l₀ ≠ 0
```

- `sum_feldmanPoly_ne_zero` · line 279 · unverified · axioms unavailable

```lean
lemma sum_feldmanPoly_ne_zero {k L₀ : ℕ} (hk : 0 < k) (c : Fin (L₀ + 1) → ℚ)
    (hne : ∃ i, c i ≠ 0) :
    ∑ i : Fin (L₀ + 1), C (c i) * feldmanPoly k i.val ≠ 0
```

- `eval_binomPoly_nat` · line 342 · unverified · axioms unavailable

```lean
lemma eval_binomPoly_nat (j n : ℕ) : (binomPoly j).eval (n : ℚ) = (n.choose j : ℚ)
```

- `eval_deltaPoly_nat` · line 358 · unverified · axioms unavailable

```lean
lemma eval_deltaPoly_nat (a n : ℕ) : (deltaPoly a).eval (n : ℚ) = ((n + a).choose a : ℚ)
```

- `taylor_deltaPoly_eq` · line 377 · unverified · axioms unavailable

```lean
lemma taylor_deltaPoly_eq (a s : ℕ) :
    Polynomial.taylor (s : ℚ) (deltaPoly a) =
      ∑ j ∈ Finset.range (a + 1), C (((s + a).choose (a - j) : ℕ) : ℚ) * binomPoly j
```

- `dvd_lcmUpto` · line 405 · unverified · axioms unavailable

```lean
lemma dvd_lcmUpto {r k : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) : r ∣ Nat.lcmUpto k
```

- `lcmUpto_pow_mul_coeff_binomPoly_int` · line 409 · unverified · axioms unavailable

```lean
lemma lcmUpto_pow_mul_coeff_binomPoly_int {k j m : ℕ} (hjk : j ≤ k) :
    ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (binomPoly j).coeff m
```

- `lcmUpto_pow_mul_hasseDeriv_deltaPoly_int` · line 488 · unverified · axioms unavailable

```lean
lemma lcmUpto_pow_mul_hasseDeriv_deltaPoly_int {k a m s : ℕ} (hak : a ≤ k) :
    ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (Polynomial.hasseDeriv m (deltaPoly a)).eval (s : ℚ)
```

- `lcmUpto_pow_mul_hasseDeriv_mul_int` · line 506 · unverified · axioms unavailable

```lean
lemma lcmUpto_pow_mul_hasseDeriv_mul_int {k s : ℕ} {P Q : Polynomial ℚ}
    (hP : ∀ m, ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (Polynomial.hasseDeriv m P).eval (s : ℚ))
    (hQ : ∀ m, ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (Polynomial.hasseDeriv m Q).eval (s : ℚ))
    (m : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (Polynomial.hasseDeriv m (P * Q)).eval (s : ℚ)
```

- `lcmUpto_pow_mul_hasseDeriv_pow_int` · line 530 · unverified · axioms unavailable

```lean
lemma lcmUpto_pow_mul_hasseDeriv_pow_int {k s : ℕ} {P : Polynomial ℚ}
    (hP : ∀ m, ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (Polynomial.hasseDeriv m P).eval (s : ℚ))
    (q m : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (Polynomial.hasseDeriv m (P ^ q)).eval (s : ℚ)
```

- `lcmUpto_pow_mul_hasseDeriv_feldmanPoly_int` · line 551 · unverified · axioms unavailable

```lean
lemma lcmUpto_pow_mul_hasseDeriv_feldmanPoly_int {k : ℕ} (hk : 0 < k) (l₀ m s : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) *
      (Polynomial.hasseDeriv m (feldmanPoly k l₀)).eval (s : ℚ)
```

- `log_lcmUpto_le` · line 560 · unverified · axioms unavailable

```lean
lemma log_lcmUpto_le (k : ℕ) : Real.log (Nat.lcmUpto k : ℝ) ≤ 6 * (k : ℝ)
```

- `lcmUpto_le_exp` · line 572 · unverified · axioms unavailable

```lean
lemma lcmUpto_le_exp (k : ℕ) : (Nat.lcmUpto k : ℝ) ≤ Real.exp (6 * (k : ℝ))
```

- `normSum_nonneg` · line 582 · unverified · axioms unavailable

```lean
lemma normSum_nonneg (P : Polynomial ℂ) : 0 ≤ normSum P
```

- `normSum_eq_sum_of_natDegree_le` · line 585 · unverified · axioms unavailable

```lean
lemma normSum_eq_sum_of_natDegree_le {P : Polynomial ℂ} {N : ℕ} (hN : P.natDegree ≤ N) :
    normSum P = ∑ m ∈ Finset.range (N + 1), ‖P.coeff m‖
```

- `norm_coeff_le_normSum` · line 593 · unverified · axioms unavailable

```lean
lemma norm_coeff_le_normSum (P : Polynomial ℂ) (m : ℕ) : ‖P.coeff m‖ ≤ normSum P
```

- `normSum_smul` · line 600 · unverified · axioms unavailable

```lean
lemma normSum_smul (c : ℂ) (P : Polynomial ℂ) : normSum (c • P) = ‖c‖ * normSum P
```

- `normSum_X_add_C` · line 610 · unverified · axioms unavailable

```lean
lemma normSum_X_add_C (a : ℂ) : normSum (X + C a) ≤ 1 + ‖a‖
```

- `normSum_mul_le` · line 618 · unverified · axioms unavailable

```lean
lemma normSum_mul_le (P Q : Polynomial ℂ) : normSum (P * Q) ≤ normSum P * normSum Q
```

- `normSum_one` · line 673 · unverified · axioms unavailable

```lean
lemma normSum_one : normSum 1 = 1
```

- `normSum_prod_le` · line 676 · unverified · axioms unavailable

```lean
lemma normSum_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    normSum (∏ i ∈ s, f i) ≤ ∏ i ∈ s, normSum (f i)
```

- `normSum_pow_le` · line 686 · unverified · axioms unavailable

```lean
lemma normSum_pow_le (P : Polynomial ℂ) (q : ℕ) : normSum (P ^ q) ≤ (normSum P) ^ q
```

- `pow_div_factorial_mono` · line 693 · unverified · axioms unavailable

```lean
lemma pow_div_factorial_mono {X : ℝ} (hX : 0 ≤ X) {a k : ℕ} (hak : a ≤ k) :
    (X + (a : ℝ)) ^ a / (a.factorial : ℝ) ≤ (X + (k : ℝ)) ^ k / (k.factorial : ℝ)
```

- `pow_div_factorial_le_exp_pow` · line 716 · unverified · axioms unavailable

```lean
lemma pow_div_factorial_le_exp_pow {X : ℝ} (hX : 0 ≤ X) {k : ℕ} (hk : 0 < k) :
    (X + (k : ℝ)) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * (X + (k : ℝ)) / (k : ℝ)) ^ k
```

- `normSum_taylor_deltaPoly_le` · line 736 · unverified · axioms unavailable

```lean
lemma normSum_taylor_deltaPoly_le {a k : ℕ} (hk : 0 < k) (hak : a ≤ k) (z : ℂ) {R : ℝ}
    (hR : ‖z‖ ≤ R) :
    normSum (Polynomial.taylor z ((deltaPoly a).map (algebraMap ℚ ℂ))) ≤
      (Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ k
```

- `norm_eval_hasseDeriv_feldmanPoly_le` · line 786 · unverified · axioms unavailable

```lean
lemma norm_eval_hasseDeriv_feldmanPoly_le {k L₀ l₀ m : ℕ} (hk : 0 < k) (hl : l₀ ≤ L₀)
    (z : ℂ) {R : ℝ} (hR : ‖z‖ ≤ R) :
    ‖((Polynomial.hasseDeriv m (feldmanPoly k l₀)).map (algebraMap ℚ ℂ)).eval z‖ ≤
      (Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)
```

- `normSumHalf_nonneg` · line 829 · unverified · axioms unavailable

```lean
lemma normSumHalf_nonneg (P : Polynomial ℂ) : 0 ≤ normSumHalf P
```

- `normSumHalf_eq_sum_of_natDegree_le` · line 832 · unverified · axioms unavailable

```lean
lemma normSumHalf_eq_sum_of_natDegree_le {P : Polynomial ℂ} {N : ℕ} (hN : P.natDegree ≤ N) :
    normSumHalf P = ∑ m ∈ Finset.range (N + 1), ‖P.coeff m‖ * ((1 / 2 : ℝ) ^ m)
```

- `norm_coeff_le_two_pow_mul_normSumHalf` · line 840 · unverified · axioms unavailable

```lean
lemma norm_coeff_le_two_pow_mul_normSumHalf (P : Polynomial ℂ) (m : ℕ) :
    ‖P.coeff m‖ ≤ (2 : ℝ) ^ m * normSumHalf P
```

- `normSumHalf_one` · line 854 · unverified · axioms unavailable

```lean
lemma normSumHalf_one : normSumHalf 1 = 1
```

- `normSumHalf_mul_le` · line 857 · unverified · axioms unavailable

```lean
lemma normSumHalf_mul_le (P Q : Polynomial ℂ) :
    normSumHalf (P * Q) ≤ normSumHalf P * normSumHalf Q
```

- `normSumHalf_prod_le` · line 921 · unverified · axioms unavailable

```lean
lemma normSumHalf_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    normSumHalf (∏ i ∈ s, f i) ≤ ∏ i ∈ s, normSumHalf (f i)
```

- `normSumHalf_pow_le` · line 931 · unverified · axioms unavailable

```lean
lemma normSumHalf_pow_le (P : Polynomial ℂ) (q : ℕ) :
    normSumHalf (P ^ q) ≤ (normSumHalf P) ^ q
```

- `coeff_truncPoly` · line 942 · unverified · axioms unavailable

```lean
lemma coeff_truncPoly (S : ℕ) (P : Polynomial ℂ) (m : ℕ) :
    (truncPoly S P).coeff m = if m < S then P.coeff m else 0
```

- `natDegree_truncPoly_le` · line 958 · unverified · axioms unavailable

```lean
lemma natDegree_truncPoly_le (S : ℕ) (P : Polynomial ℂ) :
    (truncPoly S P).natDegree ≤ S
```

- `normSumHalf_truncPoly_le` · line 964 · unverified · axioms unavailable

```lean
lemma normSumHalf_truncPoly_le (S : ℕ) (P : Polynomial ℂ) :
    normSumHalf (truncPoly S P) ≤ normSumHalf P
```

- `coeff_mul_eq_of_coeff_eq_lt` · line 977 · unverified · axioms unavailable

```lean
lemma coeff_mul_eq_of_coeff_eq_lt {S : ℕ} {A B B' : Polynomial ℂ}
    (hB : ∀ m < S, B.coeff m = B'.coeff m) {m : ℕ} (hm : m < S) :
    (A * B).coeff m = (A * B').coeff m
```

- `coeff_mul_eq_of_coeff_eq_lt_left` · line 986 · unverified · axioms unavailable

```lean
lemma coeff_mul_eq_of_coeff_eq_lt_left {S : ℕ} {A A' B : Polynomial ℂ}
    (hA : ∀ m < S, A.coeff m = A'.coeff m) {m : ℕ} (hm : m < S) :
    (A * B).coeff m = (A' * B).coeff m
```

- `coeff_pow_eq_one_of_coeff_eq_one` · line 992 · unverified · axioms unavailable

```lean
lemma coeff_pow_eq_one_of_coeff_eq_one {S : ℕ} {P : Polynomial ℂ}
    (hP : ∀ m < S, P.coeff m = (1 : Polynomial ℂ).coeff m) (q : ℕ) :
    ∀ m < S, (P ^ q).coeff m = (1 : Polynomial ℂ).coeff m
```

- `coeff_prod_eq_one_of_coeff_eq_one` · line 1005 · unverified · axioms unavailable

```lean
lemma coeff_prod_eq_one_of_coeff_eq_one {ι : Type*} (s : Finset ι) (S : ℕ) (f : ι → Polynomial ℂ)
    (hf : ∀ i ∈ s, ∀ m < S, (f i).coeff m = (1 : Polynomial ℂ).coeff m) :
    ∀ m < S, (∏ i ∈ s, f i).coeff m = (1 : Polynomial ℂ).coeff m
```

- `coeff_invTrunc` · line 1024 · unverified · axioms unavailable

```lean
lemma coeff_invTrunc (S : ℕ) (c : ℂ) (m : ℕ) :
    (invTrunc S c).coeff m = if m < S then c⁻¹ * (-c⁻¹) ^ m else 0
```

- `mul_invTrunc_coeff` · line 1040 · unverified · axioms unavailable

```lean
lemma mul_invTrunc_coeff {S : ℕ} {c : ℂ} (hc : c ≠ 0) {m : ℕ} (hm : m < S) :
    ((C c + X) * invTrunc S c).coeff m = (1 : Polynomial ℂ).coeff m
```

- `normSumHalf_invTrunc_le` · line 1055 · unverified · axioms unavailable

```lean
lemma normSumHalf_invTrunc_le {S : ℕ} {c : ℂ} (hc : 1 ≤ ‖c‖) :
    normSumHalf (invTrunc S c) ≤ 2 / ‖c‖
```

- `derivative_hasseDeriv_eq` · line 1087 · unverified · axioms unavailable

```lean
lemma derivative_hasseDeriv_eq (m : ℕ) (P : Polynomial ℂ) :
    Polynomial.derivative (Polynomial.hasseDeriv m P) =
      ((m + 1 : ℕ) : ℂ) • Polynomial.hasseDeriv (m + 1) P
```

- `hasDerivAt_eval_poly` · line 1095 · unverified · axioms unavailable

```lean
lemma hasDerivAt_eval_poly (P : Polynomial ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => P.eval w) (P.derivative.eval z) z
```

- `iteratedDeriv_eval_poly` · line 1100 · unverified · axioms unavailable

```lean
lemma iteratedDeriv_eval_poly (s : ℕ) (P : Polynomial ℂ) (z : ℂ) :
    iteratedDeriv s (fun w : ℂ => P.eval w) z =
      (s.factorial : ℂ) * (Polynomial.hasseDeriv s P).eval z
```

- `iteratedDeriv_eval_poly_eq_factorial_mul_taylor_coeff` · line 1116 · unverified · axioms unavailable

```lean
lemma iteratedDeriv_eval_poly_eq_factorial_mul_taylor_coeff (s : ℕ) (P : Polynomial ℂ) (a : ℂ) :
    iteratedDeriv s (fun w : ℂ => P.eval w) a =
      (s.factorial : ℂ) * (Polynomial.taylor a P).coeff s
```

- `iteratedDeriv_mul_linear` · line 1123 · unverified · axioms unavailable

```lean
lemma iteratedDeriv_mul_linear (a : ℂ) {q : ℂ → ℂ} (hq : Differentiable ℂ q) (s : ℕ) :
    iteratedDeriv (s + 1) (fun z => (z - a) * q z) a =
      ((s + 1 : ℕ) : ℂ) * iteratedDeriv s q a
```

- `exists_entire_mul_sub_pow_eq` · line 1154 · unverified · axioms unavailable

```lean
lemma exists_entire_mul_sub_pow_eq (a : ℂ) (S : ℕ) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hvan : ∀ s < S, iteratedDeriv s g a = 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, g z = (z - a) ^ S * q z
```

- `iteratedDeriv_mul_eq_zero_of_left_ne_zero` · line 1180 · unverified · axioms unavailable

```lean
lemma iteratedDeriv_mul_eq_zero_of_left_ne_zero {a : ℂ} {S : ℕ} {u v : ℂ → ℂ}
    (hu : Differentiable ℂ u) (hv : Differentiable ℂ v) (hua : u a ≠ 0)
    (hvan : ∀ s < S, iteratedDeriv s (fun z => u z * v z) a = 0) :
    ∀ s < S, iteratedDeriv s v a = 0
```

- `exists_entire_mul_prod_pow_eq` · line 1198 · unverified · axioms unavailable

```lean
lemma exists_entire_mul_prod_pow_eq (I : Finset ℂ) (S : ℕ) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hvan : ∀ a ∈ I, ∀ s < S, iteratedDeriv s g a = 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, g z = (∏ a ∈ I, (z - a) ^ S) * q z
```

- `prod_Icc_sub_eq_descFactorial` · line 1224 · unverified · axioms unavailable

```lean
lemma prod_Icc_sub_eq_descFactorial {h l' : ℕ} (hl' : h < l') :
    ∏ u ∈ Finset.Icc 1 h, (l' - u) = (l' - 1).descFactorial h
```

- `prod_Icc_erase_abs_sub_eq` · line 1235 · unverified · axioms unavailable

```lean
lemma prod_Icc_erase_abs_sub_eq {h l : ℕ} (hl1 : 1 ≤ l) (hlh : l ≤ h) :
    (∏ u ∈ (Finset.Icc 1 h).erase l, |(l : ℤ) - (u : ℤ)|) =
      (((l - 1).factorial * (h - l).factorial : ℕ) : ℤ)
```

- `factorial_ratio_le` · line 1302 · unverified · axioms unavailable

```lean
lemma factorial_ratio_le {h l l' : ℕ} (hl1 : 1 ≤ l) (hlh : l ≤ h) (hl'lo : h < l')
    (hl'hi : l' ≤ 2 * h) :
    ((l' - 1).descFactorial h : ℝ) / (((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ≤
      (h : ℝ) * (2 : ℝ) ^ (3 * h)
```

- `hermite_schwarz_bound` · line 1339 · unverified · axioms unavailable

```lean
theorem hermite_schwarz_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {h S l' : ℕ} (hh : 1 ≤ h) (hS : 1 ≤ S) (hl'lo : h < l') (hl'hi : l' ≤ 2 * h)
    {Mf eps : ℝ} (_hMf : 0 ≤ Mf) (heps : 0 ≤ eps)
    (hcircle : ∀ w : ℂ, ‖w‖ = 32 * (h : ℝ) → ‖f w‖ ≤ Mf)
    (hderiv : ∀ l ∈ Finset.Icc 1 h, ∀ s < S,
      ‖iteratedDeriv s f (l : ℂ) / (s.factorial : ℂ)‖ ≤ eps) :
    ‖f (l' : ℂ)‖ ≤
      ((2 / 31 : ℝ) ^ (h * S)) * Mf +
      4 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps
```

- `shiftAction_eq_sum_of_natDegree_le` · line 1897 · unverified · axioms unavailable

```lean
lemma shiftAction_eq_sum_of_natDegree_le {P : Polynomial ℚ} {N : ℕ} (hN : P.natDegree ≤ N)
    (u : ℕ → ℚ) (s : ℕ) :
    shiftAction P u s = ∑ j ∈ Finset.range (N + 1), P.coeff j * u (s + j)
```

- `shiftAction_zero_seq` · line 1906 · unverified · axioms unavailable

```lean
lemma shiftAction_zero_seq (P : Polynomial ℚ) : shiftAction P (fun _ => 0) = fun _ => 0
```

- `shiftAction_sum` · line 1909 · unverified · axioms unavailable

```lean
lemma shiftAction_sum {ι : Type*} (I : Finset ι) (P : Polynomial ℚ) (f : ι → ℕ → ℚ) (s : ℕ) :
    shiftAction P (fun t => ∑ i ∈ I, f i t) s = ∑ i ∈ I, shiftAction P (f i) s
```

- `shiftAction_X_sub_C` · line 1915 · unverified · axioms unavailable

```lean
lemma shiftAction_X_sub_C (a : ℚ) (u : ℕ → ℚ) (s : ℕ) :
    shiftAction (X - C a) u s = u (s + 1) - a * u s
```

- `shiftAction_mul_X_sub_C` · line 1924 · unverified · axioms unavailable

```lean
lemma shiftAction_mul_X_sub_C (P : Polynomial ℚ) (a : ℚ) (u : ℕ → ℚ) (s : ℕ) :
    shiftAction (P * (X - C a)) u s = shiftAction P (shiftAction (X - C a) u) s
```

- `shiftAction_mul` · line 1953 · unverified · axioms unavailable

```lean
lemma shiftAction_mul (P R : Polynomial ℚ) (u : ℕ → ℚ) :
    shiftAction (P * R) u = shiftAction P (shiftAction R u)
```

- `natDegree_comp_X_add_one_sub_lt` · line 2020 · unverified · axioms unavailable

```lean
lemma natDegree_comp_X_add_one_sub_lt {Q : Polynomial ℚ} (hQ : 0 < Q.natDegree) :
    (Q.comp (X + 1) - Q).natDegree < Q.natDegree
```

- `shiftAction_pow_X_sub_C_eval_mul_pow` · line 2047 · unverified · axioms unavailable

```lean
lemma shiftAction_pow_X_sub_C_eval_mul_pow (ω : ℚ) (d : ℕ) :
    ∀ Q : Polynomial ℚ, Q.natDegree ≤ d →
      shiftAction ((X - C ω) ^ (d + 1)) (fun s : ℕ => Q.eval (s : ℚ) * ω ^ s) = fun _ => 0
```

- `exp_poly_zero_of_zero_on_Icc` · line 2081 · unverified · axioms unavailable

```lean
lemma exp_poly_zero_of_zero_on_Icc {ι : Type*} [Fintype ι]
    (ω : ι → ℕ) (hω_inj : Function.Injective ω) (hω_pos : ∀ i, 0 < ω i)
    (L₀ : ℕ) (Q : ι → Polynomial ℚ) (hdeg : ∀ i, (Q i).natDegree ≤ L₀)
    (hvan : ∀ s ∈ Finset.Icc 1 ((L₀ + 1) * Fintype.card ι),
      ∑ i : ι, (Q i).eval (s : ℚ) * (ω i : ℚ) ^ s = 0) :
    ∀ i, Q i = 0
```

- `bn_mul_gammaRat` · line 2295 · unverified · axioms unavailable

```lean
lemma bn_mul_gammaRat {L₀ L m : ℕ} {b : Fin (m + 1) → ℤ} (hbn : b (Fin.last m) ≠ 0)
    (idx : Idx L₀ L m) (r : Fin m) :
    (b (Fin.last m) : ℚ) * gammaRat b idx r = (gammaInt b idx r : ℚ)
```

- `abs_betaRat_le_one` · line 2304 · unverified · axioms unavailable

```lean
lemma abs_betaRat_le_one {m : ℕ} {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m))
    (hble : ∀ i, |b i| ≤ b (Fin.last m)) (r : Fin m) :
    |(betaRat b r : ℝ)| ≤ 1
```

- `abs_gammaRat_le` · line 2314 · unverified · axioms unavailable

```lean
lemma abs_gammaRat_le {L₀ L m : ℕ} {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m))
    (hble : ∀ i, |b i| ≤ b (Fin.last m)) (idx : Idx L₀ L m) (r : Fin m) :
    |(gammaRat b idx r : ℝ)| ≤ 2 * (L : ℝ)
```

- `abs_gammaInt_le` · line 2335 · unverified · axioms unavailable

```lean
lemma abs_gammaInt_le {L₀ L m : ℕ} {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m))
    (hble : ∀ i, |b i| ≤ b (Fin.last m)) (idx : Idx L₀ L m) (r : Fin m) :
    |(gammaInt b idx r : ℝ)| ≤ 2 * (b (Fin.last m) : ℝ) * (L : ℝ)
```

- `Psi_cleared_int` · line 2361 · unverified · axioms unavailable

```lean
lemma Psi_cleared_int {L₀ L m : ℕ} {k : ℕ} (hk : 0 < k)
    (p : Fin (m + 1) → ℕ) {b : Fin (m + 1) → ℤ} (hbn : b (Fin.last m) ≠ 0)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (s : ℕ) :
    ∃ z : ℤ, (z : ℚ) =
      ((Nat.lcmUpto k : ℚ) ^ (t 0)) *
      ((b (Fin.last m) : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
      Psi k p b c t s
```

- `Psi_lower_of_ne_zero` · line 2398 · unverified · axioms unavailable

```lean
lemma Psi_lower_of_ne_zero {L₀ L m : ℕ} {k : ℕ} (hk : 0 < k)
    (p : Fin (m + 1) → ℕ) {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m))
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (s : ℕ)
    (hne : Psi k p b c t s ≠ 0) :
    (((Nat.lcmUpto k : ℝ) ^ (t 0)) * ((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r))))⁻¹ ≤
      |(Psi k p b c t s : ℝ)|
```

- `G_differentiable` · line 2431 · unverified · axioms unavailable

```lean
lemma G_differentiable {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℤ)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) :
    Differentiable ℂ (G k p b c t)
```

- `hasDerivAt_G` · line 2444 · unverified · axioms unavailable

```lean
lemma hasDerivAt_G {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℤ)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (z : ℂ) :
    HasDerivAt (G k p b c t)
      (((t 0 + 1 : ℕ) : ℂ) * G k p b c (Function.update t 0 (t 0 + 1)) z +
        ∑ r : Fin m, (Real.log (p (Fin.castSucc r) : ℝ) : ℂ) *
          G k p b c (Function.update t (Fin.succ r) (t (Fin.succ r) + 1)) z) z
```

- `norm_iteratedDeriv_G_le` · line 2534 · unverified · axioms unavailable

```lean
lemma norm_iteratedDeriv_G_le {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ)
    (hp : ∀ i, (p i).Prime) (b : Fin (m + 1) → ℤ) (c : Idx L₀ L m → ℤ)
    (s : ℕ) (t : Fin (m + 1) → ℕ) (z : ℂ) {Emax : ℝ} (hEmax : 0 ≤ Emax)
    (hG : ∀ u : Fin (m + 1) → ℕ, (∑ i, u i) = (∑ i, t i) + s → ‖G k p b c u z‖ ≤ Emax) :
    ‖iteratedDeriv s (G k p b c t) z‖ ≤
      (((∑ i, t i) + s + 1 : ℕ) + ∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)) ^ s * Emax
```

- `norm_G_le` · line 2617 · unverified · axioms unavailable

```lean
lemma norm_G_le {L₀ L m k T₀ : ℕ} (hk : 0 < k)
    (p : Fin (m + 1) → ℕ) (hp : ∀ i, (p i).Prime)
    {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m)) (hble : ∀ i, |b i| ≤ b (Fin.last m))
    (c : Idx L₀ L m → ℤ) {Cmax : ℝ} (hCmax : ∀ idx, |(c idx : ℝ)| ≤ Cmax) (hC0 : 0 ≤ Cmax)
    {t : Fin (m + 1) → ℕ} (ht : ∑ i, t i ≤ T₀)
    {z : ℂ} {R : ℝ} (hR : ‖z‖ ≤ R) :
    ‖G k p b c t z‖ ≤
      (Fintype.card (Idx L₀ L m) : ℝ) * Cmax *
      ((Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
      ((2 * (L : ℝ) + 1) ^ T₀) *
      Real.exp (2 * (L : ℝ) * (∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)) * R)
```

- `norm_G_sub_Psi_le` · line 2694 · unverified · axioms unavailable

```lean
lemma norm_G_sub_Psi_le {L₀ L m k T₀ : ℕ} (hk : 0 < k)
    (p : Fin (m + 1) → ℕ) (hp : ∀ i, (p i).Prime)
    {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m)) (hble : ∀ i, |b i| ≤ b (Fin.last m))
    (c : Idx L₀ L m → ℤ) {Cmax : ℝ} (hCmax : ∀ idx, |(c idx : ℝ)| ≤ Cmax) (hC0 : 0 ≤ Cmax)
    {t : Fin (m + 1) → ℕ} (ht : ∑ i, t i ≤ T₀) (s : ℕ)
    (hsmall : (s : ℝ) * (L : ℝ) *
      (|∑ i : Fin (m + 1), (b i : ℝ) * Real.log (p i : ℝ)| / (b (Fin.last m) : ℝ)) ≤ 1) :
    ‖G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ)‖ ≤
      2 * (s : ℝ) * (L : ℝ) *
      (|∑ i : Fin (m + 1), (b i : ℝ) * Real.log (p i : ℝ)| / (b (Fin.last m) : ℝ)) *
      (Fintype.card (Idx L₀ L m) : ℝ) * Cmax *
      ((Real.exp 1 * ((s : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
      ((2 * (L : ℝ) + 1) ^ T₀) *
      Real.exp ((L : ℝ) * (∑ i : Fin (m + 1), Real.log (p i : ℝ)) * (s : ℝ))
```

- `prime_pow_prod_injective` · line 2886 · unverified · axioms unavailable

```lean
lemma prime_pow_prod_injective {n L : ℕ} {p : Fin n → ℕ} (hp_pr : ∀ i, (p i).Prime)
    (hp_inj : Function.Injective p) :
    Function.Injective (fun μ : Fin n → Fin (L + 1) => ∏ i : Fin n, p i ^ (μ i).val)
```

- `real_log_thirty_one_div_two_ge_two` · line 2910 · unverified · axioms unavailable

```lean
lemma real_log_thirty_one_div_two_ge_two : (2 : ℝ) ≤ Real.log (31 / 2 : ℝ)
```

- `real_log_le_self_of_pos` · line 2919 · unverified · axioms unavailable

```lean
lemma real_log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x
```

- `real_log_le_two_sqrt` · line 2923 · unverified · axioms unavailable

```lean
lemma real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x
```

- `baker_matrix_entry_bound` · line 2933 · unverified · axioms unavailable

```lean
lemma baker_matrix_entry_bound {m L₀ L k T₀ c_h c₀ : ℕ}
    (hk_pos : 0 < k) (hL₀_eq : L₀ = c₀ * k)
    (p : Fin (m + 1) → ℕ) (hp_pr : ∀ i, (p i).Prime)
    {b : Fin (m + 1) → ℤ} (hbn_pos : 0 < b (Fin.last m)) (hb_le : ∀ i, |b i| ≤ b (Fin.last m))
    {α : ℝ} (hα_ge : ∑ i : Fin (m + 1), Real.log (p i : ℝ) ≤ α)
    (hlog2L : Real.log (2 * (L : ℝ) + 1) + 1 ≤ (0.5 : ℝ) * (k : ℝ))
    (hD_lt_k1 : Real.log (b (Fin.last m) : ℝ) < (k : ℝ) + 1)
    {s : ℕ} (hs_le : s ≤ c_h * k)
    {t : Fin (m + 1) → ℕ} (ht_sum : ∑ i : Fin (m + 1), t i ≤ T₀)
    (idx : Idx L₀ L m) (z : ℤ)
    (hz : (z : ℚ) =
      ((Nat.lcmUpto k : ℚ) ^ (t 0)) *
      ((b (Fin.last m) : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
      ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
        (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
        (∏ i : Fin (m + 1), ((p i : ℚ) ^ (idx.2 i).val) ^ s))) :
    |(z : ℝ)| ≤ Real.exp ((7.5 * (T₀ : ℝ) +
      ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * ((c_h : ℝ) + 2)) +
      α * (L : ℝ) * (c_h : ℝ)) * (k : ℝ))
```

- `baker_extrap_step` · line 3077 · unverified · axioms unavailable

```lean
lemma baker_extrap_step {m L₀ L k K S T₀ c_h c₀ j : ℕ}
    (hk_pos : 0 < k) (hL1 : 1 ≤ L) (hS1 : 1 ≤ S) (hc_h1 : 1 ≤ c_h) (hjK : j + 1 ≤ K)
    (hL₀_eq : L₀ = c₀ * k) (hT₀_eq : T₀ = K * S) (hc_h_eq : c_h = 32 * K)
    (p : Fin (m + 1) → ℕ) (hp_pr : ∀ i, (p i).Prime)
    {b : Fin (m + 1) → ℤ} (hbn_pos : 0 < b (Fin.last m)) (hb_le : ∀ i, |b i| ≤ b (Fin.last m))
    (hD_le_15k : Real.log (b (Fin.last m) : ℝ) ≤ (1.5 : ℝ) * (k : ℝ))
    {α M₀ C_tot Cmax : ℝ} (hα_ge1 : 1 ≤ α)
    (hα_sum : ∑ i : Fin (m + 1), Real.log (p i : ℝ) ≤ α)
    (hαm_le : ∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ) ≤ α)
    (h65α : 65 * α * (L : ℝ) ≤ (0.55 : ℝ) * (S : ℝ))
    (hM₀_eq : M₀ = 7.5 * (T₀ : ℝ) + ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * ((c_h : ℝ) + 2)) +
        α * (L : ℝ) * (c_h : ℝ))
    (hC_tot_eq : C_tot = M₀ + 10 * (T₀ : ℝ) +
        2 * ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
        α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ) + 3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) + 20)
    (hCtot_pos : 0 < C_tot)
    (hpoly_S_dom :
      2 * ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) + 10 * (c_h : ℝ) ≤
        (0.8 : ℝ) * (c_h : ℝ) * (S : ℝ))
    (hT0log2L : (T₀ : ℝ) * Real.log (2 * (L : ℝ) + 1) ≤ (0.5 : ℝ) * (T₀ : ℝ) * (k : ℝ))
    (hlogErr :
      Real.log (32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
        ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
        (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ))) ≤ 2 * (k : ℝ))
    (hΛ'_lt : |∑ i : Fin (m + 1), (b i : ℝ) * Real.log (p i : ℝ)| / (b (Fin.last m) : ℝ) <
        Real.exp (-(C_tot + 2) * (k : ℝ)))
    (c : Idx L₀ L m → ℤ) (hCmax_nn : 0 ≤ Cmax) (hc_abs : ∀ idx, |(c idx : ℝ)| ≤ Cmax)
    (hUCmax : (Fintype.card (Idx L₀ L m) : ℝ) * Cmax ≤ Real.exp ((M₀ + 1) * (k : ℝ)))
    (hIH : ∀ s ∈ Finset.Icc 1 (2 ^ j * (c_h * k)), ∀ t : Fin (m + 1) → ℕ,
        (∑ i, t i) ≤ (K - j) * S → Psi k p b c t s = 0) :
    ∀ s ∈ Finset.Icc 1 (2 ^ (j + 1) * (c_h * k)), ∀ t : Fin (m + 1) → ℕ,
      (∑ i, t i) ≤ (K - (j + 1)) * S → Psi k p b c t s = 0
```

- `baker_feldman_core` · line 3567 · unverified · axioms unavailable

```lean
theorem baker_feldman_core {m : ℕ} (hm : 1 ≤ m)
    (p : Fin (m + 1) → ℕ) (hp_pr : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) :
    ∃ C B₀ : ℝ, 0 < C ∧ 2 ≤ B₀ ∧
      ∀ b : Fin (m + 1) → ℤ,
        B₀ ≤ (b (Fin.last m) : ℝ) →
        (∀ i, |b i| ≤ b (Fin.last m)) →
        ((b (Fin.last m) : ℝ)) ^ (-C) ≤ |∑ i : Fin (m + 1), (b i : ℝ) * Real.log (p i : ℝ)|
```

- `baker_feldman_H1` · line 4120 · unverified · axioms unavailable

```lean
theorem baker_feldman_H1 :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (b : ℕ → ℤ) (B : ℝ), 2 ≤ B → (∀ p ∈ S, |(b p : ℝ)| ≤ B) → (∃ p ∈ S, b p ≠ 0) →
        c * B ^ (-C) ≤ |∑ p ∈ S, (b p : ℝ) * Real.log (p : ℝ)|
```

### [`BinaryLog.lean`](lean/unverified/BinaryLog.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `log_invariant` · line 19 · unverified · axioms unavailable

```lean
private theorem log_invariant {M L U : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 < x)
    (hL : L ≤ (M:ℝ)*x) (hU : (M:ℝ)*x ≤ U) (k : ℕ) :
    let s
```

- `logRun_bounds` · line 60 · unverified · axioms unavailable

```lean
theorem logRun_bounds {M L U k v : ℕ} {x : ℝ} (hM : 0 < M) (hx : 0 < x)
    (hL : L ≤ (M:ℝ)*x) (hU : (M:ℝ)*x ≤ U)
    (check : let s := logRun M L U k
             s.bits = v ∧ M ≤ s.lower ∧ s.upper ≤ 2*M) :
    (v:ℝ)*Real.log 2 ≤ (2:ℝ)^k*Real.log x ∧
    (2:ℝ)^k*Real.log x ≤ (v+1:ℝ)*Real.log 2
```

### [`Block.lean`](lean/unverified/Block.lean)

**unverified (not standalone, imports `Unique.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Unique'

- `exceptional_phase` · line 6 · unverified · axioms unavailable

```lean
theorem exceptional_phase {n : ℕ} (h : a n ≠ K n) :
    0 < (K n:ℝ)+1-((n:ℝ)*α+c₀) ∧ (K n:ℝ)+1-((n:ℝ)*α+c₀) < 1/(10:ℝ)^n
```

- `block_of_approx` · line 33 · unverified · axioms unavailable

```lean
theorem block_of_approx (N M q : ℕ) (p r : ℤ) (ε s : ℝ)
    (hε : 0 ≤ ε) (hα : |(q:ℝ)*α-p| ≤ ε)
    (hl : (r:ℝ)+s < (q:ℝ)*c₀) (hu : (q:ℝ)*c₀ < (r:ℝ)+1-s)
    (hbudget : (q:ℝ)/(10:ℝ)^N + M*ε ≤ s) :
    ∀ n, N ≤ n → n ≤ M → a n = K n
```

### [`Convergents.lean`](lean/unverified/Convergents.lean)

**unverified (not standalone, imports `Cube.lean`, `Prefix.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Cube'

- `fraction_den` · line 7 · unverified · axioms unavailable

```lean
private theorem fraction_den (j h : ℕ) : ((2:ℚ)^j/5^h).den = 5^h
```

- `exceptional_convergent` · line 15 · unverified · axioms unavailable

```lean
theorem exceptional_convergent {n : ℕ} (he : a n ≠ K n) :
    ∃ l, (2:ℚ)^((mExp n+2)/3) / 5^(n/3) = (theta (n%3) ((mExp n+2)%3)).convergent l
```

### [`Core.lean`](lean/unverified/Core.lean)

**unverified (not standalone, imports `Estimates.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Estimates'

- `bracket` · line 15 · unverified · axioms unavailable

```lean
theorem bracket (n : ℕ) :
    (4:ℝ)^(K n) ≤ 4*A*10^n ∧ A*10^n < (4:ℝ)^(K n)
```

- `margin_lt` · line 19 · unverified · axioms unavailable

```lean
theorem margin_lt (k : ℕ) : b+D/(4:ℝ)^k < 1/9
```

- `good_of_margin` · line 28 · unverified · axioms unavailable

```lean
theorem good_of_margin {n k : ℕ} (h : A*10^n ≤ (4:ℝ)^k - b - D/4^k) : Good n k
```

- `gap_of_good` · line 37 · unverified · axioms unavailable

```lean
theorem gap_of_good {n k : ℕ} (h : Good n k) : b < (4:ℝ)^k-A*10^n
```

- `succ_good` · line 46 · unverified · axioms unavailable

```lean
theorem succ_good (n : ℕ) : Good n (K n + 1)
```

- `first_good` · line 54 · unverified · axioms unavailable

```lean
theorem first_good (n : ℕ) : Good n (a n)
```

- `floor_le_count` · line 57 · unverified · axioms unavailable

```lean
theorem floor_le_count (n : ℕ) : K n ≤ a n
```

- `count_le_succ` · line 64 · unverified · axioms unavailable

```lean
theorem count_le_succ (n : ℕ) : a n ≤ K n+1
```

- `floor_or_succ` · line 66 · unverified · axioms unavailable

```lean
theorem floor_or_succ (n : ℕ) : a n = K n ∨ a n = K n+1
```

- `count_eq_iff_good` · line 71 · unverified · axioms unavailable

```lean
theorem count_eq_iff_good (n : ℕ) : a n = K n ↔ Good n (K n)
```

- `exceptional_window` · line 74 · unverified · axioms unavailable

```lean
theorem exceptional_window {n : ℕ} (h : a n ≠ K n) :
    0 < (4:ℝ)^(K n)-A*10^n ∧ (4:ℝ)^(K n)-A*10^n < b + D/4^(K n)
```

### [`Cube.lean`](lean/unverified/Cube.lean)

**unverified (not standalone, imports `Smooth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Smooth'

- `theta_cube` · line 9 · unverified · axioms unavailable

```lean
theorem theta_cube (i r : ℕ) :
    (theta i r)^3 = (Real.pi/3)^3 * (5:ℝ)^i/2^r
```

- `theta_half` · line 18 · unverified · axioms unavailable

```lean
theorem theta_half {i r : ℕ} (hr : r < 3) : 1/2 < theta i r
```

- `exceptional_approx` · line 30 · unverified · axioms unavailable

```lean
theorem exceptional_approx {n : ℕ} (he : a n ≠ K n) :
    let h
```

### [`Digits.lean`](lean/unverified/Digits.lean)

**unverified (not standalone, imports `Radical.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Radical'

- `digit_block_of_exception` · line 6 · unverified · axioms unavailable

```lean
theorem digit_block_of_exception {n : ℕ} (he : a n ≠ K n) (h : ℕ)
    (hs : (5:ℝ)^h ≤ 9*2^n) :
    ⌊A*(5:ℝ)^(n+h)⌋₊ + 1 = 2^(mExp n)*5^h
```

- `digit_block_length` · line 32 · unverified · axioms unavailable

```lean
theorem digit_block_length {n : ℕ} (he : a n ≠ K n) :
    ⌊A*(5:ℝ)^(n+(n/3+1))⌋₊ + 1 = 2^(mExp n)*5^(n/3+1)
```

- `necessary_rational_pi_gap` · line 41 · unverified · axioms unavailable

```lean
theorem necessary_rational_pi_gap (hmain : type_of% @OMA.S_oeis_a244644.main)
    (h j k : ℕ) (hkj : 2*(k+1)=3*(j+h))
    (hp : Real.pi < 3*((2:ℝ)^j/(5:ℝ)^h)) :
    (2/5)/(10:ℝ)^(3*h) - (3/50)/((10:ℝ)^(3*h))^2 < 3*((2:ℝ)^j/5^h) - Real.pi
```

### [`Dyadic.lean`](lean/unverified/Dyadic.lean)

**unverified (not standalone, imports `BinaryLog.lean`, `Unique.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Unique'

- `alpha_dyadic` · line 6 · unverified · axioms unavailable

```lean
theorem alpha_dyadic {k v : ℕ}
    (lo : (v:ℝ)*Real.log 2 ≤ (2:ℝ)^k*Real.log (5/4))
    (hi : (2:ℝ)^k*Real.log (5/4) ≤ ((v:ℝ)+1)*Real.log 2) :
    (3*(2:ℝ)^k+v)/(2*(2:ℝ)^k) ≤ α ∧ α ≤ (3*(2:ℝ)^k+v+1)/(2*(2:ℝ)^k)
```

- `intercept_dyadic` · line 27 · unverified · axioms unavailable

```lean
theorem intercept_dyadic {k v : ℕ}
    (lo : (v:ℝ)*Real.log 2 ≤ (2:ℝ)^k*Real.log (Real.pi/3))
    (hi : (2:ℝ)^k*Real.log (Real.pi/3) ≤ ((v:ℝ)+1)*Real.log 2) :
    3*(v:ℝ)/(2*(2:ℝ)^k) ≤ c₀ ∧ c₀ ≤ 3*((v:ℝ)+1)/(2*(2:ℝ)^k)
```

### [`Estimates.lean`](lean/unverified/Estimates.lean)

**unverified — fails · excluded sibling `Original.lean`.**

First error

> unknown module prefix 'Original'

- `harmonic_half` · line 5 · unverified · axioms unavailable

```lean
private theorem harmonic_half {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hlt : 2*t < Real.pi/2) :
    2 * (s * Real.tan (2*t)) * (s * Real.sin (2*t)) /
      (s * Real.tan (2*t) + s * Real.sin (2*t)) = (2*s)*Real.tan t
```

- `geometric_half` · line 18 · unverified · axioms unavailable

```lean
private theorem geometric_half {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hlt : 2*t < Real.pi/2) :
    Real.sqrt (((2*s)*Real.tan t)*(s*Real.sin (2*t))) = (2*s)*Real.sin t
```

- `polygon_formula` · line 29 · unverified · axioms unavailable

```lean
theorem polygon_formula (k : ℕ) : pairSeq k =
    ((6*(2:ℝ)^k)*Real.tan (Real.pi/(6*2^k)),
     (6*(2:ℝ)^k)*Real.sin (Real.pi/(6*2^k)))
```

- `residual` · line 58 · unverified · axioms unavailable

```lean
theorem residual (c t : ℝ) (h : 1 - c * t ^ 2 ≠ 0) :
    (1 - c * t ^ 2)^2 * (1 + ((t + t^3 / (3*(1-c*t^2))))^2 - deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t) =
      t^4 * ((3*c-1)^2 * t^2 - 15*c + 6) / 9
```

- `lower_residual_positive` · line 70 · unverified · axioms unavailable

```lean
theorem lower_residual_positive (t : ℝ) (ht : 0 < t) :
    0 < t^4 * ((3*(2/5:ℝ)-1)^2 * t^2 - 15*(2/5:ℝ) + 6) / 9
```

- `upper_residual_negative` · line 75 · unverified · axioms unavailable

```lean
theorem upper_residual_negative (x t : ℝ) (ht : 0 < t) (htx : t ≤ x)
    (hx : x ≤ Real.pi / 6) :
    t^4 * ((3*(2/5+x^2/350)-1)^2*t^2 - 15*(2/5+x^2/350)+6)/9 < 0
```

- `denom_pos` · line 92 · unverified · axioms unavailable

```lean
private theorem denom_pos {x t c : ℝ} (hx : x ≤ Real.pi/6) (ht : t ∈ Set.Icc 0 x)
    (hc : c ≤ 2/5+x^2/350) : 0 < 1-c*t^2
```

- `endpoint_slope` · line 101 · unverified · axioms unavailable

```lean
private theorem endpoint_slope {x c : ℝ} (hx : 0 < x) (hpi : x ≤ Real.pi/6)
    (hc : c ≤ 2/5+x^2/350) : ∃ t ∈ Set.Ioo 0 x,
      deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t / (1+((t + t^3 / (3*(1-c*t^2))))^2) = Real.arctan ((x + x^3 / (3*(1-c*x^2)))) / x
```

- `tangent_envelope` · line 113 · unverified · axioms unavailable

```lean
theorem tangent_envelope {x : ℝ} (hx : 0 < x) (hpi : x ≤ Real.pi/6) :
    (x + x^3 / (3*(1-(2/5)*x^2))) < Real.tan x ∧ Real.tan x < (x + x^3 / (3*(1-(2/5+x^2/350)*x^2)))
```

- `model_scaled` · line 138 · unverified · axioms unavailable

```lean
private theorem model_scaled {s x z c : ℝ} (hx : s*x = Real.pi)
    (hz : z*x^2 = Real.pi^2/36) (hd : 1-c*x^2 ≠ 0) :
    (s*(x + x^3 / (3*(1-c*x^2)))-Real.pi) * (z-c*(Real.pi^2/36)) = Real.pi^3/108
```

- `error_products` · line 150 · unverified · axioms unavailable

```lean
theorem error_products (k : ℕ) :
    (Real.pi^3/108 < (upp k-Real.pi) * ((4:ℝ)^k-Real.pi^2/90)) ∧
    ((upp k-Real.pi) * ((4:ℝ)^k-Real.pi^2/90-(Real.pi^2/36)^2/(350*(4:ℝ)^k)) < Real.pi^3/108) ∧
    0 < upp k-Real.pi
```

- `intercept_interval` · line 198 · unverified · axioms unavailable

```lean
theorem intercept_interval :
    0.08554 ≤ 3 * Real.log (Real.pi/3) / Real.log 4 ∧
    3 * Real.log (Real.pi/3) / Real.log 4 ≤ 0.10264
```

- `floor_bracket` · line 216 · unverified · axioms unavailable

```lean
theorem floor_bracket (n : ℕ) :
    let c
```

### [`Exact.lean`](lean/unverified/Exact.lean)

**unverified (not standalone, imports `Finite900.lean`, `Radical.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Radical'

- `cutoff_bounds` · line 9 · unverified · axioms unavailable

```lean
theorem cutoff_bounds (k : ℕ) : b < cutoff k ∧ cutoff k < b+D/(4:ℝ)^k
```

- `cutoff_tendsto` · line 20 · unverified · axioms unavailable

```lean
theorem cutoff_tendsto :
    Filter.Tendsto cutoff Filter.atTop (nhds b)
```

- `good_iff_cutoff` · line 29 · unverified · axioms unavailable

```lean
theorem good_iff_cutoff (n k : ℕ) : Good n k ↔ cutoff k < (4:ℝ)^k-A*10^n
```

- `all_good_iff_cutoffs` · line 40 · unverified · axioms unavailable

```lean
theorem all_good_iff_cutoffs : (∀ n, Good n (K n)) ↔
    ∀ n k, A*10^n < (4:ℝ)^k → cutoff k < (4:ℝ)^k-A*10^n
```

- `main_iff_tail_cutoffs` · line 55 · unverified · axioms unavailable

```lean
theorem main_iff_tail_cutoffs : (type_of% @OMA.S_oeis_a244644.main) ↔
    ∀ n k : ℕ, 10^900 < n → A*10^n < (4:ℝ)^k → cutoff k < (4:ℝ)^k-A*10^n
```

### [`Finite8.lean`](lean/unverified/Finite8.lean)

**unverified (not standalone, imports `Block.lean`, `Dyadic.lean`, `Machin.lean`, `Prefix.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Block'

- `piScaled8` · line 14 · unverified · axioms unavailable

```lean
private theorem piScaled8 :
    (75226198950678018807968648392594409528592875920066564:ℝ) ≤ (2:ℝ)^174 * Real.pi ∧
    (2:ℝ)^174 * Real.pi ≤ 75226198950678018807968648392594409528592875920067832
```

- `alphaBits8` · line 19 · unverified · axioms unavailable

```lean
private theorem alphaBits8 :
    (3*(2:ℝ)^137+56087784502589505681349785601982317881035)/(2*2^137) ≤ α ∧
    α ≤ (3*(2:ℝ)^137+56087784502589505681349785601982317881035+1)/(2*2^137)
```

- `interceptBits8` · line 27 · unverified · axioms unavailable

```lean
private theorem interceptBits8 :
    3*(1317834287840210498227851071:ℝ)/(2*2^94) ≤ c₀ ∧ c₀ ≤ 3*((1317834287840210498227851071:ℝ)+1)/(2*2^94)
```

- `floor_through_ten_pow_8` · line 36 · unverified · axioms unavailable

```lean
theorem floor_through_ten_pow_8 (n : ℕ) (hn : n ≤ 10^8) : a n = K n
```

### [`Finite900.lean`](lean/unverified/Finite900.lean)

**unverified (not standalone, imports `Block.lean`, `Dyadic.lean`, `Machin.lean`, `Prefix.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Block'

- `realPow2_6141` · line 10 · unverified · axioms unavailable

```lean
private theorem realPow2_6141 : (2:ℝ)^6141 = 4218940227679820148113896811085330059685306586326692973748389388558312547308426655206288727969989401826693286885794016889650759077587850651723303728407648811911901215629526857680569030658875235555291417057980147957378644573397304880593881446256797025472042762138862205014915989751542178039169489919954956570983972660846158838878338644669115543597189446814072400928765620093127214226434454195045218280028921523373454160236250496890564676304529093973256657253863031123723042921697502553633049965497703651254960774976502132495255111768206201642737421682248767013765504135283555662469901783819627587229680591203558805694199672929404058232265541484911365337122527841958416549195152039037577873728603706070854922070718487159229531251096612445298770023731539835397062472309431191862162768885431066911045891699024805551280501612883827442309502890135876477700340891292757795036586774614378844184446380898452697209716751996382660783280097000024970182433930617557911636706650262341169707358391875504013824934413452292053648477779916857954583607542189509503127975940541109895267768725644266022437925673838874296722937743526466340357544979718761291909076980988480890508642649916840282756941797212381797671357667167183946818558592999082559471878571535033499266963124229419497211930329429118274195227627136217078422383891435491335566577869049862214436418117777021243067601418328511177732960492240057124609169238598152573840314823238638325726441514654867709918323498016545869736419722719974402504322646684184965779462540191186942472055086580569785558668608833881999498400382841315659549503370364589794828730690069561894064199733865997848221834366220634060643710307849301115765908452007577990421354919882304355826312691519277641203008291962283256371985349019494375744307512427484642343249056692800249208396061771030715262100134474288624040948576190030556649647767552
```

- `realPow2_6143` · line 13 · unverified · axioms unavailable

```lean
private theorem realPow2_6143 : (2:ℝ)^6143 = 16875760910719280592455587244341320238741226345306771894993557554233250189233706620825154911879957607306773147543176067558603036310351402606893214913630595247647604862518107430722276122635500942221165668231920591829514578293589219522375525785027188101888171048555448820059663959006168712156677959679819826283935890643384635355513354578676462174388757787256289603715062480372508856905737816780180873120115686093493816640945001987562258705218116375893026629015452124494892171686790010214532199861990814605019843099906008529981020447072824806570949686728995068055062016541134222649879607135278510348918722364814235222776798691717616232929062165939645461348490111367833666196780608156150311494914414824283419688282873948636918125004386449781195080094926159341588249889237724767448651075541724267644183566796099222205122006451535309769238011560543505910801363565171031180146347098457515376737785523593810788838867007985530643133120388000099880729735722470231646546826601049364678829433567502016055299737653809168214593911119667431818334430168758038012511903762164439581071074902577064089751702695355497186891750974105865361430179918875045167636307923953923562034570599667361131027767188849527190685430668668735787274234371996330237887514286140133997067852496917677988847721317716473096780910508544868313689535565741965342266311476199448857745672471108084972270405673314044710931841968960228498436676954392610295361259292954553302905766058619470839673293992066183478945678890879897610017290586736739863117850160764747769888220346322279142234674435335527997993601531365262638198013481458359179314922760278247576256798935463991392887337464882536242574841231397204463063633808030311961685419679529217423305250766077110564812033167849133025487941396077977502977230049709938569372996226771200996833584247084122861048400537897154496163794304760122226598591070208
```

- `realPow2_6063` · line 16 · unverified · axioms unavailable

```lean
private theorem realPow2_6063 : (2:ℝ)^6063 = 13959302247427214698808025395487995643673121116653256228781477497961523623928855818793459583278414686866479110116305319728588327592225267188364019293023177112115723506582482691713996770858642043284731810950164865736110000619350990668602075887115933354314478535505667936375428183872880105118108298500512684659715332701123561444945412610368597495925389924406556266597967502579372095117317680033834901249434328336244287147343856396532004445245733381487097284504236080392107282897171787925130271625269703503427196646813601012667430759398180074354436421029485858945721134735502679214597301020870381859868557539264927531151012026841707296987740744227854221583106081025759795176373243336314162638414198142845893093237331115124286145088180974263727225373209560815475294842030123820902640328188032345234527076769138867487066386057671609987262255096365055534627727910679995924288457139930086665853422747657140308811488591864619423344191529883368002681574900533337188781825138839126327656926222540811879377257915085653554172904343415672293031106378431758305946749046408880256722555537980394815359948584411932546078369880542950886241390147181257853357297725715991667602252610722750985020703630359652651161299773584948057166813392274702227336369313619102203646217950825930820611860248490739475613111655415303785005265105542880376778180132049622582350599862054823501074649770505329549465077500374193077443613935573227806054637298997085661370225662214663452984712791571291143596668864656710207924922948406861041267335324421309297539394511615255978416055972156130021138687910877401051092959396879753614839919242071143971127901650486411845043422286612433775256863816977139590505094723117844852446826782526683047471837957058413263379810827634969556012023921655699409589166698327191716604249162700020315645485352957681661780817617355907748855808
```

- `realPow2_3057` · line 19 · unverified · axioms unavailable

```lean
private theorem realPow2_3057 : (2:ℝ)^3057 = 177295104839171083461288529458757762777312474864590308736007267831030387298495795463175538468417920143167912529143692548949906298661500461476528493413910900910403797598463149989137263518952991552741844659638727184897756364136477808470965099163254464488562279633934628074439262443178618761255227953464523661288245957017632593271068773808650518806380998792973335037698500048131945927015037188140569230699888127021967479443539886501148795533850664271012734713986319666492741046129956258860045157629011449251084619293588568409393669151268311068584006782072319257088409266846109271757767637887715992340673266421158701936684749264473625593789516709797329087961169904981882635475292429810067506625083959214291020566375344714097031759603921272817549606855405144983616786030114143679897818543472149538422909530197565036834024276091585536408804648320011026486878190819068641327305692129850966443065778897550708445956662428667215872
```

- `realPow10_1000` · line 22 · unverified · axioms unavailable

```lean
private theorem realPow10_1000 : (10:ℝ)^1000 = 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
```

- `realPow10_900` · line 25 · unverified · axioms unavailable

```lean
private theorem realPow10_900 : (10:ℝ)^900 = 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
```

- `piScaled900` · line 32 · unverified · axioms unavailable

```lean
private theorem piScaled900 :
    (673358381987543799095906823096396157043443250687511858251595816964004817322647658395422182089295694031080568983875887661953068277118227327607872692437530611589655596117484540492692206681459727202554126141883269720667931895588474085464177247847386322908023284779622037881439716018561453681716369527668385144445962660490015892741927445882076027279408904947954180286526705966658016535785089396151529773896749851884064975570034135329597557284365387271153662802379659885973879155546516637077559725227573627713244278215944249164621259371188299057792972015525811815091114531410250996804502296110142849923165809827952353514664134490252784727161706077009344855392453532309558920190844296560808407155077679196688981201320899781968321666354541850526607340337755067691827004201740259967962270287990661510174895567072898918680795831468577818877743836216934524796363184269905460335179154184617124504103186409736795975101119038694442973833991413329141122393224:ℝ) ≤ (2:ℝ)^3137 * Real.pi ∧
    (2:ℝ)^3137 * Real.pi ≤ 673358381987543799095906823096396157043443250687511858251595816964004817322647658395422182089295694031080568983875887661953068277118227327607872692437530611589655596117484540492692206681459727202554126141883269720667931895588474085464177247847386322908023284779622037881439716018561453681716369527668385144445962660490015892741927445882076027279408904947954180286526705966658016535785089396151529773896749851884064975570034135329597557284365387271153662802379659885973879155546516637077559725227573627713244278215944249164621259371188299057792972015525811815091114531410250996804502296110142849923165809827952353514664134490252784727161706077009344855392453532309558920190844296560808407155077679196688981201320899781968321666354541850526607340337755067691827004201740259967962270287990661510174895567072898918680795831468577818877743836216934524796363184269905460335179154184617124504103186409736795975101119038694442973833991413329141122416396
```

- `alphaBits900` · line 39 · unverified · axioms unavailable

```lean
private theorem alphaBits900 :
    (3*(2:ℝ)^6063+4493891578471118848624491602331049752369570417135371223351653341422222331098072562202577173164122181026859517459610290711472007415984981741807554154908355901762015841820448539542880600089841974492782355181086693301970685715114149828935308691351329494536350587050637615682519307575996846597840744130558924989355964427569587562046790378982055892992161979899211290423499997724659198070766269817843880656379881043107142453479334694325835247706225438698480479109834714569862575005305789549433646312720111041414676510199476407382171202592482887286873370007313580905975155689372515798776542153230928878903679809357942736185499542142519434806381297001036767133439681033079885677960949530293463317550962571920898211175754648236661263599181621924487278312079551201118624216712976071900821133035507617213115406070001568322081483287318292442282602837858463960043292991225156126235241630563370353945133278643308789705735682575847070023640085289380804829682466118618483789678678130915571830548639129719458512839185647190712164923430969874860689040923607257434813260181707770671713789562828672772353583199563057629732916274201735029935311332248199133066972920592826702235998117898073148694931147553335822639604884484673745746186949977923527941052927521587225901737715101949295726150795227290393064383882429297920820672685830360251671416432927251474040346085634919903707076732392089830574915139784532854567774980741515113275307986369762106184568222180873832925592531346452875953963278873801206837546492333351200596182926100027510326683372804899073919144001120569384927124558489612126349986665414591467745954357719102200155979295827165991085140979724435579979440428021039224858079517610958095131313907303504387785723817024733358885232765134355353305996967731500879165522716607326930582145233555752788853420003154549654154165097525894728107270)/(2*2^6063) ≤ α ∧
    α ≤ (3*(2:ℝ)^6063+4493891578471118848624491602331049752369570417135371223351653341422222331098072562202577173164122181026859517459610290711472007415984981741807554154908355901762015841820448539542880600089841974492782355181086693301970685715114149828935308691351329494536350587050637615682519307575996846597840744130558924989355964427569587562046790378982055892992161979899211290423499997724659198070766269817843880656379881043107142453479334694325835247706225438698480479109834714569862575005305789549433646312720111041414676510199476407382171202592482887286873370007313580905975155689372515798776542153230928878903679809357942736185499542142519434806381297001036767133439681033079885677960949530293463317550962571920898211175754648236661263599181621924487278312079551201118624216712976071900821133035507617213115406070001568322081483287318292442282602837858463960043292991225156126235241630563370353945133278643308789705735682575847070023640085289380804829682466118618483789678678130915571830548639129719458512839185647190712164923430969874860689040923607257434813260181707770671713789562828672772353583199563057629732916274201735029935311332248199133066972920592826702235998117898073148694931147553335822639604884484673745746186949977923527941052927521587225901737715101949295726150795227290393064383882429297920820672685830360251671416432927251474040346085634919903707076732392089830574915139784532854567774980741515113275307986369762106184568222180873832925592531346452875953963278873801206837546492333351200596182926100027510326683372804899073919144001120569384927124558489612126349986665414591467745954357719102200155979295827165991085140979724435579979440428021039224858079517610958095131313907303504387785723817024733358885232765134355353305996967731500879165522716607326930582145233555752788853420003154549654154165097525894728107270+1)/(2*2^6063)
```

- `interceptBits900` · line 50 · unverified · axioms unavailable

```lean
private theorem interceptBits900 :
    3*(11796086684767863554878952109879625278392846261461214152832939132226107850546640631069877922319905576307306612874326340922244432135777607620397728008307696414506895151303091361138149361123877618276992743997247897618481261023179688904264519479678137980849699547653824187825022342122858936114097083549811144012095408309866222452665090271146782017533915642429671989515427326665268159990721344418579552433698854915240613189266642499590754124835357476113060610731897013339897117064173431058401371264036093200156576940518677227283866382266519882930372838978806592494181365536747759337089600016702208558654817934721065456681618213392074928393025163294110397528690509834449636940054605630254301922467771502244056481149013139116234561244189316814668589722546436866317948985739418043528575890566049054282542489445977804456063808901405748086002743727997848354212278739221233768437583161758615402179279155882093943974217090337917035:ℝ)/(2*2^3057) ≤ c₀ ∧ c₀ ≤ 3*((11796086684767863554878952109879625278392846261461214152832939132226107850546640631069877922319905576307306612874326340922244432135777607620397728008307696414506895151303091361138149361123877618276992743997247897618481261023179688904264519479678137980849699547653824187825022342122858936114097083549811144012095408309866222452665090271146782017533915642429671989515427326665268159990721344418579552433698854915240613189266642499590754124835357476113060610731897013339897117064173431058401371264036093200156576940518677227283866382266519882930372838978806592494181365536747759337089600016702208558654817934721065456681618213392074928393025163294110397528690509834449636940054605630254301922467771502244056481149013139116234561244189316814668589722546436866317948985739418043528575890566049054282542489445977804456063808901405748086002743727997848354212278739221233768437583161758615402179279155882093943974217090337917035:ℝ)+1)/(2*2^3057)
```

- `floor_through_ten_pow_900` · line 61 · unverified · axioms unavailable

```lean
theorem floor_through_ten_pow_900 (n : ℕ) (hn : n ≤ 10^900) : a n = K n
```

### [`Increments.lean`](lean/unverified/Increments.lean)

**unverified (not standalone, imports `Exact.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Exact'

- `error_contracts` · line 6 · unverified · axioms unavailable

```lean
theorem error_contracts (k : ℕ) : 4*(upp (k+1)-Real.pi) < upp k-Real.pi
```

- `error_compounded` · line 23 · unverified · axioms unavailable

```lean
theorem error_compounded (k d : ℕ) :
    (4:ℝ)^d*(upp (k+d)-Real.pi) ≤ upp k-Real.pi
```

- `ceil_power` · line 32 · unverified · axioms unavailable

```lean
theorem ceil_power (d : ℕ) : (10:ℝ)^d ≤ (4:ℝ)^⌈(d:ℝ)*α⌉₊
```

- `upper_increment` · line 40 · unverified · axioms unavailable

```lean
theorem upper_increment (n d : ℕ) : a (n+d) ≤ a n + ⌈(d:ℝ)*α⌉₊
```

- `phase_add` · line 52 · unverified · axioms unavailable

```lean
theorem phase_add (n d : ℕ) :
    K n + ⌊(d:ℝ)*α⌋₊ ≤ K (n+d)
```

- `lower_increment_of_good` · line 60 · unverified · axioms unavailable

```lean
theorem lower_increment_of_good {n : ℕ} (h : a n = K n) (d : ℕ) :
    a n + ⌊(d:ℝ)*α⌋₊ ≤ a (n+d)
```

- `exceptional_lower_violation` · line 65 · unverified · axioms unavailable

```lean
theorem exceptional_lower_violation {n : ℕ} (he : a n ≠ K n) (N : ℕ) :
    ∃ d ≥ N, a (n+d) < a n + ⌊(d:ℝ)*α⌋₊
```

- `main_iff_lower_increments` · line 101 · unverified · axioms unavailable

```lean
theorem main_iff_lower_increments : (type_of% @OMA.S_oeis_a244644.main) ↔
    ∀ n d : ℕ, a n + ⌊(d:ℝ)*α⌋₊ ≤ a (n+d)
```

### [`Large10000.lean`](lean/unverified/Large10000.lean)

**unverified (not standalone, imports `Finite900.lean`, `RationalBlock.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RationalBlock'

- `largePi10000` · line 13 · unverified · axioms unavailable

```lean
private theorem largePi10000 : (lo10000:ℝ) ≤ (2:ℝ)^(33286+80)*Real.pi ∧
    (2:ℝ)^(33286+80)*Real.pi ≤ hi10000
```

- `largeAlpha10000` · line 19 · unverified · axioms unavailable

```lean
private theorem largeAlpha10000 : alphaCheck 66522
```

- `largeC10000` · line 23 · unverified · axioms unavailable

```lean
private theorem largeC10000 : cCheck 33286 lo10000 hi10000
```

- `largeFit10000` · line 27 · unverified · axioms unavailable

```lean
private theorem largeFit10000 :
    useQ 10020 (10^10000) sep10000 66522 33286 lo10000 hi10000
```

- `floor_through_ten_pow_10000` · line 30 · unverified · axioms unavailable

```lean
theorem floor_through_ten_pow_10000 (n : ℕ) (hn : n ≤ 10^10000) : a n = K n
```

### [`LocalBalance.lean`](lean/unverified/LocalBalance.lean)

**unverified (not standalone, imports `Block.lean`, `Increments.lean`, `Large10000.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Increments'

- `no_carry_of_lower_violation` · line 8 · unverified · axioms unavailable

```lean
theorem no_carry_of_lower_violation {n d : ℕ}
    (h : a (n+d) < a n+⌊(d:ℝ)*α⌋₊) :
    a n ≠ K n ∧ Int.fract ((d:ℝ)*α) < 1/(10:ℝ)^n
```

- `positive_rotation_lower` · line 29 · unverified · axioms unavailable

```lean
theorem positive_rotation_lower {d : ℕ} (hd : 0 < d) :
    1/(2*(5:ℝ)^d) < Int.fract ((d:ℝ)*α)
```

- `local_lower_increment` · line 90 · unverified · axioms unavailable

```lean
theorem local_lower_increment (n d : ℕ) (hd : d ≤ n) :
    a n+⌊(d:ℝ)*α⌋₊ ≤ a (n+d)
```

- `balanced_short_blocks` · line 104 · unverified · axioms unavailable

```lean
theorem balanced_short_blocks (n d : ℕ) (hd : d ≤ 10^10000) :
    a n+⌊(d:ℝ)*α⌋₊ ≤ a (n+d) ∧ a (n+d) ≤ a n+⌈(d:ℝ)*α⌉₊
```

### [`Machin.lean`](lean/unverified/Machin.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `atan_rounding` · line 11 · unverified · axioms unavailable

```lean
private theorem atan_rounding (S m : ℕ) (hm : 0 < m) (n : ℕ) :
    |(S:ℝ)*(∑ i ∈ Finset.range n, (-1:ℝ)^i * (1/(termDen m i:ℝ))) -
      (scaledAtan S m n:ℝ)| ≤ n
```

- `scaled_atan_bounds` · line 37 · unverified · axioms unavailable

```lean
theorem scaled_atan_bounds (S m k : ℕ) (hm : 1 < m)
    (tail : S ≤ termDen m (2*k)) :
    (scaledAtan S m (2*k):ℝ) - (2*k:ℕ) ≤ S*Real.arctan (m:ℝ)⁻¹ ∧
    (S:ℝ)*Real.arctan (m:ℝ)⁻¹ ≤ (scaledAtan S m (2*k):ℝ) + (2*k:ℕ)+1
```

- `machin_bounds` · line 67 · unverified · axioms unavailable

```lean
theorem machin_bounds (s k l : ℕ) (L U : ℤ)
    (check : s ≤ termDen 5 (2*k) ∧ s ≤ termDen 239 (2*l) ∧
      L ≤ 16*(scaledAtan s 5 (2*k)-2*k)-4*(scaledAtan s 239 (2*l)+2*l+1) ∧
      16*(scaledAtan s 5 (2*k)+2*k+1)-4*(scaledAtan s 239 (2*l)-2*l) ≤ U) :
    (L:ℝ) ≤ s*Real.pi ∧ (s:ℝ)*Real.pi ≤ U
```

### [`Names.lean`](lean/unverified/Names.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`Perturb.lean`](lean/unverified/Perturb.lean)

**unverified (not standalone, imports `Radical.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Radical'

- `transition_at_index` · line 5 · unverified · axioms unavailable

```lean
theorem transition_at_index (n : ℕ) :
    transition n (K n) = Real.pi * Real.exp (((K n:ℝ)+1-((n:ℝ)*α+c₀))*Real.log 4 / 3)
```

- `arbitrarily_close_transitions` · line 22 · unverified · axioms unavailable

```lean
theorem arbitrarily_close_transitions {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, Real.pi < transition n (K n) ∧ transition n (K n) < Real.pi + ε
```

- `rational_perturbation` · line 44 · unverified · axioms unavailable

```lean
theorem rational_perturbation {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ (n k : ℕ) (r : ℚ), N ≤ n ∧ Real.pi < (r:ℝ) ∧ (r:ℝ) < Real.pi+ε ∧
      0 < (4:ℝ)^k-(r:ℝ)^3/108*10^n ∧ (4:ℝ)^k-(r:ℝ)^3/108*10^n < (r:ℝ)^2/90
```

### [`PiSource.lean`](lean/unverified/PiSource.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `rat_of_fixed` · line 12 · unverified · axioms unavailable

```lean
lemma rat_of_fixed (x : K) (h : ∀ σ : K ≃ₐ[ℚ] K, σ x = x) : ∃ q : ℚ, (x : ℂ) = q
```

- `image_eq` · line 22 · unverified · axioms unavailable

```lean
lemma image_eq (σ : K ≃ₐ[ℚ] K) : R.image σ = R
```

- `MK_inv` · line 34 · unverified · axioms unavailable

```lean
lemma MK_inv (σ : K ≃ₐ[ℚ] K) : (MK K R).map σ = MK K R
```

- `coeff_rat` · line 62 · unverified · axioms unavailable

```lean
lemma coeff_rat (n : ℕ) :
    ∃ q : ℚ, (((MK K R).map (fun s => X - C s)).prod.coeff n : ℂ) = q
```

- `sum_rat` · line 77 · unverified · axioms unavailable

```lean
lemma sum_rat (h : ℤ[X]) :
    ∃ q : ℚ, (((MK K R).map (fun s => aeval s h)).sum : ℂ) = q
```

- `int_of_rat_integral` · line 91 · unverified · axioms unavailable

```lean
lemma int_of_rat_integral (c : ℂ) (q : ℚ) (hq : c = q) (hi : IsIntegral ℤ c) :
    ∃ z : ℤ, c = z
```

- `norm_sum_le` · line 101 · unverified · axioms unavailable

```lean
lemma norm_sum_le (M : Multiset ℂ) (g : ℂ → ℂ) (b : ℝ) (h : ∀ r ∈ M, ‖g r‖ ≤ b) :
    ‖(M.map g).sum‖ ≤ M.card * b
```

- `prod_integral` · line 113 · unverified · axioms unavailable

```lean
lemma prod_integral (N : ℂ) (hN : IsIntegral ℤ N) (M : Multiset ℂ)
    (h : ∀ r ∈ M, IsIntegral ℤ (N * r)) :
    (M.map (fun r => C N * X - C (N * r))).prod ∈
      Polynomial.liftsRing (algebraMap (integralClosure ℤ ℂ) ℂ)
```

- `key` · line 137 · unverified · axioms unavailable

```lean
theorem key (M : Multiset ℂ) (k : ℕ) (hk : 0 < k) (N : ℤ) (hN : N ≠ 0)
    (hM0 : ∀ r ∈ M, r ≠ 0)
    (hint : ∀ r ∈ M, IsIntegral ℤ ((N : ℂ) * r))
    (hcoeff : ∀ n, ∃ q : ℚ, ((M.map (fun r => X - C r)).prod.coeff n) = (q : ℂ))
    (hsum : ∀ h : ℤ[X], ∃ q : ℚ, (M.map (fun r => aeval r h)).sum = q)
    (hexp : (M.map Complex.exp).sum = -k) : False
```

- `pi_transcendental` · line 297 · unverified · axioms unavailable

```lean
theorem pi_transcendental : Transcendental ℚ ((Real.pi : ℝ) : ℂ)
```

### [`Prefix.lean`](lean/unverified/Prefix.lean)

**unverified (not standalone, imports `Core.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Core'

- `small_prefix` · line 13 · unverified · axioms unavailable

```lean
theorem small_prefix (n : ℕ) (hn : n < 1001) : a n = K n
```

### [`Probe.lean`](lean/unverified/Probe.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`Radical.lean`](lean/unverified/Radical.lean)

**unverified (not standalone, imports `Smooth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Smooth'

- `transition_pos` · line 9 · unverified · axioms unavailable

```lean
theorem transition_pos (n k : ℕ) : 0 < transition n k
```

- `transition_cube` · line 13 · unverified · axioms unavailable

```lean
theorem transition_cube (n k : ℕ) :
    transition n k ^ 3 = 108 * (4:ℝ)^k / 10^n
```

- `transition_above_iff` · line 22 · unverified · axioms unavailable

```lean
theorem transition_above_iff (n k : ℕ) :
    Real.pi < transition n k ↔ A*10^n < (4:ℝ)^k
```

- `good_of_transition` · line 33 · unverified · axioms unavailable

```lean
theorem good_of_transition {n k : ℕ} (h : Real.pi + (2/5)/(10:ℝ)^n ≤ transition n k) :
    Good n k
```

- `exceptional_radical` · line 63 · unverified · axioms unavailable

```lean
theorem exceptional_radical {n : ℕ} (he : a n ≠ K n) :
    0 < transition n (K n) - Real.pi ∧
      transition n (K n) - Real.pi < (2/5)/(10:ℝ)^n
```

- `disproof_of_radical` · line 70 · unverified · axioms unavailable

```lean
theorem disproof_of_radical {n k : ℕ} (hl : Real.pi < transition n k)
    (hu : transition n k ≤ Real.pi + (2/5)/(10:ℝ)^n - (3/50)/((10:ℝ)^n)^2) :
    ¬ (type_of% @OMA.S_oeis_a244644.main)
```

### [`RationalBlock.lean`](lean/unverified/RationalBlock.lean)

**unverified (not standalone, imports `Block.lean`, `Dyadic.lean`, `Machin.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Block'

- `rational_block` · line 16 · unverified · axioms unavailable

```lean
theorem rational_block (N M q : ℕ) (p r : ℤ) (al au cl cu : ℚ)
    (aL : (al:ℝ) ≤ α) (aU : α ≤ (au:ℝ)) (cL : (cl:ℝ) ≤ c₀) (cU : c₀ ≤ (cu:ℝ))
    (check : fitsBlock N M q p r al au cl cu) :
    ∀ n, N ≤ n → n ≤ M → a n = K n
```

- `al_au` · line 41 · unverified · axioms unavailable

```lean
theorem al_au (k : ℕ) (hc : alphaCheck k) : ((alVal k:ℚ):ℝ) ≤ α ∧ α ≤ ((auVal k:ℚ):ℝ)
```

- `cl_cu` · line 54 · unverified · axioms unavailable

```lean
theorem cl_cu (k L U : ℕ) (hπ : (L:ℝ) ≤ (2:ℝ)^(k+80)*Real.pi ∧
    (2:ℝ)^(k+80)*Real.pi ≤ U) (hc : cCheck k L U) :
    ((clVal k L U:ℚ):ℝ) ≤ c₀ ∧ c₀ ≤ ((cuVal k L U:ℚ):ℝ)
```

- `block_by_q` · line 70 · unverified · axioms unavailable

```lean
theorem block_by_q (N M q ka kc L U : ℕ)
    (hπ : (L:ℝ) ≤ (2:ℝ)^(kc+80)*Real.pi ∧ (2:ℝ)^(kc+80)*Real.pi ≤ U)
    (ha : alphaCheck ka) (hc : cCheck kc L U) (hb : useQ N M q ka kc L U) :
    ∀ n, N ≤ n → n ≤ M → a n = K n
```

### [`RationalWitness.lean`](lean/unverified/RationalWitness.lean)

**unverified (not standalone, imports `Algebraic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Algebraic'

- `doubled_lt` · line 10 · unverified · axioms unavailable

```lean
private theorem doubled_lt {x y : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (g0 : 0 ≤ y) (g1 : y < 1) :
    2*x/(1-x^2) < 2*y/(1-y^2) ↔ x < y
```

- `slopeTest_iff` · line 24 · unverified · axioms unavailable

```lean
theorem slopeTest_iff (k : ℕ) (x : ℚ) (hx : 0 < x) :
    slopeTest k x = true ↔ (x:ℝ) < Real.tan (Real.pi/(6*2^k))
```

- `belowPolygon_iff` · line 72 · unverified · axioms unavailable

```lean
theorem belowPolygon_iff (k : ℕ) (q : ℚ) (hq : 0<q) :
    belowPolygon k q = true ↔ (q:ℝ) < upp k
```

- `false_iff_rational_witness` · line 86 · unverified · axioms unavailable

```lean
theorem false_iff_rational_witness : (¬ (type_of% @OMA.S_oeis_a244644.main)) ↔
    ∃ (n k l : ℕ) (q : ℚ), rationalWitness n k l q
```

### [`Recurrent.lean`](lean/unverified/Recurrent.lean)

**unverified (not standalone, imports `LocalBalance.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LocalBalance'

- `repeat_K` · line 6 · unverified · axioms unavailable

```lean
theorem repeat_K (n d N : ℕ) : ∃ m ≥ N, ∀ j ≤ d, K (m+j) + K n = K (n+j)+K m
```

- `main_iff_recurrence` · line 41 · unverified · axioms unavailable

```lean
theorem main_iff_recurrence : (type_of% @OMA.S_oeis_a244644.main) ↔ BlocksRecur
```

### [`Rotation.lean`](lean/unverified/Rotation.lean)

**unverified (not standalone, imports `Core.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Core'

- `alpha_pos` · line 5 · unverified · axioms unavailable

```lean
theorem alpha_pos : 0 < α
```

- `alpha_irrational` · line 7 · unverified · axioms unavailable

```lean
theorem alpha_irrational : Irrational α
```

- `visit_open_interval` · line 27 · unverified · axioms unavailable

```lean
theorem visit_open_interval (N : ℕ) (t l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l < u) :
    ∃ n ≥ N, Int.fract ((n:ℝ)*α+t) ∈ Set.Ioo l u
```

### [`Smooth.lean`](lean/unverified/Smooth.lean)

**unverified (not standalone, imports `Unique.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Unique'

- `one_le_alpha` · line 6 · unverified · axioms unavailable

```lean
theorem one_le_alpha : 1 ≤ α
```

- `le_index` · line 10 · unverified · axioms unavailable

```lean
theorem le_index (n : ℕ) : n ≤ K n
```

- `index_add_lower` · line 14 · unverified · axioms unavailable

```lean
theorem index_add_lower (n d : ℕ) : K n+d ≤ K (n+d)
```

- `mExp_add` · line 21 · unverified · axioms unavailable

```lean
theorem mExp_add (n : ℕ) : mExp n+n = 2*K n
```

- `mExp_mono` · line 23 · unverified · axioms unavailable

```lean
theorem mExp_mono : Monotone mExp
```

- `power_factor` · line 29 · unverified · axioms unavailable

```lean
theorem power_factor (n : ℕ) : (4:ℝ)^(K n) = 2^(mExp n)*(2:ℝ)^n
```

- `smooth_window` · line 32 · unverified · axioms unavailable

```lean
theorem smooth_window {n : ℕ} (he : a n ≠ K n) :
    0 < (2:ℝ)^(mExp n)-A*5^n ∧ (2:ℝ)^(mExp n)-A*5^n < 1/(9*2^n)
```

- `transition_necessary` · line 46 · unverified · axioms unavailable

```lean
theorem transition_necessary (h : type_of% @OMA.S_oeis_a244644.main)
    (n k : ℕ) (hk : A*10^n < (4:ℝ)^k) : b < (4:ℝ)^k - A*10^n
```

### [`Spacing.lean`](lean/unverified/Spacing.lean)

**unverified (not standalone, imports `Smooth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Smooth'

- `exception_spacing` · line 6 · unverified · axioms unavailable

```lean
theorem exception_spacing {n d : ℕ} (hd : 0 < d) (he : a n ≠ K n) (he' : a (n+d) ≠ K (n+d)) :
    9*(4:ℝ)^(K n) < 5^d
```

- `double_lt_next_exception` · line 43 · unverified · axioms unavailable

```lean
theorem double_lt_next_exception {n d : ℕ} (hd : 0 < d)
    (he : a n ≠ K n) (he' : a (n+d) ≠ K (n+d)) : 2*n < n+d
```

### [`Tail10000.lean`](lean/unverified/Tail10000.lean)

**unverified (not standalone, imports `Exact.lean`, `Large10000.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Exact'

- `main_iff_remaining_crossings` · line 7 · unverified · axioms unavailable

```lean
theorem main_iff_remaining_crossings : (type_of% @OMA.S_oeis_a244644.main) ↔
    ∀ n : ℕ, 10^10000 < n → cutoff (K n) < (4:ℝ)^(K n)-A*10^n
```

### [`Unique.lean`](lean/unverified/Unique.lean)

**unverified (not standalone, imports `Rotation.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rotation'

- `intercept_pos` · line 7 · unverified · axioms unavailable

```lean
theorem intercept_pos : 0 < c₀
```

- `phase_nonneg` · line 9 · unverified · axioms unavailable

```lean
theorem phase_nonneg (n : ℕ) : 0 ≤ (n:ℝ)*α+c₀
```

- `phase_sub` · line 12 · unverified · axioms unavailable

```lean
theorem phase_sub (n : ℕ) : (n:ℝ)*α+c₀-(K n:ℝ) = Int.fract ((n:ℝ)*α+c₀)
```

- `phase_power` · line 17 · unverified · axioms unavailable

```lean
theorem phase_power (n : ℕ) : (4:ℝ)^((n:ℝ)*α+c₀-1) = A*10^n
```

- `count_eq_away` · line 28 · unverified · axioms unavailable

```lean
theorem count_eq_away {u : ℝ} (hu : u < 1) :
    ∃ N : ℕ, ∀ n ≥ N, Int.fract ((n:ℝ)*α+c₀) ≤ u → a n = K n
```

- `intercept_unique` · line 46 · unverified · axioms unavailable

```lean
theorem intercept_unique {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ n : ℕ, a n = ⌊(n:ℝ)*α+c⌋₊) : c = c₀
```

- `main_iff_all_good` · line 70 · unverified · axioms unavailable

```lean
theorem main_iff_all_good : (type_of% @OMA.S_oeis_a244644.main) ↔ ∀ n, Good n (K n)
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.R_oeis_a244644_R1.harmonic_half` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.harmonic_half {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hlt : 2 * t < Real.pi / 2) :
  2 * (s * Real.tan (2 * t)) * (s * Real.sin (2 * t)) / (s * Real.tan (2 * t) + s * Real.sin (2 * t)) =
    2 * s * Real.tan t
```

- `OMA.R_oeis_a244644_R1.geometric_half` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.geometric_half {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hlt : 2 * t < Real.pi / 2) :
  √(2 * s * Real.tan t * (s * Real.sin (2 * t))) = 2 * s * Real.sin t
```

- `OMA.R_oeis_a244644_R1.polygon_formula` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.polygon_formula (k : ℕ) :
  OMA.S_oeis_a244644.pairSeq k =
    (6 * 2 ^ k * Real.tan (Real.pi / (6 * 2 ^ k)), 6 * 2 ^ k * Real.sin (Real.pi / (6 * 2 ^ k)))
```

- `OMA.R_oeis_a244644_R1.residual` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.residual (c t : ℝ) (h : 1 - c * t ^ 2 ≠ 0) :
  (1 - c * t ^ 2) ^ 2 *
      (1 + (t + t ^ 3 / (3 * (1 - c * t ^ 2))) ^ 2 - deriv (fun u => u + u ^ 3 / (3 * (1 - c * u ^ 2))) t) =
    t ^ 4 * ((3 * c - 1) ^ 2 * t ^ 2 - 15 * c + 6) / 9
```

- `OMA.R_oeis_a244644_R1.lower_residual_positive` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.lower_residual_positive (t : ℝ) (ht : 0 < t) :
  0 < t ^ 4 * ((3 * (2 / 5) - 1) ^ 2 * t ^ 2 - 15 * (2 / 5) + 6) / 9
```

- `OMA.R_oeis_a244644_R1.upper_residual_negative` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.upper_residual_negative (x t : ℝ) (ht : 0 < t) (htx : t ≤ x) (hx : x ≤ Real.pi / 6) :
  t ^ 4 * ((3 * (2 / 5 + x ^ 2 / 350) - 1) ^ 2 * t ^ 2 - 15 * (2 / 5 + x ^ 2 / 350) + 6) / 9 < 0
```

- `OMA.R_oeis_a244644_R1.denom_pos` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.denom_pos {x t c : ℝ} (hx : x ≤ Real.pi / 6) (ht : t ∈ Set.Icc 0 x)
  (hc : c ≤ 2 / 5 + x ^ 2 / 350) : 0 < 1 - c * t ^ 2
```

- `OMA.R_oeis_a244644_R1.endpoint_slope` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.endpoint_slope {x c : ℝ} (hx : 0 < x) (hpi : x ≤ Real.pi / 6) (hc : c ≤ 2 / 5 + x ^ 2 / 350) :
  ∃ t ∈ Set.Ioo 0 x,
    deriv (fun u => u + u ^ 3 / (3 * (1 - c * u ^ 2))) t / (1 + (t + t ^ 3 / (3 * (1 - c * t ^ 2))) ^ 2) =
      Real.arctan (x + x ^ 3 / (3 * (1 - c * x ^ 2))) / x
```

- `OMA.R_oeis_a244644_R1.tangent_envelope` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.tangent_envelope {x : ℝ} (hx : 0 < x) (hpi : x ≤ Real.pi / 6) :
  x + x ^ 3 / (3 * (1 - 2 / 5 * x ^ 2)) < Real.tan x ∧
    Real.tan x < x + x ^ 3 / (3 * (1 - (2 / 5 + x ^ 2 / 350) * x ^ 2))
```

- `OMA.R_oeis_a244644_R1.model_scaled` · line 138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.model_scaled {s x z c : ℝ} (hx : s * x = Real.pi) (hz : z * x ^ 2 = Real.pi ^ 2 / 36)
  (hd : 1 - c * x ^ 2 ≠ 0) :
  (s * (x + x ^ 3 / (3 * (1 - c * x ^ 2))) - Real.pi) * (z - c * (Real.pi ^ 2 / 36)) = Real.pi ^ 3 / 108
```

- `OMA.R_oeis_a244644_R1.error_products` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.error_products (k : ℕ) :
  Real.pi ^ 3 / 108 < (OMA.S_oeis_a244644.upp k - Real.pi) * (4 ^ k - Real.pi ^ 2 / 90) ∧
    (OMA.S_oeis_a244644.upp k - Real.pi) * (4 ^ k - Real.pi ^ 2 / 90 - (Real.pi ^ 2 / 36) ^ 2 / (350 * 4 ^ k)) <
        Real.pi ^ 3 / 108 ∧
      0 < OMA.S_oeis_a244644.upp k - Real.pi
```

- `OMA.R_oeis_a244644_R1.intercept_interval` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.intercept_interval :
  8554e-5 ≤ 3 * Real.log (Real.pi / 3) / Real.log 4 ∧ 3 * Real.log (Real.pi / 3) / Real.log 4 ≤ 0.10264
```

- `OMA.R_oeis_a244644_R1.floor_bracket` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a244644_R1.floor_bracket (n : ℕ) :
  have c := 3 * Real.log (Real.pi / 3) / Real.log 4;
  have k := ⌊↑n * Real.log 10 / Real.log 4 + c⌋₊;
  4 ^ k ≤ 4 * (Real.pi ^ 3 / 108) * 10 ^ n ∧ Real.pi ^ 3 / 108 * 10 ^ n < 4 ^ k
```

- `ArchimedesCount.bracket` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.bracket (n : ℕ) :
  4 ^ ArchimedesCount.K n ≤ 4 * ArchimedesCount.A * 10 ^ n ∧ ArchimedesCount.A * 10 ^ n < 4 ^ ArchimedesCount.K n
```

- `ArchimedesCount.margin_lt` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.margin_lt (k : ℕ) : ArchimedesCount.b + ArchimedesCount.D / 4 ^ k < 1 / 9
```

- `ArchimedesCount.good_of_margin` · line 274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.good_of_margin {n k : ℕ}
  (h : ArchimedesCount.A * 10 ^ n ≤ 4 ^ k - ArchimedesCount.b - ArchimedesCount.D / 4 ^ k) : ArchimedesCount.Good n k
```

- `ArchimedesCount.gap_of_good` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.gap_of_good {n k : ℕ} (h : ArchimedesCount.Good n k) :
  ArchimedesCount.b < 4 ^ k - ArchimedesCount.A * 10 ^ n
```

- `ArchimedesCount.succ_good` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.succ_good (n : ℕ) : ArchimedesCount.Good n (ArchimedesCount.K n + 1)
```

- `ArchimedesCount.first_good` · line 300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.first_good (n : ℕ) : ArchimedesCount.Good n (OMA.S_oeis_a244644.a n)
```

- `ArchimedesCount.floor_le_count` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.floor_le_count (n : ℕ) : ArchimedesCount.K n ≤ OMA.S_oeis_a244644.a n
```

- `ArchimedesCount.count_le_succ` · line 310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.count_le_succ (n : ℕ) : OMA.S_oeis_a244644.a n ≤ ArchimedesCount.K n + 1
```

- `ArchimedesCount.floor_or_succ` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.floor_or_succ (n : ℕ) :
  OMA.S_oeis_a244644.a n = ArchimedesCount.K n ∨ OMA.S_oeis_a244644.a n = ArchimedesCount.K n + 1
```

- `ArchimedesCount.count_eq_iff_good` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.count_eq_iff_good (n : ℕ) :
  OMA.S_oeis_a244644.a n = ArchimedesCount.K n ↔ ArchimedesCount.Good n (ArchimedesCount.K n)
```

- `ArchimedesCount.exceptional_window` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.exceptional_window {n : ℕ} (h : OMA.S_oeis_a244644.a n ≠ ArchimedesCount.K n) :
  0 < 4 ^ ArchimedesCount.K n - ArchimedesCount.A * 10 ^ n ∧
    4 ^ ArchimedesCount.K n - ArchimedesCount.A * 10 ^ n <
      ArchimedesCount.b + ArchimedesCount.D / 4 ^ ArchimedesCount.K n
```

- `ArchimedesCount.alpha_pos` · line 330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.alpha_pos : 0 < ArchimedesCount.α
```

- `ArchimedesCount.alpha_irrational` · line 332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.alpha_irrational : Irrational ArchimedesCount.α
```

- `ArchimedesCount.visit_open_interval` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.visit_open_interval (N : ℕ) (t l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l < u) :
  ∃ n ≥ N, Int.fract (↑n * ArchimedesCount.α + t) ∈ Set.Ioo l u
```

- `ArchimedesCount.intercept_pos` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.intercept_pos : 0 < ArchimedesCount.c₀
```

- `ArchimedesCount.phase_nonneg` · line 382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.phase_nonneg (n : ℕ) : 0 ≤ ↑n * ArchimedesCount.α + ArchimedesCount.c₀
```

- `ArchimedesCount.phase_sub` · line 385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.phase_sub (n : ℕ) :
  ↑n * ArchimedesCount.α + ArchimedesCount.c₀ - ↑(ArchimedesCount.K n) =
    Int.fract (↑n * ArchimedesCount.α + ArchimedesCount.c₀)
```

- `ArchimedesCount.phase_power` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.phase_power (n : ℕ) : 4 ^ (↑n * ArchimedesCount.α + ArchimedesCount.c₀ - 1) = ArchimedesCount.A * 10 ^ n
```

- `ArchimedesCount.count_eq_away` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.count_eq_away {u : ℝ} (hu : u < 1) :
  ∃ N,
    ∀ n ≥ N, Int.fract (↑n * ArchimedesCount.α + ArchimedesCount.c₀) ≤ u → OMA.S_oeis_a244644.a n = ArchimedesCount.K n
```

- `ArchimedesCount.intercept_unique` · line 419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.intercept_unique {c : ℝ} (hc : 0 ≤ c)
  (ha : ∀ (n : ℕ), OMA.S_oeis_a244644.a n = ⌊↑n * ArchimedesCount.α + c⌋₊) : c = ArchimedesCount.c₀
```

- `ArchimedesCount.main_iff_all_good` · line 443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.main_iff_all_good :
  (∃ c, 8554e-5 ≤ c ∧ c ≤ 0.10264 ∧ ∀ (n : ℕ), OMA.S_oeis_a244644.a n = ⌊↑n * Real.log 10 / Real.log 4 + c⌋₊) ↔
    ∀ (n : ℕ), ArchimedesCount.Good n (ArchimedesCount.K n)
```

- `ArchimedesCount.exceptional_phase` · line 459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.exceptional_phase {n : ℕ} (h : OMA.S_oeis_a244644.a n ≠ ArchimedesCount.K n) :
  0 < ↑(ArchimedesCount.K n) + 1 - (↑n * ArchimedesCount.α + ArchimedesCount.c₀) ∧
    ↑(ArchimedesCount.K n) + 1 - (↑n * ArchimedesCount.α + ArchimedesCount.c₀) < 1 / 10 ^ n
```

- `ArchimedesCount.block_of_approx` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.block_of_approx (N M q : ℕ) (p r : ℤ) (ε s : ℝ) (hε : 0 ≤ ε) (hα : |↑q * ArchimedesCount.α - ↑p| ≤ ε)
  (hl : ↑r + s < ↑q * ArchimedesCount.c₀) (hu : ↑q * ArchimedesCount.c₀ < ↑r + 1 - s)
  (hbudget : ↑q / 10 ^ N + ↑M * ε ≤ s) (n : ℕ) : N ≤ n → n ≤ M → OMA.S_oeis_a244644.a n = ArchimedesCount.K n
```

- `ArchimedesCount.small_prefix` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.small_prefix (n : ℕ) (hn : n < 1001) : OMA.S_oeis_a244644.a n = ArchimedesCount.K n
```

- `ArchimedesCount.log_invariant` · line 574 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.log_invariant {M L U : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 < x) (hL : ↑L ≤ ↑M * x) (hU : ↑M * x ≤ ↑U)
  (k : ℕ) :
  have s := ArchimedesCount.logRun M L U k;
  ∃ y, 0 < y ∧ ↑s.lower ≤ ↑M * y ∧ ↑M * y ≤ ↑s.upper ∧ 2 ^ k * Real.log x = ↑s.bits * Real.log 2 + Real.log y
```

- `ArchimedesCount.logRun_bounds` · line 615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.logRun_bounds {M L U k v : ℕ} {x : ℝ} (hM : 0 < M) (hx : 0 < x) (hL : ↑L ≤ ↑M * x) (hU : ↑M * x ≤ ↑U)
  (check :
    have s := ArchimedesCount.logRun M L U k;
    s.bits = v ∧ M ≤ s.lower ∧ s.upper ≤ 2 * M) :
  ↑v * Real.log 2 ≤ 2 ^ k * Real.log x ∧ 2 ^ k * Real.log x ≤ (↑v + 1) * Real.log 2
```

- `ArchimedesCount.atan_rounding` · line 641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.atan_rounding (S m : ℕ) (hm : 0 < m) (n : ℕ) :
  |↑S * ∑ i ∈ Finset.range n, (-1) ^ i * (1 / ↑(ArchimedesCount.termDen m i)) - ↑(ArchimedesCount.scaledAtan S m n)| ≤
    ↑n
```

- `ArchimedesCount.scaled_atan_bounds` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.scaled_atan_bounds (S m k : ℕ) (hm : 1 < m) (tail : S ≤ ArchimedesCount.termDen m (2 * k)) :
  ↑(ArchimedesCount.scaledAtan S m (2 * k)) - ↑(2 * k) ≤ ↑S * Real.arctan (↑m)⁻¹ ∧
    ↑S * Real.arctan (↑m)⁻¹ ≤ ↑(ArchimedesCount.scaledAtan S m (2 * k)) + ↑(2 * k) + 1
```

- `ArchimedesCount.machin_bounds` · line 697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.machin_bounds (s k l : ℕ) (L U : ℤ)
  (check :
    s ≤ ArchimedesCount.termDen 5 (2 * k) ∧
      s ≤ ArchimedesCount.termDen 239 (2 * l) ∧
        L ≤
            16 * (ArchimedesCount.scaledAtan s 5 (2 * k) - 2 * ↑k) -
              4 * (ArchimedesCount.scaledAtan s 239 (2 * l) + 2 * ↑l + 1) ∧
          16 * (ArchimedesCount.scaledAtan s 5 (2 * k) + 2 * ↑k + 1) -
              4 * (ArchimedesCount.scaledAtan s 239 (2 * l) - 2 * ↑l) ≤
            U) :
  ↑L ≤ ↑s * Real.pi ∧ ↑s * Real.pi ≤ ↑U
```

- `ArchimedesCount.alpha_dyadic` · line 716 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.alpha_dyadic {k v : ℕ} (lo : ↑v * Real.log 2 ≤ 2 ^ k * Real.log (5 / 4))
  (hi : 2 ^ k * Real.log (5 / 4) ≤ (↑v + 1) * Real.log 2) :
  (3 * 2 ^ k + ↑v) / (2 * 2 ^ k) ≤ ArchimedesCount.α ∧ ArchimedesCount.α ≤ (3 * 2 ^ k + ↑v + 1) / (2 * 2 ^ k)
```

- `ArchimedesCount.intercept_dyadic` · line 737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.intercept_dyadic {k v : ℕ} (lo : ↑v * Real.log 2 ≤ 2 ^ k * Real.log (Real.pi / 3))
  (hi : 2 ^ k * Real.log (Real.pi / 3) ≤ (↑v + 1) * Real.log 2) :
  3 * ↑v / (2 * 2 ^ k) ≤ ArchimedesCount.c₀ ∧ ArchimedesCount.c₀ ≤ 3 * (↑v + 1) / (2 * 2 ^ k)
```

- `ArchimedesCount.realPow2_6141` · line 759 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.realPow2_6141 :
  2 ^ 6141 =
    4218940227679820148113896811085330059685306586326692973748389388558312547308426655206288727969989401826693286885794016889650759077587850651723303728407648811911901215629526857680569030658875235555291417057980147957378644573397304880593881446256797025472042762138862205014915989751542178039169489919954956570983972660846158838878338644669115543597189446814072400928765620093127214226434454195045218280028921523373454160236250496890564676304529093973256657253863031123723042921697502553633049965497703651254960774976502132495255111768206201642737421682248767013765504135283555662469901783819627587229680591203558805694199672929404058232265541484911365337122527841958416549195152039037577873728603706070854922070718487159229531251096612445298770023731539835397062472309431191862162768885431066911045891699024805551280501612883827442309502890135876477700340891292757795036586774614378844184446380898452697209716751996382660783280097000024970182433930617557911636706650262341169707358391875504013824934413452292053648477779916857954583607542189509503127975940541109895267768725644266022437925673838874296722937743526466340357544979718761291909076980988480890508642649916840282756941797212381797671357667167183946818558592999082559471878571535033499266963124229419497211930329429118274195227627136217078422383891435491335566577869049862214436418117777021243067601418328511177732960492240057124609169238598152573840314823238638325726441514654867709918323498016545869736419722719974402504322646684184965779462540191186942472055086580569785558668608833881999498400382841315659549503370364589794828730690069561894064199733865997848221834366220634060643710307849301115765908452007577990421354919882304355826312691519277641203008291962283256371985349019494375744307512427484642343249056692800249208396061771030715262100134474288624040948576190030556649647767552
```

- `ArchimedesCount.realPow2_6143` · line 762 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.realPow2_6143 :
  2 ^ 6143 =
    16875760910719280592455587244341320238741226345306771894993557554233250189233706620825154911879957607306773147543176067558603036310351402606893214913630595247647604862518107430722276122635500942221165668231920591829514578293589219522375525785027188101888171048555448820059663959006168712156677959679819826283935890643384635355513354578676462174388757787256289603715062480372508856905737816780180873120115686093493816640945001987562258705218116375893026629015452124494892171686790010214532199861990814605019843099906008529981020447072824806570949686728995068055062016541134222649879607135278510348918722364814235222776798691717616232929062165939645461348490111367833666196780608156150311494914414824283419688282873948636918125004386449781195080094926159341588249889237724767448651075541724267644183566796099222205122006451535309769238011560543505910801363565171031180146347098457515376737785523593810788838867007985530643133120388000099880729735722470231646546826601049364678829433567502016055299737653809168214593911119667431818334430168758038012511903762164439581071074902577064089751702695355497186891750974105865361430179918875045167636307923953923562034570599667361131027767188849527190685430668668735787274234371996330237887514286140133997067852496917677988847721317716473096780910508544868313689535565741965342266311476199448857745672471108084972270405673314044710931841968960228498436676954392610295361259292954553302905766058619470839673293992066183478945678890879897610017290586736739863117850160764747769888220346322279142234674435335527997993601531365262638198013481458359179314922760278247576256798935463991392887337464882536242574841231397204463063633808030311961685419679529217423305250766077110564812033167849133025487941396077977502977230049709938569372996226771200996833584247084122861048400537897154496163794304760122226598591070208
```

- `ArchimedesCount.realPow2_6063` · line 765 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.realPow2_6063 :
  2 ^ 6063 =
    13959302247427214698808025395487995643673121116653256228781477497961523623928855818793459583278414686866479110116305319728588327592225267188364019293023177112115723506582482691713996770858642043284731810950164865736110000619350990668602075887115933354314478535505667936375428183872880105118108298500512684659715332701123561444945412610368597495925389924406556266597967502579372095117317680033834901249434328336244287147343856396532004445245733381487097284504236080392107282897171787925130271625269703503427196646813601012667430759398180074354436421029485858945721134735502679214597301020870381859868557539264927531151012026841707296987740744227854221583106081025759795176373243336314162638414198142845893093237331115124286145088180974263727225373209560815475294842030123820902640328188032345234527076769138867487066386057671609987262255096365055534627727910679995924288457139930086665853422747657140308811488591864619423344191529883368002681574900533337188781825138839126327656926222540811879377257915085653554172904343415672293031106378431758305946749046408880256722555537980394815359948584411932546078369880542950886241390147181257853357297725715991667602252610722750985020703630359652651161299773584948057166813392274702227336369313619102203646217950825930820611860248490739475613111655415303785005265105542880376778180132049622582350599862054823501074649770505329549465077500374193077443613935573227806054637298997085661370225662214663452984712791571291143596668864656710207924922948406861041267335324421309297539394511615255978416055972156130021138687910877401051092959396879753614839919242071143971127901650486411845043422286612433775256863816977139590505094723117844852446826782526683047471837957058413263379810827634969556012023921655699409589166698327191716604249162700020315645485352957681661780817617355907748855808
```

- `ArchimedesCount.realPow2_3057` · line 768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.realPow2_3057 :
  2 ^ 3057 =
    177295104839171083461288529458757762777312474864590308736007267831030387298495795463175538468417920143167912529143692548949906298661500461476528493413910900910403797598463149989137263518952991552741844659638727184897756364136477808470965099163254464488562279633934628074439262443178618761255227953464523661288245957017632593271068773808650518806380998792973335037698500048131945927015037188140569230699888127021967479443539886501148795533850664271012734713986319666492741046129956258860045157629011449251084619293588568409393669151268311068584006782072319257088409266846109271757767637887715992340673266421158701936684749264473625593789516709797329087961169904981882635475292429810067506625083959214291020566375344714097031759603921272817549606855405144983616786030114143679897818543472149538422909530197565036834024276091585536408804648320011026486878190819068641327305692129850966443065778897550708445956662428667215872
```

- `ArchimedesCount.realPow10_1000` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.realPow10_1000 :
  10 ^ 1000 =
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
```

- `ArchimedesCount.realPow10_900` · line 774 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.realPow10_900 :
  10 ^ 900 =
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
```

- `ArchimedesCount.piScaled900` · line 781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.piScaled900 :
  673358381987543799095906823096396157043443250687511858251595816964004817322647658395422182089295694031080568983875887661953068277118227327607872692437530611589655596117484540492692206681459727202554126141883269720667931895588474085464177247847386322908023284779622037881439716018561453681716369527668385144445962660490015892741927445882076027279408904947954180286526705966658016535785089396151529773896749851884064975570034135329597557284365387271153662802379659885973879155546516637077559725227573627713244278215944249164621259371188299057792972015525811815091114531410250996804502296110142849923165809827952353514664134490252784727161706077009344855392453532309558920190844296560808407155077679196688981201320899781968321666354541850526607340337755067691827004201740259967962270287990661510174895567072898918680795831468577818877743836216934524796363184269905460335179154184617124504103186409736795975101119038694442973833991413329141122393224 ≤
      2 ^ 3137 * Real.pi ∧
    2 ^ 3137 * Real.pi ≤
      673358381987543799095906823096396157043443250687511858251595816964004817322647658395422182089295694031080568983875887661953068277118227327607872692437530611589655596117484540492692206681459727202554126141883269720667931895588474085464177247847386322908023284779622037881439716018561453681716369527668385144445962660490015892741927445882076027279408904947954180286526705966658016535785089396151529773896749851884064975570034135329597557284365387271153662802379659885973879155546516637077559725227573627713244278215944249164621259371188299057792972015525811815091114531410250996804502296110142849923165809827952353514664134490252784727161706077009344855392453532309558920190844296560808407155077679196688981201320899781968321666354541850526607340337755067691827004201740259967962270287990661510174895567072898918680795831468577818877743836216934524796363184269905460335179154184617124504103186409736795975101119038694442973833991413329141122416396
```

- `ArchimedesCount.alphaBits900` · line 788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.alphaBits900 :
  (3 * 2 ^ 6063 +
          4493891578471118848624491602331049752369570417135371223351653341422222331098072562202577173164122181026859517459610290711472007415984981741807554154908355901762015841820448539542880600089841974492782355181086693301970685715114149828935308691351329494536350587050637615682519307575996846597840744130558924989355964427569587562046790378982055892992161979899211290423499997724659198070766269817843880656379881043107142453479334694325835247706225438698480479109834714569862575005305789549433646312720111041414676510199476407382171202592482887286873370007313580905975155689372515798776542153230928878903679809357942736185499542142519434806381297001036767133439681033079885677960949530293463317550962571920898211175754648236661263599181621924487278312079551201118624216712976071900821133035507617213115406070001568322081483287318292442282602837858463960043292991225156126235241630563370353945133278643308789705735682575847070023640085289380804829682466118618483789678678130915571830548639129719458512839185647190712164923430969874860689040923607257434813260181707770671713789562828672772353583199563057629732916274201735029935311332248199133066972920592826702235998117898073148694931147553335822639604884484673745746186949977923527941052927521587225901737715101949295726150795227290393064383882429297920820672685830360251671416432927251474040346085634919903707076732392089830574915139784532854567774980741515113275307986369762106184568222180873832925592531346452875953963278873801206837546492333351200596182926100027510326683372804899073919144001120569384927124558489612126349986665414591467745954357719102200155979295827165991085140979724435579979440428021039224858079517610958095131313907303504387785723817024733358885232765134355353305996967731500879165522716607326930582145233555752788853420003154549654154165097525894728107270) /
        (2 * 2 ^ 6063) ≤
      ArchimedesCount.α ∧
    ArchimedesCount.α ≤
      (3 * 2 ^ 6063 +
            4493891578471118848624491602331049752369570417135371223351653341422222331098072562202577173164122181026859517459610290711472007415984981741807554154908355901762015841820448539542880600089841974492782355181086693301970685715114149828935308691351329494536350587050637615682519307575996846597840744130558924989355964427569587562046790378982055892992161979899211290423499997724659198070766269817843880656379881043107142453479334694325835247706225438698480479109834714569862575005305789549433646312720111041414676510199476407382171202592482887286873370007313580905975155689372515798776542153230928878903679809357942736185499542142519434806381297001036767133439681033079885677960949530293463317550962571920898211175754648236661263599181621924487278312079551201118624216712976071900821133035507617213115406070001568322081483287318292442282602837858463960043292991225156126235241630563370353945133278643308789705735682575847070023640085289380804829682466118618483789678678130915571830548639129719458512839185647190712164923430969874860689040923607257434813260181707770671713789562828672772353583199563057629732916274201735029935311332248199133066972920592826702235998117898073148694931147553335822639604884484673745746186949977923527941052927521587225901737715101949295726150795227290393064383882429297920820672685830360251671416432927251474040346085634919903707076732392089830574915139784532854567774980741515113275307986369762106184568222180873832925592531346452875953963278873801206837546492333351200596182926100027510326683372804899073919144001120569384927124558489612126349986665414591467745954357719102200155979295827165991085140979724435579979440428021039224858079517610958095131313907303504387785723817024733358885232765134355353305996967731500879165522716607326930582145233555752788853420003154549654154165097525894728107270 +
          1) /
        (2 * 2 ^ 6063)
```

- `ArchimedesCount.interceptBits900` · line 799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.interceptBits900 :
  3 *
          11796086684767863554878952109879625278392846261461214152832939132226107850546640631069877922319905576307306612874326340922244432135777607620397728008307696414506895151303091361138149361123877618276992743997247897618481261023179688904264519479678137980849699547653824187825022342122858936114097083549811144012095408309866222452665090271146782017533915642429671989515427326665268159990721344418579552433698854915240613189266642499590754124835357476113060610731897013339897117064173431058401371264036093200156576940518677227283866382266519882930372838978806592494181365536747759337089600016702208558654817934721065456681618213392074928393025163294110397528690509834449636940054605630254301922467771502244056481149013139116234561244189316814668589722546436866317948985739418043528575890566049054282542489445977804456063808901405748086002743727997848354212278739221233768437583161758615402179279155882093943974217090337917035 /
        (2 * 2 ^ 3057) ≤
      ArchimedesCount.c₀ ∧
    ArchimedesCount.c₀ ≤
      3 *
          (11796086684767863554878952109879625278392846261461214152832939132226107850546640631069877922319905576307306612874326340922244432135777607620397728008307696414506895151303091361138149361123877618276992743997247897618481261023179688904264519479678137980849699547653824187825022342122858936114097083549811144012095408309866222452665090271146782017533915642429671989515427326665268159990721344418579552433698854915240613189266642499590754124835357476113060610731897013339897117064173431058401371264036093200156576940518677227283866382266519882930372838978806592494181365536747759337089600016702208558654817934721065456681618213392074928393025163294110397528690509834449636940054605630254301922467771502244056481149013139116234561244189316814668589722546436866317948985739418043528575890566049054282542489445977804456063808901405748086002743727997848354212278739221233768437583161758615402179279155882093943974217090337917035 +
            1) /
        (2 * 2 ^ 3057)
```

- `ArchimedesCount.floor_through_ten_pow_900` · line 810 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.floor_through_ten_pow_900 (n : ℕ) (hn : n ≤ 10 ^ 900) : OMA.S_oeis_a244644.a n = ArchimedesCount.K n
```

- `ArchimedesCount.one_le_alpha` · line 840 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.one_le_alpha : 1 ≤ ArchimedesCount.α
```

- `ArchimedesCount.le_index` · line 844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.le_index (n : ℕ) : n ≤ ArchimedesCount.K n
```

- `ArchimedesCount.index_add_lower` · line 848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.index_add_lower (n d : ℕ) : ArchimedesCount.K n + d ≤ ArchimedesCount.K (n + d)
```

- `ArchimedesCount.mExp_add` · line 855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.mExp_add (n : ℕ) : ArchimedesCount.mExp n + n = 2 * ArchimedesCount.K n
```

- `ArchimedesCount.mExp_mono` · line 857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.mExp_mono : Monotone ArchimedesCount.mExp
```

- `ArchimedesCount.power_factor` · line 863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.power_factor (n : ℕ) : 4 ^ ArchimedesCount.K n = 2 ^ ArchimedesCount.mExp n * 2 ^ n
```

- `ArchimedesCount.smooth_window` · line 866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.smooth_window {n : ℕ} (he : OMA.S_oeis_a244644.a n ≠ ArchimedesCount.K n) :
  0 < 2 ^ ArchimedesCount.mExp n - ArchimedesCount.A * 5 ^ n ∧
    2 ^ ArchimedesCount.mExp n - ArchimedesCount.A * 5 ^ n < 1 / (9 * 2 ^ n)
```

- `ArchimedesCount.transition_necessary` · line 880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.transition_necessary
  (h : ∃ c, 8554e-5 ≤ c ∧ c ≤ 0.10264 ∧ ∀ (n : ℕ), OMA.S_oeis_a244644.a n = ⌊↑n * Real.log 10 / Real.log 4 + c⌋₊)
  (n k : ℕ) (hk : ArchimedesCount.A * 10 ^ n < 4 ^ k) : ArchimedesCount.b < 4 ^ k - ArchimedesCount.A * 10 ^ n
```

- `ArchimedesCount.theta_cube` · line 898 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.theta_cube (i r : ℕ) : ArchimedesCount.theta i r ^ 3 = (Real.pi / 3) ^ 3 * 5 ^ i / 2 ^ r
```

- `ArchimedesCount.theta_half` · line 907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.theta_half {i r : ℕ} (hr : r < 3) : 1 / 2 < ArchimedesCount.theta i r
```

- `ArchimedesCount.exceptional_approx` · line 919 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.exceptional_approx {n : ℕ} (he : OMA.S_oeis_a244644.a n ≠ ArchimedesCount.K n) :
  have h := n / 3;
  have j := (ArchimedesCount.mExp n + 2) / 3;
  have θ := ArchimedesCount.theta (n % 3) ((ArchimedesCount.mExp n + 2) % 3);
  have x := 2 ^ j / 5 ^ h;
  0 < x - θ ∧ x - θ < 1 / (5 ^ h) ^ 4
```

- `ArchimedesCount.fraction_den` · line 980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.fraction_den (j h : ℕ) : (2 ^ j / 5 ^ h).den = 5 ^ h
```

- `ArchimedesCount.exceptional_convergent` · line 988 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.exceptional_convergent {n : ℕ} (he : OMA.S_oeis_a244644.a n ≠ ArchimedesCount.K n) :
  ∃ l,
    2 ^ ((ArchimedesCount.mExp n + 2) / 3) / 5 ^ (n / 3) =
      (ArchimedesCount.theta (n % 3) ((ArchimedesCount.mExp n + 2) % 3)).convergent l
```

- `ArchimedesCount.exception_spacing` · line 1011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.exception_spacing {n d : ℕ} (hd : 0 < d) (he : OMA.S_oeis_a244644.a n ≠ ArchimedesCount.K n)
  (he' : OMA.S_oeis_a244644.a (n + d) ≠ ArchimedesCount.K (n + d)) : 9 * 4 ^ ArchimedesCount.K n < 5 ^ d
```

- `ArchimedesCount.double_lt_next_exception` · line 1048 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.double_lt_next_exception {n d : ℕ} (hd : 0 < d) (he : OMA.S_oeis_a244644.a n ≠ ArchimedesCount.K n)
  (he' : OMA.S_oeis_a244644.a (n + d) ≠ ArchimedesCount.K (n + d)) : 2 * n < n + d
```

- `ArchimedesCount.transition_pos` · line 1068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.transition_pos (n k : ℕ) : 0 < ArchimedesCount.transition n k
```

- `ArchimedesCount.transition_cube` · line 1072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.transition_cube (n k : ℕ) : ArchimedesCount.transition n k ^ 3 = 108 * 4 ^ k / 10 ^ n
```

- `ArchimedesCount.transition_above_iff` · line 1081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.transition_above_iff (n k : ℕ) :
  Real.pi < ArchimedesCount.transition n k ↔ ArchimedesCount.A * 10 ^ n < 4 ^ k
```

- `ArchimedesCount.good_of_transition` · line 1092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.good_of_transition {n k : ℕ} (h : Real.pi + 2 / 5 / 10 ^ n ≤ ArchimedesCount.transition n k) :
  ArchimedesCount.Good n k
```

- `ArchimedesCount.exceptional_radical` · line 1122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.exceptional_radical {n : ℕ} (he : OMA.S_oeis_a244644.a n ≠ ArchimedesCount.K n) :
  0 < ArchimedesCount.transition n (ArchimedesCount.K n) - Real.pi ∧
    ArchimedesCount.transition n (ArchimedesCount.K n) - Real.pi < 2 / 5 / 10 ^ n
```

- `ArchimedesCount.disproof_of_radical` · line 1129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.disproof_of_radical {n k : ℕ} (hl : Real.pi < ArchimedesCount.transition n k)
  (hu : ArchimedesCount.transition n k ≤ Real.pi + 2 / 5 / 10 ^ n - 3 / 50 / (10 ^ n) ^ 2) :
  ¬∃ c, 8554e-5 ≤ c ∧ c ≤ 0.10264 ∧ ∀ (n : ℕ), OMA.S_oeis_a244644.a n = ⌊↑n * Real.log 10 / Real.log 4 + c⌋₊
```

- `ArchimedesCount.cutoff_bounds` · line 1169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.cutoff_bounds (k : ℕ) :
  ArchimedesCount.b < ArchimedesCount.cutoff k ∧
    ArchimedesCount.cutoff k < ArchimedesCount.b + ArchimedesCount.D / 4 ^ k
```

- `ArchimedesCount.cutoff_tendsto` · line 1180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.cutoff_tendsto : Filter.Tendsto ArchimedesCount.cutoff Filter.atTop (nhds ArchimedesCount.b)
```

- `ArchimedesCount.good_iff_cutoff` · line 1189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.good_iff_cutoff (n k : ℕ) :
  ArchimedesCount.Good n k ↔ ArchimedesCount.cutoff k < 4 ^ k - ArchimedesCount.A * 10 ^ n
```

- `ArchimedesCount.all_good_iff_cutoffs` · line 1200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.all_good_iff_cutoffs :
  (∀ (n : ℕ), ArchimedesCount.Good n (ArchimedesCount.K n)) ↔
    ∀ (n k : ℕ), ArchimedesCount.A * 10 ^ n < 4 ^ k → ArchimedesCount.cutoff k < 4 ^ k - ArchimedesCount.A * 10 ^ n
```

- `ArchimedesCount.main_iff_tail_cutoffs` · line 1215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ArchimedesCount.main_iff_tail_cutoffs :
  (∃ c, 8554e-5 ≤ c ∧ c ≤ 0.10264 ∧ ∀ (n : ℕ), OMA.S_oeis_a244644.a n = ⌊↑n * Real.log 10 / Real.log 4 + c⌋₊) ↔
    ∀ (n k : ℕ),
      10 ^ 900 < n → ArchimedesCount.A * 10 ^ n < 4 ^ k → ArchimedesCount.cutoff k < 4 ^ k - ArchimedesCount.A * 10 ^ n
```

### [`starter.lean`](lean/unverified/starter.lean)

**unverified — fails, contains sorry/admit.**

First error

> unknown module prefix 'Plausible'

- `OMA.solution` · line 8 · unverified · axioms unavailable

```lean
theorem OMA.solution : type_of% @OMA.S_oeis_a244644.main
```
