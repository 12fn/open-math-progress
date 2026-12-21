# oeis-a070931

A070931: Numbers k such that the smallest integer value >= 0 of the form x^3 - k^2 equals the smallest integer value >= 0 of the form x^2 -

[Left to Solve](https://lefttosolve.com/p/oeis-a070931) · [OEIS A070931](https://oeis.org/A070931)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T11:22:37Z
- Time spent · 149 min
- Outcome · released (gap)

**Approach.** Translate the two infima into exact least-root certificates; establish sixth powers and the two exceptions; prove that the prescribed generating function and recurrence are equivalent to the global classification; then investigate the classification using coprime parameters, modular restrictions, polynomial bounds, and exact finite searches.

**Where it broke.** The unproved step is forall k : Nat, P k -> k = 68 or k = 120 or exists t : Nat, k = t^6. With k=g*n, cubeRoot k=g*m, squareRoot k=g*p and Coprime n m, the remaining cases satisfy p^2+n^2=g*(n^3+m^3) and 0 <= g*m^3-n^2 < 3*m^2. No bound on all remaining n,m, or descent excluding them, was established.

**Salvage.** `OMA.A070931Work.minCube_eq_of_certificate`, `OMA.A070931Work.minSquare_eq_of_certificate`, `OMA.A070931Work.sixth_power_mem`, `OMA.A070931Work.mem_68`, `OMA.A070931Work.mem_120`, `OMA.A070931Work.cubeRoot_spec`, `OMA.A070931Work.squareRoot_spec`, `OMA.A070931Work.minCube_formula`, `OMA.A070931Work.minSquare_formula`, `OMA.A070931Work.P_iff_testP`, `OMA.A070931Work.initial_segment`, `OMA.A070931Work.minCube_cube_zero`, `OMA.A070931Work.minSquare_square_zero`, `OMA.A070931Work.zero_gaps_iff`, `OMA.A070931Work.square_or_cube_mem_iff`, `OMA.A070931Work.enumerator_strictMono`, `OMA.A070931Work.enumerator_mem`, `OMA.A070931Work.P_infinite`, `OMA.A070931Work.enumerator_surjective_of_classification`, `OMA.A070931Work.a_eq_enumerator_of_classification`, `OMA.A070931Work.expected_eq`, `OMA.A070931Work.expected_recurrence`, `OMA.A070931Work.expected_generating_function`, `OMA.A070931Work.expected_succ_eq_enumerator`, `OMA.A070931Work.a_eq_expected_of_classification`, `OMA.A070931Work.classification_implies_claim`, `OMA.A070931Work.claim_implies_a_eq_expected`, `OMA.A070931Work.claim_implies_classification`, `OMA.A070931Work.claim_iff_classification`, `OMA.A070931Work.root_equation`, `OMA.A070931Work.common_divisor_squareRoot`, `OMA.A070931Work.reduced_parameters`, `OMA.A070931Work.quintic_solution_mem`, `OMA.A070931Work.quintic_two_not_square`, `OMA.A070931Work.claim_implies_quintic_classification`, `OMA.A070931Work.near_polynomial_positive`, `OMA.A070931Work.near_cube_bound`, `OMA.A070931Work.near_separation`, `OMA.A070931Work.not_mem_near_sixth_power`, `OMA.A070931Work.before_polynomial_positive`, `OMA.A070931Work.before_separation`, `OMA.A070931Work.not_mem_before_sixth_power`, `OMA.A070931Work.quartic_not_cube`, `OMA.A070931Work.quartic_family_not_mem`, `OMA.A070931Work.nthRoot_two_eq_sqrt`, `OMA.A070931Work.P_iff_certified_cube`, `OMA.A070931Work.certified_block`, `OMA.A070931Work.initial_segment_531442`, `OMA.A070931Work.nth_le_enumerator`, `OMA.A070931Work.first_eleven_of_prefix`, `OMA.A070931Work.reduced_sum_square_neg_one`, `OMA.A070931Work.reduced_sum_two_squares`, `OMA.A070931Work.reduced_sum_prime_factors`, `OMA.A070931Work.reduced_cubic_sum_square_neg_one`, `OMA.A070931Work.reduced_cubic_sum_prime_factors`, `OMA.A070931Work.quintic_solution_four_dvd`, `OMA.A070931Work.cube_double_previous`, `OMA.A070931Work.large_square_polynomial`, `OMA.A070931Work.not_mem_square_succ_large`, `OMA.A070931Work.not_mem_square_succ`, `OMA.A070931Work.square_pred_gap`, `OMA.A070931Work.not_mem_square_pred_large`, `OMA.A070931Work.mem_square_pred_iff`, `OMA.A070931Work.first_eleven`, `OMA.A070931Work.first_six`, `OMA.A070931Work.initial_segment_10000`, `OMA.A070931Work.recurrence_implies_expected`, `OMA.A070931Work.recurrence_implies_claim`, `OMA.A070931Work.recurrence_iff_classification`, `OMA.A070931Work.cubeRoot_dvd_reduction`

**Closeness (self-estimate).** The generating-function algebra, recurrence algebra, and first eleven actual terms are proved. The unbounded number-theoretic classification remains unproved.

**Recorded Lean result.** The unresolved Lean proposition is `∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6`, the premise of `classification_implies_claim`. The helper development supplies implications and finite cases, but no term proving this proposition.

**Dead-end summary.**

DEAD END: the global classification of equal nonnegative gaps remains unproved.

The exact missing statement is
`∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6`.
The Lean lemmas `claim_iff_classification` and `recurrence_iff_classification`
show that this is equivalent to the requested conjunction, and to its
recurrence alone. The power-series calculation is complete.

The kernel-certified initial segment is every k<531442, giving the first
eleven terms exactly. The development also proves all sixth-power cases,
the two exceptions, exclusions near sixth powers, the family 4*t^4+8*t,
and the complete classifications immediately above and below a square:
P(t^2+1) is false for t>0, and P(t^2-1) holds exactly at t=11.

For the remaining cases, write k=g*n, C(k)=g*m and S(k)=g*p with coprime
n,m. Then p^2+n^2=g*(n^3+m^3), and the normalized gap satisfies
0<=g*m^3-n^2<3*m^2. Every prime factor of n^3+m^3 is different from 3
modulo 4. These restrictions do not bound n and m. When C(k) divides k,
the residual positive-gap case is precisely p^2=n^5+n^3+1 and
k=n(n^2+1), with 4 dividing n. No exclusion of all its remaining n,
or of all general coprime pairs, was obtained.

The finite checks, local congruences, neighboring-square inequalities,
and polynomial-parametrization investigations do not establish the
unbounded exclusion. No counterexample or implication to a separate
well-known open problem was established. The original theorem is unproved.

Verification: all 70 public lemmas in `salvage.lean` pass Lean's kernel
check with only propext, Classical.choice and Quot.sound. The exact
integer search through 1400000000000 found 107 terms, consisting of
all positive sixth powers in that range and the two exceptions. This
computation supplements the kernel-certified range k<531442.

The further coprime-parameter range 150<=m<=1000 and
50000001<=n<=1000000000 also contains no positive-gap solution.

The coverage above 10^12 uses the processed prefix certified by checkpoint 1380000000000 and the completed ranges [1380000000000,1389999999999] and [1390000000000,1400000000000]; the coverage audit verifies adjacent ranges without gaps.

**Logged details.**

- 2026-12-09T11:22:37Z · released · 149m

**Lean files.** [`AfterPrefix.lean`](lean/unverified/AfterPrefix.lean), [`Algebra.lean`](lean/Algebra.lean), [`Before.lean`](lean/Before.lean), [`BeforeAudit.lean`](lean/BeforeAudit.lean), [`Benchmark.lean`](lean/Benchmark.lean), [`BenchmarkCertificate.lean`](lean/BenchmarkCertificate.lean), [`BenchmarkSqrt.lean`](lean/BenchmarkSqrt.lean), [`Certified.lean`](lean/Certified.lean), [`CertifiedPrefix.lean`](lean/unverified/CertifiedPrefix.lean), [`CertifiedSmall.lean`](lean/CertifiedSmall.lean), [`Checks.lean`](lean/unverified/Checks.lean), [`CombinedAudit.lean`](lean/unverified/CombinedAudit.lean), [`Core.lean`](lean/Core.lean), [`Curve.lean`](lean/Curve.lean), [`Divides.lean`](lean/Divides.lean), [`Enumeration.lean`](lean/Enumeration.lean), [`ExtendedAudit.lean`](lean/ExtendedAudit.lean), [`Fast.lean`](lean/Fast.lean), [`FastSmall.lean`](lean/FastSmall.lean), [`Filter.lean`](lean/Filter.lean), [`FilterPrefix.lean`](lean/unverified/FilterPrefix.lean), [`FilterSmall.lean`](lean/FilterSmall.lean), [`Finite.lean`](lean/Finite.lean), [`FiniteBlocks.lean`](lean/FiniteBlocks.lean), [`Gcd.lean`](lean/Gcd.lean), [`Modular.lean`](lean/Modular.lean), [`ModularMore.lean`](lean/ModularMore.lean), [`Near.lean`](lean/Near.lean), [`Prefix.lean`](lean/unverified/Prefix.lean), [`Quartic.lean`](lean/Quartic.lean), [`QuarticAudit.lean`](lean/QuarticAudit.lean), [`Recurrence.lean`](lean/Recurrence.lean), [`SalvageExtended.lean`](lean/SalvageExtended.lean), [`SalvageMore.lean`](lean/SalvageMore.lean), [`Scratch.lean`](lean/Scratch.lean), [`SquareBoth.lean`](lean/SquareBoth.lean), [`SquarePred.lean`](lean/SquarePred.lean), [`SquareSucc.lean`](lean/SquareSucc.lean), [`SquareSuccAll.lean`](lean/SquareSuccAll.lean), [`salvage-previous.lean`](lean/salvage-previous.lean), [`salvage-ungrouped.lean`](lean/unverified/salvage-ungrouped.lean), [`Salvage.lean`](lean/unverified/Salvage.lean)

## Lemma index

### [`AfterPrefix.lean`](lean/unverified/AfterPrefix.lean)

**unverified (not standalone, imports `FilterPrefix.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FilterPrefix'

- `nth_le_enumerator` · line 5 · unverified · axioms unavailable

```lean
lemma nth_le_enumerator (n : ℕ) : Nat.nth P n ≤ enumerator n
```

- `first_eleven_of_prefix` · line 11 · unverified · axioms unavailable

```lean
lemma first_eleven_of_prefix
    (h : ∀ k < 531442, P k ↔ InitialKnown k) :
    ∀ n ≤ 10, a (n+1) = enumerator n
```

- `recurrence_implies_expected` · line 41 · unverified · axioms unavailable

```lean
lemma recurrence_implies_expected
    (hinit : ∀ n ≤ 10, a (n+1)=enumerator n)
    (hr : ∀ n > 11, (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+
      21*a (n-5)-7*a (n-6)+a (n-7)) : ∀ n > 0, a n=expected n
```

- `recurrence_implies_claim` · line 61 · unverified · axioms unavailable

```lean
lemma recurrence_implies_claim
    (hinit : ∀ n ≤ 10, a (n+1)=enumerator n)
    (hr : ∀ n > 11, (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+
      21*a (n-5)-7*a (n-6)+a (n-7)) : Claim
```

- `recurrence_iff_classification` · line 75 · unverified · axioms unavailable

```lean
lemma recurrence_iff_classification :
    (∀ n > 11, (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+
      21*a (n-5)-7*a (n-6)+a (n-7)) ↔
      (∀ k, P k → k=68 ∨ k=120 ∨ ∃ t : ℕ, k=t^6)
```

### [`Algebra.lean`](lean/Algebra.lean)

**verified.**

- `OMA.A070931Work.expected_generating_function` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

### [`Before.lean`](lean/Before.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

2 more declarations are in [`Before.lean`](lean/Before.lean).

### [`BeforeAudit.lean`](lean/BeforeAudit.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.check_0` · line 632 · verified · axioms `propext`

```lean
OMA.A070931Work.check_0 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 0) ↔ ↑k + 0 = 1 ∨ ↑k + 0 = 64 ∨ ↑k + 0 = 68 ∨ ↑k + 0 = 120 ∨ ↑k + 0 = 729 ∨ ↑k + 0 = 4096
```

103 more declarations are in [`BeforeAudit.lean`](lean/BeforeAudit.lean).

### [`Benchmark.lean`](lean/Benchmark.lean)

**verified.**

No named theorems or lemmas found.

### [`BenchmarkCertificate.lean`](lean/BenchmarkCertificate.lean)

**verified.**

No named theorems or lemmas found.

### [`BenchmarkSqrt.lean`](lean/BenchmarkSqrt.lean)

**verified.**

No named theorems or lemmas found.

### [`Certified.lean`](lean/Certified.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

7 more declarations are in [`Certified.lean`](lean/Certified.lean).

### [`CertifiedPrefix.lean`](lean/unverified/CertifiedPrefix.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `minCube_eq_of_certificate` · line 45 · unverified · axioms unavailable

```lean
lemma minCube_eq_of_certificate (k c d : ℕ)
    (_hc : 0 < c) (hl : ((c : ℤ) - 1)^3 < (k : ℤ)^2)
    (he : (c : ℤ)^3 - (k : ℤ)^2 = (d : ℤ)) : minCube k = d
```

- `minSquare_eq_of_certificate` · line 60 · unverified · axioms unavailable

```lean
lemma minSquare_eq_of_certificate (k s d : ℕ)
    (hs : 0 < s) (hl : ((s : ℤ) - 1)^2 < (k : ℤ)^3)
    (he : (s : ℤ)^2 - (k : ℤ)^3 = (d : ℤ)) : minSquare k = d
```

- `sixth_power_mem` · line 78 · unverified · axioms unavailable

```lean
lemma sixth_power_mem (t : ℕ) (ht : 0 < t) : P (t^6)
```

- `mem_68` · line 93 · unverified · axioms unavailable

```lean
lemma mem_68 : P 68
```

- `mem_120` · line 98 · unverified · axioms unavailable

```lean
lemma mem_120 : P 120
```

- `cubeRoot_spec` · line 108 · unverified · axioms unavailable

```lean
lemma cubeRoot_spec (k : ℕ) (hk : 0 < k) :
    (cubeRoot k - 1)^3 < k^2 ∧ k^2 ≤ (cubeRoot k)^3
```

- `squareRoot_spec` · line 116 · unverified · axioms unavailable

```lean
lemma squareRoot_spec (k : ℕ) (hk : 0 < k) :
    (squareRoot k - 1)^2 < k^3 ∧ k^3 ≤ (squareRoot k)^2
```

- `minCube_formula` · line 124 · unverified · axioms unavailable

```lean
lemma minCube_formula (k : ℕ) (hk : 0 < k) :
    minCube k = cubeRoot k ^ 3 - k ^ 2
```

- `minSquare_formula` · line 135 · unverified · axioms unavailable

```lean
lemma minSquare_formula (k : ℕ) (hk : 0 < k) :
    minSquare k = squareRoot k ^ 2 - k ^ 3
```

- `P_iff_testP` · line 151 · unverified · axioms unavailable

```lean
lemma P_iff_testP (k : ℕ) : P k ↔ testP k
```

- `initial_segment` · line 157 · unverified · axioms unavailable

```lean
lemma initial_segment (k : ℕ) (hk : k ≤ 120) :
    P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `minCube_cube_zero` · line 166 · unverified · axioms unavailable

```lean
lemma minCube_cube_zero (t : ℕ) : minCube (t^3) = 0
```

- `minSquare_square_zero` · line 173 · unverified · axioms unavailable

```lean
lemma minSquare_square_zero (t : ℕ) : minSquare (t^2) = 0
```

- `zero_gaps_iff` · line 180 · unverified · axioms unavailable

```lean
lemma zero_gaps_iff (k : ℕ) (hk : 0 < k) :
    (minCube k = 0 ∧ minSquare k = 0) ↔ ∃ t : ℕ, k = t^6
```

- `square_or_cube_mem_iff` · line 208 · unverified · axioms unavailable

```lean
lemma square_or_cube_mem_iff (k : ℕ) (hk : 0 < k)
    (hpow : (∃ t : ℕ, k = t^2) ∨ ∃ t : ℕ, k = t^3) :
    P k ↔ ∃ t : ℕ, k = t^6
```

- `enumerator_strictMono` · line 230 · unverified · axioms unavailable

```lean
lemma enumerator_strictMono : StrictMono enumerator
```

- `enumerator_mem` · line 242 · unverified · axioms unavailable

```lean
lemma enumerator_mem (n : ℕ) : P (enumerator n)
```

- `P_infinite` · line 253 · unverified · axioms unavailable

```lean
lemma P_infinite : (Set.ofPred P).Infinite
```

- `enumerator_surjective_of_classification` · line 258 · unverified · axioms unavailable

```lean
lemma enumerator_surjective_of_classification
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6) :
    ∀ k, P k → ∃ n, enumerator n = k
```

- `a_eq_enumerator_of_classification` · line 278 · unverified · axioms unavailable

```lean
lemma a_eq_enumerator_of_classification
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6) (n : ℕ) :
    a (n+1) = enumerator n
```

- `expected_eq` · line 297 · unverified · axioms unavailable

```lean
lemma expected_eq (n : ℕ) (hn : 5 ≤ n) : expected n = (n-2)^6
```

- `expected_recurrence` · line 302 · unverified · axioms unavailable

```lean
lemma expected_recurrence (n : ℕ) (hn : 11 < n) :
    (expected n : ℤ) = 7 * expected (n-1) - 21 * expected (n-2) +
      35 * expected (n-3) - 35 * expected (n-4) + 21 * expected (n-5) -
      7 * expected (n-6) + expected (n-7)
```

- `expected_generating_function` · line 320 · unverified · axioms unavailable

```lean
lemma expected_generating_function :
    (mk fun n => (expected n : ℚ)) * (1-X)^7 =
      X*(1+57*X-359*X^2+953*X^3-888*X^4+1352*X^5-895*X^6+
        1001*X^7-771*X^8+325*X^9-56*X^10)
```

- `expected_succ_eq_enumerator` · line 352 · unverified · axioms unavailable

```lean
lemma expected_succ_eq_enumerator (n : ℕ) : expected (n+1) = enumerator n
```

- `a_eq_expected_of_classification` · line 358 · unverified · axioms unavailable

```lean
lemma a_eq_expected_of_classification
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6)
    (n : ℕ) (hn : 0 < n) : a n = expected n
```

- `classification_implies_claim` · line 364 · unverified · axioms unavailable

```lean
lemma classification_implies_claim
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6) : Claim
```

- `claim_implies_a_eq_expected` · line 386 · unverified · axioms unavailable

```lean
lemma claim_implies_a_eq_expected (h : Claim) (n : ℕ) (hn : 0 < n) :
    a n = expected n
```

- `claim_implies_classification` · line 400 · unverified · axioms unavailable

```lean
lemma claim_implies_classification (h : Claim) :
    ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6
```

- `claim_iff_classification` · line 418 · unverified · axioms unavailable

```lean
lemma claim_iff_classification : Claim ↔
    ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6
```

- `root_equation` · line 423 · unverified · axioms unavailable

```lean
lemma root_equation (k : ℕ) (hk : P k) :
    squareRoot k ^ 2 + k^2 = cubeRoot k ^ 3 + k^3
```

- `common_divisor_squareRoot` · line 432 · unverified · axioms unavailable

```lean
lemma common_divisor_squareRoot (k g : ℕ) (hk : P k)
    (hgk : g ∣ k) (hgc : g ∣ cubeRoot k) : g ∣ squareRoot k
```

- `reduced_parameters` · line 444 · unverified · axioms unavailable

```lean
lemma reduced_parameters (k : ℕ) (hk : P k) :
    ∃ g n m p : ℕ, 0 < g ∧ k = g*n ∧ cubeRoot k = g*m ∧ squareRoot k = g*p ∧
      Nat.Coprime n m ∧ p^2+n^2 = g*(n^3+m^3) ∧ n^2 ≤ g*m^3 ∧
      (g : ℤ)*m^3 - n^2 < 3*(m : ℤ)^2
```

- `quintic_solution_mem` · line 485 · unverified · axioms unavailable

```lean
lemma quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n)
    (he : p^2 = n^5+n^3+1) : P (n*(n^2+1))
```

- `quintic_two_not_square` · line 517 · unverified · axioms unavailable

```lean
lemma quintic_two_not_square (n p : ℕ) : p^2 ≠ n^5+2*n^3+2
```

- `claim_implies_quintic_classification` · line 525 · unverified · axioms unavailable

```lean
lemma claim_implies_quintic_classification (h : Claim) (n p : ℕ) (hn : 2 ≤ n)
    (he : p^2 = n^5+n^3+1) : n = 4
```

- `near_polynomial_positive` · line 556 · unverified · axioms unavailable

```lean
lemma near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
    0 < 4*t^9-15*t^8+8*t^6-12*t^4+2*t^3-4*t^2-3
```

- `near_cube_bound` · line 565 · unverified · axioms unavailable

```lean
lemma near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    (t^6+r)^2 ≤ (t^4+1)^3
```

- `near_separation` · line 575 · unverified · axioms unavailable

```lean
lemma near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    4*((t^6+r)^3+(t^4+1)^3-(t^6+r)^2) < (2*t^9+3*t^3*r+1)^2
```

- `not_mem_near_sixth_power` · line 587 · unverified · axioms unavailable

```lean
lemma not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    ¬ P (t^6+r)
```

- `before_polynomial_positive` · line 630 · unverified · axioms unavailable

```lean
lemma before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
    0 < 4*t^9-3*t^8-8*t^7-6*t^4+1
```

6,569 more declarations are in [`CertifiedPrefix.lean`](lean/unverified/CertifiedPrefix.lean).

### [`CertifiedSmall.lean`](lean/CertifiedSmall.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

107 more declarations are in [`CertifiedSmall.lean`](lean/CertifiedSmall.lean).

### [`Checks.lean`](lean/unverified/Checks.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.pow_dvd_pow_iff_left`

No named theorems or lemmas found.

### [`CombinedAudit.lean`](lean/unverified/CombinedAudit.lean)

**unverified (not standalone, imports `FilterPrefix.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FilterPrefix'

- `certified_block` · line 6 · unverified · axioms unavailable

```lean
lemma certified_block (base len c : ℕ) (hb : 0 < base) (hc : 0 < c)
    (h : ∀ i : Fin len, (c-1)^3 < (base+i.val)^2 ∧ (base+i.val)^2 ≤ c^3 ∧
      (c^3-(base+i.val)^2 = (Nat.sqrt ((base+i.val)^3-1)+1)^2-(base+i.val)^3 ↔
        InitialKnown (base+i.val))) :
    ∀ i : Fin len, P (base+i.val) ↔ InitialKnown (base+i.val)
```

- `nth_le_enumerator` · line 16 · unverified · axioms unavailable

```lean
lemma nth_le_enumerator (n : ℕ) : Nat.nth P n ≤ enumerator n
```

- `first_eleven_of_prefix` · line 22 · unverified · axioms unavailable

```lean
lemma first_eleven_of_prefix
    (h : ∀ k < 531442, P k ↔ InitialKnown k) :
    ∀ n ≤ 10, a (n+1) = enumerator n
```

- `reduced_sum_square_neg_one` · line 52 · unverified · axioms unavailable

```lean
lemma reduced_sum_square_neg_one (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) : IsSquare (-1 : ZMod (n+m))
```

- `reduced_sum_two_squares` · line 71 · unverified · axioms unavailable

```lean
lemma reduced_sum_two_squares (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) : ∃ x y : ℕ, n+m=x^2+y^2
```

- `reduced_sum_prime_factors` · line 75 · unverified · axioms unavailable

```lean
lemma reduced_sum_prime_factors (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) (q : ℕ) (hq : q ∈ (n+m).primeFactors) : q%4 ≠ 3
```

- `reduced_cubic_sum_square_neg_one` · line 80 · unverified · axioms unavailable

```lean
lemma reduced_cubic_sum_square_neg_one (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) : IsSquare (-1 : ZMod (n^3+m^3))
```

- `reduced_cubic_sum_prime_factors` · line 96 · unverified · axioms unavailable

```lean
lemma reduced_cubic_sum_prime_factors (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) (q : ℕ) (hq : q ∈ (n^3+m^3).primeFactors) : q%4 ≠ 3
```

- `quintic_solution_four_dvd` · line 101 · unverified · axioms unavailable

```lean
lemma quintic_solution_four_dvd (n p : ℕ) (he : p^2=n^5+n^3+1) : 4 ∣ n
```

- `cube_double_previous` · line 121 · unverified · axioms unavailable

```lean
lemma cube_double_previous (c : ℕ) (hc : 5 ≤ c) : c^3 ≤ 2*(c-1)^3
```

- `large_square_polynomial` · line 126 · unverified · axioms unavailable

```lean
lemma large_square_polynomial (t : ℕ) (ht : 1000 ≤ t) : 864*(t^2+1)^4 < t^9
```

- `not_mem_square_succ_large` · line 135 · unverified · axioms unavailable

```lean
lemma not_mem_square_succ_large (t : ℕ) (ht : 1000 ≤ t) : ¬P (t^2+1)
```

- `square_succ_small_0` · line 189 · unverified · axioms unavailable

```lean
private lemma square_succ_small_0 : ∀ i : Fin 100, 0 < 0+i.val → ¬testP ((0+i.val)^2+1)
```

- `square_succ_small_1` · line 192 · unverified · axioms unavailable

```lean
private lemma square_succ_small_1 : ∀ i : Fin 100, 0 < 100+i.val → ¬testP ((100+i.val)^2+1)
```

- `square_succ_small_2` · line 195 · unverified · axioms unavailable

```lean
private lemma square_succ_small_2 : ∀ i : Fin 100, 0 < 200+i.val → ¬testP ((200+i.val)^2+1)
```

- `square_succ_small_3` · line 198 · unverified · axioms unavailable

```lean
private lemma square_succ_small_3 : ∀ i : Fin 100, 0 < 300+i.val → ¬testP ((300+i.val)^2+1)
```

- `square_succ_small_4` · line 201 · unverified · axioms unavailable

```lean
private lemma square_succ_small_4 : ∀ i : Fin 100, 0 < 400+i.val → ¬testP ((400+i.val)^2+1)
```

- `square_succ_small_5` · line 204 · unverified · axioms unavailable

```lean
private lemma square_succ_small_5 : ∀ i : Fin 100, 0 < 500+i.val → ¬testP ((500+i.val)^2+1)
```

- `square_succ_small_6` · line 207 · unverified · axioms unavailable

```lean
private lemma square_succ_small_6 : ∀ i : Fin 100, 0 < 600+i.val → ¬testP ((600+i.val)^2+1)
```

- `square_succ_small_7` · line 210 · unverified · axioms unavailable

```lean
private lemma square_succ_small_7 : ∀ i : Fin 100, 0 < 700+i.val → ¬testP ((700+i.val)^2+1)
```

- `square_succ_small_8` · line 213 · unverified · axioms unavailable

```lean
private lemma square_succ_small_8 : ∀ i : Fin 100, 0 < 800+i.val → ¬testP ((800+i.val)^2+1)
```

- `square_succ_small_9` · line 216 · unverified · axioms unavailable

```lean
private lemma square_succ_small_9 : ∀ i : Fin 100, 0 < 900+i.val → ¬testP ((900+i.val)^2+1)
```

- `not_mem_square_succ` · line 219 · unverified · axioms unavailable

```lean
lemma not_mem_square_succ (t : ℕ) (ht : 0 < t) : ¬P (t^2+1)
```

- `square_pred_gap` · line 274 · unverified · axioms unavailable

```lean
lemma square_pred_gap (t s : ℤ) (ht : 1000 ≤ t) (hs0 : 0 ≤ s)
    (hs : (t^2-1)^3 ≤ s^2) : t^3 ≤ 2*(s^2-(t^2-1)^3)
```

- `not_mem_square_pred_large` · line 298 · unverified · axioms unavailable

```lean
lemma not_mem_square_pred_large (t : ℕ) (ht : 1000 ≤ t) : ¬P (t^2-1)
```

- `square_pred_small_0` · line 355 · unverified · axioms unavailable

```lean
private lemma square_pred_small_0 : ∀ i : Fin 100, testP ((0+i.val)^2-1) ↔ 0+i.val=11
```

- `square_pred_small_1` · line 358 · unverified · axioms unavailable

```lean
private lemma square_pred_small_1 : ∀ i : Fin 100, testP ((100+i.val)^2-1) ↔ 100+i.val=11
```

- `square_pred_small_2` · line 361 · unverified · axioms unavailable

```lean
private lemma square_pred_small_2 : ∀ i : Fin 100, testP ((200+i.val)^2-1) ↔ 200+i.val=11
```

- `square_pred_small_3` · line 364 · unverified · axioms unavailable

```lean
private lemma square_pred_small_3 : ∀ i : Fin 100, testP ((300+i.val)^2-1) ↔ 300+i.val=11
```

- `square_pred_small_4` · line 367 · unverified · axioms unavailable

```lean
private lemma square_pred_small_4 : ∀ i : Fin 100, testP ((400+i.val)^2-1) ↔ 400+i.val=11
```

- `square_pred_small_5` · line 370 · unverified · axioms unavailable

```lean
private lemma square_pred_small_5 : ∀ i : Fin 100, testP ((500+i.val)^2-1) ↔ 500+i.val=11
```

- `square_pred_small_6` · line 373 · unverified · axioms unavailable

```lean
private lemma square_pred_small_6 : ∀ i : Fin 100, testP ((600+i.val)^2-1) ↔ 600+i.val=11
```

- `square_pred_small_7` · line 376 · unverified · axioms unavailable

```lean
private lemma square_pred_small_7 : ∀ i : Fin 100, testP ((700+i.val)^2-1) ↔ 700+i.val=11
```

- `square_pred_small_8` · line 379 · unverified · axioms unavailable

```lean
private lemma square_pred_small_8 : ∀ i : Fin 100, testP ((800+i.val)^2-1) ↔ 800+i.val=11
```

- `square_pred_small_9` · line 382 · unverified · axioms unavailable

```lean
private lemma square_pred_small_9 : ∀ i : Fin 100, testP ((900+i.val)^2-1) ↔ 900+i.val=11
```

- `mem_square_pred_iff` · line 385 · unverified · axioms unavailable

```lean
lemma mem_square_pred_iff (t : ℕ) : P (t^2-1) ↔ t=11
```

- `first_eleven` · line 432 · unverified · axioms unavailable

```lean
lemma first_eleven (n : ℕ) (hn : n ≤ 10) : a (n+1)=enumerator n
```

- `first_six` · line 435 · unverified · axioms unavailable

```lean
lemma first_six : ∀ n ≤ 5, a (n+1)=enumerator n
```

- `initial_segment_10000` · line 439 · unverified · axioms unavailable

```lean
lemma initial_segment_10000 (k : ℕ) (hk : k < 10000) :
    P k ↔ k=1 ∨ k=64 ∨ k=68 ∨ k=120 ∨ k=729 ∨ k=4096
```

- `recurrence_implies_expected` · line 445 · unverified · axioms unavailable

```lean
lemma recurrence_implies_expected
    (hinit : ∀ n ≤ 10, a (n+1)=enumerator n)
    (hr : ∀ n > 11, (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+
      21*a (n-5)-7*a (n-6)+a (n-7)) : ∀ n > 0, a n=expected n
```

3 more declarations are in [`CombinedAudit.lean`](lean/unverified/CombinedAudit.lean).

### [`Core.lean`](lean/Core.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.minCube_cube_zero` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

### [`Curve.lean`](lean/Curve.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

### [`Divides.lean`](lean/Divides.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

16 more declarations are in [`Divides.lean`](lean/Divides.lean).

### [`Enumeration.lean`](lean/Enumeration.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

9 more declarations are in [`Enumeration.lean`](lean/Enumeration.lean).

### [`ExtendedAudit.lean`](lean/ExtendedAudit.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.check_0` · line 632 · verified · axioms `propext`

```lean
OMA.A070931Work.check_0 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 0) ↔ ↑k + 0 = 1 ∨ ↑k + 0 = 64 ∨ ↑k + 0 = 68 ∨ ↑k + 0 = 120 ∨ ↑k + 0 = 729 ∨ ↑k + 0 = 4096
```

110 more declarations are in [`ExtendedAudit.lean`](lean/ExtendedAudit.lean).

### [`Fast.lean`](lean/Fast.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

10 more declarations are in [`Fast.lean`](lean/Fast.lean).

### [`FastSmall.lean`](lean/FastSmall.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

111 more declarations are in [`FastSmall.lean`](lean/FastSmall.lean).

### [`Filter.lean`](lean/Filter.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

11 more declarations are in [`Filter.lean`](lean/Filter.lean).

### [`FilterPrefix.lean`](lean/unverified/FilterPrefix.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `minCube_eq_of_certificate` · line 45 · unverified · axioms unavailable

```lean
lemma minCube_eq_of_certificate (k c d : ℕ)
    (_hc : 0 < c) (hl : ((c : ℤ) - 1)^3 < (k : ℤ)^2)
    (he : (c : ℤ)^3 - (k : ℤ)^2 = (d : ℤ)) : minCube k = d
```

- `minSquare_eq_of_certificate` · line 60 · unverified · axioms unavailable

```lean
lemma minSquare_eq_of_certificate (k s d : ℕ)
    (hs : 0 < s) (hl : ((s : ℤ) - 1)^2 < (k : ℤ)^3)
    (he : (s : ℤ)^2 - (k : ℤ)^3 = (d : ℤ)) : minSquare k = d
```

- `sixth_power_mem` · line 78 · unverified · axioms unavailable

```lean
lemma sixth_power_mem (t : ℕ) (ht : 0 < t) : P (t^6)
```

- `mem_68` · line 93 · unverified · axioms unavailable

```lean
lemma mem_68 : P 68
```

- `mem_120` · line 98 · unverified · axioms unavailable

```lean
lemma mem_120 : P 120
```

- `cubeRoot_spec` · line 108 · unverified · axioms unavailable

```lean
lemma cubeRoot_spec (k : ℕ) (hk : 0 < k) :
    (cubeRoot k - 1)^3 < k^2 ∧ k^2 ≤ (cubeRoot k)^3
```

- `squareRoot_spec` · line 116 · unverified · axioms unavailable

```lean
lemma squareRoot_spec (k : ℕ) (hk : 0 < k) :
    (squareRoot k - 1)^2 < k^3 ∧ k^3 ≤ (squareRoot k)^2
```

- `minCube_formula` · line 124 · unverified · axioms unavailable

```lean
lemma minCube_formula (k : ℕ) (hk : 0 < k) :
    minCube k = cubeRoot k ^ 3 - k ^ 2
```

- `minSquare_formula` · line 135 · unverified · axioms unavailable

```lean
lemma minSquare_formula (k : ℕ) (hk : 0 < k) :
    minSquare k = squareRoot k ^ 2 - k ^ 3
```

- `P_iff_testP` · line 151 · unverified · axioms unavailable

```lean
lemma P_iff_testP (k : ℕ) : P k ↔ testP k
```

- `initial_segment` · line 157 · unverified · axioms unavailable

```lean
lemma initial_segment (k : ℕ) (hk : k ≤ 120) :
    P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `minCube_cube_zero` · line 166 · unverified · axioms unavailable

```lean
lemma minCube_cube_zero (t : ℕ) : minCube (t^3) = 0
```

- `minSquare_square_zero` · line 173 · unverified · axioms unavailable

```lean
lemma minSquare_square_zero (t : ℕ) : minSquare (t^2) = 0
```

- `zero_gaps_iff` · line 180 · unverified · axioms unavailable

```lean
lemma zero_gaps_iff (k : ℕ) (hk : 0 < k) :
    (minCube k = 0 ∧ minSquare k = 0) ↔ ∃ t : ℕ, k = t^6
```

- `square_or_cube_mem_iff` · line 208 · unverified · axioms unavailable

```lean
lemma square_or_cube_mem_iff (k : ℕ) (hk : 0 < k)
    (hpow : (∃ t : ℕ, k = t^2) ∨ ∃ t : ℕ, k = t^3) :
    P k ↔ ∃ t : ℕ, k = t^6
```

- `enumerator_strictMono` · line 230 · unverified · axioms unavailable

```lean
lemma enumerator_strictMono : StrictMono enumerator
```

- `enumerator_mem` · line 242 · unverified · axioms unavailable

```lean
lemma enumerator_mem (n : ℕ) : P (enumerator n)
```

- `P_infinite` · line 253 · unverified · axioms unavailable

```lean
lemma P_infinite : (Set.ofPred P).Infinite
```

- `enumerator_surjective_of_classification` · line 258 · unverified · axioms unavailable

```lean
lemma enumerator_surjective_of_classification
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6) :
    ∀ k, P k → ∃ n, enumerator n = k
```

- `a_eq_enumerator_of_classification` · line 278 · unverified · axioms unavailable

```lean
lemma a_eq_enumerator_of_classification
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6) (n : ℕ) :
    a (n+1) = enumerator n
```

- `expected_eq` · line 297 · unverified · axioms unavailable

```lean
lemma expected_eq (n : ℕ) (hn : 5 ≤ n) : expected n = (n-2)^6
```

- `expected_recurrence` · line 302 · unverified · axioms unavailable

```lean
lemma expected_recurrence (n : ℕ) (hn : 11 < n) :
    (expected n : ℤ) = 7 * expected (n-1) - 21 * expected (n-2) +
      35 * expected (n-3) - 35 * expected (n-4) + 21 * expected (n-5) -
      7 * expected (n-6) + expected (n-7)
```

- `expected_generating_function` · line 320 · unverified · axioms unavailable

```lean
lemma expected_generating_function :
    (mk fun n => (expected n : ℚ)) * (1-X)^7 =
      X*(1+57*X-359*X^2+953*X^3-888*X^4+1352*X^5-895*X^6+
        1001*X^7-771*X^8+325*X^9-56*X^10)
```

- `expected_succ_eq_enumerator` · line 352 · unverified · axioms unavailable

```lean
lemma expected_succ_eq_enumerator (n : ℕ) : expected (n+1) = enumerator n
```

- `a_eq_expected_of_classification` · line 358 · unverified · axioms unavailable

```lean
lemma a_eq_expected_of_classification
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6)
    (n : ℕ) (hn : 0 < n) : a n = expected n
```

- `classification_implies_claim` · line 364 · unverified · axioms unavailable

```lean
lemma classification_implies_claim
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6) : Claim
```

- `claim_implies_a_eq_expected` · line 386 · unverified · axioms unavailable

```lean
lemma claim_implies_a_eq_expected (h : Claim) (n : ℕ) (hn : 0 < n) :
    a n = expected n
```

- `claim_implies_classification` · line 400 · unverified · axioms unavailable

```lean
lemma claim_implies_classification (h : Claim) :
    ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6
```

- `claim_iff_classification` · line 418 · unverified · axioms unavailable

```lean
lemma claim_iff_classification : Claim ↔
    ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6
```

- `root_equation` · line 423 · unverified · axioms unavailable

```lean
lemma root_equation (k : ℕ) (hk : P k) :
    squareRoot k ^ 2 + k^2 = cubeRoot k ^ 3 + k^3
```

- `common_divisor_squareRoot` · line 432 · unverified · axioms unavailable

```lean
lemma common_divisor_squareRoot (k g : ℕ) (hk : P k)
    (hgk : g ∣ k) (hgc : g ∣ cubeRoot k) : g ∣ squareRoot k
```

- `reduced_parameters` · line 444 · unverified · axioms unavailable

```lean
lemma reduced_parameters (k : ℕ) (hk : P k) :
    ∃ g n m p : ℕ, 0 < g ∧ k = g*n ∧ cubeRoot k = g*m ∧ squareRoot k = g*p ∧
      Nat.Coprime n m ∧ p^2+n^2 = g*(n^3+m^3) ∧ n^2 ≤ g*m^3 ∧
      (g : ℤ)*m^3 - n^2 < 3*(m : ℤ)^2
```

- `quintic_solution_mem` · line 485 · unverified · axioms unavailable

```lean
lemma quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n)
    (he : p^2 = n^5+n^3+1) : P (n*(n^2+1))
```

- `quintic_two_not_square` · line 517 · unverified · axioms unavailable

```lean
lemma quintic_two_not_square (n p : ℕ) : p^2 ≠ n^5+2*n^3+2
```

- `claim_implies_quintic_classification` · line 525 · unverified · axioms unavailable

```lean
lemma claim_implies_quintic_classification (h : Claim) (n p : ℕ) (hn : 2 ≤ n)
    (he : p^2 = n^5+n^3+1) : n = 4
```

- `near_polynomial_positive` · line 556 · unverified · axioms unavailable

```lean
lemma near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
    0 < 4*t^9-15*t^8+8*t^6-12*t^4+2*t^3-4*t^2-3
```

- `near_cube_bound` · line 565 · unverified · axioms unavailable

```lean
lemma near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    (t^6+r)^2 ≤ (t^4+1)^3
```

- `near_separation` · line 575 · unverified · axioms unavailable

```lean
lemma near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    4*((t^6+r)^3+(t^4+1)^3-(t^6+r)^2) < (2*t^9+3*t^3*r+1)^2
```

- `not_mem_near_sixth_power` · line 587 · unverified · axioms unavailable

```lean
lemma not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    ¬ P (t^6+r)
```

- `before_polynomial_positive` · line 630 · unverified · axioms unavailable

```lean
lemma before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
    0 < 4*t^9-3*t^8-8*t^7-6*t^4+1
```

6,573 more declarations are in [`FilterPrefix.lean`](lean/unverified/FilterPrefix.lean).

### [`FilterSmall.lean`](lean/FilterSmall.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

112 more declarations are in [`FilterSmall.lean`](lean/FilterSmall.lean).

### [`Finite.lean`](lean/Finite.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.initial_segment_10000` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment_10000 (k : ℕ) (hk : k ≤ 10000) :
  OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120 ∨ k = 729 ∨ k = 4096
```

### [`FiniteBlocks.lean`](lean/FiniteBlocks.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.check_0` · line 427 · verified · axioms `propext`

```lean
OMA.A070931Work.check_0 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 0) ↔ ↑k + 0 = 1 ∨ ↑k + 0 = 64 ∨ ↑k + 0 = 68 ∨ ↑k + 0 = 120 ∨ ↑k + 0 = 729 ∨ ↑k + 0 = 4096
```

- `OMA.A070931Work.check_100` · line 430 · verified · axioms `propext`

```lean
OMA.A070931Work.check_100 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 100) ↔
    ↑k + 100 = 1 ∨ ↑k + 100 = 64 ∨ ↑k + 100 = 68 ∨ ↑k + 100 = 120 ∨ ↑k + 100 = 729 ∨ ↑k + 100 = 4096
```

- `OMA.A070931Work.check_200` · line 433 · verified · axioms `propext`

```lean
OMA.A070931Work.check_200 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 200) ↔
    ↑k + 200 = 1 ∨ ↑k + 200 = 64 ∨ ↑k + 200 = 68 ∨ ↑k + 200 = 120 ∨ ↑k + 200 = 729 ∨ ↑k + 200 = 4096
```

- `OMA.A070931Work.check_300` · line 436 · verified · axioms `propext`

```lean
OMA.A070931Work.check_300 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 300) ↔
    ↑k + 300 = 1 ∨ ↑k + 300 = 64 ∨ ↑k + 300 = 68 ∨ ↑k + 300 = 120 ∨ ↑k + 300 = 729 ∨ ↑k + 300 = 4096
```

- `OMA.A070931Work.check_400` · line 439 · verified · axioms `propext`

```lean
OMA.A070931Work.check_400 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 400) ↔
    ↑k + 400 = 1 ∨ ↑k + 400 = 64 ∨ ↑k + 400 = 68 ∨ ↑k + 400 = 120 ∨ ↑k + 400 = 729 ∨ ↑k + 400 = 4096
```

- `OMA.A070931Work.check_500` · line 442 · verified · axioms `propext`

```lean
OMA.A070931Work.check_500 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 500) ↔
    ↑k + 500 = 1 ∨ ↑k + 500 = 64 ∨ ↑k + 500 = 68 ∨ ↑k + 500 = 120 ∨ ↑k + 500 = 729 ∨ ↑k + 500 = 4096
```

- `OMA.A070931Work.check_600` · line 445 · verified · axioms `propext`

```lean
OMA.A070931Work.check_600 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 600) ↔
    ↑k + 600 = 1 ∨ ↑k + 600 = 64 ∨ ↑k + 600 = 68 ∨ ↑k + 600 = 120 ∨ ↑k + 600 = 729 ∨ ↑k + 600 = 4096
```

- `OMA.A070931Work.check_700` · line 448 · verified · axioms `propext`

```lean
OMA.A070931Work.check_700 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 700) ↔
    ↑k + 700 = 1 ∨ ↑k + 700 = 64 ∨ ↑k + 700 = 68 ∨ ↑k + 700 = 120 ∨ ↑k + 700 = 729 ∨ ↑k + 700 = 4096
```

- `OMA.A070931Work.check_800` · line 451 · verified · axioms `propext`

```lean
OMA.A070931Work.check_800 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 800) ↔
    ↑k + 800 = 1 ∨ ↑k + 800 = 64 ∨ ↑k + 800 = 68 ∨ ↑k + 800 = 120 ∨ ↑k + 800 = 729 ∨ ↑k + 800 = 4096
```

- `OMA.A070931Work.check_900` · line 454 · verified · axioms `propext`

```lean
OMA.A070931Work.check_900 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 900) ↔
    ↑k + 900 = 1 ∨ ↑k + 900 = 64 ∨ ↑k + 900 = 68 ∨ ↑k + 900 = 120 ∨ ↑k + 900 = 729 ∨ ↑k + 900 = 4096
```

- `OMA.A070931Work.check_1000` · line 457 · verified · axioms `propext`

```lean
OMA.A070931Work.check_1000 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 1000) ↔
    ↑k + 1000 = 1 ∨ ↑k + 1000 = 64 ∨ ↑k + 1000 = 68 ∨ ↑k + 1000 = 120 ∨ ↑k + 1000 = 729 ∨ ↑k + 1000 = 4096
```

90 more declarations are in [`FiniteBlocks.lean`](lean/FiniteBlocks.lean).

### [`Gcd.lean`](lean/Gcd.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

### [`Modular.lean`](lean/Modular.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

12 more declarations are in [`Modular.lean`](lean/Modular.lean).

### [`ModularMore.lean`](lean/ModularMore.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

15 more declarations are in [`ModularMore.lean`](lean/ModularMore.lean).

### [`Near.lean`](lean/Near.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

### [`Prefix.lean`](lean/unverified/Prefix.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `minCube_eq_of_certificate` · line 45 · unverified · axioms unavailable

```lean
lemma minCube_eq_of_certificate (k c d : ℕ)
    (_hc : 0 < c) (hl : ((c : ℤ) - 1)^3 < (k : ℤ)^2)
    (he : (c : ℤ)^3 - (k : ℤ)^2 = (d : ℤ)) : minCube k = d
```

- `minSquare_eq_of_certificate` · line 60 · unverified · axioms unavailable

```lean
lemma minSquare_eq_of_certificate (k s d : ℕ)
    (hs : 0 < s) (hl : ((s : ℤ) - 1)^2 < (k : ℤ)^3)
    (he : (s : ℤ)^2 - (k : ℤ)^3 = (d : ℤ)) : minSquare k = d
```

- `sixth_power_mem` · line 78 · unverified · axioms unavailable

```lean
lemma sixth_power_mem (t : ℕ) (ht : 0 < t) : P (t^6)
```

- `mem_68` · line 93 · unverified · axioms unavailable

```lean
lemma mem_68 : P 68
```

- `mem_120` · line 98 · unverified · axioms unavailable

```lean
lemma mem_120 : P 120
```

- `cubeRoot_spec` · line 108 · unverified · axioms unavailable

```lean
lemma cubeRoot_spec (k : ℕ) (hk : 0 < k) :
    (cubeRoot k - 1)^3 < k^2 ∧ k^2 ≤ (cubeRoot k)^3
```

- `squareRoot_spec` · line 116 · unverified · axioms unavailable

```lean
lemma squareRoot_spec (k : ℕ) (hk : 0 < k) :
    (squareRoot k - 1)^2 < k^3 ∧ k^3 ≤ (squareRoot k)^2
```

- `minCube_formula` · line 124 · unverified · axioms unavailable

```lean
lemma minCube_formula (k : ℕ) (hk : 0 < k) :
    minCube k = cubeRoot k ^ 3 - k ^ 2
```

- `minSquare_formula` · line 135 · unverified · axioms unavailable

```lean
lemma minSquare_formula (k : ℕ) (hk : 0 < k) :
    minSquare k = squareRoot k ^ 2 - k ^ 3
```

- `P_iff_testP` · line 151 · unverified · axioms unavailable

```lean
lemma P_iff_testP (k : ℕ) : P k ↔ testP k
```

- `initial_segment` · line 157 · unverified · axioms unavailable

```lean
lemma initial_segment (k : ℕ) (hk : k ≤ 120) :
    P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `minCube_cube_zero` · line 166 · unverified · axioms unavailable

```lean
lemma minCube_cube_zero (t : ℕ) : minCube (t^3) = 0
```

- `minSquare_square_zero` · line 173 · unverified · axioms unavailable

```lean
lemma minSquare_square_zero (t : ℕ) : minSquare (t^2) = 0
```

- `zero_gaps_iff` · line 180 · unverified · axioms unavailable

```lean
lemma zero_gaps_iff (k : ℕ) (hk : 0 < k) :
    (minCube k = 0 ∧ minSquare k = 0) ↔ ∃ t : ℕ, k = t^6
```

- `square_or_cube_mem_iff` · line 208 · unverified · axioms unavailable

```lean
lemma square_or_cube_mem_iff (k : ℕ) (hk : 0 < k)
    (hpow : (∃ t : ℕ, k = t^2) ∨ ∃ t : ℕ, k = t^3) :
    P k ↔ ∃ t : ℕ, k = t^6
```

- `enumerator_strictMono` · line 230 · unverified · axioms unavailable

```lean
lemma enumerator_strictMono : StrictMono enumerator
```

- `enumerator_mem` · line 242 · unverified · axioms unavailable

```lean
lemma enumerator_mem (n : ℕ) : P (enumerator n)
```

- `P_infinite` · line 253 · unverified · axioms unavailable

```lean
lemma P_infinite : (Set.ofPred P).Infinite
```

- `enumerator_surjective_of_classification` · line 258 · unverified · axioms unavailable

```lean
lemma enumerator_surjective_of_classification
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6) :
    ∀ k, P k → ∃ n, enumerator n = k
```

- `a_eq_enumerator_of_classification` · line 278 · unverified · axioms unavailable

```lean
lemma a_eq_enumerator_of_classification
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6) (n : ℕ) :
    a (n+1) = enumerator n
```

- `expected_eq` · line 297 · unverified · axioms unavailable

```lean
lemma expected_eq (n : ℕ) (hn : 5 ≤ n) : expected n = (n-2)^6
```

- `expected_recurrence` · line 302 · unverified · axioms unavailable

```lean
lemma expected_recurrence (n : ℕ) (hn : 11 < n) :
    (expected n : ℤ) = 7 * expected (n-1) - 21 * expected (n-2) +
      35 * expected (n-3) - 35 * expected (n-4) + 21 * expected (n-5) -
      7 * expected (n-6) + expected (n-7)
```

- `expected_generating_function` · line 320 · unverified · axioms unavailable

```lean
lemma expected_generating_function :
    (mk fun n => (expected n : ℚ)) * (1-X)^7 =
      X*(1+57*X-359*X^2+953*X^3-888*X^4+1352*X^5-895*X^6+
        1001*X^7-771*X^8+325*X^9-56*X^10)
```

- `expected_succ_eq_enumerator` · line 352 · unverified · axioms unavailable

```lean
lemma expected_succ_eq_enumerator (n : ℕ) : expected (n+1) = enumerator n
```

- `a_eq_expected_of_classification` · line 358 · unverified · axioms unavailable

```lean
lemma a_eq_expected_of_classification
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6)
    (n : ℕ) (hn : 0 < n) : a n = expected n
```

- `classification_implies_claim` · line 364 · unverified · axioms unavailable

```lean
lemma classification_implies_claim
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6) : Claim
```

- `claim_implies_a_eq_expected` · line 386 · unverified · axioms unavailable

```lean
lemma claim_implies_a_eq_expected (h : Claim) (n : ℕ) (hn : 0 < n) :
    a n = expected n
```

- `claim_implies_classification` · line 400 · unverified · axioms unavailable

```lean
lemma claim_implies_classification (h : Claim) :
    ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6
```

- `claim_iff_classification` · line 418 · unverified · axioms unavailable

```lean
lemma claim_iff_classification : Claim ↔
    ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6
```

- `check_0` · line 427 · unverified · axioms unavailable

```lean
private lemma check_0 : ∀ k : Fin 100, testP (k.val+0) ↔
    (k.val+0) = 1 ∨ (k.val+0) = 64 ∨ (k.val+0) = 68 ∨ (k.val+0) = 120 ∨ (k.val+0) = 729 ∨ (k.val+0) = 4096 ∨ (k.val+0) = 15625 ∨ (k.val+0) = 46656 ∨ (k.val+0) = 117649 ∨ (k.val+0) = 262144 ∨ (k.val+0) = 531441
```

- `check_100` · line 430 · unverified · axioms unavailable

```lean
private lemma check_100 : ∀ k : Fin 100, testP (k.val+100) ↔
    (k.val+100) = 1 ∨ (k.val+100) = 64 ∨ (k.val+100) = 68 ∨ (k.val+100) = 120 ∨ (k.val+100) = 729 ∨ (k.val+100) = 4096 ∨ (k.val+100) = 15625 ∨ (k.val+100) = 46656 ∨ (k.val+100) = 117649 ∨ (k.val+100) = 262144 ∨ (k.val+100) = 531441
```

- `check_200` · line 433 · unverified · axioms unavailable

```lean
private lemma check_200 : ∀ k : Fin 100, testP (k.val+200) ↔
    (k.val+200) = 1 ∨ (k.val+200) = 64 ∨ (k.val+200) = 68 ∨ (k.val+200) = 120 ∨ (k.val+200) = 729 ∨ (k.val+200) = 4096 ∨ (k.val+200) = 15625 ∨ (k.val+200) = 46656 ∨ (k.val+200) = 117649 ∨ (k.val+200) = 262144 ∨ (k.val+200) = 531441
```

- `check_300` · line 436 · unverified · axioms unavailable

```lean
private lemma check_300 : ∀ k : Fin 100, testP (k.val+300) ↔
    (k.val+300) = 1 ∨ (k.val+300) = 64 ∨ (k.val+300) = 68 ∨ (k.val+300) = 120 ∨ (k.val+300) = 729 ∨ (k.val+300) = 4096 ∨ (k.val+300) = 15625 ∨ (k.val+300) = 46656 ∨ (k.val+300) = 117649 ∨ (k.val+300) = 262144 ∨ (k.val+300) = 531441
```

- `check_400` · line 439 · unverified · axioms unavailable

```lean
private lemma check_400 : ∀ k : Fin 100, testP (k.val+400) ↔
    (k.val+400) = 1 ∨ (k.val+400) = 64 ∨ (k.val+400) = 68 ∨ (k.val+400) = 120 ∨ (k.val+400) = 729 ∨ (k.val+400) = 4096 ∨ (k.val+400) = 15625 ∨ (k.val+400) = 46656 ∨ (k.val+400) = 117649 ∨ (k.val+400) = 262144 ∨ (k.val+400) = 531441
```

- `check_500` · line 442 · unverified · axioms unavailable

```lean
private lemma check_500 : ∀ k : Fin 100, testP (k.val+500) ↔
    (k.val+500) = 1 ∨ (k.val+500) = 64 ∨ (k.val+500) = 68 ∨ (k.val+500) = 120 ∨ (k.val+500) = 729 ∨ (k.val+500) = 4096 ∨ (k.val+500) = 15625 ∨ (k.val+500) = 46656 ∨ (k.val+500) = 117649 ∨ (k.val+500) = 262144 ∨ (k.val+500) = 531441
```

- `check_600` · line 445 · unverified · axioms unavailable

```lean
private lemma check_600 : ∀ k : Fin 100, testP (k.val+600) ↔
    (k.val+600) = 1 ∨ (k.val+600) = 64 ∨ (k.val+600) = 68 ∨ (k.val+600) = 120 ∨ (k.val+600) = 729 ∨ (k.val+600) = 4096 ∨ (k.val+600) = 15625 ∨ (k.val+600) = 46656 ∨ (k.val+600) = 117649 ∨ (k.val+600) = 262144 ∨ (k.val+600) = 531441
```

- `check_700` · line 448 · unverified · axioms unavailable

```lean
private lemma check_700 : ∀ k : Fin 100, testP (k.val+700) ↔
    (k.val+700) = 1 ∨ (k.val+700) = 64 ∨ (k.val+700) = 68 ∨ (k.val+700) = 120 ∨ (k.val+700) = 729 ∨ (k.val+700) = 4096 ∨ (k.val+700) = 15625 ∨ (k.val+700) = 46656 ∨ (k.val+700) = 117649 ∨ (k.val+700) = 262144 ∨ (k.val+700) = 531441
```

- `check_800` · line 451 · unverified · axioms unavailable

```lean
private lemma check_800 : ∀ k : Fin 100, testP (k.val+800) ↔
    (k.val+800) = 1 ∨ (k.val+800) = 64 ∨ (k.val+800) = 68 ∨ (k.val+800) = 120 ∨ (k.val+800) = 729 ∨ (k.val+800) = 4096 ∨ (k.val+800) = 15625 ∨ (k.val+800) = 46656 ∨ (k.val+800) = 117649 ∨ (k.val+800) = 262144 ∨ (k.val+800) = 531441
```

- `check_900` · line 454 · unverified · axioms unavailable

```lean
private lemma check_900 : ∀ k : Fin 100, testP (k.val+900) ↔
    (k.val+900) = 1 ∨ (k.val+900) = 64 ∨ (k.val+900) = 68 ∨ (k.val+900) = 120 ∨ (k.val+900) = 729 ∨ (k.val+900) = 4096 ∨ (k.val+900) = 15625 ∨ (k.val+900) = 46656 ∨ (k.val+900) = 117649 ∨ (k.val+900) = 262144 ∨ (k.val+900) = 531441
```

- `check_1000` · line 457 · unverified · axioms unavailable

```lean
private lemma check_1000 : ∀ k : Fin 100, testP (k.val+1000) ↔
    (k.val+1000) = 1 ∨ (k.val+1000) = 64 ∨ (k.val+1000) = 68 ∨ (k.val+1000) = 120 ∨ (k.val+1000) = 729 ∨ (k.val+1000) = 4096 ∨ (k.val+1000) = 15625 ∨ (k.val+1000) = 46656 ∨ (k.val+1000) = 117649 ∨ (k.val+1000) = 262144 ∨ (k.val+1000) = 531441
```

5,305 more declarations are in [`Prefix.lean`](lean/unverified/Prefix.lean).

### [`Quartic.lean`](lean/Quartic.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

4 more declarations are in [`Quartic.lean`](lean/Quartic.lean).

### [`QuarticAudit.lean`](lean/QuarticAudit.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.check_0` · line 632 · verified · axioms `propext`

```lean
OMA.A070931Work.check_0 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 0) ↔ ↑k + 0 = 1 ∨ ↑k + 0 = 64 ∨ ↑k + 0 = 68 ∨ ↑k + 0 = 120 ∨ ↑k + 0 = 729 ∨ ↑k + 0 = 4096
```

105 more declarations are in [`QuarticAudit.lean`](lean/QuarticAudit.lean).

### [`Recurrence.lean`](lean/Recurrence.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

17 more declarations are in [`Recurrence.lean`](lean/Recurrence.lean).

### [`SalvageExtended.lean`](lean/SalvageExtended.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.check_0` · line 632 · verified · axioms `propext`

```lean
OMA.A070931Work.check_0 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 0) ↔ ↑k + 0 = 1 ∨ ↑k + 0 = 64 ∨ ↑k + 0 = 68 ∨ ↑k + 0 = 120 ∨ ↑k + 0 = 729 ∨ ↑k + 0 = 4096
```

110 more declarations are in [`SalvageExtended.lean`](lean/SalvageExtended.lean).

### [`SalvageMore.lean`](lean/SalvageMore.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.check_0` · line 632 · verified · axioms `propext`

```lean
OMA.A070931Work.check_0 (k : Fin 100) :
  OMA.A070931Work.testP (↑k + 0) ↔ ↑k + 0 = 1 ∨ ↑k + 0 = 64 ∨ ↑k + 0 = 68 ∨ ↑k + 0 = 120 ∨ ↑k + 0 = 729 ∨ ↑k + 0 = 4096
```

113 more declarations are in [`SalvageMore.lean`](lean/SalvageMore.lean).

### [`Scratch.lean`](lean/Scratch.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

### [`SquareBoth.lean`](lean/SquareBoth.lean)

**verified.**

- `OMA.A070931Work.minCube_eq_of_certificate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_eq_of_certificate (k c d : ℕ) (_hc : 0 < c) (hl : (↑c - 1) ^ 3 < ↑k ^ 2)
  (he : ↑c ^ 3 - ↑k ^ 2 = ↑d) : OMA.S_oeis_a070931.minCube k = d
```

- `OMA.A070931Work.minSquare_eq_of_certificate` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_eq_of_certificate (k s d : ℕ) (hs : 0 < s) (hl : (↑s - 1) ^ 2 < ↑k ^ 3)
  (he : ↑s ^ 2 - ↑k ^ 3 = ↑d) : OMA.S_oeis_a070931.minSquare k = d
```

- `OMA.A070931Work.sixth_power_mem` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.sixth_power_mem (t : ℕ) (ht : 0 < t) : OMA.S_oeis_a070931.P (t ^ 6)
```

- `OMA.A070931Work.mem_68` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_68 : OMA.S_oeis_a070931.P 68
```

- `OMA.A070931Work.mem_120` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.mem_120 : OMA.S_oeis_a070931.P 120
```

- `OMA.A070931Work.cubeRoot_spec` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.cubeRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.cubeRoot k - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ OMA.A070931Work.cubeRoot k ^ 3
```

- `OMA.A070931Work.squareRoot_spec` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.squareRoot_spec (k : ℕ) (hk : 0 < k) :
  (OMA.A070931Work.squareRoot k - 1) ^ 2 < k ^ 3 ∧ k ^ 3 ≤ OMA.A070931Work.squareRoot k ^ 2
```

- `OMA.A070931Work.minCube_formula` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = OMA.A070931Work.cubeRoot k ^ 3 - k ^ 2
```

- `OMA.A070931Work.minSquare_formula` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_formula (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minSquare k = OMA.A070931Work.squareRoot k ^ 2 - k ^ 3
```

- `OMA.A070931Work.P_iff_testP` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_iff_testP (k : ℕ) : OMA.S_oeis_a070931.P k ↔ OMA.A070931Work.testP k
```

- `OMA.A070931Work.initial_segment` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.initial_segment (k : ℕ) (hk : k ≤ 120) : OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120
```

- `OMA.A070931Work.minCube_cube_zero` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minCube_cube_zero (t : ℕ) : OMA.S_oeis_a070931.minCube (t ^ 3) = 0
```

- `OMA.A070931Work.minSquare_square_zero` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.minSquare_square_zero (t : ℕ) : OMA.S_oeis_a070931.minSquare (t ^ 2) = 0
```

- `OMA.A070931Work.zero_gaps_iff` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.zero_gaps_iff (k : ℕ) (hk : 0 < k) :
  OMA.S_oeis_a070931.minCube k = 0 ∧ OMA.S_oeis_a070931.minSquare k = 0 ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.square_or_cube_mem_iff` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.square_or_cube_mem_iff (k : ℕ) (hk : 0 < k) (hpow : (∃ t, k = t ^ 2) ∨ ∃ t, k = t ^ 3) :
  OMA.S_oeis_a070931.P k ↔ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.enumerator_strictMono` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_strictMono : StrictMono OMA.A070931Work.enumerator
```

- `OMA.A070931Work.enumerator_mem` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_mem (n : ℕ) : OMA.S_oeis_a070931.P (OMA.A070931Work.enumerator n)
```

- `OMA.A070931Work.P_infinite` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.P_infinite : (Set.ofPred OMA.S_oeis_a070931.P).Infinite
```

- `OMA.A070931Work.enumerator_surjective_of_classification` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.enumerator_surjective_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (k : ℕ) :
  OMA.S_oeis_a070931.P k → ∃ n, OMA.A070931Work.enumerator n = k
```

- `OMA.A070931Work.a_eq_enumerator_of_classification` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_enumerator_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) :
  OMA.S_oeis_a070931.a (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.expected_eq` · line 297 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_eq (n : ℕ) (hn : 5 ≤ n) : OMA.A070931Work.expected n = (n - 2) ^ 6
```

- `OMA.A070931Work.expected_recurrence` · line 302 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_recurrence (n : ℕ) (hn : 11 < n) :
  ↑(OMA.A070931Work.expected n) =
    7 * ↑(OMA.A070931Work.expected (n - 1)) - 21 * ↑(OMA.A070931Work.expected (n - 2)) +
              35 * ↑(OMA.A070931Work.expected (n - 3)) -
            35 * ↑(OMA.A070931Work.expected (n - 4)) +
          21 * ↑(OMA.A070931Work.expected (n - 5)) -
        7 * ↑(OMA.A070931Work.expected (n - 6)) +
      ↑(OMA.A070931Work.expected (n - 7))
```

- `OMA.A070931Work.expected_generating_function` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_generating_function :
  (PowerSeries.mk fun n => ↑(OMA.A070931Work.expected n)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X *
      (1 + 57 * PowerSeries.X - 359 * PowerSeries.X ^ 2 + 953 * PowerSeries.X ^ 3 - 888 * PowerSeries.X ^ 4 +
                  1352 * PowerSeries.X ^ 5 -
                895 * PowerSeries.X ^ 6 +
              1001 * PowerSeries.X ^ 7 -
            771 * PowerSeries.X ^ 8 +
          325 * PowerSeries.X ^ 9 -
        56 * PowerSeries.X ^ 10)
```

- `OMA.A070931Work.expected_succ_eq_enumerator` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.expected_succ_eq_enumerator (n : ℕ) : OMA.A070931Work.expected (n + 1) = OMA.A070931Work.enumerator n
```

- `OMA.A070931Work.a_eq_expected_of_classification` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.a_eq_expected_of_classification
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.classification_implies_claim` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.classification_implies_claim
  (h : ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6) : OMA.A070931Work.Claim
```

- `OMA.A070931Work.claim_implies_a_eq_expected` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_a_eq_expected (h : OMA.A070931Work.Claim) (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a070931.a n = OMA.A070931Work.expected n
```

- `OMA.A070931Work.claim_implies_classification` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_classification (h : OMA.A070931Work.Claim) (k : ℕ) :
  OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.claim_iff_classification` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_iff_classification :
  OMA.A070931Work.Claim ↔ ∀ (k : ℕ), OMA.S_oeis_a070931.P k → k = 68 ∨ k = 120 ∨ ∃ t, k = t ^ 6
```

- `OMA.A070931Work.root_equation` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.root_equation (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  OMA.A070931Work.squareRoot k ^ 2 + k ^ 2 = OMA.A070931Work.cubeRoot k ^ 3 + k ^ 3
```

- `OMA.A070931Work.common_divisor_squareRoot` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.common_divisor_squareRoot (k g : ℕ) (hk : OMA.S_oeis_a070931.P k) (hgk : g ∣ k)
  (hgc : g ∣ OMA.A070931Work.cubeRoot k) : g ∣ OMA.A070931Work.squareRoot k
```

- `OMA.A070931Work.reduced_parameters` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.reduced_parameters (k : ℕ) (hk : OMA.S_oeis_a070931.P k) :
  ∃ g n m p,
    0 < g ∧
      k = g * n ∧
        OMA.A070931Work.cubeRoot k = g * m ∧
          OMA.A070931Work.squareRoot k = g * p ∧
            n.Coprime m ∧ p ^ 2 + n ^ 2 = g * (n ^ 3 + m ^ 3) ∧ n ^ 2 ≤ g * m ^ 3 ∧ ↑g * ↑m ^ 3 - ↑n ^ 2 < 3 * ↑m ^ 2
```

- `OMA.A070931Work.quintic_solution_mem` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n) (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) :
  OMA.S_oeis_a070931.P (n * (n ^ 2 + 1))
```

- `OMA.A070931Work.quintic_two_not_square` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A070931Work.quintic_two_not_square (n p : ℕ) : p ^ 2 ≠ n ^ 5 + 2 * n ^ 3 + 2
```

- `OMA.A070931Work.claim_implies_quintic_classification` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.claim_implies_quintic_classification (h : OMA.A070931Work.Claim) (n p : ℕ) (hn : 2 ≤ n)
  (he : p ^ 2 = n ^ 5 + n ^ 3 + 1) : n = 4
```

- `OMA.A070931Work.near_polynomial_positive` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
  0 < 4 * t ^ 9 - 15 * t ^ 8 + 8 * t ^ 6 - 12 * t ^ 4 + 2 * t ^ 3 - 4 * t ^ 2 - 3
```

- `OMA.A070931Work.near_cube_bound` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) : (t ^ 6 + r) ^ 2 ≤ (t ^ 4 + 1) ^ 3
```

- `OMA.A070931Work.near_separation` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  4 * ((t ^ 6 + r) ^ 3 + (t ^ 4 + 1) ^ 3 - (t ^ 6 + r) ^ 2) < (2 * t ^ 9 + 3 * t ^ 3 * r + 1) ^ 2
```

- `OMA.A070931Work.not_mem_near_sixth_power` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
  ¬OMA.S_oeis_a070931.P (t ^ 6 + r)
```

- `OMA.A070931Work.before_polynomial_positive` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A070931Work.before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) : 0 < 4 * t ^ 9 - 3 * t ^ 8 - 8 * t ^ 7 - 6 * t ^ 4 + 1
```

42 more declarations are in [`SquareBoth.lean`](lean/SquareBoth.lean).

### [`SquarePred.lean`](lean/SquarePred.lean)

**verified.**

71 declarations are in [`SquarePred.lean`](lean/SquarePred.lean).

### [`SquareSucc.lean`](lean/SquareSucc.lean)

**verified.**

58 declarations are in [`SquareSucc.lean`](lean/SquareSucc.lean).

### [`SquareSuccAll.lean`](lean/SquareSuccAll.lean)

**verified.**

69 declarations are in [`SquareSuccAll.lean`](lean/SquareSuccAll.lean).

### [`salvage-previous.lean`](lean/salvage-previous.lean)

**verified.**

150 declarations are in [`salvage-previous.lean`](lean/salvage-previous.lean).

### [`salvage-ungrouped.lean`](lean/unverified/salvage-ungrouped.lean)

**unverified — fails.**

First error

> 20-minute limit reached

6,651 declarations are in [`salvage-ungrouped.lean`](lean/unverified/salvage-ungrouped.lean).

### [`Salvage.lean`](lean/unverified/Salvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

6,717 declarations are in [`Salvage.lean`](lean/unverified/Salvage.lean).

## Beaten and unfiled work

- [`oeis-a070931.lean`](unfiled/oeis-a070931.lean) · unfiled · Proof attempt for A070931: Numbers k such that the smallest integer value >= 0 of the form x^3 - k^2 equals the smallest integer value >= 0 of the form x^2 - · `type_of% @OMA.S_oeis_a070931.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
