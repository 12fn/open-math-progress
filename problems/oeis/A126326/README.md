# oeis-a126326

A126326: a(1) = 1; for n>1, a(n) = smallest number which is not a sum or product or power of any subset of the numbers a(1) to a(n-1).

[Left to Solve](https://lefttosolve.com/p/oeis-a126326) · [OEIS A126326](https://oeis.org/A126326)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T11:51:48Z
- Time spent · 148 min
- Outcome · released (gap)

**Approach.** Represent subset sums by exact interval unions; prove the symmetric and paired gap updates; certify the actual greedy sequence through 500; identify the generating-function assertion with the recurrence; normalize stride-6q subsequences using C^3=2D and exclude qth powers by periodic modular certificates for q=2,3,5,7,11. Also test product and earlier-base power obstructions through index 100000 by exact batch GCD and divisor-subset searches.

**Where it broke.** The induction from the proposed paired gap update to the next greedy term requires the candidate x to satisfy: every subset S of the earlier terms has product different from x, and every earlier y has y^k different from x for every k>=2. The additive gap calculation proves neither assertion. The power certificates only exclude exponents sharing a prime factor with 2310; no uniform argument excludes the remaining earlier-base powers or arbitrary subset products.

**Salvage.** `A126326Certificate.finite_recurrence`, `A126326WellDefined.next_spec`, `A126326WellDefined.a_strictMono`, `A126326Squares.tail_recurrence`, `A126326Squares.nonsquare_tail`, `A126326Powers.nonpower_tail3`, `A126326Powers.nonpower_tail5`, `A126326Powers.nonpower_tail7`, `A126326Powers.nonpower_tail11`, `A126326Powers.power_exponent_coprime2310`, `A126326GeneratingFunction.gf_iff_recurrence`, `A126326GeneratingFunction.tail_identification`, `A126326Gaps.pattern_step`, `A126326Gaps.pair_geometry`, `A126326Gaps.pair_pattern`, `A126326Gaps.sumReach_pair`, `A126326GapProduct.all_uncovered`, `A126326GapProduct.has_geometry`, `A126326GapProduct.sum_pattern`, `A126326GapProduct.candidate_product`

**Closeness (self-estimate).** The actual recurrence is proved for every 17<=n<=500. The generating-function equivalence, the general additive gap update, and five universal perfect-power exclusions for the recurrence-defined tail are proved. Equality between the actual greedy sequence and that tail at arbitrary indices remains unproved. The missing product exclusion is a substantive arithmetic gap, not a finite boundary case.

**Recorded Lean result.** The target check reports REJECTED: lint: forbidden: 'sorry', because the original target proof remains unfinished. The complete standalone salvage.lean compiled successfully. All 20 listed declarations passed axiom audits using only propext, Classical.choice and Quot.sound; no unresolved tactic error remains in the salvage file.

**Dead-end summary.**

DEAD END: The universal product and earlier-base power exclusions needed for the greedy recurrence remain unproved.

Unconditional Lean results include well-definedness and strict increase of the actual greedy sequence, its values through index 500, and every recurrence instance 17<=n<=500. The generating-function identity is equivalent to the recurrence, using the certified initial values. The symmetric and paired subset-sum gap updates are also formalized.

For the recurrence-defined tail b(n), n>=12, Lean proves that no value is a square, cube, fifth power, seventh power or eleventh power. The method uses C^3=2D, normalizes the stride-6q subsequences by 2^(qk), and checks periodic modular obstructions. Any power representation has exponent coprime to 2310. These are statements about the predicted tail; its equality with the actual greedy sequence for all indices is not assumed.

The exact missing induction step is that a proposed next candidate, already known to be a subset-sum gap, is neither a product of distinct earlier terms nor a power of an earlier term. The additive geometry alone does not establish this. Even requiring all previous terms to have been uncovered is insufficient: the checked list

[1,2,10,15,22,42,56,61,97,102,357,362,403,1326,2805,2810,2851,8670]

has the required gap geometry with (e,h,d)=(8670,2652,204), yet the candidate 19788 is 2*97*102. This is a counterexample to an auxiliary shortcut, not to the target; the actual greedy sequence has third term 5.

Exact numerical searches found no product or earlier-base power collision through index 100000. This finite evidence does not supply the missing universal arithmetic exclusion. Fixed congruences, size estimates, valuation comparisons, and a search for an applicable general recurrence theorem did not close it. No precise implication to a specific well-known open problem was established.

The checked partial lemmas are collected in salvage.lean, with their names in failure.json. The complete standalone file compiled successfully, and all 20 listed declarations have axiom dependencies restricted to propext, Classical.choice and Quot.sound. The exact source hash and audits are recorded in salvage-audit.json. The original target proof remains unfinished; the target check rejects its remaining sorry. See proof.md for the mathematical details.

**Logged details.**

- 2026-12-09T11:51:48Z · released · 148m

**Lean files.** [`Base16.lean`](lean/Base16.lean), [`Check.lean`](lean/unverified/Check.lean), [`ConnectionTest.lean`](lean/ConnectionTest.lean), [`CoreSalvage.lean`](lean/CoreSalvage.lean), [`Definitions.lean`](lean/Definitions.lean), [`Extras.lean`](lean/unverified/Extras.lean), [`ExtrasTest.lean`](lean/unverified/ExtrasTest.lean), [`Fast30.lean`](lean/Fast30.lean), [`Fast500.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A126326/lean/unverified/Fast500.lean), [`Finite.lean`](lean/unverified/Finite.lean), [`Finite200Old.lean`](lean/unverified/Finite200Old.lean), [`GFTailTest.lean`](lean/GFTailTest.lean), [`GFTest.lean`](lean/GFTest.lean), [`GapPowerExample.lean`](lean/unverified/GapPowerExample.lean), [`GapProductExample.lean`](lean/unverified/GapProductExample.lean), [`GapProductTest.lean`](lean/unverified/GapProductTest.lean), [`GapUpdate.lean`](lean/GapUpdate.lean), [`Generated.lean`](lean/unverified/Generated.lean), [`GeneratingFunction.lean`](lean/unverified/GeneratingFunction.lean), [`Helpers.lean`](lean/Helpers.lean), [`IntegerSumset.lean`](lean/unverified/IntegerSumset.lean), [`IntegerSumsetTest.lean`](lean/IntegerSumsetTest.lean), [`Intervals.lean`](lean/Intervals.lean), [`PairedGap.lean`](lean/unverified/PairedGap.lean), [`PairedGapTest.lean`](lean/PairedGapTest.lean), [`Power11CertOnly.lean`](lean/unverified/Power11CertOnly.lean), [`Power11Certificate.lean`](lean/unverified/Power11Certificate.lean), [`Power11ConnectionTest.lean`](lean/unverified/Power11ConnectionTest.lean), [`Power11Generic.lean`](lean/unverified/Power11Generic.lean), [`Power11Test.lean`](lean/unverified/Power11Test.lean), [`PowerCertificate.lean`](lean/PowerCertificate.lean), [`PowerConnection.lean`](lean/unverified/PowerConnection.lean), [`PowerConnection11.lean`](lean/unverified/PowerConnection11.lean), [`PowerConnection7.lean`](lean/unverified/PowerConnection7.lean), [`PowerConnectionTest.lean`](lean/unverified/PowerConnectionTest.lean), [`PowerFinal.lean`](lean/PowerFinal.lean), [`PowerFinal35.lean`](lean/PowerFinal35.lean), [`PowerSummary.lean`](lean/unverified/PowerSummary.lean), [`PowerSummaryTest.lean`](lean/unverified/PowerSummaryTest.lean), [`PowerTest.lean`](lean/PowerTest.lean), [`Powers.lean`](lean/unverified/Powers.lean), [`Scratch.lean`](lean/unverified/Scratch.lean), [`SquareCertificate.lean`](lean/SquareCertificate.lean), [`SquareConnection.lean`](lean/unverified/SquareConnection.lean), [`SquareFinal.lean`](lean/SquareFinal.lean), [`Squares.lean`](lean/Squares.lean), [`TailIdentification.lean`](lean/unverified/TailIdentification.lean), [`Test.lean`](lean/unverified/Test.lean), [`WellDefined.lean`](lean/unverified/WellDefined.lean), [`WellDefinedTest.lean`](lean/WellDefinedTest.lean), [`salvage-base.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A126326/lean/unverified/salvage-base.lean), [`Salvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A126326/lean/unverified/Salvage.lean)

## Lemma index

### [`Base16.lean`](lean/Base16.lean)

**verified.**

- `A126326Certificate.in_insertInterval` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_insertInterval (a b n : ℕ) (xs : List (ℕ × ℕ)) :
  A126326Certificate.InIntervals n (A126326Certificate.insertInterval a b xs) ↔
    a ≤ n ∧ n ≤ b ∨ A126326Certificate.InIntervals n xs
```

- `A126326Certificate.in_unionIntervals` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_unionIntervals (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.unionIntervals xs ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_append` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_append (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (xs ++ ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_mergeSorted` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_mergeSorted (fuel : ℕ) (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.mergeSorted fuel xs ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_unionFast` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_unionFast (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.unionFast xs ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_shiftIntervals` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_shiftIntervals (x n : ℕ) (xs : List (ℕ × ℕ)) :
  A126326Certificate.InIntervals n (A126326Certificate.shiftIntervals x xs) ↔
    x ≤ n ∧ A126326Certificate.InIntervals (n - x) xs
```

- `A126326Certificate.sumReach_insert` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.sumReach_insert (S : Finset ℕ) (x n : ℕ) (hx : x ∉ S) :
  A126326Certificate.SumReach (insert x S) n ↔
    A126326Certificate.SumReach S n ∨ x ≤ n ∧ A126326Certificate.SumReach S (n - x)
```

- `A126326Certificate.interval_step` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.interval_step (S : Finset ℕ) (xs : List (ℕ × ℕ))
  (hS : ∀ (n : ℕ), A126326Certificate.SumReach S n ↔ A126326Certificate.InIntervals n xs) (x : ℕ) (hx : x ∉ S) (n : ℕ) :
  A126326Certificate.SumReach (insert x S) n ↔
    A126326Certificate.InIntervals n (A126326Certificate.unionFast xs (A126326Certificate.shiftIntervals x xs))
```

- `A126326Certificate.product_ne_of_divisors_bound` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.product_ne_of_divisors_bound (L : List ℕ) (n : ℕ) (hpos : ∀ x ∈ L, 0 < x)
  (hbound : ∏ x ∈ A126326Certificate.divisorsIn L n, x < n) (S : Finset ℕ) : S ⊆ L.toFinset → ∏ x ∈ S, x ≠ n
```

- `A126326Certificate.power_ne_of_divMaxPow` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.power_ne_of_divMaxPow (L : List ℕ) (n : ℕ) (hpos : ∀ x ∈ L, 0 < x)
  (hrem : ∀ x ∈ L, n.divMaxPow x ≠ 1) (x : ℕ) : x ∈ L → ∀ (k : ℕ), x ^ k ≠ n
```

- `A126326Certificate.cover_of_sumReach` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.cover_of_sumReach (L : List ℕ) (n : ℕ) (hn : 0 < n) (h : A126326Certificate.SumReach L.toFinset n) :
  OMA.S_oeis_a126326.Covered L n
```

- `A126326Certificate.cover_product` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.cover_product (L : List ℕ) (S : Finset ℕ) (n : ℕ) (hs : S ⊆ L.toFinset) (hne : S.Nonempty)
  (he : ∏ x ∈ S, x = n) : OMA.S_oeis_a126326.Covered L n
```

- `A126326Certificate.next_eq` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next_eq (L : List ℕ) (n : ℕ) (hn : 0 < n) (hnot : ¬OMA.S_oeis_a126326.Covered L n)
  (hbelow : ∀ (m : ℕ), 0 < m → m < n → OMA.S_oeis_a126326.Covered L m) : OMA.S_oeis_a126326.next L = n
```

- `A126326Certificate.next_eq_of_intervals` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next_eq_of_intervals (L : List ℕ) (xs : List (ℕ × ℕ)) (n : ℕ)
  (hS : ∀ (m : ℕ), A126326Certificate.SumReach L.toFinset m ↔ A126326Certificate.InIntervals m xs) (hn : 0 < n)
  (hmiss : ¬A126326Certificate.InIntervals n xs) (hprod : ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n)
  (hpow : ∀ x ∈ L, ∀ (k : ℕ), x ^ k ≠ n)
  (hbelow : ∀ (m : ℕ), 0 < m → m < n → ¬A126326Certificate.InIntervals m xs → OMA.S_oeis_a126326.Covered L m) :
  OMA.S_oeis_a126326.next L = n
```

- `A126326Certificate.in_singletonIntervals` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_singletonIntervals (G : List ℕ) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.singletonIntervals G) ↔ n ∈ G
```

- `A126326Certificate.mem_gap_of_fillsBelow` · line 259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.mem_gap_of_fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n m : ℕ)
  (h : A126326Certificate.fillsBelow xs G n) (hm : m < n) (hnot : ¬A126326Certificate.InIntervals m xs) : m ∈ G
```

- `A126326Certificate.simpleGap_covered` · line 281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.simpleGap_covered (L : List ℕ) (n : ℕ) (h : A126326Certificate.simpleGap L n) :
  OMA.S_oeis_a126326.Covered L n
```

- `A126326Certificate.product_ne_of_subsets` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.product_ne_of_subsets (L : List ℕ) (n : ℕ)
  (h : ∀ S ∈ (A126326Certificate.divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n) (S : Finset ℕ) :
  S ⊆ L.toFinset → ∏ x ∈ S, x ≠ n
```

- `A126326Certificate.stripCheck_pow` · line 308 · verified · axioms `propext`

```lean
A126326Certificate.stripCheck_pow (fuel b k : ℕ) (hb : 0 < b) : A126326Certificate.stripCheck fuel b (b ^ k) = false
```

- `A126326Certificate.power_ne_of_stripCheck` · line 321 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Certificate.power_ne_of_stripCheck (L : List ℕ) (n fuel : ℕ) (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x)
  (hcheck : ∀ x ∈ L, x = 1 ∨ A126326Certificate.stripCheck fuel x n = true) (x : ℕ) : x ∈ L → ∀ (k : ℕ), x ^ k ≠ n
```

- `A126326Certificate.next_cert` · line 332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next_cert (L : List ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
  (hS : ∀ (m : ℕ), A126326Certificate.SumReach L.toFinset m ↔ A126326Certificate.InIntervals m xs) (hn : 1 < n)
  (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬A126326Certificate.InIntervals n xs)
  (hprod : ∀ S ∈ (A126326Certificate.divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n)
  (hpow : ∀ x ∈ L, x = 1 ∨ A126326Certificate.stripCheck (n.log2 + 1) x n = true)
  (hgaps : ∀ g ∈ G, A126326Certificate.simpleGap L g) (hfill : A126326Certificate.fillsBelow xs G n) :
  OMA.S_oeis_a126326.next L = n
```

- `A126326Certificate.intervals_initial` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.intervals_initial (m : ℕ) :
  A126326Certificate.SumReach [1].toFinset m ↔ A126326Certificate.InIntervals m [(0, 1)]
```

- `A126326Certificate.listSet_eq` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.listSet_eq (L : List ℕ) (h : L.Nodup) : A126326Certificate.listSet L h = L.toFinset
```

- `A126326Certificate.simpleGap_mono` · line 360 · verified · axioms none

```lean
A126326Certificate.simpleGap_mono (L M : List ℕ) (hsub : ∀ x ∈ L, x ∈ M) (n : ℕ)
  (h : A126326Certificate.simpleGap L n) : A126326Certificate.simpleGap M n
```

- `A126326Certificate.next_cert_set` · line 367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next_cert_set (L : List ℕ) (S : Finset ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
  (heq : S = L.toFinset) (hS : ∀ (m : ℕ), A126326Certificate.SumReach S m ↔ A126326Certificate.InIntervals m xs)
  (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬A126326Certificate.InIntervals n xs)
  (hprod : ∀ T ∈ {x ∈ S | x ∣ n}.powerset, ∏ x ∈ T, x ≠ n)
  (hpow : ∀ x ∈ L, x = 1 ∨ A126326Certificate.stripCheck (n.log2 + 1) x n = true)
  (hgaps : ∀ g ∈ G, A126326Certificate.simpleGap L g) (hfill : A126326Certificate.fillsBelow xs G n) :
  OMA.S_oeis_a126326.next L = n
```

- `A126326Certificate.nd1` · line 385 · verified · axioms none

```lean
A126326Certificate.nd1 : A126326Certificate.prefix1.Nodup
```

- `A126326Certificate.set_eq1` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.set_eq1 : A126326Certificate.set1 = A126326Certificate.prefix1.toFinset
```

- `A126326Certificate.sums1` · line 389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.sums1 (m : ℕ) :
  A126326Certificate.SumReach A126326Certificate.set1 m ↔ A126326Certificate.InIntervals m A126326Certificate.intervals1
```

- `A126326Certificate.terms1` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.terms1 : OMA.S_oeis_a126326.terms 0 = A126326Certificate.prefix1
```

- `A126326Certificate.value1` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.value1 : OMA.S_oeis_a126326.a 1 = 1
```

- `A126326Certificate.nd2` · line 396 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Certificate.nd2 : A126326Certificate.prefix2.Nodup
```

- `A126326Certificate.set_eq2` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.set_eq2 : A126326Certificate.set2 = A126326Certificate.prefix2.toFinset
```

- `A126326Certificate.sub2` · line 400 · verified · axioms none

```lean
A126326Certificate.sub2 (x : ℕ) : x ∈ A126326Certificate.prefix1 → x ∈ A126326Certificate.prefix2
```

- `A126326Certificate.gaps2` · line 405 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Certificate.gaps2 (g : ℕ) : g ∈ [] → A126326Certificate.simpleGap A126326Certificate.prefix1 g
```

- `A126326Certificate.next2` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next2 : OMA.S_oeis_a126326.next A126326Certificate.prefix1 = 2
```

- `A126326Certificate.terms2` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.terms2 : OMA.S_oeis_a126326.terms 1 = A126326Certificate.prefix2
```

- `A126326Certificate.value2` · line 416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.value2 : OMA.S_oeis_a126326.a 2 = 2
```

- `A126326Certificate.sums2` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.sums2 (m : ℕ) :
  A126326Certificate.SumReach A126326Certificate.set2 m ↔ A126326Certificate.InIntervals m A126326Certificate.intervals2
```

- `A126326Certificate.nd3` · line 431 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Certificate.nd3 : A126326Certificate.prefix3.Nodup
```

- `A126326Certificate.set_eq3` · line 434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.set_eq3 : A126326Certificate.set3 = A126326Certificate.prefix3.toFinset
```

109 more declarations are in [`Base16.lean`](lean/Base16.lean).

### [`Check.lean`](lean/unverified/Check.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Prime.dvd_finset_prod_iff`

No named theorems or lemmas found.

### [`ConnectionTest.lean`](lean/ConnectionTest.lean)

**verified.**

- `A126326Squares.cast_step` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.cast_step (p : ℕ) :
  Function.Semiconj (A126326Squares.castState p) A126326Squares.step A126326Squares.step
```

- `A126326Squares.squareResidue_of_square` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
  A126326Squares.squareResidue p z
```

- `A126326Squares.square_constraint` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.square_constraint (p t : ℕ) [NeZero p] (v : A126326Squares.State ℤ)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v) (k : ℕ)
  (hs : IsSquare (A126326Squares.value v k)) :
  A126326Squares.squareResidue p (A126326Squares.step^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Squares.mem_lifts` · line 49 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor) (A : List ℕ) (hA : k % old ∈ A) :
  k % (old * factor) ∈ A126326Squares.lifts old factor A
```

- `A126326Squares.sieve_step` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.sieve_step (p t old factor : ℕ) [NeZero p] (v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Squares.squareResidue p (A126326Squares.step^[j % t] (A126326Squares.castState p v)).1 → j ∈ B)
  (k : ℕ) (hs : IsSquare (A126326Squares.value v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Squares.base_six` · line 81 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.base_six (v : A126326Squares.State ℤ) :
  A126326Squares.baseStep^[6] v = A126326Squares.scale 4 (A126326Squares.blockStep v)
```

- `A126326Squares.block_scale` · line 87 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.block_scale (a : ℤ) (v : A126326Squares.State ℤ) :
  A126326Squares.blockStep (A126326Squares.scale a v) = A126326Squares.scale a (A126326Squares.blockStep v)
```

- `A126326Squares.scale_scale` · line 94 · verified · axioms `propext`

```lean
A126326Squares.scale_scale (a b : ℤ) (v : A126326Squares.State ℤ) :
  A126326Squares.scale a (A126326Squares.scale b v) = A126326Squares.scale (a * b) v
```

- `A126326Squares.base_blocks` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.base_blocks (k : ℕ) (v : A126326Squares.State ℤ) :
  A126326Squares.baseStep^[6 * k] v = A126326Squares.scale (4 ^ k) (A126326Squares.blockStep^[k] v)
```

- `A126326Squares.observe_step` · line 108 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.observe_step : Function.Semiconj A126326Squares.observe A126326Squares.blockStep A126326Squares.step
```

- `A126326Squares.first_blocks` · line 115 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.first_blocks (k : ℕ) (v : A126326Squares.State ℤ) :
  (A126326Squares.baseStep^[6 * k] v).1 = 4 ^ k * A126326Squares.value (A126326Squares.observe v) k
```

- `A126326Squares.nonsquare_scaled` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare_scaled (k : ℕ) (z : ℤ) (hz : ¬IsSquare z) : ¬IsSquare (4 ^ k * z)
```

- `A126326Squares.tail_blocks` · line 141 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.tail_blocks (r k : ℕ) :
  A126326Squares.tail (r + 12 * k) = 4 ^ k * A126326Squares.value (A126326Squares.observe (A126326Squares.tailSeed r)) k
```

### [`CoreSalvage.lean`](lean/CoreSalvage.lean)

**verified.**

- `A126326WellDefined.covered_of_mem` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.covered_of_mem (L : List ℕ) (x : ℕ) (hx : x ∈ L) : OMA.S_oeis_a126326.Covered L x
```

- `A126326WellDefined.covered_mono` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.covered_mono (L M : List ℕ) (hLM : ∀ x ∈ L, x ∈ M) (n : ℕ) (h : OMA.S_oeis_a126326.Covered L n) :
  OMA.S_oeis_a126326.Covered M n
```

- `A126326WellDefined.exists_uncovered` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.exists_uncovered (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) : ∃ n, 0 < n ∧ ¬OMA.S_oeis_a126326.Covered L n
```

- `A126326WellDefined.next_spec` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.next_spec (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
  0 < OMA.S_oeis_a126326.next L ∧ ¬OMA.S_oeis_a126326.Covered L (OMA.S_oeis_a126326.next L)
```

- `A126326WellDefined.below_next` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.below_next (L : List ℕ) (m : ℕ) (hm : 0 < m) (hml : m < OMA.S_oeis_a126326.next L) :
  OMA.S_oeis_a126326.Covered L m
```

- `A126326WellDefined.next_lt_next_append` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.next_lt_next_append (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
  OMA.S_oeis_a126326.next L < OMA.S_oeis_a126326.next (L ++ [OMA.S_oeis_a126326.next L])
```

- `A126326WellDefined.terms_positive` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.terms_positive (n x : ℕ) : x ∈ OMA.S_oeis_a126326.terms n → 0 < x
```

- `A126326WellDefined.terms_nodup` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.terms_nodup (n : ℕ) : (OMA.S_oeis_a126326.terms n).Nodup
```

- `A126326WellDefined.next_terms_strict` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.next_terms_strict (n : ℕ) :
  OMA.S_oeis_a126326.next (OMA.S_oeis_a126326.terms n) < OMA.S_oeis_a126326.next (OMA.S_oeis_a126326.terms (n + 1))
```

- `A126326WellDefined.a_next` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.a_next (n : ℕ) : OMA.S_oeis_a126326.a (n + 2) = OMA.S_oeis_a126326.next (OMA.S_oeis_a126326.terms n)
```

- `A126326WellDefined.a_strictMono` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.a_strictMono : StrictMono fun n => OMA.S_oeis_a126326.a (n + 1)
```

- `A126326Squares.cast_step` · line 172 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.cast_step (p : ℕ) :
  Function.Semiconj (A126326Squares.castState p) A126326Squares.step A126326Squares.step
```

- `A126326Squares.squareResidue_of_square` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
  A126326Squares.squareResidue p z
```

- `A126326Squares.square_constraint` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.square_constraint (p t : ℕ) [NeZero p] (v : A126326Squares.State ℤ)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v) (k : ℕ)
  (hs : IsSquare (A126326Squares.value v k)) :
  A126326Squares.squareResidue p (A126326Squares.step^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Squares.mem_lifts` · line 209 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor) (A : List ℕ) (hA : k % old ∈ A) :
  k % (old * factor) ∈ A126326Squares.lifts old factor A
```

- `A126326Squares.sieve_step` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.sieve_step (p t old factor : ℕ) [NeZero p] (v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Squares.squareResidue p (A126326Squares.step^[j % t] (A126326Squares.castState p v)).1 → j ∈ B)
  (k : ℕ) (hs : IsSquare (A126326Squares.value v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Squares.nonsquare0` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare0 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed0 k)
```

- `A126326Squares.nonsquare1` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare1 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed1 k)
```

- `A126326Squares.nonsquare2` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare2 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed2 k)
```

- `A126326Squares.nonsquare3` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare3 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed3 k)
```

- `A126326Squares.nonsquare4` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare4 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed4 k)
```

- `A126326Squares.nonsquare5` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare5 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed5 k)
```

- `A126326Squares.nonsquare6` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare6 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed6 k)
```

- `A126326Squares.nonsquare7` · line 302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare7 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed7 k)
```

- `A126326Squares.nonsquare8` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare8 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed8 k)
```

- `A126326Squares.nonsquare9` · line 371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare9 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed9 k)
```

- `A126326Squares.nonsquare10` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare10 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed10 k)
```

- `A126326Squares.nonsquare11` · line 389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare11 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed11 k)
```

- `A126326Squares.base_six` · line 406 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.base_six (v : A126326Squares.State ℤ) :
  A126326Squares.baseStep^[6] v = A126326Squares.scale 4 (A126326Squares.blockStep v)
```

- `A126326Squares.block_scale` · line 412 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.block_scale (a : ℤ) (v : A126326Squares.State ℤ) :
  A126326Squares.blockStep (A126326Squares.scale a v) = A126326Squares.scale a (A126326Squares.blockStep v)
```

- `A126326Squares.scale_scale` · line 419 · verified · axioms `propext`

```lean
A126326Squares.scale_scale (a b : ℤ) (v : A126326Squares.State ℤ) :
  A126326Squares.scale a (A126326Squares.scale b v) = A126326Squares.scale (a * b) v
```

- `A126326Squares.base_blocks` · line 423 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.base_blocks (k : ℕ) (v : A126326Squares.State ℤ) :
  A126326Squares.baseStep^[6 * k] v = A126326Squares.scale (4 ^ k) (A126326Squares.blockStep^[k] v)
```

- `A126326Squares.observe_step` · line 433 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.observe_step : Function.Semiconj A126326Squares.observe A126326Squares.blockStep A126326Squares.step
```

- `A126326Squares.first_blocks` · line 440 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.first_blocks (k : ℕ) (v : A126326Squares.State ℤ) :
  (A126326Squares.baseStep^[6 * k] v).1 = 4 ^ k * A126326Squares.value (A126326Squares.observe v) k
```

- `A126326Squares.nonsquare_scaled` · line 447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare_scaled (k : ℕ) (z : ℤ) (hz : ¬IsSquare z) : ¬IsSquare (4 ^ k * z)
```

- `A126326Squares.tail_blocks` · line 466 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.tail_blocks (r k : ℕ) :
  A126326Squares.tail (r + 12 * k) = 4 ^ k * A126326Squares.value (A126326Squares.observe (A126326Squares.tailSeed r)) k
```

- `A126326Squares.tail_shift` · line 477 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.tail_shift (n j : ℕ) :
  A126326Squares.tail (n + 2 * j) =
    (A126326Squares.baseStep^[j]
        (A126326Squares.baseStep^[n / 2] (if n % 2 = 0 then (752, 1968, 6594) else (1618, 5090, 15620)))).1
```

- `A126326Squares.tail_recurrence` · line 484 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.tail_recurrence (n : ℕ) :
  A126326Squares.tail (n + 6) =
    2 * A126326Squares.tail (n + 4) + 4 * A126326Squares.tail (n + 2) - 2 * A126326Squares.tail n
```

- `A126326Squares.nonsquare_tail_residue` · line 497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare_tail_residue (r : Fin 12) (k : ℕ) : ¬IsSquare (A126326Squares.tail (↑r + 12 * k))
```

- `A126326Squares.nonsquare_tail` · line 524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare_tail (n : ℕ) : ¬IsSquare (A126326Squares.tail n)
```

125 more declarations are in [`CoreSalvage.lean`](lean/CoreSalvage.lean).

### [`Definitions.lean`](lean/Definitions.lean)

**verified.**

No named theorems or lemmas found.

### [`Extras.lean`](lean/unverified/Extras.lean)

**unverified — fails.**

First error

> unknown namespace `PowerSeries`

- `recurrence_of_gf` · line 4 · unverified · axioms unavailable

```lean
theorem recurrence_of_gf (hf : F*denominator=numerator) (n : ℕ) (hn : 16<n) :
    (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6)
```

- `gf_iff_recurrence` · line 19 · unverified · axioms unavailable

```lean
theorem gf_iff_recurrence : F*denominator=numerator ↔
    ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6)
```

- `tail_identification` · line 27 · unverified · axioms unavailable

```lean
theorem tail_identification
    (hr : ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6))
    (n : ℕ) : (a (n+12) : ℤ) = tail n
```

- `pattern_reflect` · line 59 · unverified · axioms unavailable

```lean
theorem pattern_reflect (T : ℤ) (H : ℤ → Prop) (z : ℤ) :
    pattern T H (T-z) ↔ pattern T H z
```

- `advance_bound` · line 64 · unverified · axioms unavailable

```lean
theorem advance_bound (T d : ℤ) (H : ℤ → Prop) (hd : 0≤d)
    (hH : ∀ z, H z → 0<z ∧ z<T-d) (z : ℤ) (hz : advance T d H z) :
    0<z ∧ z<T-d
```

- `lower_update` · line 72 · unverified · axioms unavailable

```lean
theorem lower_update (T d : ℤ) (H : ℤ → Prop) (hd : 0≤d) (hdT : d<T)
    (hH : ∀ z, H z → 0<z ∧ z<T-d) (z : ℤ) (hz : z<T-d) :
    (pattern T H z ∨ pattern T H (z-(T-d))) ↔
      pattern (T+(T-d)) (advance T d H) z
```

- `pattern_step` · line 97 · unverified · axioms unavailable

```lean
theorem pattern_step (T d : ℤ) (H : ℤ → Prop) (hd : 0≤d) (hdT : d<T)
    (hH : ∀ z, H z → 0<z ∧ z<T-d)
    (hpairs : ∀ z, H z → ∀ w, H w → z+w≠d) (z : ℤ) :
    (pattern T H z ∨ pattern T H (z-(T-d))) ↔
      pattern (T+(T-d)) (advance T d H) z
```

- `geometry_bound` · line 152 · unverified · axioms unavailable

```lean
theorem geometry_bound {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    {z : ℤ} (hz : H z) : 0<z ∧ z≤h
```

- `geometry_no_pair` · line 157 · unverified · axioms unavailable

```lean
theorem geometry_no_pair {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    (z : ℤ) (hz : H z) (w : ℤ) (hw : H w) : z+w≠d
```

- `geometry_advance` · line 163 · unverified · axioms unavailable

```lean
theorem geometry_advance {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) :
    advance (2*e+h) d H = (fun z => H z ∨ z=2*e)
```

- `pair_geometry` · line 180 · unverified · axioms unavailable

```lean
theorem pair_geometry {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) :
    geometry (2*e+2*h-d) (2*e) h (fun z => H z ∨ z=2*e)
```

- `pair_pattern` · line 192 · unverified · axioms unavailable

```lean
theorem pair_pattern {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) (z : ℤ) :
    (pattern (2*e+h) H z ∨ pattern (2*e+h) H (z-(2*e+h-d))) ∨
      (pattern (2*e+h) H (z-(2*e+2*h-d)) ∨
        pattern (2*e+h) H (z-(2*e+2*h-d)-(2*e+h-d))) ↔
    pattern (2*(2*e+2*h-d)+2*e) (fun t => H t ∨ t=2*e) z
```

- `sumReach_insert` · line 249 · unverified · axioms unavailable

```lean
theorem sumReach_insert (S : Finset ℤ) (x z : ℤ) (hx : x∉S) :
    sumReach (insert x S) z ↔ sumReach S z ∨ sumReach S (z-x)
```

- `sumReach_reflect` · line 265 · unverified · axioms unavailable

```lean
theorem sumReach_reflect (S : Finset ℤ) (z : ℤ) :
    sumReach S z ↔ sumReach S ((∑ u ∈ S,u)-z)
```

- `sumReach_pair` · line 279 · unverified · axioms unavailable

```lean
theorem sumReach_pair {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    (S : Finset ℤ) (hbound : ∀ t∈S, t≤e)
    (hs : ∀ z, sumReach S z ↔ pattern (2*e+h) H z) (z : ℤ) :
    sumReach (insert (2*e+2*h-d) (insert (2*e+h-d) S)) z ↔
      pattern (2*(2*e+2*h-d)+2*e) (fun t => H t ∨ t=2*e) z
```

- `example_geometry` · line 307 · unverified · axioms unavailable

```lean
theorem example_geometry : geometry 15 10 4 exampleHoles
```

- `sumReach_iff_mem_image` · line 310 · unverified · axioms unavailable

```lean
theorem sumReach_iff_mem_image (S : Finset ℤ) (z : ℤ) :
    sumReach S z ↔ z∈S.powerset.image (fun U => ∑ u∈U,u)
```

- `example_subset_sums` · line 314 · unverified · axioms unavailable

```lean
theorem example_subset_sums (z : ℤ) : sumReach exampleSet z ↔ pattern 40 exampleHoles z
```

- `example_candidate_is_power` · line 322 · unverified · axioms unavailable

```lean
theorem example_candidate_is_power : OMA.S_oeis_a126326.Covered [1,2,5,6,11,15] 36
```

### [`ExtrasTest.lean`](lean/unverified/ExtrasTest.lean)

**unverified (not standalone, imports `salvage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'salvage'

- `recurrence_of_gf` · line 5 · unverified · axioms unavailable

```lean
theorem recurrence_of_gf (hf : F*denominator=numerator) (n : ℕ) (hn : 16<n) :
    (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6)
```

- `gf_iff_recurrence` · line 20 · unverified · axioms unavailable

```lean
theorem gf_iff_recurrence : F*denominator=numerator ↔
    ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6)
```

- `tail_identification` · line 28 · unverified · axioms unavailable

```lean
theorem tail_identification
    (hr : ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6))
    (n : ℕ) : (a (n+12) : ℤ) = tail n
```

- `pattern_reflect` · line 60 · unverified · axioms unavailable

```lean
theorem pattern_reflect (T : ℤ) (H : ℤ → Prop) (z : ℤ) :
    pattern T H (T-z) ↔ pattern T H z
```

- `advance_bound` · line 65 · unverified · axioms unavailable

```lean
theorem advance_bound (T d : ℤ) (H : ℤ → Prop) (hd : 0≤d)
    (hH : ∀ z, H z → 0<z ∧ z<T-d) (z : ℤ) (hz : advance T d H z) :
    0<z ∧ z<T-d
```

- `lower_update` · line 73 · unverified · axioms unavailable

```lean
theorem lower_update (T d : ℤ) (H : ℤ → Prop) (hd : 0≤d) (hdT : d<T)
    (hH : ∀ z, H z → 0<z ∧ z<T-d) (z : ℤ) (hz : z<T-d) :
    (pattern T H z ∨ pattern T H (z-(T-d))) ↔
      pattern (T+(T-d)) (advance T d H) z
```

- `pattern_step` · line 98 · unverified · axioms unavailable

```lean
theorem pattern_step (T d : ℤ) (H : ℤ → Prop) (hd : 0≤d) (hdT : d<T)
    (hH : ∀ z, H z → 0<z ∧ z<T-d)
    (hpairs : ∀ z, H z → ∀ w, H w → z+w≠d) (z : ℤ) :
    (pattern T H z ∨ pattern T H (z-(T-d))) ↔
      pattern (T+(T-d)) (advance T d H) z
```

- `geometry_bound` · line 153 · unverified · axioms unavailable

```lean
theorem geometry_bound {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    {z : ℤ} (hz : H z) : 0<z ∧ z≤h
```

- `geometry_no_pair` · line 158 · unverified · axioms unavailable

```lean
theorem geometry_no_pair {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    (z : ℤ) (hz : H z) (w : ℤ) (hw : H w) : z+w≠d
```

- `geometry_advance` · line 164 · unverified · axioms unavailable

```lean
theorem geometry_advance {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) :
    advance (2*e+h) d H = (fun z => H z ∨ z=2*e)
```

- `pair_geometry` · line 181 · unverified · axioms unavailable

```lean
theorem pair_geometry {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) :
    geometry (2*e+2*h-d) (2*e) h (fun z => H z ∨ z=2*e)
```

- `pair_pattern` · line 193 · unverified · axioms unavailable

```lean
theorem pair_pattern {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) (z : ℤ) :
    (pattern (2*e+h) H z ∨ pattern (2*e+h) H (z-(2*e+h-d))) ∨
      (pattern (2*e+h) H (z-(2*e+2*h-d)) ∨
        pattern (2*e+h) H (z-(2*e+2*h-d)-(2*e+h-d))) ↔
    pattern (2*(2*e+2*h-d)+2*e) (fun t => H t ∨ t=2*e) z
```

- `sumReach_insert` · line 250 · unverified · axioms unavailable

```lean
theorem sumReach_insert (S : Finset ℤ) (x z : ℤ) (hx : x∉S) :
    sumReach (insert x S) z ↔ sumReach S z ∨ sumReach S (z-x)
```

- `sumReach_reflect` · line 266 · unverified · axioms unavailable

```lean
theorem sumReach_reflect (S : Finset ℤ) (z : ℤ) :
    sumReach S z ↔ sumReach S ((∑ u ∈ S,u)-z)
```

- `sumReach_pair` · line 280 · unverified · axioms unavailable

```lean
theorem sumReach_pair {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    (S : Finset ℤ) (hbound : ∀ t∈S, t≤e)
    (hs : ∀ z, sumReach S z ↔ pattern (2*e+h) H z) (z : ℤ) :
    sumReach (insert (2*e+2*h-d) (insert (2*e+h-d) S)) z ↔
      pattern (2*(2*e+2*h-d)+2*e) (fun t => H t ∨ t=2*e) z
```

- `example_geometry` · line 308 · unverified · axioms unavailable

```lean
theorem example_geometry : geometry 15 10 4 exampleHoles
```

- `sumReach_iff_mem_image` · line 311 · unverified · axioms unavailable

```lean
theorem sumReach_iff_mem_image (S : Finset ℤ) (z : ℤ) :
    sumReach S z ↔ z∈S.powerset.image (fun U => ∑ u∈U,u)
```

- `example_subset_sums` · line 315 · unverified · axioms unavailable

```lean
theorem example_subset_sums (z : ℤ) : sumReach exampleSet z ↔ pattern 40 exampleHoles z
```

- `example_candidate_is_power` · line 323 · unverified · axioms unavailable

```lean
theorem example_candidate_is_power : OMA.S_oeis_a126326.Covered [1,2,5,6,11,15] 36
```

### [`Fast30.lean`](lean/Fast30.lean)

**verified.**

- `A126326Certificate.in_insertInterval` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_insertInterval (a b n : ℕ) (xs : List (ℕ × ℕ)) :
  A126326Certificate.InIntervals n (A126326Certificate.insertInterval a b xs) ↔
    a ≤ n ∧ n ≤ b ∨ A126326Certificate.InIntervals n xs
```

- `A126326Certificate.in_unionIntervals` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_unionIntervals (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.unionIntervals xs ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_append` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_append (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (xs ++ ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_mergeSorted` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_mergeSorted (fuel : ℕ) (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.mergeSorted fuel xs ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_unionFast` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_unionFast (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.unionFast xs ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_shiftIntervals` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_shiftIntervals (x n : ℕ) (xs : List (ℕ × ℕ)) :
  A126326Certificate.InIntervals n (A126326Certificate.shiftIntervals x xs) ↔
    x ≤ n ∧ A126326Certificate.InIntervals (n - x) xs
```

- `A126326Certificate.sumReach_insert` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.sumReach_insert (S : Finset ℕ) (x n : ℕ) (hx : x ∉ S) :
  A126326Certificate.SumReach (insert x S) n ↔
    A126326Certificate.SumReach S n ∨ x ≤ n ∧ A126326Certificate.SumReach S (n - x)
```

- `A126326Certificate.interval_step` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.interval_step (S : Finset ℕ) (xs : List (ℕ × ℕ))
  (hS : ∀ (n : ℕ), A126326Certificate.SumReach S n ↔ A126326Certificate.InIntervals n xs) (x : ℕ) (hx : x ∉ S) (n : ℕ) :
  A126326Certificate.SumReach (insert x S) n ↔
    A126326Certificate.InIntervals n (A126326Certificate.unionFast xs (A126326Certificate.shiftIntervals x xs))
```

- `A126326Certificate.product_ne_of_divisors_bound` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.product_ne_of_divisors_bound (L : List ℕ) (n : ℕ) (hpos : ∀ x ∈ L, 0 < x)
  (hbound : ∏ x ∈ A126326Certificate.divisorsIn L n, x < n) (S : Finset ℕ) : S ⊆ L.toFinset → ∏ x ∈ S, x ≠ n
```

- `A126326Certificate.power_ne_of_divMaxPow` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.power_ne_of_divMaxPow (L : List ℕ) (n : ℕ) (hpos : ∀ x ∈ L, 0 < x)
  (hrem : ∀ x ∈ L, n.divMaxPow x ≠ 1) (x : ℕ) : x ∈ L → ∀ (k : ℕ), x ^ k ≠ n
```

- `A126326Certificate.cover_of_sumReach` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.cover_of_sumReach (L : List ℕ) (n : ℕ) (hn : 0 < n) (h : A126326Certificate.SumReach L.toFinset n) :
  OMA.S_oeis_a126326.Covered L n
```

- `A126326Certificate.cover_product` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.cover_product (L : List ℕ) (S : Finset ℕ) (n : ℕ) (hs : S ⊆ L.toFinset) (hne : S.Nonempty)
  (he : ∏ x ∈ S, x = n) : OMA.S_oeis_a126326.Covered L n
```

- `A126326Certificate.next_eq` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next_eq (L : List ℕ) (n : ℕ) (hn : 0 < n) (hnot : ¬OMA.S_oeis_a126326.Covered L n)
  (hbelow : ∀ (m : ℕ), 0 < m → m < n → OMA.S_oeis_a126326.Covered L m) : OMA.S_oeis_a126326.next L = n
```

- `A126326Certificate.next_eq_of_intervals` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next_eq_of_intervals (L : List ℕ) (xs : List (ℕ × ℕ)) (n : ℕ)
  (hS : ∀ (m : ℕ), A126326Certificate.SumReach L.toFinset m ↔ A126326Certificate.InIntervals m xs) (hn : 0 < n)
  (hmiss : ¬A126326Certificate.InIntervals n xs) (hprod : ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n)
  (hpow : ∀ x ∈ L, ∀ (k : ℕ), x ^ k ≠ n)
  (hbelow : ∀ (m : ℕ), 0 < m → m < n → ¬A126326Certificate.InIntervals m xs → OMA.S_oeis_a126326.Covered L m) :
  OMA.S_oeis_a126326.next L = n
```

- `A126326Certificate.in_singletonIntervals` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_singletonIntervals (G : List ℕ) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.singletonIntervals G) ↔ n ∈ G
```

- `A126326Certificate.mem_gap_of_fillsBelow` · line 259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.mem_gap_of_fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n m : ℕ)
  (h : A126326Certificate.fillsBelow xs G n) (hm : m < n) (hnot : ¬A126326Certificate.InIntervals m xs) : m ∈ G
```

- `A126326Certificate.simpleGap_covered` · line 281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.simpleGap_covered (L : List ℕ) (n : ℕ) (h : A126326Certificate.simpleGap L n) :
  OMA.S_oeis_a126326.Covered L n
```

- `A126326Certificate.product_ne_of_subsets` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.product_ne_of_subsets (L : List ℕ) (n : ℕ)
  (h : ∀ S ∈ (A126326Certificate.divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n) (S : Finset ℕ) :
  S ⊆ L.toFinset → ∏ x ∈ S, x ≠ n
```

- `A126326Certificate.stripCheck_pow` · line 308 · verified · axioms `propext`

```lean
A126326Certificate.stripCheck_pow (fuel b k : ℕ) (hb : 0 < b) : A126326Certificate.stripCheck fuel b (b ^ k) = false
```

- `A126326Certificate.power_ne_of_stripCheck` · line 321 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Certificate.power_ne_of_stripCheck (L : List ℕ) (n fuel : ℕ) (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x)
  (hcheck : ∀ x ∈ L, x = 1 ∨ A126326Certificate.stripCheck fuel x n = true) (x : ℕ) : x ∈ L → ∀ (k : ℕ), x ^ k ≠ n
```

- `A126326Certificate.next_cert` · line 332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next_cert (L : List ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
  (hS : ∀ (m : ℕ), A126326Certificate.SumReach L.toFinset m ↔ A126326Certificate.InIntervals m xs) (hn : 1 < n)
  (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬A126326Certificate.InIntervals n xs)
  (hprod : ∀ S ∈ (A126326Certificate.divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n)
  (hpow : ∀ x ∈ L, x = 1 ∨ A126326Certificate.stripCheck (n.log2 + 1) x n = true)
  (hgaps : ∀ g ∈ G, A126326Certificate.simpleGap L g) (hfill : A126326Certificate.fillsBelow xs G n) :
  OMA.S_oeis_a126326.next L = n
```

- `A126326Certificate.intervals_initial` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.intervals_initial (m : ℕ) :
  A126326Certificate.SumReach [1].toFinset m ↔ A126326Certificate.InIntervals m [(0, 1)]
```

- `A126326Certificate.listSet_eq` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.listSet_eq (L : List ℕ) (h : L.Nodup) : A126326Certificate.listSet L h = L.toFinset
```

- `A126326Certificate.simpleGap_mono` · line 360 · verified · axioms none

```lean
A126326Certificate.simpleGap_mono (L M : List ℕ) (hsub : ∀ x ∈ L, x ∈ M) (n : ℕ)
  (h : A126326Certificate.simpleGap L n) : A126326Certificate.simpleGap M n
```

- `A126326Certificate.next_cert_set` · line 367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next_cert_set (L : List ℕ) (S : Finset ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
  (heq : S = L.toFinset) (hS : ∀ (m : ℕ), A126326Certificate.SumReach S m ↔ A126326Certificate.InIntervals m xs)
  (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬A126326Certificate.InIntervals n xs)
  (hprod : ∀ T ∈ {x ∈ S | x ∣ n}.powerset, ∏ x ∈ T, x ≠ n)
  (hpow : ∀ x ∈ L, x = 1 ∨ A126326Certificate.stripCheck (n.log2 + 1) x n = true)
  (hgaps : ∀ g ∈ G, A126326Certificate.simpleGap L g) (hfill : A126326Certificate.fillsBelow xs G n) :
  OMA.S_oeis_a126326.next L = n
```

- `A126326Certificate.nd1` · line 385 · verified · axioms none

```lean
A126326Certificate.nd1 : A126326Certificate.prefix1.Nodup
```

- `A126326Certificate.set_eq1` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.set_eq1 : A126326Certificate.set1 = A126326Certificate.prefix1.toFinset
```

- `A126326Certificate.sums1` · line 389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.sums1 (m : ℕ) :
  A126326Certificate.SumReach A126326Certificate.set1 m ↔ A126326Certificate.InIntervals m A126326Certificate.intervals1
```

- `A126326Certificate.terms1` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.terms1 : OMA.S_oeis_a126326.terms 0 = A126326Certificate.prefix1
```

- `A126326Certificate.value1` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.value1 : OMA.S_oeis_a126326.a 1 = 1
```

- `A126326Certificate.nd2` · line 396 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Certificate.nd2 : A126326Certificate.prefix2.Nodup
```

- `A126326Certificate.set_eq2` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.set_eq2 : A126326Certificate.set2 = A126326Certificate.prefix2.toFinset
```

- `A126326Certificate.sub2` · line 400 · verified · axioms none

```lean
A126326Certificate.sub2 (x : ℕ) : x ∈ A126326Certificate.prefix1 → x ∈ A126326Certificate.prefix2
```

- `A126326Certificate.gaps2` · line 405 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Certificate.gaps2 (g : ℕ) : g ∈ [] → A126326Certificate.simpleGap A126326Certificate.prefix1 g
```

- `A126326Certificate.next2` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next2 : OMA.S_oeis_a126326.next A126326Certificate.prefix1 = 2
```

- `A126326Certificate.terms2` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.terms2 : OMA.S_oeis_a126326.terms 1 = A126326Certificate.prefix2
```

- `A126326Certificate.value2` · line 416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.value2 : OMA.S_oeis_a126326.a 2 = 2
```

- `A126326Certificate.sums2` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.sums2 (m : ℕ) :
  A126326Certificate.SumReach A126326Certificate.set2 m ↔ A126326Certificate.InIntervals m A126326Certificate.intervals2
```

- `A126326Certificate.nd3` · line 431 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Certificate.nd3 : A126326Certificate.prefix3.Nodup
```

- `A126326Certificate.set_eq3` · line 434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.set_eq3 : A126326Certificate.set3 = A126326Certificate.prefix3.toFinset
```

223 more declarations are in [`Fast30.lean`](lean/Fast30.lean).

### [`Fast500.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A126326/lean/unverified/Fast500.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `in_insertInterval` · line 65 · unverified · axioms unavailable

```lean
theorem in_insertInterval (a b n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (insertInterval a b xs) ↔ (a ≤ n ∧ n ≤ b) ∨ InIntervals n xs
```

- `in_unionIntervals` · line 83 · unverified · axioms unavailable

```lean
theorem in_unionIntervals (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionIntervals xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_append` · line 100 · unverified · axioms unavailable

```lean
theorem in_append (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (xs++ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_mergeSorted` · line 109 · unverified · axioms unavailable

```lean
theorem in_mergeSorted (fuel : ℕ) (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (mergeSorted fuel xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_unionFast` · line 129 · unverified · axioms unavailable

```lean
theorem in_unionFast (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionFast xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_shiftIntervals` · line 135 · unverified · axioms unavailable

```lean
theorem in_shiftIntervals (x n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (shiftIntervals x xs) ↔ x ≤ n ∧ InIntervals (n-x) xs
```

- `sumReach_insert` · line 147 · unverified · axioms unavailable

```lean
theorem sumReach_insert (S : Finset ℕ) (x n : ℕ) (hx : x ∉ S) :
    SumReach (insert x S) n ↔ SumReach S n ∨ (x ≤ n ∧ SumReach S (n-x))
```

- `interval_step` · line 163 · unverified · axioms unavailable

```lean
theorem interval_step (S : Finset ℕ) (xs : List (ℕ × ℕ))
    (hS : ∀ n, SumReach S n ↔ InIntervals n xs) (x : ℕ) (hx : x ∉ S) :
    ∀ n, SumReach (insert x S) n ↔
      InIntervals n (unionFast xs (shiftIntervals x xs))
```

- `product_ne_of_divisors_bound` · line 176 · unverified · axioms unavailable

```lean
theorem product_ne_of_divisors_bound (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hbound : ∏ x ∈ divisorsIn L n, x < n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n
```

- `power_ne_of_divMaxPow` · line 192 · unverified · axioms unavailable

```lean
theorem power_ne_of_divMaxPow (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hrem : ∀ x ∈ L, n.divMaxPow x ≠ 1) :
    ∀ x ∈ L, ∀ k : ℕ, x ^ k ≠ n
```

- `cover_of_sumReach` · line 199 · unverified · axioms unavailable

```lean
theorem cover_of_sumReach (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (h : SumReach L.toFinset n) : Covered L n
```

- `cover_product` · line 208 · unverified · axioms unavailable

```lean
theorem cover_product (L : List ℕ) (S : Finset ℕ) (n : ℕ)
    (hs : S ⊆ L.toFinset) (hne : S.Nonempty) (he : ∏ x ∈ S, x = n) :
    Covered L n
```

- `next_eq` · line 212 · unverified · axioms unavailable

```lean
theorem next_eq (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (hnot : ¬ Covered L n) (hbelow : ∀ m, 0 < m → m < n → Covered L m) :
    OMA.S_oeis_a126326.next L = n
```

- `next_eq_of_intervals` · line 221 · unverified · axioms unavailable

```lean
theorem next_eq_of_intervals (L : List ℕ) (xs : List (ℕ × ℕ)) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 0 < n) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n)
    (hbelow : ∀ m, 0 < m → m < n → ¬ InIntervals m xs → Covered L m) :
    OMA.S_oeis_a126326.next L = n
```

- `in_singletonIntervals` · line 241 · unverified · axioms unavailable

```lean
theorem in_singletonIntervals (G : List ℕ) (n : ℕ) :
    InIntervals n (singletonIntervals G) ↔ n ∈ G
```

- `mem_gap_of_fillsBelow` · line 259 · unverified · axioms unavailable

```lean
theorem mem_gap_of_fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n m : ℕ)
    (h : fillsBelow xs G n) (hm : m < n) (hnot : ¬InIntervals m xs) : m ∈ G
```

- `simpleGap_covered` · line 281 · unverified · axioms unavailable

```lean
theorem simpleGap_covered (L : List ℕ) (n : ℕ) (h : simpleGap L n) : Covered L n
```

- `product_ne_of_subsets` · line 293 · unverified · axioms unavailable

```lean
theorem product_ne_of_subsets (L : List ℕ) (n : ℕ)
    (h : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n
```

- `stripCheck_pow` · line 308 · unverified · axioms unavailable

```lean
theorem stripCheck_pow (fuel b k : ℕ) (hb : 0 < b) : stripCheck fuel b (b^k) = false
```

- `power_ne_of_stripCheck` · line 321 · unverified · axioms unavailable

```lean
theorem power_ne_of_stripCheck (L : List ℕ) (n fuel : ℕ) (hn : 1 < n)
    (hpos : ∀ x ∈ L, 0 < x)
    (hcheck : ∀ x ∈ L, x = 1 ∨ stripCheck fuel x n = true) :
    ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n
```

- `next_cert` · line 332 · unverified · axioms unavailable

```lean
theorem next_cert (L : List ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n
```

- `intervals_initial` · line 344 · unverified · axioms unavailable

```lean
theorem intervals_initial : ∀ m, SumReach ([1] : List ℕ).toFinset m ↔
    InIntervals m [(0,1)]
```

- `listSet_eq` · line 356 · unverified · axioms unavailable

```lean
theorem listSet_eq (L : List ℕ) (h : L.Nodup) : listSet L h = L.toFinset
```

- `simpleGap_mono` · line 360 · unverified · axioms unavailable

```lean
theorem simpleGap_mono (L M : List ℕ) (hsub : ∀ x ∈ L, x ∈ M) (n : ℕ)
    (h : simpleGap L n) : simpleGap M n
```

- `next_cert_set` · line 367 · unverified · axioms unavailable

```lean
theorem next_cert_set (L : List ℕ) (S : Finset ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (heq : S = L.toFinset) (hS : ∀ m, SumReach S m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ T ∈ (S.filter (fun x => x ∣ n)).powerset, ∏ x ∈ T, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n
```

- `nd1` · line 385 · unverified · axioms unavailable

```lean
theorem nd1 : prefix1.Nodup
```

- `set_eq1` · line 387 · unverified · axioms unavailable

```lean
theorem set_eq1 : set1 = prefix1.toFinset
```

- `sums1` · line 389 · unverified · axioms unavailable

```lean
theorem sums1 : ∀ m, SumReach set1 m ↔ InIntervals m intervals1
```

- `terms1` · line 392 · unverified · axioms unavailable

```lean
theorem terms1 : terms 0 = prefix1
```

- `value1` · line 393 · unverified · axioms unavailable

```lean
theorem value1 : a 1 = 1
```

- `nd2` · line 396 · unverified · axioms unavailable

```lean
theorem nd2 : prefix2.Nodup
```

- `set_eq2` · line 399 · unverified · axioms unavailable

```lean
theorem set_eq2 : set2 = prefix2.toFinset
```

- `sub2` · line 400 · unverified · axioms unavailable

```lean
theorem sub2 : ∀ x ∈ prefix1, x ∈ prefix2
```

- `gaps2` · line 405 · unverified · axioms unavailable

```lean
theorem gaps2 : ∀ g ∈ ([] : List ℕ), simpleGap prefix1 g
```

- `next2` · line 408 · unverified · axioms unavailable

```lean
theorem next2 : OMA.S_oeis_a126326.next prefix1 = 2
```

- `terms2` · line 412 · unverified · axioms unavailable

```lean
theorem terms2 : terms 1 = prefix2
```

- `value2` · line 416 · unverified · axioms unavailable

```lean
theorem value2 : a 2 = 2
```

- `sums2` · line 420 · unverified · axioms unavailable

```lean
theorem sums2 : ∀ m, SumReach set2 m ↔ InIntervals m intervals2
```

- `nd3` · line 431 · unverified · axioms unavailable

```lean
theorem nd3 : prefix3.Nodup
```

- `set_eq3` · line 434 · unverified · axioms unavailable

```lean
theorem set_eq3 : set3 = prefix3.toFinset
```

3,983 more declarations are in [`Fast500.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A126326/lean/unverified/Fast500.lean).

### [`Finite.lean`](lean/unverified/Finite.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a126326`

- `product_ne_of_divisors_bound` · line 6 · unverified · axioms unavailable

```lean
theorem product_ne_of_divisors_bound (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hbound : ∏ x ∈ divisorsIn L n, x < n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n
```

- `power_ne_of_divMaxPow` · line 22 · unverified · axioms unavailable

```lean
theorem power_ne_of_divMaxPow (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hrem : ∀ x ∈ L, n.divMaxPow x ≠ 1) :
    ∀ x ∈ L, ∀ k : ℕ, x ^ k ≠ n
```

- `cover_of_sumReach` · line 29 · unverified · axioms unavailable

```lean
theorem cover_of_sumReach (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (h : SumReach L.toFinset n) : Covered L n
```

- `cover_product` · line 38 · unverified · axioms unavailable

```lean
theorem cover_product (L : List ℕ) (S : Finset ℕ) (n : ℕ)
    (hs : S ⊆ L.toFinset) (hne : S.Nonempty) (he : ∏ x ∈ S, x = n) :
    Covered L n
```

- `next_eq` · line 42 · unverified · axioms unavailable

```lean
theorem next_eq (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (hnot : ¬ Covered L n) (hbelow : ∀ m, 0 < m → m < n → Covered L m) :
    OMA.S_oeis_a126326.next L = n
```

- `next_eq_of_intervals` · line 51 · unverified · axioms unavailable

```lean
theorem next_eq_of_intervals (L : List ℕ) (xs : List (ℕ × ℕ)) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 0 < n) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n)
    (hbelow : ∀ m, 0 < m → m < n → ¬ InIntervals m xs → Covered L m) :
    OMA.S_oeis_a126326.next L = n
```

- `in_singletonIntervals` · line 71 · unverified · axioms unavailable

```lean
theorem in_singletonIntervals (G : List ℕ) (n : ℕ) :
    InIntervals n (singletonIntervals G) ↔ n ∈ G
```

- `mem_gap_of_fillsBelow` · line 89 · unverified · axioms unavailable

```lean
theorem mem_gap_of_fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n m : ℕ)
    (h : fillsBelow xs G n) (hm : m < n) (hnot : ¬InIntervals m xs) : m ∈ G
```

- `simpleGap_covered` · line 111 · unverified · axioms unavailable

```lean
theorem simpleGap_covered (L : List ℕ) (n : ℕ) (h : simpleGap L n) : Covered L n
```

- `product_ne_of_subsets` · line 123 · unverified · axioms unavailable

```lean
theorem product_ne_of_subsets (L : List ℕ) (n : ℕ)
    (h : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n
```

- `stripCheck_pow` · line 138 · unverified · axioms unavailable

```lean
theorem stripCheck_pow (fuel b k : ℕ) (hb : 0 < b) : stripCheck fuel b (b^k) = false
```

- `power_ne_of_stripCheck` · line 151 · unverified · axioms unavailable

```lean
theorem power_ne_of_stripCheck (L : List ℕ) (n fuel : ℕ) (hn : 1 < n)
    (hpos : ∀ x ∈ L, 0 < x)
    (hcheck : ∀ x ∈ L, x = 1 ∨ stripCheck fuel x n = true) :
    ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n
```

- `next_cert` · line 162 · unverified · axioms unavailable

```lean
theorem next_cert (L : List ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n
```

- `intervals_initial` · line 174 · unverified · axioms unavailable

```lean
theorem intervals_initial : ∀ m, SumReach ([1] : List ℕ).toFinset m ↔
    InIntervals m [(0,1)]
```

- `listSet_eq` · line 186 · unverified · axioms unavailable

```lean
theorem listSet_eq (L : List ℕ) (h : L.Nodup) : listSet L h = L.toFinset
```

- `simpleGap_mono` · line 190 · unverified · axioms unavailable

```lean
theorem simpleGap_mono (L M : List ℕ) (hsub : ∀ x ∈ L, x ∈ M) (n : ℕ)
    (h : simpleGap L n) : simpleGap M n
```

- `next_cert_set` · line 197 · unverified · axioms unavailable

```lean
theorem next_cert_set (L : List ℕ) (S : Finset ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (heq : S = L.toFinset) (hS : ∀ m, SumReach S m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ T ∈ (S.filter (fun x => x ∣ n)).powerset, ∏ x ∈ T, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n
```

### [`Finite200Old.lean`](lean/unverified/Finite200Old.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `in_insertInterval` · line 66 · unverified · axioms unavailable

```lean
theorem in_insertInterval (a b n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (insertInterval a b xs) ↔ (a ≤ n ∧ n ≤ b) ∨ InIntervals n xs
```

- `in_unionIntervals` · line 84 · unverified · axioms unavailable

```lean
theorem in_unionIntervals (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionIntervals xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_shiftIntervals` · line 95 · unverified · axioms unavailable

```lean
theorem in_shiftIntervals (x n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (shiftIntervals x xs) ↔ x ≤ n ∧ InIntervals (n-x) xs
```

- `sumReach_insert` · line 107 · unverified · axioms unavailable

```lean
theorem sumReach_insert (S : Finset ℕ) (x n : ℕ) (hx : x ∉ S) :
    SumReach (insert x S) n ↔ SumReach S n ∨ (x ≤ n ∧ SumReach S (n-x))
```

- `interval_step` · line 123 · unverified · axioms unavailable

```lean
theorem interval_step (S : Finset ℕ) (xs : List (ℕ × ℕ))
    (hS : ∀ n, SumReach S n ↔ InIntervals n xs) (x : ℕ) (hx : x ∉ S) :
    ∀ n, SumReach (insert x S) n ↔
      InIntervals n (unionIntervals xs (shiftIntervals x xs))
```

- `product_ne_of_divisors_bound` · line 137 · unverified · axioms unavailable

```lean
theorem product_ne_of_divisors_bound (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hbound : ∏ x ∈ divisorsIn L n, x < n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n
```

- `power_ne_of_divMaxPow` · line 153 · unverified · axioms unavailable

```lean
theorem power_ne_of_divMaxPow (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hrem : ∀ x ∈ L, n.divMaxPow x ≠ 1) :
    ∀ x ∈ L, ∀ k : ℕ, x ^ k ≠ n
```

- `cover_of_sumReach` · line 160 · unverified · axioms unavailable

```lean
theorem cover_of_sumReach (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (h : SumReach L.toFinset n) : Covered L n
```

- `cover_product` · line 169 · unverified · axioms unavailable

```lean
theorem cover_product (L : List ℕ) (S : Finset ℕ) (n : ℕ)
    (hs : S ⊆ L.toFinset) (hne : S.Nonempty) (he : ∏ x ∈ S, x = n) :
    Covered L n
```

- `next_eq` · line 173 · unverified · axioms unavailable

```lean
theorem next_eq (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (hnot : ¬ Covered L n) (hbelow : ∀ m, 0 < m → m < n → Covered L m) :
    OMA.S_oeis_a126326.next L = n
```

- `next_eq_of_intervals` · line 182 · unverified · axioms unavailable

```lean
theorem next_eq_of_intervals (L : List ℕ) (xs : List (ℕ × ℕ)) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 0 < n) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n)
    (hbelow : ∀ m, 0 < m → m < n → ¬ InIntervals m xs → Covered L m) :
    OMA.S_oeis_a126326.next L = n
```

- `in_singletonIntervals` · line 202 · unverified · axioms unavailable

```lean
theorem in_singletonIntervals (G : List ℕ) (n : ℕ) :
    InIntervals n (singletonIntervals G) ↔ n ∈ G
```

- `mem_gap_of_fillsBelow` · line 220 · unverified · axioms unavailable

```lean
theorem mem_gap_of_fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n m : ℕ)
    (h : fillsBelow xs G n) (hm : m < n) (hnot : ¬InIntervals m xs) : m ∈ G
```

- `simpleGap_covered` · line 242 · unverified · axioms unavailable

```lean
theorem simpleGap_covered (L : List ℕ) (n : ℕ) (h : simpleGap L n) : Covered L n
```

- `product_ne_of_subsets` · line 254 · unverified · axioms unavailable

```lean
theorem product_ne_of_subsets (L : List ℕ) (n : ℕ)
    (h : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n
```

- `stripCheck_pow` · line 269 · unverified · axioms unavailable

```lean
theorem stripCheck_pow (fuel b k : ℕ) (hb : 0 < b) : stripCheck fuel b (b^k) = false
```

- `power_ne_of_stripCheck` · line 282 · unverified · axioms unavailable

```lean
theorem power_ne_of_stripCheck (L : List ℕ) (n fuel : ℕ) (hn : 1 < n)
    (hpos : ∀ x ∈ L, 0 < x)
    (hcheck : ∀ x ∈ L, x = 1 ∨ stripCheck fuel x n = true) :
    ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n
```

- `next_cert` · line 293 · unverified · axioms unavailable

```lean
theorem next_cert (L : List ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n
```

- `intervals_initial` · line 305 · unverified · axioms unavailable

```lean
theorem intervals_initial : ∀ m, SumReach ([1] : List ℕ).toFinset m ↔
    InIntervals m [(0,1)]
```

- `sums1` · line 324 · unverified · axioms unavailable

```lean
theorem sums1 : ∀ m, SumReach prefix1.toFinset m ↔ InIntervals m intervals1
```

- `terms1` · line 325 · unverified · axioms unavailable

```lean
theorem terms1 : terms 0 = prefix1
```

- `value1` · line 326 · unverified · axioms unavailable

```lean
theorem value1 : a 1 = 1
```

- `next2` · line 330 · unverified · axioms unavailable

```lean
theorem next2 : OMA.S_oeis_a126326.next prefix1 = 2
```

- `terms2` · line 334 · unverified · axioms unavailable

```lean
theorem terms2 : terms 1 = prefix2
```

- `value2` · line 339 · unverified · axioms unavailable

```lean
theorem value2 : a 2 = 2
```

- `sums2` · line 344 · unverified · axioms unavailable

```lean
theorem sums2 : ∀ m, SumReach prefix2.toFinset m ↔ InIntervals m intervals2
```

- `next3` · line 353 · unverified · axioms unavailable

```lean
theorem next3 : OMA.S_oeis_a126326.next prefix2 = 5
```

- `terms3` · line 357 · unverified · axioms unavailable

```lean
theorem terms3 : terms 2 = prefix3
```

- `value3` · line 362 · unverified · axioms unavailable

```lean
theorem value3 : a 3 = 5
```

- `sums3` · line 367 · unverified · axioms unavailable

```lean
theorem sums3 : ∀ m, SumReach prefix3.toFinset m ↔ InIntervals m intervals3
```

- `next4` · line 376 · unverified · axioms unavailable

```lean
theorem next4 : OMA.S_oeis_a126326.next prefix3 = 9
```

- `terms4` · line 380 · unverified · axioms unavailable

```lean
theorem terms4 : terms 3 = prefix4
```

- `value4` · line 385 · unverified · axioms unavailable

```lean
theorem value4 : a 4 = 9
```

- `sums4` · line 390 · unverified · axioms unavailable

```lean
theorem sums4 : ∀ m, SumReach prefix4.toFinset m ↔ InIntervals m intervals4
```

- `next5` · line 399 · unverified · axioms unavailable

```lean
theorem next5 : OMA.S_oeis_a126326.next prefix4 = 13
```

- `terms5` · line 403 · unverified · axioms unavailable

```lean
theorem terms5 : terms 4 = prefix5
```

- `value5` · line 408 · unverified · axioms unavailable

```lean
theorem value5 : a 5 = 13
```

- `sums5` · line 413 · unverified · axioms unavailable

```lean
theorem sums5 : ∀ m, SumReach prefix5.toFinset m ↔ InIntervals m intervals5
```

- `next6` · line 422 · unverified · axioms unavailable

```lean
theorem next6 : OMA.S_oeis_a126326.next prefix5 = 31
```

- `terms6` · line 426 · unverified · axioms unavailable

```lean
theorem terms6 : terms 5 = prefix6
```

778 more declarations are in [`Finite200Old.lean`](lean/unverified/Finite200Old.lean).

### [`GFTailTest.lean`](lean/GFTailTest.lean)

**verified (not standalone, imports `Base16.lean`).**

- `A126326Squares.cast_step` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.cast_step (p : ℕ) :
  Function.Semiconj (A126326Squares.castState p) A126326Squares.step A126326Squares.step
```

- `A126326Squares.squareResidue_of_square` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
  A126326Squares.squareResidue p z
```

- `A126326Squares.square_constraint` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.square_constraint (p t : ℕ) [NeZero p] (v : A126326Squares.State ℤ)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v) (k : ℕ)
  (hs : IsSquare (A126326Squares.value v k)) :
  A126326Squares.squareResidue p (A126326Squares.step^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Squares.mem_lifts` · line 50 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor) (A : List ℕ) (hA : k % old ∈ A) :
  k % (old * factor) ∈ A126326Squares.lifts old factor A
```

- `A126326Squares.sieve_step` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.sieve_step (p t old factor : ℕ) [NeZero p] (v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Squares.squareResidue p (A126326Squares.step^[j % t] (A126326Squares.castState p v)).1 → j ∈ B)
  (k : ℕ) (hs : IsSquare (A126326Squares.value v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Squares.base_six` · line 82 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.base_six (v : A126326Squares.State ℤ) :
  A126326Squares.baseStep^[6] v = A126326Squares.scale 4 (A126326Squares.blockStep v)
```

- `A126326Squares.block_scale` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.block_scale (a : ℤ) (v : A126326Squares.State ℤ) :
  A126326Squares.blockStep (A126326Squares.scale a v) = A126326Squares.scale a (A126326Squares.blockStep v)
```

- `A126326Squares.scale_scale` · line 95 · verified · axioms `propext`

```lean
A126326Squares.scale_scale (a b : ℤ) (v : A126326Squares.State ℤ) :
  A126326Squares.scale a (A126326Squares.scale b v) = A126326Squares.scale (a * b) v
```

- `A126326Squares.base_blocks` · line 99 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.base_blocks (k : ℕ) (v : A126326Squares.State ℤ) :
  A126326Squares.baseStep^[6 * k] v = A126326Squares.scale (4 ^ k) (A126326Squares.blockStep^[k] v)
```

- `A126326Squares.observe_step` · line 109 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.observe_step : Function.Semiconj A126326Squares.observe A126326Squares.blockStep A126326Squares.step
```

- `A126326Squares.first_blocks` · line 116 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.first_blocks (k : ℕ) (v : A126326Squares.State ℤ) :
  (A126326Squares.baseStep^[6 * k] v).1 = 4 ^ k * A126326Squares.value (A126326Squares.observe v) k
```

- `A126326Squares.nonsquare_scaled` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare_scaled (k : ℕ) (z : ℤ) (hz : ¬IsSquare z) : ¬IsSquare (4 ^ k * z)
```

- `A126326Squares.tail_blocks` · line 142 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.tail_blocks (r k : ℕ) :
  A126326Squares.tail (r + 12 * k) = 4 ^ k * A126326Squares.value (A126326Squares.observe (A126326Squares.tailSeed r)) k
```

- `A126326Squares.tail_shift` · line 153 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.tail_shift (n j : ℕ) :
  A126326Squares.tail (n + 2 * j) =
    (A126326Squares.baseStep^[j]
        (A126326Squares.baseStep^[n / 2] (if n % 2 = 0 then (752, 1968, 6594) else (1618, 5090, 15620)))).1
```

- `A126326Squares.tail_recurrence` · line 160 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.tail_recurrence (n : ℕ) :
  A126326Squares.tail (n + 6) =
    2 * A126326Squares.tail (n + 4) + 4 * A126326Squares.tail (n + 2) - 2 * A126326Squares.tail n
```

- `A126326GeneratingFunction.numerator_expanded` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326GeneratingFunction.numerator_expanded :
  A126326GeneratingFunction.numerator =
    PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C 3 * PowerSeries.X ^ 3 +
                              PowerSeries.C 5 * PowerSeries.X ^ 4 -
                            PowerSeries.X ^ 5 +
                          PowerSeries.C 5 * PowerSeries.X ^ 6 -
                        PowerSeries.C 9 * PowerSeries.X ^ 7 -
                      PowerSeries.C 2 * PowerSeries.X ^ 8 +
                    PowerSeries.C 6 * PowerSeries.X ^ 9 -
                  PowerSeries.C 10 * PowerSeries.X ^ 10 +
                PowerSeries.C 166 * PowerSeries.X ^ 11 -
              PowerSeries.C 114 * PowerSeries.X ^ 12 +
            PowerSeries.C 184 * PowerSeries.X ^ 13 -
          PowerSeries.C 472 * PowerSeries.X ^ 14 +
        PowerSeries.C 26 * PowerSeries.X ^ 15 +
      PowerSeries.C 210 * PowerSeries.X ^ 16
```

- `A126326GeneratingFunction.coefficient_product` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326GeneratingFunction.coefficient_product (n : ℕ) :
  (PowerSeries.coeff n) (A126326GeneratingFunction.F * A126326GeneratingFunction.denominator) =
    (((if n = 0 then 0 else ↑(OMA.S_oeis_a126326.a n)) -
          2 * if 2 ≤ n then if n - 2 = 0 then 0 else ↑(OMA.S_oeis_a126326.a (n - 2)) else 0) -
        4 * if 4 ≤ n then if n - 4 = 0 then 0 else ↑(OMA.S_oeis_a126326.a (n - 4)) else 0) +
      2 * if 6 ≤ n then if n - 6 = 0 then 0 else ↑(OMA.S_oeis_a126326.a (n - 6)) else 0
```

- `A126326GeneratingFunction.numerator_high` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326GeneratingFunction.numerator_high (n : ℕ) (hn : 16 < n) :
  (PowerSeries.coeff n) A126326GeneratingFunction.numerator = 0
```

- `A126326GeneratingFunction.gf_of_recurrence` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326GeneratingFunction.gf_of_recurrence
  (hr :
    ∀ (n : ℕ),
      16 < n →
        ↑(OMA.S_oeis_a126326.a n) =
          2 * ↑(OMA.S_oeis_a126326.a (n - 2)) + 4 * ↑(OMA.S_oeis_a126326.a (n - 4)) -
            2 * ↑(OMA.S_oeis_a126326.a (n - 6))) :
  A126326GeneratingFunction.F * A126326GeneratingFunction.denominator = A126326GeneratingFunction.numerator
```

- `A126326GeneratingFunction.recurrence_of_gf` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326GeneratingFunction.recurrence_of_gf
  (hf : A126326GeneratingFunction.F * A126326GeneratingFunction.denominator = A126326GeneratingFunction.numerator)
  (n : ℕ) (hn : 16 < n) :
  ↑(OMA.S_oeis_a126326.a n) =
    2 * ↑(OMA.S_oeis_a126326.a (n - 2)) + 4 * ↑(OMA.S_oeis_a126326.a (n - 4)) - 2 * ↑(OMA.S_oeis_a126326.a (n - 6))
```

- `A126326GeneratingFunction.gf_iff_recurrence` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326GeneratingFunction.gf_iff_recurrence :
  A126326GeneratingFunction.F * A126326GeneratingFunction.denominator = A126326GeneratingFunction.numerator ↔
    ∀ (n : ℕ),
      16 < n →
        ↑(OMA.S_oeis_a126326.a n) =
          2 * ↑(OMA.S_oeis_a126326.a (n - 2)) + 4 * ↑(OMA.S_oeis_a126326.a (n - 4)) -
            2 * ↑(OMA.S_oeis_a126326.a (n - 6))
```

- `A126326GeneratingFunction.tail_identification` · line 274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326GeneratingFunction.tail_identification
  (hr :
    ∀ (n : ℕ),
      16 < n →
        ↑(OMA.S_oeis_a126326.a n) =
          2 * ↑(OMA.S_oeis_a126326.a (n - 2)) + 4 * ↑(OMA.S_oeis_a126326.a (n - 4)) -
            2 * ↑(OMA.S_oeis_a126326.a (n - 6)))
  (n : ℕ) : ↑(OMA.S_oeis_a126326.a (n + 12)) = A126326Squares.tail n
```

### [`GFTest.lean`](lean/GFTest.lean)

**verified (not standalone, imports `Base16.lean`).**

- `A126326GeneratingFunction.numerator_expanded` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326GeneratingFunction.numerator_expanded :
  A126326GeneratingFunction.numerator =
    PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C 3 * PowerSeries.X ^ 3 +
                              PowerSeries.C 5 * PowerSeries.X ^ 4 -
                            PowerSeries.X ^ 5 +
                          PowerSeries.C 5 * PowerSeries.X ^ 6 -
                        PowerSeries.C 9 * PowerSeries.X ^ 7 -
                      PowerSeries.C 2 * PowerSeries.X ^ 8 +
                    PowerSeries.C 6 * PowerSeries.X ^ 9 -
                  PowerSeries.C 10 * PowerSeries.X ^ 10 +
                PowerSeries.C 166 * PowerSeries.X ^ 11 -
              PowerSeries.C 114 * PowerSeries.X ^ 12 +
            PowerSeries.C 184 * PowerSeries.X ^ 13 -
          PowerSeries.C 472 * PowerSeries.X ^ 14 +
        PowerSeries.C 26 * PowerSeries.X ^ 15 +
      PowerSeries.C 210 * PowerSeries.X ^ 16
```

- `A126326GeneratingFunction.coefficient_product` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326GeneratingFunction.coefficient_product (n : ℕ) :
  (PowerSeries.coeff n) (A126326GeneratingFunction.F * A126326GeneratingFunction.denominator) =
    (((if n = 0 then 0 else ↑(OMA.S_oeis_a126326.a n)) -
          2 * if 2 ≤ n then if n - 2 = 0 then 0 else ↑(OMA.S_oeis_a126326.a (n - 2)) else 0) -
        4 * if 4 ≤ n then if n - 4 = 0 then 0 else ↑(OMA.S_oeis_a126326.a (n - 4)) else 0) +
      2 * if 6 ≤ n then if n - 6 = 0 then 0 else ↑(OMA.S_oeis_a126326.a (n - 6)) else 0
```

- `A126326GeneratingFunction.numerator_high` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326GeneratingFunction.numerator_high (n : ℕ) (hn : 16 < n) :
  (PowerSeries.coeff n) A126326GeneratingFunction.numerator = 0
```

- `A126326GeneratingFunction.gf_of_recurrence` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326GeneratingFunction.gf_of_recurrence
  (hr :
    ∀ (n : ℕ),
      16 < n →
        ↑(OMA.S_oeis_a126326.a n) =
          2 * ↑(OMA.S_oeis_a126326.a (n - 2)) + 4 * ↑(OMA.S_oeis_a126326.a (n - 4)) -
            2 * ↑(OMA.S_oeis_a126326.a (n - 6))) :
  A126326GeneratingFunction.F * A126326GeneratingFunction.denominator = A126326GeneratingFunction.numerator
```

### [`GapPowerExample.lean`](lean/unverified/GapPowerExample.lean)

**unverified — fails.**

First error

> Function expected at
>   Finset
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   ℤ
> 
> Hint: The identifier `Finset` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

- `example_geometry` · line 6 · unverified · axioms unavailable

```lean
theorem example_geometry : geometry 15 10 4 exampleHoles
```

- `sumReach_iff_mem_image` · line 9 · unverified · axioms unavailable

```lean
theorem sumReach_iff_mem_image (S : Finset ℤ) (z : ℤ) :
    sumReach S z ↔ z∈S.powerset.image (fun U => ∑ u∈U,u)
```

- `example_subset_sums` · line 13 · unverified · axioms unavailable

```lean
theorem example_subset_sums (z : ℤ) : sumReach exampleSet z ↔ pattern 40 exampleHoles z
```

- `example_candidate_is_power` · line 21 · unverified · axioms unavailable

```lean
theorem example_candidate_is_power : OMA.S_oeis_a126326.Covered [1,2,5,6,11,15] 36
```

### [`GapProductExample.lean`](lean/unverified/GapProductExample.lean)

**unverified — fails.**

First error

> unknown namespace `A126326Certificate`

- `uncovered_cert` · line 6 · unverified · axioms unavailable

```lean
theorem uncovered_cert (L : List ℕ) (xs : List (ℕ×ℕ)) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 1<n) (hpos : ∀ x∈L,0<x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S∈(divisorsIn L n).powerset,∏ x∈S,x≠n)
    (hpow : ∀ x∈L,x=1 ∨ stripCheck (Nat.log2 n+1) x n=true) : ¬Covered L n
```

- `sums1` · line 18 · unverified · axioms unavailable

```lean
theorem sums1 : ∀ m, SumReach pref1.toFinset m ↔ InIntervals m iv1
```

- `unc2` · line 22 · unverified · axioms unavailable

```lean
theorem unc2 : ¬Covered pref1 2
```

- `sums2` · line 25 · unverified · axioms unavailable

```lean
theorem sums2 : ∀ m, SumReach pref2.toFinset m ↔ InIntervals m iv2
```

- `unc3` · line 34 · unverified · axioms unavailable

```lean
theorem unc3 : ¬Covered pref2 10
```

- `sums3` · line 37 · unverified · axioms unavailable

```lean
theorem sums3 : ∀ m, SumReach pref3.toFinset m ↔ InIntervals m iv3
```

- `unc4` · line 46 · unverified · axioms unavailable

```lean
theorem unc4 : ¬Covered pref3 15
```

- `sums4` · line 49 · unverified · axioms unavailable

```lean
theorem sums4 : ∀ m, SumReach pref4.toFinset m ↔ InIntervals m iv4
```

- `unc5` · line 58 · unverified · axioms unavailable

```lean
theorem unc5 : ¬Covered pref4 22
```

- `sums5` · line 61 · unverified · axioms unavailable

```lean
theorem sums5 : ∀ m, SumReach pref5.toFinset m ↔ InIntervals m iv5
```

- `unc6` · line 70 · unverified · axioms unavailable

```lean
theorem unc6 : ¬Covered pref5 42
```

- `sums6` · line 73 · unverified · axioms unavailable

```lean
theorem sums6 : ∀ m, SumReach pref6.toFinset m ↔ InIntervals m iv6
```

- `unc7` · line 82 · unverified · axioms unavailable

```lean
theorem unc7 : ¬Covered pref6 56
```

- `sums7` · line 85 · unverified · axioms unavailable

```lean
theorem sums7 : ∀ m, SumReach pref7.toFinset m ↔ InIntervals m iv7
```

- `unc8` · line 94 · unverified · axioms unavailable

```lean
theorem unc8 : ¬Covered pref7 61
```

- `sums8` · line 97 · unverified · axioms unavailable

```lean
theorem sums8 : ∀ m, SumReach pref8.toFinset m ↔ InIntervals m iv8
```

- `unc9` · line 106 · unverified · axioms unavailable

```lean
theorem unc9 : ¬Covered pref8 97
```

- `sums9` · line 109 · unverified · axioms unavailable

```lean
theorem sums9 : ∀ m, SumReach pref9.toFinset m ↔ InIntervals m iv9
```

- `unc10` · line 118 · unverified · axioms unavailable

```lean
theorem unc10 : ¬Covered pref9 102
```

- `sums10` · line 121 · unverified · axioms unavailable

```lean
theorem sums10 : ∀ m, SumReach pref10.toFinset m ↔ InIntervals m iv10
```

- `unc11` · line 130 · unverified · axioms unavailable

```lean
theorem unc11 : ¬Covered pref10 357
```

- `sums11` · line 133 · unverified · axioms unavailable

```lean
theorem sums11 : ∀ m, SumReach pref11.toFinset m ↔ InIntervals m iv11
```

- `unc12` · line 142 · unverified · axioms unavailable

```lean
theorem unc12 : ¬Covered pref11 362
```

- `sums12` · line 145 · unverified · axioms unavailable

```lean
theorem sums12 : ∀ m, SumReach pref12.toFinset m ↔ InIntervals m iv12
```

- `unc13` · line 154 · unverified · axioms unavailable

```lean
theorem unc13 : ¬Covered pref12 403
```

- `sums13` · line 157 · unverified · axioms unavailable

```lean
theorem sums13 : ∀ m, SumReach pref13.toFinset m ↔ InIntervals m iv13
```

- `unc14` · line 166 · unverified · axioms unavailable

```lean
theorem unc14 : ¬Covered pref13 1326
```

- `sums14` · line 169 · unverified · axioms unavailable

```lean
theorem sums14 : ∀ m, SumReach pref14.toFinset m ↔ InIntervals m iv14
```

- `unc15` · line 178 · unverified · axioms unavailable

```lean
theorem unc15 : ¬Covered pref14 2805
```

- `sums15` · line 181 · unverified · axioms unavailable

```lean
theorem sums15 : ∀ m, SumReach pref15.toFinset m ↔ InIntervals m iv15
```

- `unc16` · line 190 · unverified · axioms unavailable

```lean
theorem unc16 : ¬Covered pref15 2810
```

- `sums16` · line 193 · unverified · axioms unavailable

```lean
theorem sums16 : ∀ m, SumReach pref16.toFinset m ↔ InIntervals m iv16
```

- `unc17` · line 202 · unverified · axioms unavailable

```lean
theorem unc17 : ¬Covered pref16 2851
```

- `sums17` · line 205 · unverified · axioms unavailable

```lean
theorem sums17 : ∀ m, SumReach pref17.toFinset m ↔ InIntervals m iv17
```

- `unc18` · line 214 · unverified · axioms unavailable

```lean
theorem unc18 : ¬Covered pref17 8670
```

- `sums18` · line 217 · unverified · axioms unavailable

```lean
theorem sums18 : ∀ m, SumReach pref18.toFinset m ↔ InIntervals m iv18
```

- `all_uncovered` · line 224 · unverified · axioms unavailable

```lean
theorem all_uncovered (i : Fin 18) : ¬ Covered (pref18.take i.val) (pref18[i.val]!)
```

- `has_geometry` · line 246 · unverified · axioms unavailable

```lean
theorem has_geometry : A126326Gaps.geometry 8670 2652 204 H
```

- `sum_pattern` · line 249 · unverified · axioms unavailable

```lean
theorem sum_pattern (n : ℕ) : SumReach pref18.toFinset n ↔
    A126326Gaps.pattern 19992 H (n:ℤ)
```

- `candidate_product` · line 255 · unverified · axioms unavailable

```lean
theorem candidate_product : ∃ S⊆pref18.toFinset,S.Nonempty ∧ (∏ x∈S,x)=19788
```

### [`GapProductTest.lean`](lean/unverified/GapProductTest.lean)

**unverified (not standalone, imports `salvage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'salvage'

- `recurrence_of_gf` · line 5 · unverified · axioms unavailable

```lean
theorem recurrence_of_gf (hf : F*denominator=numerator) (n : ℕ) (hn : 16<n) :
    (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6)
```

- `gf_iff_recurrence` · line 20 · unverified · axioms unavailable

```lean
theorem gf_iff_recurrence : F*denominator=numerator ↔
    ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6)
```

- `tail_identification` · line 28 · unverified · axioms unavailable

```lean
theorem tail_identification
    (hr : ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6))
    (n : ℕ) : (a (n+12) : ℤ) = tail n
```

- `pattern_reflect` · line 60 · unverified · axioms unavailable

```lean
theorem pattern_reflect (T : ℤ) (H : ℤ → Prop) (z : ℤ) :
    pattern T H (T-z) ↔ pattern T H z
```

- `advance_bound` · line 65 · unverified · axioms unavailable

```lean
theorem advance_bound (T d : ℤ) (H : ℤ → Prop) (hd : 0≤d)
    (hH : ∀ z, H z → 0<z ∧ z<T-d) (z : ℤ) (hz : advance T d H z) :
    0<z ∧ z<T-d
```

- `lower_update` · line 73 · unverified · axioms unavailable

```lean
theorem lower_update (T d : ℤ) (H : ℤ → Prop) (hd : 0≤d) (hdT : d<T)
    (hH : ∀ z, H z → 0<z ∧ z<T-d) (z : ℤ) (hz : z<T-d) :
    (pattern T H z ∨ pattern T H (z-(T-d))) ↔
      pattern (T+(T-d)) (advance T d H) z
```

- `pattern_step` · line 98 · unverified · axioms unavailable

```lean
theorem pattern_step (T d : ℤ) (H : ℤ → Prop) (hd : 0≤d) (hdT : d<T)
    (hH : ∀ z, H z → 0<z ∧ z<T-d)
    (hpairs : ∀ z, H z → ∀ w, H w → z+w≠d) (z : ℤ) :
    (pattern T H z ∨ pattern T H (z-(T-d))) ↔
      pattern (T+(T-d)) (advance T d H) z
```

- `geometry_bound` · line 153 · unverified · axioms unavailable

```lean
theorem geometry_bound {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    {z : ℤ} (hz : H z) : 0<z ∧ z≤h
```

- `geometry_no_pair` · line 158 · unverified · axioms unavailable

```lean
theorem geometry_no_pair {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    (z : ℤ) (hz : H z) (w : ℤ) (hw : H w) : z+w≠d
```

- `geometry_advance` · line 164 · unverified · axioms unavailable

```lean
theorem geometry_advance {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) :
    advance (2*e+h) d H = (fun z => H z ∨ z=2*e)
```

- `pair_geometry` · line 181 · unverified · axioms unavailable

```lean
theorem pair_geometry {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) :
    geometry (2*e+2*h-d) (2*e) h (fun z => H z ∨ z=2*e)
```

- `pair_pattern` · line 193 · unverified · axioms unavailable

```lean
theorem pair_pattern {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) (z : ℤ) :
    (pattern (2*e+h) H z ∨ pattern (2*e+h) H (z-(2*e+h-d))) ∨
      (pattern (2*e+h) H (z-(2*e+2*h-d)) ∨
        pattern (2*e+h) H (z-(2*e+2*h-d)-(2*e+h-d))) ↔
    pattern (2*(2*e+2*h-d)+2*e) (fun t => H t ∨ t=2*e) z
```

- `sumReach_insert` · line 250 · unverified · axioms unavailable

```lean
theorem sumReach_insert (S : Finset ℤ) (x z : ℤ) (hx : x∉S) :
    sumReach (insert x S) z ↔ sumReach S z ∨ sumReach S (z-x)
```

- `sumReach_reflect` · line 266 · unverified · axioms unavailable

```lean
theorem sumReach_reflect (S : Finset ℤ) (z : ℤ) :
    sumReach S z ↔ sumReach S ((∑ u ∈ S,u)-z)
```

- `sumReach_pair` · line 280 · unverified · axioms unavailable

```lean
theorem sumReach_pair {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    (S : Finset ℤ) (hbound : ∀ t∈S, t≤e)
    (hs : ∀ z, sumReach S z ↔ pattern (2*e+h) H z) (z : ℤ) :
    sumReach (insert (2*e+2*h-d) (insert (2*e+h-d) S)) z ↔
      pattern (2*(2*e+2*h-d)+2*e) (fun t => H t ∨ t=2*e) z
```

- `example_geometry` · line 308 · unverified · axioms unavailable

```lean
theorem example_geometry : geometry 15 10 4 exampleHoles
```

- `sumReach_iff_mem_image` · line 311 · unverified · axioms unavailable

```lean
theorem sumReach_iff_mem_image (S : Finset ℤ) (z : ℤ) :
    sumReach S z ↔ z∈S.powerset.image (fun U => ∑ u∈U,u)
```

- `example_subset_sums` · line 315 · unverified · axioms unavailable

```lean
theorem example_subset_sums (z : ℤ) : sumReach exampleSet z ↔ pattern 40 exampleHoles z
```

- `example_candidate_is_power` · line 323 · unverified · axioms unavailable

```lean
theorem example_candidate_is_power : OMA.S_oeis_a126326.Covered [1,2,5,6,11,15] 36
```

- `uncovered_cert` · line 333 · unverified · axioms unavailable

```lean
theorem uncovered_cert (L : List ℕ) (xs : List (ℕ×ℕ)) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 1<n) (hpos : ∀ x∈L,0<x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S∈(divisorsIn L n).powerset,∏ x∈S,x≠n)
    (hpow : ∀ x∈L,x=1 ∨ stripCheck (Nat.log2 n+1) x n=true) : ¬Covered L n
```

- `sums1` · line 345 · unverified · axioms unavailable

```lean
theorem sums1 : ∀ m, SumReach pref1.toFinset m ↔ InIntervals m iv1
```

- `unc2` · line 349 · unverified · axioms unavailable

```lean
theorem unc2 : ¬Covered pref1 2
```

- `sums2` · line 352 · unverified · axioms unavailable

```lean
theorem sums2 : ∀ m, SumReach pref2.toFinset m ↔ InIntervals m iv2
```

- `unc3` · line 361 · unverified · axioms unavailable

```lean
theorem unc3 : ¬Covered pref2 10
```

- `sums3` · line 364 · unverified · axioms unavailable

```lean
theorem sums3 : ∀ m, SumReach pref3.toFinset m ↔ InIntervals m iv3
```

- `unc4` · line 373 · unverified · axioms unavailable

```lean
theorem unc4 : ¬Covered pref3 15
```

- `sums4` · line 376 · unverified · axioms unavailable

```lean
theorem sums4 : ∀ m, SumReach pref4.toFinset m ↔ InIntervals m iv4
```

- `unc5` · line 385 · unverified · axioms unavailable

```lean
theorem unc5 : ¬Covered pref4 22
```

- `sums5` · line 388 · unverified · axioms unavailable

```lean
theorem sums5 : ∀ m, SumReach pref5.toFinset m ↔ InIntervals m iv5
```

- `unc6` · line 397 · unverified · axioms unavailable

```lean
theorem unc6 : ¬Covered pref5 42
```

- `sums6` · line 400 · unverified · axioms unavailable

```lean
theorem sums6 : ∀ m, SumReach pref6.toFinset m ↔ InIntervals m iv6
```

- `unc7` · line 409 · unverified · axioms unavailable

```lean
theorem unc7 : ¬Covered pref6 56
```

- `sums7` · line 412 · unverified · axioms unavailable

```lean
theorem sums7 : ∀ m, SumReach pref7.toFinset m ↔ InIntervals m iv7
```

- `unc8` · line 421 · unverified · axioms unavailable

```lean
theorem unc8 : ¬Covered pref7 61
```

- `sums8` · line 424 · unverified · axioms unavailable

```lean
theorem sums8 : ∀ m, SumReach pref8.toFinset m ↔ InIntervals m iv8
```

- `unc9` · line 433 · unverified · axioms unavailable

```lean
theorem unc9 : ¬Covered pref8 97
```

- `sums9` · line 436 · unverified · axioms unavailable

```lean
theorem sums9 : ∀ m, SumReach pref9.toFinset m ↔ InIntervals m iv9
```

- `unc10` · line 445 · unverified · axioms unavailable

```lean
theorem unc10 : ¬Covered pref9 102
```

- `sums10` · line 448 · unverified · axioms unavailable

```lean
theorem sums10 : ∀ m, SumReach pref10.toFinset m ↔ InIntervals m iv10
```

- `unc11` · line 457 · unverified · axioms unavailable

```lean
theorem unc11 : ¬Covered pref10 357
```

19 more declarations are in [`GapProductTest.lean`](lean/unverified/GapProductTest.lean).

### [`GapUpdate.lean`](lean/GapUpdate.lean)

**verified.**

- `A126326Gaps.pattern_reflect` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Gaps.pattern_reflect (T : ℤ) (H : ℤ → Prop) (z : ℤ) : A126326Gaps.pattern T H (T - z) ↔ A126326Gaps.pattern T H z
```

- `A126326Gaps.advance_bound` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.advance_bound (T d : ℤ) (H : ℤ → Prop) (hd : 0 ≤ d) (hH : ∀ (z : ℤ), H z → 0 < z ∧ z < T - d) (z : ℤ)
  (hz : A126326Gaps.advance T d H z) : 0 < z ∧ z < T - d
```

- `A126326Gaps.lower_update` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.lower_update (T d : ℤ) (H : ℤ → Prop) (hd : 0 ≤ d) (hdT : d < T) (hH : ∀ (z : ℤ), H z → 0 < z ∧ z < T - d)
  (z : ℤ) (hz : z < T - d) :
  A126326Gaps.pattern T H z ∨ A126326Gaps.pattern T H (z - (T - d)) ↔
    A126326Gaps.pattern (T + (T - d)) (A126326Gaps.advance T d H) z
```

- `A126326Gaps.pattern_step` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.pattern_step (T d : ℤ) (H : ℤ → Prop) (hd : 0 ≤ d) (hdT : d < T) (hH : ∀ (z : ℤ), H z → 0 < z ∧ z < T - d)
  (hpairs : ∀ (z : ℤ), H z → ∀ (w : ℤ), H w → z + w ≠ d) (z : ℤ) :
  A126326Gaps.pattern T H z ∨ A126326Gaps.pattern T H (z - (T - d)) ↔
    A126326Gaps.pattern (T + (T - d)) (A126326Gaps.advance T d H) z
```

### [`Generated.lean`](lean/unverified/Generated.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a126326`

- `sums1` · line 9 · unverified · axioms unavailable

```lean
theorem sums1 : ∀ m, SumReach prefix1.toFinset m ↔ InIntervals m intervals1
```

- `terms1` · line 10 · unverified · axioms unavailable

```lean
theorem terms1 : terms 0 = prefix1
```

- `value1` · line 11 · unverified · axioms unavailable

```lean
theorem value1 : a 1 = 1
```

- `next2` · line 15 · unverified · axioms unavailable

```lean
theorem next2 : OMA.S_oeis_a126326.next prefix1 = 2
```

- `terms2` · line 19 · unverified · axioms unavailable

```lean
theorem terms2 : terms 1 = prefix2
```

- `value2` · line 24 · unverified · axioms unavailable

```lean
theorem value2 : a 2 = 2
```

- `sums2` · line 29 · unverified · axioms unavailable

```lean
theorem sums2 : ∀ m, SumReach prefix2.toFinset m ↔ InIntervals m intervals2
```

- `next3` · line 38 · unverified · axioms unavailable

```lean
theorem next3 : OMA.S_oeis_a126326.next prefix2 = 5
```

- `terms3` · line 42 · unverified · axioms unavailable

```lean
theorem terms3 : terms 2 = prefix3
```

- `value3` · line 47 · unverified · axioms unavailable

```lean
theorem value3 : a 3 = 5
```

- `sums3` · line 52 · unverified · axioms unavailable

```lean
theorem sums3 : ∀ m, SumReach prefix3.toFinset m ↔ InIntervals m intervals3
```

- `next4` · line 61 · unverified · axioms unavailable

```lean
theorem next4 : OMA.S_oeis_a126326.next prefix3 = 9
```

- `terms4` · line 65 · unverified · axioms unavailable

```lean
theorem terms4 : terms 3 = prefix4
```

- `value4` · line 70 · unverified · axioms unavailable

```lean
theorem value4 : a 4 = 9
```

- `sums4` · line 75 · unverified · axioms unavailable

```lean
theorem sums4 : ∀ m, SumReach prefix4.toFinset m ↔ InIntervals m intervals4
```

- `next5` · line 84 · unverified · axioms unavailable

```lean
theorem next5 : OMA.S_oeis_a126326.next prefix4 = 13
```

- `terms5` · line 88 · unverified · axioms unavailable

```lean
theorem terms5 : terms 4 = prefix5
```

- `value5` · line 93 · unverified · axioms unavailable

```lean
theorem value5 : a 5 = 13
```

- `sums5` · line 98 · unverified · axioms unavailable

```lean
theorem sums5 : ∀ m, SumReach prefix5.toFinset m ↔ InIntervals m intervals5
```

- `next6` · line 107 · unverified · axioms unavailable

```lean
theorem next6 : OMA.S_oeis_a126326.next prefix5 = 31
```

- `terms6` · line 111 · unverified · axioms unavailable

```lean
theorem terms6 : terms 5 = prefix6
```

- `value6` · line 116 · unverified · axioms unavailable

```lean
theorem value6 : a 6 = 31
```

- `sums6` · line 121 · unverified · axioms unavailable

```lean
theorem sums6 : ∀ m, SumReach prefix6.toFinset m ↔ InIntervals m intervals6
```

- `next7` · line 130 · unverified · axioms unavailable

```lean
theorem next7 : OMA.S_oeis_a126326.next prefix6 = 35
```

- `terms7` · line 134 · unverified · axioms unavailable

```lean
theorem terms7 : terms 6 = prefix7
```

- `value7` · line 139 · unverified · axioms unavailable

```lean
theorem value7 : a 7 = 35
```

- `sums7` · line 144 · unverified · axioms unavailable

```lean
theorem sums7 : ∀ m, SumReach prefix7.toFinset m ↔ InIntervals m intervals7
```

- `next8` · line 153 · unverified · axioms unavailable

```lean
theorem next8 : OMA.S_oeis_a126326.next prefix7 = 92
```

- `terms8` · line 157 · unverified · axioms unavailable

```lean
theorem terms8 : terms 7 = prefix8
```

- `value8` · line 162 · unverified · axioms unavailable

```lean
theorem value8 : a 8 = 92
```

- `sums8` · line 167 · unverified · axioms unavailable

```lean
theorem sums8 : ∀ m, SumReach prefix8.toFinset m ↔ InIntervals m intervals8
```

- `next9` · line 176 · unverified · axioms unavailable

```lean
theorem next9 : OMA.S_oeis_a126326.next prefix8 = 118
```

- `terms9` · line 180 · unverified · axioms unavailable

```lean
theorem terms9 : terms 8 = prefix9
```

- `value9` · line 185 · unverified · axioms unavailable

```lean
theorem value9 : a 9 = 118
```

- `sums9` · line 190 · unverified · axioms unavailable

```lean
theorem sums9 : ∀ m, SumReach prefix9.toFinset m ↔ InIntervals m intervals9
```

- `next10` · line 199 · unverified · axioms unavailable

```lean
theorem next10 : OMA.S_oeis_a126326.next prefix9 = 280
```

- `terms10` · line 203 · unverified · axioms unavailable

```lean
theorem terms10 : terms 9 = prefix10
```

- `value10` · line 208 · unverified · axioms unavailable

```lean
theorem value10 : a 10 = 280
```

- `sums10` · line 213 · unverified · axioms unavailable

```lean
theorem sums10 : ∀ m, SumReach prefix10.toFinset m ↔ InIntervals m intervals10
```

- `next11` · line 222 · unverified · axioms unavailable

```lean
theorem next11 : OMA.S_oeis_a126326.next prefix10 = 516
```

760 more declarations are in [`Generated.lean`](lean/unverified/Generated.lean).

### [`GeneratingFunction.lean`](lean/unverified/GeneratingFunction.lean)

**unverified — fails.**

First error

> unknown namespace `PowerSeries`

- `numerator_expanded` · line 10 · unverified · axioms unavailable

```lean
theorem numerator_expanded : numerator =
  X + C (2 : ℚ) * X^2 + C (3 : ℚ) * X^3 + C (5 : ℚ) * X^4 - X^5 + C (5 : ℚ) * X^6 - C (9 : ℚ) * X^7 -
    C (2 : ℚ) * X^8 + C (6 : ℚ) * X^9 - C (10 : ℚ) * X^10 + C (166 : ℚ) * X^11 - C (114 : ℚ) * X^12 +
    C (184 : ℚ) * X^13 - C (472 : ℚ) * X^14 + C (26 : ℚ) * X^15 + C (210 : ℚ) * X^16
```

- `coefficient_product` · line 17 · unverified · axioms unavailable

```lean
theorem coefficient_product (n : ℕ) : coeff n (F*denominator) =
    (if n=0 then 0 else (a n : ℚ)) -
    2 * (if 2≤n then (if n-2=0 then 0 else (a (n-2):ℚ)) else 0) -
    4 * (if 4≤n then (if n-4=0 then 0 else (a (n-4):ℚ)) else 0) +
    2 * (if 6≤n then (if n-6=0 then 0 else (a (n-6):ℚ)) else 0)
```

- `numerator_high` · line 28 · unverified · axioms unavailable

```lean
theorem numerator_high (n : ℕ) (hn : 16<n) : coeff n numerator = 0
```

- `gf_of_recurrence` · line 49 · unverified · axioms unavailable

```lean
theorem gf_of_recurrence
    (hr : ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6)) :
    F*denominator = numerator
```

- `recurrence_of_gf` · line 82 · unverified · axioms unavailable

```lean
theorem recurrence_of_gf (hf : F*denominator=numerator) (n : ℕ) (hn : 16<n) :
    (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6)
```

- `gf_iff_recurrence` · line 97 · unverified · axioms unavailable

```lean
theorem gf_iff_recurrence : F*denominator=numerator ↔
    ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6)
```

### [`Helpers.lean`](lean/Helpers.lean)

**verified.**

- `A126326Certificate.in_insertInterval` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_insertInterval (a b n : ℕ) (xs : List (ℕ × ℕ)) :
  A126326Certificate.InIntervals n (A126326Certificate.insertInterval a b xs) ↔
    a ≤ n ∧ n ≤ b ∨ A126326Certificate.InIntervals n xs
```

- `A126326Certificate.in_unionIntervals` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_unionIntervals (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.unionIntervals xs ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_append` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_append (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (xs ++ ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_mergeSorted` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_mergeSorted (fuel : ℕ) (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.mergeSorted fuel xs ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_unionFast` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_unionFast (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.unionFast xs ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_shiftIntervals` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_shiftIntervals (x n : ℕ) (xs : List (ℕ × ℕ)) :
  A126326Certificate.InIntervals n (A126326Certificate.shiftIntervals x xs) ↔
    x ≤ n ∧ A126326Certificate.InIntervals (n - x) xs
```

- `A126326Certificate.sumReach_insert` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.sumReach_insert (S : Finset ℕ) (x n : ℕ) (hx : x ∉ S) :
  A126326Certificate.SumReach (insert x S) n ↔
    A126326Certificate.SumReach S n ∨ x ≤ n ∧ A126326Certificate.SumReach S (n - x)
```

- `A126326Certificate.interval_step` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.interval_step (S : Finset ℕ) (xs : List (ℕ × ℕ))
  (hS : ∀ (n : ℕ), A126326Certificate.SumReach S n ↔ A126326Certificate.InIntervals n xs) (x : ℕ) (hx : x ∉ S) (n : ℕ) :
  A126326Certificate.SumReach (insert x S) n ↔
    A126326Certificate.InIntervals n (A126326Certificate.unionFast xs (A126326Certificate.shiftIntervals x xs))
```

- `A126326Certificate.product_ne_of_divisors_bound` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.product_ne_of_divisors_bound (L : List ℕ) (n : ℕ) (hpos : ∀ x ∈ L, 0 < x)
  (hbound : ∏ x ∈ A126326Certificate.divisorsIn L n, x < n) (S : Finset ℕ) : S ⊆ L.toFinset → ∏ x ∈ S, x ≠ n
```

- `A126326Certificate.power_ne_of_divMaxPow` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.power_ne_of_divMaxPow (L : List ℕ) (n : ℕ) (hpos : ∀ x ∈ L, 0 < x)
  (hrem : ∀ x ∈ L, n.divMaxPow x ≠ 1) (x : ℕ) : x ∈ L → ∀ (k : ℕ), x ^ k ≠ n
```

- `A126326Certificate.cover_of_sumReach` · line 201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.cover_of_sumReach (L : List ℕ) (n : ℕ) (hn : 0 < n) (h : A126326Certificate.SumReach L.toFinset n) :
  OMA.S_oeis_a126326.Covered L n
```

- `A126326Certificate.cover_product` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.cover_product (L : List ℕ) (S : Finset ℕ) (n : ℕ) (hs : S ⊆ L.toFinset) (hne : S.Nonempty)
  (he : ∏ x ∈ S, x = n) : OMA.S_oeis_a126326.Covered L n
```

- `A126326Certificate.next_eq` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next_eq (L : List ℕ) (n : ℕ) (hn : 0 < n) (hnot : ¬OMA.S_oeis_a126326.Covered L n)
  (hbelow : ∀ (m : ℕ), 0 < m → m < n → OMA.S_oeis_a126326.Covered L m) : OMA.S_oeis_a126326.next L = n
```

- `A126326Certificate.next_eq_of_intervals` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next_eq_of_intervals (L : List ℕ) (xs : List (ℕ × ℕ)) (n : ℕ)
  (hS : ∀ (m : ℕ), A126326Certificate.SumReach L.toFinset m ↔ A126326Certificate.InIntervals m xs) (hn : 0 < n)
  (hmiss : ¬A126326Certificate.InIntervals n xs) (hprod : ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n)
  (hpow : ∀ x ∈ L, ∀ (k : ℕ), x ^ k ≠ n)
  (hbelow : ∀ (m : ℕ), 0 < m → m < n → ¬A126326Certificate.InIntervals m xs → OMA.S_oeis_a126326.Covered L m) :
  OMA.S_oeis_a126326.next L = n
```

- `A126326Certificate.in_singletonIntervals` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_singletonIntervals (G : List ℕ) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.singletonIntervals G) ↔ n ∈ G
```

- `A126326Certificate.mem_gap_of_fillsBelow` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.mem_gap_of_fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n m : ℕ)
  (h : A126326Certificate.fillsBelow xs G n) (hm : m < n) (hnot : ¬A126326Certificate.InIntervals m xs) : m ∈ G
```

- `A126326Certificate.simpleGap_covered` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.simpleGap_covered (L : List ℕ) (n : ℕ) (h : A126326Certificate.simpleGap L n) :
  OMA.S_oeis_a126326.Covered L n
```

- `A126326Certificate.product_ne_of_subsets` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.product_ne_of_subsets (L : List ℕ) (n : ℕ)
  (h : ∀ S ∈ (A126326Certificate.divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n) (S : Finset ℕ) :
  S ⊆ L.toFinset → ∏ x ∈ S, x ≠ n
```

- `A126326Certificate.stripCheck_pow` · line 310 · verified · axioms `propext`

```lean
A126326Certificate.stripCheck_pow (fuel b k : ℕ) (hb : 0 < b) : A126326Certificate.stripCheck fuel b (b ^ k) = false
```

- `A126326Certificate.power_ne_of_stripCheck` · line 323 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Certificate.power_ne_of_stripCheck (L : List ℕ) (n fuel : ℕ) (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x)
  (hcheck : ∀ x ∈ L, x = 1 ∨ A126326Certificate.stripCheck fuel x n = true) (x : ℕ) : x ∈ L → ∀ (k : ℕ), x ^ k ≠ n
```

- `A126326Certificate.next_cert` · line 334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next_cert (L : List ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
  (hS : ∀ (m : ℕ), A126326Certificate.SumReach L.toFinset m ↔ A126326Certificate.InIntervals m xs) (hn : 1 < n)
  (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬A126326Certificate.InIntervals n xs)
  (hprod : ∀ S ∈ (A126326Certificate.divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n)
  (hpow : ∀ x ∈ L, x = 1 ∨ A126326Certificate.stripCheck (n.log2 + 1) x n = true)
  (hgaps : ∀ g ∈ G, A126326Certificate.simpleGap L g) (hfill : A126326Certificate.fillsBelow xs G n) :
  OMA.S_oeis_a126326.next L = n
```

- `A126326Certificate.intervals_initial` · line 346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.intervals_initial (m : ℕ) :
  A126326Certificate.SumReach [1].toFinset m ↔ A126326Certificate.InIntervals m [(0, 1)]
```

- `A126326Certificate.listSet_eq` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.listSet_eq (L : List ℕ) (h : L.Nodup) : A126326Certificate.listSet L h = L.toFinset
```

- `A126326Certificate.simpleGap_mono` · line 362 · verified · axioms none

```lean
A126326Certificate.simpleGap_mono (L M : List ℕ) (hsub : ∀ x ∈ L, x ∈ M) (n : ℕ)
  (h : A126326Certificate.simpleGap L n) : A126326Certificate.simpleGap M n
```

- `A126326Certificate.next_cert_set` · line 369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.next_cert_set (L : List ℕ) (S : Finset ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
  (heq : S = L.toFinset) (hS : ∀ (m : ℕ), A126326Certificate.SumReach S m ↔ A126326Certificate.InIntervals m xs)
  (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬A126326Certificate.InIntervals n xs)
  (hprod : ∀ T ∈ {x ∈ S | x ∣ n}.powerset, ∏ x ∈ T, x ≠ n)
  (hpow : ∀ x ∈ L, x = 1 ∨ A126326Certificate.stripCheck (n.log2 + 1) x n = true)
  (hgaps : ∀ g ∈ G, A126326Certificate.simpleGap L g) (hfill : A126326Certificate.fillsBelow xs G n) :
  OMA.S_oeis_a126326.next L = n
```

### [`IntegerSumset.lean`](lean/unverified/IntegerSumset.lean)

**unverified — fails.**

First error

> Details omitted by the publication scan.

- `sumReach_insert` · line 5 · unverified · axioms unavailable

```lean
theorem sumReach_insert (S : Finset ℤ) (x z : ℤ) (hx : x∉S) :
    sumReach (insert x S) z ↔ sumReach S z ∨ sumReach S (z-x)
```

- `sumReach_reflect` · line 21 · unverified · axioms unavailable

```lean
theorem sumReach_reflect (S : Finset ℤ) (z : ℤ) :
    sumReach S z ↔ sumReach S ((∑ u ∈ S,u)-z)
```

- `sumReach_pair` · line 35 · unverified · axioms unavailable

```lean
theorem sumReach_pair {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    (S : Finset ℤ) (hbound : ∀ t∈S, t≤e)
    (hs : ∀ z, sumReach S z ↔ pattern (2*e+h) H z) (z : ℤ) :
    sumReach (insert (2*e+2*h-d) (insert (2*e+h-d) S)) z ↔
      pattern (2*(2*e+2*h-d)+2*e) (fun t => H t ∨ t=2*e) z
```

### [`IntegerSumsetTest.lean`](lean/IntegerSumsetTest.lean)

**verified.**

- `A126326Gaps.pattern_reflect` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Gaps.pattern_reflect (T : ℤ) (H : ℤ → Prop) (z : ℤ) : A126326Gaps.pattern T H (T - z) ↔ A126326Gaps.pattern T H z
```

- `A126326Gaps.advance_bound` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.advance_bound (T d : ℤ) (H : ℤ → Prop) (hd : 0 ≤ d) (hH : ∀ (z : ℤ), H z → 0 < z ∧ z < T - d) (z : ℤ)
  (hz : A126326Gaps.advance T d H z) : 0 < z ∧ z < T - d
```

- `A126326Gaps.lower_update` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.lower_update (T d : ℤ) (H : ℤ → Prop) (hd : 0 ≤ d) (hdT : d < T) (hH : ∀ (z : ℤ), H z → 0 < z ∧ z < T - d)
  (z : ℤ) (hz : z < T - d) :
  A126326Gaps.pattern T H z ∨ A126326Gaps.pattern T H (z - (T - d)) ↔
    A126326Gaps.pattern (T + (T - d)) (A126326Gaps.advance T d H) z
```

- `A126326Gaps.pattern_step` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.pattern_step (T d : ℤ) (H : ℤ → Prop) (hd : 0 ≤ d) (hdT : d < T) (hH : ∀ (z : ℤ), H z → 0 < z ∧ z < T - d)
  (hpairs : ∀ (z : ℤ), H z → ∀ (w : ℤ), H w → z + w ≠ d) (z : ℤ) :
  A126326Gaps.pattern T H z ∨ A126326Gaps.pattern T H (z - (T - d)) ↔
    A126326Gaps.pattern (T + (T - d)) (A126326Gaps.advance T d H) z
```

- `A126326Gaps.geometry_bound` · line 101 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Gaps.geometry_bound {e h d : ℤ} {H : ℤ → Prop} (hg : A126326Gaps.geometry e h d H) {z : ℤ} (hz : H z) :
  0 < z ∧ z ≤ h
```

- `A126326Gaps.geometry_no_pair` · line 106 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Gaps.geometry_no_pair {e h d : ℤ} {H : ℤ → Prop} (hg : A126326Gaps.geometry e h d H) (z : ℤ) (hz : H z) (w : ℤ)
  (hw : H w) : z + w ≠ d
```

- `A126326Gaps.geometry_advance` · line 112 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Gaps.geometry_advance {e h d : ℤ} {H : ℤ → Prop} (hg : A126326Gaps.geometry e h d H) :
  A126326Gaps.advance (2 * e + h) d H = fun z => H z ∨ z = 2 * e
```

- `A126326Gaps.pair_geometry` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Gaps.pair_geometry {e h d : ℤ} {H : ℤ → Prop} (hg : A126326Gaps.geometry e h d H) :
  A126326Gaps.geometry (2 * e + 2 * h - d) (2 * e) h fun z => H z ∨ z = 2 * e
```

- `A126326Gaps.pair_pattern` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.pair_pattern {e h d : ℤ} {H : ℤ → Prop} (hg : A126326Gaps.geometry e h d H) (z : ℤ) :
  (A126326Gaps.pattern (2 * e + h) H z ∨ A126326Gaps.pattern (2 * e + h) H (z - (2 * e + h - d))) ∨
      A126326Gaps.pattern (2 * e + h) H (z - (2 * e + 2 * h - d)) ∨
        A126326Gaps.pattern (2 * e + h) H (z - (2 * e + 2 * h - d) - (2 * e + h - d)) ↔
    A126326Gaps.pattern (2 * (2 * e + 2 * h - d) + 2 * e) (fun t => H t ∨ t = 2 * e) z
```

- `A126326Gaps.sumReach_insert` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.sumReach_insert (S : Finset ℤ) (x z : ℤ) (hx : x ∉ S) :
  A126326Gaps.sumReach (insert x S) z ↔ A126326Gaps.sumReach S z ∨ A126326Gaps.sumReach S (z - x)
```

- `A126326Gaps.sumReach_reflect` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.sumReach_reflect (S : Finset ℤ) (z : ℤ) : A126326Gaps.sumReach S z ↔ A126326Gaps.sumReach S (∑ u ∈ S, u - z)
```

- `A126326Gaps.sumReach_pair` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.sumReach_pair {e h d : ℤ} {H : ℤ → Prop} (hg : A126326Gaps.geometry e h d H) (S : Finset ℤ)
  (hbound : ∀ t ∈ S, t ≤ e) (hs : ∀ (z : ℤ), A126326Gaps.sumReach S z ↔ A126326Gaps.pattern (2 * e + h) H z) (z : ℤ) :
  A126326Gaps.sumReach (insert (2 * e + 2 * h - d) (insert (2 * e + h - d) S)) z ↔
    A126326Gaps.pattern (2 * (2 * e + 2 * h - d) + 2 * e) (fun t => H t ∨ t = 2 * e) z
```

### [`Intervals.lean`](lean/Intervals.lean)

**verified.**

- `A126326Certificate.in_insertInterval` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_insertInterval (a b n : ℕ) (xs : List (ℕ × ℕ)) :
  A126326Certificate.InIntervals n (A126326Certificate.insertInterval a b xs) ↔
    a ≤ n ∧ n ≤ b ∨ A126326Certificate.InIntervals n xs
```

- `A126326Certificate.in_unionIntervals` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_unionIntervals (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.unionIntervals xs ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_append` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_append (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (xs ++ ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_mergeSorted` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_mergeSorted (fuel : ℕ) (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.mergeSorted fuel xs ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_unionFast` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_unionFast (xs ys : List (ℕ × ℕ)) (n : ℕ) :
  A126326Certificate.InIntervals n (A126326Certificate.unionFast xs ys) ↔
    A126326Certificate.InIntervals n xs ∨ A126326Certificate.InIntervals n ys
```

- `A126326Certificate.in_shiftIntervals` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.in_shiftIntervals (x n : ℕ) (xs : List (ℕ × ℕ)) :
  A126326Certificate.InIntervals n (A126326Certificate.shiftIntervals x xs) ↔
    x ≤ n ∧ A126326Certificate.InIntervals (n - x) xs
```

- `A126326Certificate.sumReach_insert` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.sumReach_insert (S : Finset ℕ) (x n : ℕ) (hx : x ∉ S) :
  A126326Certificate.SumReach (insert x S) n ↔
    A126326Certificate.SumReach S n ∨ x ≤ n ∧ A126326Certificate.SumReach S (n - x)
```

- `A126326Certificate.interval_step` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Certificate.interval_step (S : Finset ℕ) (xs : List (ℕ × ℕ))
  (hS : ∀ (n : ℕ), A126326Certificate.SumReach S n ↔ A126326Certificate.InIntervals n xs) (x : ℕ) (hx : x ∉ S) (n : ℕ) :
  A126326Certificate.SumReach (insert x S) n ↔
    A126326Certificate.InIntervals n (A126326Certificate.unionFast xs (A126326Certificate.shiftIntervals x xs))
```

### [`PairedGap.lean`](lean/unverified/PairedGap.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LT ℤ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `geometry_bound` · line 9 · unverified · axioms unavailable

```lean
theorem geometry_bound {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    {z : ℤ} (hz : H z) : 0<z ∧ z≤h
```

- `geometry_no_pair` · line 14 · unverified · axioms unavailable

```lean
theorem geometry_no_pair {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    (z : ℤ) (hz : H z) (w : ℤ) (hw : H w) : z+w≠d
```

- `geometry_advance` · line 20 · unverified · axioms unavailable

```lean
theorem geometry_advance {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) :
    advance (2*e+h) d H = (fun z => H z ∨ z=2*e)
```

- `pair_geometry` · line 37 · unverified · axioms unavailable

```lean
theorem pair_geometry {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) :
    geometry (2*e+2*h-d) (2*e) h (fun z => H z ∨ z=2*e)
```

- `pair_pattern` · line 49 · unverified · axioms unavailable

```lean
theorem pair_pattern {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) (z : ℤ) :
    (pattern (2*e+h) H z ∨ pattern (2*e+h) H (z-(2*e+h-d))) ∨
      (pattern (2*e+h) H (z-(2*e+2*h-d)) ∨
        pattern (2*e+h) H (z-(2*e+2*h-d)-(2*e+h-d))) ↔
    pattern (2*(2*e+2*h-d)+2*e) (fun t => H t ∨ t=2*e) z
```

### [`PairedGapTest.lean`](lean/PairedGapTest.lean)

**verified.**

- `A126326Gaps.pattern_reflect` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Gaps.pattern_reflect (T : ℤ) (H : ℤ → Prop) (z : ℤ) : A126326Gaps.pattern T H (T - z) ↔ A126326Gaps.pattern T H z
```

- `A126326Gaps.advance_bound` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.advance_bound (T d : ℤ) (H : ℤ → Prop) (hd : 0 ≤ d) (hH : ∀ (z : ℤ), H z → 0 < z ∧ z < T - d) (z : ℤ)
  (hz : A126326Gaps.advance T d H z) : 0 < z ∧ z < T - d
```

- `A126326Gaps.lower_update` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.lower_update (T d : ℤ) (H : ℤ → Prop) (hd : 0 ≤ d) (hdT : d < T) (hH : ∀ (z : ℤ), H z → 0 < z ∧ z < T - d)
  (z : ℤ) (hz : z < T - d) :
  A126326Gaps.pattern T H z ∨ A126326Gaps.pattern T H (z - (T - d)) ↔
    A126326Gaps.pattern (T + (T - d)) (A126326Gaps.advance T d H) z
```

- `A126326Gaps.pattern_step` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.pattern_step (T d : ℤ) (H : ℤ → Prop) (hd : 0 ≤ d) (hdT : d < T) (hH : ∀ (z : ℤ), H z → 0 < z ∧ z < T - d)
  (hpairs : ∀ (z : ℤ), H z → ∀ (w : ℤ), H w → z + w ≠ d) (z : ℤ) :
  A126326Gaps.pattern T H z ∨ A126326Gaps.pattern T H (z - (T - d)) ↔
    A126326Gaps.pattern (T + (T - d)) (A126326Gaps.advance T d H) z
```

- `A126326Gaps.geometry_bound` · line 101 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Gaps.geometry_bound {e h d : ℤ} {H : ℤ → Prop} (hg : A126326Gaps.geometry e h d H) {z : ℤ} (hz : H z) :
  0 < z ∧ z ≤ h
```

- `A126326Gaps.geometry_no_pair` · line 106 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Gaps.geometry_no_pair {e h d : ℤ} {H : ℤ → Prop} (hg : A126326Gaps.geometry e h d H) (z : ℤ) (hz : H z) (w : ℤ)
  (hw : H w) : z + w ≠ d
```

- `A126326Gaps.geometry_advance` · line 112 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Gaps.geometry_advance {e h d : ℤ} {H : ℤ → Prop} (hg : A126326Gaps.geometry e h d H) :
  A126326Gaps.advance (2 * e + h) d H = fun z => H z ∨ z = 2 * e
```

- `A126326Gaps.pair_geometry` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Gaps.pair_geometry {e h d : ℤ} {H : ℤ → Prop} (hg : A126326Gaps.geometry e h d H) :
  A126326Gaps.geometry (2 * e + 2 * h - d) (2 * e) h fun z => H z ∨ z = 2 * e
```

- `A126326Gaps.pair_pattern` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Gaps.pair_pattern {e h d : ℤ} {H : ℤ → Prop} (hg : A126326Gaps.geometry e h d H) (z : ℤ) :
  (A126326Gaps.pattern (2 * e + h) H z ∨ A126326Gaps.pattern (2 * e + h) H (z - (2 * e + h - d))) ∨
      A126326Gaps.pattern (2 * e + h) H (z - (2 * e + 2 * h - d)) ∨
        A126326Gaps.pattern (2 * e + h) H (z - (2 * e + 2 * h - d) - (2 * e + h - d)) ↔
    A126326Gaps.pattern (2 * (2 * e + 2 * h - d) + 2 * e) (fun t => H t ∨ t = 2 * e) z
```

### [`Power11CertOnly.lean`](lean/unverified/Power11CertOnly.lean)

**unverified (not standalone, imports `salvage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'salvage'

- `nonpower11_0` · line 11 · unverified · axioms unavailable

```lean
theorem nonpower11_0 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_0 k)
```

- `nonpower11_1` · line 23 · unverified · axioms unavailable

```lean
theorem nonpower11_1 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_1 k)
```

- `nonpower11_2` · line 32 · unverified · axioms unavailable

```lean
theorem nonpower11_2 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_2 k)
```

- `nonpower11_3` · line 41 · unverified · axioms unavailable

```lean
theorem nonpower11_3 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_3 k)
```

- `nonpower11_4` · line 53 · unverified · axioms unavailable

```lean
theorem nonpower11_4 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_4 k)
```

- `nonpower11_5` · line 62 · unverified · axioms unavailable

```lean
theorem nonpower11_5 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_5 k)
```

- `nonpower11_6` · line 74 · unverified · axioms unavailable

```lean
theorem nonpower11_6 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_6 k)
```

- `nonpower11_7` · line 83 · unverified · axioms unavailable

```lean
theorem nonpower11_7 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_7 k)
```

- `nonpower11_8` · line 95 · unverified · axioms unavailable

```lean
theorem nonpower11_8 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_8 k)
```

- `nonpower11_9` · line 107 · unverified · axioms unavailable

```lean
theorem nonpower11_9 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_9 k)
```

- `nonpower11_10` · line 119 · unverified · axioms unavailable

```lean
theorem nonpower11_10 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_10 k)
```

- `nonpower11_11` · line 131 · unverified · axioms unavailable

```lean
theorem nonpower11_11 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_11 k)
```

- `nonpower11_12` · line 143 · unverified · axioms unavailable

```lean
theorem nonpower11_12 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_12 k)
```

- `nonpower11_13` · line 152 · unverified · axioms unavailable

```lean
theorem nonpower11_13 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_13 k)
```

- `nonpower11_14` · line 164 · unverified · axioms unavailable

```lean
theorem nonpower11_14 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_14 k)
```

- `nonpower11_15` · line 173 · unverified · axioms unavailable

```lean
theorem nonpower11_15 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_15 k)
```

- `nonpower11_16` · line 185 · unverified · axioms unavailable

```lean
theorem nonpower11_16 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_16 k)
```

- `nonpower11_17` · line 197 · unverified · axioms unavailable

```lean
theorem nonpower11_17 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_17 k)
```

- `nonpower11_18` · line 206 · unverified · axioms unavailable

```lean
theorem nonpower11_18 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_18 k)
```

- `nonpower11_19` · line 215 · unverified · axioms unavailable

```lean
theorem nonpower11_19 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_19 k)
```

- `nonpower11_20` · line 224 · unverified · axioms unavailable

```lean
theorem nonpower11_20 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_20 k)
```

- `nonpower11_21` · line 236 · unverified · axioms unavailable

```lean
theorem nonpower11_21 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_21 k)
```

- `nonpower11_22` · line 248 · unverified · axioms unavailable

```lean
theorem nonpower11_22 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_22 k)
```

- `nonpower11_23` · line 260 · unverified · axioms unavailable

```lean
theorem nonpower11_23 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_23 k)
```

- `nonpower11_24` · line 269 · unverified · axioms unavailable

```lean
theorem nonpower11_24 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_24 k)
```

- `nonpower11_25` · line 278 · unverified · axioms unavailable

```lean
theorem nonpower11_25 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_25 k)
```

- `nonpower11_26` · line 287 · unverified · axioms unavailable

```lean
theorem nonpower11_26 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_26 k)
```

- `nonpower11_27` · line 299 · unverified · axioms unavailable

```lean
theorem nonpower11_27 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_27 k)
```

- `nonpower11_28` · line 311 · unverified · axioms unavailable

```lean
theorem nonpower11_28 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_28 k)
```

- `nonpower11_29` · line 320 · unverified · axioms unavailable

```lean
theorem nonpower11_29 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_29 k)
```

- `nonpower11_30` · line 332 · unverified · axioms unavailable

```lean
theorem nonpower11_30 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_30 k)
```

- `nonpower11_31` · line 341 · unverified · axioms unavailable

```lean
theorem nonpower11_31 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_31 k)
```

- `nonpower11_32` · line 350 · unverified · axioms unavailable

```lean
theorem nonpower11_32 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_32 k)
```

- `nonpower11_33` · line 359 · unverified · axioms unavailable

```lean
theorem nonpower11_33 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_33 k)
```

- `nonpower11_34` · line 368 · unverified · axioms unavailable

```lean
theorem nonpower11_34 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_34 k)
```

- `nonpower11_35` · line 377 · unverified · axioms unavailable

```lean
theorem nonpower11_35 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_35 k)
```

- `nonpower11_36` · line 389 · unverified · axioms unavailable

```lean
theorem nonpower11_36 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_36 k)
```

- `nonpower11_37` · line 401 · unverified · axioms unavailable

```lean
theorem nonpower11_37 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_37 k)
```

- `nonpower11_38` · line 410 · unverified · axioms unavailable

```lean
theorem nonpower11_38 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_38 k)
```

- `nonpower11_39` · line 419 · unverified · axioms unavailable

```lean
theorem nonpower11_39 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_39 k)
```

26 more declarations are in [`Power11CertOnly.lean`](lean/unverified/Power11CertOnly.lean).

### [`Power11Certificate.lean`](lean/unverified/Power11Certificate.lean)

**unverified — fails.**

First error

> unknown namespace `A126326Squares`

- `nonpower11_0` · line 10 · unverified · axioms unavailable

```lean
theorem nonpower11_0 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_0 k)
```

- `nonpower11_1` · line 22 · unverified · axioms unavailable

```lean
theorem nonpower11_1 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_1 k)
```

- `nonpower11_2` · line 31 · unverified · axioms unavailable

```lean
theorem nonpower11_2 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_2 k)
```

- `nonpower11_3` · line 40 · unverified · axioms unavailable

```lean
theorem nonpower11_3 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_3 k)
```

- `nonpower11_4` · line 52 · unverified · axioms unavailable

```lean
theorem nonpower11_4 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_4 k)
```

- `nonpower11_5` · line 61 · unverified · axioms unavailable

```lean
theorem nonpower11_5 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_5 k)
```

- `nonpower11_6` · line 73 · unverified · axioms unavailable

```lean
theorem nonpower11_6 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_6 k)
```

- `nonpower11_7` · line 82 · unverified · axioms unavailable

```lean
theorem nonpower11_7 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_7 k)
```

- `nonpower11_8` · line 94 · unverified · axioms unavailable

```lean
theorem nonpower11_8 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_8 k)
```

- `nonpower11_9` · line 106 · unverified · axioms unavailable

```lean
theorem nonpower11_9 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_9 k)
```

- `nonpower11_10` · line 118 · unverified · axioms unavailable

```lean
theorem nonpower11_10 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_10 k)
```

- `nonpower11_11` · line 130 · unverified · axioms unavailable

```lean
theorem nonpower11_11 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_11 k)
```

- `nonpower11_12` · line 142 · unverified · axioms unavailable

```lean
theorem nonpower11_12 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_12 k)
```

- `nonpower11_13` · line 151 · unverified · axioms unavailable

```lean
theorem nonpower11_13 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_13 k)
```

- `nonpower11_14` · line 163 · unverified · axioms unavailable

```lean
theorem nonpower11_14 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_14 k)
```

- `nonpower11_15` · line 172 · unverified · axioms unavailable

```lean
theorem nonpower11_15 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_15 k)
```

- `nonpower11_16` · line 184 · unverified · axioms unavailable

```lean
theorem nonpower11_16 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_16 k)
```

- `nonpower11_17` · line 196 · unverified · axioms unavailable

```lean
theorem nonpower11_17 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_17 k)
```

- `nonpower11_18` · line 205 · unverified · axioms unavailable

```lean
theorem nonpower11_18 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_18 k)
```

- `nonpower11_19` · line 214 · unverified · axioms unavailable

```lean
theorem nonpower11_19 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_19 k)
```

- `nonpower11_20` · line 223 · unverified · axioms unavailable

```lean
theorem nonpower11_20 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_20 k)
```

- `nonpower11_21` · line 235 · unverified · axioms unavailable

```lean
theorem nonpower11_21 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_21 k)
```

- `nonpower11_22` · line 247 · unverified · axioms unavailable

```lean
theorem nonpower11_22 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_22 k)
```

- `nonpower11_23` · line 259 · unverified · axioms unavailable

```lean
theorem nonpower11_23 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_23 k)
```

- `nonpower11_24` · line 268 · unverified · axioms unavailable

```lean
theorem nonpower11_24 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_24 k)
```

- `nonpower11_25` · line 277 · unverified · axioms unavailable

```lean
theorem nonpower11_25 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_25 k)
```

- `nonpower11_26` · line 286 · unverified · axioms unavailable

```lean
theorem nonpower11_26 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_26 k)
```

- `nonpower11_27` · line 298 · unverified · axioms unavailable

```lean
theorem nonpower11_27 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_27 k)
```

- `nonpower11_28` · line 310 · unverified · axioms unavailable

```lean
theorem nonpower11_28 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_28 k)
```

- `nonpower11_29` · line 319 · unverified · axioms unavailable

```lean
theorem nonpower11_29 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_29 k)
```

- `nonpower11_30` · line 331 · unverified · axioms unavailable

```lean
theorem nonpower11_30 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_30 k)
```

- `nonpower11_31` · line 340 · unverified · axioms unavailable

```lean
theorem nonpower11_31 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_31 k)
```

- `nonpower11_32` · line 349 · unverified · axioms unavailable

```lean
theorem nonpower11_32 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_32 k)
```

- `nonpower11_33` · line 358 · unverified · axioms unavailable

```lean
theorem nonpower11_33 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_33 k)
```

- `nonpower11_34` · line 367 · unverified · axioms unavailable

```lean
theorem nonpower11_34 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_34 k)
```

- `nonpower11_35` · line 376 · unverified · axioms unavailable

```lean
theorem nonpower11_35 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_35 k)
```

- `nonpower11_36` · line 388 · unverified · axioms unavailable

```lean
theorem nonpower11_36 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_36 k)
```

- `nonpower11_37` · line 400 · unverified · axioms unavailable

```lean
theorem nonpower11_37 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_37 k)
```

- `nonpower11_38` · line 409 · unverified · axioms unavailable

```lean
theorem nonpower11_38 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_38 k)
```

- `nonpower11_39` · line 418 · unverified · axioms unavailable

```lean
theorem nonpower11_39 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_39 k)
```

26 more declarations are in [`Power11Certificate.lean`](lean/unverified/Power11Certificate.lean).

### [`Power11ConnectionTest.lean`](lean/unverified/Power11ConnectionTest.lean)

**unverified (not standalone, imports `Power11CertOnly.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Power11CertOnly'

- `d_eleven` · line 9 · unverified · axioms unavailable

```lean
theorem d_eleven (v : State ℤ) : dStep^[11] v = block11 v
```

- `base_thirtythree` · line 16 · unverified · axioms unavailable

```lean
theorem base_thirtythree (v : State ℤ) : baseStep^[33] v = scale 2048 (block11 v)
```

- `block11_scale` · line 20 · unverified · axioms unavailable

```lean
theorem block11_scale (a : ℤ) (v : State ℤ) : block11 (scale a v) = scale a (block11 v)
```

- `observe11` · line 26 · unverified · axioms unavailable

```lean
theorem observe11 : Function.Semiconj (observe block11) block11 (step coeff11)
```

- `tail_blocks11` · line 33 · unverified · axioms unavailable

```lean
theorem tail_blocks11 (r k : ℕ) :
    tail (r+66*k) = 2048^k*value coeff11 (observe block11 (tailSeed r)) k
```

- `tailSeed_add_two` · line 45 · unverified · axioms unavailable

```lean
theorem tailSeed_add_two (r : ℕ) : tailSeed (r+2) = baseStep (tailSeed r)
```

- `tailSeed_value11_0` · line 50 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_0 : tailSeed 0 = (752, 1968, 6594)
```

- `tailSeed_value11_1` · line 53 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_1 : tailSeed 1 = (1618, 5090, 15620)
```

- `tailSeed_value11_2` · line 56 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_2 : tailSeed 2 = (1968, 6594, 19556)
```

- `tailSeed_value11_3` · line 62 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_3 : tailSeed 3 = (5090, 15620, 48364)
```

- `tailSeed_value11_4` · line 68 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_4 : tailSeed 4 = (6594, 19556, 61552)
```

- `tailSeed_value11_5` · line 74 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_5 : tailSeed 5 = (15620, 48364, 149028)
```

- `tailSeed_value11_6` · line 80 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_6 : tailSeed 6 = (19556, 61552, 188140)
```

- `tailSeed_value11_7` · line 86 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_7 : tailSeed 7 = (48364, 149028, 460272)
```

- `tailSeed_value11_8` · line 92 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_8 : tailSeed 8 = (61552, 188140, 583376)
```

- `tailSeed_value11_9` · line 98 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_9 : tailSeed 9 = (149028, 460272, 1419928)
```

- `tailSeed_value11_10` · line 104 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_10 : tailSeed 10 = (188140, 583376, 1796208)
```

- `tailSeed_value11_11` · line 110 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_11 : tailSeed 11 = (460272, 1419928, 4382888)
```

- `tailSeed_value11_12` · line 116 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_12 : tailSeed 12 = (583376, 1796208, 5549640)
```

- `tailSeed_value11_13` · line 122 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_13 : tailSeed 13 = (1419928, 4382888, 13524944)
```

- `tailSeed_value11_14` · line 128 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_14 : tailSeed 14 = (1796208, 5549640, 17117360)
```

- `tailSeed_value11_15` · line 134 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_15 : tailSeed 15 = (4382888, 13524944, 41741584)
```

- `tailSeed_value11_16` · line 140 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_16 : tailSeed 16 = (5549640, 17117360, 52840864)
```

- `tailSeed_value11_17` · line 146 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_17 : tailSeed 17 = (13524944, 41741584, 128817168)
```

- `tailSeed_value11_18` · line 152 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_18 : tailSeed 18 = (17117360, 52840864, 163051888)
```

- `tailSeed_value11_19` · line 158 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_19 : tailSeed 19 = (41741584, 128817168, 397550784)
```

- `tailSeed_value11_20` · line 164 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_20 : tailSeed 20 = (52840864, 163051888, 503232512)
```

- `tailSeed_value11_21` · line 170 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_21 : tailSeed 21 = (128817168, 397550784, 1226887072)
```

- `tailSeed_value11_22` · line 176 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_22 : tailSeed 22 = (163051888, 503232512, 1552990848)
```

- `tailSeed_value11_23` · line 182 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_23 : tailSeed 23 = (397550784, 1226887072, 3786342944)
```

- `tailSeed_value11_24` · line 188 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_24 : tailSeed 24 = (503232512, 1552990848, 4792807968)
```

- `tailSeed_value11_25` · line 194 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_25 : tailSeed 25 = (1226887072, 3786342944, 11685132608)
```

- `tailSeed_value11_26` · line 200 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_26 : tailSeed 26 = (1552990848, 4792807968, 14791114304)
```

- `tailSeed_value11_27` · line 206 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_27 : tailSeed 27 = (3786342944, 11685132608, 36061862848)
```

- `tailSeed_value11_28` · line 212 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_28 : tailSeed 28 = (4792807968, 14791114304, 45647478784)
```

- `tailSeed_value11_29` · line 218 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_29 : tailSeed 29 = (11685132608, 36061862848, 111291570240)
```

- `tailSeed_value11_30` · line 224 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_30 : tailSeed 30 = (14791114304, 45647478784, 140873798848)
```

- `tailSeed_value11_31` · line 230 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_31 : tailSeed 31 = (36061862848, 111291570240, 343460326656)
```

- `tailSeed_value11_32` · line 236 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_32 : tailSeed 32 = (45647478784, 140873798848, 434755284224)
```

- `tailSeed_value11_33` · line 242 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_33 : tailSeed 33 = (111291570240, 343460326656, 1059963208576)
```

35 more declarations are in [`Power11ConnectionTest.lean`](lean/unverified/Power11ConnectionTest.lean).

### [`Power11Generic.lean`](lean/unverified/Power11Generic.lean)

**unverified — fails.**

First error

> unknown namespace `A126326Squares`

- `base_three` · line 11 · unverified · axioms unavailable

```lean
theorem base_three (v : State ℤ) : baseStep^[3] v = scale 2 (dStep v)
```

- `d_scale` · line 17 · unverified · axioms unavailable

```lean
theorem d_scale (a : ℤ) (v : State ℤ) : dStep (scale a v) = scale a (dStep v)
```

- `blocks` · line 23 · unverified · axioms unavailable

```lean
theorem blocks (f g : State ℤ → State ℤ) (s : ℕ) (c : ℤ)
    (hbase : ∀ v, f^[s] v = scale c (g v))
    (hscale : ∀ a v, g (scale a v) = scale a (g v)) (k : ℕ) (v : State ℤ) :
    f^[s*k] v = scale (c^k) (g^[k] v)
```

- `d_five` · line 33 · unverified · axioms unavailable

```lean
theorem d_five (v : State ℤ) : dStep^[5] v = block5 v
```

- `first_blocks` · line 41 · unverified · axioms unavailable

```lean
theorem first_blocks (b : State ℤ → State ℤ) (c : State ℤ) (s : ℕ) (a : ℤ)
    (hbase : ∀ v, baseStep^[s] v = scale a (b v))
    (hscale : ∀ a v, b (scale a v) = scale a (b v))
    (hobs : Function.Semiconj (observe b) b (step c)) (k : ℕ) (v : State ℤ) :
    (baseStep^[s*k] v).1 = a^k*value c (observe b v) k
```

- `pow_comm` · line 51 · unverified · axioms unavailable

```lean
theorem pow_comm (q k : ℕ) : ((2:ℤ)^q)^k = ((2:ℤ)^k)^q
```

### [`Power11Test.lean`](lean/unverified/Power11Test.lean)

**unverified — fails.**

First error

> Function expected at
>   tailSeed
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   (r + 2)
> 
> Hint: The identifier `tailSeed` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

- `cast_step` · line 12 · unverified · axioms unavailable

```lean
theorem cast_step (p : ℕ) : Function.Semiconj (castState p) step step
```

- `squareResidue_of_square` · line 25 · unverified · axioms unavailable

```lean
theorem squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
    squareResidue p z
```

- `square_constraint` · line 30 · unverified · axioms unavailable

```lean
theorem square_constraint (p t : ℕ) [NeZero p] (v : State ℤ)
    (hperiod : step^[t] (castState p v) = castState p v)
    (k : ℕ) (hs : IsSquare (value v k)) :
    squareResidue p ((step^[k % t] (castState p v)).1)
```

- `mem_lifts` · line 49 · unverified · axioms unavailable

```lean
theorem mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor)
    (A : List ℕ) (hA : k % old ∈ A) : k % (old*factor) ∈ lifts old factor A
```

- `sieve_step` · line 61 · unverified · axioms unavailable

```lean
theorem sieve_step (p t old factor : ℕ) [NeZero p] (v : State ℤ)
    (A B : List ℕ) (ht : t ∣ old*factor) (ho : 0 < old) (hf : 0 < factor)
    (hperiod : step^[t] (castState p v) = castState p v)
    (hcheck : ∀ j ∈ lifts old factor A,
      squareResidue p ((step^[j % t] (castState p v)).1) → j ∈ B)
    (k : ℕ) (hs : IsSquare (value v k)) (hA : k % old ∈ A) : k % (old*factor) ∈ B
```

- `cast_step` · line 79 · unverified · axioms unavailable

```lean
theorem cast_step (p : ℕ) (c : State ℤ) :
    Function.Semiconj (castState p) (step c) (step (castState p c))
```

- `power_constraint` · line 95 · unverified · axioms unavailable

```lean
theorem power_constraint (q p t : ℕ) [NeZero p] (c v : State ℤ)
    (hperiod : (step (castState p c))^[t] (castState p v) = castState p v)
    (k : ℕ) (hs : IsPower q (value c v k)) :
    powerResidue q p (((step (castState p c))^[k%t] (castState p v)).1)
```

- `sieve_step` · line 109 · unverified · axioms unavailable

```lean
theorem sieve_step (q p t old factor : ℕ) [NeZero p] (c v : State ℤ)
    (A B : List ℕ) (ht : t ∣ old*factor) (ho : 0 < old) (hf : 0 < factor)
    (hperiod : (step (castState p c))^[t] (castState p v) = castState p v)
    (hcheck : ∀ j ∈ lifts old factor A,
      powerResidue q p (((step (castState p c))^[j%t] (castState p v)).1) → j ∈ B)
    (k : ℕ) (hs : IsPower q (value c v k)) (hA : k % old ∈ A) : k % (old*factor) ∈ B
```

- `nonpower_scaled` · line 120 · unverified · axioms unavailable

```lean
theorem nonpower_scaled (q : ℕ) (hq : q ≠ 0) (b z : ℤ) (hb : b ≠ 0)
    (hz : ¬ IsPower q z) : ¬ IsPower q (b^q*z)
```

- `base_six` · line 139 · unverified · axioms unavailable

```lean
theorem base_six (v : State ℤ) : baseStep^[6] v = scale 4 (blockStep v)
```

- `block_scale` · line 145 · unverified · axioms unavailable

```lean
theorem block_scale (a : ℤ) (v : State ℤ) : blockStep (scale a v) = scale a (blockStep v)
```

- `scale_scale` · line 152 · unverified · axioms unavailable

```lean
theorem scale_scale (a b : ℤ) (v : State ℤ) : scale a (scale b v) = scale (a*b) v
```

- `base_blocks` · line 156 · unverified · axioms unavailable

```lean
theorem base_blocks (k : ℕ) (v : State ℤ) :
    baseStep^[6*k] v = scale (4^k) (blockStep^[k] v)
```

- `observe_step` · line 166 · unverified · axioms unavailable

```lean
theorem observe_step : Function.Semiconj observe blockStep step
```

- `first_blocks` · line 173 · unverified · axioms unavailable

```lean
theorem first_blocks (k : ℕ) (v : State ℤ) :
    (baseStep^[6*k] v).1 = 4^k * value (observe v) k
```

- `nonsquare_scaled` · line 180 · unverified · axioms unavailable

```lean
theorem nonsquare_scaled (k : ℕ) (z : ℤ) (hz : ¬ IsSquare z) : ¬ IsSquare (4^k*z)
```

- `tail_blocks` · line 199 · unverified · axioms unavailable

```lean
theorem tail_blocks (r k : ℕ) : tail (r+12*k) = 4^k * value (observe (tailSeed r)) k
```

- `tail_shift` · line 210 · unverified · axioms unavailable

```lean
theorem tail_shift (n j : ℕ) : tail (n+2*j) =
    (baseStep^[j] (baseStep^[n/2]
      (if n%2=0 then (752,1968,6594) else (1618,5090,15620)))).1
```

- `tail_recurrence` · line 217 · unverified · axioms unavailable

```lean
theorem tail_recurrence (n : ℕ) :
    tail (n+6) = 2*tail (n+4)+4*tail (n+2)-2*tail n
```

- `base_three` · line 237 · unverified · axioms unavailable

```lean
theorem base_three (v : State ℤ) : baseStep^[3] v = scale 2 (dStep v)
```

- `d_scale` · line 243 · unverified · axioms unavailable

```lean
theorem d_scale (a : ℤ) (v : State ℤ) : dStep (scale a v) = scale a (dStep v)
```

- `blocks` · line 249 · unverified · axioms unavailable

```lean
theorem blocks (f g : State ℤ → State ℤ) (s : ℕ) (c : ℤ)
    (hbase : ∀ v, f^[s] v = scale c (g v))
    (hscale : ∀ a v, g (scale a v) = scale a (g v)) (k : ℕ) (v : State ℤ) :
    f^[s*k] v = scale (c^k) (g^[k] v)
```

- `d_five` · line 259 · unverified · axioms unavailable

```lean
theorem d_five (v : State ℤ) : dStep^[5] v = block5 v
```

- `first_blocks` · line 267 · unverified · axioms unavailable

```lean
theorem first_blocks (b : State ℤ → State ℤ) (c : State ℤ) (s : ℕ) (a : ℤ)
    (hbase : ∀ v, baseStep^[s] v = scale a (b v))
    (hscale : ∀ a v, b (scale a v) = scale a (b v))
    (hobs : Function.Semiconj (observe b) b (step c)) (k : ℕ) (v : State ℤ) :
    (baseStep^[s*k] v).1 = a^k*value c (observe b v) k
```

- `pow_comm` · line 277 · unverified · axioms unavailable

```lean
theorem pow_comm (q k : ℕ) : ((2:ℤ)^q)^k = ((2:ℤ)^k)^q
```

- `nonpower11_0` · line 289 · unverified · axioms unavailable

```lean
theorem nonpower11_0 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_0 k)
```

- `nonpower11_1` · line 301 · unverified · axioms unavailable

```lean
theorem nonpower11_1 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_1 k)
```

- `nonpower11_2` · line 310 · unverified · axioms unavailable

```lean
theorem nonpower11_2 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_2 k)
```

- `nonpower11_3` · line 319 · unverified · axioms unavailable

```lean
theorem nonpower11_3 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_3 k)
```

- `nonpower11_4` · line 331 · unverified · axioms unavailable

```lean
theorem nonpower11_4 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_4 k)
```

- `nonpower11_5` · line 340 · unverified · axioms unavailable

```lean
theorem nonpower11_5 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_5 k)
```

- `nonpower11_6` · line 352 · unverified · axioms unavailable

```lean
theorem nonpower11_6 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_6 k)
```

- `nonpower11_7` · line 361 · unverified · axioms unavailable

```lean
theorem nonpower11_7 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_7 k)
```

- `nonpower11_8` · line 373 · unverified · axioms unavailable

```lean
theorem nonpower11_8 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_8 k)
```

- `nonpower11_9` · line 385 · unverified · axioms unavailable

```lean
theorem nonpower11_9 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_9 k)
```

- `nonpower11_10` · line 397 · unverified · axioms unavailable

```lean
theorem nonpower11_10 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_10 k)
```

- `nonpower11_11` · line 409 · unverified · axioms unavailable

```lean
theorem nonpower11_11 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_11 k)
```

- `nonpower11_12` · line 421 · unverified · axioms unavailable

```lean
theorem nonpower11_12 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_12 k)
```

- `nonpower11_13` · line 430 · unverified · axioms unavailable

```lean
theorem nonpower11_13 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_13 k)
```

- `nonpower11_14` · line 442 · unverified · axioms unavailable

```lean
theorem nonpower11_14 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_14 k)
```

126 more declarations are in [`Power11Test.lean`](lean/unverified/Power11Test.lean).

### [`PowerCertificate.lean`](lean/PowerCertificate.lean)

**verified.**

- `A126326Squares.cast_step` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.cast_step (p : ℕ) :
  Function.Semiconj (A126326Squares.castState p) A126326Squares.step A126326Squares.step
```

- `A126326Squares.squareResidue_of_square` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
  A126326Squares.squareResidue p z
```

- `A126326Squares.square_constraint` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.square_constraint (p t : ℕ) [NeZero p] (v : A126326Squares.State ℤ)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v) (k : ℕ)
  (hs : IsSquare (A126326Squares.value v k)) :
  A126326Squares.squareResidue p (A126326Squares.step^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Squares.mem_lifts` · line 49 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor) (A : List ℕ) (hA : k % old ∈ A) :
  k % (old * factor) ∈ A126326Squares.lifts old factor A
```

- `A126326Squares.sieve_step` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.sieve_step (p t old factor : ℕ) [NeZero p] (v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Squares.squareResidue p (A126326Squares.step^[j % t] (A126326Squares.castState p v)).1 → j ∈ B)
  (k : ℕ) (hs : IsSquare (A126326Squares.value v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Powers.cast_step` · line 79 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Powers.cast_step (p : ℕ) (c : A126326Squares.State ℤ) :
  Function.Semiconj (A126326Squares.castState p) (A126326Powers.step c)
    (A126326Powers.step (A126326Squares.castState p c))
```

- `A126326Powers.power_constraint` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.power_constraint (q p t : ℕ) [NeZero p] (c v : A126326Squares.State ℤ)
  (hperiod :
    (A126326Powers.step (A126326Squares.castState p c))^[t] (A126326Squares.castState p v) =
      A126326Squares.castState p v)
  (k : ℕ) (hs : A126326Powers.IsPower q (A126326Powers.value c v k)) :
  A126326Powers.powerResidue q p
    ((A126326Powers.step (A126326Squares.castState p c))^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Powers.sieve_step` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.sieve_step (q p t old factor : ℕ) [NeZero p] (c v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod :
    (A126326Powers.step (A126326Squares.castState p c))^[t] (A126326Squares.castState p v) =
      A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Powers.powerResidue q p
          ((A126326Powers.step (A126326Squares.castState p c))^[j % t] (A126326Squares.castState p v)).1 →
        j ∈ B)
  (k : ℕ) (hs : A126326Powers.IsPower q (A126326Powers.value c v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Powers.nonpower_scaled` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower_scaled (q : ℕ) (hq : q ≠ 0) (b z : ℤ) (hb : b ≠ 0) (hz : ¬A126326Powers.IsPower q z) :
  ¬A126326Powers.IsPower q (b ^ q * z)
```

- `A126326Powers.nonpower3_0` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_0 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_0 k)
```

- `A126326Powers.nonpower3_1` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_1 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_1 k)
```

- `A126326Powers.nonpower3_2` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_2 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_2 k)
```

- `A126326Powers.nonpower3_3` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_3 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_3 k)
```

- `A126326Powers.nonpower3_4` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_4 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_4 k)
```

- `A126326Powers.nonpower3_5` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_5 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_5 k)
```

- `A126326Powers.nonpower3_6` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_6 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_6 k)
```

- `A126326Powers.nonpower3_7` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_7 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_7 k)
```

- `A126326Powers.nonpower3_8` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_8 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_8 k)
```

- `A126326Powers.nonpower3_9` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_9 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_9 k)
```

- `A126326Powers.nonpower3_10` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_10 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_10 k)
```

- `A126326Powers.nonpower3_11` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_11 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_11 k)
```

- `A126326Powers.nonpower3_12` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_12 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_12 k)
```

- `A126326Powers.nonpower3_13` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_13 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_13 k)
```

- `A126326Powers.nonpower3_14` · line 368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_14 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_14 k)
```

- `A126326Powers.nonpower3_15` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_15 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_15 k)
```

- `A126326Powers.nonpower3_16` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_16 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_16 k)
```

- `A126326Powers.nonpower3_17` · line 422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_17 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_17 k)
```

- `A126326Powers.nonpower5_0` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_0 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_0 k)
```

- `A126326Powers.nonpower5_1` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_1 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_1 k)
```

- `A126326Powers.nonpower5_2` · line 460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_2 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_2 k)
```

- `A126326Powers.nonpower5_3` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_3 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_3 k)
```

- `A126326Powers.nonpower5_4` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_4 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_4 k)
```

- `A126326Powers.nonpower5_5` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_5 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_5 k)
```

- `A126326Powers.nonpower5_6` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_6 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_6 k)
```

- `A126326Powers.nonpower5_7` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_7 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_7 k)
```

- `A126326Powers.nonpower5_8` · line 538 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_8 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_8 k)
```

- `A126326Powers.nonpower5_9` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_9 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_9 k)
```

- `A126326Powers.nonpower5_10` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_10 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_10 k)
```

- `A126326Powers.nonpower5_11` · line 574 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_11 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_11 k)
```

- `A126326Powers.nonpower5_12` · line 589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_12 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_12 k)
```

59 more declarations are in [`PowerCertificate.lean`](lean/PowerCertificate.lean).

### [`PowerConnection.lean`](lean/unverified/PowerConnection.lean)

**unverified — fails.**

First error

> unknown namespace `A126326Squares`

- `base_three` · line 14 · unverified · axioms unavailable

```lean
theorem base_three (v : State ℤ) : baseStep^[3] v = scale 2 (dStep v)
```

- `d_scale` · line 20 · unverified · axioms unavailable

```lean
theorem d_scale (a : ℤ) (v : State ℤ) : dStep (scale a v) = scale a (dStep v)
```

- `blocks` · line 26 · unverified · axioms unavailable

```lean
theorem blocks (f g : State ℤ → State ℤ) (s : ℕ) (c : ℤ)
    (hbase : ∀ v, f^[s] v = scale c (g v))
    (hscale : ∀ a v, g (scale a v) = scale a (g v)) (k : ℕ) (v : State ℤ) :
    f^[s*k] v = scale (c^k) (g^[k] v)
```

- `d_three` · line 36 · unverified · axioms unavailable

```lean
theorem d_three (v : State ℤ) : dStep^[3] v = block3 v
```

- `d_five` · line 42 · unverified · axioms unavailable

```lean
theorem d_five (v : State ℤ) : dStep^[5] v = block5 v
```

- `base_nine` · line 48 · unverified · axioms unavailable

```lean
theorem base_nine (v : State ℤ) : baseStep^[9] v = scale 8 (block3 v)
```

- `base_fifteen` · line 52 · unverified · axioms unavailable

```lean
theorem base_fifteen (v : State ℤ) : baseStep^[15] v = scale 32 (block5 v)
```

- `block3_scale` · line 56 · unverified · axioms unavailable

```lean
theorem block3_scale (a : ℤ) (v : State ℤ) : block3 (scale a v) = scale a (block3 v)
```

- `block5_scale` · line 62 · unverified · axioms unavailable

```lean
theorem block5_scale (a : ℤ) (v : State ℤ) : block5 (scale a v) = scale a (block5 v)
```

- `observe3` · line 70 · unverified · axioms unavailable

```lean
theorem observe3 : Function.Semiconj (observe block3) block3 (step coeff3)
```

- `observe5` · line 77 · unverified · axioms unavailable

```lean
theorem observe5 : Function.Semiconj (observe block5) block5 (step coeff5)
```

- `first_blocks` · line 84 · unverified · axioms unavailable

```lean
theorem first_blocks (b : State ℤ → State ℤ) (c : State ℤ) (s : ℕ) (a : ℤ)
    (hbase : ∀ v, baseStep^[s] v = scale a (b v))
    (hscale : ∀ a v, b (scale a v) = scale a (b v))
    (hobs : Function.Semiconj (observe b) b (step c)) (k : ℕ) (v : State ℤ) :
    (baseStep^[s*k] v).1 = a^k*value c (observe b v) k
```

- `tail_blocks3` · line 94 · unverified · axioms unavailable

```lean
theorem tail_blocks3 (r k : ℕ) :
    tail (r+18*k) = 8^k*value coeff3 (observe block3 (tailSeed r)) k
```

- `tail_blocks5` · line 101 · unverified · axioms unavailable

```lean
theorem tail_blocks5 (r k : ℕ) :
    tail (r+30*k) = 32^k*value coeff5 (observe block5 (tailSeed r)) k
```

### [`PowerConnection11.lean`](lean/unverified/PowerConnection11.lean)

**unverified — fails.**

First error

> unknown namespace `A126326Squares`

- `d_eleven` · line 8 · unverified · axioms unavailable

```lean
theorem d_eleven (v : State ℤ) : dStep^[11] v = block11 v
```

- `base_thirtythree` · line 15 · unverified · axioms unavailable

```lean
theorem base_thirtythree (v : State ℤ) : baseStep^[33] v = scale 2048 (block11 v)
```

- `block11_scale` · line 19 · unverified · axioms unavailable

```lean
theorem block11_scale (a : ℤ) (v : State ℤ) : block11 (scale a v) = scale a (block11 v)
```

- `observe11` · line 25 · unverified · axioms unavailable

```lean
theorem observe11 : Function.Semiconj (observe block11) block11 (step coeff11)
```

- `tail_blocks11` · line 32 · unverified · axioms unavailable

```lean
theorem tail_blocks11 (r k : ℕ) :
    tail (r+66*k) = 2048^k*value coeff11 (observe block11 (tailSeed r)) k
```

- `tailSeed_add_two` · line 44 · unverified · axioms unavailable

```lean
theorem tailSeed_add_two (r : ℕ) : tailSeed (r+2) = baseStep (tailSeed r)
```

- `tailSeed_value11_0` · line 49 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_0 : tailSeed 0 = (752, 1968, 6594)
```

- `tailSeed_value11_1` · line 52 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_1 : tailSeed 1 = (1618, 5090, 15620)
```

- `tailSeed_value11_2` · line 55 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_2 : tailSeed 2 = (1968, 6594, 19556)
```

- `tailSeed_value11_3` · line 61 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_3 : tailSeed 3 = (5090, 15620, 48364)
```

- `tailSeed_value11_4` · line 67 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_4 : tailSeed 4 = (6594, 19556, 61552)
```

- `tailSeed_value11_5` · line 73 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_5 : tailSeed 5 = (15620, 48364, 149028)
```

- `tailSeed_value11_6` · line 79 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_6 : tailSeed 6 = (19556, 61552, 188140)
```

- `tailSeed_value11_7` · line 85 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_7 : tailSeed 7 = (48364, 149028, 460272)
```

- `tailSeed_value11_8` · line 91 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_8 : tailSeed 8 = (61552, 188140, 583376)
```

- `tailSeed_value11_9` · line 97 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_9 : tailSeed 9 = (149028, 460272, 1419928)
```

- `tailSeed_value11_10` · line 103 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_10 : tailSeed 10 = (188140, 583376, 1796208)
```

- `tailSeed_value11_11` · line 109 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_11 : tailSeed 11 = (460272, 1419928, 4382888)
```

- `tailSeed_value11_12` · line 115 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_12 : tailSeed 12 = (583376, 1796208, 5549640)
```

- `tailSeed_value11_13` · line 121 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_13 : tailSeed 13 = (1419928, 4382888, 13524944)
```

- `tailSeed_value11_14` · line 127 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_14 : tailSeed 14 = (1796208, 5549640, 17117360)
```

- `tailSeed_value11_15` · line 133 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_15 : tailSeed 15 = (4382888, 13524944, 41741584)
```

- `tailSeed_value11_16` · line 139 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_16 : tailSeed 16 = (5549640, 17117360, 52840864)
```

- `tailSeed_value11_17` · line 145 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_17 : tailSeed 17 = (13524944, 41741584, 128817168)
```

- `tailSeed_value11_18` · line 151 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_18 : tailSeed 18 = (17117360, 52840864, 163051888)
```

- `tailSeed_value11_19` · line 157 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_19 : tailSeed 19 = (41741584, 128817168, 397550784)
```

- `tailSeed_value11_20` · line 163 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_20 : tailSeed 20 = (52840864, 163051888, 503232512)
```

- `tailSeed_value11_21` · line 169 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_21 : tailSeed 21 = (128817168, 397550784, 1226887072)
```

- `tailSeed_value11_22` · line 175 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_22 : tailSeed 22 = (163051888, 503232512, 1552990848)
```

- `tailSeed_value11_23` · line 181 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_23 : tailSeed 23 = (397550784, 1226887072, 3786342944)
```

- `tailSeed_value11_24` · line 187 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_24 : tailSeed 24 = (503232512, 1552990848, 4792807968)
```

- `tailSeed_value11_25` · line 193 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_25 : tailSeed 25 = (1226887072, 3786342944, 11685132608)
```

- `tailSeed_value11_26` · line 199 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_26 : tailSeed 26 = (1552990848, 4792807968, 14791114304)
```

- `tailSeed_value11_27` · line 205 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_27 : tailSeed 27 = (3786342944, 11685132608, 36061862848)
```

- `tailSeed_value11_28` · line 211 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_28 : tailSeed 28 = (4792807968, 14791114304, 45647478784)
```

- `tailSeed_value11_29` · line 217 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_29 : tailSeed 29 = (11685132608, 36061862848, 111291570240)
```

- `tailSeed_value11_30` · line 223 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_30 : tailSeed 30 = (14791114304, 45647478784, 140873798848)
```

- `tailSeed_value11_31` · line 229 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_31 : tailSeed 31 = (36061862848, 111291570240, 343460326656)
```

- `tailSeed_value11_32` · line 235 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_32 : tailSeed 32 = (45647478784, 140873798848, 434755284224)
```

- `tailSeed_value11_33` · line 241 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_33 : tailSeed 33 = (111291570240, 343460326656, 1059963208576)
```

35 more declarations are in [`PowerConnection11.lean`](lean/unverified/PowerConnection11.lean).

### [`PowerConnection7.lean`](lean/unverified/PowerConnection7.lean)

**unverified — fails.**

First error

> unknown namespace `A126326Squares`

- `d_seven` · line 6 · unverified · axioms unavailable

```lean
theorem d_seven (v : State ℤ) : dStep^[7] v = block7 v
```

- `base_twentyone` · line 12 · unverified · axioms unavailable

```lean
theorem base_twentyone (v : State ℤ) : baseStep^[21] v = scale 128 (block7 v)
```

- `block7_scale` · line 16 · unverified · axioms unavailable

```lean
theorem block7_scale (a : ℤ) (v : State ℤ) : block7 (scale a v) = scale a (block7 v)
```

- `observe7` · line 22 · unverified · axioms unavailable

```lean
theorem observe7 : Function.Semiconj (observe block7) block7 (step coeff7)
```

- `tail_blocks7` · line 29 · unverified · axioms unavailable

```lean
theorem tail_blocks7 (r k : ℕ) :
    tail (r+42*k) = 128^k*value coeff7 (observe block7 (tailSeed r)) k
```

### [`PowerConnectionTest.lean`](lean/unverified/PowerConnectionTest.lean)

**unverified — fails.**

First error

> omega could not prove the goal:
> a possible counterexample may satisfy the constraints
>   d ≥ 0
>   b ≥ 0
>   a ≥ 0
>   a + b - d ≥ 1
> where
>  a := ↑s
>  b := ↑s * ↑k
>  d := ↑s * ↑(k + 1)

- `cast_step` · line 12 · unverified · axioms unavailable

```lean
theorem cast_step (p : ℕ) : Function.Semiconj (castState p) step step
```

- `squareResidue_of_square` · line 25 · unverified · axioms unavailable

```lean
theorem squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
    squareResidue p z
```

- `square_constraint` · line 30 · unverified · axioms unavailable

```lean
theorem square_constraint (p t : ℕ) [NeZero p] (v : State ℤ)
    (hperiod : step^[t] (castState p v) = castState p v)
    (k : ℕ) (hs : IsSquare (value v k)) :
    squareResidue p ((step^[k % t] (castState p v)).1)
```

- `mem_lifts` · line 49 · unverified · axioms unavailable

```lean
theorem mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor)
    (A : List ℕ) (hA : k % old ∈ A) : k % (old*factor) ∈ lifts old factor A
```

- `sieve_step` · line 61 · unverified · axioms unavailable

```lean
theorem sieve_step (p t old factor : ℕ) [NeZero p] (v : State ℤ)
    (A B : List ℕ) (ht : t ∣ old*factor) (ho : 0 < old) (hf : 0 < factor)
    (hperiod : step^[t] (castState p v) = castState p v)
    (hcheck : ∀ j ∈ lifts old factor A,
      squareResidue p ((step^[j % t] (castState p v)).1) → j ∈ B)
    (k : ℕ) (hs : IsSquare (value v k)) (hA : k % old ∈ A) : k % (old*factor) ∈ B
```

- `cast_step` · line 79 · unverified · axioms unavailable

```lean
theorem cast_step (p : ℕ) (c : State ℤ) :
    Function.Semiconj (castState p) (step c) (step (castState p c))
```

- `power_constraint` · line 95 · unverified · axioms unavailable

```lean
theorem power_constraint (q p t : ℕ) [NeZero p] (c v : State ℤ)
    (hperiod : (step (castState p c))^[t] (castState p v) = castState p v)
    (k : ℕ) (hs : IsPower q (value c v k)) :
    powerResidue q p (((step (castState p c))^[k%t] (castState p v)).1)
```

- `sieve_step` · line 109 · unverified · axioms unavailable

```lean
theorem sieve_step (q p t old factor : ℕ) [NeZero p] (c v : State ℤ)
    (A B : List ℕ) (ht : t ∣ old*factor) (ho : 0 < old) (hf : 0 < factor)
    (hperiod : (step (castState p c))^[t] (castState p v) = castState p v)
    (hcheck : ∀ j ∈ lifts old factor A,
      powerResidue q p (((step (castState p c))^[j%t] (castState p v)).1) → j ∈ B)
    (k : ℕ) (hs : IsPower q (value c v k)) (hA : k % old ∈ A) : k % (old*factor) ∈ B
```

- `nonpower_scaled` · line 120 · unverified · axioms unavailable

```lean
theorem nonpower_scaled (q : ℕ) (hq : q ≠ 0) (b z : ℤ) (hb : b ≠ 0)
    (hz : ¬ IsPower q z) : ¬ IsPower q (b^q*z)
```

- `nonpower3_0` · line 140 · unverified · axioms unavailable

```lean
theorem nonpower3_0 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_0 k)
```

- `nonpower3_1` · line 155 · unverified · axioms unavailable

```lean
theorem nonpower3_1 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_1 k)
```

- `nonpower3_2` · line 164 · unverified · axioms unavailable

```lean
theorem nonpower3_2 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_2 k)
```

- `nonpower3_3` · line 200 · unverified · axioms unavailable

```lean
theorem nonpower3_3 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_3 k)
```

- `nonpower3_4` · line 209 · unverified · axioms unavailable

```lean
theorem nonpower3_4 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_4 k)
```

- `nonpower3_5` · line 218 · unverified · axioms unavailable

```lean
theorem nonpower3_5 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_5 k)
```

- `nonpower3_6` · line 227 · unverified · axioms unavailable

```lean
theorem nonpower3_6 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_6 k)
```

- `nonpower3_7` · line 239 · unverified · axioms unavailable

```lean
theorem nonpower3_7 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_7 k)
```

- `nonpower3_8` · line 248 · unverified · axioms unavailable

```lean
theorem nonpower3_8 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_8 k)
```

- `nonpower3_9` · line 287 · unverified · axioms unavailable

```lean
theorem nonpower3_9 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_9 k)
```

- `nonpower3_10` · line 296 · unverified · axioms unavailable

```lean
theorem nonpower3_10 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_10 k)
```

- `nonpower3_11` · line 305 · unverified · axioms unavailable

```lean
theorem nonpower3_11 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_11 k)
```

- `nonpower3_12` · line 314 · unverified · axioms unavailable

```lean
theorem nonpower3_12 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_12 k)
```

- `nonpower3_13` · line 359 · unverified · axioms unavailable

```lean
theorem nonpower3_13 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_13 k)
```

- `nonpower3_14` · line 368 · unverified · axioms unavailable

```lean
theorem nonpower3_14 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_14 k)
```

- `nonpower3_15` · line 401 · unverified · axioms unavailable

```lean
theorem nonpower3_15 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_15 k)
```

- `nonpower3_16` · line 413 · unverified · axioms unavailable

```lean
theorem nonpower3_16 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_16 k)
```

- `nonpower3_17` · line 422 · unverified · axioms unavailable

```lean
theorem nonpower3_17 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_17 k)
```

- `nonpower5_0` · line 433 · unverified · axioms unavailable

```lean
theorem nonpower5_0 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_0 k)
```

- `nonpower5_1` · line 448 · unverified · axioms unavailable

```lean
theorem nonpower5_1 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_1 k)
```

- `nonpower5_2` · line 460 · unverified · axioms unavailable

```lean
theorem nonpower5_2 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_2 k)
```

- `nonpower5_3` · line 475 · unverified · axioms unavailable

```lean
theorem nonpower5_3 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_3 k)
```

- `nonpower5_4` · line 490 · unverified · axioms unavailable

```lean
theorem nonpower5_4 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_4 k)
```

- `nonpower5_5` · line 499 · unverified · axioms unavailable

```lean
theorem nonpower5_5 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_5 k)
```

- `nonpower5_6` · line 511 · unverified · axioms unavailable

```lean
theorem nonpower5_6 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_6 k)
```

- `nonpower5_7` · line 523 · unverified · axioms unavailable

```lean
theorem nonpower5_7 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_7 k)
```

- `nonpower5_8` · line 538 · unverified · axioms unavailable

```lean
theorem nonpower5_8 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_8 k)
```

- `nonpower5_9` · line 550 · unverified · axioms unavailable

```lean
theorem nonpower5_9 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_9 k)
```

- `nonpower5_10` · line 562 · unverified · axioms unavailable

```lean
theorem nonpower5_10 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_10 k)
```

- `nonpower5_11` · line 574 · unverified · axioms unavailable

```lean
theorem nonpower5_11 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_11 k)
```

- `nonpower5_12` · line 589 · unverified · axioms unavailable

```lean
theorem nonpower5_12 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_12 k)
```

41 more declarations are in [`PowerConnectionTest.lean`](lean/unverified/PowerConnectionTest.lean).

### [`PowerFinal.lean`](lean/PowerFinal.lean)

**verified.**

- `A126326Squares.cast_step` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.cast_step (p : ℕ) :
  Function.Semiconj (A126326Squares.castState p) A126326Squares.step A126326Squares.step
```

- `A126326Squares.squareResidue_of_square` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
  A126326Squares.squareResidue p z
```

- `A126326Squares.square_constraint` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.square_constraint (p t : ℕ) [NeZero p] (v : A126326Squares.State ℤ)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v) (k : ℕ)
  (hs : IsSquare (A126326Squares.value v k)) :
  A126326Squares.squareResidue p (A126326Squares.step^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Squares.mem_lifts` · line 49 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor) (A : List ℕ) (hA : k % old ∈ A) :
  k % (old * factor) ∈ A126326Squares.lifts old factor A
```

- `A126326Squares.sieve_step` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.sieve_step (p t old factor : ℕ) [NeZero p] (v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Squares.squareResidue p (A126326Squares.step^[j % t] (A126326Squares.castState p v)).1 → j ∈ B)
  (k : ℕ) (hs : IsSquare (A126326Squares.value v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Powers.cast_step` · line 79 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Powers.cast_step (p : ℕ) (c : A126326Squares.State ℤ) :
  Function.Semiconj (A126326Squares.castState p) (A126326Powers.step c)
    (A126326Powers.step (A126326Squares.castState p c))
```

- `A126326Powers.power_constraint` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.power_constraint (q p t : ℕ) [NeZero p] (c v : A126326Squares.State ℤ)
  (hperiod :
    (A126326Powers.step (A126326Squares.castState p c))^[t] (A126326Squares.castState p v) =
      A126326Squares.castState p v)
  (k : ℕ) (hs : A126326Powers.IsPower q (A126326Powers.value c v k)) :
  A126326Powers.powerResidue q p
    ((A126326Powers.step (A126326Squares.castState p c))^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Powers.sieve_step` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.sieve_step (q p t old factor : ℕ) [NeZero p] (c v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod :
    (A126326Powers.step (A126326Squares.castState p c))^[t] (A126326Squares.castState p v) =
      A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Powers.powerResidue q p
          ((A126326Powers.step (A126326Squares.castState p c))^[j % t] (A126326Squares.castState p v)).1 →
        j ∈ B)
  (k : ℕ) (hs : A126326Powers.IsPower q (A126326Powers.value c v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Powers.nonpower_scaled` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower_scaled (q : ℕ) (hq : q ≠ 0) (b z : ℤ) (hb : b ≠ 0) (hz : ¬A126326Powers.IsPower q z) :
  ¬A126326Powers.IsPower q (b ^ q * z)
```

- `A126326Powers.nonpower3_0` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_0 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_0 k)
```

- `A126326Powers.nonpower3_1` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_1 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_1 k)
```

- `A126326Powers.nonpower3_2` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_2 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_2 k)
```

- `A126326Powers.nonpower3_3` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_3 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_3 k)
```

- `A126326Powers.nonpower3_4` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_4 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_4 k)
```

- `A126326Powers.nonpower3_5` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_5 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_5 k)
```

- `A126326Powers.nonpower3_6` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_6 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_6 k)
```

- `A126326Powers.nonpower3_7` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_7 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_7 k)
```

- `A126326Powers.nonpower3_8` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_8 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_8 k)
```

- `A126326Powers.nonpower3_9` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_9 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_9 k)
```

- `A126326Powers.nonpower3_10` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_10 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_10 k)
```

- `A126326Powers.nonpower3_11` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_11 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_11 k)
```

- `A126326Powers.nonpower3_12` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_12 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_12 k)
```

- `A126326Powers.nonpower3_13` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_13 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_13 k)
```

- `A126326Powers.nonpower3_14` · line 368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_14 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_14 k)
```

- `A126326Powers.nonpower3_15` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_15 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_15 k)
```

- `A126326Powers.nonpower3_16` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_16 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_16 k)
```

- `A126326Powers.nonpower3_17` · line 422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_17 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_17 k)
```

- `A126326Powers.nonpower5_0` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_0 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_0 k)
```

- `A126326Powers.nonpower5_1` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_1 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_1 k)
```

- `A126326Powers.nonpower5_2` · line 460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_2 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_2 k)
```

- `A126326Powers.nonpower5_3` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_3 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_3 k)
```

- `A126326Powers.nonpower5_4` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_4 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_4 k)
```

- `A126326Powers.nonpower5_5` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_5 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_5 k)
```

- `A126326Powers.nonpower5_6` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_6 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_6 k)
```

- `A126326Powers.nonpower5_7` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_7 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_7 k)
```

- `A126326Powers.nonpower5_8` · line 538 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_8 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_8 k)
```

- `A126326Powers.nonpower5_9` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_9 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_9 k)
```

- `A126326Powers.nonpower5_10` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_10 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_10 k)
```

- `A126326Powers.nonpower5_11` · line 574 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_11 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_11 k)
```

- `A126326Powers.nonpower5_12` · line 589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_12 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_12 k)
```

98 more declarations are in [`PowerFinal.lean`](lean/PowerFinal.lean).

### [`PowerFinal35.lean`](lean/PowerFinal35.lean)

**verified.**

- `A126326Squares.cast_step` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.cast_step (p : ℕ) :
  Function.Semiconj (A126326Squares.castState p) A126326Squares.step A126326Squares.step
```

- `A126326Squares.squareResidue_of_square` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
  A126326Squares.squareResidue p z
```

- `A126326Squares.square_constraint` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.square_constraint (p t : ℕ) [NeZero p] (v : A126326Squares.State ℤ)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v) (k : ℕ)
  (hs : IsSquare (A126326Squares.value v k)) :
  A126326Squares.squareResidue p (A126326Squares.step^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Squares.mem_lifts` · line 49 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor) (A : List ℕ) (hA : k % old ∈ A) :
  k % (old * factor) ∈ A126326Squares.lifts old factor A
```

- `A126326Squares.sieve_step` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.sieve_step (p t old factor : ℕ) [NeZero p] (v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Squares.squareResidue p (A126326Squares.step^[j % t] (A126326Squares.castState p v)).1 → j ∈ B)
  (k : ℕ) (hs : IsSquare (A126326Squares.value v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Powers.cast_step` · line 79 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Powers.cast_step (p : ℕ) (c : A126326Squares.State ℤ) :
  Function.Semiconj (A126326Squares.castState p) (A126326Powers.step c)
    (A126326Powers.step (A126326Squares.castState p c))
```

- `A126326Powers.power_constraint` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.power_constraint (q p t : ℕ) [NeZero p] (c v : A126326Squares.State ℤ)
  (hperiod :
    (A126326Powers.step (A126326Squares.castState p c))^[t] (A126326Squares.castState p v) =
      A126326Squares.castState p v)
  (k : ℕ) (hs : A126326Powers.IsPower q (A126326Powers.value c v k)) :
  A126326Powers.powerResidue q p
    ((A126326Powers.step (A126326Squares.castState p c))^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Powers.sieve_step` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.sieve_step (q p t old factor : ℕ) [NeZero p] (c v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod :
    (A126326Powers.step (A126326Squares.castState p c))^[t] (A126326Squares.castState p v) =
      A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Powers.powerResidue q p
          ((A126326Powers.step (A126326Squares.castState p c))^[j % t] (A126326Squares.castState p v)).1 →
        j ∈ B)
  (k : ℕ) (hs : A126326Powers.IsPower q (A126326Powers.value c v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Powers.nonpower_scaled` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower_scaled (q : ℕ) (hq : q ≠ 0) (b z : ℤ) (hb : b ≠ 0) (hz : ¬A126326Powers.IsPower q z) :
  ¬A126326Powers.IsPower q (b ^ q * z)
```

- `A126326Powers.nonpower3_0` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_0 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_0 k)
```

- `A126326Powers.nonpower3_1` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_1 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_1 k)
```

- `A126326Powers.nonpower3_2` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_2 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_2 k)
```

- `A126326Powers.nonpower3_3` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_3 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_3 k)
```

- `A126326Powers.nonpower3_4` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_4 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_4 k)
```

- `A126326Powers.nonpower3_5` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_5 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_5 k)
```

- `A126326Powers.nonpower3_6` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_6 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_6 k)
```

- `A126326Powers.nonpower3_7` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_7 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_7 k)
```

- `A126326Powers.nonpower3_8` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_8 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_8 k)
```

- `A126326Powers.nonpower3_9` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_9 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_9 k)
```

- `A126326Powers.nonpower3_10` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_10 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_10 k)
```

- `A126326Powers.nonpower3_11` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_11 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_11 k)
```

- `A126326Powers.nonpower3_12` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_12 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_12 k)
```

- `A126326Powers.nonpower3_13` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_13 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_13 k)
```

- `A126326Powers.nonpower3_14` · line 368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_14 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_14 k)
```

- `A126326Powers.nonpower3_15` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_15 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_15 k)
```

- `A126326Powers.nonpower3_16` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_16 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_16 k)
```

- `A126326Powers.nonpower3_17` · line 422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower3_17 (k : ℕ) :
  ¬A126326Powers.IsPower 3 (A126326Powers.value A126326Powers.coeff3 A126326Powers.seed3_17 k)
```

- `A126326Powers.nonpower5_0` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_0 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_0 k)
```

- `A126326Powers.nonpower5_1` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_1 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_1 k)
```

- `A126326Powers.nonpower5_2` · line 460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_2 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_2 k)
```

- `A126326Powers.nonpower5_3` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_3 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_3 k)
```

- `A126326Powers.nonpower5_4` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_4 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_4 k)
```

- `A126326Powers.nonpower5_5` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_5 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_5 k)
```

- `A126326Powers.nonpower5_6` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_6 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_6 k)
```

- `A126326Powers.nonpower5_7` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_7 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_7 k)
```

- `A126326Powers.nonpower5_8` · line 538 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_8 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_8 k)
```

- `A126326Powers.nonpower5_9` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_9 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_9 k)
```

- `A126326Powers.nonpower5_10` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_10 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_10 k)
```

- `A126326Powers.nonpower5_11` · line 574 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_11 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_11 k)
```

- `A126326Powers.nonpower5_12` · line 589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower5_12 (k : ℕ) :
  ¬A126326Powers.IsPower 5 (A126326Powers.value A126326Powers.coeff5 A126326Powers.seed5_12 k)
```

48 more declarations are in [`PowerFinal35.lean`](lean/PowerFinal35.lean).

### [`PowerSummary.lean`](lean/unverified/PowerSummary.lean)

**unverified — fails.**

First error

> Unknown identifier `A126326Squares.tail`

- `power_exponent_coprime2310` · line 3 · unverified · axioms unavailable

```lean
theorem power_exponent_coprime2310 (n k : ℕ) (x : ℤ)
    (h : A126326Squares.tail n = x^k) : k.Coprime 2310
```

### [`PowerSummaryTest.lean`](lean/unverified/PowerSummaryTest.lean)

**unverified (not standalone, imports `Power11CertOnly.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Power11CertOnly'

- `d_eleven` · line 9 · unverified · axioms unavailable

```lean
theorem d_eleven (v : State ℤ) : dStep^[11] v = block11 v
```

- `base_thirtythree` · line 16 · unverified · axioms unavailable

```lean
theorem base_thirtythree (v : State ℤ) : baseStep^[33] v = scale 2048 (block11 v)
```

- `block11_scale` · line 20 · unverified · axioms unavailable

```lean
theorem block11_scale (a : ℤ) (v : State ℤ) : block11 (scale a v) = scale a (block11 v)
```

- `observe11` · line 26 · unverified · axioms unavailable

```lean
theorem observe11 : Function.Semiconj (observe block11) block11 (step coeff11)
```

- `tail_blocks11` · line 33 · unverified · axioms unavailable

```lean
theorem tail_blocks11 (r k : ℕ) :
    tail (r+66*k) = 2048^k*value coeff11 (observe block11 (tailSeed r)) k
```

- `tailSeed_add_two` · line 45 · unverified · axioms unavailable

```lean
theorem tailSeed_add_two (r : ℕ) : tailSeed (r+2) = baseStep (tailSeed r)
```

- `tailSeed_value11_0` · line 50 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_0 : tailSeed 0 = (752, 1968, 6594)
```

- `tailSeed_value11_1` · line 53 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_1 : tailSeed 1 = (1618, 5090, 15620)
```

- `tailSeed_value11_2` · line 56 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_2 : tailSeed 2 = (1968, 6594, 19556)
```

- `tailSeed_value11_3` · line 62 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_3 : tailSeed 3 = (5090, 15620, 48364)
```

- `tailSeed_value11_4` · line 68 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_4 : tailSeed 4 = (6594, 19556, 61552)
```

- `tailSeed_value11_5` · line 74 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_5 : tailSeed 5 = (15620, 48364, 149028)
```

- `tailSeed_value11_6` · line 80 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_6 : tailSeed 6 = (19556, 61552, 188140)
```

- `tailSeed_value11_7` · line 86 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_7 : tailSeed 7 = (48364, 149028, 460272)
```

- `tailSeed_value11_8` · line 92 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_8 : tailSeed 8 = (61552, 188140, 583376)
```

- `tailSeed_value11_9` · line 98 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_9 : tailSeed 9 = (149028, 460272, 1419928)
```

- `tailSeed_value11_10` · line 104 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_10 : tailSeed 10 = (188140, 583376, 1796208)
```

- `tailSeed_value11_11` · line 110 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_11 : tailSeed 11 = (460272, 1419928, 4382888)
```

- `tailSeed_value11_12` · line 116 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_12 : tailSeed 12 = (583376, 1796208, 5549640)
```

- `tailSeed_value11_13` · line 122 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_13 : tailSeed 13 = (1419928, 4382888, 13524944)
```

- `tailSeed_value11_14` · line 128 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_14 : tailSeed 14 = (1796208, 5549640, 17117360)
```

- `tailSeed_value11_15` · line 134 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_15 : tailSeed 15 = (4382888, 13524944, 41741584)
```

- `tailSeed_value11_16` · line 140 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_16 : tailSeed 16 = (5549640, 17117360, 52840864)
```

- `tailSeed_value11_17` · line 146 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_17 : tailSeed 17 = (13524944, 41741584, 128817168)
```

- `tailSeed_value11_18` · line 152 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_18 : tailSeed 18 = (17117360, 52840864, 163051888)
```

- `tailSeed_value11_19` · line 158 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_19 : tailSeed 19 = (41741584, 128817168, 397550784)
```

- `tailSeed_value11_20` · line 164 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_20 : tailSeed 20 = (52840864, 163051888, 503232512)
```

- `tailSeed_value11_21` · line 170 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_21 : tailSeed 21 = (128817168, 397550784, 1226887072)
```

- `tailSeed_value11_22` · line 176 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_22 : tailSeed 22 = (163051888, 503232512, 1552990848)
```

- `tailSeed_value11_23` · line 182 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_23 : tailSeed 23 = (397550784, 1226887072, 3786342944)
```

- `tailSeed_value11_24` · line 188 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_24 : tailSeed 24 = (503232512, 1552990848, 4792807968)
```

- `tailSeed_value11_25` · line 194 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_25 : tailSeed 25 = (1226887072, 3786342944, 11685132608)
```

- `tailSeed_value11_26` · line 200 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_26 : tailSeed 26 = (1552990848, 4792807968, 14791114304)
```

- `tailSeed_value11_27` · line 206 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_27 : tailSeed 27 = (3786342944, 11685132608, 36061862848)
```

- `tailSeed_value11_28` · line 212 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_28 : tailSeed 28 = (4792807968, 14791114304, 45647478784)
```

- `tailSeed_value11_29` · line 218 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_29 : tailSeed 29 = (11685132608, 36061862848, 111291570240)
```

- `tailSeed_value11_30` · line 224 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_30 : tailSeed 30 = (14791114304, 45647478784, 140873798848)
```

- `tailSeed_value11_31` · line 230 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_31 : tailSeed 31 = (36061862848, 111291570240, 343460326656)
```

- `tailSeed_value11_32` · line 236 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_32 : tailSeed 32 = (45647478784, 140873798848, 434755284224)
```

- `tailSeed_value11_33` · line 242 · unverified · axioms unavailable

```lean
theorem tailSeed_value11_33 : tailSeed 33 = (111291570240, 343460326656, 1059963208576)
```

36 more declarations are in [`PowerSummaryTest.lean`](lean/unverified/PowerSummaryTest.lean).

### [`PowerTest.lean`](lean/PowerTest.lean)

**verified.**

- `A126326Squares.cast_step` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.cast_step (p : ℕ) :
  Function.Semiconj (A126326Squares.castState p) A126326Squares.step A126326Squares.step
```

- `A126326Squares.squareResidue_of_square` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
  A126326Squares.squareResidue p z
```

- `A126326Squares.square_constraint` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.square_constraint (p t : ℕ) [NeZero p] (v : A126326Squares.State ℤ)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v) (k : ℕ)
  (hs : IsSquare (A126326Squares.value v k)) :
  A126326Squares.squareResidue p (A126326Squares.step^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Squares.mem_lifts` · line 49 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor) (A : List ℕ) (hA : k % old ∈ A) :
  k % (old * factor) ∈ A126326Squares.lifts old factor A
```

- `A126326Squares.sieve_step` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.sieve_step (p t old factor : ℕ) [NeZero p] (v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Squares.squareResidue p (A126326Squares.step^[j % t] (A126326Squares.castState p v)).1 → j ∈ B)
  (k : ℕ) (hs : IsSquare (A126326Squares.value v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Powers.cast_step` · line 79 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Powers.cast_step (p : ℕ) (c : A126326Squares.State ℤ) :
  Function.Semiconj (A126326Squares.castState p) (A126326Powers.step c)
    (A126326Powers.step (A126326Squares.castState p c))
```

- `A126326Powers.power_constraint` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.power_constraint (q p t : ℕ) [NeZero p] (c v : A126326Squares.State ℤ)
  (hperiod :
    (A126326Powers.step (A126326Squares.castState p c))^[t] (A126326Squares.castState p v) =
      A126326Squares.castState p v)
  (k : ℕ) (hs : A126326Powers.IsPower q (A126326Powers.value c v k)) :
  A126326Powers.powerResidue q p
    ((A126326Powers.step (A126326Squares.castState p c))^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Powers.sieve_step` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.sieve_step (q p t old factor : ℕ) [NeZero p] (c v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod :
    (A126326Powers.step (A126326Squares.castState p c))^[t] (A126326Squares.castState p v) =
      A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Powers.powerResidue q p
          ((A126326Powers.step (A126326Squares.castState p c))^[j % t] (A126326Squares.castState p v)).1 →
        j ∈ B)
  (k : ℕ) (hs : A126326Powers.IsPower q (A126326Powers.value c v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Powers.nonpower_scaled` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Powers.nonpower_scaled (q : ℕ) (hq : q ≠ 0) (b z : ℤ) (hb : b ≠ 0) (hz : ¬A126326Powers.IsPower q z) :
  ¬A126326Powers.IsPower q (b ^ q * z)
```

### [`Powers.lean`](lean/unverified/Powers.lean)

**unverified — fails.**

First error

> unknown namespace `A126326Squares`

- `cast_step` · line 7 · unverified · axioms unavailable

```lean
theorem cast_step (p : ℕ) (c : State ℤ) :
    Function.Semiconj (castState p) (step c) (step (castState p c))
```

- `power_constraint` · line 23 · unverified · axioms unavailable

```lean
theorem power_constraint (q p t : ℕ) [NeZero p] (c v : State ℤ)
    (hperiod : (step (castState p c))^[t] (castState p v) = castState p v)
    (k : ℕ) (hs : IsPower q (value c v k)) :
    powerResidue q p (((step (castState p c))^[k%t] (castState p v)).1)
```

- `sieve_step` · line 37 · unverified · axioms unavailable

```lean
theorem sieve_step (q p t old factor : ℕ) [NeZero p] (c v : State ℤ)
    (A B : List ℕ) (ht : t ∣ old*factor) (ho : 0 < old) (hf : 0 < factor)
    (hperiod : (step (castState p c))^[t] (castState p v) = castState p v)
    (hcheck : ∀ j ∈ lifts old factor A,
      powerResidue q p (((step (castState p c))^[j%t] (castState p v)).1) → j ∈ B)
    (k : ℕ) (hs : IsPower q (value c v k)) (hA : k % old ∈ A) : k % (old*factor) ∈ B
```

- `nonpower_scaled` · line 48 · unverified · axioms unavailable

```lean
theorem nonpower_scaled (q : ℕ) (hq : q ≠ 0) (b z : ℤ) (hb : b ≠ 0)
    (hz : ¬ IsPower q z) : ¬ IsPower q (b^q*z)
```

### [`Scratch.lean`](lean/unverified/Scratch.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.le_sInf`

No named theorems or lemmas found.

### [`SquareCertificate.lean`](lean/SquareCertificate.lean)

**verified.**

- `A126326Squares.cast_step` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.cast_step (p : ℕ) :
  Function.Semiconj (A126326Squares.castState p) A126326Squares.step A126326Squares.step
```

- `A126326Squares.squareResidue_of_square` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
  A126326Squares.squareResidue p z
```

- `A126326Squares.square_constraint` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.square_constraint (p t : ℕ) [NeZero p] (v : A126326Squares.State ℤ)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v) (k : ℕ)
  (hs : IsSquare (A126326Squares.value v k)) :
  A126326Squares.squareResidue p (A126326Squares.step^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Squares.mem_lifts` · line 49 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor) (A : List ℕ) (hA : k % old ∈ A) :
  k % (old * factor) ∈ A126326Squares.lifts old factor A
```

- `A126326Squares.sieve_step` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.sieve_step (p t old factor : ℕ) [NeZero p] (v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Squares.squareResidue p (A126326Squares.step^[j % t] (A126326Squares.castState p v)).1 → j ∈ B)
  (k : ℕ) (hs : IsSquare (A126326Squares.value v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Squares.nonsquare0` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare0 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed0 k)
```

- `A126326Squares.nonsquare1` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare1 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed1 k)
```

- `A126326Squares.nonsquare2` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare2 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed2 k)
```

- `A126326Squares.nonsquare3` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare3 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed3 k)
```

- `A126326Squares.nonsquare4` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare4 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed4 k)
```

- `A126326Squares.nonsquare5` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare5 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed5 k)
```

- `A126326Squares.nonsquare6` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare6 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed6 k)
```

- `A126326Squares.nonsquare7` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare7 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed7 k)
```

- `A126326Squares.nonsquare8` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare8 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed8 k)
```

- `A126326Squares.nonsquare9` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare9 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed9 k)
```

- `A126326Squares.nonsquare10` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare10 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed10 k)
```

- `A126326Squares.nonsquare11` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare11 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed11 k)
```

### [`SquareConnection.lean`](lean/unverified/SquareConnection.lean)

**unverified — fails.**

First error

> Function expected at
>   State
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   ℤ
> 
> Hint: The identifier `State` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

- `base_six` · line 9 · unverified · axioms unavailable

```lean
theorem base_six (v : State ℤ) : baseStep^[6] v = scale 4 (blockStep v)
```

- `block_scale` · line 15 · unverified · axioms unavailable

```lean
theorem block_scale (a : ℤ) (v : State ℤ) : blockStep (scale a v) = scale a (blockStep v)
```

- `scale_scale` · line 22 · unverified · axioms unavailable

```lean
theorem scale_scale (a b : ℤ) (v : State ℤ) : scale a (scale b v) = scale (a*b) v
```

- `base_blocks` · line 26 · unverified · axioms unavailable

```lean
theorem base_blocks (k : ℕ) (v : State ℤ) :
    baseStep^[6*k] v = scale (4^k) (blockStep^[k] v)
```

- `observe_step` · line 36 · unverified · axioms unavailable

```lean
theorem observe_step : Function.Semiconj observe blockStep step
```

- `first_blocks` · line 43 · unverified · axioms unavailable

```lean
theorem first_blocks (k : ℕ) (v : State ℤ) :
    (baseStep^[6*k] v).1 = 4^k * value (observe v) k
```

- `nonsquare_scaled` · line 50 · unverified · axioms unavailable

```lean
theorem nonsquare_scaled (k : ℕ) (z : ℤ) (hz : ¬ IsSquare z) : ¬ IsSquare (4^k*z)
```

- `tail_blocks` · line 69 · unverified · axioms unavailable

```lean
theorem tail_blocks (r k : ℕ) : tail (r+12*k) = 4^k * value (observe (tailSeed r)) k
```

- `tail_shift` · line 80 · unverified · axioms unavailable

```lean
theorem tail_shift (n j : ℕ) : tail (n+2*j) =
    (baseStep^[j] (baseStep^[n/2]
      (if n%2=0 then (752,1968,6594) else (1618,5090,15620)))).1
```

- `tail_recurrence` · line 87 · unverified · axioms unavailable

```lean
theorem tail_recurrence (n : ℕ) :
    tail (n+6) = 2*tail (n+4)+4*tail (n+2)-2*tail n
```

### [`SquareFinal.lean`](lean/SquareFinal.lean)

**verified.**

- `A126326Squares.cast_step` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.cast_step (p : ℕ) :
  Function.Semiconj (A126326Squares.castState p) A126326Squares.step A126326Squares.step
```

- `A126326Squares.squareResidue_of_square` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
  A126326Squares.squareResidue p z
```

- `A126326Squares.square_constraint` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.square_constraint (p t : ℕ) [NeZero p] (v : A126326Squares.State ℤ)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v) (k : ℕ)
  (hs : IsSquare (A126326Squares.value v k)) :
  A126326Squares.squareResidue p (A126326Squares.step^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Squares.mem_lifts` · line 49 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor) (A : List ℕ) (hA : k % old ∈ A) :
  k % (old * factor) ∈ A126326Squares.lifts old factor A
```

- `A126326Squares.sieve_step` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.sieve_step (p t old factor : ℕ) [NeZero p] (v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Squares.squareResidue p (A126326Squares.step^[j % t] (A126326Squares.castState p v)).1 → j ∈ B)
  (k : ℕ) (hs : IsSquare (A126326Squares.value v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

- `A126326Squares.nonsquare0` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare0 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed0 k)
```

- `A126326Squares.nonsquare1` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare1 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed1 k)
```

- `A126326Squares.nonsquare2` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare2 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed2 k)
```

- `A126326Squares.nonsquare3` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare3 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed3 k)
```

- `A126326Squares.nonsquare4` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare4 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed4 k)
```

- `A126326Squares.nonsquare5` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare5 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed5 k)
```

- `A126326Squares.nonsquare6` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare6 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed6 k)
```

- `A126326Squares.nonsquare7` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare7 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed7 k)
```

- `A126326Squares.nonsquare8` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare8 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed8 k)
```

- `A126326Squares.nonsquare9` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare9 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed9 k)
```

- `A126326Squares.nonsquare10` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare10 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed10 k)
```

- `A126326Squares.nonsquare11` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare11 (k : ℕ) : ¬IsSquare (A126326Squares.value A126326Squares.seed11 k)
```

- `A126326Squares.base_six` · line 246 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.base_six (v : A126326Squares.State ℤ) :
  A126326Squares.baseStep^[6] v = A126326Squares.scale 4 (A126326Squares.blockStep v)
```

- `A126326Squares.block_scale` · line 252 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.block_scale (a : ℤ) (v : A126326Squares.State ℤ) :
  A126326Squares.blockStep (A126326Squares.scale a v) = A126326Squares.scale a (A126326Squares.blockStep v)
```

- `A126326Squares.scale_scale` · line 259 · verified · axioms `propext`

```lean
A126326Squares.scale_scale (a b : ℤ) (v : A126326Squares.State ℤ) :
  A126326Squares.scale a (A126326Squares.scale b v) = A126326Squares.scale (a * b) v
```

- `A126326Squares.base_blocks` · line 263 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.base_blocks (k : ℕ) (v : A126326Squares.State ℤ) :
  A126326Squares.baseStep^[6 * k] v = A126326Squares.scale (4 ^ k) (A126326Squares.blockStep^[k] v)
```

- `A126326Squares.observe_step` · line 273 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.observe_step : Function.Semiconj A126326Squares.observe A126326Squares.blockStep A126326Squares.step
```

- `A126326Squares.first_blocks` · line 280 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.first_blocks (k : ℕ) (v : A126326Squares.State ℤ) :
  (A126326Squares.baseStep^[6 * k] v).1 = 4 ^ k * A126326Squares.value (A126326Squares.observe v) k
```

- `A126326Squares.nonsquare_scaled` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare_scaled (k : ℕ) (z : ℤ) (hz : ¬IsSquare z) : ¬IsSquare (4 ^ k * z)
```

- `A126326Squares.tail_blocks` · line 306 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.tail_blocks (r k : ℕ) :
  A126326Squares.tail (r + 12 * k) = 4 ^ k * A126326Squares.value (A126326Squares.observe (A126326Squares.tailSeed r)) k
```

- `A126326Squares.tail_shift` · line 317 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.tail_shift (n j : ℕ) :
  A126326Squares.tail (n + 2 * j) =
    (A126326Squares.baseStep^[j]
        (A126326Squares.baseStep^[n / 2] (if n % 2 = 0 then (752, 1968, 6594) else (1618, 5090, 15620)))).1
```

- `A126326Squares.tail_recurrence` · line 324 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.tail_recurrence (n : ℕ) :
  A126326Squares.tail (n + 6) =
    2 * A126326Squares.tail (n + 4) + 4 * A126326Squares.tail (n + 2) - 2 * A126326Squares.tail n
```

- `A126326Squares.nonsquare_tail_residue` · line 337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare_tail_residue (r : Fin 12) (k : ℕ) : ¬IsSquare (A126326Squares.tail (↑r + 12 * k))
```

- `A126326Squares.nonsquare_tail` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.nonsquare_tail (n : ℕ) : ¬IsSquare (A126326Squares.tail n)
```

- `A126326Squares.tail_ne_even_power` · line 368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.tail_ne_even_power (n k : ℕ) (x : ℤ) : A126326Squares.tail n ≠ x ^ (2 * k)
```

### [`Squares.lean`](lean/Squares.lean)

**verified.**

- `A126326Squares.cast_step` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.cast_step (p : ℕ) :
  Function.Semiconj (A126326Squares.castState p) A126326Squares.step A126326Squares.step
```

- `A126326Squares.squareResidue_of_square` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
  A126326Squares.squareResidue p z
```

- `A126326Squares.square_constraint` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.square_constraint (p t : ℕ) [NeZero p] (v : A126326Squares.State ℤ)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v) (k : ℕ)
  (hs : IsSquare (A126326Squares.value v k)) :
  A126326Squares.squareResidue p (A126326Squares.step^[k % t] (A126326Squares.castState p v)).1
```

- `A126326Squares.mem_lifts` · line 49 · verified · axioms `Quot.sound`, `propext`

```lean
A126326Squares.mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor) (A : List ℕ) (hA : k % old ∈ A) :
  k % (old * factor) ∈ A126326Squares.lifts old factor A
```

- `A126326Squares.sieve_step` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326Squares.sieve_step (p t old factor : ℕ) [NeZero p] (v : A126326Squares.State ℤ) (A B : List ℕ)
  (ht : t ∣ old * factor) (ho : 0 < old) (hf : 0 < factor)
  (hperiod : A126326Squares.step^[t] (A126326Squares.castState p v) = A126326Squares.castState p v)
  (hcheck :
    ∀ j ∈ A126326Squares.lifts old factor A,
      A126326Squares.squareResidue p (A126326Squares.step^[j % t] (A126326Squares.castState p v)).1 → j ∈ B)
  (k : ℕ) (hs : IsSquare (A126326Squares.value v k)) (hA : k % old ∈ A) : k % (old * factor) ∈ B
```

### [`TailIdentification.lean`](lean/unverified/TailIdentification.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a126326`

- `tail_identification` · line 4 · unverified · axioms unavailable

```lean
theorem tail_identification
    (hr : ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6))
    (n : ℕ) : (a (n+12) : ℤ) = tail n
```

### [`Test.lean`](lean/unverified/Test.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `in_insertInterval` · line 66 · unverified · axioms unavailable

```lean
theorem in_insertInterval (a b n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (insertInterval a b xs) ↔ (a ≤ n ∧ n ≤ b) ∨ InIntervals n xs
```

- `in_unionIntervals` · line 84 · unverified · axioms unavailable

```lean
theorem in_unionIntervals (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionIntervals xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_append` · line 101 · unverified · axioms unavailable

```lean
theorem in_append (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (xs++ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_mergeSorted` · line 110 · unverified · axioms unavailable

```lean
theorem in_mergeSorted (fuel : ℕ) (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (mergeSorted fuel xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_unionFast` · line 130 · unverified · axioms unavailable

```lean
theorem in_unionFast (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionFast xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_shiftIntervals` · line 136 · unverified · axioms unavailable

```lean
theorem in_shiftIntervals (x n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (shiftIntervals x xs) ↔ x ≤ n ∧ InIntervals (n-x) xs
```

- `sumReach_insert` · line 148 · unverified · axioms unavailable

```lean
theorem sumReach_insert (S : Finset ℕ) (x n : ℕ) (hx : x ∉ S) :
    SumReach (insert x S) n ↔ SumReach S n ∨ (x ≤ n ∧ SumReach S (n-x))
```

- `interval_step` · line 164 · unverified · axioms unavailable

```lean
theorem interval_step (S : Finset ℕ) (xs : List (ℕ × ℕ))
    (hS : ∀ n, SumReach S n ↔ InIntervals n xs) (x : ℕ) (hx : x ∉ S) :
    ∀ n, SumReach (insert x S) n ↔
      InIntervals n (unionFast xs (shiftIntervals x xs))
```

- `product_ne_of_divisors_bound` · line 178 · unverified · axioms unavailable

```lean
theorem product_ne_of_divisors_bound (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hbound : ∏ x ∈ divisorsIn L n, x < n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n
```

- `power_ne_of_divMaxPow` · line 194 · unverified · axioms unavailable

```lean
theorem power_ne_of_divMaxPow (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hrem : ∀ x ∈ L, n.divMaxPow x ≠ 1) :
    ∀ x ∈ L, ∀ k : ℕ, x ^ k ≠ n
```

- `cover_of_sumReach` · line 201 · unverified · axioms unavailable

```lean
theorem cover_of_sumReach (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (h : SumReach L.toFinset n) : Covered L n
```

- `cover_product` · line 210 · unverified · axioms unavailable

```lean
theorem cover_product (L : List ℕ) (S : Finset ℕ) (n : ℕ)
    (hs : S ⊆ L.toFinset) (hne : S.Nonempty) (he : ∏ x ∈ S, x = n) :
    Covered L n
```

- `next_eq` · line 214 · unverified · axioms unavailable

```lean
theorem next_eq (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (hnot : ¬ Covered L n) (hbelow : ∀ m, 0 < m → m < n → Covered L m) :
    OMA.S_oeis_a126326.next L = n
```

- `next_eq_of_intervals` · line 223 · unverified · axioms unavailable

```lean
theorem next_eq_of_intervals (L : List ℕ) (xs : List (ℕ × ℕ)) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 0 < n) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n)
    (hbelow : ∀ m, 0 < m → m < n → ¬ InIntervals m xs → Covered L m) :
    OMA.S_oeis_a126326.next L = n
```

- `in_singletonIntervals` · line 243 · unverified · axioms unavailable

```lean
theorem in_singletonIntervals (G : List ℕ) (n : ℕ) :
    InIntervals n (singletonIntervals G) ↔ n ∈ G
```

- `mem_gap_of_fillsBelow` · line 261 · unverified · axioms unavailable

```lean
theorem mem_gap_of_fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n m : ℕ)
    (h : fillsBelow xs G n) (hm : m < n) (hnot : ¬InIntervals m xs) : m ∈ G
```

- `simpleGap_covered` · line 283 · unverified · axioms unavailable

```lean
theorem simpleGap_covered (L : List ℕ) (n : ℕ) (h : simpleGap L n) : Covered L n
```

- `product_ne_of_subsets` · line 295 · unverified · axioms unavailable

```lean
theorem product_ne_of_subsets (L : List ℕ) (n : ℕ)
    (h : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n
```

- `stripCheck_pow` · line 310 · unverified · axioms unavailable

```lean
theorem stripCheck_pow (fuel b k : ℕ) (hb : 0 < b) : stripCheck fuel b (b^k) = false
```

- `power_ne_of_stripCheck` · line 323 · unverified · axioms unavailable

```lean
theorem power_ne_of_stripCheck (L : List ℕ) (n fuel : ℕ) (hn : 1 < n)
    (hpos : ∀ x ∈ L, 0 < x)
    (hcheck : ∀ x ∈ L, x = 1 ∨ stripCheck fuel x n = true) :
    ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n
```

- `next_cert` · line 334 · unverified · axioms unavailable

```lean
theorem next_cert (L : List ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n
```

- `intervals_initial` · line 346 · unverified · axioms unavailable

```lean
theorem intervals_initial : ∀ m, SumReach ([1] : List ℕ).toFinset m ↔
    InIntervals m [(0,1)]
```

- `sums1` · line 365 · unverified · axioms unavailable

```lean
theorem sums1 : ∀ m, SumReach prefix1.toFinset m ↔ InIntervals m intervals1
```

- `terms1` · line 366 · unverified · axioms unavailable

```lean
theorem terms1 : terms 0 = prefix1
```

- `value1` · line 367 · unverified · axioms unavailable

```lean
theorem value1 : a 1 = 1
```

- `next2` · line 371 · unverified · axioms unavailable

```lean
theorem next2 : OMA.S_oeis_a126326.next prefix1 = 2
```

- `terms2` · line 375 · unverified · axioms unavailable

```lean
theorem terms2 : terms 1 = prefix2
```

- `value2` · line 380 · unverified · axioms unavailable

```lean
theorem value2 : a 2 = 2
```

- `sums2` · line 385 · unverified · axioms unavailable

```lean
theorem sums2 : ∀ m, SumReach prefix2.toFinset m ↔ InIntervals m intervals2
```

- `next3` · line 394 · unverified · axioms unavailable

```lean
theorem next3 : OMA.S_oeis_a126326.next prefix2 = 5
```

- `terms3` · line 398 · unverified · axioms unavailable

```lean
theorem terms3 : terms 2 = prefix3
```

- `value3` · line 403 · unverified · axioms unavailable

```lean
theorem value3 : a 3 = 5
```

- `sums3` · line 408 · unverified · axioms unavailable

```lean
theorem sums3 : ∀ m, SumReach prefix3.toFinset m ↔ InIntervals m intervals3
```

- `next4` · line 417 · unverified · axioms unavailable

```lean
theorem next4 : OMA.S_oeis_a126326.next prefix3 = 9
```

- `terms4` · line 421 · unverified · axioms unavailable

```lean
theorem terms4 : terms 3 = prefix4
```

- `value4` · line 426 · unverified · axioms unavailable

```lean
theorem value4 : a 4 = 9
```

- `sums4` · line 431 · unverified · axioms unavailable

```lean
theorem sums4 : ∀ m, SumReach prefix4.toFinset m ↔ InIntervals m intervals4
```

- `next5` · line 440 · unverified · axioms unavailable

```lean
theorem next5 : OMA.S_oeis_a126326.next prefix4 = 13
```

- `terms5` · line 444 · unverified · axioms unavailable

```lean
theorem terms5 : terms 4 = prefix5
```

- `value5` · line 449 · unverified · axioms unavailable

```lean
theorem value5 : a 5 = 13
```

782 more declarations are in [`Test.lean`](lean/unverified/Test.lean).

### [`WellDefined.lean`](lean/unverified/WellDefined.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a126326`

- `covered_of_mem` · line 4 · unverified · axioms unavailable

```lean
theorem covered_of_mem (L : List ℕ) (x : ℕ) (hx : x ∈ L) : Covered L x
```

- `covered_mono` · line 9 · unverified · axioms unavailable

```lean
theorem covered_mono (L M : List ℕ) (hLM : ∀ x ∈ L, x ∈ M) (n : ℕ)
    (h : Covered L n) : Covered M n
```

- `exists_uncovered` · line 17 · unverified · axioms unavailable

```lean
theorem exists_uncovered (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
    ∃ n : ℕ, 0 < n ∧ ¬ Covered L n
```

- `next_spec` · line 41 · unverified · axioms unavailable

```lean
theorem next_spec (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
    0 < OMA.S_oeis_a126326.next L ∧ ¬Covered L (OMA.S_oeis_a126326.next L)
```

- `below_next` · line 45 · unverified · axioms unavailable

```lean
theorem below_next (L : List ℕ) (m : ℕ) (hm : 0 < m)
    (hml : m < OMA.S_oeis_a126326.next L) : Covered L m
```

- `next_lt_next_append` · line 51 · unverified · axioms unavailable

```lean
theorem next_lt_next_append (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
    OMA.S_oeis_a126326.next L < OMA.S_oeis_a126326.next (L++[OMA.S_oeis_a126326.next L])
```

- `terms_positive` · line 70 · unverified · axioms unavailable

```lean
theorem terms_positive (n : ℕ) : ∀ x ∈ terms n, 0 < x
```

- `terms_nodup` · line 82 · unverified · axioms unavailable

```lean
theorem terms_nodup (n : ℕ) : (terms n).Nodup
```

- `next_terms_strict` · line 92 · unverified · axioms unavailable

```lean
theorem next_terms_strict (n : ℕ) :
    OMA.S_oeis_a126326.next (terms n) < OMA.S_oeis_a126326.next (terms (n+1))
```

- `a_next` · line 97 · unverified · axioms unavailable

```lean
theorem a_next (n : ℕ) : a (n+2) = OMA.S_oeis_a126326.next (terms n)
```

- `a_strictMono` · line 100 · unverified · axioms unavailable

```lean
theorem a_strictMono : StrictMono (fun n : ℕ => a (n+1))
```

### [`WellDefinedTest.lean`](lean/WellDefinedTest.lean)

**verified.**

- `A126326WellDefined.covered_of_mem` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.covered_of_mem (L : List ℕ) (x : ℕ) (hx : x ∈ L) : OMA.S_oeis_a126326.Covered L x
```

- `A126326WellDefined.covered_mono` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.covered_mono (L M : List ℕ) (hLM : ∀ x ∈ L, x ∈ M) (n : ℕ) (h : OMA.S_oeis_a126326.Covered L n) :
  OMA.S_oeis_a126326.Covered M n
```

- `A126326WellDefined.exists_uncovered` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.exists_uncovered (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) : ∃ n, 0 < n ∧ ¬OMA.S_oeis_a126326.Covered L n
```

- `A126326WellDefined.next_spec` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.next_spec (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
  0 < OMA.S_oeis_a126326.next L ∧ ¬OMA.S_oeis_a126326.Covered L (OMA.S_oeis_a126326.next L)
```

- `A126326WellDefined.below_next` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.below_next (L : List ℕ) (m : ℕ) (hm : 0 < m) (hml : m < OMA.S_oeis_a126326.next L) :
  OMA.S_oeis_a126326.Covered L m
```

- `A126326WellDefined.next_lt_next_append` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.next_lt_next_append (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
  OMA.S_oeis_a126326.next L < OMA.S_oeis_a126326.next (L ++ [OMA.S_oeis_a126326.next L])
```

- `A126326WellDefined.terms_positive` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.terms_positive (n x : ℕ) : x ∈ OMA.S_oeis_a126326.terms n → 0 < x
```

- `A126326WellDefined.terms_nodup` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.terms_nodup (n : ℕ) : (OMA.S_oeis_a126326.terms n).Nodup
```

- `A126326WellDefined.next_terms_strict` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.next_terms_strict (n : ℕ) :
  OMA.S_oeis_a126326.next (OMA.S_oeis_a126326.terms n) < OMA.S_oeis_a126326.next (OMA.S_oeis_a126326.terms (n + 1))
```

- `A126326WellDefined.a_next` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.a_next (n : ℕ) : OMA.S_oeis_a126326.a (n + 2) = OMA.S_oeis_a126326.next (OMA.S_oeis_a126326.terms n)
```

- `A126326WellDefined.a_strictMono` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A126326WellDefined.a_strictMono : StrictMono fun n => OMA.S_oeis_a126326.a (n + 1)
```

### [`salvage-base.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A126326/lean/unverified/salvage-base.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `in_insertInterval` · line 65 · unverified · axioms unavailable

```lean
theorem in_insertInterval (a b n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (insertInterval a b xs) ↔ (a ≤ n ∧ n ≤ b) ∨ InIntervals n xs
```

- `in_unionIntervals` · line 83 · unverified · axioms unavailable

```lean
theorem in_unionIntervals (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionIntervals xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_append` · line 100 · unverified · axioms unavailable

```lean
theorem in_append (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (xs++ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_mergeSorted` · line 109 · unverified · axioms unavailable

```lean
theorem in_mergeSorted (fuel : ℕ) (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (mergeSorted fuel xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_unionFast` · line 129 · unverified · axioms unavailable

```lean
theorem in_unionFast (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionFast xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_shiftIntervals` · line 135 · unverified · axioms unavailable

```lean
theorem in_shiftIntervals (x n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (shiftIntervals x xs) ↔ x ≤ n ∧ InIntervals (n-x) xs
```

- `sumReach_insert` · line 147 · unverified · axioms unavailable

```lean
theorem sumReach_insert (S : Finset ℕ) (x n : ℕ) (hx : x ∉ S) :
    SumReach (insert x S) n ↔ SumReach S n ∨ (x ≤ n ∧ SumReach S (n-x))
```

- `interval_step` · line 163 · unverified · axioms unavailable

```lean
theorem interval_step (S : Finset ℕ) (xs : List (ℕ × ℕ))
    (hS : ∀ n, SumReach S n ↔ InIntervals n xs) (x : ℕ) (hx : x ∉ S) :
    ∀ n, SumReach (insert x S) n ↔
      InIntervals n (unionFast xs (shiftIntervals x xs))
```

- `product_ne_of_divisors_bound` · line 176 · unverified · axioms unavailable

```lean
theorem product_ne_of_divisors_bound (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hbound : ∏ x ∈ divisorsIn L n, x < n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n
```

- `power_ne_of_divMaxPow` · line 192 · unverified · axioms unavailable

```lean
theorem power_ne_of_divMaxPow (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hrem : ∀ x ∈ L, n.divMaxPow x ≠ 1) :
    ∀ x ∈ L, ∀ k : ℕ, x ^ k ≠ n
```

- `cover_of_sumReach` · line 199 · unverified · axioms unavailable

```lean
theorem cover_of_sumReach (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (h : SumReach L.toFinset n) : Covered L n
```

- `cover_product` · line 208 · unverified · axioms unavailable

```lean
theorem cover_product (L : List ℕ) (S : Finset ℕ) (n : ℕ)
    (hs : S ⊆ L.toFinset) (hne : S.Nonempty) (he : ∏ x ∈ S, x = n) :
    Covered L n
```

- `next_eq` · line 212 · unverified · axioms unavailable

```lean
theorem next_eq (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (hnot : ¬ Covered L n) (hbelow : ∀ m, 0 < m → m < n → Covered L m) :
    OMA.S_oeis_a126326.next L = n
```

- `next_eq_of_intervals` · line 221 · unverified · axioms unavailable

```lean
theorem next_eq_of_intervals (L : List ℕ) (xs : List (ℕ × ℕ)) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 0 < n) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n)
    (hbelow : ∀ m, 0 < m → m < n → ¬ InIntervals m xs → Covered L m) :
    OMA.S_oeis_a126326.next L = n
```

- `in_singletonIntervals` · line 241 · unverified · axioms unavailable

```lean
theorem in_singletonIntervals (G : List ℕ) (n : ℕ) :
    InIntervals n (singletonIntervals G) ↔ n ∈ G
```

- `mem_gap_of_fillsBelow` · line 259 · unverified · axioms unavailable

```lean
theorem mem_gap_of_fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n m : ℕ)
    (h : fillsBelow xs G n) (hm : m < n) (hnot : ¬InIntervals m xs) : m ∈ G
```

- `simpleGap_covered` · line 281 · unverified · axioms unavailable

```lean
theorem simpleGap_covered (L : List ℕ) (n : ℕ) (h : simpleGap L n) : Covered L n
```

- `product_ne_of_subsets` · line 293 · unverified · axioms unavailable

```lean
theorem product_ne_of_subsets (L : List ℕ) (n : ℕ)
    (h : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n
```

- `stripCheck_pow` · line 308 · unverified · axioms unavailable

```lean
theorem stripCheck_pow (fuel b k : ℕ) (hb : 0 < b) : stripCheck fuel b (b^k) = false
```

- `power_ne_of_stripCheck` · line 321 · unverified · axioms unavailable

```lean
theorem power_ne_of_stripCheck (L : List ℕ) (n fuel : ℕ) (hn : 1 < n)
    (hpos : ∀ x ∈ L, 0 < x)
    (hcheck : ∀ x ∈ L, x = 1 ∨ stripCheck fuel x n = true) :
    ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n
```

- `next_cert` · line 332 · unverified · axioms unavailable

```lean
theorem next_cert (L : List ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n
```

- `intervals_initial` · line 344 · unverified · axioms unavailable

```lean
theorem intervals_initial : ∀ m, SumReach ([1] : List ℕ).toFinset m ↔
    InIntervals m [(0,1)]
```

- `listSet_eq` · line 356 · unverified · axioms unavailable

```lean
theorem listSet_eq (L : List ℕ) (h : L.Nodup) : listSet L h = L.toFinset
```

- `simpleGap_mono` · line 360 · unverified · axioms unavailable

```lean
theorem simpleGap_mono (L M : List ℕ) (hsub : ∀ x ∈ L, x ∈ M) (n : ℕ)
    (h : simpleGap L n) : simpleGap M n
```

- `next_cert_set` · line 367 · unverified · axioms unavailable

```lean
theorem next_cert_set (L : List ℕ) (S : Finset ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (heq : S = L.toFinset) (hS : ∀ m, SumReach S m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ T ∈ (S.filter (fun x => x ∣ n)).powerset, ∏ x ∈ T, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n
```

- `nd1` · line 385 · unverified · axioms unavailable

```lean
theorem nd1 : prefix1.Nodup
```

- `set_eq1` · line 387 · unverified · axioms unavailable

```lean
theorem set_eq1 : set1 = prefix1.toFinset
```

- `sums1` · line 389 · unverified · axioms unavailable

```lean
theorem sums1 : ∀ m, SumReach set1 m ↔ InIntervals m intervals1
```

- `terms1` · line 392 · unverified · axioms unavailable

```lean
theorem terms1 : terms 0 = prefix1
```

- `value1` · line 393 · unverified · axioms unavailable

```lean
theorem value1 : a 1 = 1
```

- `nd2` · line 396 · unverified · axioms unavailable

```lean
theorem nd2 : prefix2.Nodup
```

- `set_eq2` · line 399 · unverified · axioms unavailable

```lean
theorem set_eq2 : set2 = prefix2.toFinset
```

- `sub2` · line 400 · unverified · axioms unavailable

```lean
theorem sub2 : ∀ x ∈ prefix1, x ∈ prefix2
```

- `gaps2` · line 405 · unverified · axioms unavailable

```lean
theorem gaps2 : ∀ g ∈ ([] : List ℕ), simpleGap prefix1 g
```

- `next2` · line 408 · unverified · axioms unavailable

```lean
theorem next2 : OMA.S_oeis_a126326.next prefix1 = 2
```

- `terms2` · line 412 · unverified · axioms unavailable

```lean
theorem terms2 : terms 1 = prefix2
```

- `value2` · line 416 · unverified · axioms unavailable

```lean
theorem value2 : a 2 = 2
```

- `sums2` · line 420 · unverified · axioms unavailable

```lean
theorem sums2 : ∀ m, SumReach set2 m ↔ InIntervals m intervals2
```

- `nd3` · line 431 · unverified · axioms unavailable

```lean
theorem nd3 : prefix3.Nodup
```

- `set_eq3` · line 434 · unverified · axioms unavailable

```lean
theorem set_eq3 : set3 = prefix3.toFinset
```

4,152 more declarations are in [`salvage-base.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A126326/lean/unverified/salvage-base.lean).

### [`Salvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A126326/lean/unverified/Salvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `in_insertInterval` · line 65 · unverified · axioms unavailable

```lean
theorem in_insertInterval (a b n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (insertInterval a b xs) ↔ (a ≤ n ∧ n ≤ b) ∨ InIntervals n xs
```

- `in_unionIntervals` · line 83 · unverified · axioms unavailable

```lean
theorem in_unionIntervals (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionIntervals xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_append` · line 100 · unverified · axioms unavailable

```lean
theorem in_append (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (xs++ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_mergeSorted` · line 109 · unverified · axioms unavailable

```lean
theorem in_mergeSorted (fuel : ℕ) (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (mergeSorted fuel xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_unionFast` · line 129 · unverified · axioms unavailable

```lean
theorem in_unionFast (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionFast xs ys) ↔ InIntervals n xs ∨ InIntervals n ys
```

- `in_shiftIntervals` · line 135 · unverified · axioms unavailable

```lean
theorem in_shiftIntervals (x n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (shiftIntervals x xs) ↔ x ≤ n ∧ InIntervals (n-x) xs
```

- `sumReach_insert` · line 147 · unverified · axioms unavailable

```lean
theorem sumReach_insert (S : Finset ℕ) (x n : ℕ) (hx : x ∉ S) :
    SumReach (insert x S) n ↔ SumReach S n ∨ (x ≤ n ∧ SumReach S (n-x))
```

- `interval_step` · line 163 · unverified · axioms unavailable

```lean
theorem interval_step (S : Finset ℕ) (xs : List (ℕ × ℕ))
    (hS : ∀ n, SumReach S n ↔ InIntervals n xs) (x : ℕ) (hx : x ∉ S) :
    ∀ n, SumReach (insert x S) n ↔
      InIntervals n (unionFast xs (shiftIntervals x xs))
```

- `product_ne_of_divisors_bound` · line 176 · unverified · axioms unavailable

```lean
theorem product_ne_of_divisors_bound (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hbound : ∏ x ∈ divisorsIn L n, x < n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n
```

- `power_ne_of_divMaxPow` · line 192 · unverified · axioms unavailable

```lean
theorem power_ne_of_divMaxPow (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hrem : ∀ x ∈ L, n.divMaxPow x ≠ 1) :
    ∀ x ∈ L, ∀ k : ℕ, x ^ k ≠ n
```

- `cover_of_sumReach` · line 199 · unverified · axioms unavailable

```lean
theorem cover_of_sumReach (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (h : SumReach L.toFinset n) : Covered L n
```

- `cover_product` · line 208 · unverified · axioms unavailable

```lean
theorem cover_product (L : List ℕ) (S : Finset ℕ) (n : ℕ)
    (hs : S ⊆ L.toFinset) (hne : S.Nonempty) (he : ∏ x ∈ S, x = n) :
    Covered L n
```

- `next_eq` · line 212 · unverified · axioms unavailable

```lean
theorem next_eq (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (hnot : ¬ Covered L n) (hbelow : ∀ m, 0 < m → m < n → Covered L m) :
    OMA.S_oeis_a126326.next L = n
```

- `next_eq_of_intervals` · line 221 · unverified · axioms unavailable

```lean
theorem next_eq_of_intervals (L : List ℕ) (xs : List (ℕ × ℕ)) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 0 < n) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n)
    (hbelow : ∀ m, 0 < m → m < n → ¬ InIntervals m xs → Covered L m) :
    OMA.S_oeis_a126326.next L = n
```

- `in_singletonIntervals` · line 241 · unverified · axioms unavailable

```lean
theorem in_singletonIntervals (G : List ℕ) (n : ℕ) :
    InIntervals n (singletonIntervals G) ↔ n ∈ G
```

- `mem_gap_of_fillsBelow` · line 259 · unverified · axioms unavailable

```lean
theorem mem_gap_of_fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n m : ℕ)
    (h : fillsBelow xs G n) (hm : m < n) (hnot : ¬InIntervals m xs) : m ∈ G
```

- `simpleGap_covered` · line 281 · unverified · axioms unavailable

```lean
theorem simpleGap_covered (L : List ℕ) (n : ℕ) (h : simpleGap L n) : Covered L n
```

- `product_ne_of_subsets` · line 293 · unverified · axioms unavailable

```lean
theorem product_ne_of_subsets (L : List ℕ) (n : ℕ)
    (h : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n
```

- `stripCheck_pow` · line 308 · unverified · axioms unavailable

```lean
theorem stripCheck_pow (fuel b k : ℕ) (hb : 0 < b) : stripCheck fuel b (b^k) = false
```

- `power_ne_of_stripCheck` · line 321 · unverified · axioms unavailable

```lean
theorem power_ne_of_stripCheck (L : List ℕ) (n fuel : ℕ) (hn : 1 < n)
    (hpos : ∀ x ∈ L, 0 < x)
    (hcheck : ∀ x ∈ L, x = 1 ∨ stripCheck fuel x n = true) :
    ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n
```

- `next_cert` · line 332 · unverified · axioms unavailable

```lean
theorem next_cert (L : List ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n
```

- `intervals_initial` · line 344 · unverified · axioms unavailable

```lean
theorem intervals_initial : ∀ m, SumReach ([1] : List ℕ).toFinset m ↔
    InIntervals m [(0,1)]
```

- `listSet_eq` · line 356 · unverified · axioms unavailable

```lean
theorem listSet_eq (L : List ℕ) (h : L.Nodup) : listSet L h = L.toFinset
```

- `simpleGap_mono` · line 360 · unverified · axioms unavailable

```lean
theorem simpleGap_mono (L M : List ℕ) (hsub : ∀ x ∈ L, x ∈ M) (n : ℕ)
    (h : simpleGap L n) : simpleGap M n
```

- `next_cert_set` · line 367 · unverified · axioms unavailable

```lean
theorem next_cert_set (L : List ℕ) (S : Finset ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (heq : S = L.toFinset) (hS : ∀ m, SumReach S m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ T ∈ (S.filter (fun x => x ∣ n)).powerset, ∏ x ∈ T, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n
```

- `nd1` · line 385 · unverified · axioms unavailable

```lean
theorem nd1 : prefix1.Nodup
```

- `set_eq1` · line 387 · unverified · axioms unavailable

```lean
theorem set_eq1 : set1 = prefix1.toFinset
```

- `sums1` · line 389 · unverified · axioms unavailable

```lean
theorem sums1 : ∀ m, SumReach set1 m ↔ InIntervals m intervals1
```

- `terms1` · line 392 · unverified · axioms unavailable

```lean
theorem terms1 : terms 0 = prefix1
```

- `value1` · line 393 · unverified · axioms unavailable

```lean
theorem value1 : a 1 = 1
```

- `nd2` · line 396 · unverified · axioms unavailable

```lean
theorem nd2 : prefix2.Nodup
```

- `set_eq2` · line 399 · unverified · axioms unavailable

```lean
theorem set_eq2 : set2 = prefix2.toFinset
```

- `sub2` · line 400 · unverified · axioms unavailable

```lean
theorem sub2 : ∀ x ∈ prefix1, x ∈ prefix2
```

- `gaps2` · line 405 · unverified · axioms unavailable

```lean
theorem gaps2 : ∀ g ∈ ([] : List ℕ), simpleGap prefix1 g
```

- `next2` · line 408 · unverified · axioms unavailable

```lean
theorem next2 : OMA.S_oeis_a126326.next prefix1 = 2
```

- `terms2` · line 412 · unverified · axioms unavailable

```lean
theorem terms2 : terms 1 = prefix2
```

- `value2` · line 416 · unverified · axioms unavailable

```lean
theorem value2 : a 2 = 2
```

- `sums2` · line 420 · unverified · axioms unavailable

```lean
theorem sums2 : ∀ m, SumReach set2 m ↔ InIntervals m intervals2
```

- `nd3` · line 431 · unverified · axioms unavailable

```lean
theorem nd3 : prefix3.Nodup
```

- `set_eq3` · line 434 · unverified · axioms unavailable

```lean
theorem set_eq3 : set3 = prefix3.toFinset
```

4,353 more declarations are in [`Salvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A126326/lean/unverified/Salvage.lean).

## Beaten and unfiled work

- [`oeis-a126326.lean`](unfiled/oeis-a126326.lean) · unfiled · Proof attempt for A126326: a(1) = 1; for n>1, a(n) = smallest number which is not a sum or product or power of any subset of the numbers a(1) to a(n-1). · `type_of% @OMA.S_oeis_a126326.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
