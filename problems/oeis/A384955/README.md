# oeis-a384955

A384955: a(n) is the multinomial coefficient of the digits of n.

[Left to Solve](https://lefttosolve.com/p/oeis-a384955) · [OEIS A384955](https://oeis.org/A384955)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T13:10:02Z
- Time spent · 109 min
- Outcome · capacity → released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-09T13:10:06Z · released · 109m

**Lean files.** [`AllProofs.lean`](lean/unverified/AllProofs.lean), [`Balance.lean`](lean/Balance.lean), [`Bench.lean`](lean/Bench.lean), [`Box.lean`](lean/Box.lean), [`BoxGroups.lean`](lean/BoxGroups.lean), [`Boxes180.lean`](lean/Boxes180.lean), [`Boxes270.lean`](lean/unverified/Boxes270.lean), [`Boxes90.lean`](lean/Boxes90.lean), [`Certified.lean`](lean/Certified.lean), [`Checks.lean`](lean/unverified/Checks.lean), [`CompleteForty.lean`](lean/unverified/CompleteForty.lean), [`Conclusions.lean`](lean/Conclusions.lean), [`Counting.lean`](lean/Counting.lean), [`Cutoff.lean`](lean/Cutoff.lean), [`DensBench.lean`](lean/DensBench.lean), [`Density.lean`](lean/Density.lean), [`DensitySmall.lean`](lean/DensitySmall.lean), [`DigitArithmetic.lean`](lean/DigitArithmetic.lean), [`Ends.lean`](lean/Ends.lean), [`Equivalence.lean`](lean/Equivalence.lean), [`Folding.lean`](lean/Folding.lean), [`Forty.lean`](lean/Forty.lean), [`FortyResult.lean`](lean/FortyResult.lean), [`Gap.lean`](lean/Gap.lean), [`Growth.lean`](lean/Growth.lean), [`Half.lean`](lean/Half.lean), [`HalfCheck.lean`](lean/HalfCheck.lean), [`HalfProof.lean`](lean/HalfProof.lean), [`Moduli.lean`](lean/Moduli.lean), [`Near.lean`](lean/Near.lean), [`Peek.lean`](lean/unverified/Peek.lean), [`PeekEnds.lean`](lean/unverified/PeekEnds.lean), [`Periodic.lean`](lean/Periodic.lean), [`Projection.lean`](lean/Projection.lean), [`Res180.lean`](lean/Res180.lean), [`Res270.lean`](lean/unverified/Res270.lean), [`RowBench.lean`](lean/RowBench.lean), [`SmokeHalf.lean`](lean/SmokeHalf.lean), [`SmokeTwenty.lean`](lean/SmokeTwenty.lean), [`Suffix.lean`](lean/Suffix.lean), [`Twenty0.lean`](lean/Twenty0.lean), [`Twenty1.lean`](lean/Twenty1.lean), [`Twenty2.lean`](lean/Twenty2.lean), [`Twenty3.lean`](lean/Twenty3.lean), [`Twenty4.lean`](lean/Twenty4.lean), [`Twenty5.lean`](lean/Twenty5.lean), [`Valuation.lean`](lean/Valuation.lean), [`Work.lean`](lean/Work.lean), [`Salvage.lean`](lean/unverified/Salvage.lean)

## Lemma index

### [`AllProofs.lean`](lean/unverified/AllProofs.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `denominator_dvd` · line 18 · unverified · axioms unavailable

```lean
theorem denominator_dvd (ds : List ℕ) :
    (ds.map Nat.factorial).prod ∣ ds.sum.factorial
```

- `fixed_product` · line 26 · unverified · axioms unavailable

```lean
theorem fixed_product {n : ℕ} (hn : a n = n) :
    n * ((Nat.digits 10 n).map Nat.factorial).prod = (Nat.digits 10 n).sum.factorial
```

- `denominator_places` · line 32 · unverified · axioms unavailable

```lean
theorem denominator_places (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    10 ^ ds.length * (ds.map Nat.factorial).prod ≤ 10 ^ (ds.sum + ds.count 0)
```

- `fixed_factorial_lt` · line 51 · unverified · axioms unavailable

```lean
theorem fixed_factorial_lt {n : ℕ} (hn : a n = n) :
    (Nat.digits 10 n).sum.factorial <
      10 ^ ((Nat.digits 10 n).sum + (Nat.digits 10 n).count 0)
```

- `trailing_le` · line 61 · unverified · axioms unavailable

```lean
theorem trailing_le {n t : ℕ} (hn : a n = n) (ht : 10 ^ t ∣ n) :
    t ≤ (Nat.digits 10 n).sum / 4
```

- `trailing_digits` · line 71 · unverified · axioms unavailable

```lean
theorem trailing_digits (m t : ℕ) (hm : 0 < m) :
    Nat.digits 10 (10 ^ t * m) = List.replicate t 0 ++ Nat.digits 10 m
```

- `factorial_lt_with_internal_zeros` · line 79 · unverified · axioms unavailable

```lean
theorem factorial_lt_with_internal_zeros (m t : ℕ) (hm : 0 < m)
    (hn : a (10 ^ t * m) = 10 ^ t * m) :
    (Nat.digits 10 m).sum.factorial <
    10 ^ ((Nat.digits 10 m).sum + (Nat.digits 10 m).sum / 4 + (Nat.digits 10 m).count 0)
```

- `factorial_large` · line 89 · unverified · axioms unavailable

```lean
theorem factorial_large {s : ℕ} (hs : 45 ≤ s) : 10 ^ (s + s/4) ≤ s.factorial
```

- `dense_sum_lt` · line 107 · unverified · axioms unavailable

```lean
theorem dense_sum_lt (m t : ℕ) (hm : 0 < m) (hz : 0 ∉ Nat.digits 10 m)
    (hn : a (10 ^ t * m) = 10 ^ t * m) : (Nat.digits 10 m).sum < 45
```

- `compatible_self` · line 124 · unverified · axioms unavailable

```lean
theorem compatible_self (k n : ℕ) :
    compatible k n (Nat.digits 10 n).sum ((Nat.digits 10 n).map Nat.factorial).prod = true
```

- `leaf_sound` · line 139 · unverified · axioms unavailable

```lean
theorem leaf_sound {s q n : ℕ} (hs : (Nat.digits 10 n).sum = s)
    (hq : ((Nat.digits 10 n).map Nat.factorial).prod = q)
    (hn : a n = n) (hc : leaf s s.factorial q = true) : n = 1 ∨ n = 1512
```

- `remove_value` · line 151 · unverified · axioms unavailable

```lean
theorem remove_value (ds : List ℕ) (d : ℕ) :
    let rest
```

- `allDenominators_sound` · line 171 · unverified · axioms unavailable

```lean
theorem allDenominators_sound (test : ℕ → Bool) (k : ℕ) (ds : List ℕ) (q : ℕ)
    (hd : ∀ x ∈ ds, x ≤ k+1) (hc : allDenominators test k ds.sum q = true) :
    test (q * (ds.map Nat.factorial).prod) = true
```

- `checkSum_sound` · line 205 · unverified · axioms unavailable

```lean
theorem checkSum_sound {n : ℕ} (hn : a n = n) (hc : checkSum (Nat.digits 10 n).sum = true) :
    n = 1 ∨ n = 1512
```

- `split_check` · line 217 · unverified · axioms unavailable

```lean
theorem split_check {test : ℕ → Bool} {k s q : ℕ}
    (h : ∀ c : Fin (s/(k+2)+1),
      allDenominators test k (s-c.val*(k+2)) (q*(k+2).factorial^c.val) = true) :
    allDenominators test (k+1) s q = true
```

- `check_0` · line 225 · unverified · axioms unavailable

```lean
theorem check_0 : checkSum 0 = true
```

- `check_1` · line 227 · unverified · axioms unavailable

```lean
theorem check_1 : checkSum 1 = true
```

- `check_2` · line 229 · unverified · axioms unavailable

```lean
theorem check_2 : checkSum 2 = true
```

- `check_3` · line 231 · unverified · axioms unavailable

```lean
theorem check_3 : checkSum 3 = true
```

- `check_4` · line 233 · unverified · axioms unavailable

```lean
theorem check_4 : checkSum 4 = true
```

- `check_5` · line 235 · unverified · axioms unavailable

```lean
theorem check_5 : checkSum 5 = true
```

- `check_6` · line 237 · unverified · axioms unavailable

```lean
theorem check_6 : checkSum 6 = true
```

- `check_7` · line 239 · unverified · axioms unavailable

```lean
theorem check_7 : checkSum 7 = true
```

- `check_8` · line 241 · unverified · axioms unavailable

```lean
theorem check_8 : checkSum 8 = true
```

- `check_9` · line 243 · unverified · axioms unavailable

```lean
theorem check_9 : checkSum 9 = true
```

- `check_10` · line 245 · unverified · axioms unavailable

```lean
theorem check_10 : checkSum 10 = true
```

- `check_11` · line 247 · unverified · axioms unavailable

```lean
theorem check_11 : checkSum 11 = true
```

- `check_12` · line 249 · unverified · axioms unavailable

```lean
theorem check_12 : checkSum 12 = true
```

- `check_13` · line 251 · unverified · axioms unavailable

```lean
theorem check_13 : checkSum 13 = true
```

- `check_14` · line 253 · unverified · axioms unavailable

```lean
theorem check_14 : checkSum 14 = true
```

- `check_15` · line 255 · unverified · axioms unavailable

```lean
theorem check_15 : checkSum 15 = true
```

- `check_16` · line 257 · unverified · axioms unavailable

```lean
theorem check_16 : checkSum 16 = true
```

- `check_17` · line 259 · unverified · axioms unavailable

```lean
theorem check_17 : checkSum 17 = true
```

- `check_18` · line 261 · unverified · axioms unavailable

```lean
theorem check_18 : checkSum 18 = true
```

- `check_19` · line 263 · unverified · axioms unavailable

```lean
theorem check_19 : checkSum 19 = true
```

- `check_20` · line 268 · unverified · axioms unavailable

```lean
theorem check_20 : checkSum 20 = true
```

- `check_21` · line 273 · unverified · axioms unavailable

```lean
theorem check_21 : checkSum 21 = true
```

- `check_22` · line 278 · unverified · axioms unavailable

```lean
theorem check_22 : checkSum 22 = true
```

- `check_23` · line 283 · unverified · axioms unavailable

```lean
theorem check_23 : checkSum 23 = true
```

- `check_24` · line 288 · unverified · axioms unavailable

```lean
theorem check_24 : checkSum 24 = true
```

- `check_25` · line 293 · unverified · axioms unavailable

```lean
theorem check_25 : checkSum 25 = true
```

- `check_26` · line 298 · unverified · axioms unavailable

```lean
theorem check_26 : checkSum 26 = true
```

- `check_27` · line 303 · unverified · axioms unavailable

```lean
theorem check_27 : checkSum 27 = true
```

- `check_28` · line 308 · unverified · axioms unavailable

```lean
theorem check_28 : checkSum 28 = true
```

- `check_29` · line 313 · unverified · axioms unavailable

```lean
theorem check_29 : checkSum 29 = true
```

- `check_30` · line 318 · unverified · axioms unavailable

```lean
theorem check_30 : checkSum 30 = true
```

- `check_31` · line 323 · unverified · axioms unavailable

```lean
theorem check_31 : checkSum 31 = true
```

- `check_32` · line 328 · unverified · axioms unavailable

```lean
theorem check_32 : checkSum 32 = true
```

- `check_33` · line 333 · unverified · axioms unavailable

```lean
theorem check_33 : checkSum 33 = true
```

- `check_34` · line 338 · unverified · axioms unavailable

```lean
theorem check_34 : checkSum 34 = true
```

- `check_35` · line 343 · unverified · axioms unavailable

```lean
theorem check_35 : checkSum 35 = true
```

- `check_36` · line 348 · unverified · axioms unavailable

```lean
theorem check_36 : checkSum 36 = true
```

- `check_37` · line 353 · unverified · axioms unavailable

```lean
theorem check_37 : checkSum 37 = true
```

- `check_38` · line 358 · unverified · axioms unavailable

```lean
theorem check_38 : checkSum 38 = true
```

- `check_39` · line 363 · unverified · axioms unavailable

```lean
theorem check_39 : checkSum 39 = true
```

- `check_40` · line 368 · unverified · axioms unavailable

```lean
theorem check_40 : checkSum 40 = true
```

- `check_41` · line 373 · unverified · axioms unavailable

```lean
theorem check_41 : checkSum 41 = true
```

- `check_42` · line 378 · unverified · axioms unavailable

```lean
theorem check_42 : checkSum 42 = true
```

- `check_43` · line 383 · unverified · axioms unavailable

```lean
theorem check_43 : checkSum 43 = true
```

- `check_44` · line 388 · unverified · axioms unavailable

```lean
theorem check_44 : checkSum 44 = true
```

- `fixed_below_45` · line 394 · unverified · axioms unavailable

```lean
theorem fixed_below_45 {n : ℕ} (hs : (Nat.digits 10 n).sum < 45) (hn : OMA.S_oeis_a384955.a n = n) : n = 1 ∨ n = 1512
```

- `denominator_pos` · line 452 · unverified · axioms unavailable

```lean
theorem denominator_pos (ds : List ℕ) : 0 < (ds.map Nat.factorial).prod
```

- `denominator_valuation_bound` · line 458 · unverified · axioms unavailable

```lean
theorem denominator_valuation_bound (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map otherMass).sum + 12 * (ds.map Nat.factorial).prod.factorization 2 ≤
      9 * ds.sum + 12 * (ds.map Nat.factorial).prod.factorization 5
```

- `fixed_valuation_bound` · line 473 · unverified · axioms unavailable

```lean
theorem fixed_valuation_bound {n : ℕ} (hn : a n = n) :
    let ds
```

- `shifted_valuation` · line 498 · unverified · axioms unavailable

```lean
theorem shifted_valuation (p m t : ℕ) (hm : 0 < m)
    (hp : (10 : ℕ).factorization p = 1) :
    (10^t*m).factorization p = t + m.factorization p
```

- `stripped_valuation_bound` · line 504 · unverified · axioms unavailable

```lean
theorem stripped_valuation_bound (m t : ℕ) (hm : 0 < m) (hn : a (10^t*m) = 10^t*m) :
    let ds
```

- `binary_sum_large` · line 515 · unverified · axioms unavailable

```lean
theorem binary_sum_large (s : ℕ) (hs : 64 ≤ s) : 12*(Nat.digits 2 s).sum < s
```

- `digit_sum_obstruction` · line 526 · unverified · axioms unavailable

```lean
theorem digit_sum_obstruction (s : ℕ) (hs : 45 ≤ s) :
    12*(Nat.digits 2 s).sum < s + 3*(Nat.digits 5 s).sum
```

- `sum_otherMass` · line 535 · unverified · axioms unavailable

```lean
theorem sum_otherMass {ds : List ℕ} (h₄ : 4 ∉ ds) (h₈ : 8 ∉ ds) :
    (ds.map otherMass).sum = ds.sum
```

- `odd_sum_lt` · line 545 · unverified · axioms unavailable

```lean
theorem odd_sum_lt (m t : ℕ) (hm : 0 < m) (hodd : ¬ 2 ∣ m)
    (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m) (hn : a (10^t*m) = 10^t*m) :
    (Nat.digits 10 m).sum < 45
```

- `denominator_three` · line 561 · unverified · axioms unavailable

```lean
theorem denominator_three (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod.factorization 3 ≤ ds.sum/3 + ds.sum/9
```

- `factorial_three_lower` · line 573 · unverified · axioms unavailable

```lean
theorem factorial_three_lower (s : ℕ) : s/3 + s/9 + s/27 ≤ s.factorial.factorization 3
```

- `three_factor_fixed` · line 585 · unverified · axioms unavailable

```lean
theorem three_factor_fixed {n : ℕ} (hn : a n = n) :
    (Nat.digits 10 n).sum/27 ≤ n.factorization 3
```

- `nine_dvd_sum` · line 596 · unverified · axioms unavailable

```lean
theorem nine_dvd_sum {n : ℕ} (hn : a n = n) (hs : 54 ≤ (Nat.digits 10 n).sum) :
    9 ∣ (Nat.digits 10 n).sum
```

- `weight_places` · line 621 · unverified · axioms unavailable

```lean
theorem weight_places (b : ℕ) (he : digitEstimate b) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < 10) :
    10^((ds.map (weight b)).sum + b*(ds.map nonzeroPlace).sum) * (ds.map Nat.factorial).prod^8 ≤
      10^(b*ds.sum + 8*(ds.map Nat.factorial).prod.factorization 5)
```

- `fixed_budget` · line 635 · unverified · axioms unavailable

```lean
theorem fixed_budget (b m t : ℕ) (he : digitEstimate b) (hm : 0 < m)
    (hr : 8*(Nat.digits 10 m).length ≤ b*((Nat.digits 10 m).map nonzeroPlace).sum)
    (hn : a (10^t*m) = 10^t*m) :
    let ds
```

- `factorial_sparse_tail` · line 681 · unverified · axioms unavailable

```lean
theorem factorial_sparse_tail {s : ℕ} (hs : 479 ≤ s) :
    2*s+s/4 ≤ Nat.log 10 s.factorial
```

- `three_dvd_sum` · line 701 · unverified · axioms unavailable

```lean
theorem three_dvd_sum {n : ℕ} (hn : a n = n) (hs : 27 ≤ (Nat.digits 10 n).sum) :
    3 ∣ (Nat.digits 10 n).sum
```

- `stripBlock_profile` · line 714 · unverified · axioms unavailable

```lean
theorem stripBlock_profile (n k : ℕ) : profile (stripBlock n k) = profile n
```

- `compact_profile` · line 730 · unverified · axioms unavailable

```lean
theorem compact_profile (n : ℕ) : profile (compact n) = profile n
```

- `fastLeaf_sound` · line 741 · unverified · axioms unavailable

```lean
theorem fastLeaf_sound {n : ℕ} (hn : a n = n)
    (hc : fastLeaf (profile n).1 (profile n).1.factorial (profile n).2 = true) :
    n = 1 ∨ n = 1512
```

- `remove_weight` · line 751 · unverified · axioms unavailable

```lean
theorem remove_weight (w : ℕ → ℕ) (ds : List ℕ) (d : ℕ) :
    (ds.map w).sum = ds.count d * w d + ((ds.filter (· != d)).map w).sum
```

- `weightedDenominators_sound` · line 771 · unverified · axioms unavailable

```lean
theorem weightedDenominators_sound (w : ℕ → ℕ) (test : ℕ → Bool) (k : ℕ)
    (ds : List ℕ) (b q : ℕ) (hd : ∀ x ∈ ds, x ≤ k+1) (hb : (ds.map w).sum ≤ b)
    (hc : weightedDenominators w test k ds.sum b q = true) :
    test (q*(ds.map Nat.factorial).prod) = true
```

- `checkDensity_sound` · line 816 · unverified · axioms unavailable

```lean
theorem checkDensity_sound (b m t : ℕ) (he : digitEstimate b) (hm : 0 < m)
    (hr : 8*(Nat.digits 10 m).length ≤ b*((Nat.digits 10 m).map nonzeroPlace).sum)
    (hn : a (10^t*m) = 10^t*m) (hs : 45 ≤ (Nat.digits 10 m).sum)
    (hc : checkDensity b (Nat.digits 10 m).sum = true) :
    10^t*m = 1 ∨ 10^t*m = 1512
```

- `decimalSum_step` · line 858 · unverified · axioms unavailable

```lean
theorem decimalSum_step (n : ℕ) : decimalSum n = n%10 + decimalSum (n/10)
```

- `decimalSum_add_carry` · line 863 · unverified · axioms unavailable

```lean
theorem decimalSum_add_carry (u v c : ℕ) (hc : c ≤ 1) :
    decimalSum (u+v+c) ≤ decimalSum u + decimalSum v + c
```

- `decimalSum_add` · line 878 · unverified · axioms unavailable

```lean
theorem decimalSum_add (u v : ℕ) : decimalSum (u+v) ≤ decimalSum u + decimalSum v
```

- `sum_of_digits` · line 881 · unverified · axioms unavailable

```lean
theorem sum_of_digits (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    decimalSum (Nat.ofDigits 10 ds) = ds.sum
```

- `decimalSum_split` · line 892 · unverified · axioms unavailable

```lean
theorem decimalSum_split (n k : ℕ) :
    decimalSum (n%10^k) + decimalSum (n/10^k) = decimalSum n
```

- `folded_sum_le` · line 903 · unverified · axioms unavailable

```lean
theorem folded_sum_le (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    decimalSum (positiveResidue n (10^k-1)) ≤ decimalSum n
```

- `denominator_decomposition` · line 948 · unverified · axioms unavailable

```lean
theorem denominator_decomposition (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod =
      2^(total delta ds) * 10^(total fives ds) * 3^(total threes ds) * 7^(total sevens ds)
```

- `fixed_proxy` · line 965 · unverified · axioms unavailable

```lean
theorem fixed_proxy {n : ℕ} (hn : a n = n) :
    let ds
```

- `fixed_folded` · line 986 · unverified · axioms unavailable

```lean
theorem fixed_folded {n : ℕ} (hn : a n = n) (k : ℕ) (hk : 0 < k) :
    let ds
```

- `signature_bounds` · line 998 · unverified · axioms unavailable

```lean
theorem signature_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    4*total delta ds ≤ 3*ds.sum ∧
    9*total threes ds ≤ 4*ds.sum ∧ 7*total sevens ds ≤ ds.sum ∧
    total threes ds ≤ total delta ds ∧ 2*total sevens ds ≤ total threes ds ∧
    3*total sevens ds ≤ total delta ds
```

- `charge_eq` · line 1024 · unverified · axioms unavailable

```lean
theorem charge_eq (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    total charge ds = total (weight 16) ds
```

- `charge_bounds` · line 1029 · unverified · axioms unavailable

```lean
theorem charge_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    12*total delta ds ≤ total charge ds ∧ 22*total threes ds ≤ total charge ds ∧
    74*total sevens ds ≤ total charge ds ∧
    8*total delta ds+9*total threes ds+7*total sevens ds ≤ total charge ds
```

- `total_shift` · line 1044 · unverified · axioms unavailable

```lean
theorem total_shift (f : ℕ → ℕ) (hf : f 0 = 0) (m t : ℕ) :
    total f (Nat.digits 10 (10^t*m)) = total f (Nat.digits 10 m)
```

- `scaled_candidate` · line 1050 · unverified · axioms unavailable

```lean
theorem scaled_candidate (n c H V X : ℕ) (hn : a n = n) :
    let ds
```

- `decimalTotal_step` · line 1078 · unverified · axioms unavailable

```lean
theorem decimalTotal_step (f : ℕ → ℕ) (hf : f 0 = 0) (n : ℕ) :
    decimalTotal f n = f (n%10) + decimalTotal f (n/10)
```

- `blockCharge_table` · line 1089 · unverified · axioms unavailable

```lean
theorem blockCharge_table : ∀ d : Fin 1000, blockCharge d.val =
    charge (d.val%10) + charge (d.val/10%10) + charge (d.val/100)
```

- `charge_step` · line 1092 · unverified · axioms unavailable

```lean
theorem charge_step (n : ℕ) :
    decimalTotal charge n = blockCharge (n%1000) + decimalTotal charge (n/1000)
```

- `exceedsCharge_sound` · line 1108 · unverified · axioms unavailable

```lean
theorem exceedsCharge_sound (k n b : ℕ) (hh : exceedsCharge k n b = true) :
    b < decimalTotal charge n
```

- `halfRows_sound` · line 1146 · unverified · axioms unavailable

```lean
theorem halfRows_sound {B u h v x : ℕ} (hc : halfRows B u = true)
    (hh : 12*h ≤ B) (hv : 22*v ≤ B) (hx : 74*x ≤ B)
    (hvh : v ≤ h) (hxv : 2*x ≤ v) (hxh : 3*x ≤ h) (hc' : 8*h+9*v+7*x ≤ B) :
    B < decimalTotal charge (u * 2^(B/12-h) * 3^(B/22-v) * 7^(B/74-x))
```

- `checkHalf_sound` · line 1159 · unverified · axioms unavailable

```lean
theorem checkHalf_sound (m t : ℕ) (hm : 0 < m)
    (hr : (Nat.digits 10 m).length ≤ 2*total nonzeroPlace (Nat.digits 10 m))
    (hn : a (10^t*m) = 10^t*m) (hs : 45 ≤ (Nat.digits 10 m).sum)
    (hc : checkHalf (Nat.digits 10 m).sum = true) : False
```

- `halfRows_intro` · line 1221 · unverified · axioms unavailable

```lean
theorem halfRows_intro (B u : ℕ) (h : ∀ x : Fin (B/74+1),
    (List.range (B/22+1)).all (fun v =>
      if v < 2*x.val then true else
        (List.range (B/12+1)).all fun h =>
          if h < v || h < 3*x.val || B < 8*h+9*v+7*x.val then true else
          exceedsCharge 12 (u*2^(B/12-h)*3^(B/22-v)*7^(B/74-x.val)) B) = true) :
    halfRows B u = true
```

- `build_half` · line 1229 · unverified · axioms unavailable

```lean
theorem build_half (s B u : ℕ) (hB : halfCap s = B)
    (hg : s.factorial % divisor s B = 0) (hu : s.factorial / divisor s B = u)
    (hr : halfRows B u = true) : checkHalf s = true
```

- `half_45` · line 1239 · unverified · axioms unavailable

```lean
private theorem half_45 : checkHalf 45 = true
```

- `half_48` · line 1245 · unverified · axioms unavailable

```lean
private theorem half_48 : checkHalf 48 = true
```

- `half_51` · line 1251 · unverified · axioms unavailable

```lean
private theorem half_51 : checkHalf 51 = true
```

- `half_54` · line 1257 · unverified · axioms unavailable

```lean
private theorem half_54 : checkHalf 54 = true
```

- `half_63` · line 1263 · unverified · axioms unavailable

```lean
private theorem half_63 : checkHalf 63 = true
```

- `half_72` · line 1269 · unverified · axioms unavailable

```lean
private theorem half_72 : checkHalf 72 = true
```

- `half_81` · line 1275 · unverified · axioms unavailable

```lean
private theorem half_81 : checkHalf 81 = true
```

- `half_90` · line 1281 · unverified · axioms unavailable

```lean
private theorem half_90 : checkHalf 90 = true
```

- `half_99` · line 1287 · unverified · axioms unavailable

```lean
private theorem half_99 : checkHalf 99 = true
```

- `half_108` · line 1293 · unverified · axioms unavailable

```lean
private theorem half_108 : checkHalf 108 = true
```

- `half_117` · line 1299 · unverified · axioms unavailable

```lean
private theorem half_117 : checkHalf 117 = true
```

- `half_126` · line 1305 · unverified · axioms unavailable

```lean
private theorem half_126 : checkHalf 126 = true
```

- `half_135` · line 1311 · unverified · axioms unavailable

```lean
private theorem half_135 : checkHalf 135 = true
```

- `half_144` · line 1317 · unverified · axioms unavailable

```lean
private theorem half_144 : checkHalf 144 = true
```

- `half_153` · line 1323 · unverified · axioms unavailable

```lean
private theorem half_153 : checkHalf 153 = true
```

- `half_162` · line 1329 · unverified · axioms unavailable

```lean
private theorem half_162 : checkHalf 162 = true
```

- `half_171` · line 1335 · unverified · axioms unavailable

```lean
private theorem half_171 : checkHalf 171 = true
```

- `half_180` · line 1341 · unverified · axioms unavailable

```lean
private theorem half_180 : checkHalf 180 = true
```

- `half_189` · line 1347 · unverified · axioms unavailable

```lean
private theorem half_189 : checkHalf 189 = true
```

- `half_198` · line 1353 · unverified · axioms unavailable

```lean
private theorem half_198 : checkHalf 198 = true
```

- `half_207` · line 1359 · unverified · axioms unavailable

```lean
private theorem half_207 : checkHalf 207 = true
```

- `half_216` · line 1365 · unverified · axioms unavailable

```lean
private theorem half_216 : checkHalf 216 = true
```

- `half_225` · line 1371 · unverified · axioms unavailable

```lean
private theorem half_225 : checkHalf 225 = true
```

- `half_234` · line 1377 · unverified · axioms unavailable

```lean
private theorem half_234 : checkHalf 234 = true
```

- `half_243` · line 1383 · unverified · axioms unavailable

```lean
private theorem half_243 : checkHalf 243 = true
```

- `half_252` · line 1389 · unverified · axioms unavailable

```lean
private theorem half_252 : checkHalf 252 = true
```

- `half_261` · line 1395 · unverified · axioms unavailable

```lean
private theorem half_261 : checkHalf 261 = true
```

- `half_270` · line 1401 · unverified · axioms unavailable

```lean
private theorem half_270 : checkHalf 270 = true
```

- `half_279` · line 1407 · unverified · axioms unavailable

```lean
private theorem half_279 : checkHalf 279 = true
```

- `half_288` · line 1413 · unverified · axioms unavailable

```lean
private theorem half_288 : checkHalf 288 = true
```

- `half_297` · line 1419 · unverified · axioms unavailable

```lean
private theorem half_297 : checkHalf 297 = true
```

- `half_306` · line 1425 · unverified · axioms unavailable

```lean
private theorem half_306 : checkHalf 306 = true
```

- `half_315` · line 1431 · unverified · axioms unavailable

```lean
private theorem half_315 : checkHalf 315 = true
```

- `half_324` · line 1437 · unverified · axioms unavailable

```lean
private theorem half_324 : checkHalf 324 = true
```

- `half_333` · line 1443 · unverified · axioms unavailable

```lean
private theorem half_333 : checkHalf 333 = true
```

- `half_342` · line 1449 · unverified · axioms unavailable

```lean
private theorem half_342 : checkHalf 342 = true
```

- `half_351` · line 1455 · unverified · axioms unavailable

```lean
private theorem half_351 : checkHalf 351 = true
```

- `half_360` · line 1461 · unverified · axioms unavailable

```lean
private theorem half_360 : checkHalf 360 = true
```

- `half_369` · line 1467 · unverified · axioms unavailable

```lean
private theorem half_369 : checkHalf 369 = true
```

- `half_378` · line 1473 · unverified · axioms unavailable

```lean
private theorem half_378 : checkHalf 378 = true
```

- `half_387` · line 1479 · unverified · axioms unavailable

```lean
private theorem half_387 : checkHalf 387 = true
```

- `half_396` · line 1485 · unverified · axioms unavailable

```lean
private theorem half_396 : checkHalf 396 = true
```

- `half_405` · line 1491 · unverified · axioms unavailable

```lean
private theorem half_405 : checkHalf 405 = true
```

- `half_414` · line 1497 · unverified · axioms unavailable

```lean
private theorem half_414 : checkHalf 414 = true
```

- `half_423` · line 1503 · unverified · axioms unavailable

```lean
private theorem half_423 : checkHalf 423 = true
```

- `half_432` · line 1509 · unverified · axioms unavailable

```lean
private theorem half_432 : checkHalf 432 = true
```

- `half_441` · line 1515 · unverified · axioms unavailable

```lean
private theorem half_441 : checkHalf 441 = true
```

- `half_450` · line 1521 · unverified · axioms unavailable

```lean
private theorem half_450 : checkHalf 450 = true
```

- `half_459` · line 1527 · unverified · axioms unavailable

```lean
private theorem half_459 : checkHalf 459 = true
```

- `half_468` · line 1533 · unverified · axioms unavailable

```lean
private theorem half_468 : checkHalf 468 = true
```

- `half_477` · line 1539 · unverified · axioms unavailable

```lean
private theorem half_477 : checkHalf 477 = true
```

- `checked_half_range` · line 1545 · unverified · axioms unavailable

```lean
theorem checked_half_range {s : ℕ} (hl : 45 ≤ s) (hu : s < 479) (h₃ : 3 ∣ s)
    (h₉ : 54 ≤ s → 9 ∣ s) : checkHalf s = true
```

- `half_nonzero` · line 1606 · unverified · axioms unavailable

```lean
theorem half_nonzero (m t : ℕ) (hm : 0 < m)
    (hr : (Nat.digits 10 m).length ≤ 2*total nonzeroPlace (Nat.digits 10 m))
    (hn : OMA.S_oeis_a384955.a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512
```

- `shifted_a` · line 1652 · unverified · axioms unavailable

```lean
theorem shifted_a (n t : ℕ) : a (10^t*n) = a n
```

- `shifted_signature` · line 1657 · unverified · axioms unavailable

```lean
theorem shifted_signature (n t : ℕ) : signature (10^t*n) = signature n
```

- `stripped_a` · line 1663 · unverified · axioms unavailable

```lean
theorem stripped_a (n : ℕ) : a (stripped n) = a n
```

- `stripped_signature` · line 1667 · unverified · axioms unavailable

```lean
theorem stripped_signature (n : ℕ) : signature (stripped n) = signature n
```

- `candidate_of_signature` · line 1671 · unverified · axioms unavailable

```lean
theorem candidate_of_signature (n : ℕ) : candidate (signature n) = stripped (a n)
```

- `self_consistent_fixed` · line 1688 · unverified · axioms unavailable

```lean
theorem self_consistent_fixed {z : Signature} (hc : signature (candidate z) = z) :
    a (a (candidate z)) = a (candidate z)
```

- `signature_reformulation` · line 1696 · unverified · axioms unavailable

```lean
theorem signature_reformulation :
    (type_of% @OMA.S_oeis_a384955.main) ↔
    ∀ z : Signature, signature (candidate z) = z → candidate z = 1 ∨ candidate z = 1512
```

- `self_pow_bound` · line 1727 · unverified · axioms unavailable

```lean
theorem self_pow_bound (s : ℕ) : s^s ≤ 4^s*s.factorial
```

- `many_internal_zeros` · line 1735 · unverified · axioms unavailable

```lean
theorem many_internal_zeros (m t : ℕ) (hm : 0 < m) (hn : a (10^t*m) = 10^t*m) :
    let ds
```

- `arbitrarily_sparse` · line 1761 · unverified · axioms unavailable

```lean
theorem arbitrarily_sparse (m t k : ℕ) (hm : 0 < m) (hn : a (10^t*m) = 10^t*m)
    (hs : 10^(k+3) ≤ (Nat.digits 10 m).sum) :
    k*(Nat.digits 10 m).sum < (Nat.digits 10 m).count 0
```

- `factorial_ninth` · line 1774 · unverified · axioms unavailable

```lean
theorem factorial_ninth (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod^9 ≤ (Nat.factorial 9)^ds.sum
```

- `fixed_magnitude` · line 1784 · unverified · axioms unavailable

```lean
theorem fixed_magnitude {n : ℕ} (hn : a n = n) :
    let s
```

- `growing_factorial_ratio` · line 1797 · unverified · axioms unavailable

```lean
theorem growing_factorial_ratio (C k s : ℕ) (hk : 0 < k) (hs : 9*k ≤ s)
    (hC : C*(Nat.factorial 9)^k ≤ (9*k).factorial) :
    C^9*(Nat.factorial 9)^s ≤ s.factorial^9
```

- `magnitude_from_sum` · line 1813 · unverified · axioms unavailable

```lean
theorem magnitude_from_sum {n : ℕ} (hn : a n = n) (k : ℕ) (hk : 0 < k)
    (hs : 9*k ≤ (Nat.digits 10 n).sum) :
    (9*k).factorial/(Nat.factorial 9)^k ≤ n
```

- `fits_digits` · line 1831 · unverified · axioms unavailable

```lean
theorem fits_digits (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    fit ds.sum (total delta ds) (total threes ds) (total sevens ds)
```

- `chunk_sum_step` · line 1846 · unverified · axioms unavailable

```lean
theorem chunk_sum_step (n : ℕ) : decimalSum n = chunkSum (n%1000) + decimalSum (n/1000)
```

- `exceedsSum_sound` · line 1858 · unverified · axioms unavailable

```lean
theorem exceedsSum_sound (k n s : ℕ) (h : exceedsSum k n s = true) : s < decimalSum n
```

- `doubleSweep_sound` · line 1873 · unverified · axioms unavailable

```lean
theorem doubleSweep_sound (s k n j : ℕ) (hj : j < k) (hc : doubleSweep s k n = true) :
    s < decimalSum (n*2^j)
```

- `fit_interval` · line 1891 · unverified · axioms unavailable

```lean
theorem fit_interval {s h v x : ℕ} (hf : fit s h v x) (_hh : 4*h ≤ 3*s) :
    lowerH s v x ≤ h ∧ h ≤ upperH s v x
```

- `boxTable_sound` · line 1907 · unverified · axioms unavailable

```lean
theorem boxTable_sound {s u h v x : ℕ} (hc : boxTable s u = true)
    (hh : 4*h ≤ 3*s) (hv : 9*v ≤ 4*s) (hx : 7*x ≤ s) (hf : fit s h v x) :
    s < decimalSum (u*2^(3*s/4-h)*3^(4*s/9-v)*7^(s/7-x))
```

- `elimination` · line 1924 · unverified · axioms unavailable

```lean
theorem elimination (s c u : ℕ)
    (he : u * (10^c*2^(3*s/4)*3^(4*s/9)*7^(s/7)) = s.factorial)
    (ht : boxTable s u = true) : excluded s
```

- `boxFromGroups` · line 1958 · unverified · axioms unavailable

```lean
theorem boxFromGroups (s u w g : ℕ) (hw : 0 < w) (hc : 4*s/9 < w*g)
    (h : ∀ x : Fin (s/7+1), ∀ k : Fin g, boxGroup s u x.val w k.val = true) :
    boxTable s u = true
```

- `exclude_45` · line 1979 · unverified · axioms unavailable

```lean
theorem exclude_45 : excluded 45
```

- `exclude_48` · line 1985 · unverified · axioms unavailable

```lean
theorem exclude_48 : excluded 48
```

- `exclude_51` · line 1991 · unverified · axioms unavailable

```lean
theorem exclude_51 : excluded 51
```

- `exclude_54` · line 1997 · unverified · axioms unavailable

```lean
theorem exclude_54 : excluded 54
```

- `exclude_63` · line 2003 · unverified · axioms unavailable

```lean
theorem exclude_63 : excluded 63
```

- `exclude_72` · line 2009 · unverified · axioms unavailable

```lean
theorem exclude_72 : excluded 72
```

- `exclude_81` · line 2015 · unverified · axioms unavailable

```lean
theorem exclude_81 : excluded 81
```

- `exclude_90` · line 2021 · unverified · axioms unavailable

```lean
theorem exclude_90 : excluded 90
```

- `exclude_99` · line 2034 · unverified · axioms unavailable

```lean
theorem exclude_99 : excluded 99
```

- `exclude_108` · line 2040 · unverified · axioms unavailable

```lean
theorem exclude_108 : excluded 108
```

- `exclude_117` · line 2046 · unverified · axioms unavailable

```lean
theorem exclude_117 : excluded 117
```

- `exclude_126` · line 2052 · unverified · axioms unavailable

```lean
theorem exclude_126 : excluded 126
```

- `exclude_135` · line 2058 · unverified · axioms unavailable

```lean
theorem exclude_135 : excluded 135
```

- `exclude_144` · line 2064 · unverified · axioms unavailable

```lean
theorem exclude_144 : excluded 144
```

- `exclude_153` · line 2070 · unverified · axioms unavailable

```lean
theorem exclude_153 : excluded 153
```

- `exclude_162` · line 2076 · unverified · axioms unavailable

```lean
theorem exclude_162 : excluded 162
```

- `exclude_171` · line 2082 · unverified · axioms unavailable

```lean
theorem exclude_171 : excluded 171
```

- `exclude_180` · line 2088 · unverified · axioms unavailable

```lean
theorem exclude_180 : excluded 180
```

- `exclude_189` · line 2101 · unverified · axioms unavailable

```lean
theorem exclude_189 : excluded 189
```

- `exclude_198` · line 2107 · unverified · axioms unavailable

```lean
theorem exclude_198 : excluded 198
```

- `exclude_207` · line 2113 · unverified · axioms unavailable

```lean
theorem exclude_207 : excluded 207
```

- `exclude_216` · line 2119 · unverified · axioms unavailable

```lean
theorem exclude_216 : excluded 216
```

- `exclude_225` · line 2125 · unverified · axioms unavailable

```lean
theorem exclude_225 : excluded 225
```

- `exclude_234` · line 2131 · unverified · axioms unavailable

```lean
theorem exclude_234 : excluded 234
```

- `exclude_243` · line 2137 · unverified · axioms unavailable

```lean
theorem exclude_243 : excluded 243
```

- `exclude_252` · line 2143 · unverified · axioms unavailable

```lean
theorem exclude_252 : excluded 252
```

- `exclude_261` · line 2149 · unverified · axioms unavailable

```lean
theorem exclude_261 : excluded 261
```

- `exclude_270` · line 2155 · unverified · axioms unavailable

```lean
theorem exclude_270 : excluded 270
```

- `named_fixed` · line 2167 · unverified · axioms unavailable

```lean
theorem named_fixed {n : ℕ} (h : n = 1 ∨ n = 1512) : a n = n
```

- `fixed_no_internal_zeros` · line 2170 · unverified · axioms unavailable

```lean
theorem fixed_no_internal_zeros (m t : ℕ) (hm : 0 < m) (hz : 0 ∉ Nat.digits 10 m) :
    a (10^t*m) = 10^t*m ↔ 10^t*m = 1 ∨ 10^t*m = 1512
```

- `fixed_odd_without_four_eight` · line 2175 · unverified · axioms unavailable

```lean
theorem fixed_odd_without_four_eight (m t : ℕ) (hm : 0 < m) (hodd : ¬ 2 ∣ m)
    (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m) :
    a (10^t*m) = 10^t*m ↔ 10^t*m = 1 ∨ 10^t*m = 1512
```

- `fixed_injective` · line 2187 · unverified · axioms unavailable

```lean
theorem fixed_injective {n m : ℕ} (hn : a n = n) (hm : a m = m)
    (he : signature n = signature m) : n = m
```

- `sum_le_length` · line 2194 · unverified · axioms unavailable

```lean
theorem sum_le_length (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) : ds.sum ≤ 9*ds.length
```

- `signature_digit_bound` · line 2203 · unverified · axioms unavailable

```lean
theorem signature_digit_bound (n L : ℕ) (hn : n < 10^L) :
    let z
```

- `fixed_count_bound` · line 2216 · unverified · axioms unavailable

```lean
theorem fixed_count_bound (L : ℕ) : Fintype.card (FixedBelow L) ≤ (9*L+1)^4
```

- `fixed_through_180` · line 2246 · unverified · axioms unavailable

```lean
theorem fixed_through_180 {n : ℕ} (hn : a n = n) (hs : decimalSum n ≤ 180) : n = 1 ∨ n = 1512
```

- `fixed_below_ten_pow_232` · line 2283 · unverified · axioms unavailable

```lean
theorem fixed_below_ten_pow_232 {n : ℕ} (hn : a n = n) (hlen : n < 10^232) : n = 1 ∨ n = 1512
```

- `fixed_through_270` · line 2300 · unverified · axioms unavailable

```lean
theorem fixed_through_270 {n : ℕ} (hn : a n = n) (hs : decimalSum n ≤ 270) : n = 1 ∨ n = 1512
```

- `fixed_below_ten_pow_390` · line 2347 · unverified · axioms unavailable

```lean
theorem fixed_below_ten_pow_390 {n : ℕ} (hn : a n = n) (hlen : n < 10^390) : n = 1 ∨ n = 1512
```

- `penalty_balance` · line 2364 · unverified · axioms unavailable

```lean
theorem penalty_balance (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    total penalty ds + 4*(ds.map Nat.factorial).prod.factorization 2 =
      3*ds.sum + 4*(ds.map Nat.factorial).prod.factorization 5
```

- `exact_balance` · line 2378 · unverified · axioms unavailable

```lean
theorem exact_balance {m t : ℕ} (hm : 0 < m) (hn : a (10^t*m) = 10^t*m) :
    let ds
```

- `penalty_of_odd` · line 2405 · unverified · axioms unavailable

```lean
theorem penalty_of_odd (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) (ho : ds.sum%2 = 1) :
    3 ≤ total penalty ds
```

- `odd_even_sum_balance` · line 2420 · unverified · axioms unavailable

```lean
theorem odd_even_sum_balance {m t : ℕ} (ho : m%2 = 1) (hn : a (10^t*m) = 10^t*m)
    (hs : 2 ∣ decimalSum m) :
    6 + (Nat.digits 5 (decimalSum m)).sum ≤ 4*(Nat.digits 2 (decimalSum m)).sum
```

- `base_sum_positive` · line 2443 · unverified · axioms unavailable

```lean
theorem base_sum_positive {b s : ℕ} (hs : 0 < s) : 0 < (Nat.digits b s).sum
```

- `odd_sparse_binary` · line 2452 · unverified · axioms unavailable

```lean
theorem odd_sparse_binary {m t : ℕ} (ho : m%2 = 1) (hn : a (10^t*m) = 10^t*m)
    (hs : 4 ∣ decimalSum m) (hpos : 0 < decimalSum m) :
    3 ≤ (Nat.digits 2 (decimalSum m)).sum
```

- `no_odd_nine_times_power` · line 2461 · unverified · axioms unavailable

```lean
theorem no_odd_nine_times_power {m t k : ℕ} (ho : m%2 = 1)
    (hs : decimalSum m = 2^(k+2)*9) : a (10^t*m) ≠ 10^t*m
```

- `binary_sum_twenty_four` · line 2475 · unverified · axioms unavailable

```lean
theorem binary_sum_twenty_four (s : ℕ) (hs : 180 ≤ s) : 24*(Nat.digits 2 s).sum < s
```

- `binary_valuation_without_four_eight` · line 2485 · unverified · axioms unavailable

```lean
theorem binary_valuation_without_four_eight {m t : ℕ} (hm : 0 < m) (hn : a (10^t*m) = 10^t*m)
    (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m) (hs : 180 ≤ decimalSum m) :
    decimalSum m < 24*m.factorization 2
```

- `forced_suffix` · line 2495 · unverified · axioms unavailable

```lean
theorem forced_suffix {m j : ℕ} (hm : 0 < m) (hu : ¬10 ∣ m) (hj : 0 < j)
    (he : j ≤ m.factorization 2) : 2^j ≤ m % 10^j
```

- `forced_suffix_without_four_eight` · line 2505 · unverified · axioms unavailable

```lean
theorem forced_suffix_without_four_eight {m t j : ℕ} (hm : 0 < m) (hu : ¬10 ∣ m)
    (hn : a (10^t*m) = 10^t*m) (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m)
    (hs : 180 ≤ decimalSum m) (hj : 0 < j) (hj' : 24*j ≤ decimalSum m) : 2^j ≤ m%10^j
```

- `even_alphabet` · line 2511 · unverified · axioms unavailable

```lean
theorem even_alphabet {m t : ℕ} (hm : 0 < m) (hu : ¬10 ∣ m)
    (hd : ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 2 ∨ d = 6)
    (hn : a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512
```

- `complement_stats` · line 2541 · unverified · axioms unavailable

```lean
theorem complement_stats (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    ds.sum + (complementDigits ds).sum = 45*ds.length ∧
    factorialProduct ds * factorialProduct (complementDigits ds) =
      (factorialProduct (List.range 10))^ds.length
```

- `all_suffixes` · line 2565 · unverified · axioms unavailable

```lean
theorem all_suffixes (k r bound : ℕ) (hr : r < 10^k) :
    ∃ m, bound < m ∧ m%10^k = r ∧ decimalSum m = 45*k+9 ∧ a m = commonValue k
```

- `commonValue_positive` · line 2617 · unverified · axioms unavailable

```lean
theorem commonValue_positive (k : ℕ) : 0 < commonValue k
```

- `arbitrarily_close_suffix` · line 2623 · unverified · axioms unavailable

```lean
theorem arbitrarily_close_suffix (k bound : ℕ) (hk : 0 < k) :
    ∃ n t m u, n = 10^t*m ∧ a n = 10^t*u ∧ ¬10 ∣ m ∧ ¬10 ∣ u ∧
      u%10^k = m%10^k ∧ decimalSum n = 45*k+9 ∧ bound < n ∧ a n < n
```

- `commonValue_dvd` · line 2653 · unverified · axioms unavailable

```lean
theorem commonValue_dvd (k : ℕ) : commonValue k ∣ (45*k+9).factorial
```

- `large_balanced` · line 2660 · unverified · axioms unavailable

```lean
theorem large_balanced (k : ℕ) (hk : 100 ≤ k) :
    20*k+2 < (Nat.digits 10 (stripped (commonValue (2*k)))).length
```

- `complement_length` · line 2696 · unverified · axioms unavailable

```lean
theorem complement_length (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (complementDigits ds).length = 9*ds.length
```

- `balanced_middle` · line 2711 · unverified · axioms unavailable

```lean
theorem balanced_middle (k u : ℕ) (hk : 0 < k)
    (hl : 20*k+2 ≤ (Nat.digits 10 u).length) :
    ∃ m, m ≠ u ∧ sameEnds k u m ∧ decimalSum m = 45*(2*k)+9 ∧ a m = commonValue (2*k)
```

- `nonfixed_matching_ends` · line 2801 · unverified · axioms unavailable

```lean
theorem nonfixed_matching_ends (k : ℕ) (hk : 100 ≤ k) :
    ∃ m, let u
```

- `doubled_sum` · line 2818 · unverified · axioms unavailable

```lean
theorem doubled_sum (n c : ℕ) (hc : c ≤ 1) :
    decimalSum (2*n+c) + 9*decimalTotal fives n = 2*decimalSum n+c
```

- `quintuple_sum` · line 2836 · unverified · axioms unavailable

```lean
theorem quintuple_sum (n c : ℕ) (hc : c ≤ 4) :
    2*decimalSum (5*n+c) = decimalSum n+9*decimalTotal oddDigit n+2*c
```

- `valuation_fives` · line 2852 · unverified · axioms unavailable

```lean
theorem valuation_fives (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (factorialProduct ds).factorization 5 = total fives ds
```

- `fixed_doubled_sum` · line 2865 · unverified · axioms unavailable

```lean
theorem fixed_doubled_sum {n : ℕ} (hn : a n = n) :
    4*decimalSum (2*n) + decimalSum n =
      9*(Nat.digits 5 (decimalSum n)).sum + 36*n.factorization 5
```

- `nine_ones_drop` · line 2884 · unverified · axioms unavailable

```lean
theorem nine_ones_drop : decimalSum (144 : ℕ).factorial = 1017 ∧
    decimalSum (153 : ℕ).factorial = 999
```

- `twenty_bounds` · line 2893 · unverified · axioms unavailable

```lean
theorem twenty_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    let W
```

- `chargeSweep_sound` · line 2912 · unverified · axioms unavailable

```lean
theorem chargeSweep_sound {B k n j : ℕ} (hj : j < k) (hc : chargeSweep B k n = true) :
    B < decimalTotal charge (n*2^j)
```

- `twentyTable_sound` · line 2933 · unverified · axioms unavailable

```lean
theorem twentyTable_sound {B u h v x : ℕ} (hc : twentyTable B u)
    (hh : 16*h ≤ B) (hv : 30*v ≤ B) (hx : 98*x ≤ B)
    (hc' : 12*h+12*v+3*x ≤ B) (hvx : v+x ≤ h) (h3x : 3*x ≤ h) (h2x : 2*x ≤ v) :
    B < decimalTotal charge (u*2^(B/16-h)*3^(B/30-v)*7^(B/98-x))
```

- `twentyElim` · line 2956 · unverified · axioms unavailable

```lean
theorem twentyElim (s c B u : ℕ) (hcap : 20*s+8*(s/4) ≤ 8*Nat.log 10 s.factorial+B+1)
    (he : u*(10^c*2^(B/16)*3^(B/30)*7^(B/98))=s.factorial) (hc : twentyTable B u) :
    tooDense s
```

- `twentyTail` · line 2993 · unverified · axioms unavailable

```lean
theorem twentyTail {s : ℕ} (hs : 1530 ≤ s) : (5*s+1)/2+s/4 ≤ Nat.log 10 s.factorial
```

- `two_fifths_from` · line 3020 · unverified · axioms unavailable

```lean
theorem two_fifths_from
    (hsmall : ∀ {n : ℕ}, a n = n → decimalSum n ≤ 270 → n = 1 ∨ n = 1512)
    (hcert : ∀ i, 31 ≤ i → i ≤ 169 → tooDense (9*i))
    (m t : ℕ) (hm : 0 < m)
    (hr : 2*(Nat.digits 10 m).length ≤ 5*total nonzeroPlace (Nat.digits 10 m))
    (hn : a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512
```

- `twenty_333` · line 3051 · unverified · axioms unavailable

```lean
theorem twenty_333 : tooDense 333
```

- `twenty_342` · line 3059 · unverified · axioms unavailable

```lean
theorem twenty_342 : tooDense 342
```

- `twenty_387` · line 3067 · unverified · axioms unavailable

```lean
theorem twenty_387 : tooDense 387
```

- `twenty_441` · line 3075 · unverified · axioms unavailable

```lean
theorem twenty_441 : tooDense 441
```

- `twenty_513` · line 3083 · unverified · axioms unavailable

```lean
theorem twenty_513 : tooDense 513
```

- `twenty_540` · line 3091 · unverified · axioms unavailable

```lean
theorem twenty_540 : tooDense 540
```

- `twenty_621` · line 3099 · unverified · axioms unavailable

```lean
theorem twenty_621 : tooDense 621
```

- `twenty_684` · line 3107 · unverified · axioms unavailable

```lean
theorem twenty_684 : tooDense 684
```

- `twenty_711` · line 3115 · unverified · axioms unavailable

```lean
theorem twenty_711 : tooDense 711
```

- `twenty_765` · line 3123 · unverified · axioms unavailable

```lean
theorem twenty_765 : tooDense 765
```

- `twenty_882` · line 3131 · unverified · axioms unavailable

```lean
theorem twenty_882 : tooDense 882
```

- `twenty_891` · line 3139 · unverified · axioms unavailable

```lean
theorem twenty_891 : tooDense 891
```

- `twenty_963` · line 3147 · unverified · axioms unavailable

```lean
theorem twenty_963 : tooDense 963
```

- `twenty_990` · line 3155 · unverified · axioms unavailable

```lean
theorem twenty_990 : tooDense 990
```

- `twenty_1071` · line 3163 · unverified · axioms unavailable

```lean
theorem twenty_1071 : tooDense 1071
```

- `twenty_1107` · line 3171 · unverified · axioms unavailable

```lean
theorem twenty_1107 : tooDense 1107
```

- `twenty_1152` · line 3179 · unverified · axioms unavailable

```lean
theorem twenty_1152 : tooDense 1152
```

- `twenty_1233` · line 3187 · unverified · axioms unavailable

```lean
theorem twenty_1233 : tooDense 1233
```

- `twenty_1278` · line 3195 · unverified · axioms unavailable

```lean
theorem twenty_1278 : tooDense 1278
```

- `twenty_1314` · line 3203 · unverified · axioms unavailable

```lean
theorem twenty_1314 : tooDense 1314
```

- `twenty_1386` · line 3211 · unverified · axioms unavailable

```lean
theorem twenty_1386 : tooDense 1386
```

- `twenty_1422` · line 3219 · unverified · axioms unavailable

```lean
theorem twenty_1422 : tooDense 1422
```

- `twenty_1521` · line 3227 · unverified · axioms unavailable

```lean
theorem twenty_1521 : tooDense 1521
```

- `twenty_423` · line 3242 · unverified · axioms unavailable

```lean
theorem twenty_423 : tooDense 423
```

- `twenty_450` · line 3250 · unverified · axioms unavailable

```lean
theorem twenty_450 : tooDense 450
```

- `twenty_531` · line 3258 · unverified · axioms unavailable

```lean
theorem twenty_531 : tooDense 531
```

- `twenty_576` · line 3266 · unverified · axioms unavailable

```lean
theorem twenty_576 : tooDense 576
```

- `twenty_630` · line 3274 · unverified · axioms unavailable

```lean
theorem twenty_630 : tooDense 630
```

- `twenty_666` · line 3282 · unverified · axioms unavailable

```lean
theorem twenty_666 : tooDense 666
```

- `twenty_756` · line 3290 · unverified · axioms unavailable

```lean
theorem twenty_756 : tooDense 756
```

- `twenty_774` · line 3298 · unverified · axioms unavailable

```lean
theorem twenty_774 : tooDense 774
```

- `twenty_819` · line 3306 · unverified · axioms unavailable

```lean
theorem twenty_819 : tooDense 819
```

- `twenty_828` · line 3314 · unverified · axioms unavailable

```lean
theorem twenty_828 : tooDense 828
```

- `twenty_855` · line 3322 · unverified · axioms unavailable

```lean
theorem twenty_855 : tooDense 855
```

- `twenty_909` · line 3330 · unverified · axioms unavailable

```lean
theorem twenty_909 : tooDense 909
```

- `twenty_936` · line 3338 · unverified · axioms unavailable

```lean
theorem twenty_936 : tooDense 936
```

- `twenty_1026` · line 3346 · unverified · axioms unavailable

```lean
theorem twenty_1026 : tooDense 1026
```

- `twenty_1035` · line 3354 · unverified · axioms unavailable

```lean
theorem twenty_1035 : tooDense 1035
```

- `twenty_1134` · line 3362 · unverified · axioms unavailable

```lean
theorem twenty_1134 : tooDense 1134
```

- `twenty_1143` · line 3370 · unverified · axioms unavailable

```lean
theorem twenty_1143 : tooDense 1143
```

- `twenty_1242` · line 3378 · unverified · axioms unavailable

```lean
theorem twenty_1242 : tooDense 1242
```

- `twenty_1251` · line 3386 · unverified · axioms unavailable

```lean
theorem twenty_1251 : tooDense 1251
```

- `twenty_1350` · line 3394 · unverified · axioms unavailable

```lean
theorem twenty_1350 : tooDense 1350
```

- `twenty_1359` · line 3402 · unverified · axioms unavailable

```lean
theorem twenty_1359 : tooDense 1359
```

- `twenty_1476` · line 3410 · unverified · axioms unavailable

```lean
theorem twenty_1476 : tooDense 1476
```

- `twenty_1494` · line 3418 · unverified · axioms unavailable

```lean
theorem twenty_1494 : tooDense 1494
```

- `twenty_315` · line 3433 · unverified · axioms unavailable

```lean
theorem twenty_315 : tooDense 315
```

- `twenty_360` · line 3441 · unverified · axioms unavailable

```lean
theorem twenty_360 : tooDense 360
```

- `twenty_432` · line 3449 · unverified · axioms unavailable

```lean
theorem twenty_432 : tooDense 432
```

- `twenty_468` · line 3457 · unverified · axioms unavailable

```lean
theorem twenty_468 : tooDense 468
```

- `twenty_495` · line 3465 · unverified · axioms unavailable

```lean
theorem twenty_495 : tooDense 495
```

- `twenty_549` · line 3473 · unverified · axioms unavailable

```lean
theorem twenty_549 : tooDense 549
```

- `twenty_558` · line 3481 · unverified · axioms unavailable

```lean
theorem twenty_558 : tooDense 558
```

- `twenty_702` · line 3489 · unverified · axioms unavailable

```lean
theorem twenty_702 : tooDense 702
```

- `twenty_747` · line 3497 · unverified · axioms unavailable

```lean
theorem twenty_747 : tooDense 747
```

- `twenty_792` · line 3505 · unverified · axioms unavailable

```lean
theorem twenty_792 : tooDense 792
```

- `twenty_864` · line 3513 · unverified · axioms unavailable

```lean
theorem twenty_864 : tooDense 864
```

- `twenty_918` · line 3521 · unverified · axioms unavailable

```lean
theorem twenty_918 : tooDense 918
```

- `twenty_927` · line 3529 · unverified · axioms unavailable

```lean
theorem twenty_927 : tooDense 927
```

- `twenty_1017` · line 3537 · unverified · axioms unavailable

```lean
theorem twenty_1017 : tooDense 1017
```

- `twenty_1053` · line 3545 · unverified · axioms unavailable

```lean
theorem twenty_1053 : tooDense 1053
```

- `twenty_1116` · line 3553 · unverified · axioms unavailable

```lean
theorem twenty_1116 : tooDense 1116
```

- `twenty_1170` · line 3561 · unverified · axioms unavailable

```lean
theorem twenty_1170 : tooDense 1170
```

- `twenty_1206` · line 3569 · unverified · axioms unavailable

```lean
theorem twenty_1206 : tooDense 1206
```

- `twenty_1269` · line 3577 · unverified · axioms unavailable

```lean
theorem twenty_1269 : tooDense 1269
```

- `twenty_1341` · line 3585 · unverified · axioms unavailable

```lean
theorem twenty_1341 : tooDense 1341
```

- `twenty_1368` · line 3593 · unverified · axioms unavailable

```lean
theorem twenty_1368 : tooDense 1368
```

- `twenty_1449` · line 3601 · unverified · axioms unavailable

```lean
theorem twenty_1449 : tooDense 1449
```

- `twenty_1485` · line 3609 · unverified · axioms unavailable

```lean
theorem twenty_1485 : tooDense 1485
```

- `twenty_279` · line 3624 · unverified · axioms unavailable

```lean
theorem twenty_279 : tooDense 279
```

- `twenty_306` · line 3632 · unverified · axioms unavailable

```lean
theorem twenty_306 : tooDense 306
```

- `twenty_351` · line 3640 · unverified · axioms unavailable

```lean
theorem twenty_351 : tooDense 351
```

- `twenty_369` · line 3648 · unverified · axioms unavailable

```lean
theorem twenty_369 : tooDense 369
```

- `twenty_396` · line 3656 · unverified · axioms unavailable

```lean
theorem twenty_396 : tooDense 396
```

- `twenty_459` · line 3664 · unverified · axioms unavailable

```lean
theorem twenty_459 : tooDense 459
```

- `twenty_477` · line 3672 · unverified · axioms unavailable

```lean
theorem twenty_477 : tooDense 477
```

- `twenty_486` · line 3680 · unverified · axioms unavailable

```lean
theorem twenty_486 : tooDense 486
```

- `twenty_567` · line 3688 · unverified · axioms unavailable

```lean
theorem twenty_567 : tooDense 567
```

- `twenty_594` · line 3696 · unverified · axioms unavailable

```lean
theorem twenty_594 : tooDense 594
```

- `twenty_720` · line 3704 · unverified · axioms unavailable

```lean
theorem twenty_720 : tooDense 720
```

- `twenty_846` · line 3712 · unverified · axioms unavailable

```lean
theorem twenty_846 : tooDense 846
```

- `twenty_945` · line 3720 · unverified · axioms unavailable

```lean
theorem twenty_945 : tooDense 945
```

- `twenty_1008` · line 3728 · unverified · axioms unavailable

```lean
theorem twenty_1008 : tooDense 1008
```

- `twenty_1062` · line 3736 · unverified · axioms unavailable

```lean
theorem twenty_1062 : tooDense 1062
```

- `twenty_1098` · line 3744 · unverified · axioms unavailable

```lean
theorem twenty_1098 : tooDense 1098
```

- `twenty_1179` · line 3752 · unverified · axioms unavailable

```lean
theorem twenty_1179 : tooDense 1179
```

- `twenty_1197` · line 3760 · unverified · axioms unavailable

```lean
theorem twenty_1197 : tooDense 1197
```

- `twenty_1296` · line 3768 · unverified · axioms unavailable

```lean
theorem twenty_1296 : tooDense 1296
```

- `twenty_1323` · line 3776 · unverified · axioms unavailable

```lean
theorem twenty_1323 : tooDense 1323
```

- `twenty_1377` · line 3784 · unverified · axioms unavailable

```lean
theorem twenty_1377 : tooDense 1377
```

- `twenty_1440` · line 3792 · unverified · axioms unavailable

```lean
theorem twenty_1440 : tooDense 1440
```

- `twenty_1458` · line 3800 · unverified · axioms unavailable

```lean
theorem twenty_1458 : tooDense 1458
```

- `twenty_288` · line 3815 · unverified · axioms unavailable

```lean
theorem twenty_288 : tooDense 288
```

- `twenty_297` · line 3823 · unverified · axioms unavailable

```lean
theorem twenty_297 : tooDense 297
```

- `twenty_324` · line 3831 · unverified · axioms unavailable

```lean
theorem twenty_324 : tooDense 324
```

- `twenty_414` · line 3839 · unverified · axioms unavailable

```lean
theorem twenty_414 : tooDense 414
```

- `twenty_585` · line 3847 · unverified · axioms unavailable

```lean
theorem twenty_585 : tooDense 585
```

- `twenty_612` · line 3855 · unverified · axioms unavailable

```lean
theorem twenty_612 : tooDense 612
```

- `twenty_639` · line 3863 · unverified · axioms unavailable

```lean
theorem twenty_639 : tooDense 639
```

- `twenty_648` · line 3871 · unverified · axioms unavailable

```lean
theorem twenty_648 : tooDense 648
```

- `twenty_675` · line 3879 · unverified · axioms unavailable

```lean
theorem twenty_675 : tooDense 675
```

- `twenty_738` · line 3887 · unverified · axioms unavailable

```lean
theorem twenty_738 : tooDense 738
```

- `twenty_783` · line 3895 · unverified · axioms unavailable

```lean
theorem twenty_783 : tooDense 783
```

- `twenty_801` · line 3903 · unverified · axioms unavailable

```lean
theorem twenty_801 : tooDense 801
```

- `twenty_972` · line 3911 · unverified · axioms unavailable

```lean
theorem twenty_972 : tooDense 972
```

- `twenty_981` · line 3919 · unverified · axioms unavailable

```lean
theorem twenty_981 : tooDense 981
```

- `twenty_1080` · line 3927 · unverified · axioms unavailable

```lean
theorem twenty_1080 : tooDense 1080
```

- `twenty_1089` · line 3935 · unverified · axioms unavailable

```lean
theorem twenty_1089 : tooDense 1089
```

- `twenty_1188` · line 3943 · unverified · axioms unavailable

```lean
theorem twenty_1188 : tooDense 1188
```

- `twenty_1215` · line 3951 · unverified · axioms unavailable

```lean
theorem twenty_1215 : tooDense 1215
```

- `twenty_1260` · line 3959 · unverified · axioms unavailable

```lean
theorem twenty_1260 : tooDense 1260
```

- `twenty_1332` · line 3967 · unverified · axioms unavailable

```lean
theorem twenty_1332 : tooDense 1332
```

- `twenty_1395` · line 3975 · unverified · axioms unavailable

```lean
theorem twenty_1395 : tooDense 1395
```

- `twenty_1413` · line 3983 · unverified · axioms unavailable

```lean
theorem twenty_1413 : tooDense 1413
```

- `twenty_1503` · line 3991 · unverified · axioms unavailable

```lean
theorem twenty_1503 : tooDense 1503
```

- `twenty_378` · line 4006 · unverified · axioms unavailable

```lean
theorem twenty_378 : tooDense 378
```

- `twenty_405` · line 4014 · unverified · axioms unavailable

```lean
theorem twenty_405 : tooDense 405
```

- `twenty_504` · line 4022 · unverified · axioms unavailable

```lean
theorem twenty_504 : tooDense 504
```

- `twenty_522` · line 4030 · unverified · axioms unavailable

```lean
theorem twenty_522 : tooDense 522
```

- `twenty_603` · line 4038 · unverified · axioms unavailable

```lean
theorem twenty_603 : tooDense 603
```

- `twenty_657` · line 4046 · unverified · axioms unavailable

```lean
theorem twenty_657 : tooDense 657
```

- `twenty_693` · line 4054 · unverified · axioms unavailable

```lean
theorem twenty_693 : tooDense 693
```

- `twenty_729` · line 4062 · unverified · axioms unavailable

```lean
theorem twenty_729 : tooDense 729
```

- `twenty_810` · line 4070 · unverified · axioms unavailable

```lean
theorem twenty_810 : tooDense 810
```

- `twenty_837` · line 4078 · unverified · axioms unavailable

```lean
theorem twenty_837 : tooDense 837
```

- `twenty_873` · line 4086 · unverified · axioms unavailable

```lean
theorem twenty_873 : tooDense 873
```

- `twenty_900` · line 4094 · unverified · axioms unavailable

```lean
theorem twenty_900 : tooDense 900
```

- `twenty_954` · line 4102 · unverified · axioms unavailable

```lean
theorem twenty_954 : tooDense 954
```

- `twenty_999` · line 4110 · unverified · axioms unavailable

```lean
theorem twenty_999 : tooDense 999
```

- `twenty_1044` · line 4118 · unverified · axioms unavailable

```lean
theorem twenty_1044 : tooDense 1044
```

- `twenty_1125` · line 4126 · unverified · axioms unavailable

```lean
theorem twenty_1125 : tooDense 1125
```

- `twenty_1161` · line 4134 · unverified · axioms unavailable

```lean
theorem twenty_1161 : tooDense 1161
```

- `twenty_1224` · line 4142 · unverified · axioms unavailable

```lean
theorem twenty_1224 : tooDense 1224
```

- `twenty_1287` · line 4150 · unverified · axioms unavailable

```lean
theorem twenty_1287 : tooDense 1287
```

- `twenty_1305` · line 4158 · unverified · axioms unavailable

```lean
theorem twenty_1305 : tooDense 1305
```

- `twenty_1404` · line 4166 · unverified · axioms unavailable

```lean
theorem twenty_1404 : tooDense 1404
```

- `twenty_1431` · line 4174 · unverified · axioms unavailable

```lean
theorem twenty_1431 : tooDense 1431
```

- `twenty_1467` · line 4182 · unverified · axioms unavailable

```lean
theorem twenty_1467 : tooDense 1467
```

- `twenty_1512` · line 4190 · unverified · axioms unavailable

```lean
theorem twenty_1512 : tooDense 1512
```

- `two_fifths_nonzero` · line 4204 · unverified · axioms unavailable

```lean
theorem two_fifths_nonzero (m t : ℕ) (hm : 0 < m)
    (hr : 2*(Nat.digits 10 m).length ≤ 5*total nonzeroPlace (Nat.digits 10 m))
    (hn : a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512
```

### [`Balance.lean`](lean/Balance.lean)

**verified (not standalone, imports `Half.lean`).**

- `OMA.DecimalMultinomial.penalty_balance` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.penalty_balance (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  OMA.DecimalMultinomial.total OMA.DecimalMultinomial.penalty ds +
      4 * (List.map Nat.factorial ds).prod.factorization 2 =
    3 * ds.sum + 4 * (List.map Nat.factorial ds).prod.factorization 5
```

- `OMA.DecimalMultinomial.exact_balance` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exact_balance {m t : ℕ} (hm : 0 < m) (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) :
  have ds := Nat.digits 10 m;
  have s := ds.sum;
  OMA.DecimalMultinomial.total OMA.DecimalMultinomial.penalty ds + (Nat.digits 5 s).sum + 4 * m.factorization 5 =
    4 * (Nat.digits 2 s).sum + 4 * m.factorization 2
```

- `OMA.DecimalMultinomial.penalty_of_odd` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.penalty_of_odd (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) (ho : ds.sum % 2 = 1) :
  3 ≤ OMA.DecimalMultinomial.total OMA.DecimalMultinomial.penalty ds
```

- `OMA.DecimalMultinomial.odd_even_sum_balance` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.odd_even_sum_balance {m t : ℕ} (ho : m % 2 = 1)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) (hs : 2 ∣ OMA.DecimalMultinomial.decimalSum m) :
  6 + (Nat.digits 5 (OMA.DecimalMultinomial.decimalSum m)).sum ≤
    4 * (Nat.digits 2 (OMA.DecimalMultinomial.decimalSum m)).sum
```

- `OMA.DecimalMultinomial.base_sum_positive` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.base_sum_positive {b s : ℕ} (hs : 0 < s) : 0 < (b.digits s).sum
```

- `OMA.DecimalMultinomial.odd_sparse_binary` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.odd_sparse_binary {m t : ℕ} (ho : m % 2 = 1)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) (hs : 4 ∣ OMA.DecimalMultinomial.decimalSum m)
  (hpos : 0 < OMA.DecimalMultinomial.decimalSum m) : 3 ≤ (Nat.digits 2 (OMA.DecimalMultinomial.decimalSum m)).sum
```

- `OMA.DecimalMultinomial.no_odd_nine_times_power` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.no_odd_nine_times_power {m t k : ℕ} (ho : m % 2 = 1)
  (hs : OMA.DecimalMultinomial.decimalSum m = 2 ^ (k + 2) * 9) : OMA.S_oeis_a384955.a (10 ^ t * m) ≠ 10 ^ t * m
```

### [`Bench.lean`](lean/Bench.lean)

**verified (not standalone, imports `Work.lean`).**

No named theorems or lemmas found.

### [`Box.lean`](lean/Box.lean)

**verified (not standalone, imports `Half.lean`).**

- `OMA.DecimalMultinomial.fits_digits` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fits_digits (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  OMA.DecimalMultinomial.fit ds.sum (OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds)
    (OMA.DecimalMultinomial.total OMA.DecimalMultinomial.threes ds)
    (OMA.DecimalMultinomial.total OMA.DecimalMultinomial.sevens ds)
```

- `OMA.DecimalMultinomial.chunk_sum_step` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.chunk_sum_step (n : ℕ) :
  OMA.DecimalMultinomial.decimalSum n =
    OMA.DecimalMultinomial.chunkSum (n % 1000) + OMA.DecimalMultinomial.decimalSum (n / 1000)
```

- `OMA.DecimalMultinomial.exceedsSum_sound` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exceedsSum_sound (k n s : ℕ) (h : OMA.DecimalMultinomial.exceedsSum k n s = true) :
  s < OMA.DecimalMultinomial.decimalSum n
```

- `OMA.DecimalMultinomial.doubleSweep_sound` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.doubleSweep_sound (s k n j : ℕ) (hj : j < k)
  (hc : OMA.DecimalMultinomial.doubleSweep s k n = true) : s < OMA.DecimalMultinomial.decimalSum (n * 2 ^ j)
```

- `OMA.DecimalMultinomial.fit_interval` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fit_interval {s h v x : ℕ} (hf : OMA.DecimalMultinomial.fit s h v x) (_hh : 4 * h ≤ 3 * s) :
  OMA.DecimalMultinomial.lowerH s v x ≤ h ∧ h ≤ OMA.DecimalMultinomial.upperH s v x
```

- `OMA.DecimalMultinomial.boxTable_sound` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.boxTable_sound {s u h v x : ℕ} (hc : OMA.DecimalMultinomial.boxTable s u = true)
  (hh : 4 * h ≤ 3 * s) (hv : 9 * v ≤ 4 * s) (hx : 7 * x ≤ s) (hf : OMA.DecimalMultinomial.fit s h v x) :
  s < OMA.DecimalMultinomial.decimalSum (u * 2 ^ (3 * s / 4 - h) * 3 ^ (4 * s / 9 - v) * 7 ^ (s / 7 - x))
```

- `OMA.DecimalMultinomial.elimination` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.elimination (s c u : ℕ)
  (he : u * (10 ^ c * 2 ^ (3 * s / 4) * 3 ^ (4 * s / 9) * 7 ^ (s / 7)) = s.factorial)
  (ht : OMA.DecimalMultinomial.boxTable s u = true) : OMA.DecimalMultinomial.excluded s
```

### [`BoxGroups.lean`](lean/BoxGroups.lean)

**verified (not standalone, imports `Box.lean`).**

- `OMA.DecimalMultinomial.boxFromGroups` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.boxFromGroups (s u w g : ℕ) (hw : 0 < w) (hc : 4 * s / 9 < w * g)
  (h : ∀ (x : Fin (s / 7 + 1)) (k : Fin g), OMA.DecimalMultinomial.boxGroup s u (↑x) w ↑k = true) :
  OMA.DecimalMultinomial.boxTable s u = true
```

### [`Boxes180.lean`](lean/Boxes180.lean)

**verified (not standalone, imports `Boxes90.lean`).**

- `OMA.DecimalMultinomial.exclude_99` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_99 : OMA.DecimalMultinomial.excluded 99
```

- `OMA.DecimalMultinomial.exclude_108` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_108 : OMA.DecimalMultinomial.excluded 108
```

- `OMA.DecimalMultinomial.exclude_117` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_117 : OMA.DecimalMultinomial.excluded 117
```

- `OMA.DecimalMultinomial.exclude_126` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_126 : OMA.DecimalMultinomial.excluded 126
```

- `OMA.DecimalMultinomial.exclude_135` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_135 : OMA.DecimalMultinomial.excluded 135
```

- `OMA.DecimalMultinomial.exclude_144` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_144 : OMA.DecimalMultinomial.excluded 144
```

- `OMA.DecimalMultinomial.exclude_153` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_153 : OMA.DecimalMultinomial.excluded 153
```

- `OMA.DecimalMultinomial.exclude_162` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_162 : OMA.DecimalMultinomial.excluded 162
```

- `OMA.DecimalMultinomial.exclude_171` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_171 : OMA.DecimalMultinomial.excluded 171
```

- `OMA.DecimalMultinomial.exclude_180` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_180 : OMA.DecimalMultinomial.excluded 180
```

### [`Boxes270.lean`](lean/unverified/Boxes270.lean)

**unverified (not standalone, imports `Boxes180.lean`) — fails.**

First error

> 20-minute limit reached

- `exclude_189` · line 8 · unverified · axioms unavailable

```lean
theorem exclude_189 : excluded 189
```

- `exclude_198` · line 14 · unverified · axioms unavailable

```lean
theorem exclude_198 : excluded 198
```

- `exclude_207` · line 20 · unverified · axioms unavailable

```lean
theorem exclude_207 : excluded 207
```

- `exclude_216` · line 26 · unverified · axioms unavailable

```lean
theorem exclude_216 : excluded 216
```

- `exclude_225` · line 32 · unverified · axioms unavailable

```lean
theorem exclude_225 : excluded 225
```

- `exclude_234` · line 38 · unverified · axioms unavailable

```lean
theorem exclude_234 : excluded 234
```

- `exclude_243` · line 44 · unverified · axioms unavailable

```lean
theorem exclude_243 : excluded 243
```

- `exclude_252` · line 50 · unverified · axioms unavailable

```lean
theorem exclude_252 : excluded 252
```

- `exclude_261` · line 56 · unverified · axioms unavailable

```lean
theorem exclude_261 : excluded 261
```

- `exclude_270` · line 62 · unverified · axioms unavailable

```lean
theorem exclude_270 : excluded 270
```

### [`Boxes90.lean`](lean/Boxes90.lean)

**verified (not standalone, imports `BoxGroups.lean`).**

- `OMA.DecimalMultinomial.exclude_45` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_45 : OMA.DecimalMultinomial.excluded 45
```

- `OMA.DecimalMultinomial.exclude_48` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_48 : OMA.DecimalMultinomial.excluded 48
```

- `OMA.DecimalMultinomial.exclude_51` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_51 : OMA.DecimalMultinomial.excluded 51
```

- `OMA.DecimalMultinomial.exclude_54` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_54 : OMA.DecimalMultinomial.excluded 54
```

- `OMA.DecimalMultinomial.exclude_63` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_63 : OMA.DecimalMultinomial.excluded 63
```

- `OMA.DecimalMultinomial.exclude_72` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_72 : OMA.DecimalMultinomial.excluded 72
```

- `OMA.DecimalMultinomial.exclude_81` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_81 : OMA.DecimalMultinomial.excluded 81
```

- `OMA.DecimalMultinomial.exclude_90` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exclude_90 : OMA.DecimalMultinomial.excluded 90
```

### [`Certified.lean`](lean/Certified.lean)

**verified (not standalone, imports `Work.lean`).**

- `OMA.DecimalMultinomial.split_check` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.split_check {test : ℕ → Bool} {k s q : ℕ}
  (h :
    ∀ (c : Fin (s / (k + 2) + 1)),
      OMA.DecimalMultinomial.allDenominators test k (s - ↑c * (k + 2)) (q * (k + 2).factorial ^ ↑c) = true) :
  OMA.DecimalMultinomial.allDenominators test (k + 1) s q = true
```

- `OMA.DecimalMultinomial.check_0` · line 14 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_0 : OMA.DecimalMultinomial.checkSum 0 = true
```

- `OMA.DecimalMultinomial.check_1` · line 16 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_1 : OMA.DecimalMultinomial.checkSum 1 = true
```

- `OMA.DecimalMultinomial.check_2` · line 18 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_2 : OMA.DecimalMultinomial.checkSum 2 = true
```

- `OMA.DecimalMultinomial.check_3` · line 20 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_3 : OMA.DecimalMultinomial.checkSum 3 = true
```

- `OMA.DecimalMultinomial.check_4` · line 22 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_4 : OMA.DecimalMultinomial.checkSum 4 = true
```

- `OMA.DecimalMultinomial.check_5` · line 24 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_5 : OMA.DecimalMultinomial.checkSum 5 = true
```

- `OMA.DecimalMultinomial.check_6` · line 26 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_6 : OMA.DecimalMultinomial.checkSum 6 = true
```

- `OMA.DecimalMultinomial.check_7` · line 28 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_7 : OMA.DecimalMultinomial.checkSum 7 = true
```

- `OMA.DecimalMultinomial.check_8` · line 30 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_8 : OMA.DecimalMultinomial.checkSum 8 = true
```

- `OMA.DecimalMultinomial.check_9` · line 32 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_9 : OMA.DecimalMultinomial.checkSum 9 = true
```

- `OMA.DecimalMultinomial.check_10` · line 34 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_10 : OMA.DecimalMultinomial.checkSum 10 = true
```

- `OMA.DecimalMultinomial.check_11` · line 36 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_11 : OMA.DecimalMultinomial.checkSum 11 = true
```

- `OMA.DecimalMultinomial.check_12` · line 38 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_12 : OMA.DecimalMultinomial.checkSum 12 = true
```

- `OMA.DecimalMultinomial.check_13` · line 40 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_13 : OMA.DecimalMultinomial.checkSum 13 = true
```

- `OMA.DecimalMultinomial.check_14` · line 42 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_14 : OMA.DecimalMultinomial.checkSum 14 = true
```

- `OMA.DecimalMultinomial.check_15` · line 44 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_15 : OMA.DecimalMultinomial.checkSum 15 = true
```

- `OMA.DecimalMultinomial.check_16` · line 46 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_16 : OMA.DecimalMultinomial.checkSum 16 = true
```

- `OMA.DecimalMultinomial.check_17` · line 48 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_17 : OMA.DecimalMultinomial.checkSum 17 = true
```

- `OMA.DecimalMultinomial.check_18` · line 50 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.check_18 : OMA.DecimalMultinomial.checkSum 18 = true
```

- `OMA.DecimalMultinomial.check_19` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_19 : OMA.DecimalMultinomial.checkSum 19 = true
```

- `OMA.DecimalMultinomial.check_20` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_20 : OMA.DecimalMultinomial.checkSum 20 = true
```

- `OMA.DecimalMultinomial.check_21` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_21 : OMA.DecimalMultinomial.checkSum 21 = true
```

- `OMA.DecimalMultinomial.check_22` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_22 : OMA.DecimalMultinomial.checkSum 22 = true
```

- `OMA.DecimalMultinomial.check_23` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_23 : OMA.DecimalMultinomial.checkSum 23 = true
```

- `OMA.DecimalMultinomial.check_24` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_24 : OMA.DecimalMultinomial.checkSum 24 = true
```

- `OMA.DecimalMultinomial.check_25` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_25 : OMA.DecimalMultinomial.checkSum 25 = true
```

- `OMA.DecimalMultinomial.check_26` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_26 : OMA.DecimalMultinomial.checkSum 26 = true
```

- `OMA.DecimalMultinomial.check_27` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_27 : OMA.DecimalMultinomial.checkSum 27 = true
```

- `OMA.DecimalMultinomial.check_28` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_28 : OMA.DecimalMultinomial.checkSum 28 = true
```

- `OMA.DecimalMultinomial.check_29` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_29 : OMA.DecimalMultinomial.checkSum 29 = true
```

- `OMA.DecimalMultinomial.check_30` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_30 : OMA.DecimalMultinomial.checkSum 30 = true
```

- `OMA.DecimalMultinomial.check_31` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_31 : OMA.DecimalMultinomial.checkSum 31 = true
```

- `OMA.DecimalMultinomial.check_32` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_32 : OMA.DecimalMultinomial.checkSum 32 = true
```

- `OMA.DecimalMultinomial.check_33` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_33 : OMA.DecimalMultinomial.checkSum 33 = true
```

- `OMA.DecimalMultinomial.check_34` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_34 : OMA.DecimalMultinomial.checkSum 34 = true
```

- `OMA.DecimalMultinomial.check_35` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_35 : OMA.DecimalMultinomial.checkSum 35 = true
```

- `OMA.DecimalMultinomial.check_36` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_36 : OMA.DecimalMultinomial.checkSum 36 = true
```

- `OMA.DecimalMultinomial.check_37` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_37 : OMA.DecimalMultinomial.checkSum 37 = true
```

- `OMA.DecimalMultinomial.check_38` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_38 : OMA.DecimalMultinomial.checkSum 38 = true
```

- `OMA.DecimalMultinomial.check_39` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_39 : OMA.DecimalMultinomial.checkSum 39 = true
```

- `OMA.DecimalMultinomial.check_40` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_40 : OMA.DecimalMultinomial.checkSum 40 = true
```

- `OMA.DecimalMultinomial.check_41` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_41 : OMA.DecimalMultinomial.checkSum 41 = true
```

- `OMA.DecimalMultinomial.check_42` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_42 : OMA.DecimalMultinomial.checkSum 42 = true
```

- `OMA.DecimalMultinomial.check_43` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_43 : OMA.DecimalMultinomial.checkSum 43 = true
```

- `OMA.DecimalMultinomial.check_44` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.check_44 : OMA.DecimalMultinomial.checkSum 44 = true
```

- `OMA.DecimalMultinomial.fixed_below_45` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_below_45 {n : ℕ} (hs : (Nat.digits 10 n).sum < 45) (hn : OMA.S_oeis_a384955.a n = n) :
  n = 1 ∨ n = 1512
```

### [`Checks.lean`](lean/unverified/Checks.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.pow_dvd_pow_of_dvd`

No named theorems or lemmas found.

### [`CompleteForty.lean`](lean/unverified/CompleteForty.lean)

**unverified (not standalone, imports `FortyResult.lean`, `Res270.lean`, `Twenty0.lean`, `Twenty1.lean`, `Twenty2.lean`, `Twenty3.lean`, `Twenty4.lean`, `Twenty5.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Res270'

- `two_fifths_nonzero` · line 14 · unverified · axioms unavailable

```lean
theorem two_fifths_nonzero (m t : ℕ) (hm : 0 < m)
    (hr : 2*(Nat.digits 10 m).length ≤ 5*total nonzeroPlace (Nat.digits 10 m))
    (hn : a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512
```

### [`Conclusions.lean`](lean/Conclusions.lean)

**verified (not standalone, imports `Certified.lean`, `Valuation.lean`).**

- `OMA.DecimalMultinomial.named_fixed` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.named_fixed {n : ℕ} (h : n = 1 ∨ n = 1512) : OMA.S_oeis_a384955.a n = n
```

- `OMA.DecimalMultinomial.fixed_no_internal_zeros` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_no_internal_zeros (m t : ℕ) (hm : 0 < m) (hz : 0 ∉ Nat.digits 10 m) :
  OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m ↔ 10 ^ t * m = 1 ∨ 10 ^ t * m = 1512
```

- `OMA.DecimalMultinomial.fixed_odd_without_four_eight` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_odd_without_four_eight (m t : ℕ) (hm : 0 < m) (hodd : ¬2 ∣ m) (h₄ : 4 ∉ Nat.digits 10 m)
  (h₈ : 8 ∉ Nat.digits 10 m) : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m ↔ 10 ^ t * m = 1 ∨ 10 ^ t * m = 1512
```

### [`Counting.lean`](lean/Counting.lean)

**verified (not standalone, imports `Equivalence.lean`).**

- `OMA.DecimalMultinomial.fixed_injective` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_injective {n m : ℕ} (hn : OMA.S_oeis_a384955.a n = n) (hm : OMA.S_oeis_a384955.a m = m)
  (he : OMA.DecimalMultinomial.signature n = OMA.DecimalMultinomial.signature m) : n = m
```

- `OMA.DecimalMultinomial.sum_le_length` · line 14 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.sum_le_length (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) : ds.sum ≤ 9 * ds.length
```

- `OMA.DecimalMultinomial.signature_digit_bound` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.signature_digit_bound (n L : ℕ) (hn : n < 10 ^ L) :
  have z := OMA.DecimalMultinomial.signature n;
  z.sum < 9 * L + 1 ∧ z.excess < 9 * L + 1 ∧ z.three < 9 * L + 1 ∧ z.seven < 9 * L + 1
```

- `OMA.DecimalMultinomial.fixed_count_bound` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_count_bound (L : ℕ) : Fintype.card (OMA.DecimalMultinomial.FixedBelow L) ≤ (9 * L + 1) ^ 4
```

### [`Cutoff.lean`](lean/Cutoff.lean)

**verified (not standalone, imports `Growth.lean`).**

- `OMA.DecimalMultinomial.growing_factorial_ratio` · line 7 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.growing_factorial_ratio (C k s : ℕ) (hk : 0 < k) (hs : 9 * k ≤ s)
  (hC : C * Nat.factorial 9 ^ k ≤ (9 * k).factorial) : C ^ 9 * Nat.factorial 9 ^ s ≤ s.factorial ^ 9
```

- `OMA.DecimalMultinomial.magnitude_from_sum` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.magnitude_from_sum {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) (k : ℕ) (hk : 0 < k)
  (hs : 9 * k ≤ (Nat.digits 10 n).sum) : (9 * k).factorial / Nat.factorial 9 ^ k ≤ n
```

### [`DensBench.lean`](lean/DensBench.lean)

**verified (not standalone, imports `Density.lean`).**

No named theorems or lemmas found.

### [`Density.lean`](lean/Density.lean)

**verified (not standalone, imports `Moduli.lean`).**

- `OMA.DecimalMultinomial.weight_places` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.weight_places (b : ℕ) (he : OMA.DecimalMultinomial.digitEstimate b) (ds : List ℕ)
  (hd : ∀ d ∈ ds, d < 10) :
  10 ^
        ((List.map (OMA.DecimalMultinomial.weight b) ds).sum +
          b * (List.map OMA.DecimalMultinomial.nonzeroPlace ds).sum) *
      (List.map Nat.factorial ds).prod ^ 8 ≤
    10 ^ (b * ds.sum + 8 * (List.map Nat.factorial ds).prod.factorization 5)
```

- `OMA.DecimalMultinomial.fixed_budget` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_budget (b m t : ℕ) (he : OMA.DecimalMultinomial.digitEstimate b) (hm : 0 < m)
  (hr : 8 * (Nat.digits 10 m).length ≤ b * (List.map OMA.DecimalMultinomial.nonzeroPlace (Nat.digits 10 m)).sum)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) :
  have ds := Nat.digits 10 m;
  (List.map (OMA.DecimalMultinomial.weight b) ds).sum + 8 * Nat.log 10 ds.sum.factorial < b * ds.sum + 8 * (ds.sum / 4)
```

- `OMA.DecimalMultinomial.factorial_sparse_tail` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.factorial_sparse_tail {s : ℕ} (hs : 479 ≤ s) : 2 * s + s / 4 ≤ Nat.log 10 s.factorial
```

- `OMA.DecimalMultinomial.three_dvd_sum` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.three_dvd_sum {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) (hs : 27 ≤ (Nat.digits 10 n).sum) :
  3 ∣ (Nat.digits 10 n).sum
```

- `OMA.DecimalMultinomial.stripBlock_profile` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.stripBlock_profile (n k : ℕ) :
  OMA.DecimalMultinomial.profile (OMA.DecimalMultinomial.stripBlock n k) = OMA.DecimalMultinomial.profile n
```

- `OMA.DecimalMultinomial.compact_profile` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.compact_profile (n : ℕ) :
  OMA.DecimalMultinomial.profile (OMA.DecimalMultinomial.compact n) = OMA.DecimalMultinomial.profile n
```

- `OMA.DecimalMultinomial.fastLeaf_sound` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fastLeaf_sound {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n)
  (hc :
    OMA.DecimalMultinomial.fastLeaf (OMA.DecimalMultinomial.profile n).1 (OMA.DecimalMultinomial.profile n).1.factorial
        (OMA.DecimalMultinomial.profile n).2 =
      true) :
  n = 1 ∨ n = 1512
```

- `OMA.DecimalMultinomial.remove_weight` · line 147 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.remove_weight (w : ℕ → ℕ) (ds : List ℕ) (d : ℕ) :
  (List.map w ds).sum = List.count d ds * w d + (List.map w (List.filter (fun x => x != d) ds)).sum
```

- `OMA.DecimalMultinomial.weightedDenominators_sound` · line 167 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.weightedDenominators_sound (w : ℕ → ℕ) (test : ℕ → Bool) (k : ℕ) (ds : List ℕ) (b q : ℕ)
  (hd : ∀ x ∈ ds, x ≤ k + 1) (hb : (List.map w ds).sum ≤ b)
  (hc : OMA.DecimalMultinomial.weightedDenominators w test k ds.sum b q = true) :
  test (q * (List.map Nat.factorial ds).prod) = true
```

- `OMA.DecimalMultinomial.checkDensity_sound` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.checkDensity_sound (b m t : ℕ) (he : OMA.DecimalMultinomial.digitEstimate b) (hm : 0 < m)
  (hr : 8 * (Nat.digits 10 m).length ≤ b * (List.map OMA.DecimalMultinomial.nonzeroPlace (Nat.digits 10 m)).sum)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) (hs : 45 ≤ (Nat.digits 10 m).sum)
  (hc : OMA.DecimalMultinomial.checkDensity b (Nat.digits 10 m).sum = true) : 10 ^ t * m = 1 ∨ 10 ^ t * m = 1512
```

### [`DensitySmall.lean`](lean/DensitySmall.lean)

**verified (not standalone, imports `Certified.lean`, `Density.lean`).**

- `OMA.DecimalMultinomial.density_rows_12` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.density_rows_12 (i : Fin 54) (j : Fin 9) :
  OMA.DecimalMultinomial.checkDensity 12 (9 * ↑i + ↑j) = true
```

- `OMA.DecimalMultinomial.dense_fixed_proof` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.dense_fixed_proof (b : ℕ) (hb : b ≤ 16) (he : OMA.DecimalMultinomial.digitEstimate b)
  (tab : ∀ (i : Fin 54) (j : Fin 9), OMA.DecimalMultinomial.checkDensity b (9 * ↑i + ↑j) = true) (m t : ℕ) (hm : 0 < m)
  (hr : 8 * (Nat.digits 10 m).length ≤ b * (List.map OMA.DecimalMultinomial.nonzeroPlace (Nat.digits 10 m)).sum)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) : 10 ^ t * m = 1 ∨ 10 ^ t * m = 1512
```

- `OMA.DecimalMultinomial.two_thirds_nonzero` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.two_thirds_nonzero (m t : ℕ) (hm : 0 < m)
  (hr : 2 * (Nat.digits 10 m).length ≤ 3 * (List.map OMA.DecimalMultinomial.nonzeroPlace (Nat.digits 10 m)).sum)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) : 10 ^ t * m = 1 ∨ 10 ^ t * m = 1512
```

### [`DigitArithmetic.lean`](lean/DigitArithmetic.lean)

**verified (not standalone, imports `Balance.lean`, `Near.lean`).**

- `OMA.DecimalMultinomial.doubled_sum` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.doubled_sum (n c : ℕ) (hc : c ≤ 1) :
  OMA.DecimalMultinomial.decimalSum (2 * n + c) +
      9 * OMA.DecimalMultinomial.decimalTotal OMA.DecimalMultinomial.fives n =
    2 * OMA.DecimalMultinomial.decimalSum n + c
```

- `OMA.DecimalMultinomial.quintuple_sum` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.quintuple_sum (n c : ℕ) (hc : c ≤ 4) :
  2 * OMA.DecimalMultinomial.decimalSum (5 * n + c) =
    OMA.DecimalMultinomial.decimalSum n + 9 * OMA.DecimalMultinomial.decimalTotal OMA.DecimalMultinomial.oddDigit n +
      2 * c
```

- `OMA.DecimalMultinomial.valuation_fives` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.valuation_fives (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  (OMA.DecimalMultinomial.factorialProduct ds).factorization 5 =
    OMA.DecimalMultinomial.total OMA.DecimalMultinomial.fives ds
```

- `OMA.DecimalMultinomial.fixed_doubled_sum` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_doubled_sum {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) :
  4 * OMA.DecimalMultinomial.decimalSum (2 * n) + OMA.DecimalMultinomial.decimalSum n =
    9 * (Nat.digits 5 (OMA.DecimalMultinomial.decimalSum n)).sum + 36 * n.factorization 5
```

- `OMA.DecimalMultinomial.nine_ones_drop` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.nine_ones_drop :
  OMA.DecimalMultinomial.decimalSum (Nat.factorial 144) = 1017 ∧
    OMA.DecimalMultinomial.decimalSum (Nat.factorial 153) = 999
```

### [`Ends.lean`](lean/Ends.lean)

**verified (not standalone, imports `Near.lean`).**

- `OMA.DecimalMultinomial.commonValue_dvd` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.commonValue_dvd (k : ℕ) : OMA.DecimalMultinomial.commonValue k ∣ (45 * k + 9).factorial
```

- `OMA.DecimalMultinomial.large_balanced` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.large_balanced (k : ℕ) (hk : 100 ≤ k) :
  20 * k + 2 < (Nat.digits 10 (OMA.DecimalMultinomial.stripped (OMA.DecimalMultinomial.commonValue (2 * k)))).length
```

- `OMA.DecimalMultinomial.complement_length` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.complement_length (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  (OMA.DecimalMultinomial.complementDigits ds).length = 9 * ds.length
```

- `OMA.DecimalMultinomial.balanced_middle` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.balanced_middle (k u : ℕ) (hk : 0 < k) (hl : 20 * k + 2 ≤ (Nat.digits 10 u).length) :
  ∃ m,
    m ≠ u ∧
      OMA.DecimalMultinomial.sameEnds k u m ∧
        OMA.DecimalMultinomial.decimalSum m = 45 * (2 * k) + 9 ∧
          OMA.S_oeis_a384955.a m = OMA.DecimalMultinomial.commonValue (2 * k)
```

- `OMA.DecimalMultinomial.nonfixed_matching_ends` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.nonfixed_matching_ends (k : ℕ) (hk : 100 ≤ k) :
  ∃ m,
    have u := OMA.DecimalMultinomial.stripped (OMA.S_oeis_a384955.a m);
    m ≠ u ∧ OMA.DecimalMultinomial.sameEnds k u m ∧ OMA.DecimalMultinomial.decimalSum m = 90 * k + 9
```

### [`Equivalence.lean`](lean/Equivalence.lean)

**verified (not standalone, imports `Half.lean`).**

- `OMA.DecimalMultinomial.shifted_a` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.shifted_a (n t : ℕ) : OMA.S_oeis_a384955.a (10 ^ t * n) = OMA.S_oeis_a384955.a n
```

- `OMA.DecimalMultinomial.shifted_signature` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.shifted_signature (n t : ℕ) :
  OMA.DecimalMultinomial.signature (10 ^ t * n) = OMA.DecimalMultinomial.signature n
```

- `OMA.DecimalMultinomial.stripped_a` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.stripped_a (n : ℕ) :
  OMA.S_oeis_a384955.a (OMA.DecimalMultinomial.stripped n) = OMA.S_oeis_a384955.a n
```

- `OMA.DecimalMultinomial.stripped_signature` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.stripped_signature (n : ℕ) :
  OMA.DecimalMultinomial.signature (OMA.DecimalMultinomial.stripped n) = OMA.DecimalMultinomial.signature n
```

- `OMA.DecimalMultinomial.candidate_of_signature` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.candidate_of_signature (n : ℕ) :
  OMA.DecimalMultinomial.candidate (OMA.DecimalMultinomial.signature n) =
    OMA.DecimalMultinomial.stripped (OMA.S_oeis_a384955.a n)
```

- `OMA.DecimalMultinomial.self_consistent_fixed` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.self_consistent_fixed {z : OMA.DecimalMultinomial.Signature}
  (hc : OMA.DecimalMultinomial.signature (OMA.DecimalMultinomial.candidate z) = z) :
  OMA.S_oeis_a384955.a (OMA.S_oeis_a384955.a (OMA.DecimalMultinomial.candidate z)) =
    OMA.S_oeis_a384955.a (OMA.DecimalMultinomial.candidate z)
```

- `OMA.DecimalMultinomial.signature_reformulation` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.signature_reformulation :
  (∀ (n : ℕ), OMA.S_oeis_a384955.a n = n ↔ n = 1 ∨ n = 1512) ↔
    ∀ (z : OMA.DecimalMultinomial.Signature),
      OMA.DecimalMultinomial.signature (OMA.DecimalMultinomial.candidate z) = z →
        OMA.DecimalMultinomial.candidate z = 1 ∨ OMA.DecimalMultinomial.candidate z = 1512
```

### [`Folding.lean`](lean/Folding.lean)

**verified (not standalone, imports `Work.lean`).**

- `OMA.DecimalMultinomial.decimalSum_step` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.decimalSum_step (n : ℕ) :
  OMA.DecimalMultinomial.decimalSum n = n % 10 + OMA.DecimalMultinomial.decimalSum (n / 10)
```

- `OMA.DecimalMultinomial.decimalSum_add_carry` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.decimalSum_add_carry (u v c : ℕ) (hc : c ≤ 1) :
  OMA.DecimalMultinomial.decimalSum (u + v + c) ≤
    OMA.DecimalMultinomial.decimalSum u + OMA.DecimalMultinomial.decimalSum v + c
```

- `OMA.DecimalMultinomial.decimalSum_add` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.decimalSum_add (u v : ℕ) :
  OMA.DecimalMultinomial.decimalSum (u + v) ≤ OMA.DecimalMultinomial.decimalSum u + OMA.DecimalMultinomial.decimalSum v
```

- `OMA.DecimalMultinomial.sum_of_digits` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.sum_of_digits (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  OMA.DecimalMultinomial.decimalSum (Nat.ofDigits 10 ds) = ds.sum
```

- `OMA.DecimalMultinomial.decimalSum_split` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.decimalSum_split (n k : ℕ) :
  OMA.DecimalMultinomial.decimalSum (n % 10 ^ k) + OMA.DecimalMultinomial.decimalSum (n / 10 ^ k) =
    OMA.DecimalMultinomial.decimalSum n
```

- `OMA.DecimalMultinomial.folded_sum_le` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.folded_sum_le (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
  OMA.DecimalMultinomial.decimalSum (OMA.DecimalMultinomial.positiveResidue n (10 ^ k - 1)) ≤
    OMA.DecimalMultinomial.decimalSum n
```

### [`Forty.lean`](lean/Forty.lean)

**verified (not standalone, imports `Box.lean`, `HalfCheck.lean`).**

- `OMA.DecimalMultinomial.twenty_bounds` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  have W := OMA.DecimalMultinomial.total (OMA.DecimalMultinomial.weight 20) ds;
  16 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds ≤ W ∧
    30 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.threes ds ≤ W ∧
      98 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.sevens ds ≤ W ∧
        12 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds +
                12 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.threes ds +
              3 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.sevens ds ≤
            W ∧
          OMA.DecimalMultinomial.total OMA.DecimalMultinomial.charge ds ≤ W
```

- `OMA.DecimalMultinomial.chargeSweep_sound` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.chargeSweep_sound {B k n j : ℕ} (hj : j < k)
  (hc : OMA.DecimalMultinomial.chargeSweep B k n = true) :
  B < OMA.DecimalMultinomial.decimalTotal OMA.DecimalMultinomial.charge (n * 2 ^ j)
```

- `OMA.DecimalMultinomial.twentyTable_sound` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twentyTable_sound {B u h v x : ℕ} (hc : OMA.DecimalMultinomial.twentyTable B u) (hh : 16 * h ≤ B)
  (hv : 30 * v ≤ B) (hx : 98 * x ≤ B) (hc' : 12 * h + 12 * v + 3 * x ≤ B) (hvx : v + x ≤ h) (h3x : 3 * x ≤ h)
  (h2x : 2 * x ≤ v) :
  B <
    OMA.DecimalMultinomial.decimalTotal OMA.DecimalMultinomial.charge
      (u * 2 ^ (B / 16 - h) * 3 ^ (B / 30 - v) * 7 ^ (B / 98 - x))
```

- `OMA.DecimalMultinomial.twentyElim` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twentyElim (s c B u : ℕ) (hcap : 20 * s + 8 * (s / 4) ≤ 8 * Nat.log 10 s.factorial + B + 1)
  (he : u * (10 ^ c * 2 ^ (B / 16) * 3 ^ (B / 30) * 7 ^ (B / 98)) = s.factorial)
  (hc : OMA.DecimalMultinomial.twentyTable B u) : OMA.DecimalMultinomial.tooDense s
```

- `OMA.DecimalMultinomial.twentyTail` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twentyTail {s : ℕ} (hs : 1530 ≤ s) : (5 * s + 1) / 2 + s / 4 ≤ Nat.log 10 s.factorial
```

### [`FortyResult.lean`](lean/FortyResult.lean)

**verified (not standalone, imports `Forty.lean`).**

- `OMA.DecimalMultinomial.two_fifths_from` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.two_fifths_from
  (hsmall : ∀ {n : ℕ}, OMA.S_oeis_a384955.a n = n → OMA.DecimalMultinomial.decimalSum n ≤ 270 → n = 1 ∨ n = 1512)
  (hcert : ∀ (i : ℕ), 31 ≤ i → i ≤ 169 → OMA.DecimalMultinomial.tooDense (9 * i)) (m t : ℕ) (hm : 0 < m)
  (hr :
    2 * (Nat.digits 10 m).length ≤
      5 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.nonzeroPlace (Nat.digits 10 m))
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) : 10 ^ t * m = 1 ∨ 10 ^ t * m = 1512
```

### [`Gap.lean`](lean/Gap.lean)

**verified (not standalone, imports `Growth.lean`, `Near.lean`).**

- `OMA.DecimalMultinomial.zeros_under_run_bound` · line 14 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.zeros_under_run_bound {q t : ℕ} {ds : List ℕ}
  (h : OMA.DecimalMultinomial.boundedZeroRuns q t ds = true) :
  List.count 0 ds + t ≤ q * (OMA.DecimalMultinomial.total OMA.DecimalMultinomial.nonzeroPlace ds + 1)
```

- `OMA.DecimalMultinomial.nonzeroPlace_le_sum` · line 31 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.nonzeroPlace_le_sum (ds : List ℕ) :
  OMA.DecimalMultinomial.total OMA.DecimalMultinomial.nonzeroPlace ds ≤ ds.sum
```

- `OMA.DecimalMultinomial.sum_bound_from_runs` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.sum_bound_from_runs {q m t : ℕ} (hm : 0 < m)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m)
  (hr : OMA.DecimalMultinomial.boundedZeroRuns q 0 (Nat.digits 10 m) = true) :
  OMA.DecimalMultinomial.decimalSum m < 10 ^ (q + 4)
```

- `OMA.DecimalMultinomial.value_bound_from_runs` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.value_bound_from_runs {q m t : ℕ} (hm : 0 < m)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m)
  (hr : OMA.DecimalMultinomial.boundedZeroRuns q 0 (Nat.digits 10 m) = true) : 10 ^ t * m ≤ (10 ^ (q + 4)).factorial
```

### [`Growth.lean`](lean/Growth.lean)

**verified (not standalone, imports `Moduli.lean`).**

- `OMA.DecimalMultinomial.self_pow_bound` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.self_pow_bound (s : ℕ) : s ^ s ≤ 4 ^ s * s.factorial
```

- `OMA.DecimalMultinomial.many_internal_zeros` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.many_internal_zeros (m t : ℕ) (hm : 0 < m)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) :
  have ds := Nat.digits 10 m;
  ds.sum * Nat.log 10 ds.sum < 2 * ds.sum + ds.sum / 4 + List.count 0 ds
```

- `OMA.DecimalMultinomial.arbitrarily_sparse` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.arbitrarily_sparse (m t k : ℕ) (hm : 0 < m) (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m)
  (hs : 10 ^ (k + 3) ≤ (Nat.digits 10 m).sum) : k * (Nat.digits 10 m).sum < List.count 0 (Nat.digits 10 m)
```

- `OMA.DecimalMultinomial.factorial_ninth` · line 54 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.factorial_ninth (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  (List.map Nat.factorial ds).prod ^ 9 ≤ Nat.factorial 9 ^ ds.sum
```

- `OMA.DecimalMultinomial.fixed_magnitude` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_magnitude {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) :
  have s := (Nat.digits 10 n).sum;
  s.factorial ^ 9 ≤ n ^ 9 * Nat.factorial 9 ^ s
```

### [`Half.lean`](lean/Half.lean)

**verified (not standalone, imports `Density.lean`, `Projection.lean`).**

- `OMA.DecimalMultinomial.charge_eq` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.charge_eq (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  OMA.DecimalMultinomial.total OMA.DecimalMultinomial.charge ds =
    OMA.DecimalMultinomial.total (OMA.DecimalMultinomial.weight 16) ds
```

- `OMA.DecimalMultinomial.charge_bounds` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.charge_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  12 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds ≤
      OMA.DecimalMultinomial.total OMA.DecimalMultinomial.charge ds ∧
    22 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.threes ds ≤
        OMA.DecimalMultinomial.total OMA.DecimalMultinomial.charge ds ∧
      74 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.sevens ds ≤
          OMA.DecimalMultinomial.total OMA.DecimalMultinomial.charge ds ∧
        8 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds +
              9 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.threes ds +
            7 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.sevens ds ≤
          OMA.DecimalMultinomial.total OMA.DecimalMultinomial.charge ds
```

- `OMA.DecimalMultinomial.total_shift` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.total_shift (f : ℕ → ℕ) (hf : f 0 = 0) (m t : ℕ) :
  OMA.DecimalMultinomial.total f (Nat.digits 10 (10 ^ t * m)) = OMA.DecimalMultinomial.total f (Nat.digits 10 m)
```

- `OMA.DecimalMultinomial.scaled_candidate` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.scaled_candidate (n c H V X : ℕ) (hn : OMA.S_oeis_a384955.a n = n) :
  have ds := Nat.digits 10 n;
  have h := OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds;
  have v := OMA.DecimalMultinomial.total OMA.DecimalMultinomial.threes ds;
  have x := OMA.DecimalMultinomial.total OMA.DecimalMultinomial.sevens ds;
  have g := 10 ^ c * 2 ^ H * 3 ^ V * 7 ^ X;
  h ≤ H →
    v ≤ V →
      x ≤ X →
        g ∣ ds.sum.factorial →
          have Q := ds.sum.factorial / g * 2 ^ (H - h) * 3 ^ (V - v) * 7 ^ (X - x);
          10 ^ c * Q = 10 ^ OMA.DecimalMultinomial.total OMA.DecimalMultinomial.fives ds * n
```

- `OMA.DecimalMultinomial.decimalTotal_step` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.decimalTotal_step (f : ℕ → ℕ) (hf : f 0 = 0) (n : ℕ) :
  OMA.DecimalMultinomial.decimalTotal f n = f (n % 10) + OMA.DecimalMultinomial.decimalTotal f (n / 10)
```

- `OMA.DecimalMultinomial.blockCharge_table` · line 77 · verified · axioms none

```lean
OMA.DecimalMultinomial.blockCharge_table (d : Fin 1000) :
  OMA.DecimalMultinomial.blockCharge ↑d =
    OMA.DecimalMultinomial.charge (↑d % 10) + OMA.DecimalMultinomial.charge (↑d / 10 % 10) +
      OMA.DecimalMultinomial.charge (↑d / 100)
```

- `OMA.DecimalMultinomial.charge_step` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.charge_step (n : ℕ) :
  OMA.DecimalMultinomial.decimalTotal OMA.DecimalMultinomial.charge n =
    OMA.DecimalMultinomial.blockCharge (n % 1000) +
      OMA.DecimalMultinomial.decimalTotal OMA.DecimalMultinomial.charge (n / 1000)
```

- `OMA.DecimalMultinomial.exceedsCharge_sound` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.exceedsCharge_sound (k n b : ℕ) (hh : OMA.DecimalMultinomial.exceedsCharge k n b = true) :
  b < OMA.DecimalMultinomial.decimalTotal OMA.DecimalMultinomial.charge n
```

### [`HalfCheck.lean`](lean/HalfCheck.lean)

**verified (not standalone, imports `Certified.lean`, `Half.lean`).**

- `OMA.DecimalMultinomial.halfRows_sound` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.halfRows_sound {B u h v x : ℕ} (hc : OMA.DecimalMultinomial.halfRows B u = true)
  (hh : 12 * h ≤ B) (hv : 22 * v ≤ B) (hx : 74 * x ≤ B) (hvh : v ≤ h) (hxv : 2 * x ≤ v) (hxh : 3 * x ≤ h)
  (hc' : 8 * h + 9 * v + 7 * x ≤ B) :
  B <
    OMA.DecimalMultinomial.decimalTotal OMA.DecimalMultinomial.charge
      (u * 2 ^ (B / 12 - h) * 3 ^ (B / 22 - v) * 7 ^ (B / 74 - x))
```

- `OMA.DecimalMultinomial.checkHalf_sound` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.checkHalf_sound (m t : ℕ) (hm : 0 < m)
  (hr :
    (Nat.digits 10 m).length ≤ 2 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.nonzeroPlace (Nat.digits 10 m))
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) (hs : 45 ≤ (Nat.digits 10 m).sum)
  (hc : OMA.DecimalMultinomial.checkHalf (Nat.digits 10 m).sum = true) : False
```

### [`HalfProof.lean`](lean/HalfProof.lean)

**verified (not standalone, imports `HalfCheck.lean`).**

- `OMA.DecimalMultinomial.halfRows_intro` · line 8 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.halfRows_intro (B u : ℕ)
  (h :
    ∀ (x : Fin (B / 74 + 1)),
      ((List.range (B / 22 + 1)).all fun v =>
          if v < 2 * ↑x then true
          else
            (List.range (B / 12 + 1)).all fun h =>
              if (decide (h < v) || decide (h < 3 * ↑x) || decide (B < 8 * h + 9 * v + 7 * ↑x)) = true then true
              else
                OMA.DecimalMultinomial.exceedsCharge 12 (u * 2 ^ (B / 12 - h) * 3 ^ (B / 22 - v) * 7 ^ (B / 74 - ↑x))
                  B) =
        true) :
  OMA.DecimalMultinomial.halfRows B u = true
```

- `OMA.DecimalMultinomial.build_half` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.build_half (s B u : ℕ) (hB : OMA.DecimalMultinomial.halfCap s = B)
  (hg : s.factorial % OMA.DecimalMultinomial.divisor s B = 0)
  (hu : s.factorial / OMA.DecimalMultinomial.divisor s B = u) (hr : OMA.DecimalMultinomial.halfRows B u = true) :
  OMA.DecimalMultinomial.checkHalf s = true
```

- `OMA.DecimalMultinomial.half_45` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_45 : OMA.DecimalMultinomial.checkHalf 45 = true
```

- `OMA.DecimalMultinomial.half_48` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_48 : OMA.DecimalMultinomial.checkHalf 48 = true
```

- `OMA.DecimalMultinomial.half_51` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_51 : OMA.DecimalMultinomial.checkHalf 51 = true
```

- `OMA.DecimalMultinomial.half_54` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_54 : OMA.DecimalMultinomial.checkHalf 54 = true
```

- `OMA.DecimalMultinomial.half_63` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_63 : OMA.DecimalMultinomial.checkHalf 63 = true
```

- `OMA.DecimalMultinomial.half_72` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_72 : OMA.DecimalMultinomial.checkHalf 72 = true
```

- `OMA.DecimalMultinomial.half_81` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_81 : OMA.DecimalMultinomial.checkHalf 81 = true
```

- `OMA.DecimalMultinomial.half_90` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_90 : OMA.DecimalMultinomial.checkHalf 90 = true
```

- `OMA.DecimalMultinomial.half_99` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_99 : OMA.DecimalMultinomial.checkHalf 99 = true
```

- `OMA.DecimalMultinomial.half_108` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_108 : OMA.DecimalMultinomial.checkHalf 108 = true
```

- `OMA.DecimalMultinomial.half_117` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_117 : OMA.DecimalMultinomial.checkHalf 117 = true
```

- `OMA.DecimalMultinomial.half_126` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_126 : OMA.DecimalMultinomial.checkHalf 126 = true
```

- `OMA.DecimalMultinomial.half_135` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_135 : OMA.DecimalMultinomial.checkHalf 135 = true
```

- `OMA.DecimalMultinomial.half_144` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_144 : OMA.DecimalMultinomial.checkHalf 144 = true
```

- `OMA.DecimalMultinomial.half_153` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_153 : OMA.DecimalMultinomial.checkHalf 153 = true
```

- `OMA.DecimalMultinomial.half_162` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_162 : OMA.DecimalMultinomial.checkHalf 162 = true
```

- `OMA.DecimalMultinomial.half_171` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_171 : OMA.DecimalMultinomial.checkHalf 171 = true
```

- `OMA.DecimalMultinomial.half_180` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_180 : OMA.DecimalMultinomial.checkHalf 180 = true
```

- `OMA.DecimalMultinomial.half_189` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_189 : OMA.DecimalMultinomial.checkHalf 189 = true
```

- `OMA.DecimalMultinomial.half_198` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_198 : OMA.DecimalMultinomial.checkHalf 198 = true
```

- `OMA.DecimalMultinomial.half_207` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_207 : OMA.DecimalMultinomial.checkHalf 207 = true
```

- `OMA.DecimalMultinomial.half_216` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_216 : OMA.DecimalMultinomial.checkHalf 216 = true
```

- `OMA.DecimalMultinomial.half_225` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_225 : OMA.DecimalMultinomial.checkHalf 225 = true
```

- `OMA.DecimalMultinomial.half_234` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_234 : OMA.DecimalMultinomial.checkHalf 234 = true
```

- `OMA.DecimalMultinomial.half_243` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_243 : OMA.DecimalMultinomial.checkHalf 243 = true
```

- `OMA.DecimalMultinomial.half_252` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_252 : OMA.DecimalMultinomial.checkHalf 252 = true
```

- `OMA.DecimalMultinomial.half_261` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_261 : OMA.DecimalMultinomial.checkHalf 261 = true
```

- `OMA.DecimalMultinomial.half_270` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_270 : OMA.DecimalMultinomial.checkHalf 270 = true
```

- `OMA.DecimalMultinomial.half_279` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_279 : OMA.DecimalMultinomial.checkHalf 279 = true
```

- `OMA.DecimalMultinomial.half_288` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_288 : OMA.DecimalMultinomial.checkHalf 288 = true
```

- `OMA.DecimalMultinomial.half_297` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_297 : OMA.DecimalMultinomial.checkHalf 297 = true
```

- `OMA.DecimalMultinomial.half_306` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_306 : OMA.DecimalMultinomial.checkHalf 306 = true
```

- `OMA.DecimalMultinomial.half_315` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_315 : OMA.DecimalMultinomial.checkHalf 315 = true
```

- `OMA.DecimalMultinomial.half_324` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_324 : OMA.DecimalMultinomial.checkHalf 324 = true
```

- `OMA.DecimalMultinomial.half_333` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_333 : OMA.DecimalMultinomial.checkHalf 333 = true
```

- `OMA.DecimalMultinomial.half_342` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_342 : OMA.DecimalMultinomial.checkHalf 342 = true
```

- `OMA.DecimalMultinomial.half_351` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_351 : OMA.DecimalMultinomial.checkHalf 351 = true
```

- `OMA.DecimalMultinomial.half_360` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_360 : OMA.DecimalMultinomial.checkHalf 360 = true
```

- `OMA.DecimalMultinomial.half_369` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_369 : OMA.DecimalMultinomial.checkHalf 369 = true
```

- `OMA.DecimalMultinomial.half_378` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_378 : OMA.DecimalMultinomial.checkHalf 378 = true
```

- `OMA.DecimalMultinomial.half_387` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_387 : OMA.DecimalMultinomial.checkHalf 387 = true
```

- `OMA.DecimalMultinomial.half_396` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_396 : OMA.DecimalMultinomial.checkHalf 396 = true
```

- `OMA.DecimalMultinomial.half_405` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_405 : OMA.DecimalMultinomial.checkHalf 405 = true
```

- `OMA.DecimalMultinomial.half_414` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_414 : OMA.DecimalMultinomial.checkHalf 414 = true
```

- `OMA.DecimalMultinomial.half_423` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_423 : OMA.DecimalMultinomial.checkHalf 423 = true
```

- `OMA.DecimalMultinomial.half_432` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_432 : OMA.DecimalMultinomial.checkHalf 432 = true
```

- `OMA.DecimalMultinomial.half_441` · line 302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_441 : OMA.DecimalMultinomial.checkHalf 441 = true
```

- `OMA.DecimalMultinomial.half_450` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_450 : OMA.DecimalMultinomial.checkHalf 450 = true
```

- `OMA.DecimalMultinomial.half_459` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_459 : OMA.DecimalMultinomial.checkHalf 459 = true
```

- `OMA.DecimalMultinomial.half_468` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_468 : OMA.DecimalMultinomial.checkHalf 468 = true
```

- `OMA.DecimalMultinomial.half_477` · line 326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_477 : OMA.DecimalMultinomial.checkHalf 477 = true
```

- `OMA.DecimalMultinomial.checked_half_range` · line 332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.checked_half_range {s : ℕ} (hl : 45 ≤ s) (hu : s < 479) (h₃ : 3 ∣ s) (h₉ : 54 ≤ s → 9 ∣ s) :
  OMA.DecimalMultinomial.checkHalf s = true
```

- `OMA.DecimalMultinomial.half_nonzero` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_nonzero (m t : ℕ) (hm : 0 < m)
  (hr :
    (Nat.digits 10 m).length ≤ 2 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.nonzeroPlace (Nat.digits 10 m))
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) : 10 ^ t * m = 1 ∨ 10 ^ t * m = 1512
```

### [`Moduli.lean`](lean/Moduli.lean)

**verified (not standalone, imports `Valuation.lean`).**

- `OMA.DecimalMultinomial.denominator_three` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.denominator_three (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  (List.map Nat.factorial ds).prod.factorization 3 ≤ ds.sum / 3 + ds.sum / 9
```

- `OMA.DecimalMultinomial.factorial_three_lower` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.factorial_three_lower (s : ℕ) : s / 3 + s / 9 + s / 27 ≤ s.factorial.factorization 3
```

- `OMA.DecimalMultinomial.three_factor_fixed` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.three_factor_fixed {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) :
  (Nat.digits 10 n).sum / 27 ≤ n.factorization 3
```

- `OMA.DecimalMultinomial.nine_dvd_sum` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.nine_dvd_sum {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) (hs : 54 ≤ (Nat.digits 10 n).sum) :
  9 ∣ (Nat.digits 10 n).sum
```

### [`Near.lean`](lean/Near.lean)

**verified (not standalone, imports `Equivalence.lean`).**

- `OMA.DecimalMultinomial.complement_stats` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.complement_stats (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  ds.sum + (OMA.DecimalMultinomial.complementDigits ds).sum = 45 * ds.length ∧
    OMA.DecimalMultinomial.factorialProduct ds *
        OMA.DecimalMultinomial.factorialProduct (OMA.DecimalMultinomial.complementDigits ds) =
      OMA.DecimalMultinomial.factorialProduct (List.range 10) ^ ds.length
```

- `OMA.DecimalMultinomial.all_suffixes` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.all_suffixes (k r bound : ℕ) (hr : r < 10 ^ k) :
  ∃ m,
    bound < m ∧
      m % 10 ^ k = r ∧
        OMA.DecimalMultinomial.decimalSum m = 45 * k + 9 ∧ OMA.S_oeis_a384955.a m = OMA.DecimalMultinomial.commonValue k
```

- `OMA.DecimalMultinomial.commonValue_positive` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.commonValue_positive (k : ℕ) : 0 < OMA.DecimalMultinomial.commonValue k
```

- `OMA.DecimalMultinomial.arbitrarily_close_suffix` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.arbitrarily_close_suffix (k bound : ℕ) (hk : 0 < k) :
  ∃ n t m u,
    n = 10 ^ t * m ∧
      OMA.S_oeis_a384955.a n = 10 ^ t * u ∧
        ¬10 ∣ m ∧
          ¬10 ∣ u ∧
            u % 10 ^ k = m % 10 ^ k ∧
              OMA.DecimalMultinomial.decimalSum n = 45 * k + 9 ∧ bound < n ∧ OMA.S_oeis_a384955.a n < n
```

### [`Peek.lean`](lean/unverified/Peek.lean)

**unverified (not standalone, imports `Equivalence.lean`) — fails.**

First error

> Unknown constant `Nat.digitsAppend_length`

No named theorems or lemmas found.

### [`PeekEnds.lean`](lean/unverified/PeekEnds.lean)

**unverified (not standalone, imports `Ends.lean`) — fails.**

First error

> Unknown constant `List.append_left_cancel`

No named theorems or lemmas found.

### [`Periodic.lean`](lean/Periodic.lean)

**verified (not standalone, imports `Balance.lean`, `Growth.lean`).**

- `OMA.DecimalMultinomial.three_deep_fixed` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.three_deep_fixed {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) :
  have s := OMA.DecimalMultinomial.decimalSum n;
  s / 27 + s / 81 + s / 243 ≤ n.factorization 3
```

- `OMA.DecimalMultinomial.val_gap` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.val_gap (s : ℕ) (hs : 279 ≤ s) : s.factorization 3 + 12 ≤ s / 27 + s / 81 + s / 243
```

- `OMA.DecimalMultinomial.extra_three` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.extra_three {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n)
  (hs : 279 ≤ OMA.DecimalMultinomial.decimalSum n) :
  (OMA.DecimalMultinomial.decimalSum n).factorization 3 + 12 ≤ n.factorization 3
```

- `OMA.DecimalMultinomial.geometric_pos` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.geometric_pos (B r : ℕ) (hr : 0 < r) : 0 < OMA.DecimalMultinomial.geometric B r
```

- `OMA.DecimalMultinomial.geometric_mul` · line 67 · verified · axioms `propext`

```lean
OMA.DecimalMultinomial.geometric_mul (B r : ℕ) (hB : 0 < B) : (B - 1) * OMA.DecimalMultinomial.geometric B r + 1 = B ^ r
```

- `OMA.DecimalMultinomial.geometric_val_three` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.geometric_val_three (b r : ℕ) (hb : 0 < b) (hr : 0 < r) :
  (OMA.DecimalMultinomial.geometric (10 ^ b) r).factorization 3 = r.factorization 3
```

- `OMA.DecimalMultinomial.periodic_sum` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.periodic_sum (b U r : ℕ) (hU : U < 10 ^ b) :
  OMA.DecimalMultinomial.decimalSum (U * OMA.DecimalMultinomial.geometric (10 ^ b) r) =
    OMA.DecimalMultinomial.decimalSum U * r
```

- `OMA.DecimalMultinomial.periodic_valuation` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.periodic_valuation (b U r t : ℕ) (hb : 0 < b) (hU : 0 < U) (hr : 0 < r) :
  (10 ^ t * (U * OMA.DecimalMultinomial.geometric (10 ^ b) r)).factorization 3 = U.factorization 3 + r.factorization 3
```

- `OMA.DecimalMultinomial.block_obstruction` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.block_obstruction {b U r t : ℕ} (hb : 0 < b) (hU : 0 < U) (hB : U < 10 ^ b) (hr : 0 < r)
  (hyp : U.factorization 3 ≤ (OMA.DecimalMultinomial.decimalSum U).factorization 3 + 11)
  (hn :
    OMA.S_oeis_a384955.a (10 ^ t * (U * OMA.DecimalMultinomial.geometric (10 ^ b) r)) =
      10 ^ t * (U * OMA.DecimalMultinomial.geometric (10 ^ b) r)) :
  OMA.DecimalMultinomial.decimalSum (10 ^ t * (U * OMA.DecimalMultinomial.geometric (10 ^ b) r)) < 279
```

### [`Projection.lean`](lean/Projection.lean)

**verified (not standalone, imports `Folding.lean`, `Moduli.lean`).**

- `OMA.DecimalMultinomial.denominator_decomposition` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.denominator_decomposition (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  (List.map Nat.factorial ds).prod =
    2 ^ OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds *
          10 ^ OMA.DecimalMultinomial.total OMA.DecimalMultinomial.fives ds *
        3 ^ OMA.DecimalMultinomial.total OMA.DecimalMultinomial.threes ds *
      7 ^ OMA.DecimalMultinomial.total OMA.DecimalMultinomial.sevens ds
```

- `OMA.DecimalMultinomial.fixed_proxy` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_proxy {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) :
  have ds := Nat.digits 10 n;
  OMA.DecimalMultinomial.proxy ds.sum (OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds)
      (OMA.DecimalMultinomial.total OMA.DecimalMultinomial.threes ds)
      (OMA.DecimalMultinomial.total OMA.DecimalMultinomial.sevens ds) =
    10 ^
        (OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds +
          OMA.DecimalMultinomial.total OMA.DecimalMultinomial.fives ds) *
      n
```

- `OMA.DecimalMultinomial.fixed_folded` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_folded {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) (k : ℕ) (hk : 0 < k) :
  have ds := Nat.digits 10 n;
  OMA.DecimalMultinomial.decimalSum
      (OMA.DecimalMultinomial.positiveResidue
        (OMA.DecimalMultinomial.proxy ds.sum (OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds)
          (OMA.DecimalMultinomial.total OMA.DecimalMultinomial.threes ds)
          (OMA.DecimalMultinomial.total OMA.DecimalMultinomial.sevens ds))
        (10 ^ k - 1)) ≤
    ds.sum
```

- `OMA.DecimalMultinomial.signature_bounds` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.signature_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  4 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds ≤ 3 * ds.sum ∧
    9 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.threes ds ≤ 4 * ds.sum ∧
      7 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.sevens ds ≤ ds.sum ∧
        OMA.DecimalMultinomial.total OMA.DecimalMultinomial.threes ds ≤
            OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds ∧
          2 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.sevens ds ≤
              OMA.DecimalMultinomial.total OMA.DecimalMultinomial.threes ds ∧
            3 * OMA.DecimalMultinomial.total OMA.DecimalMultinomial.sevens ds ≤
              OMA.DecimalMultinomial.total OMA.DecimalMultinomial.delta ds
```

### [`Res180.lean`](lean/Res180.lean)

**verified (not standalone, imports `Boxes180.lean`, `Conclusions.lean`, `Cutoff.lean`).**

- `OMA.DecimalMultinomial.fixed_through_180` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_through_180 {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n)
  (hs : OMA.DecimalMultinomial.decimalSum n ≤ 180) : n = 1 ∨ n = 1512
```

- `OMA.DecimalMultinomial.fixed_below_ten_pow_232` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_below_ten_pow_232 {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) (hlen : n < 10 ^ 232) :
  n = 1 ∨ n = 1512
```

### [`Res270.lean`](lean/unverified/Res270.lean)

**unverified (not standalone, imports `Boxes270.lean`, `Conclusions.lean`, `Cutoff.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Boxes270'

- `fixed_through_270` · line 11 · unverified · axioms unavailable

```lean
theorem fixed_through_270 {n : ℕ} (hn : a n = n) (hs : decimalSum n ≤ 270) : n = 1 ∨ n = 1512
```

- `fixed_below_ten_pow_390` · line 58 · unverified · axioms unavailable

```lean
theorem fixed_below_ten_pow_390 {n : ℕ} (hn : a n = n) (hlen : n < 10^390) : n = 1 ∨ n = 1512
```

### [`RowBench.lean`](lean/RowBench.lean)

**verified (not standalone, imports `HalfCheck.lean`).**

No named theorems or lemmas found.

### [`SmokeHalf.lean`](lean/SmokeHalf.lean)

**verified (not standalone, imports `HalfCheck.lean`).**

- `OMA.DecimalMultinomial.halfRows_intro` · line 8 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.halfRows_intro (B u : ℕ)
  (h :
    ∀ (x : Fin (B / 74 + 1)),
      ((List.range (B / 22 + 1)).all fun v =>
          if v < 2 * ↑x then true
          else
            (List.range (B / 12 + 1)).all fun h =>
              if (decide (h < v) || decide (h < 3 * ↑x) || decide (B < 8 * h + 9 * v + 7 * ↑x)) = true then true
              else exceedsCharge 12 (u * 2 ^ (B / 12 - h) * 3 ^ (B / 22 - v) * 7 ^ (B / 74 - ↑x)) B) =
        true) :
  halfRows B u = true
```

- `OMA.DecimalMultinomial.build_half` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.build_half (s B u : ℕ) (hB : halfCap s = B) (hg : s.factorial % divisor s B = 0)
  (hu : s.factorial / divisor s B = u) (hr : halfRows B u = true) : checkHalf s = true
```

- `OMA.DecimalMultinomial.half_45` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.half_45 : checkHalf 45 = true
```

### [`SmokeTwenty.lean`](lean/SmokeTwenty.lean)

**verified (not standalone, imports `Forty.lean`).**

- `OMA.DecimalMultinomial.twenty_585` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_585 : OMA.DecimalMultinomial.tooDense 585
```

### [`Suffix.lean`](lean/Suffix.lean)

**verified (not standalone, imports `Balance.lean`, `Res180.lean`).**

- `OMA.DecimalMultinomial.binary_sum_twenty_four` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.binary_sum_twenty_four (s : ℕ) (hs : 180 ≤ s) : 24 * (Nat.digits 2 s).sum < s
```

- `OMA.DecimalMultinomial.binary_valuation_without_four_eight` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.binary_valuation_without_four_eight {m t : ℕ} (hm : 0 < m)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m)
  (hs : 180 ≤ OMA.DecimalMultinomial.decimalSum m) : OMA.DecimalMultinomial.decimalSum m < 24 * m.factorization 2
```

- `OMA.DecimalMultinomial.forced_suffix` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.forced_suffix {m j : ℕ} (hm : 0 < m) (hu : ¬10 ∣ m) (hj : 0 < j) (he : j ≤ m.factorization 2) :
  2 ^ j ≤ m % 10 ^ j
```

- `OMA.DecimalMultinomial.forced_suffix_without_four_eight` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.forced_suffix_without_four_eight {m t j : ℕ} (hm : 0 < m) (hu : ¬10 ∣ m)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m)
  (hs : 180 ≤ OMA.DecimalMultinomial.decimalSum m) (hj : 0 < j) (hj' : 24 * j ≤ OMA.DecimalMultinomial.decimalSum m) :
  2 ^ j ≤ m % 10 ^ j
```

- `OMA.DecimalMultinomial.even_alphabet` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.even_alphabet {m t : ℕ} (hm : 0 < m) (hu : ¬10 ∣ m)
  (hd : ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 2 ∨ d = 6) (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) :
  10 ^ t * m = 1 ∨ 10 ^ t * m = 1512
```

### [`Twenty0.lean`](lean/Twenty0.lean)

**verified (not standalone, imports `Forty.lean`).**

- `OMA.DecimalMultinomial.twenty_333` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_333 : OMA.DecimalMultinomial.tooDense 333
```

- `OMA.DecimalMultinomial.twenty_342` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_342 : OMA.DecimalMultinomial.tooDense 342
```

- `OMA.DecimalMultinomial.twenty_387` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_387 : OMA.DecimalMultinomial.tooDense 387
```

- `OMA.DecimalMultinomial.twenty_441` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_441 : OMA.DecimalMultinomial.tooDense 441
```

- `OMA.DecimalMultinomial.twenty_513` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_513 : OMA.DecimalMultinomial.tooDense 513
```

- `OMA.DecimalMultinomial.twenty_540` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_540 : OMA.DecimalMultinomial.tooDense 540
```

- `OMA.DecimalMultinomial.twenty_621` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_621 : OMA.DecimalMultinomial.tooDense 621
```

- `OMA.DecimalMultinomial.twenty_684` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_684 : OMA.DecimalMultinomial.tooDense 684
```

- `OMA.DecimalMultinomial.twenty_711` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_711 : OMA.DecimalMultinomial.tooDense 711
```

- `OMA.DecimalMultinomial.twenty_765` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_765 : OMA.DecimalMultinomial.tooDense 765
```

- `OMA.DecimalMultinomial.twenty_882` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_882 : OMA.DecimalMultinomial.tooDense 882
```

- `OMA.DecimalMultinomial.twenty_891` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_891 : OMA.DecimalMultinomial.tooDense 891
```

- `OMA.DecimalMultinomial.twenty_963` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_963 : OMA.DecimalMultinomial.tooDense 963
```

- `OMA.DecimalMultinomial.twenty_990` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_990 : OMA.DecimalMultinomial.tooDense 990
```

- `OMA.DecimalMultinomial.twenty_1071` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1071 : OMA.DecimalMultinomial.tooDense 1071
```

- `OMA.DecimalMultinomial.twenty_1107` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1107 : OMA.DecimalMultinomial.tooDense 1107
```

- `OMA.DecimalMultinomial.twenty_1152` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1152 : OMA.DecimalMultinomial.tooDense 1152
```

- `OMA.DecimalMultinomial.twenty_1233` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1233 : OMA.DecimalMultinomial.tooDense 1233
```

- `OMA.DecimalMultinomial.twenty_1278` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1278 : OMA.DecimalMultinomial.tooDense 1278
```

- `OMA.DecimalMultinomial.twenty_1314` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1314 : OMA.DecimalMultinomial.tooDense 1314
```

- `OMA.DecimalMultinomial.twenty_1386` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1386 : OMA.DecimalMultinomial.tooDense 1386
```

- `OMA.DecimalMultinomial.twenty_1422` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1422 : OMA.DecimalMultinomial.tooDense 1422
```

- `OMA.DecimalMultinomial.twenty_1521` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1521 : OMA.DecimalMultinomial.tooDense 1521
```

### [`Twenty1.lean`](lean/Twenty1.lean)

**verified (not standalone, imports `Forty.lean`).**

- `OMA.DecimalMultinomial.twenty_423` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_423 : OMA.DecimalMultinomial.tooDense 423
```

- `OMA.DecimalMultinomial.twenty_450` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_450 : OMA.DecimalMultinomial.tooDense 450
```

- `OMA.DecimalMultinomial.twenty_531` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_531 : OMA.DecimalMultinomial.tooDense 531
```

- `OMA.DecimalMultinomial.twenty_576` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_576 : OMA.DecimalMultinomial.tooDense 576
```

- `OMA.DecimalMultinomial.twenty_630` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_630 : OMA.DecimalMultinomial.tooDense 630
```

- `OMA.DecimalMultinomial.twenty_666` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_666 : OMA.DecimalMultinomial.tooDense 666
```

- `OMA.DecimalMultinomial.twenty_756` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_756 : OMA.DecimalMultinomial.tooDense 756
```

- `OMA.DecimalMultinomial.twenty_774` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_774 : OMA.DecimalMultinomial.tooDense 774
```

- `OMA.DecimalMultinomial.twenty_819` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_819 : OMA.DecimalMultinomial.tooDense 819
```

- `OMA.DecimalMultinomial.twenty_828` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_828 : OMA.DecimalMultinomial.tooDense 828
```

- `OMA.DecimalMultinomial.twenty_855` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_855 : OMA.DecimalMultinomial.tooDense 855
```

- `OMA.DecimalMultinomial.twenty_909` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_909 : OMA.DecimalMultinomial.tooDense 909
```

- `OMA.DecimalMultinomial.twenty_936` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_936 : OMA.DecimalMultinomial.tooDense 936
```

- `OMA.DecimalMultinomial.twenty_1026` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1026 : OMA.DecimalMultinomial.tooDense 1026
```

- `OMA.DecimalMultinomial.twenty_1035` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1035 : OMA.DecimalMultinomial.tooDense 1035
```

- `OMA.DecimalMultinomial.twenty_1134` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1134 : OMA.DecimalMultinomial.tooDense 1134
```

- `OMA.DecimalMultinomial.twenty_1143` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1143 : OMA.DecimalMultinomial.tooDense 1143
```

- `OMA.DecimalMultinomial.twenty_1242` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1242 : OMA.DecimalMultinomial.tooDense 1242
```

- `OMA.DecimalMultinomial.twenty_1251` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1251 : OMA.DecimalMultinomial.tooDense 1251
```

- `OMA.DecimalMultinomial.twenty_1350` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1350 : OMA.DecimalMultinomial.tooDense 1350
```

- `OMA.DecimalMultinomial.twenty_1359` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1359 : OMA.DecimalMultinomial.tooDense 1359
```

- `OMA.DecimalMultinomial.twenty_1476` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1476 : OMA.DecimalMultinomial.tooDense 1476
```

- `OMA.DecimalMultinomial.twenty_1494` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1494 : OMA.DecimalMultinomial.tooDense 1494
```

### [`Twenty2.lean`](lean/Twenty2.lean)

**verified (not standalone, imports `Forty.lean`).**

- `OMA.DecimalMultinomial.twenty_315` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_315 : OMA.DecimalMultinomial.tooDense 315
```

- `OMA.DecimalMultinomial.twenty_360` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_360 : OMA.DecimalMultinomial.tooDense 360
```

- `OMA.DecimalMultinomial.twenty_432` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_432 : OMA.DecimalMultinomial.tooDense 432
```

- `OMA.DecimalMultinomial.twenty_468` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_468 : OMA.DecimalMultinomial.tooDense 468
```

- `OMA.DecimalMultinomial.twenty_495` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_495 : OMA.DecimalMultinomial.tooDense 495
```

- `OMA.DecimalMultinomial.twenty_549` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_549 : OMA.DecimalMultinomial.tooDense 549
```

- `OMA.DecimalMultinomial.twenty_558` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_558 : OMA.DecimalMultinomial.tooDense 558
```

- `OMA.DecimalMultinomial.twenty_702` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_702 : OMA.DecimalMultinomial.tooDense 702
```

- `OMA.DecimalMultinomial.twenty_747` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_747 : OMA.DecimalMultinomial.tooDense 747
```

- `OMA.DecimalMultinomial.twenty_792` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_792 : OMA.DecimalMultinomial.tooDense 792
```

- `OMA.DecimalMultinomial.twenty_864` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_864 : OMA.DecimalMultinomial.tooDense 864
```

- `OMA.DecimalMultinomial.twenty_918` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_918 : OMA.DecimalMultinomial.tooDense 918
```

- `OMA.DecimalMultinomial.twenty_927` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_927 : OMA.DecimalMultinomial.tooDense 927
```

- `OMA.DecimalMultinomial.twenty_1017` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1017 : OMA.DecimalMultinomial.tooDense 1017
```

- `OMA.DecimalMultinomial.twenty_1053` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1053 : OMA.DecimalMultinomial.tooDense 1053
```

- `OMA.DecimalMultinomial.twenty_1116` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1116 : OMA.DecimalMultinomial.tooDense 1116
```

- `OMA.DecimalMultinomial.twenty_1170` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1170 : OMA.DecimalMultinomial.tooDense 1170
```

- `OMA.DecimalMultinomial.twenty_1206` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1206 : OMA.DecimalMultinomial.tooDense 1206
```

- `OMA.DecimalMultinomial.twenty_1269` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1269 : OMA.DecimalMultinomial.tooDense 1269
```

- `OMA.DecimalMultinomial.twenty_1341` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1341 : OMA.DecimalMultinomial.tooDense 1341
```

- `OMA.DecimalMultinomial.twenty_1368` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1368 : OMA.DecimalMultinomial.tooDense 1368
```

- `OMA.DecimalMultinomial.twenty_1449` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1449 : OMA.DecimalMultinomial.tooDense 1449
```

- `OMA.DecimalMultinomial.twenty_1485` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1485 : OMA.DecimalMultinomial.tooDense 1485
```

### [`Twenty3.lean`](lean/Twenty3.lean)

**verified (not standalone, imports `Forty.lean`).**

- `OMA.DecimalMultinomial.twenty_279` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_279 : OMA.DecimalMultinomial.tooDense 279
```

- `OMA.DecimalMultinomial.twenty_306` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_306 : OMA.DecimalMultinomial.tooDense 306
```

- `OMA.DecimalMultinomial.twenty_351` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_351 : OMA.DecimalMultinomial.tooDense 351
```

- `OMA.DecimalMultinomial.twenty_369` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_369 : OMA.DecimalMultinomial.tooDense 369
```

- `OMA.DecimalMultinomial.twenty_396` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_396 : OMA.DecimalMultinomial.tooDense 396
```

- `OMA.DecimalMultinomial.twenty_459` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_459 : OMA.DecimalMultinomial.tooDense 459
```

- `OMA.DecimalMultinomial.twenty_477` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_477 : OMA.DecimalMultinomial.tooDense 477
```

- `OMA.DecimalMultinomial.twenty_486` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_486 : OMA.DecimalMultinomial.tooDense 486
```

- `OMA.DecimalMultinomial.twenty_567` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_567 : OMA.DecimalMultinomial.tooDense 567
```

- `OMA.DecimalMultinomial.twenty_594` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_594 : OMA.DecimalMultinomial.tooDense 594
```

- `OMA.DecimalMultinomial.twenty_720` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_720 : OMA.DecimalMultinomial.tooDense 720
```

- `OMA.DecimalMultinomial.twenty_846` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_846 : OMA.DecimalMultinomial.tooDense 846
```

- `OMA.DecimalMultinomial.twenty_945` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_945 : OMA.DecimalMultinomial.tooDense 945
```

- `OMA.DecimalMultinomial.twenty_1008` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1008 : OMA.DecimalMultinomial.tooDense 1008
```

- `OMA.DecimalMultinomial.twenty_1062` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1062 : OMA.DecimalMultinomial.tooDense 1062
```

- `OMA.DecimalMultinomial.twenty_1098` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1098 : OMA.DecimalMultinomial.tooDense 1098
```

- `OMA.DecimalMultinomial.twenty_1179` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1179 : OMA.DecimalMultinomial.tooDense 1179
```

- `OMA.DecimalMultinomial.twenty_1197` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1197 : OMA.DecimalMultinomial.tooDense 1197
```

- `OMA.DecimalMultinomial.twenty_1296` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1296 : OMA.DecimalMultinomial.tooDense 1296
```

- `OMA.DecimalMultinomial.twenty_1323` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1323 : OMA.DecimalMultinomial.tooDense 1323
```

- `OMA.DecimalMultinomial.twenty_1377` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1377 : OMA.DecimalMultinomial.tooDense 1377
```

- `OMA.DecimalMultinomial.twenty_1440` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1440 : OMA.DecimalMultinomial.tooDense 1440
```

- `OMA.DecimalMultinomial.twenty_1458` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1458 : OMA.DecimalMultinomial.tooDense 1458
```

### [`Twenty4.lean`](lean/Twenty4.lean)

**verified (not standalone, imports `Forty.lean`).**

- `OMA.DecimalMultinomial.twenty_288` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_288 : OMA.DecimalMultinomial.tooDense 288
```

- `OMA.DecimalMultinomial.twenty_297` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_297 : OMA.DecimalMultinomial.tooDense 297
```

- `OMA.DecimalMultinomial.twenty_324` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_324 : OMA.DecimalMultinomial.tooDense 324
```

- `OMA.DecimalMultinomial.twenty_414` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_414 : OMA.DecimalMultinomial.tooDense 414
```

- `OMA.DecimalMultinomial.twenty_585` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_585 : OMA.DecimalMultinomial.tooDense 585
```

- `OMA.DecimalMultinomial.twenty_612` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_612 : OMA.DecimalMultinomial.tooDense 612
```

- `OMA.DecimalMultinomial.twenty_639` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_639 : OMA.DecimalMultinomial.tooDense 639
```

- `OMA.DecimalMultinomial.twenty_648` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_648 : OMA.DecimalMultinomial.tooDense 648
```

- `OMA.DecimalMultinomial.twenty_675` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_675 : OMA.DecimalMultinomial.tooDense 675
```

- `OMA.DecimalMultinomial.twenty_738` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_738 : OMA.DecimalMultinomial.tooDense 738
```

- `OMA.DecimalMultinomial.twenty_783` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_783 : OMA.DecimalMultinomial.tooDense 783
```

- `OMA.DecimalMultinomial.twenty_801` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_801 : OMA.DecimalMultinomial.tooDense 801
```

- `OMA.DecimalMultinomial.twenty_972` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_972 : OMA.DecimalMultinomial.tooDense 972
```

- `OMA.DecimalMultinomial.twenty_981` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_981 : OMA.DecimalMultinomial.tooDense 981
```

- `OMA.DecimalMultinomial.twenty_1080` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1080 : OMA.DecimalMultinomial.tooDense 1080
```

- `OMA.DecimalMultinomial.twenty_1089` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1089 : OMA.DecimalMultinomial.tooDense 1089
```

- `OMA.DecimalMultinomial.twenty_1188` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1188 : OMA.DecimalMultinomial.tooDense 1188
```

- `OMA.DecimalMultinomial.twenty_1215` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1215 : OMA.DecimalMultinomial.tooDense 1215
```

- `OMA.DecimalMultinomial.twenty_1260` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1260 : OMA.DecimalMultinomial.tooDense 1260
```

- `OMA.DecimalMultinomial.twenty_1332` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1332 : OMA.DecimalMultinomial.tooDense 1332
```

- `OMA.DecimalMultinomial.twenty_1395` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1395 : OMA.DecimalMultinomial.tooDense 1395
```

- `OMA.DecimalMultinomial.twenty_1413` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1413 : OMA.DecimalMultinomial.tooDense 1413
```

- `OMA.DecimalMultinomial.twenty_1503` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1503 : OMA.DecimalMultinomial.tooDense 1503
```

### [`Twenty5.lean`](lean/Twenty5.lean)

**verified (not standalone, imports `Forty.lean`).**

- `OMA.DecimalMultinomial.twenty_378` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_378 : OMA.DecimalMultinomial.tooDense 378
```

- `OMA.DecimalMultinomial.twenty_405` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_405 : OMA.DecimalMultinomial.tooDense 405
```

- `OMA.DecimalMultinomial.twenty_504` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_504 : OMA.DecimalMultinomial.tooDense 504
```

- `OMA.DecimalMultinomial.twenty_522` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_522 : OMA.DecimalMultinomial.tooDense 522
```

- `OMA.DecimalMultinomial.twenty_603` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_603 : OMA.DecimalMultinomial.tooDense 603
```

- `OMA.DecimalMultinomial.twenty_657` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_657 : OMA.DecimalMultinomial.tooDense 657
```

- `OMA.DecimalMultinomial.twenty_693` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_693 : OMA.DecimalMultinomial.tooDense 693
```

- `OMA.DecimalMultinomial.twenty_729` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_729 : OMA.DecimalMultinomial.tooDense 729
```

- `OMA.DecimalMultinomial.twenty_810` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_810 : OMA.DecimalMultinomial.tooDense 810
```

- `OMA.DecimalMultinomial.twenty_837` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_837 : OMA.DecimalMultinomial.tooDense 837
```

- `OMA.DecimalMultinomial.twenty_873` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_873 : OMA.DecimalMultinomial.tooDense 873
```

- `OMA.DecimalMultinomial.twenty_900` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_900 : OMA.DecimalMultinomial.tooDense 900
```

- `OMA.DecimalMultinomial.twenty_954` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_954 : OMA.DecimalMultinomial.tooDense 954
```

- `OMA.DecimalMultinomial.twenty_999` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_999 : OMA.DecimalMultinomial.tooDense 999
```

- `OMA.DecimalMultinomial.twenty_1044` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1044 : OMA.DecimalMultinomial.tooDense 1044
```

- `OMA.DecimalMultinomial.twenty_1125` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1125 : OMA.DecimalMultinomial.tooDense 1125
```

- `OMA.DecimalMultinomial.twenty_1161` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1161 : OMA.DecimalMultinomial.tooDense 1161
```

- `OMA.DecimalMultinomial.twenty_1224` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1224 : OMA.DecimalMultinomial.tooDense 1224
```

- `OMA.DecimalMultinomial.twenty_1287` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1287 : OMA.DecimalMultinomial.tooDense 1287
```

- `OMA.DecimalMultinomial.twenty_1305` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1305 : OMA.DecimalMultinomial.tooDense 1305
```

- `OMA.DecimalMultinomial.twenty_1404` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1404 : OMA.DecimalMultinomial.tooDense 1404
```

- `OMA.DecimalMultinomial.twenty_1431` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1431 : OMA.DecimalMultinomial.tooDense 1431
```

- `OMA.DecimalMultinomial.twenty_1467` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1467 : OMA.DecimalMultinomial.tooDense 1467
```

- `OMA.DecimalMultinomial.twenty_1512` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.twenty_1512 : OMA.DecimalMultinomial.tooDense 1512
```

### [`Valuation.lean`](lean/Valuation.lean)

**verified (not standalone, imports `Work.lean`).**

- `OMA.DecimalMultinomial.denominator_pos` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.denominator_pos (ds : List ℕ) : 0 < (List.map Nat.factorial ds).prod
```

- `OMA.DecimalMultinomial.denominator_valuation_bound` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.denominator_valuation_bound (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  (List.map OMA.DecimalMultinomial.otherMass ds).sum + 12 * (List.map Nat.factorial ds).prod.factorization 2 ≤
    9 * ds.sum + 12 * (List.map Nat.factorial ds).prod.factorization 5
```

- `OMA.DecimalMultinomial.fixed_valuation_bound` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_valuation_bound {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) :
  have ds := Nat.digits 10 n;
  have s := ds.sum;
  (List.map OMA.DecimalMultinomial.otherMass ds).sum + 3 * (Nat.digits 5 s).sum + 12 * n.factorization 5 ≤
    12 * (Nat.digits 2 s).sum + 12 * n.factorization 2
```

- `OMA.DecimalMultinomial.shifted_valuation` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.shifted_valuation (p m t : ℕ) (hm : 0 < m) (hp : (Nat.factorization 10) p = 1) :
  (10 ^ t * m).factorization p = t + m.factorization p
```

- `OMA.DecimalMultinomial.stripped_valuation_bound` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.stripped_valuation_bound (m t : ℕ) (hm : 0 < m)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) :
  have ds := Nat.digits 10 m;
  (List.map OMA.DecimalMultinomial.otherMass ds).sum + 3 * (Nat.digits 5 ds.sum).sum + 12 * m.factorization 5 ≤
    12 * (Nat.digits 2 ds.sum).sum + 12 * m.factorization 2
```

- `OMA.DecimalMultinomial.binary_sum_large` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.binary_sum_large (s : ℕ) (hs : 64 ≤ s) : 12 * (Nat.digits 2 s).sum < s
```

- `OMA.DecimalMultinomial.digit_sum_obstruction` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.digit_sum_obstruction (s : ℕ) (hs : 45 ≤ s) :
  12 * (Nat.digits 2 s).sum < s + 3 * (Nat.digits 5 s).sum
```

- `OMA.DecimalMultinomial.sum_otherMass` · line 92 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.sum_otherMass {ds : List ℕ} (h₄ : 4 ∉ ds) (h₈ : 8 ∉ ds) :
  (List.map OMA.DecimalMultinomial.otherMass ds).sum = ds.sum
```

- `OMA.DecimalMultinomial.odd_sum_lt` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.odd_sum_lt (m t : ℕ) (hm : 0 < m) (hodd : ¬2 ∣ m) (h₄ : 4 ∉ Nat.digits 10 m)
  (h₈ : 8 ∉ Nat.digits 10 m) (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) : (Nat.digits 10 m).sum < 45
```

### [`Work.lean`](lean/Work.lean)

**verified.**

- `OMA.DecimalMultinomial.denominator_dvd` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.denominator_dvd (ds : List ℕ) : (List.map Nat.factorial ds).prod ∣ ds.sum.factorial
```

- `OMA.DecimalMultinomial.fixed_product` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_product {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) :
  n * (List.map Nat.factorial (Nat.digits 10 n)).prod = (Nat.digits 10 n).sum.factorial
```

- `OMA.DecimalMultinomial.denominator_places` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.denominator_places (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
  10 ^ ds.length * (List.map Nat.factorial ds).prod ≤ 10 ^ (ds.sum + List.count 0 ds)
```

- `OMA.DecimalMultinomial.fixed_factorial_lt` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.fixed_factorial_lt {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n) :
  (Nat.digits 10 n).sum.factorial < 10 ^ ((Nat.digits 10 n).sum + List.count 0 (Nat.digits 10 n))
```

- `OMA.DecimalMultinomial.trailing_le` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.trailing_le {n t : ℕ} (hn : OMA.S_oeis_a384955.a n = n) (ht : 10 ^ t ∣ n) :
  t ≤ (Nat.digits 10 n).sum / 4
```

- `OMA.DecimalMultinomial.trailing_digits` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.trailing_digits (m t : ℕ) (hm : 0 < m) :
  Nat.digits 10 (10 ^ t * m) = List.replicate t 0 ++ Nat.digits 10 m
```

- `OMA.DecimalMultinomial.factorial_lt_with_internal_zeros` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.factorial_lt_with_internal_zeros (m t : ℕ) (hm : 0 < m)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) :
  (Nat.digits 10 m).sum.factorial <
    10 ^ ((Nat.digits 10 m).sum + (Nat.digits 10 m).sum / 4 + List.count 0 (Nat.digits 10 m))
```

- `OMA.DecimalMultinomial.factorial_large` · line 79 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.factorial_large {s : ℕ} (hs : 45 ≤ s) : 10 ^ (s + s / 4) ≤ s.factorial
```

- `OMA.DecimalMultinomial.dense_sum_lt` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.dense_sum_lt (m t : ℕ) (hm : 0 < m) (hz : 0 ∉ Nat.digits 10 m)
  (hn : OMA.S_oeis_a384955.a (10 ^ t * m) = 10 ^ t * m) : (Nat.digits 10 m).sum < 45
```

- `OMA.DecimalMultinomial.compatible_self` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.compatible_self (k n : ℕ) :
  OMA.DecimalMultinomial.compatible k n (Nat.digits 10 n).sum (List.map Nat.factorial (Nat.digits 10 n)).prod = true
```

- `OMA.DecimalMultinomial.leaf_sound` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.leaf_sound {s q n : ℕ} (hs : (Nat.digits 10 n).sum = s)
  (hq : (List.map Nat.factorial (Nat.digits 10 n)).prod = q) (hn : OMA.S_oeis_a384955.a n = n)
  (hc : OMA.DecimalMultinomial.leaf s s.factorial q = true) : n = 1 ∨ n = 1512
```

- `OMA.DecimalMultinomial.remove_value` · line 140 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.remove_value (ds : List ℕ) (d : ℕ) :
  have rest := List.filter (fun x => x != d) ds;
  ds.sum = List.count d ds * d + rest.sum ∧
    (List.map Nat.factorial ds).prod = d.factorial ^ List.count d ds * (List.map Nat.factorial rest).prod
```

- `OMA.DecimalMultinomial.allDenominators_sound` · line 161 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.allDenominators_sound (test : ℕ → Bool) (k : ℕ) (ds : List ℕ) (q : ℕ) (hd : ∀ x ∈ ds, x ≤ k + 1)
  (hc : OMA.DecimalMultinomial.allDenominators test k ds.sum q = true) :
  test (q * (List.map Nat.factorial ds).prod) = true
```

- `OMA.DecimalMultinomial.checkSum_sound` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalMultinomial.checkSum_sound {n : ℕ} (hn : OMA.S_oeis_a384955.a n = n)
  (hc : OMA.DecimalMultinomial.checkSum (Nat.digits 10 n).sum = true) : n = 1 ∨ n = 1512
```

### [`Salvage.lean`](lean/unverified/Salvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `denominator_dvd` · line 13 · unverified · axioms unavailable

```lean
theorem denominator_dvd (ds : List ℕ) :
    (ds.map Nat.factorial).prod ∣ ds.sum.factorial
```

- `fixed_product` · line 21 · unverified · axioms unavailable

```lean
theorem fixed_product {n : ℕ} (hn : a n = n) :
    n * ((Nat.digits 10 n).map Nat.factorial).prod = (Nat.digits 10 n).sum.factorial
```

- `denominator_places` · line 27 · unverified · axioms unavailable

```lean
theorem denominator_places (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    10 ^ ds.length * (ds.map Nat.factorial).prod ≤ 10 ^ (ds.sum + ds.count 0)
```

- `fixed_factorial_lt` · line 46 · unverified · axioms unavailable

```lean
theorem fixed_factorial_lt {n : ℕ} (hn : a n = n) :
    (Nat.digits 10 n).sum.factorial <
      10 ^ ((Nat.digits 10 n).sum + (Nat.digits 10 n).count 0)
```

- `trailing_le` · line 56 · unverified · axioms unavailable

```lean
theorem trailing_le {n t : ℕ} (hn : a n = n) (ht : 10 ^ t ∣ n) :
    t ≤ (Nat.digits 10 n).sum / 4
```

- `trailing_digits` · line 66 · unverified · axioms unavailable

```lean
theorem trailing_digits (m t : ℕ) (hm : 0 < m) :
    Nat.digits 10 (10 ^ t * m) = List.replicate t 0 ++ Nat.digits 10 m
```

- `factorial_lt_with_internal_zeros` · line 74 · unverified · axioms unavailable

```lean
theorem factorial_lt_with_internal_zeros (m t : ℕ) (hm : 0 < m)
    (hn : a (10 ^ t * m) = 10 ^ t * m) :
    (Nat.digits 10 m).sum.factorial <
    10 ^ ((Nat.digits 10 m).sum + (Nat.digits 10 m).sum / 4 + (Nat.digits 10 m).count 0)
```

- `factorial_large` · line 84 · unverified · axioms unavailable

```lean
theorem factorial_large {s : ℕ} (hs : 45 ≤ s) : 10 ^ (s + s/4) ≤ s.factorial
```

- `dense_sum_lt` · line 102 · unverified · axioms unavailable

```lean
theorem dense_sum_lt (m t : ℕ) (hm : 0 < m) (hz : 0 ∉ Nat.digits 10 m)
    (hn : a (10 ^ t * m) = 10 ^ t * m) : (Nat.digits 10 m).sum < 45
```

- `compatible_self` · line 119 · unverified · axioms unavailable

```lean
theorem compatible_self (k n : ℕ) :
    compatible k n (Nat.digits 10 n).sum ((Nat.digits 10 n).map Nat.factorial).prod = true
```

- `leaf_sound` · line 134 · unverified · axioms unavailable

```lean
theorem leaf_sound {s q n : ℕ} (hs : (Nat.digits 10 n).sum = s)
    (hq : ((Nat.digits 10 n).map Nat.factorial).prod = q)
    (hn : a n = n) (hc : leaf s s.factorial q = true) : n = 1 ∨ n = 1512
```

- `remove_value` · line 146 · unverified · axioms unavailable

```lean
theorem remove_value (ds : List ℕ) (d : ℕ) :
    let rest
```

- `allDenominators_sound` · line 166 · unverified · axioms unavailable

```lean
theorem allDenominators_sound (test : ℕ → Bool) (k : ℕ) (ds : List ℕ) (q : ℕ)
    (hd : ∀ x ∈ ds, x ≤ k+1) (hc : allDenominators test k ds.sum q = true) :
    test (q * (ds.map Nat.factorial).prod) = true
```

- `checkSum_sound` · line 200 · unverified · axioms unavailable

```lean
theorem checkSum_sound {n : ℕ} (hn : a n = n) (hc : checkSum (Nat.digits 10 n).sum = true) :
    n = 1 ∨ n = 1512
```

- `split_check` · line 212 · unverified · axioms unavailable

```lean
theorem split_check {test : ℕ → Bool} {k s q : ℕ}
    (h : ∀ c : Fin (s/(k+2)+1),
      allDenominators test k (s-c.val*(k+2)) (q*(k+2).factorial^c.val) = true) :
    allDenominators test (k+1) s q = true
```

- `check_0` · line 220 · unverified · axioms unavailable

```lean
theorem check_0 : checkSum 0 = true
```

- `check_1` · line 222 · unverified · axioms unavailable

```lean
theorem check_1 : checkSum 1 = true
```

- `check_2` · line 224 · unverified · axioms unavailable

```lean
theorem check_2 : checkSum 2 = true
```

- `check_3` · line 226 · unverified · axioms unavailable

```lean
theorem check_3 : checkSum 3 = true
```

- `check_4` · line 228 · unverified · axioms unavailable

```lean
theorem check_4 : checkSum 4 = true
```

- `check_5` · line 230 · unverified · axioms unavailable

```lean
theorem check_5 : checkSum 5 = true
```

- `check_6` · line 232 · unverified · axioms unavailable

```lean
theorem check_6 : checkSum 6 = true
```

- `check_7` · line 234 · unverified · axioms unavailable

```lean
theorem check_7 : checkSum 7 = true
```

- `check_8` · line 236 · unverified · axioms unavailable

```lean
theorem check_8 : checkSum 8 = true
```

- `check_9` · line 238 · unverified · axioms unavailable

```lean
theorem check_9 : checkSum 9 = true
```

- `check_10` · line 240 · unverified · axioms unavailable

```lean
theorem check_10 : checkSum 10 = true
```

- `check_11` · line 242 · unverified · axioms unavailable

```lean
theorem check_11 : checkSum 11 = true
```

- `check_12` · line 244 · unverified · axioms unavailable

```lean
theorem check_12 : checkSum 12 = true
```

- `check_13` · line 246 · unverified · axioms unavailable

```lean
theorem check_13 : checkSum 13 = true
```

- `check_14` · line 248 · unverified · axioms unavailable

```lean
theorem check_14 : checkSum 14 = true
```

- `check_15` · line 250 · unverified · axioms unavailable

```lean
theorem check_15 : checkSum 15 = true
```

- `check_16` · line 252 · unverified · axioms unavailable

```lean
theorem check_16 : checkSum 16 = true
```

- `check_17` · line 254 · unverified · axioms unavailable

```lean
theorem check_17 : checkSum 17 = true
```

- `check_18` · line 256 · unverified · axioms unavailable

```lean
theorem check_18 : checkSum 18 = true
```

- `check_19` · line 258 · unverified · axioms unavailable

```lean
theorem check_19 : checkSum 19 = true
```

- `check_20` · line 263 · unverified · axioms unavailable

```lean
theorem check_20 : checkSum 20 = true
```

- `check_21` · line 268 · unverified · axioms unavailable

```lean
theorem check_21 : checkSum 21 = true
```

- `check_22` · line 273 · unverified · axioms unavailable

```lean
theorem check_22 : checkSum 22 = true
```

- `check_23` · line 278 · unverified · axioms unavailable

```lean
theorem check_23 : checkSum 23 = true
```

- `check_24` · line 283 · unverified · axioms unavailable

```lean
theorem check_24 : checkSum 24 = true
```

- `check_25` · line 288 · unverified · axioms unavailable

```lean
theorem check_25 : checkSum 25 = true
```

- `check_26` · line 293 · unverified · axioms unavailable

```lean
theorem check_26 : checkSum 26 = true
```

- `check_27` · line 298 · unverified · axioms unavailable

```lean
theorem check_27 : checkSum 27 = true
```

- `check_28` · line 303 · unverified · axioms unavailable

```lean
theorem check_28 : checkSum 28 = true
```

- `check_29` · line 308 · unverified · axioms unavailable

```lean
theorem check_29 : checkSum 29 = true
```

- `check_30` · line 313 · unverified · axioms unavailable

```lean
theorem check_30 : checkSum 30 = true
```

- `check_31` · line 318 · unverified · axioms unavailable

```lean
theorem check_31 : checkSum 31 = true
```

- `check_32` · line 323 · unverified · axioms unavailable

```lean
theorem check_32 : checkSum 32 = true
```

- `check_33` · line 328 · unverified · axioms unavailable

```lean
theorem check_33 : checkSum 33 = true
```

- `check_34` · line 333 · unverified · axioms unavailable

```lean
theorem check_34 : checkSum 34 = true
```

- `check_35` · line 338 · unverified · axioms unavailable

```lean
theorem check_35 : checkSum 35 = true
```

- `check_36` · line 343 · unverified · axioms unavailable

```lean
theorem check_36 : checkSum 36 = true
```

- `check_37` · line 348 · unverified · axioms unavailable

```lean
theorem check_37 : checkSum 37 = true
```

- `check_38` · line 353 · unverified · axioms unavailable

```lean
theorem check_38 : checkSum 38 = true
```

- `check_39` · line 358 · unverified · axioms unavailable

```lean
theorem check_39 : checkSum 39 = true
```

- `check_40` · line 363 · unverified · axioms unavailable

```lean
theorem check_40 : checkSum 40 = true
```

- `check_41` · line 368 · unverified · axioms unavailable

```lean
theorem check_41 : checkSum 41 = true
```

- `check_42` · line 373 · unverified · axioms unavailable

```lean
theorem check_42 : checkSum 42 = true
```

- `check_43` · line 378 · unverified · axioms unavailable

```lean
theorem check_43 : checkSum 43 = true
```

- `check_44` · line 383 · unverified · axioms unavailable

```lean
theorem check_44 : checkSum 44 = true
```

- `fixed_below_45` · line 389 · unverified · axioms unavailable

```lean
theorem fixed_below_45 {n : ℕ} (hs : (Nat.digits 10 n).sum < 45) (hn : OMA.S_oeis_a384955.a n = n) : n = 1 ∨ n = 1512
```

- `denominator_pos` · line 447 · unverified · axioms unavailable

```lean
theorem denominator_pos (ds : List ℕ) : 0 < (ds.map Nat.factorial).prod
```

- `denominator_valuation_bound` · line 453 · unverified · axioms unavailable

```lean
theorem denominator_valuation_bound (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map otherMass).sum + 12 * (ds.map Nat.factorial).prod.factorization 2 ≤
      9 * ds.sum + 12 * (ds.map Nat.factorial).prod.factorization 5
```

- `fixed_valuation_bound` · line 468 · unverified · axioms unavailable

```lean
theorem fixed_valuation_bound {n : ℕ} (hn : a n = n) :
    let ds
```

- `shifted_valuation` · line 493 · unverified · axioms unavailable

```lean
theorem shifted_valuation (p m t : ℕ) (hm : 0 < m)
    (hp : (10 : ℕ).factorization p = 1) :
    (10^t*m).factorization p = t + m.factorization p
```

- `stripped_valuation_bound` · line 499 · unverified · axioms unavailable

```lean
theorem stripped_valuation_bound (m t : ℕ) (hm : 0 < m) (hn : a (10^t*m) = 10^t*m) :
    let ds
```

- `binary_sum_large` · line 510 · unverified · axioms unavailable

```lean
theorem binary_sum_large (s : ℕ) (hs : 64 ≤ s) : 12*(Nat.digits 2 s).sum < s
```

- `digit_sum_obstruction` · line 521 · unverified · axioms unavailable

```lean
theorem digit_sum_obstruction (s : ℕ) (hs : 45 ≤ s) :
    12*(Nat.digits 2 s).sum < s + 3*(Nat.digits 5 s).sum
```

- `sum_otherMass` · line 530 · unverified · axioms unavailable

```lean
theorem sum_otherMass {ds : List ℕ} (h₄ : 4 ∉ ds) (h₈ : 8 ∉ ds) :
    (ds.map otherMass).sum = ds.sum
```

- `odd_sum_lt` · line 540 · unverified · axioms unavailable

```lean
theorem odd_sum_lt (m t : ℕ) (hm : 0 < m) (hodd : ¬ 2 ∣ m)
    (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m) (hn : a (10^t*m) = 10^t*m) :
    (Nat.digits 10 m).sum < 45
```

- `denominator_three` · line 556 · unverified · axioms unavailable

```lean
theorem denominator_three (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod.factorization 3 ≤ ds.sum/3 + ds.sum/9
```

- `factorial_three_lower` · line 568 · unverified · axioms unavailable

```lean
theorem factorial_three_lower (s : ℕ) : s/3 + s/9 + s/27 ≤ s.factorial.factorization 3
```

- `three_factor_fixed` · line 580 · unverified · axioms unavailable

```lean
theorem three_factor_fixed {n : ℕ} (hn : a n = n) :
    (Nat.digits 10 n).sum/27 ≤ n.factorization 3
```

- `nine_dvd_sum` · line 591 · unverified · axioms unavailable

```lean
theorem nine_dvd_sum {n : ℕ} (hn : a n = n) (hs : 54 ≤ (Nat.digits 10 n).sum) :
    9 ∣ (Nat.digits 10 n).sum
```

- `weight_places` · line 616 · unverified · axioms unavailable

```lean
theorem weight_places (b : ℕ) (he : digitEstimate b) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < 10) :
    10^((ds.map (weight b)).sum + b*(ds.map nonzeroPlace).sum) * (ds.map Nat.factorial).prod^8 ≤
      10^(b*ds.sum + 8*(ds.map Nat.factorial).prod.factorization 5)
```

- `fixed_budget` · line 630 · unverified · axioms unavailable

```lean
theorem fixed_budget (b m t : ℕ) (he : digitEstimate b) (hm : 0 < m)
    (hr : 8*(Nat.digits 10 m).length ≤ b*((Nat.digits 10 m).map nonzeroPlace).sum)
    (hn : a (10^t*m) = 10^t*m) :
    let ds
```

- `factorial_sparse_tail` · line 676 · unverified · axioms unavailable

```lean
theorem factorial_sparse_tail {s : ℕ} (hs : 479 ≤ s) :
    2*s+s/4 ≤ Nat.log 10 s.factorial
```

- `three_dvd_sum` · line 696 · unverified · axioms unavailable

```lean
theorem three_dvd_sum {n : ℕ} (hn : a n = n) (hs : 27 ≤ (Nat.digits 10 n).sum) :
    3 ∣ (Nat.digits 10 n).sum
```

- `stripBlock_profile` · line 709 · unverified · axioms unavailable

```lean
theorem stripBlock_profile (n k : ℕ) : profile (stripBlock n k) = profile n
```

- `compact_profile` · line 725 · unverified · axioms unavailable

```lean
theorem compact_profile (n : ℕ) : profile (compact n) = profile n
```

- `fastLeaf_sound` · line 736 · unverified · axioms unavailable

```lean
theorem fastLeaf_sound {n : ℕ} (hn : a n = n)
    (hc : fastLeaf (profile n).1 (profile n).1.factorial (profile n).2 = true) :
    n = 1 ∨ n = 1512
```

- `remove_weight` · line 746 · unverified · axioms unavailable

```lean
theorem remove_weight (w : ℕ → ℕ) (ds : List ℕ) (d : ℕ) :
    (ds.map w).sum = ds.count d * w d + ((ds.filter (· != d)).map w).sum
```

- `weightedDenominators_sound` · line 766 · unverified · axioms unavailable

```lean
theorem weightedDenominators_sound (w : ℕ → ℕ) (test : ℕ → Bool) (k : ℕ)
    (ds : List ℕ) (b q : ℕ) (hd : ∀ x ∈ ds, x ≤ k+1) (hb : (ds.map w).sum ≤ b)
    (hc : weightedDenominators w test k ds.sum b q = true) :
    test (q*(ds.map Nat.factorial).prod) = true
```

- `checkDensity_sound` · line 811 · unverified · axioms unavailable

```lean
theorem checkDensity_sound (b m t : ℕ) (he : digitEstimate b) (hm : 0 < m)
    (hr : 8*(Nat.digits 10 m).length ≤ b*((Nat.digits 10 m).map nonzeroPlace).sum)
    (hn : a (10^t*m) = 10^t*m) (hs : 45 ≤ (Nat.digits 10 m).sum)
    (hc : checkDensity b (Nat.digits 10 m).sum = true) :
    10^t*m = 1 ∨ 10^t*m = 1512
```

- `decimalSum_step` · line 853 · unverified · axioms unavailable

```lean
theorem decimalSum_step (n : ℕ) : decimalSum n = n%10 + decimalSum (n/10)
```

- `decimalSum_add_carry` · line 858 · unverified · axioms unavailable

```lean
theorem decimalSum_add_carry (u v c : ℕ) (hc : c ≤ 1) :
    decimalSum (u+v+c) ≤ decimalSum u + decimalSum v + c
```

- `decimalSum_add` · line 873 · unverified · axioms unavailable

```lean
theorem decimalSum_add (u v : ℕ) : decimalSum (u+v) ≤ decimalSum u + decimalSum v
```

- `sum_of_digits` · line 876 · unverified · axioms unavailable

```lean
theorem sum_of_digits (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    decimalSum (Nat.ofDigits 10 ds) = ds.sum
```

- `decimalSum_split` · line 887 · unverified · axioms unavailable

```lean
theorem decimalSum_split (n k : ℕ) :
    decimalSum (n%10^k) + decimalSum (n/10^k) = decimalSum n
```

- `folded_sum_le` · line 898 · unverified · axioms unavailable

```lean
theorem folded_sum_le (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    decimalSum (positiveResidue n (10^k-1)) ≤ decimalSum n
```

- `denominator_decomposition` · line 943 · unverified · axioms unavailable

```lean
theorem denominator_decomposition (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod =
      2^(total delta ds) * 10^(total fives ds) * 3^(total threes ds) * 7^(total sevens ds)
```

- `fixed_proxy` · line 960 · unverified · axioms unavailable

```lean
theorem fixed_proxy {n : ℕ} (hn : a n = n) :
    let ds
```

- `fixed_folded` · line 981 · unverified · axioms unavailable

```lean
theorem fixed_folded {n : ℕ} (hn : a n = n) (k : ℕ) (hk : 0 < k) :
    let ds
```

- `signature_bounds` · line 993 · unverified · axioms unavailable

```lean
theorem signature_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    4*total delta ds ≤ 3*ds.sum ∧
    9*total threes ds ≤ 4*ds.sum ∧ 7*total sevens ds ≤ ds.sum ∧
    total threes ds ≤ total delta ds ∧ 2*total sevens ds ≤ total threes ds ∧
    3*total sevens ds ≤ total delta ds
```

- `charge_eq` · line 1019 · unverified · axioms unavailable

```lean
theorem charge_eq (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    total charge ds = total (weight 16) ds
```

- `charge_bounds` · line 1024 · unverified · axioms unavailable

```lean
theorem charge_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    12*total delta ds ≤ total charge ds ∧ 22*total threes ds ≤ total charge ds ∧
    74*total sevens ds ≤ total charge ds ∧
    8*total delta ds+9*total threes ds+7*total sevens ds ≤ total charge ds
```

- `total_shift` · line 1039 · unverified · axioms unavailable

```lean
theorem total_shift (f : ℕ → ℕ) (hf : f 0 = 0) (m t : ℕ) :
    total f (Nat.digits 10 (10^t*m)) = total f (Nat.digits 10 m)
```

- `scaled_candidate` · line 1045 · unverified · axioms unavailable

```lean
theorem scaled_candidate (n c H V X : ℕ) (hn : a n = n) :
    let ds
```

- `decimalTotal_step` · line 1073 · unverified · axioms unavailable

```lean
theorem decimalTotal_step (f : ℕ → ℕ) (hf : f 0 = 0) (n : ℕ) :
    decimalTotal f n = f (n%10) + decimalTotal f (n/10)
```

- `blockCharge_table` · line 1084 · unverified · axioms unavailable

```lean
theorem blockCharge_table : ∀ d : Fin 1000, blockCharge d.val =
    charge (d.val%10) + charge (d.val/10%10) + charge (d.val/100)
```

- `charge_step` · line 1087 · unverified · axioms unavailable

```lean
theorem charge_step (n : ℕ) :
    decimalTotal charge n = blockCharge (n%1000) + decimalTotal charge (n/1000)
```

- `exceedsCharge_sound` · line 1103 · unverified · axioms unavailable

```lean
theorem exceedsCharge_sound (k n b : ℕ) (hh : exceedsCharge k n b = true) :
    b < decimalTotal charge n
```

- `halfRows_sound` · line 1141 · unverified · axioms unavailable

```lean
theorem halfRows_sound {B u h v x : ℕ} (hc : halfRows B u = true)
    (hh : 12*h ≤ B) (hv : 22*v ≤ B) (hx : 74*x ≤ B)
    (hvh : v ≤ h) (hxv : 2*x ≤ v) (hxh : 3*x ≤ h) (hc' : 8*h+9*v+7*x ≤ B) :
    B < decimalTotal charge (u * 2^(B/12-h) * 3^(B/22-v) * 7^(B/74-x))
```

- `checkHalf_sound` · line 1154 · unverified · axioms unavailable

```lean
theorem checkHalf_sound (m t : ℕ) (hm : 0 < m)
    (hr : (Nat.digits 10 m).length ≤ 2*total nonzeroPlace (Nat.digits 10 m))
    (hn : a (10^t*m) = 10^t*m) (hs : 45 ≤ (Nat.digits 10 m).sum)
    (hc : checkHalf (Nat.digits 10 m).sum = true) : False
```

- `halfRows_intro` · line 1216 · unverified · axioms unavailable

```lean
theorem halfRows_intro (B u : ℕ) (h : ∀ x : Fin (B/74+1),
    (List.range (B/22+1)).all (fun v =>
      if v < 2*x.val then true else
        (List.range (B/12+1)).all fun h =>
          if h < v || h < 3*x.val || B < 8*h+9*v+7*x.val then true else
          exceedsCharge 12 (u*2^(B/12-h)*3^(B/22-v)*7^(B/74-x.val)) B) = true) :
    halfRows B u = true
```

- `build_half` · line 1224 · unverified · axioms unavailable

```lean
theorem build_half (s B u : ℕ) (hB : halfCap s = B)
    (hg : s.factorial % divisor s B = 0) (hu : s.factorial / divisor s B = u)
    (hr : halfRows B u = true) : checkHalf s = true
```

- `half_45` · line 1234 · unverified · axioms unavailable

```lean
private theorem half_45 : checkHalf 45 = true
```

- `half_48` · line 1240 · unverified · axioms unavailable

```lean
private theorem half_48 : checkHalf 48 = true
```

- `half_51` · line 1246 · unverified · axioms unavailable

```lean
private theorem half_51 : checkHalf 51 = true
```

- `half_54` · line 1252 · unverified · axioms unavailable

```lean
private theorem half_54 : checkHalf 54 = true
```

- `half_63` · line 1258 · unverified · axioms unavailable

```lean
private theorem half_63 : checkHalf 63 = true
```

- `half_72` · line 1264 · unverified · axioms unavailable

```lean
private theorem half_72 : checkHalf 72 = true
```

- `half_81` · line 1270 · unverified · axioms unavailable

```lean
private theorem half_81 : checkHalf 81 = true
```

- `half_90` · line 1276 · unverified · axioms unavailable

```lean
private theorem half_90 : checkHalf 90 = true
```

- `half_99` · line 1282 · unverified · axioms unavailable

```lean
private theorem half_99 : checkHalf 99 = true
```

- `half_108` · line 1288 · unverified · axioms unavailable

```lean
private theorem half_108 : checkHalf 108 = true
```

- `half_117` · line 1294 · unverified · axioms unavailable

```lean
private theorem half_117 : checkHalf 117 = true
```

- `half_126` · line 1300 · unverified · axioms unavailable

```lean
private theorem half_126 : checkHalf 126 = true
```

- `half_135` · line 1306 · unverified · axioms unavailable

```lean
private theorem half_135 : checkHalf 135 = true
```

- `half_144` · line 1312 · unverified · axioms unavailable

```lean
private theorem half_144 : checkHalf 144 = true
```

- `half_153` · line 1318 · unverified · axioms unavailable

```lean
private theorem half_153 : checkHalf 153 = true
```

- `half_162` · line 1324 · unverified · axioms unavailable

```lean
private theorem half_162 : checkHalf 162 = true
```

- `half_171` · line 1330 · unverified · axioms unavailable

```lean
private theorem half_171 : checkHalf 171 = true
```

- `half_180` · line 1336 · unverified · axioms unavailable

```lean
private theorem half_180 : checkHalf 180 = true
```

- `half_189` · line 1342 · unverified · axioms unavailable

```lean
private theorem half_189 : checkHalf 189 = true
```

- `half_198` · line 1348 · unverified · axioms unavailable

```lean
private theorem half_198 : checkHalf 198 = true
```

- `half_207` · line 1354 · unverified · axioms unavailable

```lean
private theorem half_207 : checkHalf 207 = true
```

- `half_216` · line 1360 · unverified · axioms unavailable

```lean
private theorem half_216 : checkHalf 216 = true
```

- `half_225` · line 1366 · unverified · axioms unavailable

```lean
private theorem half_225 : checkHalf 225 = true
```

- `half_234` · line 1372 · unverified · axioms unavailable

```lean
private theorem half_234 : checkHalf 234 = true
```

- `half_243` · line 1378 · unverified · axioms unavailable

```lean
private theorem half_243 : checkHalf 243 = true
```

- `half_252` · line 1384 · unverified · axioms unavailable

```lean
private theorem half_252 : checkHalf 252 = true
```

- `half_261` · line 1390 · unverified · axioms unavailable

```lean
private theorem half_261 : checkHalf 261 = true
```

- `half_270` · line 1396 · unverified · axioms unavailable

```lean
private theorem half_270 : checkHalf 270 = true
```

- `half_279` · line 1402 · unverified · axioms unavailable

```lean
private theorem half_279 : checkHalf 279 = true
```

- `half_288` · line 1408 · unverified · axioms unavailable

```lean
private theorem half_288 : checkHalf 288 = true
```

- `half_297` · line 1414 · unverified · axioms unavailable

```lean
private theorem half_297 : checkHalf 297 = true
```

- `half_306` · line 1420 · unverified · axioms unavailable

```lean
private theorem half_306 : checkHalf 306 = true
```

- `half_315` · line 1426 · unverified · axioms unavailable

```lean
private theorem half_315 : checkHalf 315 = true
```

- `half_324` · line 1432 · unverified · axioms unavailable

```lean
private theorem half_324 : checkHalf 324 = true
```

- `half_333` · line 1438 · unverified · axioms unavailable

```lean
private theorem half_333 : checkHalf 333 = true
```

- `half_342` · line 1444 · unverified · axioms unavailable

```lean
private theorem half_342 : checkHalf 342 = true
```

- `half_351` · line 1450 · unverified · axioms unavailable

```lean
private theorem half_351 : checkHalf 351 = true
```

- `half_360` · line 1456 · unverified · axioms unavailable

```lean
private theorem half_360 : checkHalf 360 = true
```

- `half_369` · line 1462 · unverified · axioms unavailable

```lean
private theorem half_369 : checkHalf 369 = true
```

- `half_378` · line 1468 · unverified · axioms unavailable

```lean
private theorem half_378 : checkHalf 378 = true
```

- `half_387` · line 1474 · unverified · axioms unavailable

```lean
private theorem half_387 : checkHalf 387 = true
```

- `half_396` · line 1480 · unverified · axioms unavailable

```lean
private theorem half_396 : checkHalf 396 = true
```

- `half_405` · line 1486 · unverified · axioms unavailable

```lean
private theorem half_405 : checkHalf 405 = true
```

- `half_414` · line 1492 · unverified · axioms unavailable

```lean
private theorem half_414 : checkHalf 414 = true
```

- `half_423` · line 1498 · unverified · axioms unavailable

```lean
private theorem half_423 : checkHalf 423 = true
```

- `half_432` · line 1504 · unverified · axioms unavailable

```lean
private theorem half_432 : checkHalf 432 = true
```

- `half_441` · line 1510 · unverified · axioms unavailable

```lean
private theorem half_441 : checkHalf 441 = true
```

- `half_450` · line 1516 · unverified · axioms unavailable

```lean
private theorem half_450 : checkHalf 450 = true
```

- `half_459` · line 1522 · unverified · axioms unavailable

```lean
private theorem half_459 : checkHalf 459 = true
```

- `half_468` · line 1528 · unverified · axioms unavailable

```lean
private theorem half_468 : checkHalf 468 = true
```

- `half_477` · line 1534 · unverified · axioms unavailable

```lean
private theorem half_477 : checkHalf 477 = true
```

- `checked_half_range` · line 1540 · unverified · axioms unavailable

```lean
theorem checked_half_range {s : ℕ} (hl : 45 ≤ s) (hu : s < 479) (h₃ : 3 ∣ s)
    (h₉ : 54 ≤ s → 9 ∣ s) : checkHalf s = true
```

- `half_nonzero` · line 1601 · unverified · axioms unavailable

```lean
theorem half_nonzero (m t : ℕ) (hm : 0 < m)
    (hr : (Nat.digits 10 m).length ≤ 2*total nonzeroPlace (Nat.digits 10 m))
    (hn : OMA.S_oeis_a384955.a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512
```

- `shifted_a` · line 1647 · unverified · axioms unavailable

```lean
theorem shifted_a (n t : ℕ) : a (10^t*n) = a n
```

- `shifted_signature` · line 1652 · unverified · axioms unavailable

```lean
theorem shifted_signature (n t : ℕ) : signature (10^t*n) = signature n
```

- `stripped_a` · line 1658 · unverified · axioms unavailable

```lean
theorem stripped_a (n : ℕ) : a (stripped n) = a n
```

- `stripped_signature` · line 1662 · unverified · axioms unavailable

```lean
theorem stripped_signature (n : ℕ) : signature (stripped n) = signature n
```

- `candidate_of_signature` · line 1666 · unverified · axioms unavailable

```lean
theorem candidate_of_signature (n : ℕ) : candidate (signature n) = stripped (a n)
```

- `self_consistent_fixed` · line 1683 · unverified · axioms unavailable

```lean
theorem self_consistent_fixed {z : Signature} (hc : signature (candidate z) = z) :
    a (a (candidate z)) = a (candidate z)
```

- `signature_reformulation` · line 1691 · unverified · axioms unavailable

```lean
theorem signature_reformulation :
    (type_of% @OMA.S_oeis_a384955.main) ↔
    ∀ z : Signature, signature (candidate z) = z → candidate z = 1 ∨ candidate z = 1512
```

- `self_pow_bound` · line 1722 · unverified · axioms unavailable

```lean
theorem self_pow_bound (s : ℕ) : s^s ≤ 4^s*s.factorial
```

- `many_internal_zeros` · line 1730 · unverified · axioms unavailable

```lean
theorem many_internal_zeros (m t : ℕ) (hm : 0 < m) (hn : a (10^t*m) = 10^t*m) :
    let ds
```

- `arbitrarily_sparse` · line 1756 · unverified · axioms unavailable

```lean
theorem arbitrarily_sparse (m t k : ℕ) (hm : 0 < m) (hn : a (10^t*m) = 10^t*m)
    (hs : 10^(k+3) ≤ (Nat.digits 10 m).sum) :
    k*(Nat.digits 10 m).sum < (Nat.digits 10 m).count 0
```

- `factorial_ninth` · line 1769 · unverified · axioms unavailable

```lean
theorem factorial_ninth (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod^9 ≤ (Nat.factorial 9)^ds.sum
```

- `fixed_magnitude` · line 1779 · unverified · axioms unavailable

```lean
theorem fixed_magnitude {n : ℕ} (hn : a n = n) :
    let s
```

- `growing_factorial_ratio` · line 1792 · unverified · axioms unavailable

```lean
theorem growing_factorial_ratio (C k s : ℕ) (hk : 0 < k) (hs : 9*k ≤ s)
    (hC : C*(Nat.factorial 9)^k ≤ (9*k).factorial) :
    C^9*(Nat.factorial 9)^s ≤ s.factorial^9
```

- `magnitude_from_sum` · line 1808 · unverified · axioms unavailable

```lean
theorem magnitude_from_sum {n : ℕ} (hn : a n = n) (k : ℕ) (hk : 0 < k)
    (hs : 9*k ≤ (Nat.digits 10 n).sum) :
    (9*k).factorial/(Nat.factorial 9)^k ≤ n
```

- `fits_digits` · line 1826 · unverified · axioms unavailable

```lean
theorem fits_digits (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    fit ds.sum (total delta ds) (total threes ds) (total sevens ds)
```

- `chunk_sum_step` · line 1841 · unverified · axioms unavailable

```lean
theorem chunk_sum_step (n : ℕ) : decimalSum n = chunkSum (n%1000) + decimalSum (n/1000)
```

- `exceedsSum_sound` · line 1853 · unverified · axioms unavailable

```lean
theorem exceedsSum_sound (k n s : ℕ) (h : exceedsSum k n s = true) : s < decimalSum n
```

- `doubleSweep_sound` · line 1868 · unverified · axioms unavailable

```lean
theorem doubleSweep_sound (s k n j : ℕ) (hj : j < k) (hc : doubleSweep s k n = true) :
    s < decimalSum (n*2^j)
```

- `fit_interval` · line 1886 · unverified · axioms unavailable

```lean
theorem fit_interval {s h v x : ℕ} (hf : fit s h v x) (_hh : 4*h ≤ 3*s) :
    lowerH s v x ≤ h ∧ h ≤ upperH s v x
```

- `boxTable_sound` · line 1902 · unverified · axioms unavailable

```lean
theorem boxTable_sound {s u h v x : ℕ} (hc : boxTable s u = true)
    (hh : 4*h ≤ 3*s) (hv : 9*v ≤ 4*s) (hx : 7*x ≤ s) (hf : fit s h v x) :
    s < decimalSum (u*2^(3*s/4-h)*3^(4*s/9-v)*7^(s/7-x))
```

- `elimination` · line 1919 · unverified · axioms unavailable

```lean
theorem elimination (s c u : ℕ)
    (he : u * (10^c*2^(3*s/4)*3^(4*s/9)*7^(s/7)) = s.factorial)
    (ht : boxTable s u = true) : excluded s
```

- `boxFromGroups` · line 1953 · unverified · axioms unavailable

```lean
theorem boxFromGroups (s u w g : ℕ) (hw : 0 < w) (hc : 4*s/9 < w*g)
    (h : ∀ x : Fin (s/7+1), ∀ k : Fin g, boxGroup s u x.val w k.val = true) :
    boxTable s u = true
```

- `exclude_45` · line 1974 · unverified · axioms unavailable

```lean
theorem exclude_45 : excluded 45
```

- `exclude_48` · line 1980 · unverified · axioms unavailable

```lean
theorem exclude_48 : excluded 48
```

- `exclude_51` · line 1986 · unverified · axioms unavailable

```lean
theorem exclude_51 : excluded 51
```

- `exclude_54` · line 1992 · unverified · axioms unavailable

```lean
theorem exclude_54 : excluded 54
```

- `exclude_63` · line 1998 · unverified · axioms unavailable

```lean
theorem exclude_63 : excluded 63
```

- `exclude_72` · line 2004 · unverified · axioms unavailable

```lean
theorem exclude_72 : excluded 72
```

- `exclude_81` · line 2010 · unverified · axioms unavailable

```lean
theorem exclude_81 : excluded 81
```

- `exclude_90` · line 2016 · unverified · axioms unavailable

```lean
theorem exclude_90 : excluded 90
```

- `exclude_99` · line 2029 · unverified · axioms unavailable

```lean
theorem exclude_99 : excluded 99
```

- `exclude_108` · line 2035 · unverified · axioms unavailable

```lean
theorem exclude_108 : excluded 108
```

- `exclude_117` · line 2041 · unverified · axioms unavailable

```lean
theorem exclude_117 : excluded 117
```

- `exclude_126` · line 2047 · unverified · axioms unavailable

```lean
theorem exclude_126 : excluded 126
```

- `exclude_135` · line 2053 · unverified · axioms unavailable

```lean
theorem exclude_135 : excluded 135
```

- `exclude_144` · line 2059 · unverified · axioms unavailable

```lean
theorem exclude_144 : excluded 144
```

- `exclude_153` · line 2065 · unverified · axioms unavailable

```lean
theorem exclude_153 : excluded 153
```

- `exclude_162` · line 2071 · unverified · axioms unavailable

```lean
theorem exclude_162 : excluded 162
```

- `exclude_171` · line 2077 · unverified · axioms unavailable

```lean
theorem exclude_171 : excluded 171
```

- `exclude_180` · line 2083 · unverified · axioms unavailable

```lean
theorem exclude_180 : excluded 180
```

- `exclude_189` · line 2096 · unverified · axioms unavailable

```lean
theorem exclude_189 : excluded 189
```

- `exclude_198` · line 2102 · unverified · axioms unavailable

```lean
theorem exclude_198 : excluded 198
```

- `exclude_207` · line 2108 · unverified · axioms unavailable

```lean
theorem exclude_207 : excluded 207
```

- `exclude_216` · line 2114 · unverified · axioms unavailable

```lean
theorem exclude_216 : excluded 216
```

- `exclude_225` · line 2120 · unverified · axioms unavailable

```lean
theorem exclude_225 : excluded 225
```

- `exclude_234` · line 2126 · unverified · axioms unavailable

```lean
theorem exclude_234 : excluded 234
```

- `exclude_243` · line 2132 · unverified · axioms unavailable

```lean
theorem exclude_243 : excluded 243
```

- `exclude_252` · line 2138 · unverified · axioms unavailable

```lean
theorem exclude_252 : excluded 252
```

- `exclude_261` · line 2144 · unverified · axioms unavailable

```lean
theorem exclude_261 : excluded 261
```

- `exclude_270` · line 2150 · unverified · axioms unavailable

```lean
theorem exclude_270 : excluded 270
```

- `named_fixed` · line 2162 · unverified · axioms unavailable

```lean
theorem named_fixed {n : ℕ} (h : n = 1 ∨ n = 1512) : a n = n
```

- `fixed_no_internal_zeros` · line 2165 · unverified · axioms unavailable

```lean
theorem fixed_no_internal_zeros (m t : ℕ) (hm : 0 < m) (hz : 0 ∉ Nat.digits 10 m) :
    a (10^t*m) = 10^t*m ↔ 10^t*m = 1 ∨ 10^t*m = 1512
```

- `fixed_odd_without_four_eight` · line 2170 · unverified · axioms unavailable

```lean
theorem fixed_odd_without_four_eight (m t : ℕ) (hm : 0 < m) (hodd : ¬ 2 ∣ m)
    (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m) :
    a (10^t*m) = 10^t*m ↔ 10^t*m = 1 ∨ 10^t*m = 1512
```

- `fixed_injective` · line 2182 · unverified · axioms unavailable

```lean
theorem fixed_injective {n m : ℕ} (hn : a n = n) (hm : a m = m)
    (he : signature n = signature m) : n = m
```

- `sum_le_length` · line 2189 · unverified · axioms unavailable

```lean
theorem sum_le_length (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) : ds.sum ≤ 9*ds.length
```

- `signature_digit_bound` · line 2198 · unverified · axioms unavailable

```lean
theorem signature_digit_bound (n L : ℕ) (hn : n < 10^L) :
    let z
```

- `fixed_count_bound` · line 2211 · unverified · axioms unavailable

```lean
theorem fixed_count_bound (L : ℕ) : Fintype.card (FixedBelow L) ≤ (9*L+1)^4
```

- `fixed_through_270` · line 2241 · unverified · axioms unavailable

```lean
theorem fixed_through_270 {n : ℕ} (hn : a n = n) (hs : decimalSum n ≤ 270) : n = 1 ∨ n = 1512
```

- `fixed_below_ten_pow_390` · line 2288 · unverified · axioms unavailable

```lean
theorem fixed_below_ten_pow_390 {n : ℕ} (hn : a n = n) (hlen : n < 10^390) : n = 1 ∨ n = 1512
```

## Beaten and unfiled work

- [`oeis-a384955.lean`](unfiled/oeis-a384955.lean) · unfiled · Proof attempt for A384955: a(n) is the multinomial coefficient of the digits of n. · `type_of% @OMA.S_oeis_a384955.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
