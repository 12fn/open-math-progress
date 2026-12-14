# oeis-a284156.R1.H2

[Left to Solve](https://lefttosolve.com/p/oeis-a284156.R1.H2) · [OEIS A284156](https://oeis.org/A284156)

Status · **in progress**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T13:37:57Z
- Time spent · unknown
- Outcome · no outcome logged

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Lean files.** [`body.lean`](lean/unverified/body.lean), [`check.lean`](lean/check.lean), [`chk.lean`](lean/unverified/chk.lean), [`head.lean`](lean/head.lean), [`last.lean`](lean/unverified/last.lean), [`lookup.lean`](lean/unverified/lookup.lean), [`lt.lean`](lean/unverified/lt.lean), [`mean.lean`](lean/unverified/mean.lean), [`model.lean`](lean/model.lean), [`pre.lean`](lean/pre.lean), [`sieve.lean`](lean/sieve.lean), [`test.lean`](lean/unverified/test.lean)

## Lemma index

### [`body.lean`](lean/unverified/body.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a284156`

- `divisor_le_sum` · line 6 · unverified · axioms unavailable

```lean
lemma divisor_le_sum {d n : ℕ} (h : d ∈ n.properDivisors) : d ≤ s n
```

- `even_bound` · line 9 · unverified · axioms unavailable

```lean
lemma even_bound {n : ℕ} (h : Even n) : n ≤ 2 * s n
```

- `odd_to_even` · line 18 · unverified · axioms unavailable

```lean
lemma odd_to_even {n : ℕ} (ho : Odd n) (he : Even (s n)) : ∃ t, n = t * t
```

- `root_cases` · line 43 · unverified · axioms unavailable

```lean
lemma root_cases {t x L : ℕ} (hL : 0 < L) (h : s (t*t) ≤ x) :
    t ≤ L^2 ∨ t ≤ x / L ∨ (t ≤ x ∧ Nat.Prime t)
```

- `oddHits_finite` · line 76 · unverified · axioms unavailable

```lean
lemma oddHits_finite (x : ℕ) : (oddHits x).Finite
```

- `oddHits_le` · line 79 · unverified · axioms unavailable

```lean
lemma oddHits_le (x L : ℕ) (hL : 0 < L) :
    (oddHits x).ncard ≤ L^2 + 1 + (x/L + 1) + x.primeCounting
```

- `primes_sparse` · line 101 · unverified · axioms unavailable

```lean
lemma primes_sparse :
    Tendsto (fun x : ℕ => (x.primeCounting : ℝ) / x) atTop (nhds 0)
```

- `oddHits_sparse` · line 114 · unverified · axioms unavailable

```lean
lemma oddHits_sparse :
    Tendsto (fun x : ℕ => ((oddHits x).ncard : ℝ) / x) atTop (nhds 0)
```

- `hits_finite` · line 142 · unverified · axioms unavailable

```lean
lemma hits_finite (k x : ℕ) : (hits k x).Finite
```

- `mem_chains_zero` · line 149 · unverified · axioms unavailable

```lean
lemma mem_chains_zero {x m : ℕ} : m ∈ chains 0 x ↔ m ≤ x ∧ Even m
```

- `mem_chains_succ` · line 152 · unverified · axioms unavailable

```lean
lemma mem_chains_succ {k x m : ℕ} :
    m ∈ chains (k+1) x ↔ m ≤ x ∧ Even m ∧ ∃ y ∈ chains k (2*x), s y = m
```

- `chains_sub` · line 157 · unverified · axioms unavailable

```lean
lemma chains_sub (k x : ℕ) : ↑(chains k x) ⊆ hits k x
```

- `chains_nested` · line 169 · unverified · axioms unavailable

```lean
lemma chains_nested (k x : ℕ) : chains (k+1) x ⊆ chains k x
```

- `bad_step` · line 182 · unverified · axioms unavailable

```lean
lemma bad_step (k x : ℕ) :
    (bad (k+1) x).ncard ≤ (bad k (2*x)).ncard + (oddHits x).ncard
```

- `bad_sparse` · line 197 · unverified · axioms unavailable

```lean
lemma bad_sparse (k : ℕ) :
    Tendsto (fun x : ℕ => ((bad k x).ncard : ℝ) / x) atTop (nhds 0)
```

- `hits_nested` · line 222 · unverified · axioms unavailable

```lean
lemma hits_nested (k x : ℕ) : hits (k+1) x ⊆ hits k x
```

- `layer_sub` · line 226 · unverified · axioms unavailable

```lean
lemma layer_sub (x : ℕ) :
    {m : ℕ | m ≤ x ∧ Even m ∧ IsUntouchable4 m} = hits 3 x \ hits 4 x
```

- `layer_identity` · line 237 · unverified · axioms unavailable

```lean
lemma layer_identity (x : ℕ) :
    (Set.ncard {m : ℕ | m ≤ x ∧ Even m ∧ IsUntouchable4 m} : ℝ) / x =
      ((layer x).card : ℝ) / x + (((bad 3 x).ncard : ℝ) / x - ((bad 4 x).ncard : ℝ) / x)
```

- `density_iff_finite` · line 248 · unverified · axioms unavailable

```lean
theorem density_iff_finite :
    H2 ↔ ∃ d : ℝ, Tendsto (fun x : ℕ => ((layer x).card : ℝ) / x) atTop (nhds d)
```

### [`check.lean`](lean/check.lean)

**verified.**

- `EvenAliquot.divisor_le_sum` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.divisor_le_sum {d n : ℕ} (h : d ∈ n.properDivisors) : d ≤ s n
```

- `EvenAliquot.even_bound` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.even_bound {n : ℕ} (h : Even n) : n ≤ 2 * s n
```

- `EvenAliquot.odd_to_even` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.odd_to_even {n : ℕ} (ho : Odd n) (he : Even (s n)) : ∃ t, n = t * t
```

- `EvenAliquot.root_cases` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.root_cases {t x L : ℕ} (hL : 0 < L) (h : s (t * t) ≤ x) : t ≤ L ^ 2 ∨ t ≤ x / L ∨ t ≤ x ∧ Nat.Prime t
```

- `EvenAliquot.oddHits_finite` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.oddHits_finite (x : ℕ) : (oddHits x).Finite
```

- `EvenAliquot.oddHits_le` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.oddHits_le (x L : ℕ) (hL : 0 < L) : (oddHits x).ncard ≤ L ^ 2 + 1 + (x / L + 1) + x.primeCounting
```

- `EvenAliquot.primes_sparse` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.primes_sparse : Tendsto (fun x => ↑x.primeCounting / ↑x) atTop (nhds 0)
```

- `EvenAliquot.oddHits_sparse` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.oddHits_sparse : Tendsto (fun x => ↑(oddHits x).ncard / ↑x) atTop (nhds 0)
```

- `EvenAliquot.hits_finite` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.hits_finite (k x : ℕ) : (hits k x).Finite
```

- `EvenAliquot.mem_chains_zero` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mem_chains_zero {x m : ℕ} : m ∈ chains 0 x ↔ m ≤ x ∧ Even m
```

- `EvenAliquot.mem_chains_succ` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mem_chains_succ {k x m : ℕ} : m ∈ chains (k + 1) x ↔ m ≤ x ∧ Even m ∧ ∃ y ∈ chains k (2 * x), s y = m
```

- `EvenAliquot.chains_sub` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_sub (k x : ℕ) : ↑(chains k x) ⊆ hits k x
```

- `EvenAliquot.chains_nested` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_nested (k x : ℕ) : chains (k + 1) x ⊆ chains k x
```

- `EvenAliquot.bad_step` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.bad_step (k x : ℕ) : (bad (k + 1) x).ncard ≤ (bad k (2 * x)).ncard + (oddHits x).ncard
```

- `EvenAliquot.bad_sparse` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.bad_sparse (k : ℕ) : Tendsto (fun x => ↑(bad k x).ncard / ↑x) atTop (nhds 0)
```

- `EvenAliquot.hits_nested` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.hits_nested (k x : ℕ) : hits (k + 1) x ⊆ hits k x
```

- `EvenAliquot.layer_sub` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.layer_sub (x : ℕ) : {m | m ≤ x ∧ Even m ∧ IsUntouchable4 m} = hits 3 x \ hits 4 x
```

- `EvenAliquot.layer_identity` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.layer_identity (x : ℕ) :
  ↑{m | m ≤ x ∧ Even m ∧ IsUntouchable4 m}.ncard / ↑x =
    ↑(#(layer x)) / ↑x + (↑(bad 3 x).ncard / ↑x - ↑(bad 4 x).ncard / ↑x)
```

- `EvenAliquot.density_iff_finite` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_iff_finite : H2 ↔ ∃ d, Tendsto (fun x => ↑(#(layer x)) / ↑x) atTop (nhds d)
```

- `EvenAliquot.periodic_mean` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.periodic_mean (f : ℕ → ℝ) {T : ℕ} (hT : 0 < T) (hp : ∀ (i : ℕ), f (i + T) = f i) :
  Tendsto (meanAt f) atTop (nhds (meanAt f T))
```

- `EvenAliquot.truncRatio_period` · line 326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_period (D n : ℕ) : truncRatio D (n + D.factorial) = truncRatio D n
```

- `EvenAliquot.truncRatio_mono` · line 338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_mono (n : ℕ) {D E : ℕ} (h : D ≤ E) : truncRatio D n ≤ truncRatio E n
```

- `EvenAliquot.truncRatio_lower` · line 347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_lower {D n : ℕ} (hD : 2 ≤ D) (h : Even n) : 1 / 2 ≤ truncRatio D n
```

- `EvenAliquot.weight_bound` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.weight_bound (x d : ℕ) : ∑ i ∈ range x, weight (i + 1) d ≤ ↑x * (1 / ↑d ^ 2)
```

- `EvenAliquot.obs_mean` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.obs_mean (F : ℝ → ℝ) {D : ℕ} (hD : 2 ≤ D) : ∃ c, Tendsto (meanAt (obs F D)) atTop (nhds c)
```

- `EvenAliquot.obs_bound` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.obs_bound {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K) {D E : ℕ} (hD : 2 ≤ D) (hDE : D ≤ E) (i : ℕ) :
  |obs F E i - obs F D i| ≤ K * ∑ d ∈ Ico (D + 1) (E + 1), weight (i + 1) d
```

- `EvenAliquot.mean_error` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_error {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K) {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
  |meanAt (obs F x) x - meanAt (obs F D) x| ≤ K * ∑ d ∈ Ico (D + 1) (x + 1), 1 / ↑d ^ 2
```

- `EvenAliquot.mean_converges` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_converges {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K) :
  ∃ c, Tendsto (fun x => meanAt (obs F x) x) atTop (nhds c)
```

- `EvenAliquot.exp_neg_lip` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exp_neg_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ |x - y|
```

- `EvenAliquot.survive_range` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.survive_range (k : ℕ) {a : ℝ} (ha : 1 / 2 ≤ a) : 0 ≤ survive k a ∧ survive k a ≤ 1
```

- `EvenAliquot.inv_lip` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inv_lip {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) : |1 / a - 1 / b| ≤ 4 * |a - b|
```

- `EvenAliquot.survive_lip` · line 474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.survive_lip (k : ℕ) : ∃ K, 0 ≤ K ∧ Lip (survive k) K
```

- `EvenAliquot.truncRatio_full` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_full {x n : ℕ} (hn : 0 < n) (hx : n ≤ x) : truncRatio x n = ↑(s n) / ↑n
```

- `EvenAliquot.prediction_limit` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.prediction_limit (k : ℕ) : ∃ d, Tendsto (prediction k) atTop (nhds d)
```

- `EvenAliquot.density_iff_discrepancy` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_iff_discrepancy : H2 ↔ ∃ d, Tendsto discrepancy atTop (nhds d)
```

- `EvenAliquot.density_of_prediction` · line 554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_of_prediction (h : Tendsto discrepancy atTop (nhds 0)) : H2
```

- `EvenAliquot.binomial_tail` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.binomial_tail (r q : ℕ) (hq : 0 < q) :
  |(if r = 0 then 1 else 0) - ∑ j ∈ range q, (-1) ^ j * ↑(r.choose j)| ≤ ↑(r.choose q)
```

- `EvenAliquot.rem_small` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.rem_small : Tendsto remTerm atTop (nhds 0)
```

- `EvenAliquot.exponential_tail` · line 582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exponential_tail (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |Real.exp (-u) - ∑ j ∈ range q, (-1) ^ j * (u ^ j / ↑j.factorial)| ≤ remTerm q * 2
```

- `EvenAliquot.vacancy_bound` · line 602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_bound (r : ℕ) (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |(if r = 0 then 1 else 0) - Real.exp (-u) - ∑ j ∈ range q, (-1) ^ j * defect r u j| ≤ defect r u q + 3 * remTerm q
```

- `EvenAliquot.sieve_bound` · line 622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sieve_bound {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ} {x : ℕ} (hx : 0 < x) (hA : #(A x) ≤ x + 1)
  (hu : ∀ m ∈ A x, |u m| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |vacancyError A r u x - ∑ j ∈ range q, (-1) ^ j * momentError A r u j x| ≤ momentError A r u q x + 6 * remTerm q
```

- `EvenAliquot.sieve_limit` · line 641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sieve_limit {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ} (hA : ∀ (x : ℕ), #(A x) ≤ x + 1)
  (hu : ∀ (x m : ℕ), m ∈ A x → |u m| ≤ 2) (h : ∀ (j : ℕ), Tendsto (momentError A r u j) atTop (nhds 0)) :
  Tendsto (vacancyError A r u) atTop (nhds 0)
```

- `EvenAliquot.rate_bound` · line 665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.rate_bound (k x m : ℕ) (hm : m ∈ chains 0 x) : |rate k m| ≤ 2
```

- `EvenAliquot.chains_by_count` · line 680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_by_count (k x : ℕ) : chains (k + 1) x = {m ∈ chains 0 x | 0 < incoming k x m}
```

- `EvenAliquot.pred_sum` · line 686 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.pred_sum (k x : ℕ) : prediction (k + 1) x = (∑ m ∈ chains 0 x, (1 - Real.exp (-rate k m))) / ↑x
```

- `EvenAliquot.vacancy_eq` · line 692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_eq (k x : ℕ) :
  vacancyError (chains 0) (incoming k) (rate k) x = prediction (k + 1) x - ↑(#(chains (k + 1) x)) / ↑x
```

- `EvenAliquot.vacancy_sparse` · line 710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_sparse {k : ℕ} (h : CollisionEstimate k) :
  Tendsto (vacancyError (chains 0) (incoming k) (rate k)) atTop (nhds 0)
```

- `EvenAliquot.layer_count` · line 740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.layer_count (x : ℕ) : ↑(#(layer x)) = ↑(#(chains 3 x)) - ↑(#(chains 4 x))
```

- `EvenAliquot.difference_formula` · line 745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.difference_formula (a b c d x : ℝ) : a - b / x - (c - d / x) = (d - b) / x - (c - a)
```

- `EvenAliquot.density_of_collisions` · line 748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_of_collisions (h2 : CollisionEstimate 2) (h3 : CollisionEstimate 3) : H2
```

### [`chk.lean`](lean/unverified/chk.lean)

**unverified — fails.**

First error

> Unknown constant `Real.hasSum_pow_div_factorial`

No named theorems or lemmas found.

### [`head.lean`](lean/head.lean)

**verified.**

No named theorems or lemmas found.

### [`last.lean`](lean/unverified/last.lean)

**unverified — fails.**

First error

> unexpected identifier; expected command

- `truncRatio_full` · line 2 · unverified · axioms unavailable

```lean
lemma truncRatio_full {x n : ℕ} (hn : 0 < n) (hx : n ≤ x) :
    truncRatio x n = (s n : ℝ) / n
```

- `prediction_limit` · line 27 · unverified · axioms unavailable

```lean
theorem prediction_limit (k : ℕ) : ∃ d, Tendsto (prediction k) atTop (nhds d)
```

- `density_iff_discrepancy` · line 42 · unverified · axioms unavailable

```lean
theorem density_iff_discrepancy :
    H2 ↔ ∃ d : ℝ, Tendsto discrepancy atTop (nhds d)
```

- `density_of_prediction` · line 53 · unverified · axioms unavailable

```lean
theorem density_of_prediction (h : Tendsto discrepancy atTop (nhds 0)) : H2
```

- `binomial_tail` · line 57 · unverified · axioms unavailable

```lean
lemma binomial_tail (r q : ℕ) (hq : 0 < q) :
    |(if r = 0 then (1:ℝ) else 0) -
      (∑ j ∈ range q, (-1:ℝ)^j * r.choose j)| ≤ (r.choose q : ℝ)
```

- `rem_small` · line 78 · unverified · axioms unavailable

```lean
lemma rem_small : Tendsto remTerm atTop (nhds 0)
```

- `exponential_tail` · line 81 · unverified · axioms unavailable

```lean
lemma exponential_tail (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
    |Real.exp (-u) - ∑ j ∈ range q, (-1:ℝ)^j * (u^j / j.factorial)| ≤ remTerm q * 2
```

- `vacancy_bound` · line 101 · unverified · axioms unavailable

```lean
lemma vacancy_bound (r : ℕ) (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
    |(if r = 0 then (1:ℝ) else 0) - Real.exp (-u) -
      (∑ j ∈ range q, (-1:ℝ)^j * defect r u j)| ≤ defect r u q + 3 * remTerm q
```

- `sieve_bound` · line 121 · unverified · axioms unavailable

```lean
lemma sieve_bound {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ}
    {x : ℕ} (hx : 0 < x) (hA : (A x).card ≤ x+1) (hu : ∀ m ∈ A x, |u m| ≤ 2)
    (q : ℕ) (hq : 3 ≤ q) :
    |vacancyError A r u x - ∑ j ∈ range q, (-1:ℝ)^j * momentError A r u j x| ≤
      momentError A r u q x + 6 * remTerm q
```

- `sieve_limit` · line 140 · unverified · axioms unavailable

```lean
lemma sieve_limit {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ}
    (hA : ∀ x, (A x).card ≤ x+1) (hu : ∀ x, ∀ m ∈ A x, |u m| ≤ 2)
    (h : ∀ j, Tendsto (momentError A r u j) atTop (nhds 0)) :
    Tendsto (vacancyError A r u) atTop (nhds 0)
```

- `rate_bound` · line 164 · unverified · axioms unavailable

```lean
lemma rate_bound (k x : ℕ) (m : ℕ) (hm : m ∈ chains 0 x) : |rate k m| ≤ 2
```

- `chains_by_count` · line 179 · unverified · axioms unavailable

```lean
lemma chains_by_count (k x : ℕ) :
    chains (k+1) x = (chains 0 x).filter (fun m => 0 < incoming k x m)
```

- `pred_sum` · line 185 · unverified · axioms unavailable

```lean
lemma pred_sum (k x : ℕ) : prediction (k+1) x =
    (∑ m ∈ chains 0 x, (1 - Real.exp (-rate k m))) / x
```

- `vacancy_eq` · line 191 · unverified · axioms unavailable

```lean
lemma vacancy_eq (k x : ℕ) : vacancyError (chains 0) (incoming k) (rate k) x =
    prediction (k+1) x - ((chains (k+1) x).card : ℝ) / x
```

- `vacancy_sparse` · line 209 · unverified · axioms unavailable

```lean
lemma vacancy_sparse {k : ℕ} (h : CollisionEstimate k) :
    Tendsto (vacancyError (chains 0) (incoming k) (rate k)) atTop (nhds 0)
```

- `layer_count` · line 239 · unverified · axioms unavailable

```lean
lemma layer_count (x : ℕ) : ((layer x).card : ℝ) =
    ((chains 3 x).card : ℝ) - ((chains 4 x).card : ℝ)
```

- `difference_formula` · line 244 · unverified · axioms unavailable

```lean
lemma difference_formula (a b c d x : ℝ) :
    a - b / x - (c - d / x) = (d-b)/x - (c-a)
```

- `density_of_collisions` · line 247 · unverified · axioms unavailable

```lean
theorem density_of_collisions (h2 : CollisionEstimate 2) (h3 : CollisionEstimate 3) : H2
```

### [`lookup.lean`](lean/unverified/lookup.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.sum_divisors_div`

No named theorems or lemmas found.

### [`lt.lean`](lean/unverified/lt.lean)

**unverified — fails.**

First error

> Unknown identifier `tendsto_natFloor_div_atTop`

No named theorems or lemmas found.

### [`mean.lean`](lean/unverified/mean.lean)

**unverified — fails.**

First error

> unknown namespace `Filter`

- `periodic_mean` · line 6 · unverified · axioms unavailable

```lean
lemma periodic_mean (f : ℕ → ℝ) {T : ℕ} (hT : 0 < T) (hp : ∀ i, f (i+T) = f i) :
    Tendsto (meanAt f) atTop (nhds (meanAt f T))
```

- `truncRatio_period` · line 40 · unverified · axioms unavailable

```lean
lemma truncRatio_period (D n : ℕ) :
    truncRatio D (n + D.factorial) = truncRatio D n
```

- `truncRatio_mono` · line 52 · unverified · axioms unavailable

```lean
lemma truncRatio_mono (n : ℕ) {D E : ℕ} (h : D ≤ E) :
    truncRatio D n ≤ truncRatio E n
```

- `truncRatio_lower` · line 61 · unverified · axioms unavailable

```lean
lemma truncRatio_lower {D n : ℕ} (hD : 2 ≤ D) (h : Even n) :
    (1:ℝ)/2 ≤ truncRatio D n
```

- `weight_bound` · line 67 · unverified · axioms unavailable

```lean
lemma weight_bound (x d : ℕ) :
    (∑ i ∈ range x, weight (i+1) d) ≤ (x : ℝ) * (1 / (d:ℝ)^2)
```

- `obs_mean` · line 78 · unverified · axioms unavailable

```lean
lemma obs_mean (F : ℝ → ℝ) {D : ℕ} (hD : 2 ≤ D) :
    ∃ c : ℝ, Tendsto (meanAt (obs F D)) atTop (nhds c)
```

- `obs_bound` · line 89 · unverified · axioms unavailable

```lean
lemma obs_bound {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K)
    {D E : ℕ} (hD : 2 ≤ D) (hDE : D ≤ E) (i : ℕ) :
    |obs F E i - obs F D i| ≤ K * ∑ d ∈ Ico (D+1) (E+1), weight (i+1) d
```

- `mean_error` · line 104 · unverified · axioms unavailable

```lean
lemma mean_error {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K)
    {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
    |meanAt (obs F x) x - meanAt (obs F D) x| ≤
      K * ∑ d ∈ Ico (D+1) (x+1), 1/(d:ℝ)^2
```

- `mean_converges` · line 121 · unverified · axioms unavailable

```lean
theorem mean_converges {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K) :
    ∃ c : ℝ, Tendsto (fun x : ℕ => meanAt (obs F x) x) atTop (nhds c)
```

- `exp_neg_lip` · line 152 · unverified · axioms unavailable

```lean
lemma exp_neg_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x-y|
```

- `survive_range` · line 170 · unverified · axioms unavailable

```lean
lemma survive_range (k : ℕ) {a : ℝ} (ha : 1/2 ≤ a) :
    0 ≤ survive k a ∧ survive k a ≤ 1
```

- `inv_lip` · line 179 · unverified · axioms unavailable

```lean
lemma inv_lip {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    |1/a - 1/b| ≤ 4 * |a-b|
```

- `survive_lip` · line 188 · unverified · axioms unavailable

```lean
lemma survive_lip (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ Lip (survive k) K
```

### [`model.lean`](lean/model.lean)

**verified.**

- `EvenAliquot.periodic_mean` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.periodic_mean (f : ℕ → ℝ) {T : ℕ} (hT : 0 < T) (hp : ∀ (i : ℕ), f (i + T) = f i) :
  Tendsto (meanAt f) atTop (nhds (meanAt f T))
```

- `EvenAliquot.truncRatio_period` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_period (D n : ℕ) : truncRatio D (n + D.factorial) = truncRatio D n
```

- `EvenAliquot.truncRatio_mono` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_mono (n : ℕ) {D E : ℕ} (h : D ≤ E) : truncRatio D n ≤ truncRatio E n
```

- `EvenAliquot.truncRatio_lower` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_lower {D n : ℕ} (hD : 2 ≤ D) (h : Even n) : 1 / 2 ≤ truncRatio D n
```

- `EvenAliquot.weight_bound` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.weight_bound (x d : ℕ) : ∑ i ∈ range x, weight (i + 1) d ≤ ↑x * (1 / ↑d ^ 2)
```

- `EvenAliquot.obs_mean` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.obs_mean (F : ℝ → ℝ) {D : ℕ} (hD : 2 ≤ D) : ∃ c, Tendsto (meanAt (obs F D)) atTop (nhds c)
```

- `EvenAliquot.obs_bound` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.obs_bound {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K) {D E : ℕ} (hD : 2 ≤ D) (hDE : D ≤ E) (i : ℕ) :
  |obs F E i - obs F D i| ≤ K * ∑ d ∈ Ico (D + 1) (E + 1), weight (i + 1) d
```

- `EvenAliquot.mean_error` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_error {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K) {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
  |meanAt (obs F x) x - meanAt (obs F D) x| ≤ K * ∑ d ∈ Ico (D + 1) (x + 1), 1 / ↑d ^ 2
```

- `EvenAliquot.mean_converges` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_converges {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K) :
  ∃ c, Tendsto (fun x => meanAt (obs F x) x) atTop (nhds c)
```

- `EvenAliquot.exp_neg_lip` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exp_neg_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ |x - y|
```

- `EvenAliquot.survive_range` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.survive_range (k : ℕ) {a : ℝ} (ha : 1 / 2 ≤ a) : 0 ≤ survive k a ∧ survive k a ≤ 1
```

- `EvenAliquot.inv_lip` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inv_lip {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) : |1 / a - 1 / b| ≤ 4 * |a - b|
```

- `EvenAliquot.survive_lip` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.survive_lip (k : ℕ) : ∃ K, 0 ≤ K ∧ Lip (survive k) K
```

### [`pre.lean`](lean/pre.lean)

**verified.**

No named theorems or lemmas found.

### [`sieve.lean`](lean/sieve.lean)

**verified.**

- `EvenAliquot.binomial_tail` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.binomial_tail (r q : ℕ) (hq : 0 < q) :
  |(if r = 0 then 1 else 0) - ∑ j ∈ range q, (-1) ^ j * ↑(r.choose j)| ≤ ↑(r.choose q)
```

- `EvenAliquot.rem_small` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.rem_small : Tendsto remTerm atTop (nhds 0)
```

- `EvenAliquot.exponential_tail` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exponential_tail (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |Real.exp (-u) - ∑ j ∈ range q, (-1) ^ j * (u ^ j / ↑j.factorial)| ≤ remTerm q * 2
```

- `EvenAliquot.vacancy_bound` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_bound (r : ℕ) (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |(if r = 0 then 1 else 0) - Real.exp (-u) - ∑ j ∈ range q, (-1) ^ j * defect r u j| ≤ defect r u q + 3 * remTerm q
```

- `EvenAliquot.sieve_bound` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sieve_bound {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ} {x : ℕ} (hx : 0 < x) (hA : #(A x) ≤ x + 1)
  (hu : ∀ m ∈ A x, |u m| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |vacancyError A r u x - ∑ j ∈ range q, (-1) ^ j * momentError A r u j x| ≤ momentError A r u q x + 6 * remTerm q
```

- `EvenAliquot.sieve_limit` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sieve_limit {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ} (hA : ∀ (x : ℕ), #(A x) ≤ x + 1)
  (hu : ∀ (x m : ℕ), m ∈ A x → |u m| ≤ 2) (h : ∀ (j : ℕ), Tendsto (momentError A r u j) atTop (nhds 0)) :
  Tendsto (vacancyError A r u) atTop (nhds 0)
```

### [`test.lean`](lean/unverified/test.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.div_mem_divisors`

No named theorems or lemmas found.
