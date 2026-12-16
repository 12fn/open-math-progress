# oeis-a284156.R1.H2

[Left to Solve](https://lefttosolve.com/p/oeis-a284156.R1.H2) · [OEIS A284156](https://oeis.org/A284156)

Status · **in progress**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T14:07:46Z
- Time spent · 30 min
- Outcome · checkpoint → promoted

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** 15/100

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-14T14:07:46Z · checkpoint · round 1 · closeness 15 · new-lemmas 107 · continue 1 · stall 0 · 29m
- 2026-12-14T14:08:08Z · promoted · 30m · closeness 15 · lemmas 107

**Lean files.** [`Base.lean`](lean/Base.lean), [`body.lean`](lean/unverified/body.lean), [`check.lean`](lean/check.lean), [`chk.lean`](lean/unverified/chk.lean), [`edge.lean`](lean/edge.lean), [`head.lean`](lean/head.lean), [`initial.lean`](lean/unverified/initial.lean), [`last.lean`](lean/unverified/last.lean), [`local.lean`](lean/local.lean), [`lookup.lean`](lean/unverified/lookup.lean), [`lt.lean`](lean/unverified/lt.lean), [`mcheck.lean`](lean/mcheck.lean), [`mean.lean`](lean/unverified/mean.lean), [`model.lean`](lean/model.lean), [`p.lean`](lean/p.lean), [`par.lean`](lean/unverified/par.lean), [`pc.lean`](lean/pc.lean), [`pcheck.lean`](lean/unverified/pcheck.lean), [`pre.lean`](lean/pre.lean), [`prime.lean`](lean/unverified/prime.lean), [`reg.lean`](lean/unverified/reg.lean), [`Salvage.lean`](lean/Salvage.lean), [`scout-oeis-a284156.R1.H2.lean`](lean/unverified/scout-oeis-a284156.R1.H2.lean), [`sieve.lean`](lean/sieve.lean), [`t.lean`](lean/unverified/t.lean), [`test.lean`](lean/unverified/test.lean), [`transfer.lean`](lean/unverified/transfer.lean), [`var.lean`](lean/unverified/var.lean), [`whole.lean`](lean/whole.lean)

## Lemma index

### [`Base.lean`](lean/Base.lean)

**verified.**

- `EvenAliquot.divisor_le_sum` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.divisor_le_sum {d n : ℕ} (h : d ∈ n.properDivisors) : d ≤ OMA.S_oeis_a284156.s n
```

- `EvenAliquot.even_bound` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.even_bound {n : ℕ} (h : Even n) : n ≤ 2 * OMA.S_oeis_a284156.s n
```

- `EvenAliquot.odd_to_even` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.odd_to_even {n : ℕ} (ho : Odd n) (he : Even (OMA.S_oeis_a284156.s n)) : ∃ t, n = t * t
```

- `EvenAliquot.root_cases` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.root_cases {t x L : ℕ} (hL : 0 < L) (h : OMA.S_oeis_a284156.s (t * t) ≤ x) :
  t ≤ L ^ 2 ∨ t ≤ x / L ∨ t ≤ x ∧ Nat.Prime t
```

- `EvenAliquot.oddHits_finite` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.oddHits_finite (x : ℕ) : (EvenAliquot.oddHits x).Finite
```

- `EvenAliquot.oddHits_le` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.oddHits_le (x L : ℕ) (hL : 0 < L) :
  (EvenAliquot.oddHits x).ncard ≤ L ^ 2 + 1 + (x / L + 1) + x.primeCounting
```

- `EvenAliquot.primes_sparse` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.primes_sparse : Filter.Tendsto (fun x => ↑x.primeCounting / ↑x) Filter.atTop (nhds 0)
```

- `EvenAliquot.oddHits_sparse` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.oddHits_sparse : Filter.Tendsto (fun x => ↑(EvenAliquot.oddHits x).ncard / ↑x) Filter.atTop (nhds 0)
```

- `EvenAliquot.hits_finite` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.hits_finite (k x : ℕ) : (EvenAliquot.hits k x).Finite
```

- `EvenAliquot.mem_chains_zero` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mem_chains_zero {x m : ℕ} : m ∈ EvenAliquot.chains 0 x ↔ m ≤ x ∧ Even m
```

- `EvenAliquot.mem_chains_succ` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mem_chains_succ {k x m : ℕ} :
  m ∈ EvenAliquot.chains (k + 1) x ↔ m ≤ x ∧ Even m ∧ ∃ y ∈ EvenAliquot.chains k (2 * x), OMA.S_oeis_a284156.s y = m
```

- `EvenAliquot.chains_sub` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_sub (k x : ℕ) : ↑(EvenAliquot.chains k x) ⊆ EvenAliquot.hits k x
```

- `EvenAliquot.chains_nested` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_nested (k x : ℕ) : EvenAliquot.chains (k + 1) x ⊆ EvenAliquot.chains k x
```

- `EvenAliquot.bad_step` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.bad_step (k x : ℕ) :
  (EvenAliquot.bad (k + 1) x).ncard ≤ (EvenAliquot.bad k (2 * x)).ncard + (EvenAliquot.oddHits x).ncard
```

- `EvenAliquot.bad_sparse` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.bad_sparse (k : ℕ) : Filter.Tendsto (fun x => ↑(EvenAliquot.bad k x).ncard / ↑x) Filter.atTop (nhds 0)
```

- `EvenAliquot.hits_nested` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.hits_nested (k x : ℕ) : EvenAliquot.hits (k + 1) x ⊆ EvenAliquot.hits k x
```

- `EvenAliquot.layer_sub` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.layer_sub (x : ℕ) :
  {m | m ≤ x ∧ Even m ∧ OMA.S_oeis_a284156.IsUntouchable4 m} = EvenAliquot.hits 3 x \ EvenAliquot.hits 4 x
```

- `EvenAliquot.layer_identity` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.layer_identity (x : ℕ) :
  ↑{m | m ≤ x ∧ Even m ∧ OMA.S_oeis_a284156.IsUntouchable4 m}.ncard / ↑x =
    ↑(EvenAliquot.layer x).card / ↑x + (↑(EvenAliquot.bad 3 x).ncard / ↑x - ↑(EvenAliquot.bad 4 x).ncard / ↑x)
```

- `EvenAliquot.density_iff_finite` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_iff_finite :
  OMA.R_oeis_a284156_R1.H2 ↔ ∃ d, Filter.Tendsto (fun x => ↑(EvenAliquot.layer x).card / ↑x) Filter.atTop (nhds d)
```

- `EvenAliquot.periodic_mean` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.periodic_mean (f : ℕ → ℝ) {T : ℕ} (hT : 0 < T) (hp : ∀ (i : ℕ), f (i + T) = f i) :
  Filter.Tendsto (EvenAliquot.meanAt f) Filter.atTop (nhds (EvenAliquot.meanAt f T))
```

- `EvenAliquot.truncRatio_period` · line 326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_period (D n : ℕ) : EvenAliquot.truncRatio D (n + D.factorial) = EvenAliquot.truncRatio D n
```

- `EvenAliquot.truncRatio_mono` · line 338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_mono (n : ℕ) {D E : ℕ} (h : D ≤ E) : EvenAliquot.truncRatio D n ≤ EvenAliquot.truncRatio E n
```

- `EvenAliquot.truncRatio_lower` · line 347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_lower {D n : ℕ} (hD : 2 ≤ D) (h : Even n) : 1 / 2 ≤ EvenAliquot.truncRatio D n
```

- `EvenAliquot.weight_bound` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.weight_bound (x d : ℕ) : ∑ i ∈ Finset.range x, EvenAliquot.weight (i + 1) d ≤ ↑x * (1 / ↑d ^ 2)
```

- `EvenAliquot.obs_mean` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.obs_mean (F : ℝ → ℝ) {D : ℕ} (hD : 2 ≤ D) :
  ∃ c, Filter.Tendsto (EvenAliquot.meanAt (EvenAliquot.obs F D)) Filter.atTop (nhds c)
```

- `EvenAliquot.obs_bound` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.obs_bound {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : EvenAliquot.Lip F K) {D E : ℕ} (hD : 2 ≤ D) (hDE : D ≤ E)
  (i : ℕ) :
  |EvenAliquot.obs F E i - EvenAliquot.obs F D i| ≤ K * ∑ d ∈ Finset.Ico (D + 1) (E + 1), EvenAliquot.weight (i + 1) d
```

- `EvenAliquot.mean_error` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_error {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : EvenAliquot.Lip F K) {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
  |EvenAliquot.meanAt (EvenAliquot.obs F x) x - EvenAliquot.meanAt (EvenAliquot.obs F D) x| ≤
    K * ∑ d ∈ Finset.Ico (D + 1) (x + 1), 1 / ↑d ^ 2
```

- `EvenAliquot.mean_converges` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_converges {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : EvenAliquot.Lip F K) :
  ∃ c, Filter.Tendsto (fun x => EvenAliquot.meanAt (EvenAliquot.obs F x) x) Filter.atTop (nhds c)
```

- `EvenAliquot.exp_neg_lip` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exp_neg_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ |x - y|
```

- `EvenAliquot.survive_range` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.survive_range (k : ℕ) {a : ℝ} (ha : 1 / 2 ≤ a) : 0 ≤ EvenAliquot.survive k a ∧ EvenAliquot.survive k a ≤ 1
```

- `EvenAliquot.inv_lip` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inv_lip {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) : |1 / a - 1 / b| ≤ 4 * |a - b|
```

- `EvenAliquot.survive_lip` · line 474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.survive_lip (k : ℕ) : ∃ K, 0 ≤ K ∧ EvenAliquot.Lip (EvenAliquot.survive k) K
```

- `EvenAliquot.truncRatio_full` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_full {x n : ℕ} (hn : 0 < n) (hx : n ≤ x) :
  EvenAliquot.truncRatio x n = ↑(OMA.S_oeis_a284156.s n) / ↑n
```

- `EvenAliquot.prediction_limit` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.prediction_limit (k : ℕ) : ∃ d, Filter.Tendsto (EvenAliquot.prediction k) Filter.atTop (nhds d)
```

- `EvenAliquot.density_iff_discrepancy` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_iff_discrepancy :
  OMA.R_oeis_a284156_R1.H2 ↔ ∃ d, Filter.Tendsto EvenAliquot.discrepancy Filter.atTop (nhds d)
```

- `EvenAliquot.density_of_prediction` · line 554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_of_prediction (h : Filter.Tendsto EvenAliquot.discrepancy Filter.atTop (nhds 0)) :
  OMA.R_oeis_a284156_R1.H2
```

- `EvenAliquot.binomial_tail` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.binomial_tail (r q : ℕ) (hq : 0 < q) :
  |(if r = 0 then 1 else 0) - ∑ j ∈ Finset.range q, (-1) ^ j * ↑(r.choose j)| ≤ ↑(r.choose q)
```

- `EvenAliquot.rem_small` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.rem_small : Filter.Tendsto EvenAliquot.remTerm Filter.atTop (nhds 0)
```

- `EvenAliquot.exponential_tail` · line 582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exponential_tail (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |Real.exp (-u) - ∑ j ∈ Finset.range q, (-1) ^ j * (u ^ j / ↑j.factorial)| ≤ EvenAliquot.remTerm q * 2
```

- `EvenAliquot.vacancy_bound` · line 602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_bound (r : ℕ) (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |(if r = 0 then 1 else 0) - Real.exp (-u) - ∑ j ∈ Finset.range q, (-1) ^ j * EvenAliquot.defect r u j| ≤
    EvenAliquot.defect r u q + 3 * EvenAliquot.remTerm q
```

- `EvenAliquot.sieve_bound` · line 622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sieve_bound {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ} {x : ℕ} (hx : 0 < x) (hA : (A x).card ≤ x + 1)
  (hu : ∀ m ∈ A x, |u m| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |EvenAliquot.vacancyError A r u x - ∑ j ∈ Finset.range q, (-1) ^ j * EvenAliquot.momentError A r u j x| ≤
    EvenAliquot.momentError A r u q x + 6 * EvenAliquot.remTerm q
```

- `EvenAliquot.sieve_limit` · line 641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sieve_limit {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ} (hA : ∀ (x : ℕ), (A x).card ≤ x + 1)
  (hu : ∀ (x m : ℕ), m ∈ A x → |u m| ≤ 2)
  (h : ∀ (j : ℕ), Filter.Tendsto (EvenAliquot.momentError A r u j) Filter.atTop (nhds 0)) :
  Filter.Tendsto (EvenAliquot.vacancyError A r u) Filter.atTop (nhds 0)
```

- `EvenAliquot.rate_bound` · line 665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.rate_bound (k x m : ℕ) (hm : m ∈ EvenAliquot.chains 0 x) : |EvenAliquot.rate k m| ≤ 2
```

- `EvenAliquot.chains_by_count` · line 680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_by_count (k x : ℕ) :
  EvenAliquot.chains (k + 1) x = {m ∈ EvenAliquot.chains 0 x | 0 < EvenAliquot.incoming k x m}
```

- `EvenAliquot.pred_sum` · line 686 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.pred_sum (k x : ℕ) :
  EvenAliquot.prediction (k + 1) x = (∑ m ∈ EvenAliquot.chains 0 x, (1 - Real.exp (-EvenAliquot.rate k m))) / ↑x
```

- `EvenAliquot.vacancy_eq` · line 692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_eq (k x : ℕ) :
  EvenAliquot.vacancyError (EvenAliquot.chains 0) (EvenAliquot.incoming k) (EvenAliquot.rate k) x =
    EvenAliquot.prediction (k + 1) x - ↑(EvenAliquot.chains (k + 1) x).card / ↑x
```

- `EvenAliquot.vacancy_sparse` · line 710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_sparse {k : ℕ} (h : EvenAliquot.CollisionEstimate k) :
  Filter.Tendsto (EvenAliquot.vacancyError (EvenAliquot.chains 0) (EvenAliquot.incoming k) (EvenAliquot.rate k))
    Filter.atTop (nhds 0)
```

- `EvenAliquot.layer_count` · line 740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.layer_count (x : ℕ) :
  ↑(EvenAliquot.layer x).card = ↑(EvenAliquot.chains 3 x).card - ↑(EvenAliquot.chains 4 x).card
```

- `EvenAliquot.difference_formula` · line 745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.difference_formula (a b c d x : ℝ) : a - b / x - (c - d / x) = (d - b) / x - (c - a)
```

- `EvenAliquot.density_of_collisions` · line 748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_of_collisions (h2 : EvenAliquot.CollisionEstimate 2) (h3 : EvenAliquot.CollisionEstimate 3) :
  OMA.R_oeis_a284156_R1.H2
```

- `EvenAliquot.constant_cutoff` · line 768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.constant_cutoff {f : ℕ → ℝ} {c d : ℝ} (hc : 1 ≤ c)
  (hf : Filter.Tendsto (EvenAliquot.meanAt f) Filter.atTop (nhds d)) :
  Filter.Tendsto (EvenAliquot.arriving f fun x => c) Filter.atTop (nhds (d / c))
```

- `EvenAliquot.periodic_transfer` · line 800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.periodic_transfer {f b : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) (hb : ∀ (i : ℕ), 1 ≤ b i) {T : ℕ}
  (hT : 0 < T) (hp : Function.Periodic b T) :
  Filter.Tendsto (fun x => EvenAliquot.arriving f b x - EvenAliquot.inverseMean f b x) Filter.atTop (nhds 0)
```

- `EvenAliquot.inv_cost` · line 834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inv_cost {a b t : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (ht : t ≤ 1) : t / a - t / b ≤ b - a
```

- `EvenAliquot.deviation_upper` · line 844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.deviation_upper {a b t v : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) :
  EvenAliquot.deviation t b v x ≤ EvenAliquot.deviation t a v x + (b - a)
```

- `EvenAliquot.deviation_lower` · line 852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.deviation_lower {a b t v δ : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v)
  (hδ : 0 < δ) : EvenAliquot.deviation t (a + δ) v x - δ - (b - a) / δ ≤ EvenAliquot.deviation t b v x
```

- `EvenAliquot.arrival_bounds` · line 865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.arrival_bounds {a b f : ℕ → ℝ} (ha : ∀ (i : ℕ), 1 ≤ a i) (hb : ∀ (i : ℕ), a i ≤ b i)
  (hf : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1) {δ : ℝ} (hδ : 0 < δ) {x : ℕ} (hx : 0 < x) :
  EvenAliquot.arriving f (fun i => a i + δ) x - EvenAliquot.inverseMean f (fun i => a i + δ) x - δ -
        EvenAliquot.meanAt (fun i => b i - a i) x / δ ≤
      EvenAliquot.arriving f b x - EvenAliquot.inverseMean f b x ∧
    EvenAliquot.arriving f b x - EvenAliquot.inverseMean f b x ≤
      EvenAliquot.arriving f a x - EvenAliquot.inverseMean f a x + EvenAliquot.meanAt (fun i => b i - a i) x
```

- `EvenAliquot.weight_transfer` · line 893 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.weight_transfer {f b : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) (hf' : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1)
  (hb : EvenAliquot.ApproxSlope b) :
  Filter.Tendsto (fun x => EvenAliquot.arriving f b x - EvenAliquot.inverseMean f b x) Filter.atTop (nhds 0)
```

- `EvenAliquot.slope_period` · line 920 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.slope_period {D : ℕ} (hD : 2 ≤ D) : Function.Periodic (EvenAliquot.smallSlope D) D.factorial
```

- `EvenAliquot.slope_le` · line 927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.slope_le (D i : ℕ) : EvenAliquot.smallSlope D i ≤ EvenAliquot.aliSlope i
```

- `EvenAliquot.slope_error` · line 935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.slope_error {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
  EvenAliquot.meanAt (fun i => EvenAliquot.aliSlope i - EvenAliquot.smallSlope D i) x ≤
    2 * ∑ d ∈ Finset.Ico (D + 1) (x + 1), 1 / ↑d ^ 2
```

- `EvenAliquot.ali_approx` · line 952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.ali_approx : EvenAliquot.ApproxSlope EvenAliquot.aliSlope
```

- `EvenAliquot.aliquot_transfer` · line 973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.aliquot_transfer {f : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) (hf' : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1) :
  Filter.Tendsto
    (fun x => EvenAliquot.arriving f EvenAliquot.aliSlope x - EvenAliquot.inverseMean f EvenAliquot.aliSlope x)
    Filter.atTop (nhds 0)
```

- `EvenAliquot.even_to_odd` · line 980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.even_to_odd {n : ℕ} (he : Even n) (ho : Odd (OMA.S_oeis_a284156.s n)) : ∃ t, n = t * t ∨ n = 2 * (t * t)
```

- `EvenAliquot.exits_le` · line 1005 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exits_le (x : ℕ) : (EvenAliquot.exits x).card ≤ 2 * (x.sqrt + 1)
```

- `EvenAliquot.exits_zero` · line 1022 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exits_zero : Filter.Tendsto (fun x => ↑(EvenAliquot.exits x).card / ↑x) Filter.atTop (nhds 0)
```

- `EvenAliquot.chains_cutoff` · line 1038 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_cutoff (k x z m : ℕ) (hx : m ≤ x) (hz : m ≤ z) :
  m ∈ EvenAliquot.chains k x ↔ m ∈ EvenAliquot.chains k z
```

- `EvenAliquot.arrival_sources` · line 1062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.arrival_sources (k x : ℕ) :
  2 * EvenAliquot.arriving (EvenAliquot.mark k) EvenAliquot.aliSlope (2 * x) = ↑(EvenAliquot.sources k x).card / ↑x
```

- `EvenAliquot.count_incoming` · line 1100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.count_incoming (k x : ℕ) :
  ∑ m ∈ EvenAliquot.chains 0 x, ↑(EvenAliquot.incoming k x m) = ↑(EvenAliquot.edgeSources k x).card
```

- `EvenAliquot.source_error` · line 1105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.source_error (k x : ℕ) :
  |↑(EvenAliquot.sources k x).card - ↑(EvenAliquot.edgeSources k x).card| ≤ ↑(EvenAliquot.exits (2 * x)).card + 1
```

- `EvenAliquot.twice_top` · line 1130 · verified · axioms `Quot.sound`, `propext`

```lean
EvenAliquot.twice_top : Filter.Tendsto (fun x => 2 * x) Filter.atTop Filter.atTop
```

- `EvenAliquot.total_arrival` · line 1136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.total_arrival (k : ℕ) :
  Filter.Tendsto
    (fun x =>
      EvenAliquot.totalIncoming k x - 2 * EvenAliquot.arriving (EvenAliquot.mark k) EvenAliquot.aliSlope (2 * x))
    Filter.atTop (nhds 0)
```

- `EvenAliquot.incoming_transfer` · line 1153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.incoming_transfer {k : ℕ} (hf : EvenAliquot.RegularWeight (EvenAliquot.mark k)) :
  Filter.Tendsto
    (fun x =>
      EvenAliquot.totalIncoming k x - 2 * EvenAliquot.inverseMean (EvenAliquot.mark k) EvenAliquot.aliSlope (2 * x))
    Filter.atTop (nhds 0)
```

- `EvenAliquot.regular_mark_zero` · line 1166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_mark_zero : EvenAliquot.RegularWeight (EvenAliquot.mark 0)
```

- `EvenAliquot.expected_limit` · line 1178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.expected_limit (k : ℕ) : ∃ d, Filter.Tendsto (EvenAliquot.expectedMass k) Filter.atTop (nhds d)
```

- `EvenAliquot.inverse_zero` · line 1209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inverse_zero (x : ℕ) :
  2 * EvenAliquot.inverseMean (EvenAliquot.mark 0) EvenAliquot.aliSlope x = EvenAliquot.expectedMass 0 x
```

- `EvenAliquot.moment_one` · line 1223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.moment_one (k x : ℕ) :
  EvenAliquot.momentError (EvenAliquot.chains 0) (EvenAliquot.incoming k) (EvenAliquot.rate k) 1 x =
    EvenAliquot.totalIncoming k x - EvenAliquot.expectedMass k x
```

- `EvenAliquot.first_moment` · line 1229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.first_moment :
  Filter.Tendsto (EvenAliquot.momentError (EvenAliquot.chains 0) (EvenAliquot.incoming 0) (EvenAliquot.rate 0) 1)
    Filter.atTop (nhds 0)
```

- `EvenAliquot.not_summable_prime_recip_mod` · line 1241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.not_summable_prime_recip_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
  ¬Summable fun n => if Nat.Prime n ∧ ↑n = a then 1 / ↑n else 0
```

- `EvenAliquot.large_prime_set` · line 1335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.large_prime_set (T : ℕ) (hT : 0 < T) (C : ℝ) : ∃ P, (∀ p ∈ P, Nat.Prime p ∧ T ∣ p + 1) ∧ C < ∑ p ∈ P, 1 / ↑p
```

- `EvenAliquot.dvmean` · line 1352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.dvmean {p : ℕ} (hp : 0 < p) :
  Filter.Tendsto (EvenAliquot.meanAt (EvenAliquot.dvdInd p)) Filter.atTop (nhds (1 / ↑p))
```

- `EvenAliquot.dvprod` · line 1362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.dvprod {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
  Filter.Tendsto (EvenAliquot.meanAt fun i => EvenAliquot.dvdInd p i * EvenAliquot.dvdInd q i) Filter.atTop
    (nhds (if p = q then 1 / ↑p else 1 / ↑p * (1 / ↑q)))
```

- `EvenAliquot.mean_sum` · line 1393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_sum {P : Finset ℕ} {f : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
  (h : ∀ p ∈ P, Filter.Tendsto (EvenAliquot.meanAt (f p)) Filter.atTop (nhds (d p))) :
  Filter.Tendsto (EvenAliquot.meanAt fun i => ∑ p ∈ P, f p i) Filter.atTop (nhds (∑ p ∈ P, d p))
```

- `EvenAliquot.mean_sq` · line 1404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_sq {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
  Filter.Tendsto (EvenAliquot.meanAt fun i => EvenAliquot.numP P i ^ 2) Filter.atTop (nhds (EvenAliquot.secondP P))
```

- `EvenAliquot.second_le` · line 1417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.second_le (P : Finset ℕ) : EvenAliquot.secondP P ≤ EvenAliquot.massP P ^ 2 + EvenAliquot.massP P
```

- `EvenAliquot.mean_penalty` · line 1433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_penalty {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
  Filter.Tendsto (EvenAliquot.meanAt (EvenAliquot.penalty P)) Filter.atTop
    (nhds
      (EvenAliquot.secondP P - 2 * EvenAliquot.massP P * EvenAliquot.massP P + EvenAliquot.massP P ^ 2 +
        2 * EvenAliquot.massP P * ∑ p ∈ P, 1 / ↑p ^ 2))
```

- `EvenAliquot.prime_square_forced` · line 1457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.prime_square_forced {p n T : ℕ} (hp : Nat.Prime p) (ht : T ∣ p + 1) (hn : ¬T ∣ EvenAliquot.sig n)
  (hd : p ∣ n) : p * p ∣ n
```

- `EvenAliquot.penalty_le` · line 1471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.penalty_le {P : Finset ℕ} {T : ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ T ∣ p + 1) (x : ℕ) :
  EvenAliquot.massP P ^ 2 * EvenAliquot.meanAt (EvenAliquot.badMod T) x ≤ EvenAliquot.meanAt (EvenAliquot.penalty P) x
```

- `EvenAliquot.mod_sparse` · line 1497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mod_sparse (T : ℕ) (hT : 0 < T) :
  Filter.Tendsto (EvenAliquot.meanAt (EvenAliquot.badMod T)) Filter.atTop (nhds 0)
```

- `EvenAliquot.converges_approx` · line 1522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.converges_approx {g : ℕ → ℝ}
  (h : ∀ (ε : ℝ), 0 < ε → ∃ z, EvenAliquot.Converges z ∧ ∀ᶠ (x : ℕ) in Filter.atTop, |g x - z x| < ε) :
  EvenAliquot.Converges g
```

- `EvenAliquot.periodic_weight` · line 1539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.periodic_weight {f w : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) {T : ℕ} (hT : 0 < T)
  (hp : Function.Periodic w T) : EvenAliquot.Converges (EvenAliquot.meanAt fun i => f i * w i)
```

- `EvenAliquot.regular_mul` · line 1556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_mul {f w : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) {T : ℕ} (hT : 0 < T)
  (hp : Function.Periodic w T) : EvenAliquot.RegularWeight fun i => f i * w i
```

- `EvenAliquot.inv_mean_limit` · line 1567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inv_mean_limit {f b : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) (hf' : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1)
  (hb : EvenAliquot.ApproxSlope b) : EvenAliquot.Converges (EvenAliquot.inverseMean f b)
```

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

- `EvenAliquot.constant_cutoff` · line 768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.constant_cutoff {f : ℕ → ℝ} {c d : ℝ} (hc : 1 ≤ c) (hf : Tendsto (meanAt f) atTop (nhds d)) :
  Tendsto (arriving f fun x => c) atTop (nhds (d / c))
```

- `EvenAliquot.periodic_transfer` · line 800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.periodic_transfer {f b : ℕ → ℝ} (hf : RegularWeight f) (hb : ∀ (i : ℕ), 1 ≤ b i) {T : ℕ} (hT : 0 < T)
  (hp : Function.Periodic b T) : Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0)
```

- `EvenAliquot.inv_cost` · line 834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inv_cost {a b t : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (ht : t ≤ 1) : t / a - t / b ≤ b - a
```

- `EvenAliquot.deviation_upper` · line 844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.deviation_upper {a b t v : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) :
  deviation t b v x ≤ deviation t a v x + (b - a)
```

- `EvenAliquot.deviation_lower` · line 852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.deviation_lower {a b t v δ : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v)
  (hδ : 0 < δ) : deviation t (a + δ) v x - δ - (b - a) / δ ≤ deviation t b v x
```

- `EvenAliquot.arrival_bounds` · line 865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.arrival_bounds {a b f : ℕ → ℝ} (ha : ∀ (i : ℕ), 1 ≤ a i) (hb : ∀ (i : ℕ), a i ≤ b i)
  (hf : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1) {δ : ℝ} (hδ : 0 < δ) {x : ℕ} (hx : 0 < x) :
  arriving f (fun i => a i + δ) x - inverseMean f (fun i => a i + δ) x - δ - meanAt (fun i => b i - a i) x / δ ≤
      arriving f b x - inverseMean f b x ∧
    arriving f b x - inverseMean f b x ≤ arriving f a x - inverseMean f a x + meanAt (fun i => b i - a i) x
```

- `EvenAliquot.weight_transfer` · line 893 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.weight_transfer {f b : ℕ → ℝ} (hf : RegularWeight f) (hf' : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1)
  (hb : ApproxSlope b) : Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0)
```

- `EvenAliquot.slope_period` · line 920 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.slope_period {D : ℕ} (hD : 2 ≤ D) : Function.Periodic (smallSlope D) D.factorial
```

- `EvenAliquot.slope_le` · line 927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.slope_le (D i : ℕ) : smallSlope D i ≤ aliSlope i
```

- `EvenAliquot.slope_error` · line 935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.slope_error {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
  meanAt (fun i => aliSlope i - smallSlope D i) x ≤ 2 * ∑ d ∈ Ico (D + 1) (x + 1), 1 / ↑d ^ 2
```

- `EvenAliquot.ali_approx` · line 952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.ali_approx : ApproxSlope aliSlope
```

- `EvenAliquot.aliquot_transfer` · line 973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.aliquot_transfer {f : ℕ → ℝ} (hf : RegularWeight f) (hf' : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1) :
  Tendsto (fun x => arriving f aliSlope x - inverseMean f aliSlope x) atTop (nhds 0)
```

- `EvenAliquot.even_to_odd` · line 981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.even_to_odd {n : ℕ} (he : Even n) (ho : Odd (s n)) : ∃ t, n = t * t ∨ n = 2 * (t * t)
```

- `EvenAliquot.exits_le` · line 1006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exits_le (x : ℕ) : #(exits x) ≤ 2 * (x.sqrt + 1)
```

- `EvenAliquot.exits_zero` · line 1023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exits_zero : Tendsto (fun x => ↑(#(exits x)) / ↑x) atTop (nhds 0)
```

- `EvenAliquot.chains_cutoff` · line 1039 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_cutoff (k x z m : ℕ) (hx : m ≤ x) (hz : m ≤ z) : m ∈ chains k x ↔ m ∈ chains k z
```

- `EvenAliquot.arrival_sources` · line 1063 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.arrival_sources (k x : ℕ) : 2 * arriving (mark k) aliSlope (2 * x) = ↑(#(sources k x)) / ↑x
```

- `EvenAliquot.count_incoming` · line 1101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.count_incoming (k x : ℕ) : ∑ m ∈ chains 0 x, ↑(incoming k x m) = ↑(#(edgeSources k x))
```

- `EvenAliquot.source_error` · line 1106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.source_error (k x : ℕ) : |↑(#(sources k x)) - ↑(#(edgeSources k x))| ≤ ↑(#(exits (2 * x))) + 1
```

- `EvenAliquot.twice_top` · line 1131 · verified · axioms `Quot.sound`, `propext`

```lean
EvenAliquot.twice_top : Tendsto (fun x => 2 * x) atTop atTop
```

- `EvenAliquot.total_arrival` · line 1137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.total_arrival (k : ℕ) :
  Tendsto (fun x => totalIncoming k x - 2 * arriving (mark k) aliSlope (2 * x)) atTop (nhds 0)
```

- `EvenAliquot.incoming_transfer` · line 1154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.incoming_transfer {k : ℕ} (hf : RegularWeight (mark k)) :
  Tendsto (fun x => totalIncoming k x - 2 * inverseMean (mark k) aliSlope (2 * x)) atTop (nhds 0)
```

- `EvenAliquot.regular_mark_zero` · line 1167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_mark_zero : RegularWeight (mark 0)
```

- `EvenAliquot.expected_limit` · line 1179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.expected_limit (k : ℕ) : ∃ d, Tendsto (expectedMass k) atTop (nhds d)
```

- `EvenAliquot.inverse_zero` · line 1210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inverse_zero (x : ℕ) : 2 * inverseMean (mark 0) aliSlope x = expectedMass 0 x
```

- `EvenAliquot.moment_one` · line 1224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.moment_one (k x : ℕ) :
  momentError (chains 0) (incoming k) (rate k) 1 x = totalIncoming k x - expectedMass k x
```

- `EvenAliquot.first_moment` · line 1230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.first_moment : Tendsto (momentError (chains 0) (incoming 0) (rate 0) 1) atTop (nhds 0)
```

### [`chk.lean`](lean/unverified/chk.lean)

**unverified — fails.**

First error

> Unknown constant `Real.hasSum_pow_div_factorial`

No named theorems or lemmas found.

### [`edge.lean`](lean/edge.lean)

**verified (not standalone, imports `Base.lean`).**

- `EvenAliquot.regular_close` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_close {f g h : ℕ → ℝ} (hf : RegularWeight f) (hh : Tendsto (meanAt h) atTop (nhds 0))
  (he : ∀ (i : ℕ), |g i - f i| ≤ h i) : RegularWeight g
```

- `EvenAliquot.edge_regular` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.edge_regular {k T j : ℕ} (hreg : RegularWeight (mark k)) (hT : 0 < T) (hj : j < T) :
  RegularWeight (edgeWeight k T j)
```

- `EvenAliquot.sum_by_mark` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sum_by_mark (k x : ℕ) (g : ℕ → ℝ) (hg : g 0 = 0) :
  ∑ y ∈ chains k x, g y = ∑ i ∈ range x, mark k i * g (i + 1)
```

- `EvenAliquot.edge_identity` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.edge_identity (k T j x : ℕ) :
  (rowMean T j x fun x_1 => ↑(incoming k x x_1)) = 2 * arriving (edgeWeight k T j) aliSlope (2 * x)
```

- `EvenAliquot.edge_limit` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.edge_limit {k T j : ℕ} (hreg : RegularWeight (mark k)) (hT : 0 < T) (hj : j < T) :
  Converges fun x => rowMean T j x fun x_1 => ↑(incoming k x x_1)
```

- `EvenAliquot.row_identity` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.row_identity (k T j x : ℕ) :
  meanAt (fun i => if i % T = j then mark (k + 1) i else 0) x =
    (rowMean T j x fun x_1 => ↑(incoming k x x_1)) - rowMean T j x fun x_1 => ↑(excess k x x_1)
```

- `EvenAliquot.regular_next` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_next {k : ℕ} (h : RegularWeight (mark k)) (he : ExcessLimits k) : RegularWeight (mark (k + 1))
```

- `EvenAliquot.regular_count` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_count {k : ℕ} (h : RegularWeight (mark k)) : Converges fun x => ↑(#(chains k x)) / ↑x
```

- `EvenAliquot.density_of_excess` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_of_excess (he : ∀ k < 4, ExcessLimits k) : H2
```

### [`head.lean`](lean/head.lean)

**verified.**

No named theorems or lemmas found.

### [`initial.lean`](lean/unverified/initial.lean)

**unverified — contains sorry/admit, axioms outside the allowed set.**

- `OMA.solution` · line 7 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`, `sorryAx`

```lean
OMA.solution : OMA.R_oeis_a284156_R1.H2
```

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

- `constant_cutoff` · line 267 · unverified · axioms unavailable

```lean
lemma constant_cutoff {f : ℕ → ℝ} {c d : ℝ} (hc : 1 ≤ c)
    (hf : Tendsto (meanAt f) atTop (nhds d)) :
    Tendsto (arriving f (fun _ => c)) atTop (nhds (d/c))
```

- `periodic_transfer` · line 299 · unverified · axioms unavailable

```lean
lemma periodic_transfer {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hb : ∀ i, 1 ≤ b i) {T : ℕ} (hT : 0 < T) (hp : Function.Periodic b T) :
    Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0)
```

- `inv_cost` · line 333 · unverified · axioms unavailable

```lean
lemma inv_cost {a b t : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (ht : t ≤ 1) :
    t/a - t/b ≤ b-a
```

- `deviation_upper` · line 343 · unverified · axioms unavailable

```lean
lemma deviation_upper {a b t v : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) :
    deviation t b v x ≤ deviation t a v x + (b-a)
```

- `deviation_lower` · line 351 · unverified · axioms unavailable

```lean
lemma deviation_lower {a b t v δ : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) (hδ : 0 < δ) :
    deviation t (a+δ) v x - δ - (b-a)/δ ≤ deviation t b v x
```

- `arrival_bounds` · line 364 · unverified · axioms unavailable

```lean
lemma arrival_bounds {a b f : ℕ → ℝ} (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, a i ≤ b i)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) {δ : ℝ} (hδ : 0 < δ) {x : ℕ} (hx : 0 < x) :
    arriving f (fun i => a i + δ) x - inverseMean f (fun i => a i + δ) x - δ -
      meanAt (fun i => b i - a i) x / δ ≤ arriving f b x - inverseMean f b x ∧
    arriving f b x - inverseMean f b x ≤
      arriving f a x - inverseMean f a x + meanAt (fun i => b i - a i) x
```

- `weight_transfer` · line 392 · unverified · axioms unavailable

```lean
theorem weight_transfer {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hb : ApproxSlope b) :
    Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0)
```

- `slope_period` · line 419 · unverified · axioms unavailable

```lean
lemma slope_period {D : ℕ} (hD : 2 ≤ D) :
    Function.Periodic (smallSlope D) D.factorial
```

- `slope_le` · line 426 · unverified · axioms unavailable

```lean
lemma slope_le (D i : ℕ) : smallSlope D i ≤ aliSlope i
```

- `slope_error` · line 434 · unverified · axioms unavailable

```lean
lemma slope_error {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
    meanAt (fun i => aliSlope i - smallSlope D i) x ≤
      2 * ∑ d ∈ Ico (D+1) (x+1), 1/(d:ℝ)^2
```

- `ali_approx` · line 451 · unverified · axioms unavailable

```lean
lemma ali_approx : ApproxSlope aliSlope
```

- `aliquot_transfer` · line 472 · unverified · axioms unavailable

```lean
theorem aliquot_transfer {f : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    Tendsto (fun x => arriving f aliSlope x - inverseMean f aliSlope x) atTop (nhds 0)
```

- `even_to_odd` · line 479 · unverified · axioms unavailable

```lean
lemma even_to_odd {n : ℕ} (he : Even n) (ho : Odd (s n)) :
    ∃ t, n = t*t ∨ n = 2*(t*t)
```

- `exits_le` · line 504 · unverified · axioms unavailable

```lean
lemma exits_le (x : ℕ) : (exits x).card ≤ 2 * (x.sqrt + 1)
```

- `exits_zero` · line 521 · unverified · axioms unavailable

```lean
lemma exits_zero : Tendsto (fun x : ℕ => ((exits x).card : ℝ) / x) atTop (nhds 0)
```

- `chains_cutoff` · line 537 · unverified · axioms unavailable

```lean
lemma chains_cutoff (k x z m : ℕ) (hx : m ≤ x) (hz : m ≤ z) :
    m ∈ chains k x ↔ m ∈ chains k z
```

- `arrival_sources` · line 561 · unverified · axioms unavailable

```lean
lemma arrival_sources (k x : ℕ) :
    2 * arriving (mark k) aliSlope (2*x) = ((sources k x).card:ℝ) / x
```

- `count_incoming` · line 599 · unverified · axioms unavailable

```lean
lemma count_incoming (k x : ℕ) :
    (∑ m ∈ chains 0 x, (incoming k x m : ℝ)) = ((edgeSources k x).card : ℝ)
```

- `source_error` · line 604 · unverified · axioms unavailable

```lean
lemma source_error (k x : ℕ) :
    |((sources k x).card:ℝ) - (edgeSources k x).card| ≤ (exits (2*x)).card + 1
```

- `twice_top` · line 629 · unverified · axioms unavailable

```lean
lemma twice_top : Tendsto (fun x : ℕ => 2*x) atTop atTop
```

- `total_arrival` · line 635 · unverified · axioms unavailable

```lean
lemma total_arrival (k : ℕ) :
    Tendsto (fun x : ℕ => totalIncoming k x - 2 * arriving (mark k) aliSlope (2*x))
      atTop (nhds 0)
```

- `incoming_transfer` · line 652 · unverified · axioms unavailable

```lean
theorem incoming_transfer {k : ℕ} (hf : RegularWeight (mark k)) :
    Tendsto (fun x => totalIncoming k x - 2 * inverseMean (mark k) aliSlope (2*x))
      atTop (nhds 0)
```

- `regular_mark_zero` · line 665 · unverified · axioms unavailable

```lean
lemma regular_mark_zero : RegularWeight (mark 0)
```

- `expected_limit` · line 677 · unverified · axioms unavailable

```lean
lemma expected_limit (k : ℕ) : ∃ d, Tendsto (expectedMass k) atTop (nhds d)
```

- `inverse_zero` · line 708 · unverified · axioms unavailable

```lean
lemma inverse_zero (x : ℕ) : 2 * inverseMean (mark 0) aliSlope x = expectedMass 0 x
```

- `moment_one` · line 722 · unverified · axioms unavailable

```lean
lemma moment_one (k x : ℕ) :
    momentError (chains 0) (incoming k) (rate k) 1 x =
      totalIncoming k x - expectedMass k x
```

- `first_moment` · line 728 · unverified · axioms unavailable

```lean
theorem first_moment :
    Tendsto (momentError (chains 0) (incoming 0) (rate 0) 1) atTop (nhds 0)
```

### [`local.lean`](lean/local.lean)

**verified (not standalone, imports `Base.lean`).**

- `EvenAliquot.cost_mean` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.cost_mean {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
  ∃ D, 2 ≤ D ∧ ∀ᶠ (x : ℕ) in atTop, meanAt (cost D T δ) x < ε
```

- `EvenAliquot.good_cost` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.good_cost {D T i : ℕ} {δ : ℝ} (hδ : 0 < δ) (h : cost D T δ i < 1) :
  T * D.factorial ∣ sig (i + 1) ∧ aliSlope i - smallSlope D i < δ
```

- `EvenAliquot.ali_product` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.ali_product {i : ℕ} (he : Even (i + 1)) : ↑(i + 1) * aliSlope i = 2 * ↑(s (i + 1))
```

- `EvenAliquot.close_pair` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.close_pair {D T i j x : ℕ} {δ : ℝ} (hD : 2 ≤ D) (hδ : 0 < δ) (hi : cost D T δ i < 1) (hj : cost D T δ j < 1)
  (he : Even (i + 1)) (he' : Even (j + 1)) (hij : i < j) (hx : j < x) (heq : s (i + 1) = s (j + 1)) :
  i ≡ j [MOD T] ∧ ↑j - ↑i < δ * ↑x
```

- `EvenAliquot.localize_collisions` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.localize_collisions {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
  ∀ᶠ (x : ℕ) in atTop,
    ∃ E,
      ↑(#E) < ε * ↑x ∧
        ∀ (i j : ℕ),
          i < j →
            j < x →
              i ∉ E → j ∉ E → Even (i + 1) → Even (j + 1) → s (i + 1) = s (j + 1) → i ≡ j [MOD T] ∧ ↑j - ↑i < δ * ↑x
```

- `EvenAliquot.repeats_local` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.repeats_local {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
  ∀ᶠ (x : ℕ) in atTop, ∀ (A : Finset ℕ), (∀ i ∈ A, i < x ∧ Even (i + 1)) → ↑(#(repeats A \ nearby A T x δ)) < ε * ↑x
```

- `EvenAliquot.repeats_count` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.repeats_count (A : Finset ℕ) : #(repeats A) + #(image value A) = #A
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

### [`mcheck.lean`](lean/mcheck.lean)

**verified.**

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

### [`p.lean`](lean/p.lean)

**verified.**

- `EvenAliquot.not_summable_prime_recip_mod` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.not_summable_prime_recip_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
  ¬Summable fun n => if Nat.Prime n ∧ ↑n = a then 1 / ↑n else 0
```

- `EvenAliquot.large_prime_set` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.large_prime_set (T : ℕ) (hT : 0 < T) (C : ℝ) : ∃ P, (∀ p ∈ P, Nat.Prime p ∧ T ∣ p + 1) ∧ C < ∑ p ∈ P, 1 / ↑p
```

### [`par.lean`](lean/unverified/par.lean)

**unverified — fails.**

First error

> unknown namespace `Finset`

- `even_to_odd` · line 3 · unverified · axioms unavailable

```lean
lemma even_to_odd {n : ℕ} (he : Even n) (ho : Odd (s n)) :
    ∃ t, n = t*t ∨ n = 2*(t*t)
```

- `exits_le` · line 28 · unverified · axioms unavailable

```lean
lemma exits_le (x : ℕ) : (exits x).card ≤ 2 * (x.sqrt + 1)
```

- `exits_zero` · line 45 · unverified · axioms unavailable

```lean
lemma exits_zero : Tendsto (fun x : ℕ => ((exits x).card : ℝ) / x) atTop (nhds 0)
```

- `chains_cutoff` · line 61 · unverified · axioms unavailable

```lean
lemma chains_cutoff (k x z m : ℕ) (hx : m ≤ x) (hz : m ≤ z) :
    m ∈ chains k x ↔ m ∈ chains k z
```

### [`pc.lean`](lean/pc.lean)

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

- `EvenAliquot.even_to_odd` · line 289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.even_to_odd {n : ℕ} (he : Even n) (ho : Odd (s n)) : ∃ t, n = t * t ∨ n = 2 * (t * t)
```

- `EvenAliquot.exits_le` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exits_le (x : ℕ) : #(exits x) ≤ 2 * (x.sqrt + 1)
```

- `EvenAliquot.exits_zero` · line 331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exits_zero : Tendsto (fun x => ↑(#(exits x)) / ↑x) atTop (nhds 0)
```

- `EvenAliquot.chains_cutoff` · line 347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_cutoff (k x z m : ℕ) (hx : m ≤ x) (hz : m ≤ z) : m ∈ chains k x ↔ m ∈ chains k z
```

### [`pcheck.lean`](lean/unverified/pcheck.lean)

**unverified — fails.**

First error

> Unknown constant `Odd.of_mul_right`

No named theorems or lemmas found.

### [`pre.lean`](lean/pre.lean)

**verified.**

No named theorems or lemmas found.

### [`prime.lean`](lean/unverified/prime.lean)

**unverified — fails.**

First error

> unknown namespace `Topology`

- `not_summable_prime_recip_mod` · line 3 · unverified · axioms unavailable

```lean
private lemma not_summable_prime_recip_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / (n : ℝ) else 0)
```

- `large_prime_set` · line 97 · unverified · axioms unavailable

```lean
lemma large_prime_set (T : ℕ) (hT : 0 < T) (C : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ T ∣ p+1) ∧ C < ∑ p ∈ P, (1:ℝ)/p
```

### [`reg.lean`](lean/unverified/reg.lean)

**unverified — fails.**

First error

> Unknown identifier `Tendsto`

- `converges_approx` · line 4 · unverified · axioms unavailable

```lean
lemma converges_approx {g : ℕ → ℝ} (h : ∀ ε : ℝ, 0 < ε →
    ∃ z : ℕ → ℝ, Converges z ∧ ∀ᶠ x in atTop, |g x - z x| < ε) : Converges g
```

- `periodic_weight` · line 21 · unverified · axioms unavailable

```lean
lemma periodic_weight {f w : ℕ → ℝ} (hf : RegularWeight f)
    {T : ℕ} (hT : 0 < T) (hp : Function.Periodic w T) :
    Converges (meanAt (fun i => f i * w i))
```

- `regular_mul` · line 38 · unverified · axioms unavailable

```lean
lemma regular_mul {f w : ℕ → ℝ} (hf : RegularWeight f)
    {T : ℕ} (hT : 0 < T) (hp : Function.Periodic w T) :
    RegularWeight (fun i => f i * w i)
```

- `inv_mean_limit` · line 49 · unverified · axioms unavailable

```lean
lemma inv_mean_limit {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hb : ApproxSlope b) :
    Converges (inverseMean f b)
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `EvenAliquot.divisor_le_sum` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.divisor_le_sum {d n : ℕ} (h : d ∈ n.properDivisors) : d ≤ OMA.S_oeis_a284156.s n
```

- `EvenAliquot.even_bound` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.even_bound {n : ℕ} (h : Even n) : n ≤ 2 * OMA.S_oeis_a284156.s n
```

- `EvenAliquot.odd_to_even` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.odd_to_even {n : ℕ} (ho : Odd n) (he : Even (OMA.S_oeis_a284156.s n)) : ∃ t, n = t * t
```

- `EvenAliquot.root_cases` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.root_cases {t x L : ℕ} (hL : 0 < L) (h : OMA.S_oeis_a284156.s (t * t) ≤ x) :
  t ≤ L ^ 2 ∨ t ≤ x / L ∨ t ≤ x ∧ Nat.Prime t
```

- `EvenAliquot.oddHits_finite` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.oddHits_finite (x : ℕ) : (EvenAliquot.oddHits x).Finite
```

- `EvenAliquot.oddHits_le` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.oddHits_le (x L : ℕ) (hL : 0 < L) :
  (EvenAliquot.oddHits x).ncard ≤ L ^ 2 + 1 + (x / L + 1) + x.primeCounting
```

- `EvenAliquot.primes_sparse` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.primes_sparse : Filter.Tendsto (fun x => ↑x.primeCounting / ↑x) Filter.atTop (nhds 0)
```

- `EvenAliquot.oddHits_sparse` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.oddHits_sparse : Filter.Tendsto (fun x => ↑(EvenAliquot.oddHits x).ncard / ↑x) Filter.atTop (nhds 0)
```

- `EvenAliquot.hits_finite` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.hits_finite (k x : ℕ) : (EvenAliquot.hits k x).Finite
```

- `EvenAliquot.mem_chains_zero` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mem_chains_zero {x m : ℕ} : m ∈ EvenAliquot.chains 0 x ↔ m ≤ x ∧ Even m
```

- `EvenAliquot.mem_chains_succ` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mem_chains_succ {k x m : ℕ} :
  m ∈ EvenAliquot.chains (k + 1) x ↔ m ≤ x ∧ Even m ∧ ∃ y ∈ EvenAliquot.chains k (2 * x), OMA.S_oeis_a284156.s y = m
```

- `EvenAliquot.chains_sub` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_sub (k x : ℕ) : ↑(EvenAliquot.chains k x) ⊆ EvenAliquot.hits k x
```

- `EvenAliquot.chains_nested` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_nested (k x : ℕ) : EvenAliquot.chains (k + 1) x ⊆ EvenAliquot.chains k x
```

- `EvenAliquot.bad_step` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.bad_step (k x : ℕ) :
  (EvenAliquot.bad (k + 1) x).ncard ≤ (EvenAliquot.bad k (2 * x)).ncard + (EvenAliquot.oddHits x).ncard
```

- `EvenAliquot.bad_sparse` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.bad_sparse (k : ℕ) : Filter.Tendsto (fun x => ↑(EvenAliquot.bad k x).ncard / ↑x) Filter.atTop (nhds 0)
```

- `EvenAliquot.hits_nested` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.hits_nested (k x : ℕ) : EvenAliquot.hits (k + 1) x ⊆ EvenAliquot.hits k x
```

- `EvenAliquot.layer_sub` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.layer_sub (x : ℕ) :
  {m | m ≤ x ∧ Even m ∧ OMA.S_oeis_a284156.IsUntouchable4 m} = EvenAliquot.hits 3 x \ EvenAliquot.hits 4 x
```

- `EvenAliquot.layer_identity` · line 237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.layer_identity (x : ℕ) :
  ↑{m | m ≤ x ∧ Even m ∧ OMA.S_oeis_a284156.IsUntouchable4 m}.ncard / ↑x =
    ↑(EvenAliquot.layer x).card / ↑x + (↑(EvenAliquot.bad 3 x).ncard / ↑x - ↑(EvenAliquot.bad 4 x).ncard / ↑x)
```

- `EvenAliquot.density_iff_finite` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_iff_finite :
  OMA.R_oeis_a284156_R1.H2 ↔ ∃ d, Filter.Tendsto (fun x => ↑(EvenAliquot.layer x).card / ↑x) Filter.atTop (nhds d)
```

- `EvenAliquot.periodic_mean` · line 264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.periodic_mean (f : ℕ → ℝ) {T : ℕ} (hT : 0 < T) (hp : ∀ (i : ℕ), f (i + T) = f i) :
  Filter.Tendsto (EvenAliquot.meanAt f) Filter.atTop (nhds (EvenAliquot.meanAt f T))
```

- `EvenAliquot.truncRatio_period` · line 298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_period (D n : ℕ) : EvenAliquot.truncRatio D (n + D.factorial) = EvenAliquot.truncRatio D n
```

- `EvenAliquot.truncRatio_mono` · line 310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_mono (n : ℕ) {D E : ℕ} (h : D ≤ E) : EvenAliquot.truncRatio D n ≤ EvenAliquot.truncRatio E n
```

- `EvenAliquot.truncRatio_lower` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_lower {D n : ℕ} (hD : 2 ≤ D) (h : Even n) : 1 / 2 ≤ EvenAliquot.truncRatio D n
```

- `EvenAliquot.weight_bound` · line 325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.weight_bound (x d : ℕ) : ∑ i ∈ Finset.range x, EvenAliquot.weight (i + 1) d ≤ ↑x * (1 / ↑d ^ 2)
```

- `EvenAliquot.obs_mean` · line 336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.obs_mean (F : ℝ → ℝ) {D : ℕ} (hD : 2 ≤ D) :
  ∃ c, Filter.Tendsto (EvenAliquot.meanAt (EvenAliquot.obs F D)) Filter.atTop (nhds c)
```

- `EvenAliquot.obs_bound` · line 347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.obs_bound {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : EvenAliquot.Lip F K) {D E : ℕ} (hD : 2 ≤ D) (hDE : D ≤ E)
  (i : ℕ) :
  |EvenAliquot.obs F E i - EvenAliquot.obs F D i| ≤ K * ∑ d ∈ Finset.Ico (D + 1) (E + 1), EvenAliquot.weight (i + 1) d
```

- `EvenAliquot.mean_error` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_error {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : EvenAliquot.Lip F K) {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
  |EvenAliquot.meanAt (EvenAliquot.obs F x) x - EvenAliquot.meanAt (EvenAliquot.obs F D) x| ≤
    K * ∑ d ∈ Finset.Ico (D + 1) (x + 1), 1 / ↑d ^ 2
```

- `EvenAliquot.mean_converges` · line 379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_converges {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : EvenAliquot.Lip F K) :
  ∃ c, Filter.Tendsto (fun x => EvenAliquot.meanAt (EvenAliquot.obs F x) x) Filter.atTop (nhds c)
```

- `EvenAliquot.exp_neg_lip` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exp_neg_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ |x - y|
```

- `EvenAliquot.survive_range` · line 428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.survive_range (k : ℕ) {a : ℝ} (ha : 1 / 2 ≤ a) : 0 ≤ EvenAliquot.survive k a ∧ EvenAliquot.survive k a ≤ 1
```

- `EvenAliquot.inv_lip` · line 437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inv_lip {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) : |1 / a - 1 / b| ≤ 4 * |a - b|
```

- `EvenAliquot.survive_lip` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.survive_lip (k : ℕ) : ∃ K, 0 ≤ K ∧ EvenAliquot.Lip (EvenAliquot.survive k) K
```

- `EvenAliquot.truncRatio_full` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_full {x n : ℕ} (hn : 0 < n) (hx : n ≤ x) :
  EvenAliquot.truncRatio x n = ↑(OMA.S_oeis_a284156.s n) / ↑n
```

- `EvenAliquot.prediction_limit` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.prediction_limit (k : ℕ) : ∃ d, Filter.Tendsto (EvenAliquot.prediction k) Filter.atTop (nhds d)
```

- `EvenAliquot.density_iff_discrepancy` · line 515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_iff_discrepancy :
  OMA.R_oeis_a284156_R1.H2 ↔ ∃ d, Filter.Tendsto EvenAliquot.discrepancy Filter.atTop (nhds d)
```

- `EvenAliquot.density_of_prediction` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_of_prediction (h : Filter.Tendsto EvenAliquot.discrepancy Filter.atTop (nhds 0)) :
  OMA.R_oeis_a284156_R1.H2
```

- `EvenAliquot.binomial_tail` · line 530 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.binomial_tail (r q : ℕ) (hq : 0 < q) :
  |(if r = 0 then 1 else 0) - ∑ j ∈ Finset.range q, (-1) ^ j * ↑(r.choose j)| ≤ ↑(r.choose q)
```

- `EvenAliquot.rem_small` · line 551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.rem_small : Filter.Tendsto EvenAliquot.remTerm Filter.atTop (nhds 0)
```

- `EvenAliquot.exponential_tail` · line 554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exponential_tail (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |Real.exp (-u) - ∑ j ∈ Finset.range q, (-1) ^ j * (u ^ j / ↑j.factorial)| ≤ EvenAliquot.remTerm q * 2
```

- `EvenAliquot.vacancy_bound` · line 574 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_bound (r : ℕ) (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |(if r = 0 then 1 else 0) - Real.exp (-u) - ∑ j ∈ Finset.range q, (-1) ^ j * EvenAliquot.defect r u j| ≤
    EvenAliquot.defect r u q + 3 * EvenAliquot.remTerm q
```

- `EvenAliquot.sieve_bound` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sieve_bound {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ} {x : ℕ} (hx : 0 < x) (hA : (A x).card ≤ x + 1)
  (hu : ∀ m ∈ A x, |u m| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |EvenAliquot.vacancyError A r u x - ∑ j ∈ Finset.range q, (-1) ^ j * EvenAliquot.momentError A r u j x| ≤
    EvenAliquot.momentError A r u q x + 6 * EvenAliquot.remTerm q
```

- `EvenAliquot.sieve_limit` · line 613 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sieve_limit {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ} (hA : ∀ (x : ℕ), (A x).card ≤ x + 1)
  (hu : ∀ (x m : ℕ), m ∈ A x → |u m| ≤ 2)
  (h : ∀ (j : ℕ), Filter.Tendsto (EvenAliquot.momentError A r u j) Filter.atTop (nhds 0)) :
  Filter.Tendsto (EvenAliquot.vacancyError A r u) Filter.atTop (nhds 0)
```

- `EvenAliquot.rate_bound` · line 637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.rate_bound (k x m : ℕ) (hm : m ∈ EvenAliquot.chains 0 x) : |EvenAliquot.rate k m| ≤ 2
```

- `EvenAliquot.chains_by_count` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_by_count (k x : ℕ) :
  EvenAliquot.chains (k + 1) x = {m ∈ EvenAliquot.chains 0 x | 0 < EvenAliquot.incoming k x m}
```

- `EvenAliquot.pred_sum` · line 658 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.pred_sum (k x : ℕ) :
  EvenAliquot.prediction (k + 1) x = (∑ m ∈ EvenAliquot.chains 0 x, (1 - Real.exp (-EvenAliquot.rate k m))) / ↑x
```

- `EvenAliquot.vacancy_eq` · line 664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_eq (k x : ℕ) :
  EvenAliquot.vacancyError (EvenAliquot.chains 0) (EvenAliquot.incoming k) (EvenAliquot.rate k) x =
    EvenAliquot.prediction (k + 1) x - ↑(EvenAliquot.chains (k + 1) x).card / ↑x
```

- `EvenAliquot.vacancy_sparse` · line 682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_sparse {k : ℕ} (h : EvenAliquot.CollisionEstimate k) :
  Filter.Tendsto (EvenAliquot.vacancyError (EvenAliquot.chains 0) (EvenAliquot.incoming k) (EvenAliquot.rate k))
    Filter.atTop (nhds 0)
```

- `EvenAliquot.layer_count` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.layer_count (x : ℕ) :
  ↑(EvenAliquot.layer x).card = ↑(EvenAliquot.chains 3 x).card - ↑(EvenAliquot.chains 4 x).card
```

- `EvenAliquot.difference_formula` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.difference_formula (a b c d x : ℝ) : a - b / x - (c - d / x) = (d - b) / x - (c - a)
```

- `EvenAliquot.density_of_collisions` · line 720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_of_collisions (h2 : EvenAliquot.CollisionEstimate 2) (h3 : EvenAliquot.CollisionEstimate 3) :
  OMA.R_oeis_a284156_R1.H2
```

- `EvenAliquot.constant_cutoff` · line 740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.constant_cutoff {f : ℕ → ℝ} {c d : ℝ} (hc : 1 ≤ c)
  (hf : Filter.Tendsto (EvenAliquot.meanAt f) Filter.atTop (nhds d)) :
  Filter.Tendsto (EvenAliquot.arriving f fun x => c) Filter.atTop (nhds (d / c))
```

- `EvenAliquot.periodic_transfer` · line 772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.periodic_transfer {f b : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) (hb : ∀ (i : ℕ), 1 ≤ b i) {T : ℕ}
  (hT : 0 < T) (hp : Function.Periodic b T) :
  Filter.Tendsto (fun x => EvenAliquot.arriving f b x - EvenAliquot.inverseMean f b x) Filter.atTop (nhds 0)
```

- `EvenAliquot.inv_cost` · line 806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inv_cost {a b t : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (ht : t ≤ 1) : t / a - t / b ≤ b - a
```

- `EvenAliquot.deviation_upper` · line 816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.deviation_upper {a b t v : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) :
  EvenAliquot.deviation t b v x ≤ EvenAliquot.deviation t a v x + (b - a)
```

- `EvenAliquot.deviation_lower` · line 824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.deviation_lower {a b t v δ : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v)
  (hδ : 0 < δ) : EvenAliquot.deviation t (a + δ) v x - δ - (b - a) / δ ≤ EvenAliquot.deviation t b v x
```

- `EvenAliquot.arrival_bounds` · line 837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.arrival_bounds {a b f : ℕ → ℝ} (ha : ∀ (i : ℕ), 1 ≤ a i) (hb : ∀ (i : ℕ), a i ≤ b i)
  (hf : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1) {δ : ℝ} (hδ : 0 < δ) {x : ℕ} (hx : 0 < x) :
  EvenAliquot.arriving f (fun i => a i + δ) x - EvenAliquot.inverseMean f (fun i => a i + δ) x - δ -
        EvenAliquot.meanAt (fun i => b i - a i) x / δ ≤
      EvenAliquot.arriving f b x - EvenAliquot.inverseMean f b x ∧
    EvenAliquot.arriving f b x - EvenAliquot.inverseMean f b x ≤
      EvenAliquot.arriving f a x - EvenAliquot.inverseMean f a x + EvenAliquot.meanAt (fun i => b i - a i) x
```

- `EvenAliquot.weight_transfer` · line 865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.weight_transfer {f b : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) (hf' : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1)
  (hb : EvenAliquot.ApproxSlope b) :
  Filter.Tendsto (fun x => EvenAliquot.arriving f b x - EvenAliquot.inverseMean f b x) Filter.atTop (nhds 0)
```

- `EvenAliquot.slope_period` · line 892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.slope_period {D : ℕ} (hD : 2 ≤ D) : Function.Periodic (EvenAliquot.smallSlope D) D.factorial
```

- `EvenAliquot.slope_le` · line 899 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.slope_le (D i : ℕ) : EvenAliquot.smallSlope D i ≤ EvenAliquot.aliSlope i
```

- `EvenAliquot.slope_error` · line 907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.slope_error {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
  EvenAliquot.meanAt (fun i => EvenAliquot.aliSlope i - EvenAliquot.smallSlope D i) x ≤
    2 * ∑ d ∈ Finset.Ico (D + 1) (x + 1), 1 / ↑d ^ 2
```

- `EvenAliquot.ali_approx` · line 924 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.ali_approx : EvenAliquot.ApproxSlope EvenAliquot.aliSlope
```

- `EvenAliquot.aliquot_transfer` · line 945 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.aliquot_transfer {f : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) (hf' : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1) :
  Filter.Tendsto
    (fun x => EvenAliquot.arriving f EvenAliquot.aliSlope x - EvenAliquot.inverseMean f EvenAliquot.aliSlope x)
    Filter.atTop (nhds 0)
```

- `EvenAliquot.even_to_odd` · line 952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.even_to_odd {n : ℕ} (he : Even n) (ho : Odd (OMA.S_oeis_a284156.s n)) : ∃ t, n = t * t ∨ n = 2 * (t * t)
```

- `EvenAliquot.exits_le` · line 977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exits_le (x : ℕ) : (EvenAliquot.exits x).card ≤ 2 * (x.sqrt + 1)
```

- `EvenAliquot.exits_zero` · line 994 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exits_zero : Filter.Tendsto (fun x => ↑(EvenAliquot.exits x).card / ↑x) Filter.atTop (nhds 0)
```

- `EvenAliquot.chains_cutoff` · line 1010 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_cutoff (k x z m : ℕ) (hx : m ≤ x) (hz : m ≤ z) :
  m ∈ EvenAliquot.chains k x ↔ m ∈ EvenAliquot.chains k z
```

- `EvenAliquot.arrival_sources` · line 1034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.arrival_sources (k x : ℕ) :
  2 * EvenAliquot.arriving (EvenAliquot.mark k) EvenAliquot.aliSlope (2 * x) = ↑(EvenAliquot.sources k x).card / ↑x
```

- `EvenAliquot.count_incoming` · line 1072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.count_incoming (k x : ℕ) :
  ∑ m ∈ EvenAliquot.chains 0 x, ↑(EvenAliquot.incoming k x m) = ↑(EvenAliquot.edgeSources k x).card
```

- `EvenAliquot.source_error` · line 1077 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.source_error (k x : ℕ) :
  |↑(EvenAliquot.sources k x).card - ↑(EvenAliquot.edgeSources k x).card| ≤ ↑(EvenAliquot.exits (2 * x)).card + 1
```

- `EvenAliquot.twice_top` · line 1102 · verified · axioms `Quot.sound`, `propext`

```lean
EvenAliquot.twice_top : Filter.Tendsto (fun x => 2 * x) Filter.atTop Filter.atTop
```

- `EvenAliquot.total_arrival` · line 1108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.total_arrival (k : ℕ) :
  Filter.Tendsto
    (fun x =>
      EvenAliquot.totalIncoming k x - 2 * EvenAliquot.arriving (EvenAliquot.mark k) EvenAliquot.aliSlope (2 * x))
    Filter.atTop (nhds 0)
```

- `EvenAliquot.incoming_transfer` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.incoming_transfer {k : ℕ} (hf : EvenAliquot.RegularWeight (EvenAliquot.mark k)) :
  Filter.Tendsto
    (fun x =>
      EvenAliquot.totalIncoming k x - 2 * EvenAliquot.inverseMean (EvenAliquot.mark k) EvenAliquot.aliSlope (2 * x))
    Filter.atTop (nhds 0)
```

- `EvenAliquot.regular_mark_zero` · line 1138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_mark_zero : EvenAliquot.RegularWeight (EvenAliquot.mark 0)
```

- `EvenAliquot.expected_limit` · line 1150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.expected_limit (k : ℕ) : ∃ d, Filter.Tendsto (EvenAliquot.expectedMass k) Filter.atTop (nhds d)
```

- `EvenAliquot.inverse_zero` · line 1181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inverse_zero (x : ℕ) :
  2 * EvenAliquot.inverseMean (EvenAliquot.mark 0) EvenAliquot.aliSlope x = EvenAliquot.expectedMass 0 x
```

- `EvenAliquot.moment_one` · line 1195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.moment_one (k x : ℕ) :
  EvenAliquot.momentError (EvenAliquot.chains 0) (EvenAliquot.incoming k) (EvenAliquot.rate k) 1 x =
    EvenAliquot.totalIncoming k x - EvenAliquot.expectedMass k x
```

- `EvenAliquot.first_moment` · line 1201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.first_moment :
  Filter.Tendsto (EvenAliquot.momentError (EvenAliquot.chains 0) (EvenAliquot.incoming 0) (EvenAliquot.rate 0) 1)
    Filter.atTop (nhds 0)
```

- `EvenAliquot.not_summable_prime_recip_mod` · line 1213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.not_summable_prime_recip_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
  ¬Summable fun n => if Nat.Prime n ∧ ↑n = a then 1 / ↑n else 0
```

- `EvenAliquot.large_prime_set` · line 1307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.large_prime_set (T : ℕ) (hT : 0 < T) (C : ℝ) : ∃ P, (∀ p ∈ P, Nat.Prime p ∧ T ∣ p + 1) ∧ C < ∑ p ∈ P, 1 / ↑p
```

- `EvenAliquot.dvmean` · line 1324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.dvmean {p : ℕ} (hp : 0 < p) :
  Filter.Tendsto (EvenAliquot.meanAt (EvenAliquot.dvdInd p)) Filter.atTop (nhds (1 / ↑p))
```

- `EvenAliquot.dvprod` · line 1334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.dvprod {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
  Filter.Tendsto (EvenAliquot.meanAt fun i => EvenAliquot.dvdInd p i * EvenAliquot.dvdInd q i) Filter.atTop
    (nhds (if p = q then 1 / ↑p else 1 / ↑p * (1 / ↑q)))
```

- `EvenAliquot.mean_sum` · line 1365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_sum {P : Finset ℕ} {f : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
  (h : ∀ p ∈ P, Filter.Tendsto (EvenAliquot.meanAt (f p)) Filter.atTop (nhds (d p))) :
  Filter.Tendsto (EvenAliquot.meanAt fun i => ∑ p ∈ P, f p i) Filter.atTop (nhds (∑ p ∈ P, d p))
```

- `EvenAliquot.mean_sq` · line 1376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_sq {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
  Filter.Tendsto (EvenAliquot.meanAt fun i => EvenAliquot.numP P i ^ 2) Filter.atTop (nhds (EvenAliquot.secondP P))
```

- `EvenAliquot.second_le` · line 1389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.second_le (P : Finset ℕ) : EvenAliquot.secondP P ≤ EvenAliquot.massP P ^ 2 + EvenAliquot.massP P
```

- `EvenAliquot.mean_penalty` · line 1405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_penalty {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
  Filter.Tendsto (EvenAliquot.meanAt (EvenAliquot.penalty P)) Filter.atTop
    (nhds
      (EvenAliquot.secondP P - 2 * EvenAliquot.massP P * EvenAliquot.massP P + EvenAliquot.massP P ^ 2 +
        2 * EvenAliquot.massP P * ∑ p ∈ P, 1 / ↑p ^ 2))
```

- `EvenAliquot.prime_square_forced` · line 1429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.prime_square_forced {p n T : ℕ} (hp : Nat.Prime p) (ht : T ∣ p + 1) (hn : ¬T ∣ EvenAliquot.sig n)
  (hd : p ∣ n) : p * p ∣ n
```

- `EvenAliquot.penalty_le` · line 1443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.penalty_le {P : Finset ℕ} {T : ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ T ∣ p + 1) (x : ℕ) :
  EvenAliquot.massP P ^ 2 * EvenAliquot.meanAt (EvenAliquot.badMod T) x ≤ EvenAliquot.meanAt (EvenAliquot.penalty P) x
```

- `EvenAliquot.mod_sparse` · line 1469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mod_sparse (T : ℕ) (hT : 0 < T) :
  Filter.Tendsto (EvenAliquot.meanAt (EvenAliquot.badMod T)) Filter.atTop (nhds 0)
```

- `EvenAliquot.converges_approx` · line 1494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.converges_approx {g : ℕ → ℝ}
  (h : ∀ (ε : ℝ), 0 < ε → ∃ z, EvenAliquot.Converges z ∧ ∀ᶠ (x : ℕ) in Filter.atTop, |g x - z x| < ε) :
  EvenAliquot.Converges g
```

- `EvenAliquot.periodic_weight` · line 1511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.periodic_weight {f w : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) {T : ℕ} (hT : 0 < T)
  (hp : Function.Periodic w T) : EvenAliquot.Converges (EvenAliquot.meanAt fun i => f i * w i)
```

- `EvenAliquot.regular_mul` · line 1528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_mul {f w : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) {T : ℕ} (hT : 0 < T)
  (hp : Function.Periodic w T) : EvenAliquot.RegularWeight fun i => f i * w i
```

- `EvenAliquot.inv_mean_limit` · line 1539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inv_mean_limit {f b : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) (hf' : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1)
  (hb : EvenAliquot.ApproxSlope b) : EvenAliquot.Converges (EvenAliquot.inverseMean f b)
```

- `EvenAliquot.regular_close` · line 1559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_close {f g h : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f)
  (hh : Filter.Tendsto (EvenAliquot.meanAt h) Filter.atTop (nhds 0)) (he : ∀ (i : ℕ), |g i - f i| ≤ h i) :
  EvenAliquot.RegularWeight g
```

- `EvenAliquot.edge_regular` · line 1586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.edge_regular {k T j : ℕ} (hreg : EvenAliquot.RegularWeight (EvenAliquot.mark k)) (hT : 0 < T) (hj : j < T) :
  EvenAliquot.RegularWeight (EvenAliquot.edgeWeight k T j)
```

- `EvenAliquot.sum_by_mark` · line 1632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sum_by_mark (k x : ℕ) (g : ℕ → ℝ) (hg : g 0 = 0) :
  ∑ y ∈ EvenAliquot.chains k x, g y = ∑ i ∈ Finset.range x, EvenAliquot.mark k i * g (i + 1)
```

- `EvenAliquot.edge_identity` · line 1649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.edge_identity (k T j x : ℕ) :
  (EvenAliquot.rowMean T j x fun x_1 => ↑(EvenAliquot.incoming k x x_1)) =
    2 * EvenAliquot.arriving (EvenAliquot.edgeWeight k T j) EvenAliquot.aliSlope (2 * x)
```

- `EvenAliquot.edge_limit` · line 1680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.edge_limit {k T j : ℕ} (hreg : EvenAliquot.RegularWeight (EvenAliquot.mark k)) (hT : 0 < T) (hj : j < T) :
  EvenAliquot.Converges fun x => EvenAliquot.rowMean T j x fun x_1 => ↑(EvenAliquot.incoming k x x_1)
```

- `EvenAliquot.row_identity` · line 1699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.row_identity (k T j x : ℕ) :
  EvenAliquot.meanAt (fun i => if i % T = j then EvenAliquot.mark (k + 1) i else 0) x =
    (EvenAliquot.rowMean T j x fun x_1 => ↑(EvenAliquot.incoming k x x_1)) -
      EvenAliquot.rowMean T j x fun x_1 => ↑(EvenAliquot.excess k x x_1)
```

- `EvenAliquot.regular_next` · line 1722 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_next {k : ℕ} (h : EvenAliquot.RegularWeight (EvenAliquot.mark k))
  (he : EvenAliquot.ExcessLimits k) : EvenAliquot.RegularWeight (EvenAliquot.mark (k + 1))
```

- `EvenAliquot.regular_count` · line 1729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_count {k : ℕ} (h : EvenAliquot.RegularWeight (EvenAliquot.mark k)) :
  EvenAliquot.Converges fun x => ↑(EvenAliquot.chains k x).card / ↑x
```

- `EvenAliquot.density_of_excess` · line 1758 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_of_excess (he : ∀ k < 4, EvenAliquot.ExcessLimits k) : OMA.R_oeis_a284156_R1.H2
```

- `EvenAliquot.cost_mean` · line 1773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.cost_mean {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
  ∃ D, 2 ≤ D ∧ ∀ᶠ (x : ℕ) in Filter.atTop, EvenAliquot.meanAt (EvenAliquot.cost D T δ) x < ε
```

- `EvenAliquot.good_cost` · line 1797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.good_cost {D T i : ℕ} {δ : ℝ} (hδ : 0 < δ) (h : EvenAliquot.cost D T δ i < 1) :
  T * D.factorial ∣ EvenAliquot.sig (i + 1) ∧ EvenAliquot.aliSlope i - EvenAliquot.smallSlope D i < δ
```

- `EvenAliquot.ali_product` · line 1807 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.ali_product {i : ℕ} (he : Even (i + 1)) :
  ↑(i + 1) * EvenAliquot.aliSlope i = 2 * ↑(OMA.S_oeis_a284156.s (i + 1))
```

- `EvenAliquot.close_pair` · line 1813 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.close_pair {D T i j x : ℕ} {δ : ℝ} (hD : 2 ≤ D) (hδ : 0 < δ) (hi : EvenAliquot.cost D T δ i < 1)
  (hj : EvenAliquot.cost D T δ j < 1) (he : Even (i + 1)) (he' : Even (j + 1)) (hij : i < j) (hx : j < x)
  (heq : OMA.S_oeis_a284156.s (i + 1) = OMA.S_oeis_a284156.s (j + 1)) : i ≡ j [MOD T] ∧ ↑j - ↑i < δ * ↑x
```

- `EvenAliquot.localize_collisions` · line 1842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.localize_collisions {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
  ∀ᶠ (x : ℕ) in Filter.atTop,
    ∃ E,
      ↑E.card < ε * ↑x ∧
        ∀ (i j : ℕ),
          i < j →
            j < x →
              i ∉ E →
                j ∉ E →
                  Even (i + 1) →
                    Even (j + 1) →
                      OMA.S_oeis_a284156.s (i + 1) = OMA.S_oeis_a284156.s (j + 1) → i ≡ j [MOD T] ∧ ↑j - ↑i < δ * ↑x
```

- `EvenAliquot.repeats_local` · line 1877 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.repeats_local {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
  ∀ᶠ (x : ℕ) in Filter.atTop,
    ∀ (A : Finset ℕ),
      (∀ i ∈ A, i < x ∧ Even (i + 1)) → ↑(EvenAliquot.repeats A \ EvenAliquot.nearby A T x δ).card < ε * ↑x
```

- `EvenAliquot.repeats_count` · line 1916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.repeats_count (A : Finset ℕ) :
  (EvenAliquot.repeats A).card + (Finset.image EvenAliquot.value A).card = A.card
```

### [`scout-oeis-a284156.R1.H2.lean`](lean/unverified/scout-oeis-a284156.R1.H2.lean)

**unverified — fails.**

First error

> unsolved goals
> ⊢ ∀ k < 4, EvenAliquot.ExcessLimits k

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

- `periodic_mean` · line 264 · unverified · axioms unavailable

```lean
lemma periodic_mean (f : ℕ → ℝ) {T : ℕ} (hT : 0 < T) (hp : ∀ i, f (i+T) = f i) :
    Tendsto (meanAt f) atTop (nhds (meanAt f T))
```

- `truncRatio_period` · line 298 · unverified · axioms unavailable

```lean
lemma truncRatio_period (D n : ℕ) :
    truncRatio D (n + D.factorial) = truncRatio D n
```

- `truncRatio_mono` · line 310 · unverified · axioms unavailable

```lean
lemma truncRatio_mono (n : ℕ) {D E : ℕ} (h : D ≤ E) :
    truncRatio D n ≤ truncRatio E n
```

- `truncRatio_lower` · line 319 · unverified · axioms unavailable

```lean
lemma truncRatio_lower {D n : ℕ} (hD : 2 ≤ D) (h : Even n) :
    (1:ℝ)/2 ≤ truncRatio D n
```

- `weight_bound` · line 325 · unverified · axioms unavailable

```lean
lemma weight_bound (x d : ℕ) :
    (∑ i ∈ range x, weight (i+1) d) ≤ (x : ℝ) * (1 / (d:ℝ)^2)
```

- `obs_mean` · line 336 · unverified · axioms unavailable

```lean
lemma obs_mean (F : ℝ → ℝ) {D : ℕ} (hD : 2 ≤ D) :
    ∃ c : ℝ, Tendsto (meanAt (obs F D)) atTop (nhds c)
```

- `obs_bound` · line 347 · unverified · axioms unavailable

```lean
lemma obs_bound {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K)
    {D E : ℕ} (hD : 2 ≤ D) (hDE : D ≤ E) (i : ℕ) :
    |obs F E i - obs F D i| ≤ K * ∑ d ∈ Ico (D+1) (E+1), weight (i+1) d
```

- `mean_error` · line 362 · unverified · axioms unavailable

```lean
lemma mean_error {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K)
    {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
    |meanAt (obs F x) x - meanAt (obs F D) x| ≤
      K * ∑ d ∈ Ico (D+1) (x+1), 1/(d:ℝ)^2
```

- `mean_converges` · line 379 · unverified · axioms unavailable

```lean
theorem mean_converges {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K) :
    ∃ c : ℝ, Tendsto (fun x : ℕ => meanAt (obs F x) x) atTop (nhds c)
```

- `exp_neg_lip` · line 410 · unverified · axioms unavailable

```lean
lemma exp_neg_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x-y|
```

- `survive_range` · line 428 · unverified · axioms unavailable

```lean
lemma survive_range (k : ℕ) {a : ℝ} (ha : 1/2 ≤ a) :
    0 ≤ survive k a ∧ survive k a ≤ 1
```

- `inv_lip` · line 437 · unverified · axioms unavailable

```lean
lemma inv_lip {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    |1/a - 1/b| ≤ 4 * |a-b|
```

- `survive_lip` · line 446 · unverified · axioms unavailable

```lean
lemma survive_lip (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ Lip (survive k) K
```

- `truncRatio_full` · line 475 · unverified · axioms unavailable

```lean
lemma truncRatio_full {x n : ℕ} (hn : 0 < n) (hx : n ≤ x) :
    truncRatio x n = (s n : ℝ) / n
```

- `prediction_limit` · line 500 · unverified · axioms unavailable

```lean
theorem prediction_limit (k : ℕ) : ∃ d, Tendsto (prediction k) atTop (nhds d)
```

- `density_iff_discrepancy` · line 515 · unverified · axioms unavailable

```lean
theorem density_iff_discrepancy :
    H2 ↔ ∃ d : ℝ, Tendsto discrepancy atTop (nhds d)
```

- `density_of_prediction` · line 526 · unverified · axioms unavailable

```lean
theorem density_of_prediction (h : Tendsto discrepancy atTop (nhds 0)) : H2
```

- `binomial_tail` · line 530 · unverified · axioms unavailable

```lean
lemma binomial_tail (r q : ℕ) (hq : 0 < q) :
    |(if r = 0 then (1:ℝ) else 0) -
      (∑ j ∈ range q, (-1:ℝ)^j * r.choose j)| ≤ (r.choose q : ℝ)
```

- `rem_small` · line 551 · unverified · axioms unavailable

```lean
lemma rem_small : Tendsto remTerm atTop (nhds 0)
```

- `exponential_tail` · line 554 · unverified · axioms unavailable

```lean
lemma exponential_tail (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
    |Real.exp (-u) - ∑ j ∈ range q, (-1:ℝ)^j * (u^j / j.factorial)| ≤ remTerm q * 2
```

- `vacancy_bound` · line 574 · unverified · axioms unavailable

```lean
lemma vacancy_bound (r : ℕ) (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
    |(if r = 0 then (1:ℝ) else 0) - Real.exp (-u) -
      (∑ j ∈ range q, (-1:ℝ)^j * defect r u j)| ≤ defect r u q + 3 * remTerm q
```

- `sieve_bound` · line 594 · unverified · axioms unavailable

```lean
lemma sieve_bound {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ}
    {x : ℕ} (hx : 0 < x) (hA : (A x).card ≤ x+1) (hu : ∀ m ∈ A x, |u m| ≤ 2)
    (q : ℕ) (hq : 3 ≤ q) :
    |vacancyError A r u x - ∑ j ∈ range q, (-1:ℝ)^j * momentError A r u j x| ≤
      momentError A r u q x + 6 * remTerm q
```

- `sieve_limit` · line 613 · unverified · axioms unavailable

```lean
lemma sieve_limit {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ}
    (hA : ∀ x, (A x).card ≤ x+1) (hu : ∀ x, ∀ m ∈ A x, |u m| ≤ 2)
    (h : ∀ j, Tendsto (momentError A r u j) atTop (nhds 0)) :
    Tendsto (vacancyError A r u) atTop (nhds 0)
```

- `rate_bound` · line 637 · unverified · axioms unavailable

```lean
lemma rate_bound (k x : ℕ) (m : ℕ) (hm : m ∈ chains 0 x) : |rate k m| ≤ 2
```

- `chains_by_count` · line 652 · unverified · axioms unavailable

```lean
lemma chains_by_count (k x : ℕ) :
    chains (k+1) x = (chains 0 x).filter (fun m => 0 < incoming k x m)
```

- `pred_sum` · line 658 · unverified · axioms unavailable

```lean
lemma pred_sum (k x : ℕ) : prediction (k+1) x =
    (∑ m ∈ chains 0 x, (1 - Real.exp (-rate k m))) / x
```

- `vacancy_eq` · line 664 · unverified · axioms unavailable

```lean
lemma vacancy_eq (k x : ℕ) : vacancyError (chains 0) (incoming k) (rate k) x =
    prediction (k+1) x - ((chains (k+1) x).card : ℝ) / x
```

- `vacancy_sparse` · line 682 · unverified · axioms unavailable

```lean
lemma vacancy_sparse {k : ℕ} (h : CollisionEstimate k) :
    Tendsto (vacancyError (chains 0) (incoming k) (rate k)) atTop (nhds 0)
```

- `layer_count` · line 712 · unverified · axioms unavailable

```lean
lemma layer_count (x : ℕ) : ((layer x).card : ℝ) =
    ((chains 3 x).card : ℝ) - ((chains 4 x).card : ℝ)
```

- `difference_formula` · line 717 · unverified · axioms unavailable

```lean
lemma difference_formula (a b c d x : ℝ) :
    a - b / x - (c - d / x) = (d-b)/x - (c-a)
```

- `density_of_collisions` · line 720 · unverified · axioms unavailable

```lean
theorem density_of_collisions (h2 : CollisionEstimate 2) (h3 : CollisionEstimate 3) : H2
```

- `constant_cutoff` · line 740 · unverified · axioms unavailable

```lean
lemma constant_cutoff {f : ℕ → ℝ} {c d : ℝ} (hc : 1 ≤ c)
    (hf : Tendsto (meanAt f) atTop (nhds d)) :
    Tendsto (arriving f (fun _ => c)) atTop (nhds (d/c))
```

- `periodic_transfer` · line 772 · unverified · axioms unavailable

```lean
lemma periodic_transfer {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hb : ∀ i, 1 ≤ b i) {T : ℕ} (hT : 0 < T) (hp : Function.Periodic b T) :
    Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0)
```

- `inv_cost` · line 806 · unverified · axioms unavailable

```lean
lemma inv_cost {a b t : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (ht : t ≤ 1) :
    t/a - t/b ≤ b-a
```

- `deviation_upper` · line 816 · unverified · axioms unavailable

```lean
lemma deviation_upper {a b t v : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) :
    deviation t b v x ≤ deviation t a v x + (b-a)
```

- `deviation_lower` · line 824 · unverified · axioms unavailable

```lean
lemma deviation_lower {a b t v δ : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) (hδ : 0 < δ) :
    deviation t (a+δ) v x - δ - (b-a)/δ ≤ deviation t b v x
```

- `arrival_bounds` · line 837 · unverified · axioms unavailable

```lean
lemma arrival_bounds {a b f : ℕ → ℝ} (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, a i ≤ b i)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) {δ : ℝ} (hδ : 0 < δ) {x : ℕ} (hx : 0 < x) :
    arriving f (fun i => a i + δ) x - inverseMean f (fun i => a i + δ) x - δ -
      meanAt (fun i => b i - a i) x / δ ≤ arriving f b x - inverseMean f b x ∧
    arriving f b x - inverseMean f b x ≤
      arriving f a x - inverseMean f a x + meanAt (fun i => b i - a i) x
```

- `weight_transfer` · line 865 · unverified · axioms unavailable

```lean
theorem weight_transfer {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hb : ApproxSlope b) :
    Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0)
```

- `slope_period` · line 892 · unverified · axioms unavailable

```lean
lemma slope_period {D : ℕ} (hD : 2 ≤ D) :
    Function.Periodic (smallSlope D) D.factorial
```

- `slope_le` · line 899 · unverified · axioms unavailable

```lean
lemma slope_le (D i : ℕ) : smallSlope D i ≤ aliSlope i
```

- `slope_error` · line 907 · unverified · axioms unavailable

```lean
lemma slope_error {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
    meanAt (fun i => aliSlope i - smallSlope D i) x ≤
      2 * ∑ d ∈ Ico (D+1) (x+1), 1/(d:ℝ)^2
```

- `ali_approx` · line 924 · unverified · axioms unavailable

```lean
lemma ali_approx : ApproxSlope aliSlope
```

- `aliquot_transfer` · line 945 · unverified · axioms unavailable

```lean
theorem aliquot_transfer {f : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    Tendsto (fun x => arriving f aliSlope x - inverseMean f aliSlope x) atTop (nhds 0)
```

- `even_to_odd` · line 952 · unverified · axioms unavailable

```lean
lemma even_to_odd {n : ℕ} (he : Even n) (ho : Odd (s n)) :
    ∃ t, n = t*t ∨ n = 2*(t*t)
```

- `exits_le` · line 977 · unverified · axioms unavailable

```lean
lemma exits_le (x : ℕ) : (exits x).card ≤ 2 * (x.sqrt + 1)
```

- `exits_zero` · line 994 · unverified · axioms unavailable

```lean
lemma exits_zero : Tendsto (fun x : ℕ => ((exits x).card : ℝ) / x) atTop (nhds 0)
```

- `chains_cutoff` · line 1010 · unverified · axioms unavailable

```lean
lemma chains_cutoff (k x z m : ℕ) (hx : m ≤ x) (hz : m ≤ z) :
    m ∈ chains k x ↔ m ∈ chains k z
```

- `arrival_sources` · line 1034 · unverified · axioms unavailable

```lean
lemma arrival_sources (k x : ℕ) :
    2 * arriving (mark k) aliSlope (2*x) = ((sources k x).card:ℝ) / x
```

- `count_incoming` · line 1072 · unverified · axioms unavailable

```lean
lemma count_incoming (k x : ℕ) :
    (∑ m ∈ chains 0 x, (incoming k x m : ℝ)) = ((edgeSources k x).card : ℝ)
```

- `source_error` · line 1077 · unverified · axioms unavailable

```lean
lemma source_error (k x : ℕ) :
    |((sources k x).card:ℝ) - (edgeSources k x).card| ≤ (exits (2*x)).card + 1
```

- `twice_top` · line 1102 · unverified · axioms unavailable

```lean
lemma twice_top : Tendsto (fun x : ℕ => 2*x) atTop atTop
```

- `total_arrival` · line 1108 · unverified · axioms unavailable

```lean
lemma total_arrival (k : ℕ) :
    Tendsto (fun x : ℕ => totalIncoming k x - 2 * arriving (mark k) aliSlope (2*x))
      atTop (nhds 0)
```

- `incoming_transfer` · line 1125 · unverified · axioms unavailable

```lean
theorem incoming_transfer {k : ℕ} (hf : RegularWeight (mark k)) :
    Tendsto (fun x => totalIncoming k x - 2 * inverseMean (mark k) aliSlope (2*x))
      atTop (nhds 0)
```

- `regular_mark_zero` · line 1138 · unverified · axioms unavailable

```lean
lemma regular_mark_zero : RegularWeight (mark 0)
```

- `expected_limit` · line 1150 · unverified · axioms unavailable

```lean
lemma expected_limit (k : ℕ) : ∃ d, Tendsto (expectedMass k) atTop (nhds d)
```

- `inverse_zero` · line 1181 · unverified · axioms unavailable

```lean
lemma inverse_zero (x : ℕ) : 2 * inverseMean (mark 0) aliSlope x = expectedMass 0 x
```

- `moment_one` · line 1195 · unverified · axioms unavailable

```lean
lemma moment_one (k x : ℕ) :
    momentError (chains 0) (incoming k) (rate k) 1 x =
      totalIncoming k x - expectedMass k x
```

- `first_moment` · line 1201 · unverified · axioms unavailable

```lean
theorem first_moment :
    Tendsto (momentError (chains 0) (incoming 0) (rate 0) 1) atTop (nhds 0)
```

- `not_summable_prime_recip_mod` · line 1213 · unverified · axioms unavailable

```lean
private lemma not_summable_prime_recip_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / (n : ℝ) else 0)
```

- `large_prime_set` · line 1307 · unverified · axioms unavailable

```lean
lemma large_prime_set (T : ℕ) (hT : 0 < T) (C : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ T ∣ p+1) ∧ C < ∑ p ∈ P, (1:ℝ)/p
```

- `dvmean` · line 1324 · unverified · axioms unavailable

```lean
lemma dvmean {p : ℕ} (hp : 0 < p) :
    Tendsto (meanAt (dvdInd p)) atTop (nhds (1/(p:ℝ)))
```

- `dvprod` · line 1334 · unverified · axioms unavailable

```lean
lemma dvprod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Tendsto (meanAt (fun i => dvdInd p i * dvdInd q i)) atTop
      (nhds (if p = q then 1 / (p:ℝ) else 1 / (p:ℝ) * (1/q)))
```

- `mean_sum` · line 1365 · unverified · axioms unavailable

```lean
lemma mean_sum {P : Finset ℕ} {f : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
    (h : ∀ p ∈ P, Tendsto (meanAt (f p)) atTop (nhds (d p))) :
    Tendsto (meanAt (fun i => ∑ p ∈ P, f p i)) atTop (nhds (∑ p ∈ P, d p))
```

- `mean_sq` · line 1376 · unverified · axioms unavailable

```lean
lemma mean_sq {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    Tendsto (meanAt (fun i => (numP P i)^2)) atTop (nhds (secondP P))
```

- `second_le` · line 1389 · unverified · axioms unavailable

```lean
lemma second_le (P : Finset ℕ) : secondP P ≤ massP P ^ 2 + massP P
```

- `mean_penalty` · line 1405 · unverified · axioms unavailable

```lean
lemma mean_penalty {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    Tendsto (meanAt (penalty P)) atTop
      (nhds (secondP P - 2*massP P * massP P + massP P^2 +
        2*massP P * ∑ p ∈ P, 1/(p:ℝ)^2))
```

- `prime_square_forced` · line 1429 · unverified · axioms unavailable

```lean
lemma prime_square_forced {p n T : ℕ} (hp : Nat.Prime p) (ht : T ∣ p+1)
    (hn : ¬ T ∣ sig n) (hd : p ∣ n) : p*p ∣ n
```

- `penalty_le` · line 1443 · unverified · axioms unavailable

```lean
lemma penalty_le {P : Finset ℕ} {T : ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ T ∣ p+1)
    (x : ℕ) : massP P ^ 2 * meanAt (badMod T) x ≤ meanAt (penalty P) x
```

- `mod_sparse` · line 1469 · unverified · axioms unavailable

```lean
theorem mod_sparse (T : ℕ) (hT : 0 < T) :
    Tendsto (meanAt (badMod T)) atTop (nhds 0)
```

- `converges_approx` · line 1494 · unverified · axioms unavailable

```lean
lemma converges_approx {g : ℕ → ℝ} (h : ∀ ε : ℝ, 0 < ε →
    ∃ z : ℕ → ℝ, Converges z ∧ ∀ᶠ x in atTop, |g x - z x| < ε) : Converges g
```

- `periodic_weight` · line 1511 · unverified · axioms unavailable

```lean
lemma periodic_weight {f w : ℕ → ℝ} (hf : RegularWeight f)
    {T : ℕ} (hT : 0 < T) (hp : Function.Periodic w T) :
    Converges (meanAt (fun i => f i * w i))
```

- `regular_mul` · line 1528 · unverified · axioms unavailable

```lean
lemma regular_mul {f w : ℕ → ℝ} (hf : RegularWeight f)
    {T : ℕ} (hT : 0 < T) (hp : Function.Periodic w T) :
    RegularWeight (fun i => f i * w i)
```

- `inv_mean_limit` · line 1539 · unverified · axioms unavailable

```lean
lemma inv_mean_limit {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hb : ApproxSlope b) :
    Converges (inverseMean f b)
```

- `regular_close` · line 1559 · unverified · axioms unavailable

```lean
lemma regular_close {f g h : ℕ → ℝ} (hf : RegularWeight f)
    (hh : Tendsto (meanAt h) atTop (nhds 0)) (he : ∀ i, |g i - f i| ≤ h i) :
    RegularWeight g
```

- `edge_regular` · line 1586 · unverified · axioms unavailable

```lean
lemma edge_regular {k T j : ℕ} (hreg : RegularWeight (mark k))
    (hT : 0 < T) (hj : j < T) : RegularWeight (edgeWeight k T j)
```

- `sum_by_mark` · line 1632 · unverified · axioms unavailable

```lean
lemma sum_by_mark (k x : ℕ) (g : ℕ → ℝ) (hg : g 0 = 0) :
    ∑ y ∈ chains k x, g y = ∑ i ∈ range x, mark k i * g (i+1)
```

- `edge_identity` · line 1649 · unverified · axioms unavailable

```lean
lemma edge_identity (k T j x : ℕ) :
    rowMean T j x (incoming k x ·) =
      2 * arriving (edgeWeight k T j) aliSlope (2*x)
```

- `edge_limit` · line 1680 · unverified · axioms unavailable

```lean
lemma edge_limit {k T j : ℕ} (hreg : RegularWeight (mark k)) (hT : 0 < T) (hj : j < T) :
    Converges (fun x => rowMean T j x (incoming k x ·))
```

- `row_identity` · line 1699 · unverified · axioms unavailable

```lean
lemma row_identity (k T j x : ℕ) :
    meanAt (fun i => if i%T = j then mark (k+1) i else 0) x =
      rowMean T j x (incoming k x ·) - rowMean T j x (excess k x ·)
```

- `regular_next` · line 1722 · unverified · axioms unavailable

```lean
lemma regular_next {k : ℕ} (h : RegularWeight (mark k)) (he : ExcessLimits k) :
    RegularWeight (mark (k+1))
```

- `regular_count` · line 1729 · unverified · axioms unavailable

```lean
lemma regular_count {k : ℕ} (h : RegularWeight (mark k)) :
    Converges (fun x => ((chains k x).card : ℝ) / x)
```

- `density_of_excess` · line 1758 · unverified · axioms unavailable

```lean
theorem density_of_excess (he : ∀ k < 4, ExcessLimits k) : H2
```

- `cost_mean` · line 1773 · unverified · axioms unavailable

```lean
lemma cost_mean {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ᶠ x in atTop, meanAt (cost D T δ) x < ε
```

- `good_cost` · line 1797 · unverified · axioms unavailable

```lean
lemma good_cost {D T i : ℕ} {δ : ℝ} (hδ : 0 < δ) (h : cost D T δ i < 1) :
    T * D.factorial ∣ sig (i+1) ∧ aliSlope i - smallSlope D i < δ
```

- `ali_product` · line 1807 · unverified · axioms unavailable

```lean
lemma ali_product {i : ℕ} (he : Even (i+1)) :
    ((i+1:ℕ):ℝ) * aliSlope i = 2 * s (i+1)
```

- `close_pair` · line 1813 · unverified · axioms unavailable

```lean
lemma close_pair {D T i j x : ℕ} {δ : ℝ} (hD : 2 ≤ D) (hδ : 0 < δ)
    (hi : cost D T δ i < 1) (hj : cost D T δ j < 1)
    (he : Even (i+1)) (he' : Even (j+1)) (hij : i < j) (hx : j < x)
    (heq : s (i+1) = s (j+1)) : Nat.ModEq T i j ∧ (j:ℝ) - i < δ * x
```

- `localize_collisions` · line 1842 · unverified · axioms unavailable

```lean
theorem localize_collisions {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) < ε*x ∧
      ∀ i j : ℕ, i < j → j < x → i ∉ E → j ∉ E → Even (i+1) → Even (j+1) →
      s (i+1) = s (j+1) → Nat.ModEq T i j ∧ (j:ℝ) - i < δ*x
```

- `repeats_local` · line 1877 · unverified · axioms unavailable

```lean
theorem repeats_local {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ A : Finset ℕ, (∀ i ∈ A, i < x ∧ Even (i+1)) →
      (((repeats A \ nearby A T x δ).card : ℕ) : ℝ) < ε*x
```

- `repeats_count` · line 1916 · unverified · axioms unavailable

```lean
lemma repeats_count (A : Finset ℕ) :
    (repeats A).card + (A.image value).card = A.card
```

- `OMA.solution` · line 1943 · unverified · axioms unavailable

```lean
theorem OMA.solution : OMA.R_oeis_a284156_R1.H2
```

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

### [`t.lean`](lean/unverified/t.lean)

**unverified — fails.**

First error

> Type mismatch: After simplification, term
>   periodic_weight hf (Nat.mul_pos hM hT) hv
>  has type
>   Converges (meanAt fun i => if i % M = j then f i * w i else 0)
> but is expected to have type
>   ∃ c, Tendsto (meanAt fun i => if i % M = j then f i * w i else 0) atTop (nhds c)

- `constant_cutoff` · line 17 · unverified · axioms unavailable

```lean
lemma constant_cutoff {f : ℕ → ℝ} {c d : ℝ} (hc : 1 ≤ c)
    (hf : Tendsto (meanAt f) atTop (nhds d)) :
    Tendsto (arriving f (fun _ => c)) atTop (nhds (d/c))
```

- `periodic_transfer` · line 49 · unverified · axioms unavailable

```lean
lemma periodic_transfer {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hb : ∀ i, 1 ≤ b i) {T : ℕ} (hT : 0 < T) (hp : Function.Periodic b T) :
    Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0)
```

- `inv_cost` · line 83 · unverified · axioms unavailable

```lean
lemma inv_cost {a b t : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (ht : t ≤ 1) :
    t/a - t/b ≤ b-a
```

- `deviation_upper` · line 93 · unverified · axioms unavailable

```lean
lemma deviation_upper {a b t v : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) :
    deviation t b v x ≤ deviation t a v x + (b-a)
```

- `deviation_lower` · line 101 · unverified · axioms unavailable

```lean
lemma deviation_lower {a b t v δ : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) (hδ : 0 < δ) :
    deviation t (a+δ) v x - δ - (b-a)/δ ≤ deviation t b v x
```

- `arrival_bounds` · line 114 · unverified · axioms unavailable

```lean
lemma arrival_bounds {a b f : ℕ → ℝ} (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, a i ≤ b i)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) {δ : ℝ} (hδ : 0 < δ) {x : ℕ} (hx : 0 < x) :
    arriving f (fun i => a i + δ) x - inverseMean f (fun i => a i + δ) x - δ -
      meanAt (fun i => b i - a i) x / δ ≤ arriving f b x - inverseMean f b x ∧
    arriving f b x - inverseMean f b x ≤
      arriving f a x - inverseMean f a x + meanAt (fun i => b i - a i) x
```

- `weight_transfer` · line 142 · unverified · axioms unavailable

```lean
theorem weight_transfer {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hb : ApproxSlope b) :
    Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0)
```

- `converges_approx` · line 165 · unverified · axioms unavailable

```lean
lemma converges_approx {g : ℕ → ℝ} (h : ∀ ε : ℝ, 0 < ε →
    ∃ z : ℕ → ℝ, Converges z ∧ ∀ᶠ x in atTop, |g x - z x| < ε) : Converges g
```

- `periodic_weight` · line 182 · unverified · axioms unavailable

```lean
lemma periodic_weight {f w : ℕ → ℝ} (hf : RegularWeight f)
    {T : ℕ} (hT : 0 < T) (hp : Function.Periodic w T) :
    Converges (meanAt (fun i => f i * w i))
```

- `regular_mul` · line 199 · unverified · axioms unavailable

```lean
lemma regular_mul {f w : ℕ → ℝ} (hf : RegularWeight f)
    {T : ℕ} (hT : 0 < T) (hp : Function.Periodic w T) :
    RegularWeight (fun i => f i * w i)
```

- `inv_mean_limit` · line 210 · unverified · axioms unavailable

```lean
lemma inv_mean_limit {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hb : ApproxSlope b) :
    Converges (inverseMean f b)
```

### [`test.lean`](lean/unverified/test.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.div_mem_divisors`

No named theorems or lemmas found.

### [`transfer.lean`](lean/unverified/transfer.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LT ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `constant_cutoff` · line 10 · unverified · axioms unavailable

```lean
lemma constant_cutoff {f : ℕ → ℝ} {c d : ℝ} (hc : 1 ≤ c)
    (hf : Tendsto (meanAt f) atTop (nhds d)) :
    Tendsto (arriving f (fun _ => c)) atTop (nhds (d/c))
```

- `periodic_transfer` · line 42 · unverified · axioms unavailable

```lean
lemma periodic_transfer {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hb : ∀ i, 1 ≤ b i) {T : ℕ} (hT : 0 < T) (hp : Function.Periodic b T) :
    Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0)
```

- `inv_cost` · line 76 · unverified · axioms unavailable

```lean
lemma inv_cost {a b t : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (ht : t ≤ 1) :
    t/a - t/b ≤ b-a
```

- `deviation_upper` · line 86 · unverified · axioms unavailable

```lean
lemma deviation_upper {a b t v : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) :
    deviation t b v x ≤ deviation t a v x + (b-a)
```

- `deviation_lower` · line 94 · unverified · axioms unavailable

```lean
lemma deviation_lower {a b t v δ : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) (hδ : 0 < δ) :
    deviation t (a+δ) v x - δ - (b-a)/δ ≤ deviation t b v x
```

- `arrival_bounds` · line 107 · unverified · axioms unavailable

```lean
lemma arrival_bounds {a b f : ℕ → ℝ} (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, a i ≤ b i)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) {δ : ℝ} (hδ : 0 < δ) {x : ℕ} (hx : 0 < x) :
    arriving f (fun i => a i + δ) x - inverseMean f (fun i => a i + δ) x - δ -
      meanAt (fun i => b i - a i) x / δ ≤ arriving f b x - inverseMean f b x ∧
    arriving f b x - inverseMean f b x ≤
      arriving f a x - inverseMean f a x + meanAt (fun i => b i - a i) x
```

- `weight_transfer` · line 135 · unverified · axioms unavailable

```lean
theorem weight_transfer {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hb : ApproxSlope b) :
    Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0)
```

### [`var.lean`](lean/unverified/var.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   Dvd ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `dvmean` · line 3 · unverified · axioms unavailable

```lean
lemma dvmean {p : ℕ} (hp : 0 < p) :
    Tendsto (meanAt (dvdInd p)) atTop (nhds (1/(p:ℝ)))
```

- `dvprod` · line 13 · unverified · axioms unavailable

```lean
lemma dvprod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Tendsto (meanAt (fun i => dvdInd p i * dvdInd q i)) atTop
      (nhds (if p = q then 1 / (p:ℝ) else 1 / (p:ℝ) * (1/q)))
```

- `mean_sum` · line 44 · unverified · axioms unavailable

```lean
lemma mean_sum {P : Finset ℕ} {f : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
    (h : ∀ p ∈ P, Tendsto (meanAt (f p)) atTop (nhds (d p))) :
    Tendsto (meanAt (fun i => ∑ p ∈ P, f p i)) atTop (nhds (∑ p ∈ P, d p))
```

- `mean_sq` · line 55 · unverified · axioms unavailable

```lean
lemma mean_sq {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    Tendsto (meanAt (fun i => (numP P i)^2)) atTop (nhds (secondP P))
```

- `second_le` · line 68 · unverified · axioms unavailable

```lean
lemma second_le (P : Finset ℕ) : secondP P ≤ massP P ^ 2 + massP P
```

- `mean_penalty` · line 84 · unverified · axioms unavailable

```lean
lemma mean_penalty {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    Tendsto (meanAt (penalty P)) atTop
      (nhds (secondP P - 2*massP P * massP P + massP P^2 +
        2*massP P * ∑ p ∈ P, 1/(p:ℝ)^2))
```

- `prime_square_forced` · line 108 · unverified · axioms unavailable

```lean
lemma prime_square_forced {p n T : ℕ} (hp : Nat.Prime p) (ht : T ∣ p+1)
    (hn : ¬ T ∣ sig n) (hd : p ∣ n) : p*p ∣ n
```

- `penalty_le` · line 122 · unverified · axioms unavailable

```lean
lemma penalty_le {P : Finset ℕ} {T : ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ T ∣ p+1)
    (x : ℕ) : massP P ^ 2 * meanAt (badMod T) x ≤ meanAt (penalty P) x
```

- `mod_sparse` · line 148 · unverified · axioms unavailable

```lean
theorem mod_sparse (T : ℕ) (hT : 0 < T) :
    Tendsto (meanAt (badMod T)) atTop (nhds 0)
```

### [`whole.lean`](lean/whole.lean)

**verified.**

- `EvenAliquot.divisor_le_sum` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.divisor_le_sum {d n : ℕ} (h : d ∈ n.properDivisors) : d ≤ OMA.S_oeis_a284156.s n
```

- `EvenAliquot.even_bound` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.even_bound {n : ℕ} (h : Even n) : n ≤ 2 * OMA.S_oeis_a284156.s n
```

- `EvenAliquot.odd_to_even` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.odd_to_even {n : ℕ} (ho : Odd n) (he : Even (OMA.S_oeis_a284156.s n)) : ∃ t, n = t * t
```

- `EvenAliquot.root_cases` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.root_cases {t x L : ℕ} (hL : 0 < L) (h : OMA.S_oeis_a284156.s (t * t) ≤ x) :
  t ≤ L ^ 2 ∨ t ≤ x / L ∨ t ≤ x ∧ Nat.Prime t
```

- `EvenAliquot.oddHits_finite` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.oddHits_finite (x : ℕ) : (EvenAliquot.oddHits x).Finite
```

- `EvenAliquot.oddHits_le` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.oddHits_le (x L : ℕ) (hL : 0 < L) :
  (EvenAliquot.oddHits x).ncard ≤ L ^ 2 + 1 + (x / L + 1) + x.primeCounting
```

- `EvenAliquot.primes_sparse` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.primes_sparse : Filter.Tendsto (fun x => ↑x.primeCounting / ↑x) Filter.atTop (nhds 0)
```

- `EvenAliquot.oddHits_sparse` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.oddHits_sparse : Filter.Tendsto (fun x => ↑(EvenAliquot.oddHits x).ncard / ↑x) Filter.atTop (nhds 0)
```

- `EvenAliquot.hits_finite` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.hits_finite (k x : ℕ) : (EvenAliquot.hits k x).Finite
```

- `EvenAliquot.mem_chains_zero` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mem_chains_zero {x m : ℕ} : m ∈ EvenAliquot.chains 0 x ↔ m ≤ x ∧ Even m
```

- `EvenAliquot.mem_chains_succ` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mem_chains_succ {k x m : ℕ} :
  m ∈ EvenAliquot.chains (k + 1) x ↔ m ≤ x ∧ Even m ∧ ∃ y ∈ EvenAliquot.chains k (2 * x), OMA.S_oeis_a284156.s y = m
```

- `EvenAliquot.chains_sub` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_sub (k x : ℕ) : ↑(EvenAliquot.chains k x) ⊆ EvenAliquot.hits k x
```

- `EvenAliquot.chains_nested` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_nested (k x : ℕ) : EvenAliquot.chains (k + 1) x ⊆ EvenAliquot.chains k x
```

- `EvenAliquot.bad_step` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.bad_step (k x : ℕ) :
  (EvenAliquot.bad (k + 1) x).ncard ≤ (EvenAliquot.bad k (2 * x)).ncard + (EvenAliquot.oddHits x).ncard
```

- `EvenAliquot.bad_sparse` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.bad_sparse (k : ℕ) : Filter.Tendsto (fun x => ↑(EvenAliquot.bad k x).ncard / ↑x) Filter.atTop (nhds 0)
```

- `EvenAliquot.hits_nested` · line 249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.hits_nested (k x : ℕ) : EvenAliquot.hits (k + 1) x ⊆ EvenAliquot.hits k x
```

- `EvenAliquot.layer_sub` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.layer_sub (x : ℕ) :
  {m | m ≤ x ∧ Even m ∧ OMA.S_oeis_a284156.IsUntouchable4 m} = EvenAliquot.hits 3 x \ EvenAliquot.hits 4 x
```

- `EvenAliquot.layer_identity` · line 264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.layer_identity (x : ℕ) :
  ↑{m | m ≤ x ∧ Even m ∧ OMA.S_oeis_a284156.IsUntouchable4 m}.ncard / ↑x =
    ↑(EvenAliquot.layer x).card / ↑x + (↑(EvenAliquot.bad 3 x).ncard / ↑x - ↑(EvenAliquot.bad 4 x).ncard / ↑x)
```

- `EvenAliquot.density_iff_finite` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_iff_finite :
  OMA.R_oeis_a284156_R1.H2 ↔ ∃ d, Filter.Tendsto (fun x => ↑(EvenAliquot.layer x).card / ↑x) Filter.atTop (nhds d)
```

- `EvenAliquot.periodic_mean` · line 291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.periodic_mean (f : ℕ → ℝ) {T : ℕ} (hT : 0 < T) (hp : ∀ (i : ℕ), f (i + T) = f i) :
  Filter.Tendsto (EvenAliquot.meanAt f) Filter.atTop (nhds (EvenAliquot.meanAt f T))
```

- `EvenAliquot.truncRatio_period` · line 325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_period (D n : ℕ) : EvenAliquot.truncRatio D (n + D.factorial) = EvenAliquot.truncRatio D n
```

- `EvenAliquot.truncRatio_mono` · line 337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_mono (n : ℕ) {D E : ℕ} (h : D ≤ E) : EvenAliquot.truncRatio D n ≤ EvenAliquot.truncRatio E n
```

- `EvenAliquot.truncRatio_lower` · line 346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_lower {D n : ℕ} (hD : 2 ≤ D) (h : Even n) : 1 / 2 ≤ EvenAliquot.truncRatio D n
```

- `EvenAliquot.weight_bound` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.weight_bound (x d : ℕ) : ∑ i ∈ Finset.range x, EvenAliquot.weight (i + 1) d ≤ ↑x * (1 / ↑d ^ 2)
```

- `EvenAliquot.obs_mean` · line 363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.obs_mean (F : ℝ → ℝ) {D : ℕ} (hD : 2 ≤ D) :
  ∃ c, Filter.Tendsto (EvenAliquot.meanAt (EvenAliquot.obs F D)) Filter.atTop (nhds c)
```

- `EvenAliquot.obs_bound` · line 374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.obs_bound {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : EvenAliquot.Lip F K) {D E : ℕ} (hD : 2 ≤ D) (hDE : D ≤ E)
  (i : ℕ) :
  |EvenAliquot.obs F E i - EvenAliquot.obs F D i| ≤ K * ∑ d ∈ Finset.Ico (D + 1) (E + 1), EvenAliquot.weight (i + 1) d
```

- `EvenAliquot.mean_error` · line 389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_error {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : EvenAliquot.Lip F K) {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
  |EvenAliquot.meanAt (EvenAliquot.obs F x) x - EvenAliquot.meanAt (EvenAliquot.obs F D) x| ≤
    K * ∑ d ∈ Finset.Ico (D + 1) (x + 1), 1 / ↑d ^ 2
```

- `EvenAliquot.mean_converges` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_converges {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : EvenAliquot.Lip F K) :
  ∃ c, Filter.Tendsto (fun x => EvenAliquot.meanAt (EvenAliquot.obs F x) x) Filter.atTop (nhds c)
```

- `EvenAliquot.exp_neg_lip` · line 437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exp_neg_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ |x - y|
```

- `EvenAliquot.survive_range` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.survive_range (k : ℕ) {a : ℝ} (ha : 1 / 2 ≤ a) : 0 ≤ EvenAliquot.survive k a ∧ EvenAliquot.survive k a ≤ 1
```

- `EvenAliquot.inv_lip` · line 464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inv_lip {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) : |1 / a - 1 / b| ≤ 4 * |a - b|
```

- `EvenAliquot.survive_lip` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.survive_lip (k : ℕ) : ∃ K, 0 ≤ K ∧ EvenAliquot.Lip (EvenAliquot.survive k) K
```

- `EvenAliquot.truncRatio_full` · line 502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.truncRatio_full {x n : ℕ} (hn : 0 < n) (hx : n ≤ x) :
  EvenAliquot.truncRatio x n = ↑(OMA.S_oeis_a284156.s n) / ↑n
```

- `EvenAliquot.prediction_limit` · line 527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.prediction_limit (k : ℕ) : ∃ d, Filter.Tendsto (EvenAliquot.prediction k) Filter.atTop (nhds d)
```

- `EvenAliquot.density_iff_discrepancy` · line 542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_iff_discrepancy :
  OMA.R_oeis_a284156_R1.H2 ↔ ∃ d, Filter.Tendsto EvenAliquot.discrepancy Filter.atTop (nhds d)
```

- `EvenAliquot.density_of_prediction` · line 553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_of_prediction (h : Filter.Tendsto EvenAliquot.discrepancy Filter.atTop (nhds 0)) :
  OMA.R_oeis_a284156_R1.H2
```

- `EvenAliquot.binomial_tail` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.binomial_tail (r q : ℕ) (hq : 0 < q) :
  |(if r = 0 then 1 else 0) - ∑ j ∈ Finset.range q, (-1) ^ j * ↑(r.choose j)| ≤ ↑(r.choose q)
```

- `EvenAliquot.rem_small` · line 578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.rem_small : Filter.Tendsto EvenAliquot.remTerm Filter.atTop (nhds 0)
```

- `EvenAliquot.exponential_tail` · line 581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exponential_tail (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |Real.exp (-u) - ∑ j ∈ Finset.range q, (-1) ^ j * (u ^ j / ↑j.factorial)| ≤ EvenAliquot.remTerm q * 2
```

- `EvenAliquot.vacancy_bound` · line 601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_bound (r : ℕ) (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |(if r = 0 then 1 else 0) - Real.exp (-u) - ∑ j ∈ Finset.range q, (-1) ^ j * EvenAliquot.defect r u j| ≤
    EvenAliquot.defect r u q + 3 * EvenAliquot.remTerm q
```

- `EvenAliquot.sieve_bound` · line 621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sieve_bound {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ} {x : ℕ} (hx : 0 < x) (hA : (A x).card ≤ x + 1)
  (hu : ∀ m ∈ A x, |u m| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
  |EvenAliquot.vacancyError A r u x - ∑ j ∈ Finset.range q, (-1) ^ j * EvenAliquot.momentError A r u j x| ≤
    EvenAliquot.momentError A r u q x + 6 * EvenAliquot.remTerm q
```

- `EvenAliquot.sieve_limit` · line 640 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sieve_limit {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ} (hA : ∀ (x : ℕ), (A x).card ≤ x + 1)
  (hu : ∀ (x m : ℕ), m ∈ A x → |u m| ≤ 2)
  (h : ∀ (j : ℕ), Filter.Tendsto (EvenAliquot.momentError A r u j) Filter.atTop (nhds 0)) :
  Filter.Tendsto (EvenAliquot.vacancyError A r u) Filter.atTop (nhds 0)
```

- `EvenAliquot.rate_bound` · line 664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.rate_bound (k x m : ℕ) (hm : m ∈ EvenAliquot.chains 0 x) : |EvenAliquot.rate k m| ≤ 2
```

- `EvenAliquot.chains_by_count` · line 679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_by_count (k x : ℕ) :
  EvenAliquot.chains (k + 1) x = {m ∈ EvenAliquot.chains 0 x | 0 < EvenAliquot.incoming k x m}
```

- `EvenAliquot.pred_sum` · line 685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.pred_sum (k x : ℕ) :
  EvenAliquot.prediction (k + 1) x = (∑ m ∈ EvenAliquot.chains 0 x, (1 - Real.exp (-EvenAliquot.rate k m))) / ↑x
```

- `EvenAliquot.vacancy_eq` · line 691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_eq (k x : ℕ) :
  EvenAliquot.vacancyError (EvenAliquot.chains 0) (EvenAliquot.incoming k) (EvenAliquot.rate k) x =
    EvenAliquot.prediction (k + 1) x - ↑(EvenAliquot.chains (k + 1) x).card / ↑x
```

- `EvenAliquot.vacancy_sparse` · line 709 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.vacancy_sparse {k : ℕ} (h : EvenAliquot.CollisionEstimate k) :
  Filter.Tendsto (EvenAliquot.vacancyError (EvenAliquot.chains 0) (EvenAliquot.incoming k) (EvenAliquot.rate k))
    Filter.atTop (nhds 0)
```

- `EvenAliquot.layer_count` · line 739 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.layer_count (x : ℕ) :
  ↑(EvenAliquot.layer x).card = ↑(EvenAliquot.chains 3 x).card - ↑(EvenAliquot.chains 4 x).card
```

- `EvenAliquot.difference_formula` · line 744 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.difference_formula (a b c d x : ℝ) : a - b / x - (c - d / x) = (d - b) / x - (c - a)
```

- `EvenAliquot.density_of_collisions` · line 747 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_of_collisions (h2 : EvenAliquot.CollisionEstimate 2) (h3 : EvenAliquot.CollisionEstimate 3) :
  OMA.R_oeis_a284156_R1.H2
```

- `EvenAliquot.constant_cutoff` · line 767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.constant_cutoff {f : ℕ → ℝ} {c d : ℝ} (hc : 1 ≤ c)
  (hf : Filter.Tendsto (EvenAliquot.meanAt f) Filter.atTop (nhds d)) :
  Filter.Tendsto (EvenAliquot.arriving f fun x => c) Filter.atTop (nhds (d / c))
```

- `EvenAliquot.periodic_transfer` · line 799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.periodic_transfer {f b : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) (hb : ∀ (i : ℕ), 1 ≤ b i) {T : ℕ}
  (hT : 0 < T) (hp : Function.Periodic b T) :
  Filter.Tendsto (fun x => EvenAliquot.arriving f b x - EvenAliquot.inverseMean f b x) Filter.atTop (nhds 0)
```

- `EvenAliquot.inv_cost` · line 833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inv_cost {a b t : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (ht : t ≤ 1) : t / a - t / b ≤ b - a
```

- `EvenAliquot.deviation_upper` · line 843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.deviation_upper {a b t v : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) :
  EvenAliquot.deviation t b v x ≤ EvenAliquot.deviation t a v x + (b - a)
```

- `EvenAliquot.deviation_lower` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.deviation_lower {a b t v δ : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v)
  (hδ : 0 < δ) : EvenAliquot.deviation t (a + δ) v x - δ - (b - a) / δ ≤ EvenAliquot.deviation t b v x
```

- `EvenAliquot.arrival_bounds` · line 864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.arrival_bounds {a b f : ℕ → ℝ} (ha : ∀ (i : ℕ), 1 ≤ a i) (hb : ∀ (i : ℕ), a i ≤ b i)
  (hf : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1) {δ : ℝ} (hδ : 0 < δ) {x : ℕ} (hx : 0 < x) :
  EvenAliquot.arriving f (fun i => a i + δ) x - EvenAliquot.inverseMean f (fun i => a i + δ) x - δ -
        EvenAliquot.meanAt (fun i => b i - a i) x / δ ≤
      EvenAliquot.arriving f b x - EvenAliquot.inverseMean f b x ∧
    EvenAliquot.arriving f b x - EvenAliquot.inverseMean f b x ≤
      EvenAliquot.arriving f a x - EvenAliquot.inverseMean f a x + EvenAliquot.meanAt (fun i => b i - a i) x
```

- `EvenAliquot.weight_transfer` · line 892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.weight_transfer {f b : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) (hf' : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1)
  (hb : EvenAliquot.ApproxSlope b) :
  Filter.Tendsto (fun x => EvenAliquot.arriving f b x - EvenAliquot.inverseMean f b x) Filter.atTop (nhds 0)
```

- `EvenAliquot.slope_period` · line 919 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.slope_period {D : ℕ} (hD : 2 ≤ D) : Function.Periodic (EvenAliquot.smallSlope D) D.factorial
```

- `EvenAliquot.slope_le` · line 926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.slope_le (D i : ℕ) : EvenAliquot.smallSlope D i ≤ EvenAliquot.aliSlope i
```

- `EvenAliquot.slope_error` · line 934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.slope_error {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
  EvenAliquot.meanAt (fun i => EvenAliquot.aliSlope i - EvenAliquot.smallSlope D i) x ≤
    2 * ∑ d ∈ Finset.Ico (D + 1) (x + 1), 1 / ↑d ^ 2
```

- `EvenAliquot.ali_approx` · line 951 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.ali_approx : EvenAliquot.ApproxSlope EvenAliquot.aliSlope
```

- `EvenAliquot.aliquot_transfer` · line 972 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.aliquot_transfer {f : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) (hf' : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1) :
  Filter.Tendsto
    (fun x => EvenAliquot.arriving f EvenAliquot.aliSlope x - EvenAliquot.inverseMean f EvenAliquot.aliSlope x)
    Filter.atTop (nhds 0)
```

- `EvenAliquot.even_to_odd` · line 979 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.even_to_odd {n : ℕ} (he : Even n) (ho : Odd (OMA.S_oeis_a284156.s n)) : ∃ t, n = t * t ∨ n = 2 * (t * t)
```

- `EvenAliquot.exits_le` · line 1004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exits_le (x : ℕ) : (EvenAliquot.exits x).card ≤ 2 * (x.sqrt + 1)
```

- `EvenAliquot.exits_zero` · line 1021 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.exits_zero : Filter.Tendsto (fun x => ↑(EvenAliquot.exits x).card / ↑x) Filter.atTop (nhds 0)
```

- `EvenAliquot.chains_cutoff` · line 1037 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.chains_cutoff (k x z m : ℕ) (hx : m ≤ x) (hz : m ≤ z) :
  m ∈ EvenAliquot.chains k x ↔ m ∈ EvenAliquot.chains k z
```

- `EvenAliquot.arrival_sources` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.arrival_sources (k x : ℕ) :
  2 * EvenAliquot.arriving (EvenAliquot.mark k) EvenAliquot.aliSlope (2 * x) = ↑(EvenAliquot.sources k x).card / ↑x
```

- `EvenAliquot.count_incoming` · line 1099 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.count_incoming (k x : ℕ) :
  ∑ m ∈ EvenAliquot.chains 0 x, ↑(EvenAliquot.incoming k x m) = ↑(EvenAliquot.edgeSources k x).card
```

- `EvenAliquot.source_error` · line 1104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.source_error (k x : ℕ) :
  |↑(EvenAliquot.sources k x).card - ↑(EvenAliquot.edgeSources k x).card| ≤ ↑(EvenAliquot.exits (2 * x)).card + 1
```

- `EvenAliquot.twice_top` · line 1129 · verified · axioms `Quot.sound`, `propext`

```lean
EvenAliquot.twice_top : Filter.Tendsto (fun x => 2 * x) Filter.atTop Filter.atTop
```

- `EvenAliquot.total_arrival` · line 1135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.total_arrival (k : ℕ) :
  Filter.Tendsto
    (fun x =>
      EvenAliquot.totalIncoming k x - 2 * EvenAliquot.arriving (EvenAliquot.mark k) EvenAliquot.aliSlope (2 * x))
    Filter.atTop (nhds 0)
```

- `EvenAliquot.incoming_transfer` · line 1152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.incoming_transfer {k : ℕ} (hf : EvenAliquot.RegularWeight (EvenAliquot.mark k)) :
  Filter.Tendsto
    (fun x =>
      EvenAliquot.totalIncoming k x - 2 * EvenAliquot.inverseMean (EvenAliquot.mark k) EvenAliquot.aliSlope (2 * x))
    Filter.atTop (nhds 0)
```

- `EvenAliquot.regular_mark_zero` · line 1165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_mark_zero : EvenAliquot.RegularWeight (EvenAliquot.mark 0)
```

- `EvenAliquot.expected_limit` · line 1177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.expected_limit (k : ℕ) : ∃ d, Filter.Tendsto (EvenAliquot.expectedMass k) Filter.atTop (nhds d)
```

- `EvenAliquot.inverse_zero` · line 1208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inverse_zero (x : ℕ) :
  2 * EvenAliquot.inverseMean (EvenAliquot.mark 0) EvenAliquot.aliSlope x = EvenAliquot.expectedMass 0 x
```

- `EvenAliquot.moment_one` · line 1222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.moment_one (k x : ℕ) :
  EvenAliquot.momentError (EvenAliquot.chains 0) (EvenAliquot.incoming k) (EvenAliquot.rate k) 1 x =
    EvenAliquot.totalIncoming k x - EvenAliquot.expectedMass k x
```

- `EvenAliquot.first_moment` · line 1228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.first_moment :
  Filter.Tendsto (EvenAliquot.momentError (EvenAliquot.chains 0) (EvenAliquot.incoming 0) (EvenAliquot.rate 0) 1)
    Filter.atTop (nhds 0)
```

- `EvenAliquot.not_summable_prime_recip_mod` · line 1240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.not_summable_prime_recip_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
  ¬Summable fun n => if Nat.Prime n ∧ ↑n = a then 1 / ↑n else 0
```

- `EvenAliquot.large_prime_set` · line 1334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.large_prime_set (T : ℕ) (hT : 0 < T) (C : ℝ) : ∃ P, (∀ p ∈ P, Nat.Prime p ∧ T ∣ p + 1) ∧ C < ∑ p ∈ P, 1 / ↑p
```

- `EvenAliquot.dvmean` · line 1351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.dvmean {p : ℕ} (hp : 0 < p) :
  Filter.Tendsto (EvenAliquot.meanAt (EvenAliquot.dvdInd p)) Filter.atTop (nhds (1 / ↑p))
```

- `EvenAliquot.dvprod` · line 1361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.dvprod {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
  Filter.Tendsto (EvenAliquot.meanAt fun i => EvenAliquot.dvdInd p i * EvenAliquot.dvdInd q i) Filter.atTop
    (nhds (if p = q then 1 / ↑p else 1 / ↑p * (1 / ↑q)))
```

- `EvenAliquot.mean_sum` · line 1392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_sum {P : Finset ℕ} {f : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
  (h : ∀ p ∈ P, Filter.Tendsto (EvenAliquot.meanAt (f p)) Filter.atTop (nhds (d p))) :
  Filter.Tendsto (EvenAliquot.meanAt fun i => ∑ p ∈ P, f p i) Filter.atTop (nhds (∑ p ∈ P, d p))
```

- `EvenAliquot.mean_sq` · line 1403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_sq {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
  Filter.Tendsto (EvenAliquot.meanAt fun i => EvenAliquot.numP P i ^ 2) Filter.atTop (nhds (EvenAliquot.secondP P))
```

- `EvenAliquot.second_le` · line 1416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.second_le (P : Finset ℕ) : EvenAliquot.secondP P ≤ EvenAliquot.massP P ^ 2 + EvenAliquot.massP P
```

- `EvenAliquot.mean_penalty` · line 1432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mean_penalty {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
  Filter.Tendsto (EvenAliquot.meanAt (EvenAliquot.penalty P)) Filter.atTop
    (nhds
      (EvenAliquot.secondP P - 2 * EvenAliquot.massP P * EvenAliquot.massP P + EvenAliquot.massP P ^ 2 +
        2 * EvenAliquot.massP P * ∑ p ∈ P, 1 / ↑p ^ 2))
```

- `EvenAliquot.prime_square_forced` · line 1456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.prime_square_forced {p n T : ℕ} (hp : Nat.Prime p) (ht : T ∣ p + 1) (hn : ¬T ∣ EvenAliquot.sig n)
  (hd : p ∣ n) : p * p ∣ n
```

- `EvenAliquot.penalty_le` · line 1470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.penalty_le {P : Finset ℕ} {T : ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ T ∣ p + 1) (x : ℕ) :
  EvenAliquot.massP P ^ 2 * EvenAliquot.meanAt (EvenAliquot.badMod T) x ≤ EvenAliquot.meanAt (EvenAliquot.penalty P) x
```

- `EvenAliquot.mod_sparse` · line 1496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.mod_sparse (T : ℕ) (hT : 0 < T) :
  Filter.Tendsto (EvenAliquot.meanAt (EvenAliquot.badMod T)) Filter.atTop (nhds 0)
```

- `EvenAliquot.converges_approx` · line 1521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.converges_approx {g : ℕ → ℝ}
  (h : ∀ (ε : ℝ), 0 < ε → ∃ z, EvenAliquot.Converges z ∧ ∀ᶠ (x : ℕ) in Filter.atTop, |g x - z x| < ε) :
  EvenAliquot.Converges g
```

- `EvenAliquot.periodic_weight` · line 1538 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.periodic_weight {f w : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) {T : ℕ} (hT : 0 < T)
  (hp : Function.Periodic w T) : EvenAliquot.Converges (EvenAliquot.meanAt fun i => f i * w i)
```

- `EvenAliquot.regular_mul` · line 1555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_mul {f w : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) {T : ℕ} (hT : 0 < T)
  (hp : Function.Periodic w T) : EvenAliquot.RegularWeight fun i => f i * w i
```

- `EvenAliquot.inv_mean_limit` · line 1566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.inv_mean_limit {f b : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f) (hf' : ∀ (i : ℕ), 0 ≤ f i ∧ f i ≤ 1)
  (hb : EvenAliquot.ApproxSlope b) : EvenAliquot.Converges (EvenAliquot.inverseMean f b)
```

- `EvenAliquot.regular_close` · line 1586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_close {f g h : ℕ → ℝ} (hf : EvenAliquot.RegularWeight f)
  (hh : Filter.Tendsto (EvenAliquot.meanAt h) Filter.atTop (nhds 0)) (he : ∀ (i : ℕ), |g i - f i| ≤ h i) :
  EvenAliquot.RegularWeight g
```

- `EvenAliquot.edge_regular` · line 1613 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.edge_regular {k T j : ℕ} (hreg : EvenAliquot.RegularWeight (EvenAliquot.mark k)) (hT : 0 < T) (hj : j < T) :
  EvenAliquot.RegularWeight (EvenAliquot.edgeWeight k T j)
```

- `EvenAliquot.sum_by_mark` · line 1659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.sum_by_mark (k x : ℕ) (g : ℕ → ℝ) (hg : g 0 = 0) :
  ∑ y ∈ EvenAliquot.chains k x, g y = ∑ i ∈ Finset.range x, EvenAliquot.mark k i * g (i + 1)
```

- `EvenAliquot.edge_identity` · line 1676 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.edge_identity (k T j x : ℕ) :
  (EvenAliquot.rowMean T j x fun x_1 => ↑(EvenAliquot.incoming k x x_1)) =
    2 * EvenAliquot.arriving (EvenAliquot.edgeWeight k T j) EvenAliquot.aliSlope (2 * x)
```

- `EvenAliquot.edge_limit` · line 1707 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.edge_limit {k T j : ℕ} (hreg : EvenAliquot.RegularWeight (EvenAliquot.mark k)) (hT : 0 < T) (hj : j < T) :
  EvenAliquot.Converges fun x => EvenAliquot.rowMean T j x fun x_1 => ↑(EvenAliquot.incoming k x x_1)
```

- `EvenAliquot.row_identity` · line 1726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.row_identity (k T j x : ℕ) :
  EvenAliquot.meanAt (fun i => if i % T = j then EvenAliquot.mark (k + 1) i else 0) x =
    (EvenAliquot.rowMean T j x fun x_1 => ↑(EvenAliquot.incoming k x x_1)) -
      EvenAliquot.rowMean T j x fun x_1 => ↑(EvenAliquot.excess k x x_1)
```

- `EvenAliquot.regular_next` · line 1749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_next {k : ℕ} (h : EvenAliquot.RegularWeight (EvenAliquot.mark k))
  (he : EvenAliquot.ExcessLimits k) : EvenAliquot.RegularWeight (EvenAliquot.mark (k + 1))
```

- `EvenAliquot.regular_count` · line 1756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.regular_count {k : ℕ} (h : EvenAliquot.RegularWeight (EvenAliquot.mark k)) :
  EvenAliquot.Converges fun x => ↑(EvenAliquot.chains k x).card / ↑x
```

- `EvenAliquot.density_of_excess` · line 1785 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.density_of_excess (he : ∀ k < 4, EvenAliquot.ExcessLimits k) : OMA.R_oeis_a284156_R1.H2
```

- `EvenAliquot.cost_mean` · line 1800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.cost_mean {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
  ∃ D, 2 ≤ D ∧ ∀ᶠ (x : ℕ) in Filter.atTop, EvenAliquot.meanAt (EvenAliquot.cost D T δ) x < ε
```

- `EvenAliquot.good_cost` · line 1824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.good_cost {D T i : ℕ} {δ : ℝ} (hδ : 0 < δ) (h : EvenAliquot.cost D T δ i < 1) :
  T * D.factorial ∣ EvenAliquot.sig (i + 1) ∧ EvenAliquot.aliSlope i - EvenAliquot.smallSlope D i < δ
```

- `EvenAliquot.ali_product` · line 1834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.ali_product {i : ℕ} (he : Even (i + 1)) :
  ↑(i + 1) * EvenAliquot.aliSlope i = 2 * ↑(OMA.S_oeis_a284156.s (i + 1))
```

- `EvenAliquot.close_pair` · line 1840 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.close_pair {D T i j x : ℕ} {δ : ℝ} (hD : 2 ≤ D) (hδ : 0 < δ) (hi : EvenAliquot.cost D T δ i < 1)
  (hj : EvenAliquot.cost D T δ j < 1) (he : Even (i + 1)) (he' : Even (j + 1)) (hij : i < j) (hx : j < x)
  (heq : OMA.S_oeis_a284156.s (i + 1) = OMA.S_oeis_a284156.s (j + 1)) : i ≡ j [MOD T] ∧ ↑j - ↑i < δ * ↑x
```

- `EvenAliquot.localize_collisions` · line 1869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.localize_collisions {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
  ∀ᶠ (x : ℕ) in Filter.atTop,
    ∃ E,
      ↑E.card < ε * ↑x ∧
        ∀ (i j : ℕ),
          i < j →
            j < x →
              i ∉ E →
                j ∉ E →
                  Even (i + 1) →
                    Even (j + 1) →
                      OMA.S_oeis_a284156.s (i + 1) = OMA.S_oeis_a284156.s (j + 1) → i ≡ j [MOD T] ∧ ↑j - ↑i < δ * ↑x
```

- `EvenAliquot.repeats_local` · line 1904 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.repeats_local {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
  ∀ᶠ (x : ℕ) in Filter.atTop,
    ∀ (A : Finset ℕ),
      (∀ i ∈ A, i < x ∧ Even (i + 1)) → ↑(EvenAliquot.repeats A \ EvenAliquot.nearby A T x δ).card < ε * ↑x
```

- `EvenAliquot.repeats_count` · line 1943 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
EvenAliquot.repeats_count (A : Finset ℕ) :
  (EvenAliquot.repeats A).card + (Finset.image EvenAliquot.value A).card = A.card
```
