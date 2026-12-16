# mo-141353.R1.H1

[Left to Solve](https://lefttosolve.com/p/mo-141353.R1.H1)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-15T11:43:37Z
- Time spent · 5 min
- Outcome · released (counterexample)

**Approach.** Strengthen the finite layer construction in proofs/mo-141353.lean by carrying rational coordinates through each child choice. Take the convex hull of the finite set of sheared lower corners.

**Where it broke.** For every compact null K, exists_rational_obstruction produces a finite rational F whose convex hull has diameter at most one and whose frontier admits no translate into K. This contradicts the universal condition on F in H1.

**Salvage.** `Mo141353Disproof.Layer.child_rational`, `Mo141353Disproof.Layer.sample_rational`, `Mo141353Disproof.Layer.rational_polygon`, `Mo141353Disproof.exists_rational_obstruction`, `OMA.disproof`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** No Lean error. OMA.disproof has type ¬ OMA.R_mo_141353_R1.H1. The step linter reports that step disproof submissions are not enabled yet.

**Dead-end summary.**

DEAD END: H1 is false. For every compact null K there exists a finite rational F of hull diameter at most one such that no translate of the hull frontier lies in K.

The finite selection argument in proofs/mo-141353.lean gives a layer whose sheared lower corners cannot all be translated into K. Starting at (0,0), each subdivision adds a difference of rational widths horizontally and an integral multiple of a rational height vertically. Thus every possible choice preserves rationality, as does the shear (x,b) ↦ (x,x²+b). Let F be exactly these corners after shearing. They lie on the frontier of a compact convex C of diameter at most one. The hull of F lies in C, so its interior misses every sample, and its diameter is at most one. Therefore its frontier contains F and cannot be translated into K.

The Lean theorem Mo141353Disproof.exists_rational_obstruction gives this witness for each K. The kernel checked OMA.disproof of type ¬ OMA.R_mo_141353_R1.H1 with only propext, Classical.choice and Quot.sound.

**Logged details.**

- 2026-12-15T11:43:37Z · released · 5m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `Mo141353Disproof.point_zero` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.point_zero (x y : ℝ) : (Mo141353Disproof.point x y).ofLp 0 = x
```

- `Mo141353Disproof.point_one` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.point_one (x y : ℝ) : (Mo141353Disproof.point x y).ofLp 1 = y
```

- `Mo141353Disproof.small_set_on_convex_frontier` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.small_set_on_convex_frontier (X : Set ℝ) (h : ℝ → ℝ) (hx : X ⊆ Icc 0 (1 / 4))
  (hh : ∀ x ∈ X, h x ∈ Icc 0 (1 / 16)) (hslope : ∀ x ∈ X, ∀ y ∈ X, h x - h y ≤ (y - x) ^ 2) :
  ∃ C,
    IsCompact C ∧ Convex ℝ C ∧ Metric.diam C ≤ 1 ∧ (fun x => Mo141353Disproof.point x (x ^ 2 + h x)) '' X ⊆ frontier C
```

- `Mo141353Disproof.select_with_bounded_sums` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.select_with_bounded_sums.{u_1, u_2, u_3} {ι : Type u_1} {β : Type u_2} {τ : Type u_3} [Fintype ι]
  [Fintype β] [Fintype τ] [Nonempty β] (F : τ → ι → β → ℝ) (w e : ℝ) (hw : 0 ≤ w) (he : 0 ≤ e)
  (hF : ∀ (t : τ) (i : ι) (x : β), F t i x ∈ Icc 0 w)
  (hsmall : ↑(Fintype.card τ) * Real.exp (-e ^ 2 / (2 * ↑(Fintype.card ι) * (w / 2) ^ 2)) < 1) :
  ∃ ω, ∀ (t : τ), ∑ i, F t i (ω i) ≤ ∑ i, (∑ x, F t i x) / ↑(Fintype.card β) + e
```

- `Mo141353Disproof.measurableSet_tube` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.measurableSet_tube (l r b t : ℝ) (v : ℝ × ℝ) : MeasurableSet (Mo141353Disproof.tube l r b t v)
```

- `Mo141353Disproof.volume_tube` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.volume_tube (l r b t : ℝ) (v : ℝ × ℝ) :
  ℙ (Mo141353Disproof.tube l r b t v) = ENNReal.ofReal (r - l) * ENNReal.ofReal (t - b)
```

- `Mo141353Disproof.volume_tube_ne_top` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.volume_tube_ne_top (l r b t : ℝ) (v : ℝ × ℝ) : ℙ (Mo141353Disproof.tube l r b t v) ≠ ∞
```

- `Mo141353Disproof.volumeReal_tube` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.volumeReal_tube {l r b t : ℝ} (hx : l ≤ r) (hy : b ≤ t) (v : ℝ × ℝ) :
  ℙ.real (Mo141353Disproof.tube l r b t v) = (r - l) * (t - b)
```

- `Mo141353Disproof.tube_subset_enlarged` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.tube_subset_enlarged {l r b t d : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1 / 4) (hd : d ≤ 1 / 4) {v w : ℝ × ℝ}
  (hx : |v.1 - w.1| ≤ d) (hy : |v.2 - w.2| ≤ d) :
  Mo141353Disproof.tube l r b t v ⊆ Mo141353Disproof.tube (l - d) (r + d) (b - 2 * d) (t + 2 * d) w
```

- `Mo141353Disproof.translate_tube_inter_le` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.translate_tube_inter_le {l r b t d : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1 / 4) (hlr : l ≤ r) (hbt : b ≤ t)
  (hd : d ≤ 1 / 4) {v w : ℝ × ℝ} (hx : |v.1 - w.1| ≤ d) (hy : |v.2 - w.2| ≤ d) (E : Set (ℝ × ℝ)) :
  ℙ.real (E ∩ Mo141353Disproof.tube l r b t v) ≤
    ℙ.real (E ∩ Mo141353Disproof.tube l r b t w) + d * (4 * (r - l) + 2 * (t - b) + 8 * d)
```

- `Mo141353Disproof.width_pos` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.width_pos (n : ℕ) : 0 < Mo141353Disproof.width n
```

- `Mo141353Disproof.height_pos` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.height_pos (n : ℕ) : 0 < Mo141353Disproof.height n
```

- `Mo141353Disproof.height_next` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.height_next (n : ℕ) : Mo141353Disproof.height (n + 1) = Mo141353Disproof.height n / 64
```

- `Mo141353Disproof.gap_eq` · line 281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.gap_eq (n : ℕ) : Mo141353Disproof.width n - 2 * Mo141353Disproof.width (n + 1) = (1 / 4) ^ n / 16
```

- `Mo141353Disproof.sq_gap` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.sq_gap (n : ℕ) :
  Mo141353Disproof.height n ≤ (Mo141353Disproof.width n - 2 * Mo141353Disproof.width (n + 1)) ^ 2
```

- `Mo141353Disproof.cellNonempty` · line 300 · verified · axioms `Classical.choice`

```lean
Mo141353Disproof.cellNonempty (n : ℕ) : Nonempty (Mo141353Disproof.Cell n)
```

- `Mo141353Disproof.cell_card` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.cell_card (n : ℕ) : Fintype.card (Mo141353Disproof.Cell n) = 2 ^ n
```

- `Mo141353Disproof.Layer.rational` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.rational {n : ℕ} (self : Mo141353Disproof.Layer n) (i : Mo141353Disproof.Cell n) :
  ∃ x b, ↑x = self.left i ∧ ↑b = self.bottom i
```

- `Mo141353Disproof.Layer.xbounds` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.xbounds {n : ℕ} (self : Mo141353Disproof.Layer n) (i : Mo141353Disproof.Cell n) :
  0 ≤ self.left i ∧ self.left i + Mo141353Disproof.width n ≤ 1 / 4
```

- `Mo141353Disproof.Layer.ybounds` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.ybounds {n : ℕ} (self : Mo141353Disproof.Layer n) (i : Mo141353Disproof.Cell n) :
  0 ≤ self.bottom i ∧ self.bottom i + Mo141353Disproof.height n ≤ 1 / 256
```

- `Mo141353Disproof.Layer.separate` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.separate {n : ℕ} (self : Mo141353Disproof.Layer n) :
  Pairwise fun i j =>
    Disjoint (Icc (self.left i) (self.left i + Mo141353Disproof.width n))
      (Icc (self.left j) (self.left j + Mo141353Disproof.width n))
```

- `Mo141353Disproof.Layer.support` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.support {n : ℕ} (self : Mo141353Disproof.Layer n) (i j : Mo141353Disproof.Cell n) :
  i ≠ j →
    ∀ x ∈ Icc (self.left i) (self.left i + Mo141353Disproof.width n),
      ∀ y ∈ Icc (self.left j) (self.left j + Mo141353Disproof.width n),
        ∀ s ∈ Icc (self.bottom i) (self.bottom i + Mo141353Disproof.height n),
          ∀ t ∈ Icc (self.bottom j) (self.bottom j + Mo141353Disproof.height n), s - t ≤ (y - x) ^ 2
```

- `Mo141353Disproof.Layer.child_rational` · line 337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.child_rational {n : ℕ} (L : Mo141353Disproof.Layer n) (i : Mo141353Disproof.Cell n × Bool)
  (d : Fin 64) : ∃ x b, ↑x = L.childLeft i ∧ ↑b = L.childBottom i d
```

- `Mo141353Disproof.Layer.childHorizontal` · line 347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.childHorizontal {n : ℕ} (L : Mo141353Disproof.Layer n) (i : Mo141353Disproof.Cell n × Bool) :
  Icc (L.childLeft i) (L.childLeft i + Mo141353Disproof.width (n + 1)) ⊆
    Icc (L.left i.1) (L.left i.1 + Mo141353Disproof.width n)
```

- `Mo141353Disproof.Layer.childVertical` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.childVertical {n : ℕ} (L : Mo141353Disproof.Layer n) (i : Mo141353Disproof.Cell n × Bool)
  (d : Fin 64) :
  Icc (L.childBottom i d) (L.childBottom i d + Mo141353Disproof.height (n + 1)) ⊆
    Icc (L.bottom i.1) (L.bottom i.1 + Mo141353Disproof.height n)
```

- `Mo141353Disproof.Layer.sibling_gap` · line 369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.sibling_gap {n : ℕ} (L : Mo141353Disproof.Layer n) (j : Mo141353Disproof.Cell n) {x y : ℝ}
  (hx : x ∈ Icc (L.childLeft (j, false)) (L.childLeft (j, false) + Mo141353Disproof.width (n + 1)))
  (hy : y ∈ Icc (L.childLeft (j, true)) (L.childLeft (j, true) + Mo141353Disproof.width (n + 1))) :
  Mo141353Disproof.width n - 2 * Mo141353Disproof.width (n + 1) ≤ y - x
```

- `Mo141353Disproof.total_width` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.total_width (n : ℕ) : 2 ^ n * Mo141353Disproof.width n = (1 + (1 / 2) ^ n) / 8
```

- `Mo141353Disproof.total_width_bounds` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.total_width_bounds (n : ℕ) : 2 ^ n * Mo141353Disproof.width n ∈ Icc (1 / 8) (1 / 4)
```

- `Mo141353Disproof.height_le_width` · line 441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.height_le_width (n : ℕ) : Mo141353Disproof.height n ≤ Mo141353Disproof.width n
```

- `Mo141353Disproof.Layer.regions_disjoint` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.regions_disjoint {n : ℕ} (L : Mo141353Disproof.Layer n) (v : ℝ × ℝ) :
  Pairwise (Function.onFun Disjoint fun i => L.region i v)
```

- `Mo141353Disproof.Layer.mass_eq_volume` · line 462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.mass_eq_volume {n : ℕ} (L : Mo141353Disproof.Layer n) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
  (v : ℝ × ℝ) : L.mass E v = ℙ.real (⋃ i, E ∩ L.region i v)
```

- `Mo141353Disproof.Layer.mass_le_volume` · line 474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.mass_le_volume {n : ℕ} (L : Mo141353Disproof.Layer n) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
  (hfinite : ℙ E ≠ ∞) (v : ℝ × ℝ) : L.mass E v ≤ ℙ.real E
```

- `Mo141353Disproof.Layer.density_shift` · line 479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.density_shift {n : ℕ} (L : Mo141353Disproof.Layer n) (E : Set (ℝ × ℝ)) {v w : ℝ × ℝ} {d : ℝ}
  (hd : d ≤ 1 / 4) (hdw : d ≤ Mo141353Disproof.width n) (hx : |v.1 - w.1| ≤ d) (hy : |v.2 - w.2| ≤ d) :
  L.density E v ≤ L.density E w + 4 * d / Mo141353Disproof.height n
```

- `Mo141353Disproof.Layer.option_subset` · line 515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.option_subset {n : ℕ} (L : Mo141353Disproof.Layer n) (i : Mo141353Disproof.Cell n × Bool)
  (d : Fin 64) (v : ℝ × ℝ) : L.optionRegion i d v ⊆ L.region i.1 v
```

- `Mo141353Disproof.Layer.options_disjoint` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.options_disjoint {n : ℕ} (L : Mo141353Disproof.Layer n) (v : ℝ × ℝ) :
  Pairwise (Function.onFun Disjoint fun i => L.optionRegion i.1 i.2 v)
```

- `Mo141353Disproof.Layer.expected_density_le` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.expected_density_le {n : ℕ} (L : Mo141353Disproof.Layer n) {E : Set (ℝ × ℝ)}
  (hE : MeasurableSet E) (v : ℝ × ℝ) :
  ∑ i, (∑ d, ℙ.real (E ∩ L.optionRegion i d v) / Mo141353Disproof.height (n + 1)) / 64 ≤ L.density E v
```

- `Mo141353Disproof.netRadius_le` · line 599 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.netRadius_le (n : ℕ) :
  Mo141353Disproof.netRadius n ≤ Mo141353Disproof.allowance n * Mo141353Disproof.height n / 16
```

- `Mo141353Disproof.allowance_pos` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.allowance_pos (n : ℕ) : 0 < Mo141353Disproof.allowance n
```

- `Mo141353Disproof.netRadius_le_height` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.netRadius_le_height (n : ℕ) : Mo141353Disproof.netRadius n ≤ Mo141353Disproof.height n
```

- `Mo141353Disproof.width_le` · line 620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.width_le (n : ℕ) : Mo141353Disproof.width n ≤ 1 / 4
```

- `Mo141353Disproof.exists_grid_close` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.exists_grid_close {R n : ℕ} {x : ℝ} (hx : |x| ≤ ↑R) :
  ∃ i, |x - Mo141353Disproof.gridCoord i| ≤ Mo141353Disproof.netRadius n
```

- `Mo141353Disproof.eventually_exp_decay_of_pow` · line 649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.eventually_exp_decay_of_pow {A B c r : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hr : 1 < r) :
  ∀ᶠ (n : ℕ) in Filter.atTop, A * B ^ n * Real.exp (-c * r ^ n) < 1
```

- `Mo141353Disproof.eventually_grid_budget` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.eventually_grid_budget (R : ℕ) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ↑(Fintype.card (Mo141353Disproof.Grid R n × Mo141353Disproof.Grid R n)) *
        Real.exp
          (-(Mo141353Disproof.allowance n / 2) ^ 2 /
            (2 * ↑(Fintype.card (Mo141353Disproof.Cell n)) * (Mo141353Disproof.width n / 2) ^ 2)) <
      1
```

- `Mo141353Disproof.Layer.density_step` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.density_step {n R : ℕ} (L : Mo141353Disproof.Layer n) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
  (hg : Mo141353Disproof.gridBudget R (n + 1)) :
  ∃ L', ∀ (v : ℝ × ℝ), |v.1| ≤ ↑R → |v.2| ≤ ↑R → L'.density E v ≤ L.density E v + Mo141353Disproof.allowance (n + 1)
```

- `Mo141353Disproof.density_exists` · line 788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.density_exists {R N : ℕ} (hg : ∀ n ≥ N, Mo141353Disproof.gridBudget R n) {E : Set (ℝ × ℝ)}
  (hE : MeasurableSet E) (hfinite : ℙ E ≠ ∞) (hsmall : ℙ.real E < Mo141353Disproof.height N / 32) (m : ℕ) (hm : N ≤ m) :
  ∃ L, ∀ (v : ℝ × ℝ), |v.1| ≤ ↑R → |v.2| ≤ ↑R → L.density E v ≤ 1 / 32 + Mo141353Disproof.runningBudget m
```

- `Mo141353Disproof.Layer.sample_norm` · line 817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.sample_norm {n : ℕ} (L : Mo141353Disproof.Layer n) (i : Mo141353Disproof.Cell n) :
  ‖L.sample i‖ ≤ 1
```

- `Mo141353Disproof.Layer.region_near_sample` · line 827 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.region_near_sample {n : ℕ} (L : Mo141353Disproof.Layer n) (i : Mo141353Disproof.Cell n)
  (v : ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ L.region i v) :
  dist p (L.sample i + v) ≤ 2 * Mo141353Disproof.width n + Mo141353Disproof.height n
```

- `Mo141353Disproof.exists_sample_not_packable` · line 846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.exists_sample_not_packable (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hn : ℙ K = 0) :
  ∃ n L, ¬∃ v, ∀ (i : Mo141353Disproof.Cell n), L.sample i + v ∈ K
```

- `Mo141353Disproof.Layer.sample_frontier` · line 909 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.sample_frontier {n : ℕ} (L : Mo141353Disproof.Layer n) :
  ∃ C,
    IsCompact C ∧
      Convex ℝ C ∧
        Metric.diam C ≤ 1 ∧
          ∀ (i : Mo141353Disproof.Cell n), Mo141353Disproof.point (L.sample i).1 (L.sample i).2 ∈ frontier C
```

- `Mo141353Disproof.coordinates_point` · line 944 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.coordinates_point (x y : ℝ) : Mo141353Disproof.coordinates (Mo141353Disproof.point x y) = (x, y)
```

- `Mo141353Disproof.coordinates_add` · line 946 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.coordinates_add (p q : Mo141353Disproof.Plane) :
  Mo141353Disproof.coordinates (p + q) = Mo141353Disproof.coordinates p + Mo141353Disproof.coordinates q
```

- `Mo141353Disproof.coordinates_injective` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.coordinates_injective : Function.Injective Mo141353Disproof.coordinates
```

- `Mo141353Disproof.coordinates_continuous` · line 955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.coordinates_continuous : Continuous Mo141353Disproof.coordinates
```

- `Mo141353Disproof.coordinates_measurePreserving` · line 958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.coordinates_measurePreserving : MeasurePreserving Mo141353Disproof.coordinates ℙ ℙ
```

- `Mo141353Disproof.Layer.sample_rational` · line 961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.sample_rational {n : ℕ} (L : Mo141353Disproof.Layer n) (i : Mo141353Disproof.Cell n) :
  Mo141353Disproof.point (L.sample i).1 (L.sample i).2 ∈ range fun q => WithLp.toLp 2 fun j => ↑(q j)
```

- `Mo141353Disproof.Layer.rational_polygon` · line 973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.Layer.rational_polygon {n : ℕ} (L : Mo141353Disproof.Layer n) :
  ∃ F,
    (↑F ⊆ range fun q => WithLp.toLp 2 fun j => ↑(q j)) ∧
      Metric.diam ((convexHull ℝ) ↑F) ≤ 1 ∧
        ∀ (i : Mo141353Disproof.Cell n),
          Mo141353Disproof.point (L.sample i).1 (L.sample i).2 ∈ frontier ((convexHull ℝ) ↑F)
```

- `Mo141353Disproof.exists_rational_obstruction` · line 995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Mo141353Disproof.exists_rational_obstruction (K : Set Mo141353Disproof.Plane) (hK : IsCompact K) (hnull : ℙ K = 0) :
  ∃ F,
    (↑F ⊆ range fun q => WithLp.toLp 2 fun j => ↑(q j)) ∧
      Metric.diam ((convexHull ℝ) ↑F) ≤ 1 ∧ ¬∃ v, (fun x => x + v) '' frontier ((convexHull ℝ) ↑F) ⊆ K
```

- `OMA.disproof` · line 1015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.disproof : ¬OMA.R_mo_141353_R1.H1
```

## Beaten and unfiled work

- [`mo-141353.R1.H1.lean`](unfiled/mo-141353.R1.H1.lean) · unfiled · Disproof for mo-141353.R1.H1 · `¬ (OMA.R_mo_141353_R1.H1)` · **accepted** · axioms Classical.choice, Quot.sound, propext · Unknown (no submission recorded)
