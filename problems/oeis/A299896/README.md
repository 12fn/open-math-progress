# oeis-a299896

A299896: Coordination sequence for "bar" 3D tiling with respect to second type of node.

[Left to Solve](https://lefttosolve.com/p/oeis-a299896) · [OEIS A299896](https://oeis.org/A299896)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T10:15:44Z
- Time spent · 148 min
- Outcome · queued → dropped-by-review

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-09T10:15:44Z · queued · 148m · proof
- 2026-12-09T10:16:32Z · dropped-by-review · built on another contributor's fork proof of the same problem (brief said do not duplicate); not ours to send

**Lean files.** [`AssembledNormalized.lean`](lean/AssembledNormalized.lean), [`Bellman.lean`](lean/Bellman.lean), [`BenchBlockRfl.lean`](lean/BenchBlockRfl.lean), [`BenchCachedCone.lean`](lean/BenchCachedCone.lean), [`BenchCbv.lean`](lean/BenchCbv.lean), [`BenchDoubleNormalized127.lean`](lean/BenchDoubleNormalized127.lean), [`BenchFast127.lean`](lean/BenchFast127.lean), [`BenchFoldNormalized127.lean`](lean/BenchFoldNormalized127.lean), [`BenchForced0.lean`](lean/BenchForced0.lean), [`BenchGroup.lean`](lean/BenchGroup.lean), [`BenchLiteralPoints.lean`](lean/BenchLiteralPoints.lean), [`BenchLocal0.lean`](lean/BenchLocal0.lean), [`BenchLocal127.lean`](lean/BenchLocal127.lean), [`BenchNormNum.lean`](lean/unverified/BenchNormNum.lean), [`BenchNormalized127.lean`](lean/BenchNormalized127.lean), [`BenchPackedPoints.lean`](lean/BenchPackedPoints.lean), [`BenchRaw127.lean`](lean/BenchRaw127.lean), [`BenchSparse0.lean`](lean/BenchSparse0.lean), [`BenchSparseAll127.lean`](lean/BenchSparseAll127.lean), [`BenchUngroup.lean`](lean/BenchUngroup.lean), [`Cached.lean`](lean/Cached.lean), [`Compute.lean`](lean/Compute.lean), [`ConditionalCompact.lean`](lean/ConditionalCompact.lean), [`DoubleStrict.lean`](lean/DoubleStrict.lean), [`FastLedger.lean`](lean/FastLedger.lean), [`FoldNormalized.lean`](lean/FoldNormalized.lean), [`Forced.lean`](lean/Forced.lean), [`GeneratingFunction.lean`](lean/GeneratingFunction.lean), [`LongestList.lean`](lean/LongestList.lean), [`Normalized.lean`](lean/Normalized.lean), [`NormalizedStrict.lean`](lean/NormalizedStrict.lean), [`Prefix.lean`](lean/Prefix.lean), [`SparseAllLedger.lean`](lean/SparseAllLedger.lean), [`SparseLedger.lean`](lean/SparseLedger.lean), [`Tail.lean`](lean/Tail.lean), [`VerifiedConditional.lean`](lean/VerifiedConditional.lean), [`cached-fixed.lean`](lean/unverified/cached-fixed.lean), [`cached-proof.lean`](lean/unverified/cached-proof.lean), [`double-normalized-full.lean`](lean/unverified/double-normalized-full.lean), [`normalized-full.lean`](lean/unverified/normalized-full.lean), [`parallel.lean`](lean/unverified/parallel.lean), [`reference.lean`](lean/unverified/reference.lean), [`reflexive.lean`](lean/unverified/reflexive.lean), [`sequential.lean`](lean/unverified/sequential.lean), [`sparse-corrected.lean`](lean/sparse-corrected.lean), [`sparse-full.lean`](lean/unverified/sparse-full.lean)

## Lemma index

### [`AssembledNormalized.lean`](lean/AssembledNormalized.lean)

**verified (not standalone, imports `Normalized.lean`).**

- `Normalized.all_eq` · line 4 · verified · axioms `Quot.sound`, `propext`

```lean
Normalized.all_eq (ps : List Vec) : ps.all Normalized.check = ps.all Quick.check
```

- `e0` · line 15 · verified · axioms `propext`

```lean
e0 : Cached.points 2 0 = p0
```

- `v0` · line 18 · verified · axioms `propext`

```lean
v0 : p0.all Normalized.check = true
```

- `c0` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
c0 : CoreScan.checkConeAt 2 Quick.check 0 = true
```

### [`Bellman.lean`](lean/Bellman.lean)

**verified.**

- `OpenMath.A299896.le_walk_length_add.{u_1}` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.le_walk_length_add.{u_1} {V : Type u_1} {G : SimpleGraph V} {D : V → ℕ}
  (edge : ∀ {u v : V}, G.Adj u v → D u ≤ D v + 1) {x y : V} (p : G.Walk x y) : D x ≤ p.length + D y
```

- `OpenMath.A299896.exists_walk_to_root_of_descent` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.exists_walk_to_root_of_descent.{u_1} {V : Type u_1} {G : SimpleGraph V} {root : V} {D : V → ℕ}
  (zero : D root = 0) (predecessor : ∀ (x : V), x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1) (x : V) : ∃ p, p.length = D x
```

- `OpenMath.A299896.edist_eq_of_bellman` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.edist_eq_of_bellman.{u_1} {V : Type u_1} {G : SimpleGraph V} {root : V} {D : V → ℕ} (zero : D root = 0)
  (edge : ∀ {u v : V}, G.Adj u v → D u ≤ D v + 1) (predecessor : ∀ (x : V), x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1)
  (x : V) : G.edist root x = ↑(D x)
```

- `OpenMath.A299896.dist_eq_of_bellman` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.dist_eq_of_bellman.{u_1} {V : Type u_1} {G : SimpleGraph V} {root : V} {D : V → ℕ} (zero : D root = 0)
  (edge : ∀ {u v : V}, G.Adj u v → D u ≤ D v + 1) (predecessor : ∀ (x : V), x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1)
  (x : V) : G.dist root x = D x
```

- `OpenMath.A299896.edist_eq_of_bellman_core` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.edist_eq_of_bellman_core.{u_1} {V : Type u_1} {G : SimpleGraph V} {root : V} {D : V → ℕ}
  (core : V → Prop) (rank : V → ℕ) (zero : D root = 0)
  (checked : ∀ (x : V), core x → OpenMath.A299896.BellmanAt G root D x)
  (reduce :
    ∀ (x : V),
      ¬core x →
        ∃ shift k,
          rank (shift x) < rank x ∧
            shift x ≠ root ∧
              D x = D (shift x) + k ∧
                (∀ (y : V), G.Adj x y ↔ G.Adj (shift x) (shift y)) ∧ ∀ (y : V), G.Adj x y → D y = D (shift y) + k)
  (x : V) : G.edist root x = ↑(D x)
```

### [`BenchBlockRfl.lean`](lean/BenchBlockRfl.lean)

**verified (not standalone, imports `Prefix.lean`).**

- `check0` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
check0 : block 0
```

### [`BenchCachedCone.lean`](lean/BenchCachedCone.lean)

**verified (not standalone, imports `Cached.lean`).**

- `Test.e0` · line 12 · verified · axioms `propext`

```lean
Test.e0 : Cached.points 2 0 = Test.p0
```

- `Test.v0` · line 13 · verified · axioms `propext`

```lean
Test.v0 : Test.p0.all Quick.check = true
```

- `Test.c0` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Test.c0 : CoreScan.checkConeAt 2 Quick.check 0 = true
```

### [`BenchCbv.lean`](lean/BenchCbv.lean)

**verified (not standalone, imports `Prefix.lean`).**

- `check0` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
check0 : ledger 0 = ledgerRows[0]!
```

### [`BenchDoubleNormalized127.lean`](lean/BenchDoubleNormalized127.lean)

**verified (not standalone, imports `Normalized.lean`).**

- `normalizedCheck_eq` · line 6 · verified · axioms `Quot.sound`, `propext`

```lean
normalizedCheck_eq (p : BarData.Vec) : normalizedCheck p = Quick.check p
```

- `e` · line 12 · verified · axioms `propext`

```lean
e : Cached.points 2 127 = p127
```

- `v` · line 13 · verified · axioms `propext`

```lean
v : p127.all normalizedCheck = true
```

### [`BenchFast127.lean`](lean/BenchFast127.lean)

**verified (not standalone, imports `FastLedger.lean`).**

- `checked` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
checked : ledger 127 = ledgerRows[127]!
```

### [`BenchFoldNormalized127.lean`](lean/BenchFoldNormalized127.lean)

**verified (not standalone, imports `FoldNormalized.lean`).**

- `normalizedCheck_eq` · line 6 · verified · axioms `Quot.sound`, `propext`

```lean
normalizedCheck_eq (p : BarData.Vec) : normalizedCheck p = Quick.check p
```

- `e` · line 12 · verified · axioms `propext`

```lean
e : Cached.points 2 127 = p127
```

- `v` · line 13 · verified · axioms `propext`

```lean
v : p127.all normalizedCheck = true
```

### [`BenchForced0.lean`](lean/BenchForced0.lean)

**verified (not standalone, imports `Forced.lean`).**

- `e` · line 9 · verified · axioms `propext`

```lean
e : Cached.points 2 0 = p0
```

- `v` · line 10 · verified · axioms `propext`

```lean
v : p0.all Forced.check = true
```

### [`BenchGroup.lean`](lean/BenchGroup.lean)

**verified (not standalone, imports `Normalized.lean`).**

- `normalizedCheck_eq` · line 6 · verified · axioms `Quot.sound`, `propext`

```lean
normalizedCheck_eq (p : BarData.Vec) : normalizedCheck p = Quick.check p
```

- `v` · line 19 · verified · axioms `propext`

```lean
v : (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7).all normalizedCheck = true
```

### [`BenchLiteralPoints.lean`](lean/BenchLiteralPoints.lean)

**verified (not standalone, imports `Cached.lean`).**

- `equality` · line 7 · verified · axioms `propext`

```lean
equality : Cached.points 2 0 = cells
```

- `valid` · line 8 · verified · axioms `propext`

```lean
valid : cells.all Quick.check = true
```

### [`BenchLocal0.lean`](lean/BenchLocal0.lean)

**verified (not standalone, imports `Cached.lean`).**

- `e` · line 9 · verified · axioms `propext`

```lean
e : Cached.points 2 0 = p0
```

- `v` · line 10 · verified · axioms `propext`

```lean
v : p0.all Quick.check = true
```

### [`BenchLocal127.lean`](lean/BenchLocal127.lean)

**verified (not standalone, imports `Cached.lean`).**

- `e` · line 9 · verified · axioms `propext`

```lean
e : Cached.points 2 127 = p127
```

- `v` · line 10 · verified · axioms `propext`

```lean
v : p127.all Quick.check = true
```

### [`BenchNormNum.lean`](lean/unverified/BenchNormNum.lean)

**unverified (not standalone, imports `Cached.lean`) — fails.**

First error

> 20-minute limit reached

- `e` · line 9 · unverified · axioms unavailable

```lean
theorem e : Cached.points 2 0 = p0
```

- `v` · line 10 · unverified · axioms unavailable

```lean
theorem v : p0.all Quick.check = true
```

### [`BenchNormalized127.lean`](lean/BenchNormalized127.lean)

**verified (not standalone, imports `Normalized.lean`).**

- `e` · line 9 · verified · axioms `propext`

```lean
e : Cached.points 2 127 = p127
```

- `v` · line 10 · verified · axioms `propext`

```lean
v : p127.all Normalized.check = true
```

### [`BenchPackedPoints.lean`](lean/BenchPackedPoints.lean)

**verified (not standalone, imports `Cached.lean`).**

- `equality` · line 10 · verified · axioms `propext`

```lean
equality : Cached.points 2 0 = cells
```

- `valid` · line 11 · verified · axioms `propext`

```lean
valid : cells.all Quick.check = true
```

### [`BenchRaw127.lean`](lean/BenchRaw127.lean)

**verified (not standalone, imports `FastLedger.lean`).**

- `checked` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
checked : ledger 127 = ledgerRows[127]!
```

### [`BenchSparse0.lean`](lean/BenchSparse0.lean)

**verified (not standalone, imports `SparseLedger.lean`).**

- `test` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
test : sparseLedger 0 = ledgerRows[0]!
```

### [`BenchSparseAll127.lean`](lean/BenchSparseAll127.lean)

**verified (not standalone, imports `SparseAllLedger.lean`).**

- `test` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
test : sparseLedger 127 = ledgerRows[127]!
```

### [`BenchUngroup.lean`](lean/BenchUngroup.lean)

**verified (not standalone, imports `Normalized.lean`).**

- `normalizedCheck_eq` · line 6 · verified · axioms `Quot.sound`, `propext`

```lean
normalizedCheck_eq (p : BarData.Vec) : normalizedCheck p = Quick.check p
```

- `v0` · line 19 · verified · axioms `propext`

```lean
v0 : p0.all normalizedCheck = true
```

- `v1` · line 20 · verified · axioms `propext`

```lean
v1 : p1.all normalizedCheck = true
```

- `v2` · line 21 · verified · axioms `propext`

```lean
v2 : p2.all normalizedCheck = true
```

- `v3` · line 22 · verified · axioms `propext`

```lean
v3 : p3.all normalizedCheck = true
```

- `v4` · line 23 · verified · axioms `propext`

```lean
v4 : p4.all normalizedCheck = true
```

- `v5` · line 24 · verified · axioms `propext`

```lean
v5 : p5.all normalizedCheck = true
```

- `v6` · line 25 · verified · axioms `propext`

```lean
v6 : p6.all normalizedCheck = true
```

- `v7` · line 26 · verified · axioms `propext`

```lean
v7 : p7.all normalizedCheck = true
```

### [`Cached.lean`](lean/Cached.lean)

**verified (not standalone, imports `Compute.lean`).**

- `Cached.all_points` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cached.all_points (bound : ℕ) (ok : BarData.Vec → Bool) (c : Fin 128) :
  (Cached.points bound c).all ok = CoreScan.checkConeAt bound ok c
```

### [`Compute.lean`](lean/Compute.lean)

**verified (not standalone, imports `Prefix.lean`).**

No named theorems or lemmas found.

### [`ConditionalCompact.lean`](lean/ConditionalCompact.lean)

**verified.**

- `OpenMath.A299896.ChartCount.finiteShell` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
  Finite { k // base + ChartCount.weight ds k = n }
```

- `OpenMath.A299896.ChartCount.ncard_sphere` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.ncard_sphere.{u_1, u_2} {A : Type u_1} {V : Type u_2} (ds : A → List ℕ) (base : A → ℕ)
  [Fintype A] (e : V ≃ (a : A) × (Fin (ds a).length → ℕ)) (distance : V → ℕ) (hpos : ∀ (a : A), ∀ d ∈ ds a, 0 < d)
  (h : ∀ (x : V), distance x = base (e x).fst + ChartCount.weight (ds (e x).fst) (e x).snd) (n : ℕ) :
  {x | distance x = n}.ncard = ∑ a, ChartCount.shell (ds a) (base a) n
```

- `OpenMath.A299896.ChartCount.ncard_edist` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.ncard_edist.{u_1, u_2} {A : Type u_1} {V : Type u_2} (ds : A → List ℕ) (base : A → ℕ)
  [Fintype A] (G : SimpleGraph V) (root : V) (e : V ≃ (a : A) × (Fin (ds a).length → ℕ))
  (hpos : ∀ (a : A), ∀ d ∈ ds a, 0 < d)
  (h : ∀ (x : V), G.edist root x = ↑(base (e x).fst + ChartCount.weight (ds (e x).fst) (e x).snd)) (n : ℕ) :
  {x | G.edist root x = ↑n}.ncard = ∑ a, ChartCount.shell (ds a) (base a) n
```

- `OpenMath.A299896.ChartCount.sum_by_class` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.sum_by_class.{u_1, u_3} {A : Type u_1} {B : Type u_3} [Fintype A] [Fintype B]
  [DecidableEq B] (label : A → B) (f : B → ℕ) : ∑ a, f (label a) = ∑ b, {a | label a = b}.card * f b
```

- `OpenMath.A299896.GeneratingFunction.coeff_poly` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.coeff_poly (p : List ℤ) (n : ℕ) :
  (PowerSeries.coeff n) (GeneratingFunction.poly p) = p.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.poly_add` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_add (p q : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.add p q) = GeneratingFunction.poly p + GeneratingFunction.poly q
```

- `OpenMath.A299896.GeneratingFunction.poly_scale` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_scale (c : ℤ) (p : List ℤ) :
  GeneratingFunction.poly (List.map (fun x => c * x) p) = PowerSeries.C c * GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_mul` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_mul (p q : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.mul p q) = GeneratingFunction.poly p * GeneratingFunction.poly q
```

- `OpenMath.A299896.GeneratingFunction.poly_shift` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_shift (d : ℕ) (p : List ℤ) :
  GeneratingFunction.poly (List.replicate d 0 ++ p) = PowerSeries.X ^ d * GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_difference` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_difference (d : ℕ) (p : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.difference d p) = (1 - PowerSeries.X ^ d) * GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_factors` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_factors (ds : List ℕ) (p : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.applyFactors ds p) =
    GeneratingFunction.factors ds * GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_trim` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_trim (p : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.trim p) = GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.coefficients_of_series` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
  (h : GeneratingFunction.poly q * PowerSeries.mk a = GeneratingFunction.poly p) (n : ℕ) :
  ∑ j ∈ Finset.range (n + 1), q.getD j 0 * a (n - j) = p.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.geometric_identity` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.geometric_identity (d : ℕ) (hd : 0 < d) :
  (1 - PowerSeries.X ^ d) * GeneratingFunction.geometric d = 1
```

- `OpenMath.A299896.GeneratingFunction.cancel_geometric` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
  GeneratingFunction.factors ds * GeneratingFunction.geometricProduct ds = 1
```

- `OpenMath.A299896.GeneratingFunction.clear_groups` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.clear_groups (gs : List GeneratingFunction.Group)
  (hs : ∀ g ∈ gs, (g.1 ++ GeneratingFunction.complement g.1).Perm GeneratingFunction.allLengths ∧ ∀ d ∈ g.1, 0 < d) :
  GeneratingFunction.factors GeneratingFunction.allLengths * GeneratingFunction.series gs =
    GeneratingFunction.poly (GeneratingFunction.cleared gs)
```

- `OpenMath.A299896.GeneratingFunction.lengths_valid` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.lengths_valid (g : GeneratingFunction.Group) :
  g ∈ GeneratingFunction.histogramGroups →
    (g.1 ++ GeneratingFunction.complement g.1).Perm GeneratingFunction.allLengths ∧ ∀ d ∈ g.1, 0 < d
```

- `OpenMath.A299896.GeneratingFunction.check_denominator` · line 259 · verified · axioms none

```lean
OpenMath.A299896.GeneratingFunction.check_denominator :
  GeneratingFunction.trim (GeneratingFunction.mul GeneratingFunction.multiplier denominator) =
    GeneratingFunction.trim (GeneratingFunction.applyFactors GeneratingFunction.allLengths [1])
```

- `OpenMath.A299896.GeneratingFunction.check_numerator` · line 262 · verified · axioms none

```lean
OpenMath.A299896.GeneratingFunction.check_numerator :
  GeneratingFunction.trim (GeneratingFunction.cleared GeneratingFunction.histogramGroups) =
    GeneratingFunction.trim (GeneratingFunction.mul GeneratingFunction.multiplier numerator)
```

- `OpenMath.A299896.GeneratingFunction.histogram_identity` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.histogram_identity :
  GeneratingFunction.poly denominator * GeneratingFunction.series GeneratingFunction.histogramGroups =
    GeneratingFunction.poly numerator
```

- `OpenMath.A299896.GeneratingFunction.shell_recurrence_of_histogram` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.shell_recurrence_of_histogram
  (h : (PowerSeries.mk fun n => ↑(coordination n)) = GeneratingFunction.series GeneratingFunction.histogramGroups)
  (n : ℕ) : ∑ j ∈ Finset.range (n + 1), denominator.getD j 0 * ↑(coordination (n - j)) = numerator.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.weighted_shell_coefficient` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.weighted_shell_coefficient (ds : List ℕ) (base n : ℕ) (hds : ∀ d ∈ ds, 0 < d) :
  ↑(ChartCount.shell ds base n) = (PowerSeries.coeff n) (PowerSeries.X ^ base * GeneratingFunction.geometricProduct ds)
```

- `OpenMath.A299896.ChartAssembly.base_polynomial` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.base_polynomial.{u_1} {A : Type u_1} [Fintype A] (gs : List GeneratingFunction.Group)
  (label : A → Fin gs.length) (base : A → ℕ)
  (h : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card)
  (j : Fin gs.length) : GeneratingFunction.poly (gs.get j).2 = ∑ a with label a = j, PowerSeries.X ^ base a
```

- `OpenMath.A299896.ChartAssembly.sum_by_histogram` · line 363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.sum_by_histogram.{u_1} {A : Type u_1} [Fintype A] (gs : List GeneratingFunction.Group)
  (label : A → Fin gs.length) (base : A → ℕ)
  (h : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card) :
  ∑ a, PowerSeries.X ^ base a * GeneratingFunction.geometricProduct (gs.get (label a)).1 = GeneratingFunction.series gs
```

- `OpenMath.A299896.ChartAssembly.sphere_series_of_histogram` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.sphere_series_of_histogram.{u_1, u_2} {A : Type u_1} {V : Type u_2} [Fintype A]
  (G : SimpleGraph V) (root : V) (gs : List GeneratingFunction.Group) (label : A → Fin gs.length) (base : A → ℕ)
  (e : V ≃ (a : A) × (Fin (gs.get (label a)).1.length → ℕ)) (hpos : ∀ (a : A), ∀ d ∈ (gs.get (label a)).1, 0 < d)
  (hdist : ∀ (x : V), G.edist root x = ↑(base (e x).fst + ChartCount.weight (gs.get (label (e x).fst)).1 (e x).snd))
  (hcount : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card) :
  (PowerSeries.mk fun n => ↑{x | G.edist root x = ↑n}.ncard) = GeneratingFunction.series gs
```

- `OpenMath.A299896.ChartAssembly.histogram_weights_positive` · line 394 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.histogram_weights_positive (j : Fin GeneratingFunction.histogramGroups.length) (d : ℕ)
  (hd : d ∈ (GeneratingFunction.histogramGroups.get j).1) : 0 < d
```

- `OpenMath.A299896.ChartAssembly.recurrence_of_distance_charts` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.recurrence_of_distance_charts.{u_1} {A : Type u_1} [Fintype A]
  (label : A → Fin GeneratingFunction.histogramGroups.length) (base : A → ℕ)
  (e : Vertex ≃ (a : A) × (Fin (GeneratingFunction.histogramGroups.get (label a)).1.length → ℕ))
  (hdist :
    ∀ (v : Vertex),
      bar.edist OMA.S_oeis_a299896.origin v =
        ↑(base (e v).fst + ChartCount.weight (GeneratingFunction.histogramGroups.get (label (e v).fst)).1 (e v).snd))
  (hcount :
    ∀ (j : Fin GeneratingFunction.histogramGroups.length) (d : ℕ),
      (GeneratingFunction.histogramGroups.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card)
  (n : ℕ) : ∑ j ∈ Finset.range (n + 1), denominator.getD j 0 * ↑(coordination (n - j)) = numerator.getD n 0
```

- `OpenMath.A299896.ConeRows.inactive` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.inactive.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (self : ConeRows I C P) (c : C) (i : I) : i ∉ self.active c → self.row c i = 0
```

- `OpenMath.A299896.ConeRows.dual` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.dual.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I] [DecidableEq I]
  [AddCommGroup P] (self : ConeRows I C P) (c : C) (i : I) :
  i ∈ self.active c → ∀ (j : I), (self.row c j) (self.ray i) = if i = j then 1 else 0
```

- `OpenMath.A299896.ConeRows.covers` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.covers.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (self : ConeRows I C P) (p : P) (i : I) : 0 ≤ (self.row (self.chart p) i) p
```

- `OpenMath.A299896.RationalFan.agree` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.RationalFan.agree.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (self : RationalFan I C P) (c d : C) (p : P) :
  (∀ (i : I), 0 ≤ (self.row c i) p) → (∀ (i : I), 0 ≤ (self.row d i) p) → ∀ (i : I), (self.row c i) p = (self.row d i) p
```

- `OpenMath.A299896.ConeRows.lattice3_ext` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.lattice3_ext {f g : ConeRows.Lattice3 →+ ℚ}
  (h : ∀ (j : Fin 3), f (ConeRows.axis j) = g (ConeRows.axis j)) (p : ConeRows.Lattice3) : f p = g p
```

- `OpenMath.A299896.ConeRows.rowExpansion_of_axes` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.rowExpansion_of_axes.{u_1, u_2} {I : Type u_1} {C : Type u_2} [Fintype I] [DecidableEq I]
  (F : ConeRows I C ConeRows.Lattice3)
  (check :
    ∀ (c d : C) (i : I) (a : Fin 3),
      (F.row d i) (ConeRows.axis a) = ∑ j ∈ F.active c, (F.row c j) (ConeRows.axis a) * (F.row d i) (F.ray j)) :
  F.RowExpansion
```

- `OpenMath.A299896.ConeRows.eval_on_axes` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.eval_on_axes (f : ConeRows.Lattice3 →+ ℚ) (p : ConeRows.Lattice3) :
  f p = ∑ k, ConeRows.entry k p * f (ConeRows.axis k)
```

- `OpenMath.A299896.ConeRows.rowExpansion_of_inverse` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.rowExpansion_of_inverse.{u_1, u_2} {I : Type u_1} {C : Type u_2} [Fintype I] [DecidableEq I]
  (F : ConeRows I C ConeRows.Lattice3)
  (check :
    ∀ (c : C) (a k : Fin 3),
      ConeRows.entry k (ConeRows.axis a) =
        ∑ j ∈ F.active c, (F.row c j) (ConeRows.axis a) * ConeRows.entry k (F.ray j)) :
  F.RowExpansion
```

- `OpenMath.A299896.ConeRows.sandwiches_of_active` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.sandwiches_of_active.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : ConeRows I C P)
  (check :
    ∀ (c : C),
      ∀ i ∈ F.active c,
        ∀ (d : C),
          ∃ k,
            (∀ j ∈ F.active c, (if j = i then 1 else 0) ≤ (F.row k i) (F.ray j)) ∧
              ∀ j ∈ F.active d, (F.row k i) (F.ray j) ≤ if j = i then 1 else 0) :
  F.Sandwiches
```

- `OpenMath.A299896.ConeRows.compare_on_cone` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.compare_on_cone.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : ConeRows I C P) (expand : F.RowExpansion) {c d k : C} {i : I} {p : P}
  (hp : ∀ (j : I), 0 ≤ (F.row c j) p) (hr : ∀ j ∈ F.active c, (F.row d i) (F.ray j) ≤ (F.row k i) (F.ray j)) :
  (F.row d i) p ≤ (F.row k i) p
```

- `OpenMath.A299896.ConeRows.sandwich_endpoints` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.sandwich_endpoints.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : ConeRows I C P) (expand : F.RowExpansion) (sand : F.Sandwiches) {c d : C}
  {p q : P} (hp : ∀ (j : I), 0 ≤ (F.row c j) p) (hq : ∀ (j : I), 0 ≤ (F.row d j) q) (i : I) :
  ∃ k, (F.row c i) p ≤ (F.row k i) p ∧ (F.row k i) q ≤ (F.row d i) q
```

- `OpenMath.A299896.ConeRows.edge_drop_le` · line 507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.edge_drop_le.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : ConeRows I C P) (expand : F.RowExpansion) (sand : F.Sandwiches) (p q : P)
  (i : I) (δ : ℚ) (grad : ∀ (k : C), (F.row k i) (p - q) ≤ δ) : (F.row (F.chart p) i) p - (F.row (F.chart q) i) q ≤ δ
```

- `OpenMath.A299896.RationalFan.coord_eq_row` · line 518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.RationalFan.coord_eq_row.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : RationalFan I C P) {c : C} {p : P} (hin : ∀ (j : I), 0 ≤ (F.row c j) p)
  (i : I) : F.coord p i = (F.row c i) p
```

- `OpenMath.A299896.Quick.quickAt_eq
` · line 5776 · verified · axioms `propext`

```lean
OpenMath.A299896.Quick.quickAt_eq
  (hval : ∀ (p : BarData.Vec) (s : Fin 48), Quick.val (↑s) (Quick.row p) = BarTable.distance p s) (p : BarData.Vec)
  (s : Fin 48) : Quick.quickAt p s = BarTable.localOK p s
```

165 more declarations are in [`ConditionalCompact.lean`](lean/ConditionalCompact.lean).

### [`DoubleStrict.lean`](lean/DoubleStrict.lean)

**verified (not standalone, imports `Cached.lean`).**

- `OpenMath.A299896.Normalized.withNat_eq` · line 14 · verified · axioms none

```lean
OpenMath.A299896.Normalized.withNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : OpenMath.A299896.Normalized.withNat n f = f n
```

- `OpenMath.A299896.Normalized.withInt_eq` · line 15 · verified · axioms `propext`

```lean
OpenMath.A299896.Normalized.withInt_eq {α : Type} (n : ℤ) (f : ℤ → α) : OpenMath.A299896.Normalized.withInt n f = f n
```

- `OpenMath.A299896.Normalized.withVec_eq` · line 16 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.Normalized.withVec_eq {α : Type} (p : OpenMath.A299896.BarData.Vec)
  (f : OpenMath.A299896.BarData.Vec → α) : OpenMath.A299896.Normalized.withVec p f = f p
```

- `OpenMath.A299896.Normalized.check_eq` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.Normalized.check_eq (p : OpenMath.A299896.BarData.Vec) :
  OpenMath.A299896.Normalized.check p = OpenMath.A299896.Quick.check p
```

- `OpenMath.A299896.Normalized.all_eq` · line 73 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.Normalized.all_eq (ps : List OpenMath.A299896.BarData.Vec) :
  ps.all OpenMath.A299896.Normalized.check = ps.all OpenMath.A299896.Quick.check
```

### [`FastLedger.lean`](lean/FastLedger.lean)

**verified (not standalone, imports `Prefix.lean`).**

- `OpenMath.A299896.BarHistogram.dot_ray` · line 7 · verified · axioms `propext`

```lean
OpenMath.A299896.BarHistogram.dot_ray (c : Fin 128) (a b : Fin 3) :
  OpenMath.A299896.BarData.dot (OpenMath.A299896.BarData.row4 c a)
      (OpenMath.A299896.BarData.ray (OpenMath.A299896.BarData.activeRay c b)) =
    if a = b then 4 else 0
```

- `OpenMath.A299896.BarHistogram.dot_add'` · line 13 · verified · axioms `propext`

```lean
OpenMath.A299896.BarHistogram.dot_add' (v p q : OpenMath.A299896.BarData.Vec) :
  OpenMath.A299896.BarData.dot v (p + q) = OpenMath.A299896.BarData.dot v p + OpenMath.A299896.BarData.dot v q
```

- `OpenMath.A299896.BarHistogram.dot_smul'` · line 16 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.dot_smul' (v p : OpenMath.A299896.BarData.Vec) (n : ℤ) :
  OpenMath.A299896.BarData.dot v (n • p) = n * OpenMath.A299896.BarData.dot v p
```

- `OpenMath.A299896.BarHistogram.scaled_decode` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.scaled_decode (u : OpenMath.A299896.BarHistogram.Code)
  (hr : OpenMath.A299896.BarHistogram.residue u.1 ↑u.2.1 ↑u.2.2.1 ↑u.2.2.2 = true) :
  4 • OpenMath.A299896.BarHistogram.decode u = OpenMath.A299896.BarHistogram.numerator u.1 u.2
```

- `OpenMath.A299896.BarHistogram.decoded_rows` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.decoded_rows (u : OpenMath.A299896.BarHistogram.Code)
  (hr : OpenMath.A299896.BarHistogram.residue u.1 ↑u.2.1 ↑u.2.2.1 ↑u.2.2.2 = true) (j : Fin 3) :
  OpenMath.A299896.BarData.dot (OpenMath.A299896.BarData.row4 u.1 j) (OpenMath.A299896.BarHistogram.decode u) =
    ↑↑(OpenMath.A299896.BarData.pick u.2 j)
```

- `OpenMath.A299896.BarHistogram.fastIntegralCheck_eq` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.fastIntegralCheck_eq (u : OpenMath.A299896.BarHistogram.Code) :
  OpenMath.A299896.BarHistogram.fastIntegralCheck u = OpenMath.A299896.BarHistogram.integralCheck u
```

- `OpenMath.A299896.BarHistogram.fastLedger_eq` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.fastLedger_eq (c : Fin 128) :
  OpenMath.A299896.BarHistogram.fastLedger c = OpenMath.A299896.BarHistogram.ledger c
```

### [`FoldNormalized.lean`](lean/FoldNormalized.lean)

**verified (not standalone, imports `Cached.lean`).**

- `FoldNormalized.withNat_eq` · line 16 · verified · axioms none

```lean
FoldNormalized.withNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : FoldNormalized.withNat n f = f n
```

- `FoldNormalized.withInt_eq` · line 17 · verified · axioms `propext`

```lean
FoldNormalized.withInt_eq {α : Type} (n : ℤ) (f : ℤ → α) : FoldNormalized.withInt n f = f n
```

- `FoldNormalized.withVec_eq` · line 18 · verified · axioms `Quot.sound`, `propext`

```lean
FoldNormalized.withVec_eq {α : Type} (p : Vec) (f : Vec → α) : FoldNormalized.withVec p f = f p
```

- `FoldNormalized.rowFast_eq` · line 24 · verified · axioms `Quot.sound`, `propext`

```lean
FoldNormalized.rowFast_eq (p : Vec) : FoldNormalized.rowFast p = row p
```

- `FoldNormalized.check_eq` · line 80 · verified · axioms `Quot.sound`, `propext`

```lean
FoldNormalized.check_eq (p : Vec) : FoldNormalized.check p = check p
```

### [`Forced.lean`](lean/Forced.lean)

**verified (not standalone, imports `Cached.lean`).**

- `Forced.force_eq` · line 12 · verified · axioms none

```lean
Forced.force_eq (r : ℕ × ℕ) : Forced.force r = r
```

- `Forced.check_eq` · line 69 · verified · axioms `propext`

```lean
Forced.check_eq (p : Vec) : Forced.check p = check p
```

### [`GeneratingFunction.lean`](lean/GeneratingFunction.lean)

**verified.**

- `OpenMath.A299896.ChartCount.finiteShell` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
  Finite { k // base + OpenMath.A299896.ChartCount.weight ds k = n }
```

- `OpenMath.A299896.ChartCount.ncard_sphere` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.ncard_sphere.{u_1, u_2} {A : Type u_1} {V : Type u_2} (ds : A → List ℕ) (base : A → ℕ)
  [Fintype A] (e : V ≃ (a : A) × (Fin (ds a).length → ℕ)) (distance : V → ℕ) (hpos : ∀ (a : A), ∀ d ∈ ds a, 0 < d)
  (h : ∀ (x : V), distance x = base (e x).fst + OpenMath.A299896.ChartCount.weight (ds (e x).fst) (e x).snd) (n : ℕ) :
  {x | distance x = n}.ncard = ∑ a, OpenMath.A299896.ChartCount.shell (ds a) (base a) n
```

- `OpenMath.A299896.ChartCount.ncard_edist` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.ncard_edist.{u_1, u_2} {A : Type u_1} {V : Type u_2} (ds : A → List ℕ) (base : A → ℕ)
  [Fintype A] (G : SimpleGraph V) (root : V) (e : V ≃ (a : A) × (Fin (ds a).length → ℕ))
  (hpos : ∀ (a : A), ∀ d ∈ ds a, 0 < d)
  (h : ∀ (x : V), G.edist root x = ↑(base (e x).fst + OpenMath.A299896.ChartCount.weight (ds (e x).fst) (e x).snd))
  (n : ℕ) : {x | G.edist root x = ↑n}.ncard = ∑ a, OpenMath.A299896.ChartCount.shell (ds a) (base a) n
```

- `OpenMath.A299896.ChartCount.sum_by_class` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.sum_by_class.{u_1, u_3} {A : Type u_1} {B : Type u_3} [Fintype A] [Fintype B]
  [DecidableEq B] (label : A → B) (f : B → ℕ) : ∑ a, f (label a) = ∑ b, {a | label a = b}.card * f b
```

- `OpenMath.A299896.GeneratingFunction.coeff_poly` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.coeff_poly (p : List ℤ) (n : ℕ) :
  (PowerSeries.coeff n) (OpenMath.A299896.GeneratingFunction.poly p) = p.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.poly_add` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_add (p q : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (OpenMath.A299896.GeneratingFunction.add p q) =
    OpenMath.A299896.GeneratingFunction.poly p + OpenMath.A299896.GeneratingFunction.poly q
```

- `OpenMath.A299896.GeneratingFunction.poly_scale` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_scale (c : ℤ) (p : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (List.map (fun x => c * x) p) =
    PowerSeries.C c * OpenMath.A299896.GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_mul` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_mul (p q : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (OpenMath.A299896.GeneratingFunction.mul p q) =
    OpenMath.A299896.GeneratingFunction.poly p * OpenMath.A299896.GeneratingFunction.poly q
```

- `OpenMath.A299896.GeneratingFunction.poly_shift` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_shift (d : ℕ) (p : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (List.replicate d 0 ++ p) =
    PowerSeries.X ^ d * OpenMath.A299896.GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_difference` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_difference (d : ℕ) (p : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (OpenMath.A299896.GeneratingFunction.difference d p) =
    (1 - PowerSeries.X ^ d) * OpenMath.A299896.GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_factors` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_factors (ds : List ℕ) (p : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (OpenMath.A299896.GeneratingFunction.applyFactors ds p) =
    OpenMath.A299896.GeneratingFunction.factors ds * OpenMath.A299896.GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_trim` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_trim (p : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (OpenMath.A299896.GeneratingFunction.trim p) =
    OpenMath.A299896.GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.coefficients_of_series` · line 193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
  (h : OpenMath.A299896.GeneratingFunction.poly q * PowerSeries.mk a = OpenMath.A299896.GeneratingFunction.poly p)
  (n : ℕ) : ∑ j ∈ Finset.range (n + 1), q.getD j 0 * a (n - j) = p.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.geometric_identity` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.geometric_identity (d : ℕ) (hd : 0 < d) :
  (1 - PowerSeries.X ^ d) * OpenMath.A299896.GeneratingFunction.geometric d = 1
```

- `OpenMath.A299896.GeneratingFunction.cancel_geometric` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
  OpenMath.A299896.GeneratingFunction.factors ds * OpenMath.A299896.GeneratingFunction.geometricProduct ds = 1
```

- `OpenMath.A299896.GeneratingFunction.clear_groups` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.clear_groups (gs : List OpenMath.A299896.GeneratingFunction.Group)
  (hs :
    ∀ g ∈ gs,
      (g.1 ++ OpenMath.A299896.GeneratingFunction.complement g.1).Perm OpenMath.A299896.GeneratingFunction.allLengths ∧
        ∀ d ∈ g.1, 0 < d) :
  OpenMath.A299896.GeneratingFunction.factors OpenMath.A299896.GeneratingFunction.allLengths *
      OpenMath.A299896.GeneratingFunction.series gs =
    OpenMath.A299896.GeneratingFunction.poly (OpenMath.A299896.GeneratingFunction.cleared gs)
```

- `OpenMath.A299896.GeneratingFunction.lengths_valid` · line 325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.lengths_valid (g : OpenMath.A299896.GeneratingFunction.Group) :
  g ∈ OpenMath.A299896.GeneratingFunction.histogramGroups →
    (g.1 ++ OpenMath.A299896.GeneratingFunction.complement g.1).Perm OpenMath.A299896.GeneratingFunction.allLengths ∧
      ∀ d ∈ g.1, 0 < d
```

- `OpenMath.A299896.GeneratingFunction.check_denominator` · line 329 · verified · axioms none

```lean
OpenMath.A299896.GeneratingFunction.check_denominator :
  OpenMath.A299896.GeneratingFunction.trim
      (OpenMath.A299896.GeneratingFunction.mul OpenMath.A299896.GeneratingFunction.multiplier
        OMA.S_oeis_a299896.denominator) =
    OpenMath.A299896.GeneratingFunction.trim
      (OpenMath.A299896.GeneratingFunction.applyFactors OpenMath.A299896.GeneratingFunction.allLengths [1])
```

- `OpenMath.A299896.GeneratingFunction.check_numerator` · line 333 · verified · axioms none

```lean
OpenMath.A299896.GeneratingFunction.check_numerator :
  OpenMath.A299896.GeneratingFunction.trim
      (OpenMath.A299896.GeneratingFunction.cleared OpenMath.A299896.GeneratingFunction.histogramGroups) =
    OpenMath.A299896.GeneratingFunction.trim
      (OpenMath.A299896.GeneratingFunction.mul OpenMath.A299896.GeneratingFunction.multiplier
        OMA.S_oeis_a299896.numerator)
```

- `OpenMath.A299896.GeneratingFunction.histogram_identity` · line 338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.histogram_identity :
  OpenMath.A299896.GeneratingFunction.poly OMA.S_oeis_a299896.denominator *
      OpenMath.A299896.GeneratingFunction.series OpenMath.A299896.GeneratingFunction.histogramGroups =
    OpenMath.A299896.GeneratingFunction.poly OMA.S_oeis_a299896.numerator
```

- `OpenMath.A299896.GeneratingFunction.shell_recurrence_of_histogram` · line 354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.shell_recurrence_of_histogram
  (h :
    (PowerSeries.mk fun n => ↑(OMA.S_oeis_a299896.coordination n)) =
      OpenMath.A299896.GeneratingFunction.series OpenMath.A299896.GeneratingFunction.histogramGroups)
  (n : ℕ) :
  ∑ j ∈ Finset.range (n + 1), OMA.S_oeis_a299896.denominator.getD j 0 * ↑(OMA.S_oeis_a299896.coordination (n - j)) =
    OMA.S_oeis_a299896.numerator.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.weighted_shell_coefficient` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.weighted_shell_coefficient (ds : List ℕ) (base n : ℕ) (hds : ∀ d ∈ ds, 0 < d) :
  ↑(OpenMath.A299896.ChartCount.shell ds base n) =
    (PowerSeries.coeff n) (PowerSeries.X ^ base * OpenMath.A299896.GeneratingFunction.geometricProduct ds)
```

- `OpenMath.A299896.ChartAssembly.base_polynomial` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.base_polynomial.{u_1} {A : Type u_1} [Fintype A]
  (gs : List OpenMath.A299896.GeneratingFunction.Group) (label : A → Fin gs.length) (base : A → ℕ)
  (h : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card)
  (j : Fin gs.length) :
  OpenMath.A299896.GeneratingFunction.poly (gs.get j).2 = ∑ a with label a = j, PowerSeries.X ^ base a
```

- `OpenMath.A299896.ChartAssembly.sum_by_histogram` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.sum_by_histogram.{u_1} {A : Type u_1} [Fintype A]
  (gs : List OpenMath.A299896.GeneratingFunction.Group) (label : A → Fin gs.length) (base : A → ℕ)
  (h : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card) :
  ∑ a, PowerSeries.X ^ base a * OpenMath.A299896.GeneratingFunction.geometricProduct (gs.get (label a)).1 =
    OpenMath.A299896.GeneratingFunction.series gs
```

- `OpenMath.A299896.ChartAssembly.sphere_series_of_histogram` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.sphere_series_of_histogram.{u_1, u_2} {A : Type u_1} {V : Type u_2} [Fintype A]
  (G : SimpleGraph V) (root : V) (gs : List OpenMath.A299896.GeneratingFunction.Group) (label : A → Fin gs.length)
  (base : A → ℕ) (e : V ≃ (a : A) × (Fin (gs.get (label a)).1.length → ℕ))
  (hpos : ∀ (a : A), ∀ d ∈ (gs.get (label a)).1, 0 < d)
  (hdist :
    ∀ (x : V),
      G.edist root x = ↑(base (e x).fst + OpenMath.A299896.ChartCount.weight (gs.get (label (e x).fst)).1 (e x).snd))
  (hcount : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card) :
  (PowerSeries.mk fun n => ↑{x | G.edist root x = ↑n}.ncard) = OpenMath.A299896.GeneratingFunction.series gs
```

- `OpenMath.A299896.ChartAssembly.histogram_weights_positive
` · line 493 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.histogram_weights_positive
  (j : Fin OpenMath.A299896.GeneratingFunction.histogramGroups.length) (d : ℕ)
  (hd : d ∈ (OpenMath.A299896.GeneratingFunction.histogramGroups.get j).1) : 0 < d
```

- `OpenMath.A299896.ChartAssembly.recurrence_of_distance_charts` · line 502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.recurrence_of_distance_charts.{u_1} {A : Type u_1} [Fintype A]
  (label : A → Fin OpenMath.A299896.GeneratingFunction.histogramGroups.length) (base : A → ℕ)
  (e :
    OMA.S_oeis_a299896.Vertex ≃
      (a : A) × (Fin (OpenMath.A299896.GeneratingFunction.histogramGroups.get (label a)).1.length → ℕ))
  (hdist :
    ∀ (v : OMA.S_oeis_a299896.Vertex),
      OMA.S_oeis_a299896.bar.edist OMA.S_oeis_a299896.origin v =
        ↑(base (e v).fst +
            OpenMath.A299896.ChartCount.weight
              (OpenMath.A299896.GeneratingFunction.histogramGroups.get (label (e v).fst)).1 (e v).snd))
  (hcount :
    ∀ (j : Fin OpenMath.A299896.GeneratingFunction.histogramGroups.length) (d : ℕ),
      (OpenMath.A299896.GeneratingFunction.histogramGroups.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card)
  (n : ℕ) :
  ∑ j ∈ Finset.range (n + 1), OMA.S_oeis_a299896.denominator.getD j 0 * ↑(OMA.S_oeis_a299896.coordination (n - j)) =
    OMA.S_oeis_a299896.numerator.getD n 0
```

### [`LongestList.lean`](lean/LongestList.lean)

**verified (not standalone, imports `Cached.lean`).**

No named theorems or lemmas found.

### [`Normalized.lean`](lean/Normalized.lean)

**verified (not standalone, imports `Cached.lean`).**

- `Normalized.withNat_eq` · line 16 · verified · axioms none

```lean
Normalized.withNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : Normalized.withNat n f = f n
```

- `Normalized.withInt_eq` · line 17 · verified · axioms `propext`

```lean
Normalized.withInt_eq {α : Type} (n : ℤ) (f : ℤ → α) : Normalized.withInt n f = f n
```

- `Normalized.withVec_eq` · line 18 · verified · axioms `Quot.sound`, `propext`

```lean
Normalized.withVec_eq {α : Type} (p : Vec) (f : Vec → α) : Normalized.withVec p f = f p
```

- `Normalized.check_eq` · line 73 · verified · axioms `Quot.sound`, `propext`

```lean
Normalized.check_eq (p : Vec) : Normalized.check p = check p
```

### [`NormalizedStrict.lean`](lean/NormalizedStrict.lean)

**verified (not standalone, imports `Cached.lean`).**

- `Normalized.withNat_eq` · line 14 · verified · axioms none

```lean
Normalized.withNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : Normalized.withNat n f = f n
```

- `Normalized.withInt_eq` · line 15 · verified · axioms `propext`

```lean
Normalized.withInt_eq {α : Type} (n : ℤ) (f : ℤ → α) : Normalized.withInt n f = f n
```

- `Normalized.withVec_eq` · line 16 · verified · axioms `Quot.sound`, `propext`

```lean
Normalized.withVec_eq {α : Type} (p : Vec) (f : Vec → α) : Normalized.withVec p f = f p
```

- `Normalized.check_eq` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
Normalized.check_eq (p : Vec) : Normalized.check p = check p
```

### [`Prefix.lean`](lean/Prefix.lean)

**verified.**

- `OpenMath.A299896.ChartCount.finiteShell` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
  Finite { k // base + OpenMath.A299896.ChartCount.weight ds k = n }
```

- `OpenMath.A299896.ChartCount.ncard_sphere` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.ncard_sphere.{u_1, u_2} {A : Type u_1} {V : Type u_2} (ds : A → List ℕ) (base : A → ℕ)
  [Fintype A] (e : V ≃ (a : A) × (Fin (ds a).length → ℕ)) (distance : V → ℕ) (hpos : ∀ (a : A), ∀ d ∈ ds a, 0 < d)
  (h : ∀ (x : V), distance x = base (e x).fst + OpenMath.A299896.ChartCount.weight (ds (e x).fst) (e x).snd) (n : ℕ) :
  {x | distance x = n}.ncard = ∑ a, OpenMath.A299896.ChartCount.shell (ds a) (base a) n
```

- `OpenMath.A299896.ChartCount.ncard_edist` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.ncard_edist.{u_1, u_2} {A : Type u_1} {V : Type u_2} (ds : A → List ℕ) (base : A → ℕ)
  [Fintype A] (G : SimpleGraph V) (root : V) (e : V ≃ (a : A) × (Fin (ds a).length → ℕ))
  (hpos : ∀ (a : A), ∀ d ∈ ds a, 0 < d)
  (h : ∀ (x : V), G.edist root x = ↑(base (e x).fst + OpenMath.A299896.ChartCount.weight (ds (e x).fst) (e x).snd))
  (n : ℕ) : {x | G.edist root x = ↑n}.ncard = ∑ a, OpenMath.A299896.ChartCount.shell (ds a) (base a) n
```

- `OpenMath.A299896.ChartCount.sum_by_class` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.sum_by_class.{u_1, u_3} {A : Type u_1} {B : Type u_3} [Fintype A] [Fintype B]
  [DecidableEq B] (label : A → B) (f : B → ℕ) : ∑ a, f (label a) = ∑ b, {a | label a = b}.card * f b
```

- `OpenMath.A299896.GeneratingFunction.coeff_poly` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.coeff_poly (p : List ℤ) (n : ℕ) :
  (PowerSeries.coeff n) (OpenMath.A299896.GeneratingFunction.poly p) = p.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.poly_add` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_add (p q : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (OpenMath.A299896.GeneratingFunction.add p q) =
    OpenMath.A299896.GeneratingFunction.poly p + OpenMath.A299896.GeneratingFunction.poly q
```

- `OpenMath.A299896.GeneratingFunction.poly_scale` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_scale (c : ℤ) (p : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (List.map (fun x => c * x) p) =
    PowerSeries.C c * OpenMath.A299896.GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_mul` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_mul (p q : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (OpenMath.A299896.GeneratingFunction.mul p q) =
    OpenMath.A299896.GeneratingFunction.poly p * OpenMath.A299896.GeneratingFunction.poly q
```

- `OpenMath.A299896.GeneratingFunction.poly_shift` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_shift (d : ℕ) (p : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (List.replicate d 0 ++ p) =
    PowerSeries.X ^ d * OpenMath.A299896.GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_difference` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_difference (d : ℕ) (p : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (OpenMath.A299896.GeneratingFunction.difference d p) =
    (1 - PowerSeries.X ^ d) * OpenMath.A299896.GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_factors` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_factors (ds : List ℕ) (p : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (OpenMath.A299896.GeneratingFunction.applyFactors ds p) =
    OpenMath.A299896.GeneratingFunction.factors ds * OpenMath.A299896.GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_trim` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_trim (p : List ℤ) :
  OpenMath.A299896.GeneratingFunction.poly (OpenMath.A299896.GeneratingFunction.trim p) =
    OpenMath.A299896.GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.coefficients_of_series` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
  (h : OpenMath.A299896.GeneratingFunction.poly q * PowerSeries.mk a = OpenMath.A299896.GeneratingFunction.poly p)
  (n : ℕ) : ∑ j ∈ Finset.range (n + 1), q.getD j 0 * a (n - j) = p.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.geometric_identity` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.geometric_identity (d : ℕ) (hd : 0 < d) :
  (1 - PowerSeries.X ^ d) * OpenMath.A299896.GeneratingFunction.geometric d = 1
```

- `OpenMath.A299896.GeneratingFunction.cancel_geometric` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
  OpenMath.A299896.GeneratingFunction.factors ds * OpenMath.A299896.GeneratingFunction.geometricProduct ds = 1
```

- `OpenMath.A299896.GeneratingFunction.clear_groups` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.clear_groups (gs : List OpenMath.A299896.GeneratingFunction.Group)
  (hs :
    ∀ g ∈ gs,
      (g.1 ++ OpenMath.A299896.GeneratingFunction.complement g.1).Perm OpenMath.A299896.GeneratingFunction.allLengths ∧
        ∀ d ∈ g.1, 0 < d) :
  OpenMath.A299896.GeneratingFunction.factors OpenMath.A299896.GeneratingFunction.allLengths *
      OpenMath.A299896.GeneratingFunction.series gs =
    OpenMath.A299896.GeneratingFunction.poly (OpenMath.A299896.GeneratingFunction.cleared gs)
```

- `OpenMath.A299896.GeneratingFunction.lengths_valid` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.lengths_valid (g : OpenMath.A299896.GeneratingFunction.Group) :
  g ∈ OpenMath.A299896.GeneratingFunction.histogramGroups →
    (g.1 ++ OpenMath.A299896.GeneratingFunction.complement g.1).Perm OpenMath.A299896.GeneratingFunction.allLengths ∧
      ∀ d ∈ g.1, 0 < d
```

- `OpenMath.A299896.GeneratingFunction.check_denominator` · line 332 · verified · axioms none

```lean
OpenMath.A299896.GeneratingFunction.check_denominator :
  OpenMath.A299896.GeneratingFunction.trim
      (OpenMath.A299896.GeneratingFunction.mul OpenMath.A299896.GeneratingFunction.multiplier
        OMA.S_oeis_a299896.denominator) =
    OpenMath.A299896.GeneratingFunction.trim
      (OpenMath.A299896.GeneratingFunction.applyFactors OpenMath.A299896.GeneratingFunction.allLengths [1])
```

- `OpenMath.A299896.GeneratingFunction.check_numerator` · line 336 · verified · axioms none

```lean
OpenMath.A299896.GeneratingFunction.check_numerator :
  OpenMath.A299896.GeneratingFunction.trim
      (OpenMath.A299896.GeneratingFunction.cleared OpenMath.A299896.GeneratingFunction.histogramGroups) =
    OpenMath.A299896.GeneratingFunction.trim
      (OpenMath.A299896.GeneratingFunction.mul OpenMath.A299896.GeneratingFunction.multiplier
        OMA.S_oeis_a299896.numerator)
```

- `OpenMath.A299896.GeneratingFunction.histogram_identity` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.histogram_identity :
  OpenMath.A299896.GeneratingFunction.poly OMA.S_oeis_a299896.denominator *
      OpenMath.A299896.GeneratingFunction.series OpenMath.A299896.GeneratingFunction.histogramGroups =
    OpenMath.A299896.GeneratingFunction.poly OMA.S_oeis_a299896.numerator
```

- `OpenMath.A299896.GeneratingFunction.shell_recurrence_of_histogram` · line 357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.shell_recurrence_of_histogram
  (h :
    (PowerSeries.mk fun n => ↑(OMA.S_oeis_a299896.coordination n)) =
      OpenMath.A299896.GeneratingFunction.series OpenMath.A299896.GeneratingFunction.histogramGroups)
  (n : ℕ) :
  ∑ j ∈ Finset.range (n + 1), OMA.S_oeis_a299896.denominator.getD j 0 * ↑(OMA.S_oeis_a299896.coordination (n - j)) =
    OMA.S_oeis_a299896.numerator.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.weighted_shell_coefficient` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.weighted_shell_coefficient (ds : List ℕ) (base n : ℕ) (hds : ∀ d ∈ ds, 0 < d) :
  ↑(OpenMath.A299896.ChartCount.shell ds base n) =
    (PowerSeries.coeff n) (PowerSeries.X ^ base * OpenMath.A299896.GeneratingFunction.geometricProduct ds)
```

- `OpenMath.A299896.ChartAssembly.base_polynomial` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.base_polynomial.{u_1} {A : Type u_1} [Fintype A]
  (gs : List OpenMath.A299896.GeneratingFunction.Group) (label : A → Fin gs.length) (base : A → ℕ)
  (h : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card)
  (j : Fin gs.length) :
  OpenMath.A299896.GeneratingFunction.poly (gs.get j).2 = ∑ a with label a = j, PowerSeries.X ^ base a
```

- `OpenMath.A299896.ChartAssembly.sum_by_histogram` · line 460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.sum_by_histogram.{u_1} {A : Type u_1} [Fintype A]
  (gs : List OpenMath.A299896.GeneratingFunction.Group) (label : A → Fin gs.length) (base : A → ℕ)
  (h : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card) :
  ∑ a, PowerSeries.X ^ base a * OpenMath.A299896.GeneratingFunction.geometricProduct (gs.get (label a)).1 =
    OpenMath.A299896.GeneratingFunction.series gs
```

- `OpenMath.A299896.ChartAssembly.sphere_series_of_histogram` · line 480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.sphere_series_of_histogram.{u_1, u_2} {A : Type u_1} {V : Type u_2} [Fintype A]
  (G : SimpleGraph V) (root : V) (gs : List OpenMath.A299896.GeneratingFunction.Group) (label : A → Fin gs.length)
  (base : A → ℕ) (e : V ≃ (a : A) × (Fin (gs.get (label a)).1.length → ℕ))
  (hpos : ∀ (a : A), ∀ d ∈ (gs.get (label a)).1, 0 < d)
  (hdist :
    ∀ (x : V),
      G.edist root x = ↑(base (e x).fst + OpenMath.A299896.ChartCount.weight (gs.get (label (e x).fst)).1 (e x).snd))
  (hcount : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card) :
  (PowerSeries.mk fun n => ↑{x | G.edist root x = ↑n}.ncard) = OpenMath.A299896.GeneratingFunction.series gs
```

- `OpenMath.A299896.ChartAssembly.histogram_weights_positive
` · line 496 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.histogram_weights_positive
  (j : Fin OpenMath.A299896.GeneratingFunction.histogramGroups.length) (d : ℕ)
  (hd : d ∈ (OpenMath.A299896.GeneratingFunction.histogramGroups.get j).1) : 0 < d
```

- `OpenMath.A299896.ChartAssembly.recurrence_of_distance_charts` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.recurrence_of_distance_charts.{u_1} {A : Type u_1} [Fintype A]
  (label : A → Fin OpenMath.A299896.GeneratingFunction.histogramGroups.length) (base : A → ℕ)
  (e :
    OMA.S_oeis_a299896.Vertex ≃
      (a : A) × (Fin (OpenMath.A299896.GeneratingFunction.histogramGroups.get (label a)).1.length → ℕ))
  (hdist :
    ∀ (v : OMA.S_oeis_a299896.Vertex),
      OMA.S_oeis_a299896.bar.edist OMA.S_oeis_a299896.origin v =
        ↑(base (e v).fst +
            OpenMath.A299896.ChartCount.weight
              (OpenMath.A299896.GeneratingFunction.histogramGroups.get (label (e v).fst)).1 (e v).snd))
  (hcount :
    ∀ (j : Fin OpenMath.A299896.GeneratingFunction.histogramGroups.length) (d : ℕ),
      (OpenMath.A299896.GeneratingFunction.histogramGroups.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card)
  (n : ℕ) :
  ∑ j ∈ Finset.range (n + 1), OMA.S_oeis_a299896.denominator.getD j 0 * ↑(OMA.S_oeis_a299896.coordination (n - j)) =
    OMA.S_oeis_a299896.numerator.getD n 0
```

- `OpenMath.A299896.ConeRows.inactive` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.inactive.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (self : OpenMath.A299896.ConeRows I C P) (c : C) (i : I) :
  i ∉ self.active c → self.row c i = 0
```

- `OpenMath.A299896.ConeRows.dual` · line 533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.dual.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I] [DecidableEq I]
  [AddCommGroup P] (self : OpenMath.A299896.ConeRows I C P) (c : C) (i : I) :
  i ∈ self.active c → ∀ (j : I), (self.row c j) (self.ray i) = if i = j then 1 else 0
```

- `OpenMath.A299896.ConeRows.covers` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.covers.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (self : OpenMath.A299896.ConeRows I C P) (p : P) (i : I) :
  0 ≤ (self.row (self.chart p) i) p
```

- `OpenMath.A299896.RationalFan.agree` · line 539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.RationalFan.agree.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (self : OpenMath.A299896.RationalFan I C P) (c d : C) (p : P) :
  (∀ (i : I), 0 ≤ (self.row c i) p) → (∀ (i : I), 0 ≤ (self.row d i) p) → ∀ (i : I), (self.row c i) p = (self.row d i) p
```

- `OpenMath.A299896.ConeRows.lattice3_ext` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.lattice3_ext {f g : OpenMath.A299896.ConeRows.Lattice3 →+ ℚ}
  (h : ∀ (j : Fin 3), f (OpenMath.A299896.ConeRows.axis j) = g (OpenMath.A299896.ConeRows.axis j))
  (p : OpenMath.A299896.ConeRows.Lattice3) : f p = g p
```

- `OpenMath.A299896.ConeRows.rowExpansion_of_axes` · line 566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.rowExpansion_of_axes.{u_1, u_2} {I : Type u_1} {C : Type u_2} [Fintype I] [DecidableEq I]
  (F : OpenMath.A299896.ConeRows I C OpenMath.A299896.ConeRows.Lattice3)
  (check :
    ∀ (c d : C) (i : I) (a : Fin 3),
      (F.row d i) (OpenMath.A299896.ConeRows.axis a) =
        ∑ j ∈ F.active c, (F.row c j) (OpenMath.A299896.ConeRows.axis a) * (F.row d i) (F.ray j)) :
  F.RowExpansion
```

- `OpenMath.A299896.ConeRows.eval_on_axes` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.eval_on_axes (f : OpenMath.A299896.ConeRows.Lattice3 →+ ℚ)
  (p : OpenMath.A299896.ConeRows.Lattice3) :
  f p = ∑ k, OpenMath.A299896.ConeRows.entry k p * f (OpenMath.A299896.ConeRows.axis k)
```

- `OpenMath.A299896.ConeRows.rowExpansion_of_inverse` · line 592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.rowExpansion_of_inverse.{u_1, u_2} {I : Type u_1} {C : Type u_2} [Fintype I] [DecidableEq I]
  (F : OpenMath.A299896.ConeRows I C OpenMath.A299896.ConeRows.Lattice3)
  (check :
    ∀ (c : C) (a k : Fin 3),
      OpenMath.A299896.ConeRows.entry k (OpenMath.A299896.ConeRows.axis a) =
        ∑ j ∈ F.active c,
          (F.row c j) (OpenMath.A299896.ConeRows.axis a) * OpenMath.A299896.ConeRows.entry k (F.ray j)) :
  F.RowExpansion
```

- `OpenMath.A299896.ConeRows.sandwiches_of_active` · line 618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.sandwiches_of_active.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : OpenMath.A299896.ConeRows I C P)
  (check :
    ∀ (c : C),
      ∀ i ∈ F.active c,
        ∀ (d : C),
          ∃ k,
            (∀ j ∈ F.active c, (if j = i then 1 else 0) ≤ (F.row k i) (F.ray j)) ∧
              ∀ j ∈ F.active d, (F.row k i) (F.ray j) ≤ if j = i then 1 else 0) :
  F.Sandwiches
```

- `OpenMath.A299896.ConeRows.compare_on_cone` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.compare_on_cone.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : OpenMath.A299896.ConeRows I C P) (expand : F.RowExpansion) {c d k : C} {i : I}
  {p : P} (hp : ∀ (j : I), 0 ≤ (F.row c j) p) (hr : ∀ j ∈ F.active c, (F.row d i) (F.ray j) ≤ (F.row k i) (F.ray j)) :
  (F.row d i) p ≤ (F.row k i) p
```

- `OpenMath.A299896.ConeRows.sandwich_endpoints` · line 643 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.sandwich_endpoints.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : OpenMath.A299896.ConeRows I C P) (expand : F.RowExpansion) (sand : F.Sandwiches)
  {c d : C} {p q : P} (hp : ∀ (j : I), 0 ≤ (F.row c j) p) (hq : ∀ (j : I), 0 ≤ (F.row d j) q) (i : I) :
  ∃ k, (F.row c i) p ≤ (F.row k i) p ∧ (F.row k i) q ≤ (F.row d i) q
```

- `OpenMath.A299896.ConeRows.edge_drop_le` · line 660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.edge_drop_le.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : OpenMath.A299896.ConeRows I C P) (expand : F.RowExpansion) (sand : F.Sandwiches)
  (p q : P) (i : I) (δ : ℚ) (grad : ∀ (k : C), (F.row k i) (p - q) ≤ δ) :
  (F.row (F.chart p) i) p - (F.row (F.chart q) i) q ≤ δ
```

- `OpenMath.A299896.RationalFan.coord_eq_row` · line 676 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.RationalFan.coord_eq_row.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : OpenMath.A299896.RationalFan I C P) {c : C} {p : P}
  (hin : ∀ (j : I), 0 ≤ (F.row c j) p) (i : I) : F.coord p i = (F.row c i) p
```

- `OpenMath.A299896.RationalFan.coord_zero` · line 679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.RationalFan.coord_zero.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : OpenMath.A299896.RationalFan I C P) (i : I) : F.coord 0 i = 0
```

- `OpenMath.A299896.BarHistogram.size_bound
` · line 5189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.size_bound
  {F : OpenMath.A299896.RationalFan (Fin 66) (Fin 128) OpenMath.A299896.BarData.Vec}
  (M : OpenMath.A299896.BarData.ChartModel F) [Fintype F.AnchorCell] :
  Fintype.card OpenMath.A299896.BarHistogram.Address < 2 ^ 23
```

97 more declarations are in [`Prefix.lean`](lean/Prefix.lean).

### [`SparseAllLedger.lean`](lean/SparseAllLedger.lean)

**verified (not standalone, imports `Prefix.lean`).**

- `OpenMath.A299896.BarHistogram.ledger_eq_mask` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.ledger_eq_mask (c : Fin 128) :
  OpenMath.A299896.BarHistogram.ledger c =
    OpenMath.A299896.BarHistogram.maskLedger OpenMath.A299896.BarHistogram.residueMasks[↑c]! c
```

- `OpenMath.A299896.BarHistogram.mask0` · line 19 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.mask0 (c : Fin 128) :
  OpenMath.A299896.BarHistogram.maskLedger 1 c =
    OpenMath.A299896.BarHistogram.fromCodes c OpenMath.A299896.BarHistogram.codes0
```

- `OpenMath.A299896.BarHistogram.mask1` · line 22 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.mask1 (c : Fin 128) :
  OpenMath.A299896.BarHistogram.maskLedger 4398046511105 c =
    OpenMath.A299896.BarHistogram.fromCodes c OpenMath.A299896.BarHistogram.codes1
```

- `OpenMath.A299896.BarHistogram.mask2` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.mask2 (c : Fin 128) :
  OpenMath.A299896.BarHistogram.maskLedger 1116691497985 c =
    OpenMath.A299896.BarHistogram.fromCodes c OpenMath.A299896.BarHistogram.codes2
```

- `OpenMath.A299896.BarHistogram.mask3` · line 28 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.mask3 (c : Fin 128) :
  OpenMath.A299896.BarHistogram.maskLedger 144115205389942785 c =
    OpenMath.A299896.BarHistogram.fromCodes c OpenMath.A299896.BarHistogram.codes3
```

- `OpenMath.A299896.BarHistogram.mask4` · line 31 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.mask4 (c : Fin 128) :
  OpenMath.A299896.BarHistogram.maskLedger 18015499094851585 c =
    OpenMath.A299896.BarHistogram.fromCodes c OpenMath.A299896.BarHistogram.codes4
```

- `OpenMath.A299896.BarHistogram.mask5` · line 34 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.mask5 (c : Fin 128) :
  OpenMath.A299896.BarHistogram.maskLedger 17179869185 c =
    OpenMath.A299896.BarHistogram.fromCodes c OpenMath.A299896.BarHistogram.codes5
```

- `OpenMath.A299896.BarHistogram.mask6` · line 37 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.mask6 (c : Fin 128) :
  OpenMath.A299896.BarHistogram.maskLedger 1099511627777 c =
    OpenMath.A299896.BarHistogram.fromCodes c OpenMath.A299896.BarHistogram.codes6
```

- `OpenMath.A299896.BarHistogram.sparseLedger_eq` · line 48 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.sparseLedger_eq (c : Fin 128) :
  OpenMath.A299896.BarHistogram.sparseLedger c = OpenMath.A299896.BarHistogram.ledger c
```

### [`SparseLedger.lean`](lean/SparseLedger.lean)

**verified (not standalone, imports `Prefix.lean`).**

- `OpenMath.A299896.BarHistogram.ledger_eq_mask` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.ledger_eq_mask (c : Fin 128) :
  OpenMath.A299896.BarHistogram.ledger c =
    OpenMath.A299896.BarHistogram.maskLedger OpenMath.A299896.BarHistogram.residueMasks[↑c]! c
```

- `OpenMath.A299896.BarHistogram.mask_one` · line 18 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.mask_one (c : Fin 128) :
  OpenMath.A299896.BarHistogram.maskLedger 1 c = OpenMath.A299896.BarHistogram.smallLedger c
```

- `OpenMath.A299896.BarHistogram.sparseLedger_eq` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarHistogram.sparseLedger_eq (c : Fin 128) :
  OpenMath.A299896.BarHistogram.sparseLedger c = OpenMath.A299896.BarHistogram.ledger c
```

### [`Tail.lean`](lean/Tail.lean)

**verified (not standalone, imports `Prefix.lean`).**

- `OpenMath.A299896.CoreScan.checkConeAt_point` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.CoreScan.checkConeAt_point {bound : ℕ} {ok : OpenMath.A299896.BarData.Vec → Bool} {c : Fin 128}
  (h : OpenMath.A299896.CoreScan.checkConeAt bound ok c = true) {r₀ r₁ r₂ m₀ m₁ m₂ : ℕ} (h₀ : r₀ < 4) (h₁ : r₁ < 4)
  (h₂ : r₂ < 4) (hd : OpenMath.A299896.CoreScan.divisible4 (OpenMath.A299896.CoreScan.coeffPoint c r₀ r₁ r₂) = true)
  (hm₀ : m₀ < OpenMath.A299896.CoreScan.widthAt bound c 0 r₀)
  (hm₁ : m₁ < OpenMath.A299896.CoreScan.widthAt bound c 1 r₁)
  (hm₂ : m₂ < OpenMath.A299896.CoreScan.widthAt bound c 2 r₂)
  (hc : OpenMath.A299896.FastChart.locate (OpenMath.A299896.CoreScan.point c r₀ r₁ r₂ m₀ m₁ m₂) = c) :
  ok (OpenMath.A299896.CoreScan.point c r₀ r₁ r₂ m₀ m₁ m₂) = true
```

- `OpenMath.A299896.CoreScan.checkCone_point` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.CoreScan.checkCone_point {ok : OpenMath.A299896.BarData.Vec → Bool} {c : Fin 128}
  (h : OpenMath.A299896.CoreScan.checkCone ok c = true) {r₀ r₁ r₂ m₀ m₁ m₂ : ℕ} (h₀ : r₀ < 4) (h₁ : r₁ < 4)
  (h₂ : r₂ < 4) (hd : OpenMath.A299896.CoreScan.divisible4 (OpenMath.A299896.CoreScan.coeffPoint c r₀ r₁ r₂) = true)
  (hm₀ : m₀ < OpenMath.A299896.CoreScan.width c 0 r₀) (hm₁ : m₁ < OpenMath.A299896.CoreScan.width c 1 r₁)
  (hm₂ : m₂ < OpenMath.A299896.CoreScan.width c 2 r₂)
  (hc : OpenMath.A299896.FastChart.locate (OpenMath.A299896.CoreScan.point c r₀ r₁ r₂ m₀ m₁ m₂) = c) :
  ok (OpenMath.A299896.CoreScan.point c r₀ r₁ r₂ m₀ m₁ m₂) = true
```

- `OpenMath.A299896.CoreScan.split_ray` · line 70 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.CoreScan.split_ray (v : OpenMath.A299896.BarData.Vec) {z : ℤ} (hz : 0 ≤ z) :
  z • v =
    OpenMath.A299896.BarData.shiftVector v (z.toNat % 4) + 4 • OpenMath.A299896.BarData.shiftVector v (z.toNat / 4)
```

- `OpenMath.A299896.CoreScan.split_width` · line 78 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.CoreScan.split_width {z : ℤ} {d B : ℕ} (ub : z ≤ 4 * (↑B + ↑d)) :
  z.toNat / 4 < B + 1 + d - if z.toNat % 4 = 0 then 0 else 1
```

- `OpenMath.A299896.CoreScan.divide_remainder` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.CoreScan.divide_remainder {p a b : OpenMath.A299896.BarData.Vec} (h : 4 • p = a + 4 • b) :
  OpenMath.A299896.CoreScan.divisible4 a = true ∧ OpenMath.A299896.CoreScan.divide4 a + b = p
```

- `OpenMath.A299896.CoreScan.core_indicesAt` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.CoreScan.core_indicesAt (B : ℕ) {p : OpenMath.A299896.BarData.Vec} {c : Fin 128}
  (hc : OpenMath.A299896.BarData.hasPoint c p = true)
  (bound :
    ∀ (j : Fin 3),
      OpenMath.A299896.BarData.dot (OpenMath.A299896.BarData.row4 c j) p ≤
        4 * (↑B + ↑(OpenMath.A299896.BarData.variation (OpenMath.A299896.BarData.activeRay c j)))) :
  ∃ r₀ r₁ r₂ m₀ m₁ m₂,
    r₀ < 4 ∧
      r₁ < 4 ∧
        r₂ < 4 ∧
          OpenMath.A299896.CoreScan.divisible4 (OpenMath.A299896.CoreScan.coeffPoint c r₀ r₁ r₂) = true ∧
            m₀ < OpenMath.A299896.CoreScan.widthAt B c 0 r₀ ∧
              m₁ < OpenMath.A299896.CoreScan.widthAt B c 1 r₁ ∧
                m₂ < OpenMath.A299896.CoreScan.widthAt B c 2 r₂ ∧
                  OpenMath.A299896.CoreScan.point c r₀ r₁ r₂ m₀ m₁ m₂ = p
```

- `OpenMath.A299896.CoreScan.core_indices` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.CoreScan.core_indices {p : OpenMath.A299896.BarData.Vec} {c : Fin 128}
  (hc : OpenMath.A299896.BarData.hasPoint c p = true) (inside : (OpenMath.A299896.BarData.foldIn c p).2.2 = true) :
  ∃ r₀ r₁ r₂ m₀ m₁ m₂,
    r₀ < 4 ∧
      r₁ < 4 ∧
        r₂ < 4 ∧
          OpenMath.A299896.CoreScan.divisible4 (OpenMath.A299896.CoreScan.coeffPoint c r₀ r₁ r₂) = true ∧
            m₀ < OpenMath.A299896.CoreScan.width c 0 r₀ ∧
              m₁ < OpenMath.A299896.CoreScan.width c 1 r₁ ∧
                m₂ < OpenMath.A299896.CoreScan.width c 2 r₂ ∧ OpenMath.A299896.CoreScan.point c r₀ r₁ r₂ m₀ m₁ m₂ = p
```

- `OpenMath.A299896.CoreScan.core_checked_of_cones` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.CoreScan.core_checked_of_cones
  {F : OpenMath.A299896.RationalFan (Fin 66) (Fin 128) OpenMath.A299896.BarData.Vec}
  (M : OpenMath.A299896.BarData.ChartModel F) (ok : OpenMath.A299896.BarData.Vec → Bool)
  (scan : ∀ (c : Fin 128), OpenMath.A299896.CoreScan.checkCone ok c = true) (p : OpenMath.A299896.BarData.Vec)
  (inside : (OpenMath.A299896.BarData.fold p).2.2 = true) : ok p = true
```

- `OpenMath.A299896.CoreScan.core_checked_of_conesAt` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.CoreScan.core_checked_of_conesAt
  {F : OpenMath.A299896.RationalFan (Fin 66) (Fin 128) OpenMath.A299896.BarData.Vec}
  (M : OpenMath.A299896.BarData.ChartModel F) (B : ℕ) (ok : OpenMath.A299896.BarData.Vec → Bool)
  (scan : ∀ (c : Fin 128), OpenMath.A299896.CoreScan.checkConeAt B ok c = true) (p : OpenMath.A299896.BarData.Vec)
  (inside : F.coreAt B (fun i => ↑(OpenMath.A299896.BarData.variation i)) p) : ok p = true
```

- `OpenMath.A299896.BarData.incident_checked` · line 425 · verified · axioms `propext`

```lean
OpenMath.A299896.BarData.incident_checked (c : Fin 128) (t : Fin 3) :
  (OpenMath.A299896.BarData.incident (OpenMath.A299896.BarData.activeRay c t)).testBit ↑c = true
```

- `OpenMath.A299896.BarData.cover_checked` · line 429 · verified · axioms `propext`

```lean
OpenMath.A299896.BarData.cover_checked (c : Fin 128) (j : Fin 3) :
  OpenMath.A299896.BarData.coverUnion (OpenMath.A299896.BarData.candidates c j) = 2 ^ 128 - 1
```

- `OpenMath.A299896.BarData.sources_checked` · line 440 · verified · axioms `propext`

```lean
OpenMath.A299896.BarData.sources_checked (c : Fin 128) (j : Fin 3) :
  ((OpenMath.A299896.BarData.candidates c j).all fun g => decide (OpenMath.A299896.BarData.majorizes c j g)) = true
```

- `OpenMath.A299896.BarData.targets_checked` · line 445 · verified · axioms `propext`

```lean
OpenMath.A299896.BarData.targets_checked (g : OpenMath.A299896.BarData.Form) (b : Fin 66) :
  OpenMath.A299896.BarData.cover g &&& OpenMath.A299896.BarData.incident b = 0 ∨
    OpenMath.A299896.BarData.dot
        (OpenMath.A299896.BarData.extRow4 (OpenMath.A299896.BarData.owner g) (OpenMath.A299896.BarData.formRay g))
        (OpenMath.A299896.BarData.ray b) ≤
      OpenMath.A299896.BarData.low4 b (OpenMath.A299896.BarData.formRay g)
```

- `OpenMath.A299896.BarData.choose_cover` · line 449 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarData.choose_cover (forms : List OpenMath.A299896.BarData.Form) (d : Fin 128)
  (h : (OpenMath.A299896.BarData.coverUnion forms).testBit ↑d = true) :
  ∃ g ∈ forms, (OpenMath.A299896.BarData.cover g).testBit ↑d = true
```

- `OpenMath.A299896.BarData.integral_sandwich` · line 461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarData.integral_sandwich (c : Fin 128) (j : Fin 3) (d : Fin 128) :
  ∃ k,
    (∀ (t : Fin 3),
        OpenMath.A299896.BarData.low4 (OpenMath.A299896.BarData.activeRay c t)
            (OpenMath.A299896.BarData.activeRay c j) ≤
          OpenMath.A299896.BarData.dot (OpenMath.A299896.BarData.extRow4 k (OpenMath.A299896.BarData.activeRay c j))
            (OpenMath.A299896.BarData.ray (OpenMath.A299896.BarData.activeRay c t))) ∧
      ∀ (t : Fin 3),
        OpenMath.A299896.BarData.dot (OpenMath.A299896.BarData.extRow4 k (OpenMath.A299896.BarData.activeRay c j))
            (OpenMath.A299896.BarData.ray (OpenMath.A299896.BarData.activeRay d t)) ≤
          OpenMath.A299896.BarData.low4 (OpenMath.A299896.BarData.activeRay d t)
            (OpenMath.A299896.BarData.activeRay c j)
```

- `OpenMath.A299896.BarData.sandwiches` · line 478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarData.sandwiches : OpenMath.A299896.BarData.rows.Sandwiches
```

- `OpenMath.A299896.BarData.model` · line 507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarData.model : OpenMath.A299896.BarData.ChartModel OpenMath.A299896.BarData.fan
```

- `OpenMath.A299896.BarData.fold_eq_of_hasPoint` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarData.fold_eq_of_hasPoint {c : Fin 128} {p : OpenMath.A299896.BarData.Vec}
  (hc : OpenMath.A299896.BarData.hasPoint c p = true) :
  OpenMath.A299896.BarData.fold p = OpenMath.A299896.BarData.foldIn c p
```

- `OpenMath.A299896.BarTable.reverse_twice` · line 615 · verified · axioms `propext`

```lean
OpenMath.A299896.BarTable.reverse_twice (e : OpenMath.A299896.BarTable.Triple) :
  OpenMath.A299896.BarTable.reverse (OpenMath.A299896.BarTable.reverse e) = e
```

- `OpenMath.A299896.BarTable.mem_reversed` · line 618 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.mem_reversed (l : List OpenMath.A299896.BarTable.Triple)
  (e : OpenMath.A299896.BarTable.Triple) :
  e ∈ List.map OpenMath.A299896.BarTable.reverse l ↔ OpenMath.A299896.BarTable.reverse e ∈ l
```

- `OpenMath.A299896.BarTable.checked_directions` · line 632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.checked_directions :
  OpenMath.A299896.BarTable.packed.toFinset =
    (edgeOrbits ++ List.map OpenMath.A299896.BarTable.reverse edgeOrbits).toFinset
```

- `OpenMath.A299896.BarTable.checked_nonloops` · line 637 · verified · axioms `propext`

```lean
OpenMath.A299896.BarTable.checked_nonloops (s : Fin 48) (e : OpenMath.A299896.BarTable.Neighbor) :
  e ∈ OpenMath.A299896.BarTable.directions s → e.1 ≠ s
```

- `OpenMath.A299896.BarTable.mem_packed` · line 640 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.mem_packed (s t : Fin 48) (v : OpenMath.A299896.BarData.Vec) :
  (↑s + 1, ↑t + 1, v) ∈ OpenMath.A299896.BarTable.packed ↔ (t, v) ∈ OpenMath.A299896.BarTable.directions s
```

- `OpenMath.A299896.BarTable.adj_iff_direction` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.adj_iff_direction (x y : Vertex) :
  bar.Adj x y ↔ (y.1, y.2 - x.2) ∈ OpenMath.A299896.BarTable.directions x.1
```

- `OpenMath.A299896.BarTable.adj_iff_target` · line 673 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.adj_iff_target (x y : Vertex) :
  bar.Adj x y ↔ y ∈ List.map (OpenMath.A299896.BarTable.target x.2) (OpenMath.A299896.BarTable.directions x.1)
```

- `OpenMath.A299896.BarTable.shifts_checked` · line 693 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.shifts_checked (s : Fin 48) (e : OpenMath.A299896.BarTable.Neighbor) :
  e ∈ OpenMath.A299896.BarTable.directions s → e.2 ∈ OpenMath.A299896.BarTable.edgeShifts
```

- `OpenMath.A299896.BarTable.gradient_table` · line 700 · verified · axioms `propext`

```lean
OpenMath.A299896.BarTable.gradient_table (c : Fin 128) (j : Fin 3) (e : OpenMath.A299896.BarData.Vec) :
  e ∈ OpenMath.A299896.BarTable.edgeShifts →
    OpenMath.A299896.BarData.dot (OpenMath.A299896.BarData.row4 c j) e ≤
      4 * ↑(OpenMath.A299896.BarData.variation (OpenMath.A299896.BarData.activeRay c j))
```

- `OpenMath.A299896.BarTable.edge_displacement` · line 704 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.edge_displacement {x y : Vertex} (h : bar.Adj x y) :
  x.2 - y.2 ∈ OpenMath.A299896.BarTable.edgeShifts
```

- `OpenMath.A299896.le_walk_length_add.{u_1}` · line 717 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.le_walk_length_add.{u_1} {V : Type u_1} {G : SimpleGraph V} {D : V → ℕ}
  (edge : ∀ {u v : V}, G.Adj u v → D u ≤ D v + 1) {x y : V} (p : G.Walk x y) : D x ≤ p.length + D y
```

- `OpenMath.A299896.exists_walk_to_root_of_descent` · line 728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.exists_walk_to_root_of_descent.{u_1} {V : Type u_1} {G : SimpleGraph V} {root : V} {D : V → ℕ}
  (zero : D root = 0) (predecessor : ∀ (x : V), x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1) (x : V) : ∃ p, p.length = D x
```

- `OpenMath.A299896.edist_eq_of_bellman` · line 751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.edist_eq_of_bellman.{u_1} {V : Type u_1} {G : SimpleGraph V} {root : V} {D : V → ℕ} (zero : D root = 0)
  (edge : ∀ {u v : V}, G.Adj u v → D u ≤ D v + 1) (predecessor : ∀ (x : V), x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1)
  (x : V) : G.edist root x = ↑(D x)
```

- `OpenMath.A299896.dist_eq_of_bellman` · line 764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.dist_eq_of_bellman.{u_1} {V : Type u_1} {G : SimpleGraph V} {root : V} {D : V → ℕ} (zero : D root = 0)
  (edge : ∀ {u v : V}, G.Adj u v → D u ≤ D v + 1) (predecessor : ∀ (x : V), x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1)
  (x : V) : G.dist root x = D x
```

- `OpenMath.A299896.edist_eq_of_bellman_core` · line 779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.edist_eq_of_bellman_core.{u_1} {V : Type u_1} {G : SimpleGraph V} {root : V} {D : V → ℕ}
  (core : V → Prop) (rank : V → ℕ) (zero : D root = 0)
  (checked : ∀ (x : V), core x → OpenMath.A299896.BellmanAt G root D x)
  (reduce :
    ∀ (x : V),
      ¬core x →
        ∃ shift k,
          rank (shift x) < rank x ∧
            shift x ≠ root ∧
              D x = D (shift x) + k ∧
                (∀ (y : V), G.Adj x y ↔ G.Adj (shift x) (shift y)) ∧ ∀ (y : V), G.Adj x y → D y = D (shift y) + k)
  (x : V) : G.edist root x = ↑(D x)
```

- `OpenMath.A299896.BarTable.zero_of_local` · line 826 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.zero_of_local {x : Vertex} (he : x = OMA.S_oeis_a299896.origin)
  (h : OpenMath.A299896.BarTable.localOK x.2 x.1 = true) : OpenMath.A299896.BarTable.vertexValue x = 0
```

- `OpenMath.A299896.BarTable.bellmanAt_of_localOK` · line 834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.bellmanAt_of_localOK (x : Vertex) (h : OpenMath.A299896.BarTable.localOK x.2 x.1 = true) :
  OpenMath.A299896.BellmanAt bar OMA.S_oeis_a299896.origin OpenMath.A299896.BarTable.vertexValue x
```

- `OpenMath.A299896.BarTable.edist_eq_distance_of_coreAt` · line 870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.edist_eq_distance_of_coreAt
  (F : OpenMath.A299896.RationalFan (Fin 66) (Fin 128) OpenMath.A299896.BarData.Vec)
  (M : OpenMath.A299896.BarData.ChartModel F) (L : ℕ) (hL : 2 ≤ L)
  (variation_bound :
    ∀ (x y : Vertex),
      bar.Adj x y → ∀ (i : Fin 66), F.coord x.2 i - F.coord y.2 i ≤ ↑(OpenMath.A299896.BarData.variation i))
  (checked :
    ∀ (p : OpenMath.A299896.BarData.Vec),
      F.coreAt L (fun i => ↑(OpenMath.A299896.BarData.variation i)) p → OpenMath.A299896.BarTable.cellOK p = true)
  (x : Vertex) : bar.edist OMA.S_oeis_a299896.origin x = ↑(OpenMath.A299896.BarTable.distance x.2 x.1)
```

- `OpenMath.A299896.BarTable.edist_eq_distance_of_core` · line 899 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.edist_eq_distance_of_core
  (F : OpenMath.A299896.RationalFan (Fin 66) (Fin 128) OpenMath.A299896.BarData.Vec)
  (M : OpenMath.A299896.BarData.ChartModel F)
  (variation_bound :
    ∀ (x y : Vertex),
      bar.Adj x y → ∀ (i : Fin 66), F.coord x.2 i - F.coord y.2 i ≤ ↑(OpenMath.A299896.BarData.variation i))
  (checked :
    ∀ (p : OpenMath.A299896.BarData.Vec),
      (OpenMath.A299896.BarData.fold p).2.2 = true → OpenMath.A299896.BarTable.cellOK p = true)
  (x : Vertex) : bar.edist OMA.S_oeis_a299896.origin x = ↑(OpenMath.A299896.BarTable.distance x.2 x.1)
```

- `OpenMath.A299896.BarTable.edge_coordinate_drop` · line 913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.edge_coordinate_drop (x y : Vertex) (h : bar.Adj x y) (i : Fin 66) :
  OpenMath.A299896.BarData.fan.coord x.2 i - OpenMath.A299896.BarData.fan.coord y.2 i ≤
    ↑(OpenMath.A299896.BarData.variation i)
```

- `OpenMath.A299896.BarTable.edist_eq_distance` · line 928 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.BarTable.edist_eq_distance
  (checked :
    ∀ (p : OpenMath.A299896.BarData.Vec),
      (OpenMath.A299896.BarData.fold p).2.2 = true → OpenMath.A299896.BarTable.cellOK p = true)
  (x : Vertex) : bar.edist OMA.S_oeis_a299896.origin x = ↑(OpenMath.A299896.BarTable.distance x.2 x.1)
```

- `OpenMath.A299896.Quick.shifted_eq` · line 1235 · verified · axioms `propext`

```lean
OpenMath.A299896.Quick.shifted_eq (p e : OpenMath.A299896.BarData.Vec) : OpenMath.A299896.Quick.shifted p e = p + e
```

- `OpenMath.A299896.Quick.quickAt_eq
` · line 1249 · verified · axioms `propext`

```lean
OpenMath.A299896.Quick.quickAt_eq
  (hval :
    ∀ (p : OpenMath.A299896.BarData.Vec) (s : Fin 48),
      OpenMath.A299896.Quick.val (↑s) (OpenMath.A299896.Quick.row p) = OpenMath.A299896.BarTable.distance p s)
  (p : OpenMath.A299896.BarData.Vec) (s : Fin 48) :
  OpenMath.A299896.Quick.quickAt p s = OpenMath.A299896.BarTable.localOK p s
```

11 more declarations are in [`Tail.lean`](lean/Tail.lean).

### [`VerifiedConditional.lean`](lean/VerifiedConditional.lean)

**verified.**

- `OpenMath.A299896.ChartCount.finiteShell` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
  Finite { k // base + ChartCount.weight ds k = n }
```

- `OpenMath.A299896.ChartCount.ncard_sphere` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.ncard_sphere.{u_1, u_2} {A : Type u_1} {V : Type u_2} (ds : A → List ℕ) (base : A → ℕ)
  [Fintype A] (e : V ≃ (a : A) × (Fin (ds a).length → ℕ)) (distance : V → ℕ) (hpos : ∀ (a : A), ∀ d ∈ ds a, 0 < d)
  (h : ∀ (x : V), distance x = base (e x).fst + ChartCount.weight (ds (e x).fst) (e x).snd) (n : ℕ) :
  {x | distance x = n}.ncard = ∑ a, ChartCount.shell (ds a) (base a) n
```

- `OpenMath.A299896.ChartCount.ncard_edist` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.ncard_edist.{u_1, u_2} {A : Type u_1} {V : Type u_2} (ds : A → List ℕ) (base : A → ℕ)
  [Fintype A] (G : SimpleGraph V) (root : V) (e : V ≃ (a : A) × (Fin (ds a).length → ℕ))
  (hpos : ∀ (a : A), ∀ d ∈ ds a, 0 < d)
  (h : ∀ (x : V), G.edist root x = ↑(base (e x).fst + ChartCount.weight (ds (e x).fst) (e x).snd)) (n : ℕ) :
  {x | G.edist root x = ↑n}.ncard = ∑ a, ChartCount.shell (ds a) (base a) n
```

- `OpenMath.A299896.ChartCount.sum_by_class` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.sum_by_class.{u_1, u_3} {A : Type u_1} {B : Type u_3} [Fintype A] [Fintype B]
  [DecidableEq B] (label : A → B) (f : B → ℕ) : ∑ a, f (label a) = ∑ b, {a | label a = b}.card * f b
```

- `OpenMath.A299896.GeneratingFunction.coeff_poly` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.coeff_poly (p : List ℤ) (n : ℕ) :
  (PowerSeries.coeff n) (GeneratingFunction.poly p) = p.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.poly_add` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_add (p q : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.add p q) = GeneratingFunction.poly p + GeneratingFunction.poly q
```

- `OpenMath.A299896.GeneratingFunction.poly_scale` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_scale (c : ℤ) (p : List ℤ) :
  GeneratingFunction.poly (List.map (fun x => c * x) p) = PowerSeries.C c * GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_mul` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_mul (p q : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.mul p q) = GeneratingFunction.poly p * GeneratingFunction.poly q
```

- `OpenMath.A299896.GeneratingFunction.poly_shift` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_shift (d : ℕ) (p : List ℤ) :
  GeneratingFunction.poly (List.replicate d 0 ++ p) = PowerSeries.X ^ d * GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_difference` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_difference (d : ℕ) (p : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.difference d p) = (1 - PowerSeries.X ^ d) * GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_factors` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_factors (ds : List ℕ) (p : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.applyFactors ds p) =
    GeneratingFunction.factors ds * GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_trim` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_trim (p : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.trim p) = GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.coefficients_of_series` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
  (h : GeneratingFunction.poly q * PowerSeries.mk a = GeneratingFunction.poly p) (n : ℕ) :
  ∑ j ∈ Finset.range (n + 1), q.getD j 0 * a (n - j) = p.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.geometric_identity` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.geometric_identity (d : ℕ) (hd : 0 < d) :
  (1 - PowerSeries.X ^ d) * GeneratingFunction.geometric d = 1
```

- `OpenMath.A299896.GeneratingFunction.cancel_geometric` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
  GeneratingFunction.factors ds * GeneratingFunction.geometricProduct ds = 1
```

- `OpenMath.A299896.GeneratingFunction.clear_groups` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.clear_groups (gs : List GeneratingFunction.Group)
  (hs : ∀ g ∈ gs, (g.1 ++ GeneratingFunction.complement g.1).Perm GeneratingFunction.allLengths ∧ ∀ d ∈ g.1, 0 < d) :
  GeneratingFunction.factors GeneratingFunction.allLengths * GeneratingFunction.series gs =
    GeneratingFunction.poly (GeneratingFunction.cleared gs)
```

- `OpenMath.A299896.GeneratingFunction.lengths_valid` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.lengths_valid (g : GeneratingFunction.Group) :
  g ∈ GeneratingFunction.histogramGroups →
    (g.1 ++ GeneratingFunction.complement g.1).Perm GeneratingFunction.allLengths ∧ ∀ d ∈ g.1, 0 < d
```

- `OpenMath.A299896.GeneratingFunction.check_denominator` · line 332 · verified · axioms none

```lean
OpenMath.A299896.GeneratingFunction.check_denominator :
  GeneratingFunction.trim (GeneratingFunction.mul GeneratingFunction.multiplier denominator) =
    GeneratingFunction.trim (GeneratingFunction.applyFactors GeneratingFunction.allLengths [1])
```

- `OpenMath.A299896.GeneratingFunction.check_numerator` · line 336 · verified · axioms none

```lean
OpenMath.A299896.GeneratingFunction.check_numerator :
  GeneratingFunction.trim (GeneratingFunction.cleared GeneratingFunction.histogramGroups) =
    GeneratingFunction.trim (GeneratingFunction.mul GeneratingFunction.multiplier numerator)
```

- `OpenMath.A299896.GeneratingFunction.histogram_identity` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.histogram_identity :
  GeneratingFunction.poly denominator * GeneratingFunction.series GeneratingFunction.histogramGroups =
    GeneratingFunction.poly numerator
```

- `OpenMath.A299896.GeneratingFunction.shell_recurrence_of_histogram` · line 357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.shell_recurrence_of_histogram
  (h : (PowerSeries.mk fun n => ↑(coordination n)) = GeneratingFunction.series GeneratingFunction.histogramGroups)
  (n : ℕ) : ∑ j ∈ Finset.range (n + 1), denominator.getD j 0 * ↑(coordination (n - j)) = numerator.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.weighted_shell_coefficient` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.weighted_shell_coefficient (ds : List ℕ) (base n : ℕ) (hds : ∀ d ∈ ds, 0 < d) :
  ↑(ChartCount.shell ds base n) = (PowerSeries.coeff n) (PowerSeries.X ^ base * GeneratingFunction.geometricProduct ds)
```

- `OpenMath.A299896.ChartAssembly.base_polynomial` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.base_polynomial.{u_1} {A : Type u_1} [Fintype A] (gs : List GeneratingFunction.Group)
  (label : A → Fin gs.length) (base : A → ℕ)
  (h : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card)
  (j : Fin gs.length) : GeneratingFunction.poly (gs.get j).2 = ∑ a with label a = j, PowerSeries.X ^ base a
```

- `OpenMath.A299896.ChartAssembly.sum_by_histogram` · line 460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.sum_by_histogram.{u_1} {A : Type u_1} [Fintype A] (gs : List GeneratingFunction.Group)
  (label : A → Fin gs.length) (base : A → ℕ)
  (h : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card) :
  ∑ a, PowerSeries.X ^ base a * GeneratingFunction.geometricProduct (gs.get (label a)).1 = GeneratingFunction.series gs
```

- `OpenMath.A299896.ChartAssembly.sphere_series_of_histogram` · line 480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.sphere_series_of_histogram.{u_1, u_2} {A : Type u_1} {V : Type u_2} [Fintype A]
  (G : SimpleGraph V) (root : V) (gs : List GeneratingFunction.Group) (label : A → Fin gs.length) (base : A → ℕ)
  (e : V ≃ (a : A) × (Fin (gs.get (label a)).1.length → ℕ)) (hpos : ∀ (a : A), ∀ d ∈ (gs.get (label a)).1, 0 < d)
  (hdist : ∀ (x : V), G.edist root x = ↑(base (e x).fst + ChartCount.weight (gs.get (label (e x).fst)).1 (e x).snd))
  (hcount : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card) :
  (PowerSeries.mk fun n => ↑{x | G.edist root x = ↑n}.ncard) = GeneratingFunction.series gs
```

- `OpenMath.A299896.ChartAssembly.histogram_weights_positive` · line 496 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.histogram_weights_positive (j : Fin GeneratingFunction.histogramGroups.length) (d : ℕ)
  (hd : d ∈ (GeneratingFunction.histogramGroups.get j).1) : 0 < d
```

- `OpenMath.A299896.ChartAssembly.recurrence_of_distance_charts` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.recurrence_of_distance_charts.{u_1} {A : Type u_1} [Fintype A]
  (label : A → Fin GeneratingFunction.histogramGroups.length) (base : A → ℕ)
  (e : Vertex ≃ (a : A) × (Fin (GeneratingFunction.histogramGroups.get (label a)).1.length → ℕ))
  (hdist :
    ∀ (v : Vertex),
      bar.edist OMA.S_oeis_a299896.origin v =
        ↑(base (e v).fst + ChartCount.weight (GeneratingFunction.histogramGroups.get (label (e v).fst)).1 (e v).snd))
  (hcount :
    ∀ (j : Fin GeneratingFunction.histogramGroups.length) (d : ℕ),
      (GeneratingFunction.histogramGroups.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card)
  (n : ℕ) : ∑ j ∈ Finset.range (n + 1), denominator.getD j 0 * ↑(coordination (n - j)) = numerator.getD n 0
```

- `OpenMath.A299896.ConeRows.inactive` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.inactive.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (self : ConeRows I C P) (c : C) (i : I) : i ∉ self.active c → self.row c i = 0
```

- `OpenMath.A299896.ConeRows.dual` · line 533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.dual.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I] [DecidableEq I]
  [AddCommGroup P] (self : ConeRows I C P) (c : C) (i : I) :
  i ∈ self.active c → ∀ (j : I), (self.row c j) (self.ray i) = if i = j then 1 else 0
```

- `OpenMath.A299896.ConeRows.covers` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.covers.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (self : ConeRows I C P) (p : P) (i : I) : 0 ≤ (self.row (self.chart p) i) p
```

- `OpenMath.A299896.RationalFan.agree` · line 539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.RationalFan.agree.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (self : RationalFan I C P) (c d : C) (p : P) :
  (∀ (i : I), 0 ≤ (self.row c i) p) → (∀ (i : I), 0 ≤ (self.row d i) p) → ∀ (i : I), (self.row c i) p = (self.row d i) p
```

- `OpenMath.A299896.ConeRows.lattice3_ext` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.lattice3_ext {f g : ConeRows.Lattice3 →+ ℚ}
  (h : ∀ (j : Fin 3), f (ConeRows.axis j) = g (ConeRows.axis j)) (p : ConeRows.Lattice3) : f p = g p
```

- `OpenMath.A299896.ConeRows.rowExpansion_of_axes` · line 566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.rowExpansion_of_axes.{u_1, u_2} {I : Type u_1} {C : Type u_2} [Fintype I] [DecidableEq I]
  (F : ConeRows I C ConeRows.Lattice3)
  (check :
    ∀ (c d : C) (i : I) (a : Fin 3),
      (F.row d i) (ConeRows.axis a) = ∑ j ∈ F.active c, (F.row c j) (ConeRows.axis a) * (F.row d i) (F.ray j)) :
  F.RowExpansion
```

- `OpenMath.A299896.ConeRows.eval_on_axes` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.eval_on_axes (f : ConeRows.Lattice3 →+ ℚ) (p : ConeRows.Lattice3) :
  f p = ∑ k, ConeRows.entry k p * f (ConeRows.axis k)
```

- `OpenMath.A299896.ConeRows.rowExpansion_of_inverse` · line 592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.rowExpansion_of_inverse.{u_1, u_2} {I : Type u_1} {C : Type u_2} [Fintype I] [DecidableEq I]
  (F : ConeRows I C ConeRows.Lattice3)
  (check :
    ∀ (c : C) (a k : Fin 3),
      ConeRows.entry k (ConeRows.axis a) =
        ∑ j ∈ F.active c, (F.row c j) (ConeRows.axis a) * ConeRows.entry k (F.ray j)) :
  F.RowExpansion
```

- `OpenMath.A299896.ConeRows.sandwiches_of_active` · line 618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.sandwiches_of_active.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : ConeRows I C P)
  (check :
    ∀ (c : C),
      ∀ i ∈ F.active c,
        ∀ (d : C),
          ∃ k,
            (∀ j ∈ F.active c, (if j = i then 1 else 0) ≤ (F.row k i) (F.ray j)) ∧
              ∀ j ∈ F.active d, (F.row k i) (F.ray j) ≤ if j = i then 1 else 0) :
  F.Sandwiches
```

- `OpenMath.A299896.ConeRows.compare_on_cone` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.compare_on_cone.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : ConeRows I C P) (expand : F.RowExpansion) {c d k : C} {i : I} {p : P}
  (hp : ∀ (j : I), 0 ≤ (F.row c j) p) (hr : ∀ j ∈ F.active c, (F.row d i) (F.ray j) ≤ (F.row k i) (F.ray j)) :
  (F.row d i) p ≤ (F.row k i) p
```

- `OpenMath.A299896.ConeRows.sandwich_endpoints` · line 643 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.sandwich_endpoints.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : ConeRows I C P) (expand : F.RowExpansion) (sand : F.Sandwiches) {c d : C}
  {p q : P} (hp : ∀ (j : I), 0 ≤ (F.row c j) p) (hq : ∀ (j : I), 0 ≤ (F.row d j) q) (i : I) :
  ∃ k, (F.row c i) p ≤ (F.row k i) p ∧ (F.row k i) q ≤ (F.row d i) q
```

- `OpenMath.A299896.ConeRows.edge_drop_le` · line 660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.edge_drop_le.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : ConeRows I C P) (expand : F.RowExpansion) (sand : F.Sandwiches) (p q : P)
  (i : I) (δ : ℚ) (grad : ∀ (k : C), (F.row k i) (p - q) ≤ δ) : (F.row (F.chart p) i) p - (F.row (F.chart q) i) q ≤ δ
```

- `OpenMath.A299896.RationalFan.coord_eq_row` · line 676 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.RationalFan.coord_eq_row.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : RationalFan I C P) {c : C} {p : P} (hin : ∀ (j : I), 0 ≤ (F.row c j) p)
  (i : I) : F.coord p i = (F.row c i) p
```

- `OpenMath.A299896.Quick.quickAt_eq
` · line 6512 · verified · axioms `propext`

```lean
OpenMath.A299896.Quick.quickAt_eq
  (hval : ∀ (p : BarData.Vec) (s : Fin 48), Quick.val (↑s) (Quick.row p) = BarTable.distance p s) (p : BarData.Vec)
  (s : Fin 48) : Quick.quickAt p s = BarTable.localOK p s
```

165 more declarations are in [`VerifiedConditional.lean`](lean/VerifiedConditional.lean).

### [`cached-fixed.lean`](lean/unverified/cached-fixed.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `finiteShell` · line 10 · unverified · axioms unavailable

```lean
theorem finiteShell (ds:List ℕ) (base n:ℕ) (hpos:∀ d ∈ ds,0 < d) :
    Finite {k:Fin ds.length → ℕ // base+weight ds k=n}
```

- `ncard_sphere` · line 39 · unverified · axioms unavailable

```lean
theorem ncard_sphere [Fintype A] (e:V ≃ Σ a,(Fin (ds a).length → ℕ))
    (distance:V → ℕ) (hpos:∀ a d,d ∈ ds a → 0 < d)
    (h:∀ x,distance x=base (e x).1+weight (ds (e x).1) (e x).2) (n:ℕ) :
    {x:V | distance x=n}.ncard=∑ a,shell (ds a) (base a) n
```

- `ncard_edist` · line 47 · unverified · axioms unavailable

```lean
theorem ncard_edist [Fintype A] (G:SimpleGraph V) (root:V)
    (e:V ≃ Σ a,(Fin (ds a).length → ℕ))
    (hpos:∀ a d,d ∈ ds a → 0 < d)
    (h:∀ x,G.edist root x=↑(base (e x).1+weight (ds (e x).1) (e x).2)) (n:ℕ) :
    {x:V | G.edist root x=↑n}.ncard=∑ a,shell (ds a) (base a) n
```

- `sum_by_class` · line 59 · unverified · axioms unavailable

```lean
theorem sum_by_class {B:Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label:A → B) (f:B → ℕ) :
    ∑ a,f (label a) =
      ∑ b,(Finset.univ.filter (fun a =>label a=b)).card*f b
```

- `coeff_poly` · line 79 · unverified · axioms unavailable

```lean
theorem coeff_poly (p:List ℤ) (n:ℕ) :
    PowerSeries.coeff n (poly p)=p.getD n 0
```

- `poly_add` · line 94 · unverified · axioms unavailable

```lean
theorem poly_add (p q:List ℤ):poly (add p q)=poly p+poly q
```

- `poly_scale` · line 101 · unverified · axioms unavailable

```lean
theorem poly_scale (c:ℤ) (p:List ℤ) :
    poly (p.map (c*·))=PowerSeries.C c*poly p
```

- `poly_mul` · line 109 · unverified · axioms unavailable

```lean
theorem poly_mul (p q:List ℤ):poly (mul p q)=poly p*poly q
```

- `poly_shift` · line 113 · unverified · axioms unavailable

```lean
theorem poly_shift (d:ℕ) (p:List ℤ) :
    poly (List.replicate d 0 ++ p)=PowerSeries.X ^ d*poly p
```

- `poly_difference` · line 120 · unverified · axioms unavailable

```lean
theorem poly_difference (d:ℕ) (p:List ℤ) :
    poly (difference d p)=(1-PowerSeries.X^d)*poly p
```

- `poly_factors` · line 126 · unverified · axioms unavailable

```lean
theorem poly_factors (ds:List ℕ) (p:List ℤ) :
    poly (applyFactors ds p)=factors ds*poly p
```

- `poly_trim` · line 136 · unverified · axioms unavailable

```lean
theorem poly_trim (p:List ℤ):poly (trim p)=poly p
```

- `coefficients_of_series` · line 145 · unverified · axioms unavailable

```lean
theorem coefficients_of_series (p q:List ℤ) (a:ℕ → ℤ)
    (h:poly q*PowerSeries.mk a=poly p) (n:ℕ) :
    (∑ j ∈ Finset.range (n+1),q.getD j 0*a (n-j))=p.getD n 0
```

- `geometric_identity` · line 155 · unverified · axioms unavailable

```lean
theorem geometric_identity (d:ℕ) (hd:0 < d) :
    (1 - PowerSeries.X^d)*geometric d=1
```

- `cancel_geometric` · line 168 · unverified · axioms unavailable

```lean
theorem cancel_geometric (ds:List ℕ) (h:∀ d ∈ ds,0 < d) :
    factors ds*geometricProduct ds=1
```

- `clear_groups` · line 186 · unverified · axioms unavailable

```lean
theorem clear_groups (gs:List Group) (hs:∀ g ∈ gs,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1,0 < d) :
    factors allLengths*series gs=poly (cleared gs)
```

- `lengths_valid` · line 256 · unverified · axioms unavailable

```lean
private theorem lengths_valid:∀ g ∈ histogramGroups,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1,0 < d
```

- `check_denominator` · line 259 · unverified · axioms unavailable

```lean
private theorem check_denominator :
    trim (mul multiplier denominator)=trim (applyFactors allLengths [1])
```

- `check_numerator` · line 262 · unverified · axioms unavailable

```lean
private theorem check_numerator :
    trim (cleared histogramGroups)=trim (mul multiplier numerator)
```

- `histogram_identity` · line 265 · unverified · axioms unavailable

```lean
theorem histogram_identity:poly denominator*series histogramGroups=poly numerator
```

- `shell_recurrence_of_histogram` · line 278 · unverified · axioms unavailable

```lean
theorem shell_recurrence_of_histogram
    (h:PowerSeries.mk (fun n =>(coordination n:ℤ))=series histogramGroups) :
    ∀ n:ℕ,(∑ j ∈ Finset.range (n+1),denominator.getD j 0*(coordination (n-j):ℤ)) =
      numerator.getD n 0
```

- `weighted_shell_coefficient` · line 327 · unverified · axioms unavailable

```lean
theorem weighted_shell_coefficient (ds:List ℕ) (base n:ℕ)
    (hds:∀ d ∈ ds,0 < d) :
    (shell ds base n:ℤ)=PowerSeries.coeff n (PowerSeries.X^base*geometricProduct ds)
```

- `base_polynomial` · line 355 · unverified · axioms unavailable

```lean
theorem base_polynomial (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (h:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a =>label a=j ∧ base a=d)).card) (j:Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a =>label a=j),(PowerSeries.X:Series) ^ base a
```

- `sum_by_histogram` · line 363 · unverified · axioms unavailable

```lean
theorem sum_by_histogram (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (h:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a =>label a=j ∧ base a=d)).card) :
    (∑ a,(PowerSeries.X:Series) ^ base a*geometricProduct (gs.get (label a)).1) =
      series gs
```

- `sphere_series_of_histogram` · line 380 · unverified · axioms unavailable

```lean
theorem sphere_series_of_histogram (G:SimpleGraph V) (root:V)
    (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (e:V ≃ Σ a,(Fin (gs.get (label a)).1.length → ℕ))
    (hpos:∀ a d,d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist:∀ x,G.edist root x =
      ↑(base (e x).1+weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a =>label a=j ∧ base a=d)).card) :
    PowerSeries.mk (fun n =>({x:V | G.edist root x=↑n}.ncard:ℤ))=series gs
```

- `histogram_weights_positive` · line 394 · unverified · axioms unavailable

```lean
private theorem histogram_weights_positive (j:Fin histogramGroups.length)
    (d:ℕ) (hd:d ∈ (histogramGroups.get j).1):0 < d
```

- `recurrence_of_distance_charts` · line 399 · unverified · axioms unavailable

```lean
theorem recurrence_of_distance_charts (label:A → Fin histogramGroups.length) (base:A → ℕ)
    (e:Vertex ≃ Σ a,(Fin (histogramGroups.get (label a)).1.length → ℕ))
    (hdist:∀ v,bar.edist origin v =
      ↑(base (e v).1+weight (histogramGroups.get (label (e v).1)).1 (e v).2))
    (hcount:∀ j d,(histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a =>label a=j ∧ base a=d)).card) :
    ∀ n:ℕ,(∑ j ∈ Finset.range (n+1),denominator.getD j 0*(coordination (n-j):ℤ)) =
      numerator.getD n 0
```

- `lattice3_ext` · line 431 · unverified · axioms unavailable

```lean
private theorem lattice3_ext {f g:Lattice3 →+ ℚ}
    (h:∀ j,f (axis j)=g (axis j)) (p:Lattice3):f p=g p
```

- `rowExpansion_of_axes` · line 438 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_axes (F:ConeRows I C Lattice3)
    (check:∀ c d i a,F.row d i (axis a) =
      ∑ j ∈ F.active c,F.row c j (axis a)*F.row d i (F.ray j)) :
    F.RowExpansion
```

- `eval_on_axes` · line 449 · unverified · axioms unavailable

```lean
private theorem eval_on_axes (f:Lattice3 →+ ℚ) (p:Lattice3) :
    f p=∑ k,entry k p*f (axis k)
```

- `rowExpansion_of_inverse` · line 457 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_inverse (F:ConeRows I C Lattice3)
    (check:∀ c a k,entry k (axis a) =
      ∑ j ∈ F.active c,F.row c j (axis a)*entry k (F.ray j)) :
    F.RowExpansion
```

- `sandwiches_of_active` · line 476 · unverified · axioms unavailable

```lean
theorem sandwiches_of_active
    (check:∀ c i,i ∈ F.active c → ∀ d,∃ k:C,
      (∀ j ∈ F.active c,(if j=i then (1:ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d,F.row k i (F.ray j) ≤ (if j=i then (1:ℚ) else 0))) :
    F.Sandwiches
```

- `compare_on_cone` · line 490 · unverified · axioms unavailable

```lean
theorem compare_on_cone (expand:F.RowExpansion) {c d k:C} {i:I} {p:P}
    (hp:∀ j,0 ≤ F.row c j p)
    (hr:∀ j ∈ F.active c,F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p
```

- `sandwich_endpoints` · line 496 · unverified · axioms unavailable

```lean
theorem sandwich_endpoints (expand:F.RowExpansion) (sand:F.Sandwiches)
    {c d:C} {p q:P} (hp:∀ j,0 ≤ F.row c j p) (hq:∀ j,0 ≤ F.row d j q)
    (i:I):∃ k:C,F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q
```

- `edge_drop_le` · line 507 · unverified · axioms unavailable

```lean
theorem edge_drop_le (expand:F.RowExpansion) (sand:F.Sandwiches)
    (p q:P) (i:I) (δ:ℚ) (grad:∀ k,F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ
```

- `coord_eq_row` · line 518 · unverified · axioms unavailable

```lean
theorem coord_eq_row {c:C} {p:P} (hin:∀ j,0 ≤ F.row c j p) (i:I) :
    F.coord p i=F.row c i p
```

- `coord_zero` · line 520 · unverified · axioms unavailable

```lean
@[simp] theorem coord_zero (i:I):F.coord 0 i=0
```

- `coord_sub_ray` · line 521 · unverified · axioms unavailable

```lean
theorem coord_sub_ray {p:P} {i:I} (h:1 ≤ F.coord p i) (j:I) :
    F.coord (p - F.ray i) j=F.coord p j - (if i=j then 1 else 0)
```

- `succ_ceil` · line 543 · unverified · axioms unavailable

```lean
private theorem succ_ceil {p:P} {i:I} (h:1 ≤ F.coord p i)
    (j:I):⌈F.coord p j⌉₊=⌈F.coord (p - F.ray i) j⌉₊+(if i=j then 1 else 0)
```

- `excess_sub_ray` · line 551 · unverified · axioms unavailable

```lean
theorem excess_sub_ray {K:ℕ} {p:P} {i:I} (h₁:1 ≤ F.coord p i) (h:(K:ℚ) < F.coord p i)
    (j:I):F.excess K p j=F.excess K (p - F.ray i) j+(if i=j then 1 else 0)
```

657 more declarations are in [`cached-fixed.lean`](lean/unverified/cached-fixed.lean).

### [`cached-proof.lean`](lean/unverified/cached-proof.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `finiteShell` · line 15 · unverified · axioms unavailable

```lean
theorem finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
    Finite {k : Fin ds.length → ℕ // base + weight ds k = n}
```

- `ncard_sphere` · line 48 · unverified · axioms unavailable

```lean
theorem ncard_sphere [Fintype A] (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (distance : V → ℕ) (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V | distance x = n}.ncard = ∑ a, shell (ds a) (base a) n
```

- `ncard_edist` · line 57 · unverified · axioms unavailable

```lean
theorem ncard_edist [Fintype A] (G : SimpleGraph V) (root : V)
    (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, G.edist root x = ↑(base (e x).1 + weight (ds (e x).1) (e x).2)) (n : ℕ) :
    {x : V | G.edist root x = ↑n}.ncard = ∑ a, shell (ds a) (base a) n
```

- `sum_by_class` · line 70 · unverified · axioms unavailable

```lean
theorem sum_by_class {B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label : A → B) (f : B → ℕ) :
    ∑ a, f (label a) =
      ∑ b, (Finset.univ.filter (fun a => label a = b)).card * f b
```

- `coeff_poly` · line 95 · unverified · axioms unavailable

```lean
theorem coeff_poly (p : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (poly p) = p.getD n 0
```

- `poly_add` · line 112 · unverified · axioms unavailable

```lean
theorem poly_add (p q : List ℤ) : poly (add p q) = poly p + poly q
```

- `poly_scale` · line 120 · unverified · axioms unavailable

```lean
theorem poly_scale (c : ℤ) (p : List ℤ) :
    poly (p.map (c * ·)) = PowerSeries.C c * poly p
```

- `poly_mul` · line 130 · unverified · axioms unavailable

```lean
theorem poly_mul (p q : List ℤ) : poly (mul p q) = poly p * poly q
```

- `poly_shift` · line 135 · unverified · axioms unavailable

```lean
theorem poly_shift (d : ℕ) (p : List ℤ) :
    poly (List.replicate d 0 ++ p) = PowerSeries.X ^ d * poly p
```

- `poly_difference` · line 144 · unverified · axioms unavailable

```lean
theorem poly_difference (d : ℕ) (p : List ℤ) :
    poly (difference d p) = (1-PowerSeries.X^d) * poly p
```

- `poly_factors` · line 153 · unverified · axioms unavailable

```lean
theorem poly_factors (ds : List ℕ) (p : List ℤ) :
    poly (applyFactors ds p) = factors ds * poly p
```

- `poly_trim` · line 165 · unverified · axioms unavailable

```lean
theorem poly_trim (p : List ℤ) : poly (trim p) = poly p
```

- `coefficients_of_series` · line 175 · unverified · axioms unavailable

```lean
theorem coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
    (h : poly q * PowerSeries.mk a = poly p) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), q.getD j 0 * a (n-j)) = p.getD n 0
```

- `geometric_identity` · line 187 · unverified · axioms unavailable

```lean
theorem geometric_identity (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X^d) * geometric d = 1
```

- `cancel_geometric` · line 202 · unverified · axioms unavailable

```lean
theorem cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
    factors ds * geometricProduct ds = 1
```

- `clear_groups` · line 227 · unverified · axioms unavailable

```lean
theorem clear_groups (gs : List Group) (hs : ∀ g ∈ gs,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d) :
    factors allLengths * series gs = poly (cleared gs)
```

- `lengths_valid` · line 301 · unverified · axioms unavailable

```lean
private theorem lengths_valid : ∀ g ∈ histogramGroups,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d
```

- `check_denominator` · line 305 · unverified · axioms unavailable

```lean
private theorem check_denominator :
    trim (mul multiplier denominator) = trim (applyFactors allLengths [1])
```

- `check_numerator` · line 309 · unverified · axioms unavailable

```lean
private theorem check_numerator :
    trim (cleared histogramGroups) = trim (mul multiplier numerator)
```

- `histogram_identity` · line 313 · unverified · axioms unavailable

```lean
theorem histogram_identity : poly denominator * series histogramGroups = poly numerator
```

- `shell_recurrence_of_histogram` · line 327 · unverified · axioms unavailable

```lean
theorem shell_recurrence_of_histogram
    (h : PowerSeries.mk (fun n => (coordination n : ℤ)) = series histogramGroups) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0
```

- `weighted_shell_coefficient` · line 383 · unverified · axioms unavailable

```lean
theorem weighted_shell_coefficient (ds : List ℕ) (base n : ℕ)
    (hds : ∀ d ∈ ds, 0 < d) :
    (shell ds base n : ℤ) = PowerSeries.coeff n (PowerSeries.X^base * geometricProduct ds)
```

- `base_polynomial` · line 416 · unverified · axioms unavailable

```lean
theorem base_polynomial (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) (j : Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a => label a = j), (PowerSeries.X : Series) ^ base a
```

- `sum_by_histogram` · line 425 · unverified · axioms unavailable

```lean
theorem sum_by_histogram (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    (∑ a, (PowerSeries.X : Series) ^ base a * geometricProduct (gs.get (label a)).1) =
      series gs
```

- `sphere_series_of_histogram` · line 443 · unverified · axioms unavailable

```lean
theorem sphere_series_of_histogram (G : SimpleGraph V) (root : V)
    (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (e : V ≃ Σ a, (Fin (gs.get (label a)).1.length → ℕ))
    (hpos : ∀ a d, d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist : ∀ x, G.edist root x =
      ↑(base (e x).1 + weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    PowerSeries.mk (fun n => ({x : V | G.edist root x = ↑n}.ncard : ℤ)) = series gs
```

- `histogram_weights_positive` · line 459 · unverified · axioms unavailable

```lean
private theorem histogram_weights_positive (j : Fin histogramGroups.length)
    (d : ℕ) (hd : d ∈ (histogramGroups.get j).1) : 0 < d
```

- `recurrence_of_distance_charts` · line 465 · unverified · axioms unavailable

```lean
theorem recurrence_of_distance_charts (label : A → Fin histogramGroups.length) (base : A → ℕ)
    (e : Vertex ≃ Σ a, (Fin (histogramGroups.get (label a)).1.length → ℕ))
    (hdist : ∀ v, bar.edist origin v =
      ↑(base (e v).1 + weight (histogramGroups.get (label (e v).1)).1 (e v).2))
    (hcount : ∀ j d, (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0
```

- `lattice3_ext` · line 508 · unverified · axioms unavailable

```lean
private theorem lattice3_ext {f g : Lattice3 →+ ℚ}
    (h : ∀ j, f (axis j) = g (axis j)) (p : Lattice3) : f p = g p
```

- `rowExpansion_of_axes` · line 516 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_axes (F : ConeRows I C Lattice3)
    (check : ∀ c d i a, F.row d i (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * F.row d i (F.ray j)) :
    F.RowExpansion
```

- `eval_on_axes` · line 529 · unverified · axioms unavailable

```lean
private theorem eval_on_axes (f : Lattice3 →+ ℚ) (p : Lattice3) :
    f p = ∑ k, entry k p * f (axis k)
```

- `rowExpansion_of_inverse` · line 538 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_inverse (F : ConeRows I C Lattice3)
    (check : ∀ c a k, entry k (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * entry k (F.ray j)) :
    F.RowExpansion
```

- `sandwiches_of_active` · line 559 · unverified · axioms unavailable

```lean
theorem sandwiches_of_active
    (check : ∀ c i, i ∈ F.active c → ∀ d, ∃ k : C,
      (∀ j ∈ F.active c, (if j = i then (1 : ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d, F.row k i (F.ray j) ≤ (if j = i then (1 : ℚ) else 0))) :
    F.Sandwiches
```

- `compare_on_cone` · line 574 · unverified · axioms unavailable

```lean
theorem compare_on_cone (expand : F.RowExpansion) {c d k : C} {i : I} {p : P}
    (hp : ∀ j, 0 ≤ F.row c j p)
    (hr : ∀ j ∈ F.active c, F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p
```

- `sandwich_endpoints` · line 581 · unverified · axioms unavailable

```lean
theorem sandwich_endpoints (expand : F.RowExpansion) (sand : F.Sandwiches)
    {c d : C} {p q : P} (hp : ∀ j, 0 ≤ F.row c j p) (hq : ∀ j, 0 ≤ F.row d j q)
    (i : I) : ∃ k : C, F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q
```

- `edge_drop_le` · line 594 · unverified · axioms unavailable

```lean
theorem edge_drop_le (expand : F.RowExpansion) (sand : F.Sandwiches)
    (p q : P) (i : I) (δ : ℚ) (grad : ∀ k, F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ
```

- `coord_eq_row` · line 610 · unverified · axioms unavailable

```lean
theorem coord_eq_row {c : C} {p : P} (hin : ∀ j, 0 ≤ F.row c j p) (i : I) :
    F.coord p i = F.row c i p
```

- `coord_zero` · line 613 · unverified · axioms unavailable

```lean
@[simp] theorem coord_zero (i : I) : F.coord 0 i = 0
```

- `coord_sub_ray` · line 615 · unverified · axioms unavailable

```lean
theorem coord_sub_ray {p : P} {i : I} (h : 1 ≤ F.coord p i) (j : I) :
    F.coord (p - F.ray i) j = F.coord p j - (if i = j then 1 else 0)
```

- `succ_ceil` · line 642 · unverified · axioms unavailable

```lean
private theorem succ_ceil {p : P} {i : I} (h : 1 ≤ F.coord p i)
    (j : I) : ⌈F.coord p j⌉₊ = ⌈F.coord (p - F.ray i) j⌉₊ + (if i = j then 1 else 0)
```

- `excess_sub_ray` · line 651 · unverified · axioms unavailable

```lean
theorem excess_sub_ray {K : ℕ} {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i)
    (j : I) : F.excess K p j = F.excess K (p - F.ray i) j + (if i = j then 1 else 0)
```

657 more declarations are in [`cached-proof.lean`](lean/unverified/cached-proof.lean).

### [`double-normalized-full.lean`](lean/unverified/double-normalized-full.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `finiteShell` · line 10 · unverified · axioms unavailable

```lean
theorem finiteShell (ds:List ℕ) (base n:ℕ) (hpos:∀ d ∈ ds,0 < d) :
    Finite {k:Fin ds.length → ℕ // base+weight ds k=n}
```

- `ncard_sphere` · line 39 · unverified · axioms unavailable

```lean
theorem ncard_sphere [Fintype A] (e:V ≃ Σ a,(Fin (ds a).length → ℕ))
    (distance:V → ℕ) (hpos:∀ a d,d ∈ ds a → 0 < d)
    (h:∀ x,distance x=base (e x).1+weight (ds (e x).1) (e x).2) (n:ℕ) :
    {x:V | distance x=n}.ncard=∑ a,shell (ds a) (base a) n
```

- `ncard_edist` · line 47 · unverified · axioms unavailable

```lean
theorem ncard_edist [Fintype A] (G:SimpleGraph V) (root:V)
    (e:V ≃ Σ a,(Fin (ds a).length → ℕ))
    (hpos:∀ a d,d ∈ ds a → 0 < d)
    (h:∀ x,G.edist root x=↑(base (e x).1+weight (ds (e x).1) (e x).2)) (n:ℕ) :
    {x:V | G.edist root x=↑n}.ncard=∑ a,shell (ds a) (base a) n
```

- `sum_by_class` · line 59 · unverified · axioms unavailable

```lean
theorem sum_by_class {B:Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label:A → B) (f:B → ℕ) :
    ∑ a,f (label a) =
      ∑ b,(Finset.univ.filter (fun a =>label a=b)).card*f b
```

- `coeff_poly` · line 79 · unverified · axioms unavailable

```lean
theorem coeff_poly (p:List ℤ) (n:ℕ) :
    PowerSeries.coeff n (poly p)=p.getD n 0
```

- `poly_add` · line 94 · unverified · axioms unavailable

```lean
theorem poly_add (p q:List ℤ):poly (add p q)=poly p+poly q
```

- `poly_scale` · line 101 · unverified · axioms unavailable

```lean
theorem poly_scale (c:ℤ) (p:List ℤ) :
    poly (p.map (c*·))=PowerSeries.C c*poly p
```

- `poly_mul` · line 109 · unverified · axioms unavailable

```lean
theorem poly_mul (p q:List ℤ):poly (mul p q)=poly p*poly q
```

- `poly_shift` · line 113 · unverified · axioms unavailable

```lean
theorem poly_shift (d:ℕ) (p:List ℤ) :
    poly (List.replicate d 0 ++ p)=PowerSeries.X ^ d*poly p
```

- `poly_difference` · line 120 · unverified · axioms unavailable

```lean
theorem poly_difference (d:ℕ) (p:List ℤ) :
    poly (difference d p)=(1-PowerSeries.X^d)*poly p
```

- `poly_factors` · line 126 · unverified · axioms unavailable

```lean
theorem poly_factors (ds:List ℕ) (p:List ℤ) :
    poly (applyFactors ds p)=factors ds*poly p
```

- `poly_trim` · line 136 · unverified · axioms unavailable

```lean
theorem poly_trim (p:List ℤ):poly (trim p)=poly p
```

- `coefficients_of_series` · line 145 · unverified · axioms unavailable

```lean
theorem coefficients_of_series (p q:List ℤ) (a:ℕ → ℤ)
    (h:poly q*PowerSeries.mk a=poly p) (n:ℕ) :
    (∑ j ∈ Finset.range (n+1),q.getD j 0*a (n-j))=p.getD n 0
```

- `geometric_identity` · line 155 · unverified · axioms unavailable

```lean
theorem geometric_identity (d:ℕ) (hd:0 < d) :
    (1 - PowerSeries.X^d)*geometric d=1
```

- `cancel_geometric` · line 168 · unverified · axioms unavailable

```lean
theorem cancel_geometric (ds:List ℕ) (h:∀ d ∈ ds,0 < d) :
    factors ds*geometricProduct ds=1
```

- `clear_groups` · line 186 · unverified · axioms unavailable

```lean
theorem clear_groups (gs:List Group) (hs:∀ g ∈ gs,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1,0 < d) :
    factors allLengths*series gs=poly (cleared gs)
```

- `lengths_valid` · line 256 · unverified · axioms unavailable

```lean
private theorem lengths_valid:∀ g ∈ histogramGroups,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1,0 < d
```

- `check_denominator` · line 259 · unverified · axioms unavailable

```lean
private theorem check_denominator :
    trim (mul multiplier denominator)=trim (applyFactors allLengths [1])
```

- `check_numerator` · line 262 · unverified · axioms unavailable

```lean
private theorem check_numerator :
    trim (cleared histogramGroups)=trim (mul multiplier numerator)
```

- `histogram_identity` · line 265 · unverified · axioms unavailable

```lean
theorem histogram_identity:poly denominator*series histogramGroups=poly numerator
```

- `shell_recurrence_of_histogram` · line 278 · unverified · axioms unavailable

```lean
theorem shell_recurrence_of_histogram
    (h:PowerSeries.mk (fun n =>(coordination n:ℤ))=series histogramGroups) :
    ∀ n:ℕ,(∑ j ∈ Finset.range (n+1),denominator.getD j 0*(coordination (n-j):ℤ)) =
      numerator.getD n 0
```

- `weighted_shell_coefficient` · line 327 · unverified · axioms unavailable

```lean
theorem weighted_shell_coefficient (ds:List ℕ) (base n:ℕ)
    (hds:∀ d ∈ ds,0 < d) :
    (shell ds base n:ℤ)=PowerSeries.coeff n (PowerSeries.X^base*geometricProduct ds)
```

- `base_polynomial` · line 355 · unverified · axioms unavailable

```lean
theorem base_polynomial (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (h:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a =>label a=j ∧ base a=d)).card) (j:Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a =>label a=j),(PowerSeries.X:Series) ^ base a
```

- `sum_by_histogram` · line 363 · unverified · axioms unavailable

```lean
theorem sum_by_histogram (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (h:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a =>label a=j ∧ base a=d)).card) :
    (∑ a,(PowerSeries.X:Series) ^ base a*geometricProduct (gs.get (label a)).1) =
      series gs
```

- `sphere_series_of_histogram` · line 380 · unverified · axioms unavailable

```lean
theorem sphere_series_of_histogram (G:SimpleGraph V) (root:V)
    (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (e:V ≃ Σ a,(Fin (gs.get (label a)).1.length → ℕ))
    (hpos:∀ a d,d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist:∀ x,G.edist root x =
      ↑(base (e x).1+weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a =>label a=j ∧ base a=d)).card) :
    PowerSeries.mk (fun n =>({x:V | G.edist root x=↑n}.ncard:ℤ))=series gs
```

- `histogram_weights_positive` · line 394 · unverified · axioms unavailable

```lean
private theorem histogram_weights_positive (j:Fin histogramGroups.length)
    (d:ℕ) (hd:d ∈ (histogramGroups.get j).1):0 < d
```

- `recurrence_of_distance_charts` · line 399 · unverified · axioms unavailable

```lean
theorem recurrence_of_distance_charts (label:A → Fin histogramGroups.length) (base:A → ℕ)
    (e:Vertex ≃ Σ a,(Fin (histogramGroups.get (label a)).1.length → ℕ))
    (hdist:∀ v,bar.edist origin v =
      ↑(base (e v).1+weight (histogramGroups.get (label (e v).1)).1 (e v).2))
    (hcount:∀ j d,(histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a =>label a=j ∧ base a=d)).card) :
    ∀ n:ℕ,(∑ j ∈ Finset.range (n+1),denominator.getD j 0*(coordination (n-j):ℤ)) =
      numerator.getD n 0
```

- `lattice3_ext` · line 431 · unverified · axioms unavailable

```lean
private theorem lattice3_ext {f g:Lattice3 →+ ℚ}
    (h:∀ j,f (axis j)=g (axis j)) (p:Lattice3):f p=g p
```

- `rowExpansion_of_axes` · line 438 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_axes (F:ConeRows I C Lattice3)
    (check:∀ c d i a,F.row d i (axis a) =
      ∑ j ∈ F.active c,F.row c j (axis a)*F.row d i (F.ray j)) :
    F.RowExpansion
```

- `eval_on_axes` · line 449 · unverified · axioms unavailable

```lean
private theorem eval_on_axes (f:Lattice3 →+ ℚ) (p:Lattice3) :
    f p=∑ k,entry k p*f (axis k)
```

- `rowExpansion_of_inverse` · line 457 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_inverse (F:ConeRows I C Lattice3)
    (check:∀ c a k,entry k (axis a) =
      ∑ j ∈ F.active c,F.row c j (axis a)*entry k (F.ray j)) :
    F.RowExpansion
```

- `sandwiches_of_active` · line 476 · unverified · axioms unavailable

```lean
theorem sandwiches_of_active
    (check:∀ c i,i ∈ F.active c → ∀ d,∃ k:C,
      (∀ j ∈ F.active c,(if j=i then (1:ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d,F.row k i (F.ray j) ≤ (if j=i then (1:ℚ) else 0))) :
    F.Sandwiches
```

- `compare_on_cone` · line 490 · unverified · axioms unavailable

```lean
theorem compare_on_cone (expand:F.RowExpansion) {c d k:C} {i:I} {p:P}
    (hp:∀ j,0 ≤ F.row c j p)
    (hr:∀ j ∈ F.active c,F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p
```

- `sandwich_endpoints` · line 496 · unverified · axioms unavailable

```lean
theorem sandwich_endpoints (expand:F.RowExpansion) (sand:F.Sandwiches)
    {c d:C} {p q:P} (hp:∀ j,0 ≤ F.row c j p) (hq:∀ j,0 ≤ F.row d j q)
    (i:I):∃ k:C,F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q
```

- `edge_drop_le` · line 507 · unverified · axioms unavailable

```lean
theorem edge_drop_le (expand:F.RowExpansion) (sand:F.Sandwiches)
    (p q:P) (i:I) (δ:ℚ) (grad:∀ k,F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ
```

- `coord_eq_row` · line 518 · unverified · axioms unavailable

```lean
theorem coord_eq_row {c:C} {p:P} (hin:∀ j,0 ≤ F.row c j p) (i:I) :
    F.coord p i=F.row c i p
```

- `coord_zero` · line 520 · unverified · axioms unavailable

```lean
@[simp] theorem coord_zero (i:I):F.coord 0 i=0
```

- `coord_sub_ray` · line 521 · unverified · axioms unavailable

```lean
theorem coord_sub_ray {p:P} {i:I} (h:1 ≤ F.coord p i) (j:I) :
    F.coord (p - F.ray i) j=F.coord p j - (if i=j then 1 else 0)
```

- `succ_ceil` · line 543 · unverified · axioms unavailable

```lean
private theorem succ_ceil {p:P} {i:I} (h:1 ≤ F.coord p i)
    (j:I):⌈F.coord p j⌉₊=⌈F.coord (p - F.ray i) j⌉₊+(if i=j then 1 else 0)
```

- `excess_sub_ray` · line 551 · unverified · axioms unavailable

```lean
theorem excess_sub_ray {K:ℕ} {p:P} {i:I} (h₁:1 ≤ F.coord p i) (h:(K:ℚ) < F.coord p i)
    (j:I):F.excess K p j=F.excess K (p - F.ray i) j+(if i=j then 1 else 0)
```

662 more declarations are in [`double-normalized-full.lean`](lean/unverified/double-normalized-full.lean).

### [`normalized-full.lean`](lean/unverified/normalized-full.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `finiteShell` · line 10 · unverified · axioms unavailable

```lean
theorem finiteShell (ds:List ℕ) (base n:ℕ) (hpos:∀ d ∈ ds,0 < d) :
    Finite {k:Fin ds.length → ℕ // base+weight ds k=n}
```

- `ncard_sphere` · line 39 · unverified · axioms unavailable

```lean
theorem ncard_sphere [Fintype A] (e:V ≃ Σ a,(Fin (ds a).length → ℕ))
    (distance:V → ℕ) (hpos:∀ a d,d ∈ ds a → 0 < d)
    (h:∀ x,distance x=base (e x).1+weight (ds (e x).1) (e x).2) (n:ℕ) :
    {x:V | distance x=n}.ncard=∑ a,shell (ds a) (base a) n
```

- `ncard_edist` · line 47 · unverified · axioms unavailable

```lean
theorem ncard_edist [Fintype A] (G:SimpleGraph V) (root:V)
    (e:V ≃ Σ a,(Fin (ds a).length → ℕ))
    (hpos:∀ a d,d ∈ ds a → 0 < d)
    (h:∀ x,G.edist root x=↑(base (e x).1+weight (ds (e x).1) (e x).2)) (n:ℕ) :
    {x:V | G.edist root x=↑n}.ncard=∑ a,shell (ds a) (base a) n
```

- `sum_by_class` · line 59 · unverified · axioms unavailable

```lean
theorem sum_by_class {B:Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label:A → B) (f:B → ℕ) :
    ∑ a,f (label a) =
      ∑ b,(Finset.univ.filter (fun a =>label a=b)).card*f b
```

- `coeff_poly` · line 79 · unverified · axioms unavailable

```lean
theorem coeff_poly (p:List ℤ) (n:ℕ) :
    PowerSeries.coeff n (poly p)=p.getD n 0
```

- `poly_add` · line 94 · unverified · axioms unavailable

```lean
theorem poly_add (p q:List ℤ):poly (add p q)=poly p+poly q
```

- `poly_scale` · line 101 · unverified · axioms unavailable

```lean
theorem poly_scale (c:ℤ) (p:List ℤ) :
    poly (p.map (c*·))=PowerSeries.C c*poly p
```

- `poly_mul` · line 109 · unverified · axioms unavailable

```lean
theorem poly_mul (p q:List ℤ):poly (mul p q)=poly p*poly q
```

- `poly_shift` · line 113 · unverified · axioms unavailable

```lean
theorem poly_shift (d:ℕ) (p:List ℤ) :
    poly (List.replicate d 0 ++ p)=PowerSeries.X ^ d*poly p
```

- `poly_difference` · line 120 · unverified · axioms unavailable

```lean
theorem poly_difference (d:ℕ) (p:List ℤ) :
    poly (difference d p)=(1-PowerSeries.X^d)*poly p
```

- `poly_factors` · line 126 · unverified · axioms unavailable

```lean
theorem poly_factors (ds:List ℕ) (p:List ℤ) :
    poly (applyFactors ds p)=factors ds*poly p
```

- `poly_trim` · line 136 · unverified · axioms unavailable

```lean
theorem poly_trim (p:List ℤ):poly (trim p)=poly p
```

- `coefficients_of_series` · line 145 · unverified · axioms unavailable

```lean
theorem coefficients_of_series (p q:List ℤ) (a:ℕ → ℤ)
    (h:poly q*PowerSeries.mk a=poly p) (n:ℕ) :
    (∑ j ∈ Finset.range (n+1),q.getD j 0*a (n-j))=p.getD n 0
```

- `geometric_identity` · line 155 · unverified · axioms unavailable

```lean
theorem geometric_identity (d:ℕ) (hd:0 < d) :
    (1 - PowerSeries.X^d)*geometric d=1
```

- `cancel_geometric` · line 168 · unverified · axioms unavailable

```lean
theorem cancel_geometric (ds:List ℕ) (h:∀ d ∈ ds,0 < d) :
    factors ds*geometricProduct ds=1
```

- `clear_groups` · line 186 · unverified · axioms unavailable

```lean
theorem clear_groups (gs:List Group) (hs:∀ g ∈ gs,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1,0 < d) :
    factors allLengths*series gs=poly (cleared gs)
```

- `lengths_valid` · line 256 · unverified · axioms unavailable

```lean
private theorem lengths_valid:∀ g ∈ histogramGroups,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1,0 < d
```

- `check_denominator` · line 259 · unverified · axioms unavailable

```lean
private theorem check_denominator :
    trim (mul multiplier denominator)=trim (applyFactors allLengths [1])
```

- `check_numerator` · line 262 · unverified · axioms unavailable

```lean
private theorem check_numerator :
    trim (cleared histogramGroups)=trim (mul multiplier numerator)
```

- `histogram_identity` · line 265 · unverified · axioms unavailable

```lean
theorem histogram_identity:poly denominator*series histogramGroups=poly numerator
```

- `shell_recurrence_of_histogram` · line 278 · unverified · axioms unavailable

```lean
theorem shell_recurrence_of_histogram
    (h:PowerSeries.mk (fun n =>(coordination n:ℤ))=series histogramGroups) :
    ∀ n:ℕ,(∑ j ∈ Finset.range (n+1),denominator.getD j 0*(coordination (n-j):ℤ)) =
      numerator.getD n 0
```

- `weighted_shell_coefficient` · line 327 · unverified · axioms unavailable

```lean
theorem weighted_shell_coefficient (ds:List ℕ) (base n:ℕ)
    (hds:∀ d ∈ ds,0 < d) :
    (shell ds base n:ℤ)=PowerSeries.coeff n (PowerSeries.X^base*geometricProduct ds)
```

- `base_polynomial` · line 355 · unverified · axioms unavailable

```lean
theorem base_polynomial (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (h:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a =>label a=j ∧ base a=d)).card) (j:Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a =>label a=j),(PowerSeries.X:Series) ^ base a
```

- `sum_by_histogram` · line 363 · unverified · axioms unavailable

```lean
theorem sum_by_histogram (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (h:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a =>label a=j ∧ base a=d)).card) :
    (∑ a,(PowerSeries.X:Series) ^ base a*geometricProduct (gs.get (label a)).1) =
      series gs
```

- `sphere_series_of_histogram` · line 380 · unverified · axioms unavailable

```lean
theorem sphere_series_of_histogram (G:SimpleGraph V) (root:V)
    (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (e:V ≃ Σ a,(Fin (gs.get (label a)).1.length → ℕ))
    (hpos:∀ a d,d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist:∀ x,G.edist root x =
      ↑(base (e x).1+weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a =>label a=j ∧ base a=d)).card) :
    PowerSeries.mk (fun n =>({x:V | G.edist root x=↑n}.ncard:ℤ))=series gs
```

- `histogram_weights_positive` · line 394 · unverified · axioms unavailable

```lean
private theorem histogram_weights_positive (j:Fin histogramGroups.length)
    (d:ℕ) (hd:d ∈ (histogramGroups.get j).1):0 < d
```

- `recurrence_of_distance_charts` · line 399 · unverified · axioms unavailable

```lean
theorem recurrence_of_distance_charts (label:A → Fin histogramGroups.length) (base:A → ℕ)
    (e:Vertex ≃ Σ a,(Fin (histogramGroups.get (label a)).1.length → ℕ))
    (hdist:∀ v,bar.edist origin v =
      ↑(base (e v).1+weight (histogramGroups.get (label (e v).1)).1 (e v).2))
    (hcount:∀ j d,(histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a =>label a=j ∧ base a=d)).card) :
    ∀ n:ℕ,(∑ j ∈ Finset.range (n+1),denominator.getD j 0*(coordination (n-j):ℤ)) =
      numerator.getD n 0
```

- `lattice3_ext` · line 431 · unverified · axioms unavailable

```lean
private theorem lattice3_ext {f g:Lattice3 →+ ℚ}
    (h:∀ j,f (axis j)=g (axis j)) (p:Lattice3):f p=g p
```

- `rowExpansion_of_axes` · line 438 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_axes (F:ConeRows I C Lattice3)
    (check:∀ c d i a,F.row d i (axis a) =
      ∑ j ∈ F.active c,F.row c j (axis a)*F.row d i (F.ray j)) :
    F.RowExpansion
```

- `eval_on_axes` · line 449 · unverified · axioms unavailable

```lean
private theorem eval_on_axes (f:Lattice3 →+ ℚ) (p:Lattice3) :
    f p=∑ k,entry k p*f (axis k)
```

- `rowExpansion_of_inverse` · line 457 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_inverse (F:ConeRows I C Lattice3)
    (check:∀ c a k,entry k (axis a) =
      ∑ j ∈ F.active c,F.row c j (axis a)*entry k (F.ray j)) :
    F.RowExpansion
```

- `sandwiches_of_active` · line 476 · unverified · axioms unavailable

```lean
theorem sandwiches_of_active
    (check:∀ c i,i ∈ F.active c → ∀ d,∃ k:C,
      (∀ j ∈ F.active c,(if j=i then (1:ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d,F.row k i (F.ray j) ≤ (if j=i then (1:ℚ) else 0))) :
    F.Sandwiches
```

- `compare_on_cone` · line 490 · unverified · axioms unavailable

```lean
theorem compare_on_cone (expand:F.RowExpansion) {c d k:C} {i:I} {p:P}
    (hp:∀ j,0 ≤ F.row c j p)
    (hr:∀ j ∈ F.active c,F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p
```

- `sandwich_endpoints` · line 496 · unverified · axioms unavailable

```lean
theorem sandwich_endpoints (expand:F.RowExpansion) (sand:F.Sandwiches)
    {c d:C} {p q:P} (hp:∀ j,0 ≤ F.row c j p) (hq:∀ j,0 ≤ F.row d j q)
    (i:I):∃ k:C,F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q
```

- `edge_drop_le` · line 507 · unverified · axioms unavailable

```lean
theorem edge_drop_le (expand:F.RowExpansion) (sand:F.Sandwiches)
    (p q:P) (i:I) (δ:ℚ) (grad:∀ k,F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ
```

- `coord_eq_row` · line 518 · unverified · axioms unavailable

```lean
theorem coord_eq_row {c:C} {p:P} (hin:∀ j,0 ≤ F.row c j p) (i:I) :
    F.coord p i=F.row c i p
```

- `coord_zero` · line 520 · unverified · axioms unavailable

```lean
@[simp] theorem coord_zero (i:I):F.coord 0 i=0
```

- `coord_sub_ray` · line 521 · unverified · axioms unavailable

```lean
theorem coord_sub_ray {p:P} {i:I} (h:1 ≤ F.coord p i) (j:I) :
    F.coord (p - F.ray i) j=F.coord p j - (if i=j then 1 else 0)
```

- `succ_ceil` · line 543 · unverified · axioms unavailable

```lean
private theorem succ_ceil {p:P} {i:I} (h:1 ≤ F.coord p i)
    (j:I):⌈F.coord p j⌉₊=⌈F.coord (p - F.ray i) j⌉₊+(if i=j then 1 else 0)
```

- `excess_sub_ray` · line 551 · unverified · axioms unavailable

```lean
theorem excess_sub_ray {K:ℕ} {p:P} {i:I} (h₁:1 ≤ F.coord p i) (h:(K:ℚ) < F.coord p i)
    (j:I):F.excess K p j=F.excess K (p - F.ray i) j+(if i=j then 1 else 0)
```

662 more declarations are in [`normalized-full.lean`](lean/unverified/normalized-full.lean).

### [`parallel.lean`](lean/unverified/parallel.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `finiteShell` · line 26 · unverified · axioms unavailable

```lean
theorem finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
    Finite {k : Fin ds.length → ℕ // base + weight ds k = n}
```

- `ncard_sphere` · line 63 · unverified · axioms unavailable

```lean
theorem ncard_sphere [Fintype A] (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (distance : V → ℕ) (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V | distance x = n}.ncard = ∑ a, shell (ds a) (base a) n
```

- `ncard_edist` · line 73 · unverified · axioms unavailable

```lean
theorem ncard_edist [Fintype A] (G : SimpleGraph V) (root : V)
    (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, G.edist root x = ↑(base (e x).1 + weight (ds (e x).1) (e x).2)) (n : ℕ) :
    {x : V | G.edist root x = ↑n}.ncard = ∑ a, shell (ds a) (base a) n
```

- `sum_by_class` · line 88 · unverified · axioms unavailable

```lean
theorem sum_by_class {B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label : A → B) (f : B → ℕ) :
    ∑ a, f (label a) =
      ∑ b, (Finset.univ.filter (fun a => label a = b)).card * f b
```

- `coeff_poly` · line 114 · unverified · axioms unavailable

```lean
theorem coeff_poly (p : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (poly p) = p.getD n 0
```

- `poly_add` · line 131 · unverified · axioms unavailable

```lean
theorem poly_add (p q : List ℤ) : poly (add p q) = poly p + poly q
```

- `poly_scale` · line 139 · unverified · axioms unavailable

```lean
theorem poly_scale (c : ℤ) (p : List ℤ) :
    poly (p.map (c * ·)) = PowerSeries.C c * poly p
```

- `poly_mul` · line 149 · unverified · axioms unavailable

```lean
theorem poly_mul (p q : List ℤ) : poly (mul p q) = poly p * poly q
```

- `poly_shift` · line 154 · unverified · axioms unavailable

```lean
theorem poly_shift (d : ℕ) (p : List ℤ) :
    poly (List.replicate d 0 ++ p) = PowerSeries.X ^ d * poly p
```

- `poly_difference` · line 164 · unverified · axioms unavailable

```lean
theorem poly_difference (d : ℕ) (p : List ℤ) :
    poly (difference d p) = (1-PowerSeries.X^d) * poly p
```

- `poly_factors` · line 173 · unverified · axioms unavailable

```lean
theorem poly_factors (ds : List ℕ) (p : List ℤ) :
    poly (applyFactors ds p) = factors ds * poly p
```

- `poly_trim` · line 185 · unverified · axioms unavailable

```lean
theorem poly_trim (p : List ℤ) : poly (trim p) = poly p
```

- `coefficients_of_series` · line 196 · unverified · axioms unavailable

```lean
theorem coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
    (h : poly q * PowerSeries.mk a = poly p) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), q.getD j 0 * a (n-j)) = p.getD n 0
```

- `geometric_identity` · line 210 · unverified · axioms unavailable

```lean
theorem geometric_identity (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X^d) * geometric d = 1
```

- `cancel_geometric` · line 225 · unverified · axioms unavailable

```lean
theorem cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
    factors ds * geometricProduct ds = 1
```

- `clear_groups` · line 251 · unverified · axioms unavailable

```lean
theorem clear_groups (gs : List Group) (hs : ∀ g ∈ gs,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d) :
    factors allLengths * series gs = poly (cleared gs)
```

- `lengths_valid` · line 328 · unverified · axioms unavailable

```lean
private theorem lengths_valid : ∀ g ∈ histogramGroups,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d
```

- `check_denominator` · line 332 · unverified · axioms unavailable

```lean
private theorem check_denominator :
    trim (mul multiplier denominator) = trim (applyFactors allLengths [1])
```

- `check_numerator` · line 336 · unverified · axioms unavailable

```lean
private theorem check_numerator :
    trim (cleared histogramGroups) = trim (mul multiplier numerator)
```

- `histogram_identity` · line 341 · unverified · axioms unavailable

```lean
theorem histogram_identity : poly denominator * series histogramGroups = poly numerator
```

- `shell_recurrence_of_histogram` · line 357 · unverified · axioms unavailable

```lean
theorem shell_recurrence_of_histogram
    (h : PowerSeries.mk (fun n => (coordination n : ℤ)) = series histogramGroups) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0
```

- `weighted_shell_coefficient` · line 413 · unverified · axioms unavailable

```lean
theorem weighted_shell_coefficient (ds : List ℕ) (base n : ℕ)
    (hds : ∀ d ∈ ds, 0 < d) :
    (shell ds base n : ℤ) = PowerSeries.coeff n (PowerSeries.X^base * geometricProduct ds)
```

- `base_polynomial` · line 449 · unverified · axioms unavailable

```lean
theorem base_polynomial (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) (j : Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a => label a = j), (PowerSeries.X : Series) ^ base a
```

- `sum_by_histogram` · line 460 · unverified · axioms unavailable

```lean
theorem sum_by_histogram (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    (∑ a, (PowerSeries.X : Series) ^ base a * geometricProduct (gs.get (label a)).1) =
      series gs
```

- `sphere_series_of_histogram` · line 480 · unverified · axioms unavailable

```lean
theorem sphere_series_of_histogram (G : SimpleGraph V) (root : V)
    (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (e : V ≃ Σ a, (Fin (gs.get (label a)).1.length → ℕ))
    (hpos : ∀ a d, d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist : ∀ x, G.edist root x =
      ↑(base (e x).1 + weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    PowerSeries.mk (fun n => ({x : V | G.edist root x = ↑n}.ncard : ℤ)) = series gs
```

- `histogram_weights_positive` · line 496 · unverified · axioms unavailable

```lean
private theorem histogram_weights_positive (j : Fin histogramGroups.length)
    (d : ℕ) (hd : d ∈ (histogramGroups.get j).1) : 0 < d
```

- `recurrence_of_distance_charts` · line 505 · unverified · axioms unavailable

```lean
theorem recurrence_of_distance_charts (label : A → Fin histogramGroups.length) (base : A → ℕ)
    (e : Vertex ≃ Σ a, (Fin (histogramGroups.get (label a)).1.length → ℕ))
    (hdist : ∀ v, bar.edist origin v =
      ↑(base (e v).1 + weight (histogramGroups.get (label (e v).1)).1 (e v).2))
    (hcount : ∀ j d, (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0
```

- `lattice3_ext` · line 556 · unverified · axioms unavailable

```lean
private theorem lattice3_ext {f g : Lattice3 →+ ℚ}
    (h : ∀ j, f (axis j) = g (axis j)) (p : Lattice3) : f p = g p
```

- `rowExpansion_of_axes` · line 566 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_axes (F : ConeRows I C Lattice3)
    (check : ∀ c d i a, F.row d i (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * F.row d i (F.ray j)) :
    F.RowExpansion
```

- `eval_on_axes` · line 580 · unverified · axioms unavailable

```lean
private theorem eval_on_axes (f : Lattice3 →+ ℚ) (p : Lattice3) :
    f p = ∑ k, entry k p * f (axis k)
```

- `rowExpansion_of_inverse` · line 592 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_inverse (F : ConeRows I C Lattice3)
    (check : ∀ c a k, entry k (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * entry k (F.ray j)) :
    F.RowExpansion
```

- `sandwiches_of_active` · line 618 · unverified · axioms unavailable

```lean
theorem sandwiches_of_active
    (check : ∀ c i, i ∈ F.active c → ∀ d, ∃ k : C,
      (∀ j ∈ F.active c, (if j = i then (1 : ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d, F.row k i (F.ray j) ≤ (if j = i then (1 : ℚ) else 0))) :
    F.Sandwiches
```

- `compare_on_cone` · line 633 · unverified · axioms unavailable

```lean
theorem compare_on_cone (expand : F.RowExpansion) {c d k : C} {i : I} {p : P}
    (hp : ∀ j, 0 ≤ F.row c j p)
    (hr : ∀ j ∈ F.active c, F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p
```

- `sandwich_endpoints` · line 643 · unverified · axioms unavailable

```lean
theorem sandwich_endpoints (expand : F.RowExpansion) (sand : F.Sandwiches)
    {c d : C} {p q : P} (hp : ∀ j, 0 ≤ F.row c j p) (hq : ∀ j, 0 ≤ F.row d j q)
    (i : I) : ∃ k : C, F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q
```

- `edge_drop_le` · line 660 · unverified · axioms unavailable

```lean
theorem edge_drop_le (expand : F.RowExpansion) (sand : F.Sandwiches)
    (p q : P) (i : I) (δ : ℚ) (grad : ∀ k, F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ
```

- `coord_eq_row` · line 676 · unverified · axioms unavailable

```lean
theorem coord_eq_row {c : C} {p : P} (hin : ∀ j, 0 ≤ F.row c j p) (i : I) :
    F.coord p i = F.row c i p
```

- `coord_zero` · line 679 · unverified · axioms unavailable

```lean
@[simp] theorem coord_zero (i : I) : F.coord 0 i = 0
```

- `coord_sub_ray` · line 684 · unverified · axioms unavailable

```lean
theorem coord_sub_ray {p : P} {i : I} (h : 1 ≤ F.coord p i) (j : I) :
    F.coord (p - F.ray i) j = F.coord p j - (if i = j then 1 else 0)
```

- `succ_ceil` · line 712 · unverified · axioms unavailable

```lean
private theorem succ_ceil {p : P} {i : I} (h : 1 ≤ F.coord p i)
    (j : I) : ⌈F.coord p j⌉₊ = ⌈F.coord (p - F.ray i) j⌉₊ + (if i = j then 1 else 0)
```

- `excess_sub_ray` · line 721 · unverified · axioms unavailable

```lean
theorem excess_sub_ray {K : ℕ} {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i)
    (j : I) : F.excess K p j = F.excess K (p - F.ray i) j + (if i = j then 1 else 0)
```

305 more declarations are in [`parallel.lean`](lean/unverified/parallel.lean).

### [`reference.lean`](lean/unverified/reference.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `finiteShell` · line 23 · unverified · axioms unavailable

```lean
theorem finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
    Finite {k : Fin ds.length → ℕ // base + weight ds k = n}
```

- `ncard_sphere` · line 60 · unverified · axioms unavailable

```lean
theorem ncard_sphere [Fintype A] (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (distance : V → ℕ) (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V | distance x = n}.ncard = ∑ a, shell (ds a) (base a) n
```

- `ncard_edist` · line 70 · unverified · axioms unavailable

```lean
theorem ncard_edist [Fintype A] (G : SimpleGraph V) (root : V)
    (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, G.edist root x = ↑(base (e x).1 + weight (ds (e x).1) (e x).2)) (n : ℕ) :
    {x : V | G.edist root x = ↑n}.ncard = ∑ a, shell (ds a) (base a) n
```

- `sum_by_class` · line 85 · unverified · axioms unavailable

```lean
theorem sum_by_class {B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label : A → B) (f : B → ℕ) :
    ∑ a, f (label a) =
      ∑ b, (Finset.univ.filter (fun a => label a = b)).card * f b
```

- `coeff_poly` · line 111 · unverified · axioms unavailable

```lean
theorem coeff_poly (p : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (poly p) = p.getD n 0
```

- `poly_add` · line 128 · unverified · axioms unavailable

```lean
theorem poly_add (p q : List ℤ) : poly (add p q) = poly p + poly q
```

- `poly_scale` · line 136 · unverified · axioms unavailable

```lean
theorem poly_scale (c : ℤ) (p : List ℤ) :
    poly (p.map (c * ·)) = PowerSeries.C c * poly p
```

- `poly_mul` · line 146 · unverified · axioms unavailable

```lean
theorem poly_mul (p q : List ℤ) : poly (mul p q) = poly p * poly q
```

- `poly_shift` · line 151 · unverified · axioms unavailable

```lean
theorem poly_shift (d : ℕ) (p : List ℤ) :
    poly (List.replicate d 0 ++ p) = PowerSeries.X ^ d * poly p
```

- `poly_difference` · line 161 · unverified · axioms unavailable

```lean
theorem poly_difference (d : ℕ) (p : List ℤ) :
    poly (difference d p) = (1-PowerSeries.X^d) * poly p
```

- `poly_factors` · line 170 · unverified · axioms unavailable

```lean
theorem poly_factors (ds : List ℕ) (p : List ℤ) :
    poly (applyFactors ds p) = factors ds * poly p
```

- `poly_trim` · line 182 · unverified · axioms unavailable

```lean
theorem poly_trim (p : List ℤ) : poly (trim p) = poly p
```

- `coefficients_of_series` · line 193 · unverified · axioms unavailable

```lean
theorem coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
    (h : poly q * PowerSeries.mk a = poly p) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), q.getD j 0 * a (n-j)) = p.getD n 0
```

- `geometric_identity` · line 207 · unverified · axioms unavailable

```lean
theorem geometric_identity (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X^d) * geometric d = 1
```

- `cancel_geometric` · line 222 · unverified · axioms unavailable

```lean
theorem cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
    factors ds * geometricProduct ds = 1
```

- `clear_groups` · line 248 · unverified · axioms unavailable

```lean
theorem clear_groups (gs : List Group) (hs : ∀ g ∈ gs,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d) :
    factors allLengths * series gs = poly (cleared gs)
```

- `lengths_valid` · line 325 · unverified · axioms unavailable

```lean
private theorem lengths_valid : ∀ g ∈ histogramGroups,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d
```

- `check_denominator` · line 329 · unverified · axioms unavailable

```lean
private theorem check_denominator :
    trim (mul multiplier denominator) = trim (applyFactors allLengths [1])
```

- `check_numerator` · line 333 · unverified · axioms unavailable

```lean
private theorem check_numerator :
    trim (cleared histogramGroups) = trim (mul multiplier numerator)
```

- `histogram_identity` · line 338 · unverified · axioms unavailable

```lean
theorem histogram_identity : poly denominator * series histogramGroups = poly numerator
```

- `shell_recurrence_of_histogram` · line 354 · unverified · axioms unavailable

```lean
theorem shell_recurrence_of_histogram
    (h : PowerSeries.mk (fun n => (coordination n : ℤ)) = series histogramGroups) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0
```

- `weighted_shell_coefficient` · line 410 · unverified · axioms unavailable

```lean
theorem weighted_shell_coefficient (ds : List ℕ) (base n : ℕ)
    (hds : ∀ d ∈ ds, 0 < d) :
    (shell ds base n : ℤ) = PowerSeries.coeff n (PowerSeries.X^base * geometricProduct ds)
```

- `base_polynomial` · line 446 · unverified · axioms unavailable

```lean
theorem base_polynomial (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) (j : Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a => label a = j), (PowerSeries.X : Series) ^ base a
```

- `sum_by_histogram` · line 457 · unverified · axioms unavailable

```lean
theorem sum_by_histogram (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    (∑ a, (PowerSeries.X : Series) ^ base a * geometricProduct (gs.get (label a)).1) =
      series gs
```

- `sphere_series_of_histogram` · line 477 · unverified · axioms unavailable

```lean
theorem sphere_series_of_histogram (G : SimpleGraph V) (root : V)
    (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (e : V ≃ Σ a, (Fin (gs.get (label a)).1.length → ℕ))
    (hpos : ∀ a d, d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist : ∀ x, G.edist root x =
      ↑(base (e x).1 + weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    PowerSeries.mk (fun n => ({x : V | G.edist root x = ↑n}.ncard : ℤ)) = series gs
```

- `histogram_weights_positive` · line 493 · unverified · axioms unavailable

```lean
private theorem histogram_weights_positive (j : Fin histogramGroups.length)
    (d : ℕ) (hd : d ∈ (histogramGroups.get j).1) : 0 < d
```

- `recurrence_of_distance_charts` · line 502 · unverified · axioms unavailable

```lean
theorem recurrence_of_distance_charts (label : A → Fin histogramGroups.length) (base : A → ℕ)
    (e : Vertex ≃ Σ a, (Fin (histogramGroups.get (label a)).1.length → ℕ))
    (hdist : ∀ v, bar.edist origin v =
      ↑(base (e v).1 + weight (histogramGroups.get (label (e v).1)).1 (e v).2))
    (hcount : ∀ j d, (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0
```

- `lattice3_ext` · line 553 · unverified · axioms unavailable

```lean
private theorem lattice3_ext {f g : Lattice3 →+ ℚ}
    (h : ∀ j, f (axis j) = g (axis j)) (p : Lattice3) : f p = g p
```

- `rowExpansion_of_axes` · line 563 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_axes (F : ConeRows I C Lattice3)
    (check : ∀ c d i a, F.row d i (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * F.row d i (F.ray j)) :
    F.RowExpansion
```

- `eval_on_axes` · line 577 · unverified · axioms unavailable

```lean
private theorem eval_on_axes (f : Lattice3 →+ ℚ) (p : Lattice3) :
    f p = ∑ k, entry k p * f (axis k)
```

- `rowExpansion_of_inverse` · line 589 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_inverse (F : ConeRows I C Lattice3)
    (check : ∀ c a k, entry k (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * entry k (F.ray j)) :
    F.RowExpansion
```

- `sandwiches_of_active` · line 615 · unverified · axioms unavailable

```lean
theorem sandwiches_of_active
    (check : ∀ c i, i ∈ F.active c → ∀ d, ∃ k : C,
      (∀ j ∈ F.active c, (if j = i then (1 : ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d, F.row k i (F.ray j) ≤ (if j = i then (1 : ℚ) else 0))) :
    F.Sandwiches
```

- `compare_on_cone` · line 630 · unverified · axioms unavailable

```lean
theorem compare_on_cone (expand : F.RowExpansion) {c d k : C} {i : I} {p : P}
    (hp : ∀ j, 0 ≤ F.row c j p)
    (hr : ∀ j ∈ F.active c, F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p
```

- `sandwich_endpoints` · line 640 · unverified · axioms unavailable

```lean
theorem sandwich_endpoints (expand : F.RowExpansion) (sand : F.Sandwiches)
    {c d : C} {p q : P} (hp : ∀ j, 0 ≤ F.row c j p) (hq : ∀ j, 0 ≤ F.row d j q)
    (i : I) : ∃ k : C, F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q
```

- `edge_drop_le` · line 657 · unverified · axioms unavailable

```lean
theorem edge_drop_le (expand : F.RowExpansion) (sand : F.Sandwiches)
    (p q : P) (i : I) (δ : ℚ) (grad : ∀ k, F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ
```

- `coord_eq_row` · line 673 · unverified · axioms unavailable

```lean
theorem coord_eq_row {c : C} {p : P} (hin : ∀ j, 0 ≤ F.row c j p) (i : I) :
    F.coord p i = F.row c i p
```

- `coord_zero` · line 676 · unverified · axioms unavailable

```lean
@[simp] theorem coord_zero (i : I) : F.coord 0 i = 0
```

- `coord_sub_ray` · line 681 · unverified · axioms unavailable

```lean
theorem coord_sub_ray {p : P} {i : I} (h : 1 ≤ F.coord p i) (j : I) :
    F.coord (p - F.ray i) j = F.coord p j - (if i = j then 1 else 0)
```

- `succ_ceil` · line 709 · unverified · axioms unavailable

```lean
private theorem succ_ceil {p : P} {i : I} (h : 1 ≤ F.coord p i)
    (j : I) : ⌈F.coord p j⌉₊ = ⌈F.coord (p - F.ray i) j⌉₊ + (if i = j then 1 else 0)
```

- `excess_sub_ray` · line 718 · unverified · axioms unavailable

```lean
theorem excess_sub_ray {K : ℕ} {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i)
    (j : I) : F.excess K p j = F.excess K (p - F.ray i) j + (if i = j then 1 else 0)
```

145 more declarations are in [`reference.lean`](lean/unverified/reference.lean).

### [`reflexive.lean`](lean/unverified/reflexive.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `finiteShell` · line 26 · unverified · axioms unavailable

```lean
theorem finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
    Finite {k : Fin ds.length → ℕ // base + weight ds k = n}
```

- `ncard_sphere` · line 63 · unverified · axioms unavailable

```lean
theorem ncard_sphere [Fintype A] (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (distance : V → ℕ) (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V | distance x = n}.ncard = ∑ a, shell (ds a) (base a) n
```

- `ncard_edist` · line 73 · unverified · axioms unavailable

```lean
theorem ncard_edist [Fintype A] (G : SimpleGraph V) (root : V)
    (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, G.edist root x = ↑(base (e x).1 + weight (ds (e x).1) (e x).2)) (n : ℕ) :
    {x : V | G.edist root x = ↑n}.ncard = ∑ a, shell (ds a) (base a) n
```

- `sum_by_class` · line 88 · unverified · axioms unavailable

```lean
theorem sum_by_class {B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label : A → B) (f : B → ℕ) :
    ∑ a, f (label a) =
      ∑ b, (Finset.univ.filter (fun a => label a = b)).card * f b
```

- `coeff_poly` · line 114 · unverified · axioms unavailable

```lean
theorem coeff_poly (p : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (poly p) = p.getD n 0
```

- `poly_add` · line 131 · unverified · axioms unavailable

```lean
theorem poly_add (p q : List ℤ) : poly (add p q) = poly p + poly q
```

- `poly_scale` · line 139 · unverified · axioms unavailable

```lean
theorem poly_scale (c : ℤ) (p : List ℤ) :
    poly (p.map (c * ·)) = PowerSeries.C c * poly p
```

- `poly_mul` · line 149 · unverified · axioms unavailable

```lean
theorem poly_mul (p q : List ℤ) : poly (mul p q) = poly p * poly q
```

- `poly_shift` · line 154 · unverified · axioms unavailable

```lean
theorem poly_shift (d : ℕ) (p : List ℤ) :
    poly (List.replicate d 0 ++ p) = PowerSeries.X ^ d * poly p
```

- `poly_difference` · line 164 · unverified · axioms unavailable

```lean
theorem poly_difference (d : ℕ) (p : List ℤ) :
    poly (difference d p) = (1-PowerSeries.X^d) * poly p
```

- `poly_factors` · line 173 · unverified · axioms unavailable

```lean
theorem poly_factors (ds : List ℕ) (p : List ℤ) :
    poly (applyFactors ds p) = factors ds * poly p
```

- `poly_trim` · line 185 · unverified · axioms unavailable

```lean
theorem poly_trim (p : List ℤ) : poly (trim p) = poly p
```

- `coefficients_of_series` · line 196 · unverified · axioms unavailable

```lean
theorem coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
    (h : poly q * PowerSeries.mk a = poly p) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), q.getD j 0 * a (n-j)) = p.getD n 0
```

- `geometric_identity` · line 210 · unverified · axioms unavailable

```lean
theorem geometric_identity (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X^d) * geometric d = 1
```

- `cancel_geometric` · line 225 · unverified · axioms unavailable

```lean
theorem cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
    factors ds * geometricProduct ds = 1
```

- `clear_groups` · line 251 · unverified · axioms unavailable

```lean
theorem clear_groups (gs : List Group) (hs : ∀ g ∈ gs,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d) :
    factors allLengths * series gs = poly (cleared gs)
```

- `lengths_valid` · line 328 · unverified · axioms unavailable

```lean
private theorem lengths_valid : ∀ g ∈ histogramGroups,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d
```

- `check_denominator` · line 332 · unverified · axioms unavailable

```lean
private theorem check_denominator :
    trim (mul multiplier denominator) = trim (applyFactors allLengths [1])
```

- `check_numerator` · line 336 · unverified · axioms unavailable

```lean
private theorem check_numerator :
    trim (cleared histogramGroups) = trim (mul multiplier numerator)
```

- `histogram_identity` · line 341 · unverified · axioms unavailable

```lean
theorem histogram_identity : poly denominator * series histogramGroups = poly numerator
```

- `shell_recurrence_of_histogram` · line 357 · unverified · axioms unavailable

```lean
theorem shell_recurrence_of_histogram
    (h : PowerSeries.mk (fun n => (coordination n : ℤ)) = series histogramGroups) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0
```

- `weighted_shell_coefficient` · line 413 · unverified · axioms unavailable

```lean
theorem weighted_shell_coefficient (ds : List ℕ) (base n : ℕ)
    (hds : ∀ d ∈ ds, 0 < d) :
    (shell ds base n : ℤ) = PowerSeries.coeff n (PowerSeries.X^base * geometricProduct ds)
```

- `base_polynomial` · line 449 · unverified · axioms unavailable

```lean
theorem base_polynomial (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) (j : Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a => label a = j), (PowerSeries.X : Series) ^ base a
```

- `sum_by_histogram` · line 460 · unverified · axioms unavailable

```lean
theorem sum_by_histogram (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    (∑ a, (PowerSeries.X : Series) ^ base a * geometricProduct (gs.get (label a)).1) =
      series gs
```

- `sphere_series_of_histogram` · line 480 · unverified · axioms unavailable

```lean
theorem sphere_series_of_histogram (G : SimpleGraph V) (root : V)
    (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (e : V ≃ Σ a, (Fin (gs.get (label a)).1.length → ℕ))
    (hpos : ∀ a d, d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist : ∀ x, G.edist root x =
      ↑(base (e x).1 + weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    PowerSeries.mk (fun n => ({x : V | G.edist root x = ↑n}.ncard : ℤ)) = series gs
```

- `histogram_weights_positive` · line 496 · unverified · axioms unavailable

```lean
private theorem histogram_weights_positive (j : Fin histogramGroups.length)
    (d : ℕ) (hd : d ∈ (histogramGroups.get j).1) : 0 < d
```

- `recurrence_of_distance_charts` · line 505 · unverified · axioms unavailable

```lean
theorem recurrence_of_distance_charts (label : A → Fin histogramGroups.length) (base : A → ℕ)
    (e : Vertex ≃ Σ a, (Fin (histogramGroups.get (label a)).1.length → ℕ))
    (hdist : ∀ v, bar.edist origin v =
      ↑(base (e v).1 + weight (histogramGroups.get (label (e v).1)).1 (e v).2))
    (hcount : ∀ j d, (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0
```

- `lattice3_ext` · line 556 · unverified · axioms unavailable

```lean
private theorem lattice3_ext {f g : Lattice3 →+ ℚ}
    (h : ∀ j, f (axis j) = g (axis j)) (p : Lattice3) : f p = g p
```

- `rowExpansion_of_axes` · line 566 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_axes (F : ConeRows I C Lattice3)
    (check : ∀ c d i a, F.row d i (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * F.row d i (F.ray j)) :
    F.RowExpansion
```

- `eval_on_axes` · line 580 · unverified · axioms unavailable

```lean
private theorem eval_on_axes (f : Lattice3 →+ ℚ) (p : Lattice3) :
    f p = ∑ k, entry k p * f (axis k)
```

- `rowExpansion_of_inverse` · line 592 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_inverse (F : ConeRows I C Lattice3)
    (check : ∀ c a k, entry k (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * entry k (F.ray j)) :
    F.RowExpansion
```

- `sandwiches_of_active` · line 618 · unverified · axioms unavailable

```lean
theorem sandwiches_of_active
    (check : ∀ c i, i ∈ F.active c → ∀ d, ∃ k : C,
      (∀ j ∈ F.active c, (if j = i then (1 : ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d, F.row k i (F.ray j) ≤ (if j = i then (1 : ℚ) else 0))) :
    F.Sandwiches
```

- `compare_on_cone` · line 633 · unverified · axioms unavailable

```lean
theorem compare_on_cone (expand : F.RowExpansion) {c d k : C} {i : I} {p : P}
    (hp : ∀ j, 0 ≤ F.row c j p)
    (hr : ∀ j ∈ F.active c, F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p
```

- `sandwich_endpoints` · line 643 · unverified · axioms unavailable

```lean
theorem sandwich_endpoints (expand : F.RowExpansion) (sand : F.Sandwiches)
    {c d : C} {p q : P} (hp : ∀ j, 0 ≤ F.row c j p) (hq : ∀ j, 0 ≤ F.row d j q)
    (i : I) : ∃ k : C, F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q
```

- `edge_drop_le` · line 660 · unverified · axioms unavailable

```lean
theorem edge_drop_le (expand : F.RowExpansion) (sand : F.Sandwiches)
    (p q : P) (i : I) (δ : ℚ) (grad : ∀ k, F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ
```

- `coord_eq_row` · line 676 · unverified · axioms unavailable

```lean
theorem coord_eq_row {c : C} {p : P} (hin : ∀ j, 0 ≤ F.row c j p) (i : I) :
    F.coord p i = F.row c i p
```

- `coord_zero` · line 679 · unverified · axioms unavailable

```lean
@[simp] theorem coord_zero (i : I) : F.coord 0 i = 0
```

- `coord_sub_ray` · line 684 · unverified · axioms unavailable

```lean
theorem coord_sub_ray {p : P} {i : I} (h : 1 ≤ F.coord p i) (j : I) :
    F.coord (p - F.ray i) j = F.coord p j - (if i = j then 1 else 0)
```

- `succ_ceil` · line 712 · unverified · axioms unavailable

```lean
private theorem succ_ceil {p : P} {i : I} (h : 1 ≤ F.coord p i)
    (j : I) : ⌈F.coord p j⌉₊ = ⌈F.coord (p - F.ray i) j⌉₊ + (if i = j then 1 else 0)
```

- `excess_sub_ray` · line 721 · unverified · axioms unavailable

```lean
theorem excess_sub_ray {K : ℕ} {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i)
    (j : I) : F.excess K p j = F.excess K (p - F.ray i) j + (if i = j then 1 else 0)
```

305 more declarations are in [`reflexive.lean`](lean/unverified/reflexive.lean).

### [`sequential.lean`](lean/unverified/sequential.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `finiteShell` · line 26 · unverified · axioms unavailable

```lean
theorem finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
    Finite {k : Fin ds.length → ℕ // base + weight ds k = n}
```

- `ncard_sphere` · line 63 · unverified · axioms unavailable

```lean
theorem ncard_sphere [Fintype A] (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (distance : V → ℕ) (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V | distance x = n}.ncard = ∑ a, shell (ds a) (base a) n
```

- `ncard_edist` · line 73 · unverified · axioms unavailable

```lean
theorem ncard_edist [Fintype A] (G : SimpleGraph V) (root : V)
    (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, G.edist root x = ↑(base (e x).1 + weight (ds (e x).1) (e x).2)) (n : ℕ) :
    {x : V | G.edist root x = ↑n}.ncard = ∑ a, shell (ds a) (base a) n
```

- `sum_by_class` · line 88 · unverified · axioms unavailable

```lean
theorem sum_by_class {B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label : A → B) (f : B → ℕ) :
    ∑ a, f (label a) =
      ∑ b, (Finset.univ.filter (fun a => label a = b)).card * f b
```

- `coeff_poly` · line 114 · unverified · axioms unavailable

```lean
theorem coeff_poly (p : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (poly p) = p.getD n 0
```

- `poly_add` · line 131 · unverified · axioms unavailable

```lean
theorem poly_add (p q : List ℤ) : poly (add p q) = poly p + poly q
```

- `poly_scale` · line 139 · unverified · axioms unavailable

```lean
theorem poly_scale (c : ℤ) (p : List ℤ) :
    poly (p.map (c * ·)) = PowerSeries.C c * poly p
```

- `poly_mul` · line 149 · unverified · axioms unavailable

```lean
theorem poly_mul (p q : List ℤ) : poly (mul p q) = poly p * poly q
```

- `poly_shift` · line 154 · unverified · axioms unavailable

```lean
theorem poly_shift (d : ℕ) (p : List ℤ) :
    poly (List.replicate d 0 ++ p) = PowerSeries.X ^ d * poly p
```

- `poly_difference` · line 164 · unverified · axioms unavailable

```lean
theorem poly_difference (d : ℕ) (p : List ℤ) :
    poly (difference d p) = (1-PowerSeries.X^d) * poly p
```

- `poly_factors` · line 173 · unverified · axioms unavailable

```lean
theorem poly_factors (ds : List ℕ) (p : List ℤ) :
    poly (applyFactors ds p) = factors ds * poly p
```

- `poly_trim` · line 185 · unverified · axioms unavailable

```lean
theorem poly_trim (p : List ℤ) : poly (trim p) = poly p
```

- `coefficients_of_series` · line 196 · unverified · axioms unavailable

```lean
theorem coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
    (h : poly q * PowerSeries.mk a = poly p) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), q.getD j 0 * a (n-j)) = p.getD n 0
```

- `geometric_identity` · line 210 · unverified · axioms unavailable

```lean
theorem geometric_identity (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X^d) * geometric d = 1
```

- `cancel_geometric` · line 225 · unverified · axioms unavailable

```lean
theorem cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
    factors ds * geometricProduct ds = 1
```

- `clear_groups` · line 251 · unverified · axioms unavailable

```lean
theorem clear_groups (gs : List Group) (hs : ∀ g ∈ gs,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d) :
    factors allLengths * series gs = poly (cleared gs)
```

- `lengths_valid` · line 328 · unverified · axioms unavailable

```lean
private theorem lengths_valid : ∀ g ∈ histogramGroups,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d
```

- `check_denominator` · line 332 · unverified · axioms unavailable

```lean
private theorem check_denominator :
    trim (mul multiplier denominator) = trim (applyFactors allLengths [1])
```

- `check_numerator` · line 336 · unverified · axioms unavailable

```lean
private theorem check_numerator :
    trim (cleared histogramGroups) = trim (mul multiplier numerator)
```

- `histogram_identity` · line 341 · unverified · axioms unavailable

```lean
theorem histogram_identity : poly denominator * series histogramGroups = poly numerator
```

- `shell_recurrence_of_histogram` · line 357 · unverified · axioms unavailable

```lean
theorem shell_recurrence_of_histogram
    (h : PowerSeries.mk (fun n => (coordination n : ℤ)) = series histogramGroups) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0
```

- `weighted_shell_coefficient` · line 413 · unverified · axioms unavailable

```lean
theorem weighted_shell_coefficient (ds : List ℕ) (base n : ℕ)
    (hds : ∀ d ∈ ds, 0 < d) :
    (shell ds base n : ℤ) = PowerSeries.coeff n (PowerSeries.X^base * geometricProduct ds)
```

- `base_polynomial` · line 449 · unverified · axioms unavailable

```lean
theorem base_polynomial (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) (j : Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a => label a = j), (PowerSeries.X : Series) ^ base a
```

- `sum_by_histogram` · line 460 · unverified · axioms unavailable

```lean
theorem sum_by_histogram (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    (∑ a, (PowerSeries.X : Series) ^ base a * geometricProduct (gs.get (label a)).1) =
      series gs
```

- `sphere_series_of_histogram` · line 480 · unverified · axioms unavailable

```lean
theorem sphere_series_of_histogram (G : SimpleGraph V) (root : V)
    (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (e : V ≃ Σ a, (Fin (gs.get (label a)).1.length → ℕ))
    (hpos : ∀ a d, d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist : ∀ x, G.edist root x =
      ↑(base (e x).1 + weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    PowerSeries.mk (fun n => ({x : V | G.edist root x = ↑n}.ncard : ℤ)) = series gs
```

- `histogram_weights_positive` · line 496 · unverified · axioms unavailable

```lean
private theorem histogram_weights_positive (j : Fin histogramGroups.length)
    (d : ℕ) (hd : d ∈ (histogramGroups.get j).1) : 0 < d
```

- `recurrence_of_distance_charts` · line 505 · unverified · axioms unavailable

```lean
theorem recurrence_of_distance_charts (label : A → Fin histogramGroups.length) (base : A → ℕ)
    (e : Vertex ≃ Σ a, (Fin (histogramGroups.get (label a)).1.length → ℕ))
    (hdist : ∀ v, bar.edist origin v =
      ↑(base (e v).1 + weight (histogramGroups.get (label (e v).1)).1 (e v).2))
    (hcount : ∀ j d, (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0
```

- `lattice3_ext` · line 556 · unverified · axioms unavailable

```lean
private theorem lattice3_ext {f g : Lattice3 →+ ℚ}
    (h : ∀ j, f (axis j) = g (axis j)) (p : Lattice3) : f p = g p
```

- `rowExpansion_of_axes` · line 566 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_axes (F : ConeRows I C Lattice3)
    (check : ∀ c d i a, F.row d i (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * F.row d i (F.ray j)) :
    F.RowExpansion
```

- `eval_on_axes` · line 580 · unverified · axioms unavailable

```lean
private theorem eval_on_axes (f : Lattice3 →+ ℚ) (p : Lattice3) :
    f p = ∑ k, entry k p * f (axis k)
```

- `rowExpansion_of_inverse` · line 592 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_inverse (F : ConeRows I C Lattice3)
    (check : ∀ c a k, entry k (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * entry k (F.ray j)) :
    F.RowExpansion
```

- `sandwiches_of_active` · line 618 · unverified · axioms unavailable

```lean
theorem sandwiches_of_active
    (check : ∀ c i, i ∈ F.active c → ∀ d, ∃ k : C,
      (∀ j ∈ F.active c, (if j = i then (1 : ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d, F.row k i (F.ray j) ≤ (if j = i then (1 : ℚ) else 0))) :
    F.Sandwiches
```

- `compare_on_cone` · line 633 · unverified · axioms unavailable

```lean
theorem compare_on_cone (expand : F.RowExpansion) {c d k : C} {i : I} {p : P}
    (hp : ∀ j, 0 ≤ F.row c j p)
    (hr : ∀ j ∈ F.active c, F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p
```

- `sandwich_endpoints` · line 643 · unverified · axioms unavailable

```lean
theorem sandwich_endpoints (expand : F.RowExpansion) (sand : F.Sandwiches)
    {c d : C} {p q : P} (hp : ∀ j, 0 ≤ F.row c j p) (hq : ∀ j, 0 ≤ F.row d j q)
    (i : I) : ∃ k : C, F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q
```

- `edge_drop_le` · line 660 · unverified · axioms unavailable

```lean
theorem edge_drop_le (expand : F.RowExpansion) (sand : F.Sandwiches)
    (p q : P) (i : I) (δ : ℚ) (grad : ∀ k, F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ
```

- `coord_eq_row` · line 676 · unverified · axioms unavailable

```lean
theorem coord_eq_row {c : C} {p : P} (hin : ∀ j, 0 ≤ F.row c j p) (i : I) :
    F.coord p i = F.row c i p
```

- `coord_zero` · line 679 · unverified · axioms unavailable

```lean
@[simp] theorem coord_zero (i : I) : F.coord 0 i = 0
```

- `coord_sub_ray` · line 684 · unverified · axioms unavailable

```lean
theorem coord_sub_ray {p : P} {i : I} (h : 1 ≤ F.coord p i) (j : I) :
    F.coord (p - F.ray i) j = F.coord p j - (if i = j then 1 else 0)
```

- `succ_ceil` · line 712 · unverified · axioms unavailable

```lean
private theorem succ_ceil {p : P} {i : I} (h : 1 ≤ F.coord p i)
    (j : I) : ⌈F.coord p j⌉₊ = ⌈F.coord (p - F.ray i) j⌉₊ + (if i = j then 1 else 0)
```

- `excess_sub_ray` · line 721 · unverified · axioms unavailable

```lean
theorem excess_sub_ray {K : ℕ} {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i)
    (j : I) : F.excess K p j = F.excess K (p - F.ray i) j + (if i = j then 1 else 0)
```

145 more declarations are in [`sequential.lean`](lean/unverified/sequential.lean).

### [`sparse-corrected.lean`](lean/sparse-corrected.lean)

**verified.**

- `OpenMath.A299896.ChartCount.finiteShell` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
  Finite { k // base + ChartCount.weight ds k = n }
```

- `OpenMath.A299896.ChartCount.ncard_sphere` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.ncard_sphere.{u_1, u_2} {A : Type u_1} {V : Type u_2} (ds : A → List ℕ) (base : A → ℕ)
  [Fintype A] (e : V ≃ (a : A) × (Fin (ds a).length → ℕ)) (distance : V → ℕ) (hpos : ∀ (a : A), ∀ d ∈ ds a, 0 < d)
  (h : ∀ (x : V), distance x = base (e x).fst + ChartCount.weight (ds (e x).fst) (e x).snd) (n : ℕ) :
  {x | distance x = n}.ncard = ∑ a, ChartCount.shell (ds a) (base a) n
```

- `OpenMath.A299896.ChartCount.ncard_edist` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.ncard_edist.{u_1, u_2} {A : Type u_1} {V : Type u_2} (ds : A → List ℕ) (base : A → ℕ)
  [Fintype A] (G : SimpleGraph V) (root : V) (e : V ≃ (a : A) × (Fin (ds a).length → ℕ))
  (hpos : ∀ (a : A), ∀ d ∈ ds a, 0 < d)
  (h : ∀ (x : V), G.edist root x = ↑(base (e x).fst + ChartCount.weight (ds (e x).fst) (e x).snd)) (n : ℕ) :
  {x | G.edist root x = ↑n}.ncard = ∑ a, ChartCount.shell (ds a) (base a) n
```

- `OpenMath.A299896.ChartCount.sum_by_class` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartCount.sum_by_class.{u_1, u_3} {A : Type u_1} {B : Type u_3} [Fintype A] [Fintype B]
  [DecidableEq B] (label : A → B) (f : B → ℕ) : ∑ a, f (label a) = ∑ b, {a | label a = b}.card * f b
```

- `OpenMath.A299896.GeneratingFunction.coeff_poly` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.coeff_poly (p : List ℤ) (n : ℕ) :
  (PowerSeries.coeff n) (GeneratingFunction.poly p) = p.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.poly_add` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_add (p q : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.add p q) = GeneratingFunction.poly p + GeneratingFunction.poly q
```

- `OpenMath.A299896.GeneratingFunction.poly_scale` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_scale (c : ℤ) (p : List ℤ) :
  GeneratingFunction.poly (List.map (fun x => c * x) p) = PowerSeries.C c * GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_mul` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_mul (p q : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.mul p q) = GeneratingFunction.poly p * GeneratingFunction.poly q
```

- `OpenMath.A299896.GeneratingFunction.poly_shift` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_shift (d : ℕ) (p : List ℤ) :
  GeneratingFunction.poly (List.replicate d 0 ++ p) = PowerSeries.X ^ d * GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_difference` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_difference (d : ℕ) (p : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.difference d p) = (1 - PowerSeries.X ^ d) * GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_factors` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_factors (ds : List ℕ) (p : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.applyFactors ds p) =
    GeneratingFunction.factors ds * GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.poly_trim` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.poly_trim (p : List ℤ) :
  GeneratingFunction.poly (GeneratingFunction.trim p) = GeneratingFunction.poly p
```

- `OpenMath.A299896.GeneratingFunction.coefficients_of_series` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
  (h : GeneratingFunction.poly q * PowerSeries.mk a = GeneratingFunction.poly p) (n : ℕ) :
  ∑ j ∈ Finset.range (n + 1), q.getD j 0 * a (n - j) = p.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.geometric_identity` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.geometric_identity (d : ℕ) (hd : 0 < d) :
  (1 - PowerSeries.X ^ d) * GeneratingFunction.geometric d = 1
```

- `OpenMath.A299896.GeneratingFunction.cancel_geometric` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
  GeneratingFunction.factors ds * GeneratingFunction.geometricProduct ds = 1
```

- `OpenMath.A299896.GeneratingFunction.clear_groups` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.clear_groups (gs : List GeneratingFunction.Group)
  (hs : ∀ g ∈ gs, (g.1 ++ GeneratingFunction.complement g.1).Perm GeneratingFunction.allLengths ∧ ∀ d ∈ g.1, 0 < d) :
  GeneratingFunction.factors GeneratingFunction.allLengths * GeneratingFunction.series gs =
    GeneratingFunction.poly (GeneratingFunction.cleared gs)
```

- `OpenMath.A299896.GeneratingFunction.lengths_valid` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.lengths_valid (g : GeneratingFunction.Group) :
  g ∈ GeneratingFunction.histogramGroups →
    (g.1 ++ GeneratingFunction.complement g.1).Perm GeneratingFunction.allLengths ∧ ∀ d ∈ g.1, 0 < d
```

- `OpenMath.A299896.GeneratingFunction.check_denominator` · line 259 · verified · axioms none

```lean
OpenMath.A299896.GeneratingFunction.check_denominator :
  GeneratingFunction.trim (GeneratingFunction.mul GeneratingFunction.multiplier denominator) =
    GeneratingFunction.trim (GeneratingFunction.applyFactors GeneratingFunction.allLengths [1])
```

- `OpenMath.A299896.GeneratingFunction.check_numerator` · line 262 · verified · axioms none

```lean
OpenMath.A299896.GeneratingFunction.check_numerator :
  GeneratingFunction.trim (GeneratingFunction.cleared GeneratingFunction.histogramGroups) =
    GeneratingFunction.trim (GeneratingFunction.mul GeneratingFunction.multiplier numerator)
```

- `OpenMath.A299896.GeneratingFunction.histogram_identity` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.histogram_identity :
  GeneratingFunction.poly denominator * GeneratingFunction.series GeneratingFunction.histogramGroups =
    GeneratingFunction.poly numerator
```

- `OpenMath.A299896.GeneratingFunction.shell_recurrence_of_histogram` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.shell_recurrence_of_histogram
  (h : (PowerSeries.mk fun n => ↑(coordination n)) = GeneratingFunction.series GeneratingFunction.histogramGroups)
  (n : ℕ) : ∑ j ∈ Finset.range (n + 1), denominator.getD j 0 * ↑(coordination (n - j)) = numerator.getD n 0
```

- `OpenMath.A299896.GeneratingFunction.weighted_shell_coefficient` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.GeneratingFunction.weighted_shell_coefficient (ds : List ℕ) (base n : ℕ) (hds : ∀ d ∈ ds, 0 < d) :
  ↑(ChartCount.shell ds base n) = (PowerSeries.coeff n) (PowerSeries.X ^ base * GeneratingFunction.geometricProduct ds)
```

- `OpenMath.A299896.ChartAssembly.base_polynomial` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.base_polynomial.{u_1} {A : Type u_1} [Fintype A] (gs : List GeneratingFunction.Group)
  (label : A → Fin gs.length) (base : A → ℕ)
  (h : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card)
  (j : Fin gs.length) : GeneratingFunction.poly (gs.get j).2 = ∑ a with label a = j, PowerSeries.X ^ base a
```

- `OpenMath.A299896.ChartAssembly.sum_by_histogram` · line 363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.sum_by_histogram.{u_1} {A : Type u_1} [Fintype A] (gs : List GeneratingFunction.Group)
  (label : A → Fin gs.length) (base : A → ℕ)
  (h : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card) :
  ∑ a, PowerSeries.X ^ base a * GeneratingFunction.geometricProduct (gs.get (label a)).1 = GeneratingFunction.series gs
```

- `OpenMath.A299896.ChartAssembly.sphere_series_of_histogram` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.sphere_series_of_histogram.{u_1, u_2} {A : Type u_1} {V : Type u_2} [Fintype A]
  (G : SimpleGraph V) (root : V) (gs : List GeneratingFunction.Group) (label : A → Fin gs.length) (base : A → ℕ)
  (e : V ≃ (a : A) × (Fin (gs.get (label a)).1.length → ℕ)) (hpos : ∀ (a : A), ∀ d ∈ (gs.get (label a)).1, 0 < d)
  (hdist : ∀ (x : V), G.edist root x = ↑(base (e x).fst + ChartCount.weight (gs.get (label (e x).fst)).1 (e x).snd))
  (hcount : ∀ (j : Fin gs.length) (d : ℕ), (gs.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card) :
  (PowerSeries.mk fun n => ↑{x | G.edist root x = ↑n}.ncard) = GeneratingFunction.series gs
```

- `OpenMath.A299896.ChartAssembly.histogram_weights_positive` · line 394 · verified · axioms `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.histogram_weights_positive (j : Fin GeneratingFunction.histogramGroups.length) (d : ℕ)
  (hd : d ∈ (GeneratingFunction.histogramGroups.get j).1) : 0 < d
```

- `OpenMath.A299896.ChartAssembly.recurrence_of_distance_charts` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ChartAssembly.recurrence_of_distance_charts.{u_1} {A : Type u_1} [Fintype A]
  (label : A → Fin GeneratingFunction.histogramGroups.length) (base : A → ℕ)
  (e : Vertex ≃ (a : A) × (Fin (GeneratingFunction.histogramGroups.get (label a)).1.length → ℕ))
  (hdist :
    ∀ (v : Vertex),
      bar.edist OMA.S_oeis_a299896.origin v =
        ↑(base (e v).fst + ChartCount.weight (GeneratingFunction.histogramGroups.get (label (e v).fst)).1 (e v).snd))
  (hcount :
    ∀ (j : Fin GeneratingFunction.histogramGroups.length) (d : ℕ),
      (GeneratingFunction.histogramGroups.get j).2.getD d 0 = ↑{a | label a = j ∧ base a = d}.card)
  (n : ℕ) : ∑ j ∈ Finset.range (n + 1), denominator.getD j 0 * ↑(coordination (n - j)) = numerator.getD n 0
```

- `OpenMath.A299896.ConeRows.inactive` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.inactive.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (self : ConeRows I C P) (c : C) (i : I) : i ∉ self.active c → self.row c i = 0
```

- `OpenMath.A299896.ConeRows.dual` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.dual.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I] [DecidableEq I]
  [AddCommGroup P] (self : ConeRows I C P) (c : C) (i : I) :
  i ∈ self.active c → ∀ (j : I), (self.row c j) (self.ray i) = if i = j then 1 else 0
```

- `OpenMath.A299896.ConeRows.covers` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.covers.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (self : ConeRows I C P) (p : P) (i : I) : 0 ≤ (self.row (self.chart p) i) p
```

- `OpenMath.A299896.RationalFan.agree` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.RationalFan.agree.{u_5, u_6, u_7} {I : Type u_5} {C : Type u_6} {P : Type u_7} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (self : RationalFan I C P) (c d : C) (p : P) :
  (∀ (i : I), 0 ≤ (self.row c i) p) → (∀ (i : I), 0 ≤ (self.row d i) p) → ∀ (i : I), (self.row c i) p = (self.row d i) p
```

- `OpenMath.A299896.ConeRows.lattice3_ext` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.lattice3_ext {f g : ConeRows.Lattice3 →+ ℚ}
  (h : ∀ (j : Fin 3), f (ConeRows.axis j) = g (ConeRows.axis j)) (p : ConeRows.Lattice3) : f p = g p
```

- `OpenMath.A299896.ConeRows.rowExpansion_of_axes` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.rowExpansion_of_axes.{u_1, u_2} {I : Type u_1} {C : Type u_2} [Fintype I] [DecidableEq I]
  (F : ConeRows I C ConeRows.Lattice3)
  (check :
    ∀ (c d : C) (i : I) (a : Fin 3),
      (F.row d i) (ConeRows.axis a) = ∑ j ∈ F.active c, (F.row c j) (ConeRows.axis a) * (F.row d i) (F.ray j)) :
  F.RowExpansion
```

- `OpenMath.A299896.ConeRows.eval_on_axes` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.eval_on_axes (f : ConeRows.Lattice3 →+ ℚ) (p : ConeRows.Lattice3) :
  f p = ∑ k, ConeRows.entry k p * f (ConeRows.axis k)
```

- `OpenMath.A299896.ConeRows.rowExpansion_of_inverse` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.rowExpansion_of_inverse.{u_1, u_2} {I : Type u_1} {C : Type u_2} [Fintype I] [DecidableEq I]
  (F : ConeRows I C ConeRows.Lattice3)
  (check :
    ∀ (c : C) (a k : Fin 3),
      ConeRows.entry k (ConeRows.axis a) =
        ∑ j ∈ F.active c, (F.row c j) (ConeRows.axis a) * ConeRows.entry k (F.ray j)) :
  F.RowExpansion
```

- `OpenMath.A299896.ConeRows.sandwiches_of_active` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.sandwiches_of_active.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : ConeRows I C P)
  (check :
    ∀ (c : C),
      ∀ i ∈ F.active c,
        ∀ (d : C),
          ∃ k,
            (∀ j ∈ F.active c, (if j = i then 1 else 0) ≤ (F.row k i) (F.ray j)) ∧
              ∀ j ∈ F.active d, (F.row k i) (F.ray j) ≤ if j = i then 1 else 0) :
  F.Sandwiches
```

- `OpenMath.A299896.ConeRows.compare_on_cone` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.compare_on_cone.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : ConeRows I C P) (expand : F.RowExpansion) {c d k : C} {i : I} {p : P}
  (hp : ∀ (j : I), 0 ≤ (F.row c j) p) (hr : ∀ j ∈ F.active c, (F.row d i) (F.ray j) ≤ (F.row k i) (F.ray j)) :
  (F.row d i) p ≤ (F.row k i) p
```

- `OpenMath.A299896.ConeRows.sandwich_endpoints` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.sandwich_endpoints.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : ConeRows I C P) (expand : F.RowExpansion) (sand : F.Sandwiches) {c d : C}
  {p q : P} (hp : ∀ (j : I), 0 ≤ (F.row c j) p) (hq : ∀ (j : I), 0 ≤ (F.row d j) q) (i : I) :
  ∃ k, (F.row c i) p ≤ (F.row k i) p ∧ (F.row k i) q ≤ (F.row d i) q
```

- `OpenMath.A299896.ConeRows.edge_drop_le` · line 507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.ConeRows.edge_drop_le.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : ConeRows I C P) (expand : F.RowExpansion) (sand : F.Sandwiches) (p q : P)
  (i : I) (δ : ℚ) (grad : ∀ (k : C), (F.row k i) (p - q) ≤ δ) : (F.row (F.chart p) i) p - (F.row (F.chart q) i) q ≤ δ
```

- `OpenMath.A299896.RationalFan.coord_eq_row` · line 518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OpenMath.A299896.RationalFan.coord_eq_row.{u_1, u_2, u_3} {I : Type u_1} {C : Type u_2} {P : Type u_3} [Fintype I]
  [DecidableEq I] [AddCommGroup P] (F : RationalFan I C P) {c : C} {p : P} (hin : ∀ (j : I), 0 ≤ (F.row c j) p)
  (i : I) : F.coord p i = (F.row c i) p
```

- `OpenMath.A299896.Quick.quickAt_eq
` · line 6293 · verified · axioms `propext`

```lean
OpenMath.A299896.Quick.quickAt_eq
  (hval : ∀ (p : BarData.Vec) (s : Fin 48), Quick.val (↑s) (Quick.row p) = BarTable.distance p s) (p : BarData.Vec)
  (s : Fin 48) : Quick.quickAt p s = BarTable.localOK p s
```

679 more declarations are in [`sparse-corrected.lean`](lean/sparse-corrected.lean).

### [`sparse-full.lean`](lean/unverified/sparse-full.lean)

**unverified — fails.**

First error

> Details omitted by the publication scan.

- `finiteShell` · line 10 · unverified · axioms unavailable

```lean
theorem finiteShell (ds:List ℕ) (base n:ℕ) (hpos:∀ d ∈ ds,0 < d) :
    Finite {k:Fin ds.length → ℕ // base+weight ds k=n}
```

- `ncard_sphere` · line 39 · unverified · axioms unavailable

```lean
theorem ncard_sphere [Fintype A] (e:V ≃ Σ a,(Fin (ds a).length → ℕ))
    (distance:V → ℕ) (hpos:∀ a d,d ∈ ds a → 0 < d)
    (h:∀ x,distance x=base (e x).1+weight (ds (e x).1) (e x).2) (n:ℕ) :
    {x:V | distance x=n}.ncard=∑ a,shell (ds a) (base a) n
```

- `ncard_edist` · line 47 · unverified · axioms unavailable

```lean
theorem ncard_edist [Fintype A] (G:SimpleGraph V) (root:V)
    (e:V ≃ Σ a,(Fin (ds a).length → ℕ))
    (hpos:∀ a d,d ∈ ds a → 0 < d)
    (h:∀ x,G.edist root x=↑(base (e x).1+weight (ds (e x).1) (e x).2)) (n:ℕ) :
    {x:V | G.edist root x=↑n}.ncard=∑ a,shell (ds a) (base a) n
```

- `sum_by_class` · line 59 · unverified · axioms unavailable

```lean
theorem sum_by_class {B:Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label:A → B) (f:B → ℕ) :
    ∑ a,f (label a) =
      ∑ b,(Finset.univ.filter (fun a=>label a=b)).card*f b
```

- `coeff_poly` · line 79 · unverified · axioms unavailable

```lean
theorem coeff_poly (p:List ℤ) (n:ℕ) :
    PowerSeries.coeff n (poly p)=p.getD n 0
```

- `poly_add` · line 94 · unverified · axioms unavailable

```lean
theorem poly_add (p q:List ℤ):poly (add p q)=poly p+poly q
```

- `poly_scale` · line 101 · unverified · axioms unavailable

```lean
theorem poly_scale (c:ℤ) (p:List ℤ) :
    poly (p.map (c*·))=PowerSeries.C c*poly p
```

- `poly_mul` · line 109 · unverified · axioms unavailable

```lean
theorem poly_mul (p q:List ℤ):poly (mul p q)=poly p*poly q
```

- `poly_shift` · line 113 · unverified · axioms unavailable

```lean
theorem poly_shift (d:ℕ) (p:List ℤ) :
    poly (List.replicate d 0 ++ p)=PowerSeries.X ^ d*poly p
```

- `poly_difference` · line 120 · unverified · axioms unavailable

```lean
theorem poly_difference (d:ℕ) (p:List ℤ) :
    poly (difference d p)=(1-PowerSeries.X^d)*poly p
```

- `poly_factors` · line 126 · unverified · axioms unavailable

```lean
theorem poly_factors (ds:List ℕ) (p:List ℤ) :
    poly (applyFactors ds p)=factors ds*poly p
```

- `poly_trim` · line 136 · unverified · axioms unavailable

```lean
theorem poly_trim (p:List ℤ):poly (trim p)=poly p
```

- `coefficients_of_series` · line 145 · unverified · axioms unavailable

```lean
theorem coefficients_of_series (p q:List ℤ) (a:ℕ → ℤ)
    (h:poly q*PowerSeries.mk a=poly p) (n:ℕ) :
    (∑ j ∈ Finset.range (n+1),q.getD j 0*a (n-j))=p.getD n 0
```

- `geometric_identity` · line 155 · unverified · axioms unavailable

```lean
theorem geometric_identity (d:ℕ) (hd:0 < d) :
    (1 - PowerSeries.X^d)*geometric d=1
```

- `cancel_geometric` · line 168 · unverified · axioms unavailable

```lean
theorem cancel_geometric (ds:List ℕ) (h:∀ d ∈ ds,0 < d) :
    factors ds*geometricProduct ds=1
```

- `clear_groups` · line 186 · unverified · axioms unavailable

```lean
theorem clear_groups (gs:List Group) (hs:∀ g ∈ gs,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1,0 < d) :
    factors allLengths*series gs=poly (cleared gs)
```

- `lengths_valid` · line 256 · unverified · axioms unavailable

```lean
private theorem lengths_valid:∀ g ∈ histogramGroups,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1,0 < d
```

- `check_denominator` · line 259 · unverified · axioms unavailable

```lean
private theorem check_denominator :
    trim (mul multiplier denominator)=trim (applyFactors allLengths [1])
```

- `check_numerator` · line 262 · unverified · axioms unavailable

```lean
private theorem check_numerator :
    trim (cleared histogramGroups)=trim (mul multiplier numerator)
```

- `histogram_identity` · line 265 · unverified · axioms unavailable

```lean
theorem histogram_identity:poly denominator*series histogramGroups=poly numerator
```

- `shell_recurrence_of_histogram` · line 278 · unverified · axioms unavailable

```lean
theorem shell_recurrence_of_histogram
    (h:PowerSeries.mk (fun n=>(coordination n:ℤ))=series histogramGroups) :
    ∀ n:ℕ,(∑ j ∈ Finset.range (n+1),denominator.getD j 0*(coordination (n-j):ℤ)) =
      numerator.getD n 0
```

- `weighted_shell_coefficient` · line 327 · unverified · axioms unavailable

```lean
theorem weighted_shell_coefficient (ds:List ℕ) (base n:ℕ)
    (hds:∀ d ∈ ds,0 < d) :
    (shell ds base n:ℤ)=PowerSeries.coeff n (PowerSeries.X^base*geometricProduct ds)
```

- `base_polynomial` · line 355 · unverified · axioms unavailable

```lean
theorem base_polynomial (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (h:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a=>label a=j ∧ base a=d)).card) (j:Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a=>label a=j),(PowerSeries.X:Series) ^ base a
```

- `sum_by_histogram` · line 363 · unverified · axioms unavailable

```lean
theorem sum_by_histogram (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (h:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a=>label a=j ∧ base a=d)).card) :
    (∑ a,(PowerSeries.X:Series) ^ base a*geometricProduct (gs.get (label a)).1) =
      series gs
```

- `sphere_series_of_histogram` · line 380 · unverified · axioms unavailable

```lean
theorem sphere_series_of_histogram (G:SimpleGraph V) (root:V)
    (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (e:V ≃ Σ a,(Fin (gs.get (label a)).1.length → ℕ))
    (hpos:∀ a d,d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist:∀ x,G.edist root x =
      ↑(base (e x).1+weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a=>label a=j ∧ base a=d)).card) :
    PowerSeries.mk (fun n=>({x:V | G.edist root x=↑n}.ncard:ℤ))=series gs
```

- `histogram_weights_positive` · line 394 · unverified · axioms unavailable

```lean
private theorem histogram_weights_positive (j:Fin histogramGroups.length)
    (d:ℕ) (hd:d ∈ (histogramGroups.get j).1):0 < d
```

- `recurrence_of_distance_charts` · line 399 · unverified · axioms unavailable

```lean
theorem recurrence_of_distance_charts (label:A → Fin histogramGroups.length) (base:A → ℕ)
    (e:Vertex ≃ Σ a,(Fin (histogramGroups.get (label a)).1.length → ℕ))
    (hdist:∀ v,bar.edist origin v =
      ↑(base (e v).1+weight (histogramGroups.get (label (e v).1)).1 (e v).2))
    (hcount:∀ j d,(histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a=>label a=j ∧ base a=d)).card) :
    ∀ n:ℕ,(∑ j ∈ Finset.range (n+1),denominator.getD j 0*(coordination (n-j):ℤ)) =
      numerator.getD n 0
```

- `lattice3_ext` · line 431 · unverified · axioms unavailable

```lean
private theorem lattice3_ext {f g:Lattice3 →+ ℚ}
    (h:∀ j,f (axis j)=g (axis j)) (p:Lattice3):f p=g p
```

- `rowExpansion_of_axes` · line 438 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_axes (F:ConeRows I C Lattice3)
    (check:∀ c d i a,F.row d i (axis a) =
      ∑ j ∈ F.active c,F.row c j (axis a)*F.row d i (F.ray j)) :
    F.RowExpansion
```

- `eval_on_axes` · line 449 · unverified · axioms unavailable

```lean
private theorem eval_on_axes (f:Lattice3 →+ ℚ) (p:Lattice3) :
    f p=∑ k,entry k p*f (axis k)
```

- `rowExpansion_of_inverse` · line 457 · unverified · axioms unavailable

```lean
theorem rowExpansion_of_inverse (F:ConeRows I C Lattice3)
    (check:∀ c a k,entry k (axis a) =
      ∑ j ∈ F.active c,F.row c j (axis a)*entry k (F.ray j)) :
    F.RowExpansion
```

- `sandwiches_of_active` · line 476 · unverified · axioms unavailable

```lean
theorem sandwiches_of_active
    (check:∀ c i,i ∈ F.active c → ∀ d,∃ k:C,
      (∀ j ∈ F.active c,(if j=i then (1:ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d,F.row k i (F.ray j) ≤ (if j=i then (1:ℚ) else 0))) :
    F.Sandwiches
```

- `compare_on_cone` · line 490 · unverified · axioms unavailable

```lean
theorem compare_on_cone (expand:F.RowExpansion) {c d k:C} {i:I} {p:P}
    (hp:∀ j,0 ≤ F.row c j p)
    (hr:∀ j ∈ F.active c,F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p
```

- `sandwich_endpoints` · line 496 · unverified · axioms unavailable

```lean
theorem sandwich_endpoints (expand:F.RowExpansion) (sand:F.Sandwiches)
    {c d:C} {p q:P} (hp:∀ j,0 ≤ F.row c j p) (hq:∀ j,0 ≤ F.row d j q)
    (i:I):∃ k:C,F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q
```

- `edge_drop_le` · line 507 · unverified · axioms unavailable

```lean
theorem edge_drop_le (expand:F.RowExpansion) (sand:F.Sandwiches)
    (p q:P) (i:I) (δ:ℚ) (grad:∀ k,F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ
```

- `coord_eq_row` · line 518 · unverified · axioms unavailable

```lean
theorem coord_eq_row {c:C} {p:P} (hin:∀ j,0 ≤ F.row c j p) (i:I) :
    F.coord p i=F.row c i p
```

- `coord_zero` · line 520 · unverified · axioms unavailable

```lean
@[simp] theorem coord_zero (i:I):F.coord 0 i=0
```

- `coord_sub_ray` · line 521 · unverified · axioms unavailable

```lean
theorem coord_sub_ray {p:P} {i:I} (h:1 ≤ F.coord p i) (j:I) :
    F.coord (p - F.ray i) j=F.coord p j - (if i=j then 1 else 0)
```

- `succ_ceil` · line 543 · unverified · axioms unavailable

```lean
private theorem succ_ceil {p:P} {i:I} (h:1 ≤ F.coord p i)
    (j:I):⌈F.coord p j⌉₊=⌈F.coord (p - F.ray i) j⌉₊+(if i=j then 1 else 0)
```

- `excess_sub_ray` · line 551 · unverified · axioms unavailable

```lean
theorem excess_sub_ray {K:ℕ} {p:P} {i:I} (h₁:1 ≤ F.coord p i) (h:(K:ℚ) < F.coord p i)
    (j:I):F.excess K p j=F.excess K (p - F.ray i) j+(if i=j then 1 else 0)
```

671 more declarations are in [`sparse-full.lean`](lean/unverified/sparse-full.lean).

## Beaten and unfiled work

- [`oeis-a299896.lean`](beaten/oeis-a299896.lean) · beaten · Proof attempt for A299896: Coordination sequence for "bar" 3D tiling with respect to second type of node. · `type_of% @OMA.S_oeis_a299896.main` · **rejected · 20-minute limit reached** · axioms unavailable · Different file merged first · 09ff726c578 cdev9 Wed Dec 9 16:13:26 2026 -0500 · Site reports solved by cdev9 on 2026-12-10 · 2026-12-09 · dropped-by-review · Review flagged reliance on another contributor’s work
