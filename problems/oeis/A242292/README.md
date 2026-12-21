# oeis-a242292

A242292: Least prime divisor of 2^n - n which does not divide any 2^k - k with 0 < k < n, or 1 if such a primitive prime divisor of 2^n - n

[Left to Solve](https://lefttosolve.com/p/oeis-a242292) · [OEIS A242292](https://oeis.org/A242292)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T09:17:11Z
- Time spent · 244 min
- Outcome · checkpoint → checkpoint → released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** 21/100

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-14T09:17:11Z · checkpoint · round 1 · closeness 12 · new-lemmas 238 · continue 1 · stall 0 · 119m
- 2026-12-14T11:16:22Z · checkpoint · round 2 · closeness 21 · new-lemmas 384 · continue 1 · stall 0 · 238m
- 2026-12-14T11:22:15Z · released · 244m

**Lean files.** [`above.lean`](lean/above.lean), [`addBlock0.lean`](lean/unverified/addBlock0.lean), [`addBlock1.lean`](lean/unverified/addBlock1.lean), [`addBlock2.lean`](lean/unverified/addBlock2.lean), [`addBlock3.lean`](lean/unverified/addBlock3.lean), [`agg2.lean`](lean/agg2.lean), [`aggregate.lean`](lean/aggregate.lean), [`analytic.lean`](lean/analytic.lean), [`api.lean`](lean/unverified/api.lean), [`api2.lean`](lean/unverified/api2.lean), [`api3.lean`](lean/unverified/api3.lean), [`api5.lean`](lean/unverified/api5.lean), [`apiGap.lean`](lean/unverified/apiGap.lean), [`axis.lean`](lean/axis.lean), [`bapi.lean`](lean/unverified/bapi.lean), [`bapi2.lean`](lean/unverified/bapi2.lean), [`bapi3.lean`](lean/unverified/bapi3.lean), [`base2.lean`](lean/base2.lean), [`bench.lean`](lean/bench.lean), [`benchFast.lean`](lean/benchFast.lean), [`bivar.lean`](lean/bivar.lean), [`box.lean`](lean/box.lean), [`check.lean`](lean/unverified/check.lean), [`check4.lean`](lean/unverified/check4.lean), [`checkChunks.lean`](lean/checkChunks.lean), [`checkExtras.lean`](lean/unverified/checkExtras.lean), [`checkPrimeBasics.lean`](lean/checkPrimeBasics.lean), [`chunkRun.lean`](lean/chunkRun.lean), [`chunkSound.lean`](lean/unverified/chunkSound.lean), [`chunks.lean`](lean/unverified/chunks.lean), [`clean.lean`](lean/clean.lean), [`collide.lean`](lean/collide.lean), [`composite.lean`](lean/composite.lean), [`conclusion.lean`](lean/unverified/conclusion.lean), [`count.lean`](lean/unverified/count.lean), [`count2.lean`](lean/count2.lean), [`countTest.lean`](lean/countTest.lean), [`cube.lean`](lean/cube.lean), [`data.lean`](lean/data.lean), [`dataCheck.lean`](lean/unverified/dataCheck.lean), [`delete.lean`](lean/delete.lean), [`detapi.lean`](lean/unverified/detapi.lean), [`dominant.lean`](lean/dominant.lean), [`encode.lean`](lean/encode.lean), [`example2.lean`](lean/unverified/example2.lean), [`extra0.lean`](lean/unverified/extra0.lean), [`extra1.lean`](lean/unverified/extra1.lean), [`extra2.lean`](lean/unverified/extra2.lean), [`extra3.lean`](lean/unverified/extra3.lean), [`extraBody.lean`](lean/unverified/extraBody.lean), [`extraProof.lean`](lean/extraProof.lean), [`extraRun0.lean`](lean/extraRun0.lean), [`extraRun1.lean`](lean/extraRun1.lean), [`extraRun2.lean`](lean/extraRun2.lean), [`extraRun3.lean`](lean/extraRun3.lean), [`far.lean`](lean/unverified/far.lean), [`farRun.lean`](lean/farRun.lean), [`fast.lean`](lean/unverified/fast.lean), [`fastProof.lean`](lean/unverified/fastProof.lean), [`fdiff.lean`](lean/fdiff.lean), [`finish.lean`](lean/unverified/finish.lean), [`finite.lean`](lean/unverified/finite.lean), [`fixed.lean`](lean/fixed.lean), [`flex.lean`](lean/flex.lean), [`fraction.lean`](lean/fraction.lean), [`gap.lean`](lean/unverified/gap.lean), [`gapApi.lean`](lean/unverified/gapApi.lean), [`gapChecks.lean`](lean/unverified/gapChecks.lean), [`gapOdd.lean`](lean/unverified/gapOdd.lean), [`general.lean`](lean/general.lean), [`goodApi.lean`](lean/goodApi.lean), [`groups.lean`](lean/groups.lean), [`growth.lean`](lean/growth.lean), [`ia.lean`](lean/unverified/ia.lean), [`interp.lean`](lean/interp.lean), [`interpApi.lean`](lean/unverified/interpApi.lean), [`lift.lean`](lean/unverified/lift.lean), [`lift2.lean`](lean/unverified/lift2.lean), [`liftRun.lean`](lean/liftRun.lean), [`liftpower.lean`](lean/unverified/liftpower.lean), [`lightFinal.lean`](lean/lightFinal.lean), [`linePoly.lean`](lean/linePoly.lean), [`lprun.lean`](lean/lprun.lean), [`lteapi.lean`](lean/unverified/lteapi.lean), [`mapi.lean`](lean/unverified/mapi.lean), [`merRun.lean`](lean/merRun.lean), [`merheader.lean`](lean/merheader.lean), [`mers.lean`](lean/unverified/mers.lean), [`mixRun.lean`](lean/mixRun.lean), [`mixed.lean`](lean/unverified/mixed.lean), [`modApi.lean`](lean/modApi.lean), [`normalize.lean`](lean/normalize.lean), [`oddApi.lean`](lean/oddApi.lean), [`offset.lean`](lean/offset.lean), [`oldall.lean`](lean/oldall.lean), [`oneclass.lean`](lean/oneclass.lean), [`pair.lean`](lean/unverified/pair.lean), [`pairApi.lean`](lean/unverified/pairApi.lean), [`pairRun.lean`](lean/pairRun.lean), [`pairSize.lean`](lean/pairSize.lean), [`paramApi.lean`](lean/unverified/paramApi.lean), [`partial.lean`](lean/unverified/partial.lean), [`peak.lean`](lean/unverified/peak.lean), [`peakOrig.lean`](lean/unverified/peakOrig.lean), [`peakRun.lean`](lean/peakRun.lean), [`peakTwo.lean`](lean/peakTwo.lean), [`perfect.lean`](lean/perfect.lean), [`plane.lean`](lean/plane.lean), [`planeCount.lean`](lean/planeCount.lean), [`planePoly.lean`](lean/planePoly.lean), [`precise.lean`](lean/precise.lean), [`primeRun.lean`](lean/primeRun.lean), [`primeTest.lean`](lean/unverified/primeTest.lean), [`provefast.lean`](lean/provefast.lean), [`quickAll.lean`](lean/quickAll.lean), [`quot.lean`](lean/quot.lean), [`r2assembly.lean`](lean/unverified/r2assembly.lean), [`r2base.lean`](lean/unverified/r2base.lean), [`r2body.lean`](lean/unverified/r2body.lean), [`r2post.lean`](lean/unverified/r2post.lean), [`r2test.lean`](lean/r2test.lean), [`r2wide.lean`](lean/unverified/r2wide.lean), [`rank.lean`](lean/rank.lean), [`rational.lean`](lean/rational.lean), [`rbound.lean`](lean/rbound.lean), [`realPair.lean`](lean/realPair.lean), [`reapi.lean`](lean/unverified/reapi.lean), [`rect.lean`](lean/rect.lean), [`relatedCheck.lean`](lean/unverified/relatedCheck.lean), [`rgrid.lean`](lean/rgrid.lean), [`round1.lean`](lean/unverified/round1.lean), [`round2.lean`](lean/unverified/round2.lean), [`run.lean`](lean/run.lean), [`runExample2.lean`](lean/runExample2.lean), [`runcheck.lean`](lean/runcheck.lean), [`rungap.lean`](lean/rungap.lean), [`Salvage.lean`](lean/unverified/Salvage.lean), [`scan.lean`](lean/unverified/scan.lean), [`shear.lean`](lean/shear.lean), [`single.lean`](lean/single.lean), [`smallpower.lean`](lean/smallpower.lean), [`sourceAPI.lean`](lean/unverified/sourceAPI.lean), [`sourceRun.lean`](lean/sourceRun.lean), [`sources.lean`](lean/unverified/sources.lean), [`sparse.lean`](lean/unverified/sparse.lean), [`sparseInterval.lean`](lean/unverified/sparseInterval.lean), [`sparseRun.lean`](lean/sparseRun.lean), [`specific.lean`](lean/unverified/specific.lean), [`specificRun.lean`](lean/specificRun.lean), [`steep.lean`](lean/steep.lean), [`testfinite.lean`](lean/testfinite.lean), [`twoOdd.lean`](lean/twoOdd.lean), [`upper.lean`](lean/unverified/upper.lean), [`upperRun.lean`](lean/unverified/upperRun.lean), [`vdm.lean`](lean/vdm.lean), [`weight.lean`](lean/weight.lean), [`wider.lean`](lean/unverified/wider.lean), [`wrap.lean`](lean/unverified/wrap.lean)

## Lemma index

### [`above.lean`](lean/above.lean)

**verified (not standalone, imports `delete.lean`).**

- `PrimeCollision.cut_iff` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cut_iff {n L : ℕ} (hl : 0 < L) (a : ℕ) : a ≤ PrimeCollision.cut n L ↔ a ^ 2 * L ^ 32 ≤ n
```

- `PrimeCollision.cut_bounds` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cut_bounds {n L : ℕ} (h : PrimeCollision.PairGrid.Large n L) :
  L ≤ PrimeCollision.cut n L ∧ PrimeCollision.cut n L ^ 2 * L ^ 32 ≤ n ∧ PrimeCollision.cut n L ≤ n
```

- `PrimeCollision.small_cube` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_cube {n L p : ℕ} (h : PrimeCollision.PairGrid.Large n L) (hn : 2 ^ L ≤ n ^ 2)
  (hp : p ^ 32 < 2 ^ L) : p ^ 3 * L ^ 4 ≤ PrimeCollision.cut n L
```

- `PrimeCollision.cut_power` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cut_power {n L p : ℕ} (h : PrimeCollision.PairGrid.Large n L) (hn : 2 ^ L ≤ n ^ 2) (hp : Nat.Prime p)
  (hpa : p ≤ PrimeCollision.cut n L) : p ^ (2 ^ n - n).factorization p ≤ 2 ^ (2 ^ 49 * PrimeCollision.cut n L)
```

- `PrimeCollision.cofactor_cut` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cofactor_cut {n L p X M : ℕ} (h : PrimeCollision.PairGrid.Large n L) (hn : 2 ^ L ≤ n ^ 2)
  (hh : PrimeCollision.PairGrid.Portion n L M X) (hp : Nat.Prime p) (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  Nat.log 2 (PrimeCollision.PairGrid.cofactor X p) ≤
    2 ^ 49 * PrimeCollision.cut n L ^ 2 +
      2 * L * PrimeCollision.rootWidth n L * PrimeCollision.aboveCount (2 ^ n - n) (PrimeCollision.cut n L) p
```

- `PrimeCollision.above_square` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.above_square {n L p : ℕ} (h : PrimeCollision.PairGrid.Large n L) (hn : 2 ^ L ≤ n ^ 2) (hp : Nat.Prime p)
  (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  n < 256 * L ^ 53 * PrimeCollision.aboveCount (2 ^ n - n) (PrimeCollision.cut n L) p ^ 2
```

- `PrimeCollision.log_large` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.log_large {n : ℕ} (hn : 2 ^ 1024 ≤ n) :
  PrimeCollision.PairGrid.Large n (Nat.log 2 n + 1) ∧ 2 ^ (Nat.log 2 n + 1) ≤ n ^ 2
```

- `PrimeCollision.primitive_of_above` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_above {n p : ℕ} (hn : 2 ^ 1024 ≤ n) (hp : Nat.Prime p)
  (hc :
    256 * (Nat.log 2 n + 1) ^ 53 *
        PrimeCollision.aboveCount (2 ^ n - n) (PrimeCollision.cut n (Nat.log 2 n + 1)) p ^ 2 ≤
      n) :
  ∃ q, OMA.S_oeis_a242292.Prim n q
```

- `PrimeCollision.second_factor` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.second_factor {n p : ℕ} (hn : 2 ^ 1024 ≤ n) (hp : Nat.Prime p)
  (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  ∃ q, Nat.Prime q ∧ q ∣ 2 ^ n - n ∧ q ≠ p ∧ n < q ^ 2 * (Nat.log 2 n + 1) ^ 32
```

- `PrimeCollision.two_large_necessary` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.two_large_necessary {n : ℕ} (hn : 2 ^ 1024 ≤ n) (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  ∃ p q,
    Nat.Prime p ∧
      Nat.Prime q ∧
        p ∣ 2 ^ n - n ∧ q ∣ 2 ^ n - n ∧ p ≠ q ∧ n < p ^ 2 * (Nat.log 2 n + 1) ^ 32 ∧ n < q ^ 2 * (Nat.log 2 n + 1) ^ 32
```

### [`addBlock0.lean`](lean/unverified/addBlock0.lean)

**unverified — fails.**

First error

> Unknown identifier `blockProd`

- `extraC0` · line 8 · unverified · axioms unavailable

```lean
theorem extraC0 : fastSweep 65537 12 extraW0 = true
```

- `block_65537_aux` · line 10 · unverified · axioms unavailable

```lean
theorem block_65537_aux (hc : fastSweep 65537 12 extraW0 = true)
    {n : ℕ} (hn : 65537 ≤ n) (hu : n ≤ 69632)
    (h : ¬∃ p, Prim n p) : n ∈ ({1,5,16} : Finset ℕ)
```

- `extend_69632` · line 33 · unverified · axioms unavailable

```lean
theorem extend_69632
    (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 65536 → (¬∃ p, Prim x p) → x ∈ ({1,5,16} : Finset ℕ))
    (hc : fastSweep 65537 12 extraW0 = true)
    {x : ℕ} (hx : 0 < x) (hu : x ≤ 69632)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ)
```

- `prefix_69632` · line 42 · unverified · axioms unavailable

```lean
theorem prefix_69632 {x : ℕ} (hx : 0 < x) (hu : x ≤ 69632)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ)
```

### [`addBlock1.lean`](lean/unverified/addBlock1.lean)

**unverified — fails.**

First error

> Unknown identifier `blockProd`

- `extraC1` · line 8 · unverified · axioms unavailable

```lean
theorem extraC1 : fastSweep 69633 12 extraW1 = true
```

- `block_69633_aux` · line 10 · unverified · axioms unavailable

```lean
theorem block_69633_aux (hc : fastSweep 69633 12 extraW1 = true)
    {n : ℕ} (hn : 69633 ≤ n) (hu : n ≤ 73728)
    (h : ¬∃ p, Prim n p) : n ∈ ({1,5,16} : Finset ℕ)
```

- `extend_73728` · line 37 · unverified · axioms unavailable

```lean
theorem extend_73728
    (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 69632 → (¬∃ p, Prim x p) → x ∈ ({1,5,16} : Finset ℕ))
    (hc : fastSweep 69633 12 extraW1 = true)
    {x : ℕ} (hx : 0 < x) (hu : x ≤ 73728)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ)
```

- `prefix_73728` · line 46 · unverified · axioms unavailable

```lean
theorem prefix_73728 {x : ℕ} (hx : 0 < x) (hu : x ≤ 73728)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ)
```

### [`addBlock2.lean`](lean/unverified/addBlock2.lean)

**unverified — fails.**

First error

> Unknown identifier `blockProd`

- `extraC2` · line 8 · unverified · axioms unavailable

```lean
theorem extraC2 : fastSweep 73729 12 extraW2 = true
```

- `block_73729_aux` · line 10 · unverified · axioms unavailable

```lean
theorem block_73729_aux (hc : fastSweep 73729 12 extraW2 = true)
    {n : ℕ} (hn : 73729 ≤ n) (hu : n ≤ 77824)
    (h : ¬∃ p, Prim n p) : n ∈ ({1,5,16} : Finset ℕ)
```

- `extend_77824` · line 41 · unverified · axioms unavailable

```lean
theorem extend_77824
    (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 73728 → (¬∃ p, Prim x p) → x ∈ ({1,5,16} : Finset ℕ))
    (hc : fastSweep 73729 12 extraW2 = true)
    {x : ℕ} (hx : 0 < x) (hu : x ≤ 77824)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ)
```

- `prefix_77824` · line 50 · unverified · axioms unavailable

```lean
theorem prefix_77824 {x : ℕ} (hx : 0 < x) (hu : x ≤ 77824)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ)
```

### [`addBlock3.lean`](lean/unverified/addBlock3.lean)

**unverified — fails.**

First error

> Unknown identifier `blockProd`

- `extraC3` · line 8 · unverified · axioms unavailable

```lean
theorem extraC3 : fastSweep 77825 12 extraW3 = true
```

- `block_77825_aux` · line 10 · unverified · axioms unavailable

```lean
theorem block_77825_aux (hc : fastSweep 77825 12 extraW3 = true)
    {n : ℕ} (hn : 77825 ≤ n) (hu : n ≤ 81920)
    (h : ¬∃ p, Prim n p) : n ∈ ({1,5,16} : Finset ℕ)
```

- `extend_81920` · line 45 · unverified · axioms unavailable

```lean
theorem extend_81920
    (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 77824 → (¬∃ p, Prim x p) → x ∈ ({1,5,16} : Finset ℕ))
    (hc : fastSweep 77825 12 extraW3 = true)
    {x : ℕ} (hx : 0 < x) (hu : x ≤ 81920)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ)
```

- `prefix_81920` · line 54 · unverified · axioms unavailable

```lean
theorem prefix_81920 {x : ℕ} (hx : 0 < x) (hu : x ≤ 81920)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ)
```

### [`agg2.lean`](lean/agg2.lean)

**verified (not standalone, imports `base2.lean`, `oneclass.lean`).**

- `PrimeCollision.eighth_power_log` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.eighth_power_log {m : ℕ} (hm : 128 ≤ m) : (4 * m) ^ 8 ≤ 2 ^ m
```

- `PrimeCollision.cube_low` · line 15 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.cube_low {m p : ℕ} (hm : 128 ≤ m) (hp : p ^ 8 < 2 ^ (4 * m)) : p ^ 3 * (4 * m) ^ 4 ≤ 4 ^ m
```

- `PrimeCollision.low_bound` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.low_bound {n p m : ℕ} (hm : 128 ≤ m) (hl : 4 ^ m ≤ n) (hu : n ≤ 4 ^ (2 * m)) (hp : Nat.Prime p)
  (hpm : p ≤ 4 ^ m) : p ^ (2 ^ n - n).factorization p ≤ 2 ^ (1300000000000 * 4 ^ m)
```

- `PrimeCollision.low_mass` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.low_mass {n m : ℕ} (hm : 128 ≤ m) (hl : 4 ^ m ≤ n) (hu : n ≤ 4 ^ (2 * m)) :
  PrimeCollision.smallPart (2 ^ n - n) (4 ^ m) ^ m ≤ 2 ^ (6500000000000 * (4 ^ m) ^ 2)
```

- `PrimeCollision.low_eighth` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.low_eighth {n m : ℕ} (hm : 2 ^ 50 ≤ m) (hl : 4 ^ (2 * m - 2) < n) (hu : n ≤ 4 ^ (2 * m)) :
  PrimeCollision.smallPart (2 ^ n - n) (4 ^ m) ^ 8 < 2 ^ n
```

- `PrimeCollision.large_factor` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.large_factor {n m : ℕ} (hm : 2 ^ 50 ≤ m) (hl : 4 ^ (2 * m - 2) < n) (hu : n ≤ 4 ^ (2 * m)) :
  ∃ p, Nat.Prime p ∧ p ∣ 2 ^ n - n ∧ n < p ^ 2
```

### [`aggregate.lean`](lean/aggregate.lean)

**verified (not standalone, imports `oneclass.lean`).**

- `PrimeCollision.pi_bound` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pi_bound (m : ℕ) : m * (2 * 4 ^ m).primeCounting ≤ 5 * 4 ^ m
```

- `PrimeCollision.two_part` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.two_part {n : ℕ} (hn : 0 < n) : 2 ^ (2 ^ n - n).factorization 2 ≤ n
```

- `PrimeCollision.eighth_power_log` · line 37 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.eighth_power_log {m : ℕ} (hm : 128 ≤ m) : (4 * m) ^ 8 ≤ 2 ^ m
```

- `PrimeCollision.cube_low` · line 47 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.cube_low {m p : ℕ} (hm : 128 ≤ m) (hp : p ^ 8 < 2 ^ (4 * m)) : p ^ 3 * (4 * m) ^ 4 ≤ 4 ^ m
```

- `PrimeCollision.low_bound` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.low_bound {n p m : ℕ} (hm : 128 ≤ m) (hl : 4 ^ m ≤ n) (hu : n ≤ 4 ^ (2 * m)) (hp : Nat.Prime p)
  (hpm : p ≤ 4 ^ m) : p ^ (2 ^ n - n).factorization p ≤ 2 ^ (1300000000000 * 4 ^ m)
```

- `PrimeCollision.low_mass` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.low_mass {n m : ℕ} (hm : 128 ≤ m) (hl : 4 ^ m ≤ n) (hu : n ≤ 4 ^ (2 * m)) :
  smallPart (2 ^ n - n) (4 ^ m) ^ m ≤ 2 ^ (6500000000000 * (4 ^ m) ^ 2)
```

- `PrimeCollision.low_eighth` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.low_eighth {n m : ℕ} (hm : 2 ^ 50 ≤ m) (hl : 4 ^ (2 * m - 2) < n) (hu : n ≤ 4 ^ (2 * m)) :
  smallPart (2 ^ n - n) (4 ^ m) ^ 8 < 2 ^ n
```

- `PrimeCollision.large_factor` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.large_factor {n m : ℕ} (hm : 2 ^ 50 ≤ m) (hl : 4 ^ (2 * m - 2) < n) (hu : n ≤ 4 ^ (2 * m)) :
  ∃ p, Nat.Prime p ∧ p ∣ 2 ^ n - n ∧ n < p ^ 2
```

### [`analytic.lean`](lean/analytic.lean)

**verified.**

- `PrimeCollision.RealGrid.term_sum` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.term_sum (u : ℝ) : HasSum (PrimeCollision.RealGrid.term u) (Real.exp u)
```

- `PrimeCollision.RealGrid.term_pos` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.term_pos {u : ℝ} (hu : 0 ≤ u) (j : ℕ) : 0 ≤ PrimeCollision.RealGrid.term u j
```

- `PrimeCollision.RealGrid.trunc_le` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.trunc_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : PrimeCollision.RealGrid.trunc u k ≤ Real.exp u
```

- `PrimeCollision.RealGrid.tail_bound` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.tail_bound {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
  2 ^ k * (Real.exp u - PrimeCollision.RealGrid.trunc u k) ≤ Real.exp u ^ 2
```

- `PrimeCollision.RealGrid.scale_pos` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.scale_pos (v s : ℕ) : 0 ≤ PrimeCollision.RealGrid.scale v s
```

- `PrimeCollision.RealGrid.exp_bound` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.exp_bound {v s x D : ℕ} (hv : 0 < v) (hs : s * x ≤ v * D) :
  Real.exp (PrimeCollision.RealGrid.scale v s * ↑x) ≤ 2 ^ D
```

- `PrimeCollision.RealGrid.root_pow` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.root_pow {v : ℕ} (hv : 0 < v) (N : ℕ) : PrimeCollision.RealGrid.root v N ^ v = 2 ^ N
```

- `PrimeCollision.RealGrid.exp_split` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.exp_split {v : ℕ} (hv : 0 < v) (N s i j : ℕ) :
  Real.exp (PrimeCollision.RealGrid.scale v s * ↑(i * v + j * N)) =
    2 ^ (i * s) * PrimeCollision.RealGrid.root v N ^ (j * s)
```

- `PrimeCollision.RealGrid.exp_close` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.exp_close {v N p s i j D : ℕ} (hv : 0 < v) (hp : p ^ v ≤ 2 ^ N)
  (hb : 2 ^ (8 * D) * (2 ^ N - p ^ v) ≤ 2 ^ N) (hj : j * s ≤ v) :
  have u := PrimeCollision.RealGrid.scale v s * ↑(i * v + j * N);
  have y := ↑(2 ^ i * p ^ j);
  y ^ s ≤ Real.exp u ∧ (2 ^ D) ^ 8 * (Real.exp u - y ^ s) ≤ Real.exp u
```

- `PrimeCollision.RealGrid.close_trunc` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.close_trunc {v N p s i j D : ℕ} (hv : 0 < v) (hp : p ^ v ≤ 2 ^ N)
  (hb : 2 ^ (8 * D) * (2 ^ N - p ^ v) ≤ 2 ^ N) (hj : j * s ≤ v) (hs : s * (i * v + j * N) ≤ v * D) :
  have u := PrimeCollision.RealGrid.scale v s * ↑(i * v + j * N);
  have y := ↑(2 ^ i * p ^ j);
  (2 ^ D) ^ 8 * |y ^ s - PrimeCollision.RealGrid.trunc u (8 * D)| ≤ (2 ^ D) ^ 2
```

- `PrimeCollision.RealGrid.value_inj` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.value_inj {v N p D S : ℕ} (hv : 0 < v) (hp : p ^ v ≤ 2 ^ N)
  (hb : 2 ^ (8 * D) * (2 ^ N - p ^ v) ≤ 2 ^ N) (hd : 0 < D) (hs : 0 < S) {i j i' j' : ℕ} (hj : j * S ≤ v)
  (hj' : j' * S ≤ v) (hx : S * (i * v + j * N) ≤ v * D) (he : i * v + j * N = i' * v + j' * N) :
  2 ^ i * p ^ j = 2 ^ i' * p ^ j'
```

### [`api.lean`](lean/unverified/api.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.primeFactorsList_prod`

No named theorems or lemmas found.

### [`api2.lean`](lean/unverified/api2.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.gcd_pow_left`

No named theorems or lemmas found.

### [`api3.lean`](lean/unverified/api3.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.factorization_pos_of_dvd`

No named theorems or lemmas found.

### [`api5.lean`](lean/unverified/api5.lean)

**unverified — fails.**

First error

> Unknown constant `Finset.prod_sdiff_of_subset`

No named theorems or lemmas found.

### [`apiGap.lean`](lean/unverified/apiGap.lean)

**unverified — fails.**

First error

> Unknown constant `Finset.card_offDiag`

No named theorems or lemmas found.

### [`axis.lean`](lean/axis.lean)

**verified (not standalone, imports `rank.lean`).**

- `PrimeCollision.RealGrid.axis_nonneg` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.axis_nonneg {D X : ℕ} {θ : ℝ} (ht : 0 ≤ θ) (a r : ℕ) :
  0 ≤ PrimeCollision.RealGrid.axis D X θ a r
```

- `PrimeCollision.RealGrid.axis_bound` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.axis_bound {T D X : ℕ} {θ : ℝ} (ht : 0 ≤ θ) (hB : Real.exp (θ * ↑X) ≤ 2 ^ D) (hX : 0 < X)
  (hx : X ^ T ≤ 2 ^ D) (a : Fin T) (r : ℕ) : PrimeCollision.RealGrid.axis D X θ (↑a) r ≤ (2 ^ D) ^ 2
```

- `PrimeCollision.RealGrid.axis_eval` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.axis_eval {T X : ℕ} (D : ℕ) (θ : ℝ) (a : Fin T) (x : ℕ) (hX : 0 < X) :
  ∑ r, PrimeCollision.RealGrid.axis D X θ ↑a ↑r * (↑x / ↑X) ^ ↑r =
    ↑x ^ ↑a * PrimeCollision.RealGrid.trunc (θ * ↑x) (16 * D)
```

- `PrimeCollision.RealGrid.approx_tail` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.approx_tail {D : ℕ} {u : ℝ} (hu : 0 ≤ u) (h : Real.exp u ≤ 2 ^ D) :
  (2 ^ D) ^ 16 * (Real.exp u - PrimeCollision.RealGrid.trunc u (16 * D)) ≤ (2 ^ D) ^ 2
```

- `PrimeCollision.RealGrid.approx_two` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.approx_two {D : ℕ} {u v t m : ℝ} {y s : ℕ} (hd : 0 < D) (hu : 0 ≤ u) (hU : Real.exp u ≤ 2 ^ D)
  (hV : Real.exp v ≤ 2 ^ D) (ht : 0 ≤ t) (ht' : t ≤ Real.exp v) (hT : (2 ^ D) ^ 16 * (Real.exp v - t) ≤ (2 ^ D) ^ 2)
  (hm : 0 ≤ m) (hm' : m ≤ (2 ^ D) ^ 2) (hg : PrimeCollision.RealGrid.Good D y s (u + v)) :
  (2 ^ D) ^ 5 * |m * ↑y ^ s - m * (PrimeCollision.RealGrid.trunc u (16 * D) * t)| ≤ 1
```

- `PrimeCollision.RealGrid.unit_pow` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.unit_pow {X x : ℕ} (r : ℕ) (hX : 0 < X) (hx : x ≤ X) : (↑x / ↑X) ^ r ≤ 1
```

- `PrimeCollision.RealGrid.power_cap` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.power_cap {T D X x a : ℕ} (ha : a ≤ T) (hX : 0 < X) (hx : x ≤ X) (ht : X ^ T ≤ 2 ^ D) :
  ↑x ^ a ≤ 2 ^ D
```

- `PrimeCollision.RealGrid.line_vanish` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.line_vanish {T S D X : ℕ} (θ γ : Fin S → ℝ) (ht : ∀ (s : Fin S), 0 ≤ θ s)
  (hU : ∀ (s : Fin S), Real.exp (θ s * ↑X) ≤ 2 ^ D) (hV : ∀ (s : Fin S), Real.exp (γ s) ≤ 2 ^ D) (hX : 0 < X)
  (hT : X ^ T ≤ 2 ^ D) (hd : 0 < D) (hc : S * T ≤ 2 ^ D) (hm : 12 * (T + 16 * D) < S * T) :
  ∃ c,
    c ≠ 0 ∧
      ∀ (x y : ℕ),
        x ≤ X →
          (∀ (s : Fin S), PrimeCollision.RealGrid.Good D y (↑s) (θ s * ↑x + γ s)) →
            ∑ s, (∑ a, ↑(c (s, a)) * ↑x ^ ↑a) * ↑y ^ ↑s = 0
```

- `PrimeCollision.RealGrid.plane_vanish` · line 138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.plane_vanish {T S D X Z : ℕ} (θ μ : Fin S → ℝ) (ht : ∀ (s : Fin S), 0 ≤ θ s)
  (hu : ∀ (s : Fin S), 0 ≤ μ s) (hU : ∀ (s : Fin S), Real.exp (θ s * ↑X) ≤ 2 ^ D)
  (hV : ∀ (s : Fin S), Real.exp (μ s * ↑Z) ≤ 2 ^ D) (hX : 0 < X) (hT : X ^ T ≤ 2 ^ D) (hZ : 0 < Z) (hT' : Z ^ T ≤ 2 ^ D)
  (hd : 0 < D) (hc : S * (T * T) ≤ 2 ^ D) (hm : 12 * ((T + 16 * D) * (T + 16 * D)) < S * (T * T)) :
  ∃ c,
    c ≠ 0 ∧
      ∀ (x z y : ℕ),
        x ≤ X →
          z ≤ Z →
            (∀ (s : Fin S), PrimeCollision.RealGrid.Good D y (↑s) (θ s * ↑x + μ s * ↑z)) →
              ∑ s, PrimeCollision.ZeroGrid.polyVal (c s) x z * ↑y ^ ↑s = 0
```

### [`bapi.lean`](lean/unverified/bapi.lean)

**unverified — fails.**

First error

> Unknown identifier `eval_taylor`

No named theorems or lemmas found.

### [`bapi2.lean`](lean/unverified/bapi2.lean)

**unverified — fails.**

First error

> Unknown identifier `card_offDiag`

No named theorems or lemmas found.

### [`bapi3.lean`](lean/unverified/bapi3.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Prime.totient`

No named theorems or lemmas found.

### [`base2.lean`](lean/base2.lean)

**verified.**

- `PrimeCollision.short_relation` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.short_relation {k n T D : ℕ} (hk : D ≤ k) (hkn : k < n) (hD : 0 < D) (hN : n ≤ T * D) :
  ∃ a b e, 0 < a ∧ a ≤ T ∧ 0 < b ∧ b ≤ T ∧ e < D ∧ (a * k = b * n + e ∨ b * n = a * k + e)
```

- `PrimeCollision.shift_ne` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shift_ne {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hbig : (L * T) ^ T < y) (hr : a * x = b * y + e) : x ^ a ≠ 2 ^ e * y ^ b
```

- `PrimeCollision.unshifted_ne` · line 84 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.unshifted_ne {k n a b T : ℕ} (hkn : k < n) (ha : a ≤ T) (hb : 0 < b) (hbig : T ^ T < k)
  (hr : a * k = b * n) : k ^ a ≠ n ^ b
```

- `PrimeCollision.shift_mod` · line 106 · verified · axioms `propext`

```lean
PrimeCollision.shift_mod {p x y a b e : ℕ} (hx : x ≡ 2 ^ x [MOD p]) (hy : y ≡ 2 ^ y [MOD p]) (hr : a * x = b * y + e) :
  x ^ a ≡ 2 ^ e * y ^ b [MOD p]
```

- `PrimeCollision.pow_congr` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pow_congr {x p : ℕ} (h : p ∣ 2 ^ x - x) : x ≡ 2 ^ x [MOD p]
```

- `PrimeCollision.shared_bound` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shared_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.primitive_of_large` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_large {n p D T L : ℕ} (hp : Nat.Prime p) (hpn : p ∣ 2 ^ n - n) (hL : 0 < L)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) (hpD : 2 ^ D * n ^ T < p) : OMA.S_oeis_a242292.Prim n p
```

- `PrimeCollision.many_factors` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.many_factors {n D T L : ℕ} (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D)
  (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) : 2 ^ n - n ≤ (2 ^ D * n ^ T) ^ (2 ^ n - n).primeFactorsList.length
```

- `PrimeCollision.primitive_of_few` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_few {n D T L r : ℕ} (hn : 0 < n) (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : (L * T) ^ T < D) (hr : (2 ^ n - n).primeFactorsList.length ≤ r) (hsize : (D + L * T) * r + 1 < n) :
  ∃ p, OMA.S_oeis_a242292.Prim n p
```

- `PrimeCollision.power_ratio_step` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio_step {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) : (m + 1) ^ k < k * m ^ k
```

- `PrimeCollision.power_ratio` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio {k n : ℕ} (hk : 3 ≤ k) (hkn : k < n) : n ^ k < k ^ n
```

- `PrimeCollision.negative_shift_ne` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.negative_shift_ne {k n a b e : ℕ} (hk : 3 ≤ k) (hkn : k < n) (hb : 0 < b) (hr : b * n = a * k + e) :
  n ^ b ≠ 2 ^ e * k ^ a
```

- `PrimeCollision.flat_factor_ne` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.flat_factor_ne {n k a b e q : ℕ} (hk : 0 < k) (hkn : k < n) (hb : 0 < b) (hq : ¬q ∣ 2)
  (hq1 : n.factorization q = 1) (hr : a * k = b * n + e) : k ^ a ≠ 2 ^ e * n ^ b
```

- `PrimeCollision.radical_bound` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.radical_bound {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hr : a * x = b * y + e) (ha0 : 0 < a) (h : x ^ a = 2 ^ e * y ^ b) : ∏ p ∈ y.primeFactors, p ≤ L * T
```

- `PrimeCollision.refined_bound` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.refined_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hgood : L * T < ∏ q ∈ n.primeFactors, q ∨ ∃ q, ¬q ∣ 2 ∧ n.factorization q = 1) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.lift_shared` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.lift_shared {p k n a b e v : ℕ} (hp : Nat.Prime p) (hkp : k < p) (hk : 0 < k) (ha : 0 < a) (hap : a < p)
  (hd : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) (hr : a * k = b * n + e) (he : k ^ a = 2 ^ e * n ^ b) :
  p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.normalize_relation` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.normalize_relation {n k q : ℕ} (hr : PrimeCollision.Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) :
  have t := k.factorization q;
  have l := n.factorization q;
  0 < t ∧ t < l ∧ ∃ h, 0 < h ∧ l * k = t * n + h ∧ k ^ l = 2 ^ h * n ^ t
```

- `PrimeCollision.related_size` · line 395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_size {n k q L u : ℕ} (hr : PrimeCollision.Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u) (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) :
  k.factorization q < u ∧ 2 * u * k ≤ n
```

- `PrimeCollision.ratio_strict` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ratio_strict {k j : ℕ} (hk : 2 ≤ k) (hkj : k < j) : j * 2 ^ k < k * 2 ^ j
```

- `PrimeCollision.related_unique` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_unique {n k j q : ℕ} (hr : PrimeCollision.Related n k) (hs : PrimeCollision.Related n j)
  (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (ht : k.factorization q = j.factorization q) : k = j
```

- `PrimeCollision.no_power_two` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_power_two {n k p D T : ℕ} (hr : PrimeCollision.Related n k) (hp : 2 ^ D * n ^ T < p) (hkn : D ≤ k)
  (hN : n ≤ T * D) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n) (hpow : ∃ j, n = 2 ^ j) : False
```

- `PrimeCollision.large_prime_structure` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.large_prime_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k)
  (hpn : p ∣ 2 ^ n - n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hp : Nat.Prime p) (hTn : T ≤ n) (hlarge : 2 ^ D * n ^ T < p) :
  (¬∃ j, n = 2 ^ j) ∧ PrimeCollision.Related n k ∧ ∀ (v : ℕ), p ^ v ∣ 2 ^ n - n → p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.related_sum` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum {n L u : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) {s : Finset ℕ}
  (hs : ∀ k ∈ s, PrimeCollision.Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.cover_estimate` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_estimate {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * B ^ PrimeCollision.smallCount m B
```

- `PrimeCollision.small_prime_mass` · line 617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass {n L u D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n)
  (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.related_data` · line 645 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_data {n k q L : ℕ} (hr : PrimeCollision.Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) :
  2 * k ≤ n ∧
    L ^ 2 < 2 ^ k.factorization 2 ∧
      ∃ t h,
        0 < t ∧
          t ≤ n.factorization q ∧ h ≤ L ^ 2 ∧ n.factorization q * k = t * n + h ∧ k ^ n.factorization q = 2 ^ h * n ^ t
```

- `PrimeCollision.small_diff_eq` · line 724 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.small_diff_eq {x y b : ℕ} (hx : b ∣ x) (hy : b ∣ y) (h1 : x < y + b) (h2 : y < x + b) : x = y
```

- `PrimeCollision.related_eq` · line 730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_eq {n k j q L : ℕ} (hr : PrimeCollision.Related n k) (hs : PrimeCollision.Related n j)
  (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) : k = j
```

- `PrimeCollision.related_sum_sharp` · line 776 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum_sharp {n L : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L)
  (hbig : L ^ 5 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, PrimeCollision.Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.small_prime_mass_sharp` · line 795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass_sharp {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.small_count_lower` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_count_lower {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  n ≤ n / 2 + (D + L * T) * PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.checkUp_spec` · line 868 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.checkUp_spec {f : ℕ → Bool} {m i : ℕ} (h : PrimeCollision.checkUp f m = true) (hi : 0 < i)
  (hle : i ≤ m) : f i = true
```

- `PrimeCollision.checked_ne` · line 878 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.checked_ne (hc : PrimeCollision.okRelations = true) {l t i j h A k n : ℕ} (hl : l ≤ 15) (ht : 0 < t)
  (ht5 : t ≤ 5) (htl : t < l) (hi : 0 < i) (hi24 : i ≤ 24) (hj : j ≤ 24) (hh : h = l * i - t * j) (hb : 3 ^ t ≤ h)
  (hd : 2 ^ min i j ∣ h) (ha : 1 < A) (had : A ∣ h) (hk : k = 2 ^ i * A) (hk3 : 3 ≤ k) (hkn : k < n)
  (hr : l * k = t * n + h) : k ^ l ≠ 2 ^ h * n ^ t
```

- `PrimeCollision.factor_bound` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.factor_bound {n q L : ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hb : n ≤ q ^ L) : n.factorization q ≤ L
```

- `PrimeCollision.no_small_relation` · line 908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_small_relation (hc : PrimeCollision.okRelations = true) {n k q : ℕ} (hr : PrimeCollision.Related n k)
  (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hN : n ≤ 2 ^ 24) : False
```

- `PrimeCollision.log_fifth_estimate` · line 976 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.log_fifth_estimate {d : ℕ} (hd : 24 ≤ d) : (d + 1) ^ 5 < 2 ^ d
```

- `PrimeCollision.sum_bound` · line 986 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sum_bound (hc : PrimeCollision.okRelations = true) {n : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j)
  {s : Finset ℕ} (hs : ∀ k ∈ s, PrimeCollision.Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.uniform_mass` · line 1004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_mass (hc : PrimeCollision.okRelations = true) {n D T : ℕ} (hn : 0 < n) (hN : n ≤ T * D)
  (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.uniform_count` · line 1030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_count (hc : PrimeCollision.okRelations = true) {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  n ≤ n / 2 + (D + L * T) * PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.cover_part` · line 1055 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_part {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * PrimeCollision.smallPart m B
```

32 more declarations are in [`base2.lean`](lean/base2.lean).

### [`bench.lean`](lean/bench.lean)

**verified.**

- `PrimeCollision.term_dvd_block` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.term_dvd_block {n s d : ℕ} (h : s ≤ n) (h' : n < s + 2 ^ d) : term n ∣ blockProd s d
```

- `PrimeCollision.leaf_certificate` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.leaf_certificate {w n : ℕ} (h : ¬∃ p, Prim n p)
  (hw : ∀ (p : ℕ), Nat.Prime p → p ∣ term n → (∃ k, 0 < k ∧ k < n ∧ p ∣ term k) → p ∣ w) :
  w.gcd (term n) ^ n % term n = 0
```

### [`benchFast.lean`](lean/benchFast.lean)

**verified.**

No named theorems or lemmas found.

### [`bivar.lean`](lean/bivar.lean)

**verified.**

- `PrimeCollision.ZeroGrid.coeff_swap` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.coeff_swap (f : Polynomial (Polynomial ℚ)) (i j : ℕ) :
  ((Polynomial.Bivariate.swap f).coeff i).coeff j = (f.coeff j).coeff i
```

- `PrimeCollision.ZeroGrid.degX_coeff` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.degX_coeff (f : Polynomial (Polynomial ℚ)) (j : ℕ) :
  (f.coeff j).natDegree ≤ PrimeCollision.ZeroGrid.degX f
```

- `PrimeCollision.ZeroGrid.degX_mul` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.degX_mul {f g : Polynomial (Polynomial ℚ)} (hf : f ≠ 0) (hg : g ≠ 0) :
  PrimeCollision.ZeroGrid.degX (f * g) = PrimeCollision.ZeroGrid.degX f + PrimeCollision.ZeroGrid.degX g
```

- `PrimeCollision.ZeroGrid.translate_coeff` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.translate_coeff (a b : ℚ) (f : Polynomial (Polynomial ℚ)) (j : ℕ) :
  (PrimeCollision.ZeroGrid.translate a b f).coeff j = (Polynomial.taylor a) (f.coeff j) * Polynomial.C b ^ j
```

- `PrimeCollision.ZeroGrid.translate_eval` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.translate_eval (a b x y : ℚ) (f : Polynomial (Polynomial ℚ)) :
  Polynomial.evalEval x y (PrimeCollision.ZeroGrid.translate a b f) = Polynomial.evalEval (x + a) (b * y) f
```

- `PrimeCollision.ZeroGrid.deg_translate` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.deg_translate (a b : ℚ) (f : Polynomial (Polynomial ℚ)) :
  (PrimeCollision.ZeroGrid.translate a b f).natDegree ≤ f.natDegree
```

- `PrimeCollision.ZeroGrid.deg_trans_coeff` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.deg_trans_coeff (a b : ℚ) (f : Polynomial (Polynomial ℚ)) (j : ℕ) :
  ((PrimeCollision.ZeroGrid.translate a b f).coeff j).natDegree ≤ PrimeCollision.ZeroGrid.degX f
```

- `PrimeCollision.ZeroGrid.sylvester_bound` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.sylvester_bound (a b : ℚ) (f : Polynomial (Polynomial ℚ)) :
  (f.resultant (PrimeCollision.ZeroGrid.translate a b f)).natDegree ≤ 2 * PrimeCollision.ZeroGrid.degX f * f.natDegree
```

- `PrimeCollision.ZeroGrid.translate_not_dvd` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.translate_not_dvd {b : ℚ} (a : ℚ) (hb : 0 < b) (hb1 : b ≠ 1) {f : Polynomial (Polynomial ℚ)}
  {i j : ℕ} (hi : f.coeff i ≠ 0) (hj : f.coeff j ≠ 0) (hij : i ≠ j) : ¬f ∣ PrimeCollision.ZeroGrid.translate a b f
```

- `PrimeCollision.ZeroGrid.resultant_nonzero` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.resultant_nonzero {b : ℚ} (a : ℚ) (hb : 0 < b) (hb1 : b ≠ 1) {f : Polynomial (Polynomial ℚ)}
  (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) {i j : ℕ} (hi : f.coeff i ≠ 0) (hj : f.coeff j ≠ 0) (hij : i ≠ j) :
  f.resultant (PrimeCollision.ZeroGrid.translate a b f) ≠ 0
```

- `PrimeCollision.ZeroGrid.resultant_root` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.resultant_root {x y a b : ℚ} {f : Polynomial (Polynomial ℚ)} (hdeg : f.natDegree ≠ 0)
  (hf : Polynomial.evalEval x y f = 0) (hg : Polynomial.evalEval (x + a) (b * y) f = 0) :
  (f.resultant (PrimeCollision.ZeroGrid.translate a b f)).IsRoot x
```

- `PrimeCollision.ZeroGrid.mem_square` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.mem_square {m : ℕ} {i : ℕ × ℕ} : i ∈ PrimeCollision.ZeroGrid.square m ↔ i.1 < m ∧ i.2 < m
```

- `PrimeCollision.ZeroGrid.xx_inj` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.xx_inj {n m : ℕ} {i j : ℕ × ℕ} (hm : m ≤ n) (hi : i ∈ PrimeCollision.ZeroGrid.square m)
  (hj : j ∈ PrimeCollision.ZeroGrid.square m) (he : PrimeCollision.ZeroGrid.xx n i = PrimeCollision.ZeroGrid.xx n j) :
  i = j
```

- `PrimeCollision.ZeroGrid.yy_pos` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.yy_pos {n : ℕ} (hn : 0 < n) (i : ℕ × ℕ) : 0 < PrimeCollision.ZeroGrid.yy n i
```

- `PrimeCollision.ZeroGrid.yy_le_aux` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.yy_le_aux {n q : ℕ} {i j : ℕ × ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hd : q ∣ n) (hq2 : ¬q ∣ 2)
  (he : PrimeCollision.ZeroGrid.yy n i = PrimeCollision.ZeroGrid.yy n j) : i.2 ≤ j.2
```

- `PrimeCollision.ZeroGrid.yy_inj` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.yy_inj {n q : ℕ} {i j : ℕ × ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hd : q ∣ n) (hq2 : ¬q ∣ 2)
  (he : PrimeCollision.ZeroGrid.yy n i = PrimeCollision.ZeroGrid.yy n j) : i = j
```

- `PrimeCollision.ZeroGrid.diff_eq` · line 193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.diff_eq {m : ℕ} {u v : (ℕ × ℕ) × ℕ × ℕ} (hu : u.1 ∈ PrimeCollision.ZeroGrid.square m)
  (hv : v.1 ∈ PrimeCollision.ZeroGrid.square m)
  (he : PrimeCollision.ZeroGrid.diff m u = PrimeCollision.ZeroGrid.diff m v) : u.2 + v.1 = v.2 + u.1
```

- `PrimeCollision.ZeroGrid.xx_add` · line 200 · verified · axioms `propext`

```lean
PrimeCollision.ZeroGrid.xx_add (i j : ℕ × ℕ) (n : ℕ) :
  PrimeCollision.ZeroGrid.xx n (i + j) = PrimeCollision.ZeroGrid.xx n i + PrimeCollision.ZeroGrid.xx n j
```

- `PrimeCollision.ZeroGrid.yy_add` · line 204 · verified · axioms `propext`

```lean
PrimeCollision.ZeroGrid.yy_add (i j : ℕ × ℕ) (n : ℕ) :
  PrimeCollision.ZeroGrid.yy n (i + j) = PrimeCollision.ZeroGrid.yy n i * PrimeCollision.ZeroGrid.yy n j
```

- `PrimeCollision.ZeroGrid.diff_coords` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.diff_coords {n m : ℕ} {u v : (ℕ × ℕ) × ℕ × ℕ} (hn : 0 < n)
  (hu : u.1 ∈ PrimeCollision.ZeroGrid.square m) (hv : v.1 ∈ PrimeCollision.ZeroGrid.square m)
  (he : PrimeCollision.ZeroGrid.diff m u = PrimeCollision.ZeroGrid.diff m v) :
  ↑(PrimeCollision.ZeroGrid.xx n v.1) + (↑(PrimeCollision.ZeroGrid.xx n u.2) - ↑(PrimeCollision.ZeroGrid.xx n u.1)) =
      ↑(PrimeCollision.ZeroGrid.xx n v.2) ∧
    ↑(PrimeCollision.ZeroGrid.yy n u.2) / ↑(PrimeCollision.ZeroGrid.yy n u.1) * ↑(PrimeCollision.ZeroGrid.yy n v.1) =
      ↑(PrimeCollision.ZeroGrid.yy n v.2)
```

- `PrimeCollision.ZeroGrid.fiber_bound` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.fiber_bound {n m q : ℕ} {f : Polynomial (Polynomial ℚ)} (hn : 0 < n) (hm : m ≤ n)
  (hq : Nat.Prime q) (hd : q ∣ n) (hq2 : ¬q ∣ 2) (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) {r s : ℕ}
  (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) (c : ℕ × ℕ) :
  {u ∈ (PrimeCollision.ZeroGrid.zeros n m f).offDiag | PrimeCollision.ZeroGrid.diff m u = c}.card ≤
    2 * PrimeCollision.ZeroGrid.degX f * f.natDegree
```

- `PrimeCollision.ZeroGrid.pair_bound` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.pair_bound {n m q : ℕ} {f : Polynomial (Polynomial ℚ)} (hn : 0 < n) (hm : m ≤ n)
  (hq : Nat.Prime q) (hd : q ∣ n) (hq2 : ¬q ∣ 2) (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) {r s : ℕ}
  (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) :
  (PrimeCollision.ZeroGrid.zeros n m f).card * (PrimeCollision.ZeroGrid.zeros n m f).card -
      (PrimeCollision.ZeroGrid.zeros n m f).card ≤
    8 * m * m * PrimeCollision.ZeroGrid.degX f * f.natDegree
```

- `PrimeCollision.ZeroGrid.single_bound` · line 280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.single_bound {n m : ℕ} {f : Polynomial (Polynomial ℚ)} (hn : 0 < n) (hm : m ≤ n) (hf : f ≠ 0)
  (h : ∀ (j : ℕ), f.coeff j ≠ 0 → j = f.natDegree) :
  (PrimeCollision.ZeroGrid.zeros n m f).card ≤ PrimeCollision.ZeroGrid.degX f
```

- `PrimeCollision.ZeroGrid.pair_arithmetic` · line 302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.pair_arithmetic {m z A B R : ℕ} (hb : 0 < B) (hp : z * z - z ≤ 8 * m * m * A * B) (hr : 0 < R) :
  R * z ≤ (2 * m + R) * (A + R ^ 2 * B)
```

- `PrimeCollision.ZeroGrid.irreducible_zeros` · line 323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.irreducible_zeros {n m q : ℕ} {f : Polynomial (Polynomial ℚ)} (hn : 0 < n) (hm : m ≤ n)
  (hq : Nat.Prime q) (hd : q ∣ n) (hq2 : ¬q ∣ 2) (hf : Irreducible f) {R : ℕ} (hr : 0 < R) :
  R * (PrimeCollision.ZeroGrid.zeros n m f).card ≤ (2 * m + R) * (PrimeCollision.ZeroGrid.degX f + R ^ 2 * f.natDegree)
```

- `PrimeCollision.ZeroGrid.zero_bound` · line 338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.zero_bound {n m q : ℕ} (hn : 0 < n) (hm : m ≤ n) (hq : Nat.Prime q) (hd : q ∣ n) (hq2 : ¬q ∣ 2)
  {R : ℕ} (hr : 0 < R) (f : Polynomial (Polynomial ℚ)) (hf : f ≠ 0) :
  R * (PrimeCollision.ZeroGrid.zeros n m f).card ≤ (2 * m + R) * (PrimeCollision.ZeroGrid.degX f + R ^ 2 * f.natDegree)
```

- `PrimeCollision.ZeroGrid.grid_nonzero` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.grid_nonzero {n m q : ℕ} {f : Polynomial (Polynomial ℚ)} (hn : 0 < n) (hm : m ≤ n)
  (hq : Nat.Prime q) (hd : q ∣ n) (hq2 : ¬q ∣ 2) {R : ℕ} (hr : 0 < R) (hf : f ≠ 0)
  (hbig : (2 * m + R) * (PrimeCollision.ZeroGrid.degX f + R ^ 2 * f.natDegree) < R * (m * m)) :
  ∃ i ∈ PrimeCollision.ZeroGrid.square m,
    Polynomial.evalEval (↑(PrimeCollision.ZeroGrid.xx n i)) (↑(PrimeCollision.ZeroGrid.yy n i)) f ≠ 0
```

### [`box.lean`](lean/box.lean)

**verified (not standalone, imports `realPair.lean`).**

- `PrimeCollision.PairGrid.y_inj` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.y_inj {p q I J K O : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
  (hpq : p ≠ q) : Function.Injective (PrimeCollision.PairGrid.yCoord p q O)
```

- `PrimeCollision.PairGrid.zpos` · line 20 · verified · axioms none

```lean
PrimeCollision.PairGrid.zpos {v w I J K O : ℕ} (ho : J * w ≤ O * v) (i : PrimeCollision.PairGrid.Box I J K) :
  ↑i.2.1 * w ≤ (O + ↑i.2.2) * v
```

- `PrimeCollision.PairGrid.few` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.few {v w N I J K O : ℕ} (ho : J * w ≤ O * v) :
  (Finset.image PrimeCollision.Plane.delta (PrimeCollision.PairGrid.points v N w O I J K).offDiag).card ≤
    8 * (I * (J * K))
```

- `PrimeCollision.PairGrid.sum_good` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.sum_good {p q v w N D S I J K O : ℕ} (hp : 0 < p) (hq : 0 < q) (hv : 0 < v) (ho : J * w ≤ O * v)
  (hJ : 2 * J * S ≤ v) (hg : PrimeCollision.PairGrid.Gap D (p ^ v * q ^ w) (2 ^ N))
  (i j : PrimeCollision.PairGrid.Box I J K) (s : Fin S) :
  PrimeCollision.RealGrid.Good D (PrimeCollision.PairGrid.yCoord p q O i * PrimeCollision.PairGrid.yCoord p q O j) (↑s)
    (↑↑s *
      (PrimeCollision.Plane.rate (PrimeCollision.PairGrid.slope v 2) (PrimeCollision.PairGrid.slope v q)
          (PrimeCollision.PairGrid.first v N) (PrimeCollision.PairGrid.second v w O) i +
        PrimeCollision.Plane.rate (PrimeCollision.PairGrid.slope v 2) (PrimeCollision.PairGrid.slope v q)
          (PrimeCollision.PairGrid.first v N) (PrimeCollision.PairGrid.second v w O) j))
```

- `PrimeCollision.PairGrid.shift_good` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.shift_good {p q v w N D S I J K O : ℕ} (hp : 0 < p) (hq : 0 < q) (hv : 0 < v)
  (ho : J * w ≤ O * v) (hJ : 2 * J * S ≤ v) (hg : PrimeCollision.PairGrid.Gap D (p ^ v * q ^ w) (2 ^ N))
  (i : PrimeCollision.PairGrid.Box I J K) (j s : Fin S) :
  PrimeCollision.RealGrid.Good D (q ^ ↑j * PrimeCollision.PairGrid.yCoord p q O i) (↑s)
    (↑↑s * PrimeCollision.PairGrid.slope v 2 * ↑(PrimeCollision.PairGrid.first v N i) +
      ↑↑s * PrimeCollision.PairGrid.slope v q * ↑(PrimeCollision.PairGrid.second v w O i + ↑j * v))
```

- `PrimeCollision.PairGrid.xcap` · line 89 · verified · axioms none

```lean
PrimeCollision.PairGrid.xcap {v N M I J K : ℕ} (hm : I * v + J * N ≤ M) (i : PrimeCollision.PairGrid.Box I J K) :
  PrimeCollision.PairGrid.first v N i ≤ M
```

- `PrimeCollision.PairGrid.zcap` · line 93 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.zcap {v w S Z I J K O : ℕ} (hz : (O + K + S) * v ≤ Z) (i : PrimeCollision.PairGrid.Box I J K)
  {j : ℕ} (hj : j ≤ S) : PrimeCollision.PairGrid.second v w O i + j * v ≤ Z
```

- `PrimeCollision.PairGrid.height_two` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.height_two {q v w N D S M Z b I J K O : ℕ} (hv : 0 < v) (hq : 0 < q) (hb : q ≤ 2 ^ b)
  (hm : I * v + J * N ≤ M) (hz : (O + K + S) * v ≤ Z) (hd : 2 * S * (M + b * Z) ≤ v * D)
  (i : PrimeCollision.PairGrid.Box I J K) {s : ℕ} (hs : s ≤ S) :
  Real.exp
      (↑s *
        (PrimeCollision.Plane.rate (PrimeCollision.PairGrid.slope v 2) (PrimeCollision.PairGrid.slope v q)
            (PrimeCollision.PairGrid.first v N) (PrimeCollision.PairGrid.second v w O) i +
          PrimeCollision.Plane.rate (PrimeCollision.PairGrid.slope v 2) (PrimeCollision.PairGrid.slope v q)
            (PrimeCollision.PairGrid.first v N) (PrimeCollision.PairGrid.second v w O) i)) ≤
    2 ^ D
```

- `PrimeCollision.PairGrid.box_card` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.box_card {p q v w N D S M Z b I J K O : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp2 : p ≠ 2)
  (hq2 : q ≠ 2) (hpq : p ≠ q) (hv : 0 < v) (hb : q ≤ 2 ^ b) (hs : 0 < S) (hd' : 0 < D) (ho : J * w ≤ O * v)
  (hJ : 2 * J * S ≤ v) (hm : I * v + J * N ≤ M) (hz : (O + K + S) * v ≤ Z) (hd : 2 * S * (M + b * Z) ≤ v * D)
  (hg : PrimeCollision.PairGrid.Gap D (p ^ v * q ^ w) (2 ^ N)) :
  (PrimeCollision.PairGrid.points v N w O I J K).card = I * (J * K)
```

- `PrimeCollision.PairGrid.box_contra` · line 138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.box_contra {p q v w N D S T M Z b I J K O : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
  (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (hv : 0 < v) (hb : q ≤ 2 ^ b) (hs : 0 < S)
  (hsz : PrimeCollision.Plane.Sizes S T D M Z) (ho : J * w ≤ O * v) (hJ : 2 * J * S ≤ v) (hm : I * v + J * N ≤ M)
  (hz : (O + K + S) * v ≤ Z) (hd : 2 * S * (M + b * Z) ≤ v * D)
  (hg : PrimeCollision.PairGrid.Gap D (p ^ v * q ^ w) (2 ^ N)) (hbig : 128 * (4 * (S * T)) ^ 2 ≤ I * (J * K)) : False
```

### [`check.lean`](lean/unverified/check.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.factorization_eq_zero_of_not_mem_primeFactors`

No named theorems or lemmas found.

### [`check4.lean`](lean/unverified/check4.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.ordProj`

No named theorems or lemmas found.

### [`checkChunks.lean`](lean/checkChunks.lean)

**verified.**

- `PrimeCollision.term_dvd_block` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.term_dvd_block {n s d : ℕ} (h : s ≤ n) (h' : n < s + 2 ^ d) : term n ∣ blockProd s d
```

- `PrimeCollision.leaf_certificate` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.leaf_certificate {w n : ℕ} (h : ¬∃ p, Prim n p)
  (hw : ∀ (p : ℕ), Nat.Prime p → p ∣ term n → (∃ k, 0 < k ∧ k < n ∧ p ∣ term k) → p ∣ w) :
  w.gcd (term n) ^ n % term n = 0
```

- `PrimeCollision.sweep_sound` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sweep_sound {n s d w : ℕ} (hlo : s ≤ n) (hhi : n < s + 2 ^ d)
  (hw : ∀ (p k : ℕ), p ∣ term n → 0 < k → k < s → p ∣ term k → p ∣ w) (hs : sweep s d w = true) (h : ¬∃ p, Prim n p) :
  n ∈ {1, 5, 16}
```

- `PrimeCollision.prefix_by_sweep` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.prefix_by_sweep {d : ℕ} (hd : sweep 1 d 1 = true) {n : ℕ} (hn : 0 < n) (hup : n ≤ 2 ^ d)
  (h : ¬∃ p, Prim n p) : n ∈ {1, 5, 16}
```

- `PrimeCollision.fastLeaf_false` · line 107 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.fastLeaf_false {g m n : ℕ} (hgm : g ∣ m) (h : g ^ n % m = 0) : fastLeaf m g n = false
```

- `PrimeCollision.fast_implies_sweep` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.fast_implies_sweep {s d w : ℕ} (h : fastSweep s d w = true) : sweep s d w = true
```

- `PrimeCollision.mergeRem_dvd` · line 143 · verified · axioms `propext`

```lean
PrimeCollision.mergeRem_dvd {p P A B : ℕ} (hp : p ∣ P) (h : p ∣ A ∨ p ∣ B) : p ∣ mergeRem P A B
```

- `PrimeCollision.checked_upper_aux` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.checked_upper_aux (h32 : fastSweep 32769 14 (blockProd 1 15) = true)
  (h49 : fastSweep 49153 13 w49 = true) (h57 : fastSweep 57345 13 w57 = true) {n : ℕ} (hn : 32769 ≤ n) (hup : n ≤ 65536)
  (h : ¬∃ p, Prim n p) : n ∈ {1, 5, 16}
```

### [`checkExtras.lean`](lean/unverified/checkExtras.lean)

**unverified (not standalone, imports `modApi.lean`, `oddApi.lean`) — fails.**

First error

> Unknown identifier `Above`

- `overlap_limit` · line 7 · unverified · axioms unavailable

```lean
theorem overlap_limit (hn : 2^1024 ≤ Nat.log 2 n+1) (hk : 0 < k) (hkn : k < n)
    (hD : 3 ≤ D) (hT : n ≤ T*D) : overlap n k ≤ 2^D*n^T
```

- `primitive_large` · line 13 · unverified · axioms unavailable

```lean
theorem primitive_large (hn : 2^1024 ≤ Nat.log 2 n+1) (hp : p.Prime)
    (hd : p ∣ 2^n-n) (hD : 3 ≤ D) (hT : n ≤ T*D) (hl : 2^D*n^T < p) : Prim n p
```

- `root_params` · line 21 · unverified · axioms unavailable

```lean
theorem root_params (h : Large n L) :
    3 ≤ L*rootWidth n L ∧ n ≤ rootWidth n L*(L*rootWidth n L) ∧
      rootWidth n L ≤ n ∧ L*(rootWidth n L)^2 ≤ 4*n
```

- `old_limit` · line 42 · unverified · axioms unavailable

```lean
theorem old_limit (hn : 2^1024 ≤ Nat.log 2 n+1) (hk : 0 < k) (hkn : k < n) :
    let L
```

- `y_inj_coprime` · line 61 · unverified · axioms unavailable

```lean
theorem y_inj_coprime (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2)
    (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q) :
    Function.Injective (yCoord (I := I) (J := J) (K := K) p q O)
```

- `box_count_general` · line 88 · unverified · axioms unavailable

```lean
theorem box_count_general (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hd' : 0 < D)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) :
    (points v N w O I J K).card = I*(J*K)
```

- `box_absurd_general` · line 116 · unverified · axioms unavailable

```lean
theorem box_absurd_general (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hsz : Sizes S T D M Z)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) (hbig : 128*(4*(S*T))^2 ≤ I*(J*K)) : False
```

- `pair_gap_general` · line 146 · unverified · axioms unavailable

```lean
theorem pair_gap_general (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q)
    (ha : 0 < a) (hb : 0 < b) (hq' : q ≤ 2^b) (hv : 0 < v)
    (hl : 2 ≤ L) (hn : N ≤ 2^L) (hv' : v ≤ 2^L)
    (hn' : N ≤ 4*a*v) (hw : b*w ≤ 8*a*v) (hc : cost a b L ≤ N) :
    ¬ Gap (cost a b L) (p^v*q^w) (2^N)
```

- `Large.fifth` · line 218 · unverified · axioms unavailable

```lean
theorem Large.fifth (h : Large n L) : L^5 < n
```

- `Large.precision` · line 223 · unverified · axioms unavailable

```lean
theorem Large.precision (h : Large n L) (hd : 4*L*(16*D+L+1) ≤ n) :
    2*L*(16*D+L+1) ≤ shift n
```

- `Large.simple` · line 229 · unverified · axioms unavailable

```lean
theorem Large.simple (h : Large n L) (he : ¬∃ k, Related n k ∧ ¬∃ j : ℕ, n = 2^j) :
    Portion n L (shift n) (2^shift n-rest n)
```

- `clear_factor` · line 252 · unverified · axioms unavailable

```lean
theorem clear_factor (h : Large n L) (hr : Related n k)
    (hc : d.Coprime e) (h1 : shift n = g*d) (h2 : shift k = g*e)
    (h3 : rest n = C^d) (h4 : rest k = C^e) (h5 : C < 2^g)
    (hX : 2^shift n-rest n = (2^g-C)*X) (ho : Nat.Coprime 2 X) : Cleared n X
```

- `Large.portion` · line 280 · unverified · axioms unavailable

```lean
theorem Large.portion (h : Large n L) : ∃ M X : ℕ, Portion n L M X
```

- `Portion.pos` · line 311 · unverified · axioms unavailable

```lean
theorem Portion.pos (h : Portion n L M X) : 0 < X
```

- `Portion.limit` · line 314 · unverified · axioms unavailable

```lean
theorem Portion.limit (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hd : p ∣ X) : p ≤ 2^(2*L*rootWidth n L)
```

- `Portion.dominant` · line 327 · unverified · axioms unavailable

```lean
theorem Portion.dominant (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hx : p ∣ X)
    (he : ∀ a : ℕ, p^X.factorization p ≤ 2^a → n ≤ 8*a) :
    p ≤ 2^(5120*L)
```

- `small_cost` · line 356 · unverified · axioms unavailable

```lean
theorem small_cost (h : Large n L) {b : ℕ} (hb : L^26*b ≤ n) :
    4*L*(16*cost (5120*L) b L+L+1) ≤ n
```

- `Portion.excess` · line 366 · unverified · axioms unavailable

```lean
theorem Portion.excess (h : Large n L) (hh : Portion n L M X)
    (hbad : ¬∃ p, Prim n p) (hp : p.Prime) :
    n < L^26*(Nat.log 2 (cofactor X p)+1)
```

- `cofactor_product` · line 440 · unverified · axioms unavailable

```lean
theorem cofactor_product (hx : 0 < X) (hp : p.Prime) :
    cofactor X p = ∏ q ∈ X.primeFactors.erase p, q^X.factorization q
```

- `cofactor_log` · line 451 · unverified · axioms unavailable

```lean
theorem cofactor_log (h : Large n L) (hh : Portion n L M X) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) :
    Nat.log 2 (cofactor X p) ≤ 2*L*rootWidth n L*countExcept (2^n-n) p
```

- `residual_count` · line 478 · unverified · axioms unavailable

```lean
theorem residual_count (h : Large n L) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    n < L^26*(2*L*rootWidth n L*countExcept (2^n-n) p+1)
```

- `residual_square` · line 484 · unverified · axioms unavailable

```lean
theorem residual_square (h : Large n L) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    n < 64*L^53*(countExcept (2^n-n) p)^2
```

- `primitive_after_deletion` · line 502 · unverified · axioms unavailable

```lean
theorem primitive_after_deletion (hn : 2^1024 ≤ n) (hp : p.Prime)
    (hc : 64*(Nat.log 2 n+1)^53*(countExcept (2^n-n) p)^2 ≤ n) :
    ∃ q, Prim n q
```

- `cut_iff` · line 519 · unverified · axioms unavailable

```lean
theorem cut_iff (hl : 0 < L) (a : ℕ) : a ≤ cut n L ↔ a^2*L^32 ≤ n
```

- `cut_bounds` · line 522 · unverified · axioms unavailable

```lean
theorem cut_bounds (h : Large n L) :
    L ≤ cut n L ∧ (cut n L)^2*L^32 ≤ n ∧ cut n L ≤ n
```

- `small_cube` · line 531 · unverified · axioms unavailable

```lean
theorem small_cube (h : Large n L) (hn : 2^L ≤ n^2) (hp : p^32 < 2^L) :
    p^3*L^4 ≤ cut n L
```

- `cut_power` · line 548 · unverified · axioms unavailable

```lean
theorem cut_power (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime) (hpa : p ≤ cut n L) :
    p^(2^n-n).factorization p ≤ 2^(2^49*cut n L)
```

- `cofactor_cut` · line 574 · unverified · axioms unavailable

```lean
theorem cofactor_cut (h : Large n L) (hn : 2^L ≤ n^2) (hh : Portion n L M X) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) :
    Nat.log 2 (cofactor X p) ≤ 2^49*(cut n L)^2 +
      2*L*rootWidth n L*aboveCount (2^n-n) (cut n L) p
```

- `above_square` · line 626 · unverified · axioms unavailable

```lean
theorem above_square (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    n < 256*L^53*(aboveCount (2^n-n) (cut n L) p)^2
```

- `log_large` · line 652 · unverified · axioms unavailable

```lean
theorem log_large (hn : 2^1024 ≤ n) :
    Large n (Nat.log 2 n+1) ∧ 2^(Nat.log 2 n+1) ≤ n^2
```

- `primitive_of_above` · line 661 · unverified · axioms unavailable

```lean
theorem primitive_of_above (hn : 2^1024 ≤ n) (hp : p.Prime)
    (hc : 256*(Nat.log 2 n+1)^53*(aboveCount (2^n-n) (cut n (Nat.log 2 n+1)) p)^2 ≤ n) :
    ∃ q, Prim n q
```

- `second_factor` · line 667 · unverified · axioms unavailable

```lean
theorem second_factor (hn : 2^1024 ≤ n) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^n-n ∧ q ≠ p ∧ n < q^2*(Nat.log 2 n+1)^32
```

- `two_large_necessary` · line 682 · unverified · axioms unavailable

```lean
theorem two_large_necessary (hn : 2^1024 ≤ n) (hbad : ¬∃ p, Prim n p) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ 2^n-n ∧ q ∣ 2^n-n ∧ p ≠ q ∧
      n < p^2*(Nat.log 2 n+1)^32 ∧ n < q^2*(Nat.log 2 n+1)^32
```

- `tail_dvd` · line 697 · unverified · axioms unavailable

```lean
theorem tail_dvd (hx : 0 < X) (A p : ℕ) : tailPart X A p ∣ X
```

- `tail_primes` · line 702 · unverified · axioms unavailable

```lean
theorem tail_primes (hq : q.Prime) (hd : q ∣ tailPart X A p) :
    A < q ∧ q ≠ p
```

- `tail_size` · line 710 · unverified · axioms unavailable

```lean
theorem tail_size (h : Large n L) (hn : 2^L ≤ n^2) (hh : Portion n L M X) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) :
    n < 2*L^26*Nat.log 2 (tailPart X (cut n L) p)
```

- `blocked_transfer` · line 748 · unverified · axioms unavailable

```lean
theorem blocked_transfer (h : Large n L) (hh : Portion n L M X)
    (hp : p.Prime) (hpX : p ∣ X) (hpL : L < p)
    (hr : Related n k) (hnp : ¬∃ j : ℕ, n = 2^j) (hpk : p ∣ 2^k-k) : False
```

- `free_group` · line 763 · unverified · axioms unavailable

```lean
theorem free_group {n k M v L q h : ℕ} (hnL : n ≤ 2^L) (hl : 2 ≤ L)
    (hk : 0 < k) (hkn : k < n) (hc : M.Coprime 2)
    (hq : 0 < q) (hnq : n ≤ q*h) (hm : M ∣ (2^k-k)^v) (hn : M ∣ 2^n-n) :
    ((¬∃ j : ℕ, n = 2^j) ∧ Related n k) ∨ M ≤ 2^(max (80*q*L*v) (4*h))
```

- `group_max` · line 808 · unverified · axioms unavailable

```lean
theorem group_max (h : Large n L) (hh : Portion n L M X) (hk : 0 < k) (hkn : k < n)
    (hy : Y ∣ X) (ha : Above (cut n L) Y) (ht : 0 < T)
    (hd : n ≤ T*D) (v : ℕ) :
    earlierGroup Y k v ≤ 2^(80*T*L*v+4*D)
```

- `tail_groups` · line 836 · unverified · axioms unavailable

```lean
theorem tail_groups (h : Supplied n A p s R) (hy : Y ∣ 2^n-n)
    (ha : ∀ q, q.Prime → q ∣ Y → A < q ∧ q ≠ p) :
    Y ≤ ∏ k ∈ s, earlierGroup Y k (R k)
```

18 more declarations are in [`checkExtras.lean`](lean/unverified/checkExtras.lean).

### [`checkPrimeBasics.lean`](lean/checkPrimeBasics.lean)

**verified.**

- `PrimeCollision.pow_congr` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pow_congr {x p : ℕ} (h : p ∣ 2 ^ x - x) : x ≡ 2 ^ x [MOD p]
```

- `PrimeCollision.noHit_ok` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.noHit_ok {d i w p n k : ℕ} (hw : w = 2 ^ i % p) (hcheck : noHit p n d i w = true) (hi : i ≤ k)
  (hk : k < i + 2 ^ d) (hkn : k < n) : ¬p ∣ 2 ^ k - k
```

- `PrimeCollision.prim_by_scan` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.prim_by_scan {n p d : ℕ} (hp : Nat.Prime p) (hd : p ∣ 2 ^ n - n) (hn : n ≤ 1 + 2 ^ d)
  (hs : noHit p n d 1 (2 % p) = true) : Prim n p
```

### [`chunkRun.lean`](lean/chunkRun.lean)

**verified.**

- `PrimeCollision.term_dvd_block` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.term_dvd_block {n s d : ℕ} (h : s ≤ n) (h' : n < s + 2 ^ d) : term n ∣ blockProd s d
```

- `PrimeCollision.leaf_certificate` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.leaf_certificate {w n : ℕ} (h : ¬∃ p, Prim n p)
  (hw : ∀ (p : ℕ), Nat.Prime p → p ∣ term n → (∃ k, 0 < k ∧ k < n ∧ p ∣ term k) → p ∣ w) :
  w.gcd (term n) ^ n % term n = 0
```

- `PrimeCollision.sweep_sound` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sweep_sound {n s d w : ℕ} (hlo : s ≤ n) (hhi : n < s + 2 ^ d)
  (hw : ∀ (p k : ℕ), p ∣ term n → 0 < k → k < s → p ∣ term k → p ∣ w) (hs : sweep s d w = true) (h : ¬∃ p, Prim n p) :
  n ∈ {1, 5, 16}
```

- `PrimeCollision.prefix_by_sweep` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.prefix_by_sweep {d : ℕ} (hd : sweep 1 d 1 = true) {n : ℕ} (hn : 0 < n) (hup : n ≤ 2 ^ d)
  (h : ¬∃ p, Prim n p) : n ∈ {1, 5, 16}
```

- `PrimeCollision.fastLeaf_false` · line 107 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.fastLeaf_false {g m n : ℕ} (hgm : g ∣ m) (h : g ^ n % m = 0) : fastLeaf m g n = false
```

- `PrimeCollision.fast_implies_sweep` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.fast_implies_sweep {s d w : ℕ} (h : fastSweep s d w = true) : sweep s d w = true
```

- `PrimeCollision.c32` · line 145 · verified · axioms `propext`

```lean
PrimeCollision.c32 : fastSweep 32769 14 (blockProd 1 15) = true
```

- `PrimeCollision.c49` · line 149 · verified · axioms `propext`

```lean
PrimeCollision.c49 : fastSweep 49153 13 w49 = true
```

- `PrimeCollision.c57` · line 153 · verified · axioms `propext`

```lean
PrimeCollision.c57 : fastSweep 57345 13 w57 = true
```

### [`chunkSound.lean`](lean/unverified/chunkSound.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   Dvd ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `mergeRem_dvd` · line 1 · unverified · axioms unavailable

```lean
theorem mergeRem_dvd {p P A B : ℕ} (hp : p ∣ P) (h : p ∣ A ∨ p ∣ B) :
    p ∣ mergeRem P A B
```

- `checked_upper_aux` · line 8 · unverified · axioms unavailable

```lean
theorem checked_upper_aux
    (h32 : fastSweep 32769 14 (blockProd 1 15) = true)
    (h49 : fastSweep 49153 13 w49 = true)
    (h57 : fastSweep 57345 13 w57 = true)
    {n : ℕ} (hn : 32769 ≤ n) (hup : n ≤ 65536)
    (h : ¬∃ p : ℕ, Prim n p) : n ∈ ({1,5,16} : Finset ℕ)
```

### [`chunks.lean`](lean/unverified/chunks.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   HMod ℕ ℕ ?m.4
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `c32` · line 10 · unverified · axioms unavailable

```lean
theorem c32 : fastSweep 32769 14 (blockProd 1 15) = true
```

- `c49` · line 14 · unverified · axioms unavailable

```lean
theorem c49 : fastSweep 49153 13 w49 = true
```

- `c57` · line 18 · unverified · axioms unavailable

```lean
theorem c57 : fastSweep 57345 13 w57 = true
```

### [`clean.lean`](lean/clean.lean)

**verified (not standalone, imports `general.lean`).**

- `PrimeCollision.PairGrid.Portion.mid` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.mid {n L M X : ℕ} (self : PrimeCollision.PairGrid.Portion n L M X) :
  PrimeCollision.PairGrid.shift n ≤ 2 * M
```

- `PrimeCollision.PairGrid.Portion.up` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.up {n L M X : ℕ} (self : PrimeCollision.PairGrid.Portion n L M X) : M ≤ n
```

- `PrimeCollision.PairGrid.Portion.size` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.size {n L M X : ℕ} (self : PrimeCollision.PairGrid.Portion n L M X) : 2 ^ M ≤ 2 * X
```

- `PrimeCollision.PairGrid.Portion.dvd` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.dvd {n L M X : ℕ} (self : PrimeCollision.PairGrid.Portion n L M X) : X ∣ 2 ^ n - n
```

- `PrimeCollision.PairGrid.Portion.odd` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.odd {n L M X : ℕ} (self : PrimeCollision.PairGrid.Portion n L M X) : Nat.Coprime 2 X
```

- `PrimeCollision.PairGrid.Portion.clean` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.clean {n L M X : ℕ} (self : PrimeCollision.PairGrid.Portion n L M X) :
  PrimeCollision.PairGrid.Cleared n X
```

- `PrimeCollision.PairGrid.Portion.near` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.near {n L M X : ℕ} (self : PrimeCollision.PairGrid.Portion n L M X) (D : ℕ) :
  4 * L * (16 * D + L + 1) ≤ n → PrimeCollision.PairGrid.Gap D X (2 ^ M)
```

- `PrimeCollision.PairGrid.Large.fifth` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Large.fifth {n L : ℕ} (h : PrimeCollision.PairGrid.Large n L) : L ^ 5 < n
```

- `PrimeCollision.PairGrid.Large.precision` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Large.precision {n L D : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hd : 4 * L * (16 * D + L + 1) ≤ n) : 2 * L * (16 * D + L + 1) ≤ PrimeCollision.PairGrid.shift n
```

- `PrimeCollision.PairGrid.Large.simple` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Large.simple {n L : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (he : ¬∃ k, PrimeCollision.Related n k ∧ ¬∃ j, n = 2 ^ j) :
  PrimeCollision.PairGrid.Portion n L (PrimeCollision.PairGrid.shift n)
    (2 ^ PrimeCollision.PairGrid.shift n - PrimeCollision.PairGrid.rest n)
```

- `PrimeCollision.PairGrid.clear_factor` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.clear_factor {n k g d e C X L : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hr : PrimeCollision.Related n k) (hc : d.Coprime e) (h1 : PrimeCollision.PairGrid.shift n = g * d)
  (h2 : PrimeCollision.PairGrid.shift k = g * e) (h3 : PrimeCollision.PairGrid.rest n = C ^ d)
  (h4 : PrimeCollision.PairGrid.rest k = C ^ e) (h5 : C < 2 ^ g)
  (hX : 2 ^ PrimeCollision.PairGrid.shift n - PrimeCollision.PairGrid.rest n = (2 ^ g - C) * X) (ho : Nat.Coprime 2 X) :
  PrimeCollision.PairGrid.Cleared n X
```

- `PrimeCollision.PairGrid.Large.portion` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Large.portion {n L : ℕ} (h : PrimeCollision.PairGrid.Large n L) :
  ∃ M X, PrimeCollision.PairGrid.Portion n L M X
```

- `PrimeCollision.PairGrid.Portion.pos` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.pos {n X M L : ℕ} (h : PrimeCollision.PairGrid.Portion n L M X) : 0 < X
```

- `PrimeCollision.PairGrid.Portion.limit` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.limit {n X M L p : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hh : PrimeCollision.PairGrid.Portion n L M X) (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) (hp : Nat.Prime p)
  (hd : p ∣ X) : p ≤ 2 ^ (2 * L * PrimeCollision.rootWidth n L)
```

- `PrimeCollision.PairGrid.Portion.dominant` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.dominant {n X M L p : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hh : PrimeCollision.PairGrid.Portion n L M X) (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) (hp : Nat.Prime p)
  (hx : p ∣ X) (he : ∀ (a : ℕ), p ^ X.factorization p ≤ 2 ^ a → n ≤ 8 * a) : p ≤ 2 ^ (5120 * L)
```

- `PrimeCollision.PairGrid.small_cost` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.small_cost {n L : ℕ} (h : PrimeCollision.PairGrid.Large n L) {b : ℕ} (hb : L ^ 26 * b ≤ n) :
  4 * L * (16 * PrimeCollision.PairGrid.cost (5120 * L) b L + L + 1) ≤ n
```

- `PrimeCollision.PairGrid.Portion.excess` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.excess {n X M L p : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hh : PrimeCollision.PairGrid.Portion n L M X) (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) (hp : Nat.Prime p) :
  n < L ^ 26 * (Nat.log 2 (PrimeCollision.PairGrid.cofactor X p) + 1)
```

### [`collide.lean`](lean/collide.lean)

**verified (not standalone, imports `precise.lean`).**

- `PrimeCollision.RationalGrid.pow_relative` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.pow_relative {A B U : ℕ} (h : A ≤ B) (hg : U * (B - A) ≤ B) (r : ℕ) :
  U * (B ^ r - A ^ r) ≤ r * B ^ r
```

- `PrimeCollision.RationalGrid.lift_ratio` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.lift_ratio {A B P R r D : ℕ} (hB : 0 < B) (h : A ≤ B) (hg : 2 ^ (32 * D) * (B - A) ≤ B)
  (hr : r ≤ 2 ^ (16 * D)) (he : P * B ^ r = R * A ^ r) : P ≤ R ∧ 2 ^ (16 * D) * (R - P) ≤ R
```

- `PrimeCollision.RationalGrid.collide_id` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.collide_id {r p d e N v i j i' j' : ℕ} (hp : 0 < p) (hi : i ≤ N * r + i')
  (hj : j' ≤ v * r + j) (he : 2 ^ i * p ^ j * d ^ r = 2 ^ i' * p ^ j' * e ^ r) :
  p ^ (v * r + j - j') * (2 ^ N * d) ^ r = 2 ^ (N * r + i' - i) * (p ^ v * e) ^ r
```

- `PrimeCollision.RationalGrid.Near.lo` · line 53 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.Near.lo {p d e v N L : ℕ} (self : PrimeCollision.RationalGrid.Near p d e v N L) : 2 ≤ L
```

- `PrimeCollision.RationalGrid.Near.ppos` · line 54 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.Near.ppos {p d e v N L : ℕ} (self : PrimeCollision.RationalGrid.Near p d e v N L) : 2 ≤ p
```

- `PrimeCollision.RationalGrid.Near.ord` · line 55 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.Near.ord {p d e v N L : ℕ} (self : PrimeCollision.RationalGrid.Near p d e v N L) : e < d
```

- `PrimeCollision.RationalGrid.Near.epos` · line 56 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.Near.epos {p d e v N L : ℕ} (self : PrimeCollision.RationalGrid.Near p d e v N L) : 0 < e
```

- `PrimeCollision.RationalGrid.Near.cap` · line 57 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.Near.cap {p d e v N L : ℕ} (self : PrimeCollision.RationalGrid.Near p d e v N L) : d ≤ 2 ^ L
```

- `PrimeCollision.RationalGrid.Near.vcap` · line 58 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.Near.vcap {p d e v N L : ℕ} (self : PrimeCollision.RationalGrid.Near p d e v N L) :
  v ≤ 2 ^ L
```

- `PrimeCollision.RationalGrid.Near.ncap` · line 59 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.Near.ncap {p d e v N L : ℕ} (self : PrimeCollision.RationalGrid.Near p d e v N L) :
  N ≤ 2 ^ L
```

- `PrimeCollision.RationalGrid.Near.coeff` · line 60 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.Near.coeff {p d e v N L : ℕ} (self : PrimeCollision.RationalGrid.Near p d e v N L) :
  N ≤ L * v
```

- `PrimeCollision.RationalGrid.Near.vbig` · line 61 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.Near.vbig {p d e v N L : ℕ} (self : PrimeCollision.RationalGrid.Near p d e v N L) :
  2 ^ 180 * L ^ 18 ≤ v
```

- `PrimeCollision.RationalGrid.Near.nbig` · line 62 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.Near.nbig {p d e v N L : ℕ} (self : PrimeCollision.RationalGrid.Near p d e v N L) :
  PrimeCollision.RationalGrid.side L ≤ N
```

- `PrimeCollision.RationalGrid.Near.low` · line 63 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.Near.low {p d e v N L : ℕ} (self : PrimeCollision.RationalGrid.Near p d e v N L) :
  p ^ v * e ≤ 2 ^ N * d
```

- `PrimeCollision.RationalGrid.Near.high` · line 64 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.Near.high {p d e v N L : ℕ} (self : PrimeCollision.RationalGrid.Near p d e v N L) :
  2 ^ (32 * PrimeCollision.RationalGrid.prec L) * (2 ^ N * d - p ^ v * e) ≤ 2 ^ N * d
```

- `PrimeCollision.RationalGrid.Near.lower` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.Near.lower {p d e N v L : ℕ} (h : PrimeCollision.RationalGrid.Near p d e v N L) :
  2 * PrimeCollision.RationalGrid.side L ≤ v ∧ 2 * (2 ^ 40 * (4 * L) ^ 2) ≤ v
```

- `PrimeCollision.RationalGrid.Near.precise` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.Near.precise {p d e N v L : ℕ} (h : PrimeCollision.RationalGrid.Near p d e v N L) :
  L ≤ 16 * PrimeCollision.RationalGrid.prec L ∧ 2 ^ 44 * (4 * L) ^ 3 ≤ 16 * PrimeCollision.RationalGrid.prec L
```

- `PrimeCollision.RationalGrid.collide_absurd` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.collide_absurd {r p q d e N v L i j i' j' : ℕ}
  (h : PrimeCollision.RationalGrid.Near p d e v N L) (hq : Nat.Prime q) (hqp : q ∣ p) (hq2 : ¬q ∣ 2) (hr : 0 < r)
  (hr' : r ≤ PrimeCollision.RationalGrid.side L) (hi : i ≤ PrimeCollision.RationalGrid.side L)
  (hi' : i' ≤ PrimeCollision.RationalGrid.side L) (hj' : j' ≤ PrimeCollision.RationalGrid.side L)
  (he : 2 ^ i * p ^ j * d ^ r = 2 ^ i' * p ^ j' * e ^ r) : False
```

- `PrimeCollision.RationalGrid.mult_pos` · line 124 · verified · axioms `propext`

```lean
PrimeCollision.RationalGrid.mult_pos {d e : ℕ} (hd : 0 < d) (he : 0 < e) (K k : ℕ) :
  0 < PrimeCollision.RationalGrid.mult d e K k
```

- `PrimeCollision.RationalGrid.mult_strict` · line 127 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.mult_strict {d e : ℕ} (he : 0 < e) (hd : e < d) {i j K : ℕ} (hij : i < j) (hj : j ≤ K) :
  PrimeCollision.RationalGrid.mult d e K i < PrimeCollision.RationalGrid.mult d e K j
```

- `PrimeCollision.RationalGrid.unequal_last` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.unequal_last {p q d e N v L i j i' j' : ℕ}
  (h : PrimeCollision.RationalGrid.Near p d e v N L) (hq : Nat.Prime q) (hqp : q ∣ p) (hq2 : ¬q ∣ 2) {k k' : ℕ}
  (hi : i ≤ PrimeCollision.RationalGrid.side L) (hi' : i' ≤ PrimeCollision.RationalGrid.side L)
  (hj' : j' ≤ PrimeCollision.RationalGrid.side L) (hk : k ≤ PrimeCollision.RationalGrid.side L) (hk' : k' < k)
  (he :
    PrimeCollision.RationalGrid.ordinate p d e (PrimeCollision.RationalGrid.side L) i j k =
      PrimeCollision.RationalGrid.ordinate p d e (PrimeCollision.RationalGrid.side L) i' j' k') :
  False
```

- `PrimeCollision.RationalGrid.y_injective` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.y_injective {p q d e N v L : ℕ} (h : PrimeCollision.RationalGrid.Near p d e v N L)
  (hq : Nat.Prime q) (hqp : q ∣ p) (hq2 : ¬q ∣ 2) : Function.Injective (PrimeCollision.RationalGrid.y p d e)
```

### [`composite.lean`](lean/composite.lean)

**verified (not standalone, imports `base2.lean`).**

- `PrimeCollision.Above.coprime` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.Above.coprime {M A i : ℕ} (ha : PrimeCollision.Above A M) (hi : 0 < i) (hi' : i ≤ A) : M.Coprime i
```

- `PrimeCollision.into_gcd_power` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.into_gcd_power {M u v : ℕ} (h : M ∣ u ^ v) : M ∣ u.gcd M ^ v
```

- `PrimeCollision.composite_lift` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.composite_lift {M k n a b e v : ℕ} (hc : M.Coprime 2) (ha : 0 < a) (ha' : PrimeCollision.Above a M)
  (hM : M ∣ (2 ^ k - k) ^ v) (hn : M ∣ 2 ^ n - n) (hr : a * k = b * n + e) (he : k ^ a = 2 ^ e * n ^ b) : M ∣ 2 ^ k - k
```

- `PrimeCollision.IGrid.dvd_any` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.dvd_any {n k v B H A W M g : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ}
  (hg : PrimeCollision.IGrid n k v B H A W D f t) (hp : M.Coprime 2) (hk : g ∣ 2 ^ k - k) (hn : M ∣ 2 ^ n - n)
  (hM : M ∣ g ^ v) : M ∣ (PrimeCollision.iaux B D k n f t).natAbs
```

- `PrimeCollision.composite_grid` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.composite_grid {n k M p v L q h : ℕ} (hnL : n ≤ 2 ^ L) (hk : 0 < k) (hkn : k < n) (hc : M.Coprime 2)
  (haM : PrimeCollision.Above q M) (hM : M ∣ (2 ^ k - k) ^ v) (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q * h)
  (hlarge : 2 ^ (80 * q * L) < p) (hpk : p ∣ 2 ^ k - k) (hpn : M ∣ 2 ^ n - n) (hpn' : p ∣ 2 ^ n - n) :
  (¬∃ j, n = 2 ^ j) ∧ PrimeCollision.Related n k ∧ M ∣ 2 ^ k - k ∨
    ∃ D f t, PrimeCollision.IGrid n k v (6 * (v * q)) (3 * (v * q)) (16 * (v * q) * L) (16 * (v * q) * L + 2 * h) D f t
```

- `PrimeCollision.group_bound` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.group_bound {n k M v L q h : ℕ} (hnL : n ≤ 2 ^ L) (hl : 2 ≤ L) (hk : 0 < k) (hkn : k < n)
  (hc : M.Coprime 2) (ha : PrimeCollision.Above q M) (hq : 0 < q) (hnq : n ≤ q * h) (hm : M ∣ (2 ^ k - k) ^ v)
  (hn : M ∣ 2 ^ n - n) :
  (¬∃ j, n = 2 ^ j) ∧ PrimeCollision.Related n k ∧ M ∣ 2 ^ k - k ∨ M ≤ 2 ^ max (80 * q * L * v) (4 * h)
```

- `PrimeCollision.supplied_dvd` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.supplied_dvd (n A k : ℕ) : PrimeCollision.suppliedPart n A k ∣ 2 ^ n - n
```

- `PrimeCollision.prime_supplied` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.prime_supplied {n A k p : ℕ} (hp : Nat.Prime p) (h : p ∣ PrimeCollision.suppliedPart n A k) :
  p ∈ PrimeCollision.suppliedPrimes n A k
```

- `PrimeCollision.supplied_above` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.supplied_above (n A k : ℕ) : PrimeCollision.Above A (PrimeCollision.suppliedPart n A k)
```

- `PrimeCollision.growth_ge` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.growth_ge {n A k p : ℕ} (hp : p ∈ PrimeCollision.suppliedPrimes n A k) :
  (2 ^ n - n).factorization p ≤ PrimeCollision.growth n A k * (2 ^ k - k).factorization p
```

- `PrimeCollision.supplied_power` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.supplied_power (n A k : ℕ) :
  PrimeCollision.suppliedPart n A k ∣ (2 ^ k - k) ^ PrimeCollision.growth n A k
```

- `PrimeCollision.supplied_pos` · line 219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.supplied_pos (n A k : ℕ) : 0 < PrimeCollision.suppliedPart n A k
```

- `PrimeCollision.supplied_cover` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.supplied_cover {n A : ℕ} (hn : 0 < n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  2 ^ n - n ≤
    (∏ k ∈ PrimeCollision.sourceSet n A, PrimeCollision.suppliedPart n A k) * PrimeCollision.smallPart (2 ^ n - n) A
```

- `PrimeCollision.bit_choice` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.bit_choice {b v n A L : ℕ} (hb : b ≤ n) (hv : 0 < v) (hl : 2 ≤ L) (ha : n ≤ A ^ 2)
  (hbig : 2048 * n * L * v < b ^ 2) : ∃ q h, 0 < q ∧ q ≤ A ∧ n ≤ q * h ∧ max (80 * q * L * v) (4 * h) < b
```

- `PrimeCollision.heavy_source` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.heavy_source {n A k L : ℕ} (hl : 2 ≤ L) (hnL : n ≤ 2 ^ L) (ha : n ≤ A ^ 2) (ha2 : 2 ≤ A)
  (hk : k ∈ PrimeCollision.sourceSet n A) (h : k ∉ PrimeCollision.lightSources n A L) :
  (¬∃ j, n = 2 ^ j) ∧ PrimeCollision.Related n k ∧ PrimeCollision.suppliedPart n A k ∣ 2 ^ k - k
```

- `PrimeCollision.light_bits_square` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.light_bits_square (n A L : ℕ) :
  PrimeCollision.lightBits n A L ^ 2 ≤
    2048 * n * L * (PrimeCollision.sourceSet n A).card * PrimeCollision.growthTotal n A
```

- `PrimeCollision.growth_cover` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.growth_cover (hc : PrimeCollision.okRelations = true) {n A L : ℕ} (hn : 0 < n) (hl : 2 ≤ L)
  (hnL : n ≤ 2 ^ L) (ha : n ≤ A ^ 2) (ha2 : 2 ≤ A) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2 + PrimeCollision.lightBits n A L) * PrimeCollision.smallPart (2 ^ n - n) A
```

### [`conclusion.lean`](lean/unverified/conclusion.lean)

**unverified — fails.**

First error

> Function expected at
>   sweep
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   1
> 
> Hint: The identifier `sweep` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

- `sweep_test` · line 4 · unverified · axioms unavailable

```lean
theorem sweep_test : sweep 1 15 1 = true
```

- `prefix_32768` · line 6 · unverified · axioms unavailable

```lean
theorem prefix_32768 {n : ℕ} (hn : 0 < n) (hup : n ≤ 32768)
    (h : ¬∃ p : ℕ, Prim n p) : n ∈ ({1,5,16} : Finset ℕ)
```

- `of_small_part` · line 11 · unverified · axioms unavailable

```lean
theorem of_small_part
    (hs : ∀ n : ℕ, 32768 < n → ∃ T D : ℕ, T ≤ n ∧ 3 ≤ D ∧ n ≤ T*D ∧
      2^(n/2)*smallPart (2^n-n) (2^D*n^T) < 2^n-n) :
    ∀ n : ℕ, 0 < n → (¬∃ p : ℕ, Prim n p) → n ∈ ({1,5,16} : Finset ℕ)
```

- `of_small_count` · line 21 · unverified · axioms unavailable

```lean
theorem of_small_count
    (hs : ∀ n : ℕ, 32768 < n → ∃ T D L : ℕ, T ≤ n ∧ 3 ≤ D ∧ n ≤ T*D ∧
      n ≤ 2^L ∧ n/2 + (D+L*T)*smallCount (2^n-n) (2^D*n^T) + 1 < n) :
    ∀ n : ℕ, 0 < n → (¬∃ p : ℕ, Prim n p) → n ∈ ({1,5,16} : Finset ℕ)
```

### [`count.lean`](lean/unverified/count.lean)

**unverified — fails.**

First error

> Details omitted by the publication scan.

- `two_part` · line 4 · unverified · axioms unavailable

```lean
theorem two_part {n : ℕ} (hn : 0 < n) :
    2^(2^n-n).factorization 2 ≤ n
```

- `odd_part_bound` · line 13 · unverified · axioms unavailable

```lean
theorem odd_part_bound {n B r : ℕ} (hn : 0 < n) (hB : 0 < B)
    (hr : oddCount (2^n-n) ≤ r) :
    smallPart (2^n-n) B ≤ n*B^r
```

- `prefix_relation_bound` · line 36 · unverified · axioms unavailable

```lean
theorem prefix_relation_bound (hc : okRelations = true)
    {n D T : ℕ} (hn : 0 < n) (hn24 : n ≤ 2^24)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    2^n-n ≤ smallPart (2^n-n) (2^D*n^T)
```

- `count_consequence` · line 59 · unverified · axioms unavailable

```lean
theorem count_consequence {n L T D A r : ℕ} (hn : 0 < n) (hl : n ≤ 2^L)
    (hr : oddCount (2^n-n) ≤ r)
    (hbound : 2^n-n ≤ 2^A * smallPart (2^n-n) (2^D*n^T)) :
    n ≤ A + (L + (D+L*T)*r) + 1
```

- `affine_log` · line 81 · unverified · axioms unavailable

```lean
theorem affine_log {n u v j : ℕ}
    (hb : u*(j+1)+v < 2^j) (hn : 2^j ≤ n) :
    u*(Nat.log 2 n+1)+v < n
```

- `odd_factors_32` · line 96 · unverified · axioms unavailable

```lean
theorem odd_factors_32 (hc : okRelations = true)
    {n : ℕ} (hn : 65536 < n) (h : ¬ ∃ p : ℕ, Prim n p) :
    32 ≤ oddCount (2^n-n)
```

- `div_choice` · line 119 · unverified · axioms unavailable

```lean
theorem div_choice {n T : ℕ} (ht : 0 < T) (h : 3*T ≤ n) :
    n ≤ T*(n/T+1) ∧ 3 ≤ n/T+1 ∧ T ≤ n ∧ T*(n/T+1) ≤ n+T
```

- `growing_bound` · line 127 · unverified · axioms unavailable

```lean
theorem growing_bound (hc : okRelations = true) {n L r : ℕ} (hn : 0 < n)
    (hl : n ≤ 2^L) (hr : 0 < r) (hcount : oddCount (2^n-n) ≤ r)
    (h : ¬∃ p : ℕ, Prim n p) :
    n ≤ (16*r^2+4)*L + 4*r+4
```

- `growing_prefix` · line 145 · unverified · axioms unavailable

```lean
theorem growing_prefix (hc : okRelations = true) {n L r : ℕ} (hn : 0 < n)
    (hl : n ≤ 2^L) (hr : 0 < r) (hcount : oddCount (2^n-n) ≤ r)
    (hsmall : n ≤ 2^24) (h : ¬∃ p : ℕ, Prim n p) :
    n ≤ (4*r^2+2)*L + 2*r+2
```

### [`count2.lean`](lean/count2.lean)

**verified (not standalone, imports `agg2.lean`).**

- `PrimeCollision.odd_part_bound` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.odd_part_bound {n B r : ℕ} (hn : 0 < n) (hB : 0 < B) (hr : PrimeCollision.oddCount (2 ^ n - n) ≤ r) :
  PrimeCollision.smallPart (2 ^ n - n) B ≤ n * B ^ r
```

- `PrimeCollision.count_consequence` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.count_consequence {n L T D A r : ℕ} (hn : 0 < n) (hl : n ≤ 2 ^ L)
  (hr : PrimeCollision.oddCount (2 ^ n - n) ≤ r)
  (hbound : 2 ^ n - n ≤ 2 ^ A * PrimeCollision.smallPart (2 ^ n - n) (2 ^ D * n ^ T)) :
  n ≤ A + (L + (D + L * T) * r) + 1
```

- `PrimeCollision.div_choice` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.div_choice {n T : ℕ} (ht : 0 < T) (h : 3 * T ≤ n) :
  n ≤ T * (n / T + 1) ∧ 3 ≤ n / T + 1 ∧ T ≤ n ∧ T * (n / T + 1) ≤ n + T
```

- `PrimeCollision.growing_bound` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.growing_bound (hc : PrimeCollision.okRelations = true) {n L r : ℕ} (hn : 0 < n) (hl : n ≤ 2 ^ L)
  (hr : 0 < r) (hcount : PrimeCollision.oddCount (2 ^ n - n) ≤ r) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  n ≤ (16 * r ^ 2 + 4) * L + 4 * r + 4
```

### [`countTest.lean`](lean/countTest.lean)

**verified.**

- `PrimeCollision.short_relation` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.short_relation {k n T D : ℕ} (hk : D ≤ k) (hkn : k < n) (hD : 0 < D) (hN : n ≤ T * D) :
  ∃ a b e, 0 < a ∧ a ≤ T ∧ 0 < b ∧ b ≤ T ∧ e < D ∧ (a * k = b * n + e ∨ b * n = a * k + e)
```

- `PrimeCollision.shift_ne` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shift_ne {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hbig : (L * T) ^ T < y) (hr : a * x = b * y + e) : x ^ a ≠ 2 ^ e * y ^ b
```

- `PrimeCollision.unshifted_ne` · line 85 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.unshifted_ne {k n a b T : ℕ} (hkn : k < n) (ha : a ≤ T) (hb : 0 < b) (hbig : T ^ T < k)
  (hr : a * k = b * n) : k ^ a ≠ n ^ b
```

- `PrimeCollision.shift_mod` · line 108 · verified · axioms `propext`

```lean
PrimeCollision.shift_mod {p x y a b e : ℕ} (hx : x ≡ 2 ^ x [MOD p]) (hy : y ≡ 2 ^ y [MOD p]) (hr : a * x = b * y + e) :
  x ^ a ≡ 2 ^ e * y ^ b [MOD p]
```

- `PrimeCollision.pow_congr` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pow_congr {x p : ℕ} (h : p ∣ 2 ^ x - x) : x ≡ 2 ^ x [MOD p]
```

- `PrimeCollision.shared_bound` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shared_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.primitive_of_large` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_large {n p D T L : ℕ} (hp : Nat.Prime p) (hpn : p ∣ 2 ^ n - n) (hL : 0 < L)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) (hpD : 2 ^ D * n ^ T < p) : Prim n p
```

- `PrimeCollision.many_factors` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.many_factors {n D T L : ℕ} (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D)
  (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ (2 ^ D * n ^ T) ^ (2 ^ n - n).primeFactorsList.length
```

- `PrimeCollision.primitive_of_few` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_few {n D T L r : ℕ} (hn : 0 < n) (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : (L * T) ^ T < D) (hr : (2 ^ n - n).primeFactorsList.length ≤ r) (hsize : (D + L * T) * r + 1 < n) :
  ∃ p, Prim n p
```

- `PrimeCollision.power_ratio_step` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio_step {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) : (m + 1) ^ k < k * m ^ k
```

- `PrimeCollision.power_ratio` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio {k n : ℕ} (hk : 3 ≤ k) (hkn : k < n) : n ^ k < k ^ n
```

- `PrimeCollision.negative_shift_ne` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.negative_shift_ne {k n a b e : ℕ} (hk : 3 ≤ k) (hkn : k < n) (hb : 0 < b) (hr : b * n = a * k + e) :
  n ^ b ≠ 2 ^ e * k ^ a
```

- `PrimeCollision.flat_factor_ne` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.flat_factor_ne {n k a b e q : ℕ} (hk : 0 < k) (hkn : k < n) (hb : 0 < b) (hq : ¬q ∣ 2)
  (hq1 : n.factorization q = 1) (hr : a * k = b * n + e) : k ^ a ≠ 2 ^ e * n ^ b
```

- `PrimeCollision.radical_bound` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.radical_bound {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hr : a * x = b * y + e) (ha0 : 0 < a) (h : x ^ a = 2 ^ e * y ^ b) : ∏ p ∈ y.primeFactors, p ≤ L * T
```

- `PrimeCollision.refined_bound` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.refined_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hgood : L * T < ∏ q ∈ n.primeFactors, q ∨ ∃ q, ¬q ∣ 2 ∧ n.factorization q = 1) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.lift_shared` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.lift_shared {p k n a b e v : ℕ} (hp : Nat.Prime p) (hkp : k < p) (hk : 0 < k) (ha : 0 < a) (hap : a < p)
  (hd : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) (hr : a * k = b * n + e) (he : k ^ a = 2 ^ e * n ^ b) :
  p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.normalize_relation` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.normalize_relation {n k q : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) :
  have t := k.factorization q;
  have l := n.factorization q;
  0 < t ∧ t < l ∧ ∃ h, 0 < h ∧ l * k = t * n + h ∧ k ^ l = 2 ^ h * n ^ t
```

- `PrimeCollision.related_size` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_size {n k q L u : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
  (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u) (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) :
  k.factorization q < u ∧ 2 * u * k ≤ n
```

- `PrimeCollision.ratio_strict` · line 467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ratio_strict {k j : ℕ} (hk : 2 ≤ k) (hkj : k < j) : j * 2 ^ k < k * 2 ^ j
```

- `PrimeCollision.related_unique` · line 478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_unique {n k j q : ℕ} (hr : Related n k) (hs : Related n j) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (ht : k.factorization q = j.factorization q) : k = j
```

- `PrimeCollision.no_power_two` · line 501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_power_two {n k p D T : ℕ} (hr : Related n k) (hp : 2 ^ D * n ^ T < p) (hkn : D ≤ k) (hN : n ≤ T * D)
  (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n) (hpow : ∃ j, n = 2 ^ j) : False
```

- `PrimeCollision.large_prime_structure` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.large_prime_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k)
  (hpn : p ∣ 2 ^ n - n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hp : Nat.Prime p) (hTn : T ≤ n) (hlarge : 2 ^ D * n ^ T < p) :
  (¬∃ j, n = 2 ^ j) ∧ Related n k ∧ ∀ (v : ℕ), p ^ v ∣ 2 ^ n - n → p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.related_sum` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum {n L u : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) :
  2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.cover_estimate` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_estimate {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * B ^ smallCount m B
```

- `PrimeCollision.small_prime_mass` · line 634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass {n L u D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n)
  (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.related_data` · line 663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_data {n k q L : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
  (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) :
  2 * k ≤ n ∧
    L ^ 2 < 2 ^ k.factorization 2 ∧
      ∃ t h,
        0 < t ∧
          t ≤ n.factorization q ∧ h ≤ L ^ 2 ∧ n.factorization q * k = t * n + h ∧ k ^ n.factorization q = 2 ^ h * n ^ t
```

- `PrimeCollision.small_diff_eq` · line 743 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.small_diff_eq {x y b : ℕ} (hx : b ∣ x) (hy : b ∣ y) (h1 : x < y + b) (h2 : y < x + b) : x = y
```

- `PrimeCollision.related_eq` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_eq {n k j q L : ℕ} (hr : Related n k) (hs : Related n j) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) : k = j
```

- `PrimeCollision.related_sum_sharp` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum_sharp {n L : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L)
  (hbig : L ^ 5 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.small_prime_mass_sharp` · line 816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass_sharp {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.small_count_lower` · line 846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_count_lower {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) :
  n ≤ n / 2 + (D + L * T) * smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.checkUp_spec` · line 891 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.checkUp_spec {f : ℕ → Bool} {m i : ℕ} (h : checkUp f m = true) (hi : 0 < i) (hle : i ≤ m) : f i = true
```

- `PrimeCollision.checked_ne` · line 901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.checked_ne (hc : okRelations = true) {l t i j h A k n : ℕ} (hl : l ≤ 15) (ht : 0 < t) (ht5 : t ≤ 5)
  (htl : t < l) (hi : 0 < i) (hi24 : i ≤ 24) (hj : j ≤ 24) (hh : h = l * i - t * j) (hb : 3 ^ t ≤ h)
  (hd : 2 ^ min i j ∣ h) (ha : 1 < A) (had : A ∣ h) (hk : k = 2 ^ i * A) (hk3 : 3 ≤ k) (hkn : k < n)
  (hr : l * k = t * n + h) : k ^ l ≠ 2 ^ h * n ^ t
```

- `PrimeCollision.factor_bound` · line 926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.factor_bound {n q L : ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hb : n ≤ q ^ L) : n.factorization q ≤ L
```

- `PrimeCollision.no_small_relation` · line 931 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_small_relation (hc : okRelations = true) {n k q : ℕ} (hr : Related n k) (hq : Nat.Prime q)
  (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hN : n ≤ 2 ^ 24) : False
```

- `PrimeCollision.log_fifth_estimate` · line 1000 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.log_fifth_estimate {d : ℕ} (hd : 24 ≤ d) : (d + 1) ^ 5 < 2 ^ d
```

- `PrimeCollision.sum_bound` · line 1010 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sum_bound (hc : okRelations = true) {n : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) {s : Finset ℕ}
  (hs : ∀ k ∈ s, Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.uniform_mass` · line 1029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_mass (hc : okRelations = true) {n D T : ℕ} (hn : 0 < n) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hT : T ≤ n) (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.uniform_count` · line 1057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_count (hc : okRelations = true) {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) : n ≤ n / 2 + (D + L * T) * smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.cover_part` · line 1083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_part {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * smallPart m B
```

10 more declarations are in [`countTest.lean`](lean/countTest.lean).

### [`cube.lean`](lean/cube.lean)

**verified (not standalone, imports `rational.lean`).**

- `PrimeCollision.RationalGrid.cube_few` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.cube_few {v N K : ℕ} :
  (Finset.image PrimeCollision.Plane.delta (PrimeCollision.RationalGrid.cubePoints v N K).offDiag).card ≤
    8 * (K * (K * K))
```

- `PrimeCollision.RationalGrid.cube_card` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.cube_card {v N K : ℕ} (h : K ≤ v) :
  (PrimeCollision.RationalGrid.cubePoints v N K).card = K * (K * K)
```

- `PrimeCollision.RationalGrid.cube_bounds` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.cube_bounds {p d e v N L K S : ℕ} (h : PrimeCollision.RationalGrid.Near p d e v N L)
  (hs : S ≤ K) (a : PrimeCollision.RationalGrid.Cube K) {j : ℕ} (hj : j ≤ S) :
  PrimeCollision.PairGrid.first v N a ≤ 2 * K * L * v ∧ PrimeCollision.RationalGrid.z v a + j * v ≤ 4 * K * v
```

- `PrimeCollision.RationalGrid.height_limits` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.height_limits {p d e v N L K S D M Z : ℕ} (h : PrimeCollision.RationalGrid.Near p d e v N L)
  (hh : 2 * S * (K * L * v + M + L * Z) ≤ v * D) (s : Fin S) :
  Real.exp (↑↑s * (PrimeCollision.RationalGrid.off K e + PrimeCollision.RationalGrid.off K e)) ≤ 2 ^ D ∧
    Real.exp (↑↑s * PrimeCollision.PairGrid.slope v 2 * ↑M) ≤ 2 ^ D ∧
      Real.exp (↑↑s * PrimeCollision.RationalGrid.mu v d e * ↑Z) ≤ 2 ^ D ∧
        ∀ (x z : ℕ),
          x ≤ M →
            z ≤ Z →
              Real.exp
                  (↑↑s *
                    (PrimeCollision.RationalGrid.height v d e K x z + PrimeCollision.RationalGrid.height v d e K x z)) ≤
                2 ^ D
```

- `PrimeCollision.RationalGrid.cube_contra` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.cube_contra {p q d e v N L S T : ℕ} (h : PrimeCollision.RationalGrid.Near p d e v N L)
  (hq : Nat.Prime q) (hqp : q ∣ p) (hq2 : ¬q ∣ 2) (hs : S ≤ PrimeCollision.RationalGrid.side L)
  (hJ : 2 * PrimeCollision.RationalGrid.side L * S ≤ v)
  (hsz :
    PrimeCollision.Plane.Sizes S T (PrimeCollision.RationalGrid.prec L) (2 * PrimeCollision.RationalGrid.side L * L * v)
      (4 * PrimeCollision.RationalGrid.side L * v))
  (hh :
    2 * S *
        (PrimeCollision.RationalGrid.side L * L * v + 2 * PrimeCollision.RationalGrid.side L * L * v +
          L * (4 * PrimeCollision.RationalGrid.side L * v)) ≤
      v * PrimeCollision.RationalGrid.prec L)
  (hbig :
    128 * (4 * (S * T)) ^ 2 ≤
      PrimeCollision.RationalGrid.side L * (PrimeCollision.RationalGrid.side L * PrimeCollision.RationalGrid.side L)) :
  False
```

- `PrimeCollision.RationalGrid.rational_impossible` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RationalGrid.rational_impossible {p q d e v N L : ℕ} (h : PrimeCollision.RationalGrid.Near p d e v N L)
  (hq : Nat.Prime q) (hqp : q ∣ p) (hq2 : ¬q ∣ 2) : False
```

### [`data.lean`](lean/data.lean)

**verified.**

- `PrimeCollision.short_relation` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.short_relation {k n T D : ℕ} (hk : D ≤ k) (hkn : k < n) (hD : 0 < D) (hN : n ≤ T * D) :
  ∃ a b e, 0 < a ∧ a ≤ T ∧ 0 < b ∧ b ≤ T ∧ e < D ∧ (a * k = b * n + e ∨ b * n = a * k + e)
```

- `PrimeCollision.shift_ne` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shift_ne {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hbig : (L * T) ^ T < y) (hr : a * x = b * y + e) : x ^ a ≠ 2 ^ e * y ^ b
```

- `PrimeCollision.unshifted_ne` · line 85 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.unshifted_ne {k n a b T : ℕ} (hkn : k < n) (ha : a ≤ T) (hb : 0 < b) (hbig : T ^ T < k)
  (hr : a * k = b * n) : k ^ a ≠ n ^ b
```

- `PrimeCollision.shift_mod` · line 108 · verified · axioms `propext`

```lean
PrimeCollision.shift_mod {p x y a b e : ℕ} (hx : x ≡ 2 ^ x [MOD p]) (hy : y ≡ 2 ^ y [MOD p]) (hr : a * x = b * y + e) :
  x ^ a ≡ 2 ^ e * y ^ b [MOD p]
```

- `PrimeCollision.pow_congr` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pow_congr {x p : ℕ} (h : p ∣ 2 ^ x - x) : x ≡ 2 ^ x [MOD p]
```

- `PrimeCollision.shared_bound` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shared_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.primitive_of_large` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_large {n p D T L : ℕ} (hp : Nat.Prime p) (hpn : p ∣ 2 ^ n - n) (hL : 0 < L)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) (hpD : 2 ^ D * n ^ T < p) : Prim n p
```

- `PrimeCollision.many_factors` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.many_factors {n D T L : ℕ} (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D)
  (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ (2 ^ D * n ^ T) ^ (2 ^ n - n).primeFactorsList.length
```

- `PrimeCollision.primitive_of_few` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_few {n D T L r : ℕ} (hn : 0 < n) (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : (L * T) ^ T < D) (hr : (2 ^ n - n).primeFactorsList.length ≤ r) (hsize : (D + L * T) * r + 1 < n) :
  ∃ p, Prim n p
```

- `PrimeCollision.power_ratio_step` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio_step {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) : (m + 1) ^ k < k * m ^ k
```

- `PrimeCollision.power_ratio` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio {k n : ℕ} (hk : 3 ≤ k) (hkn : k < n) : n ^ k < k ^ n
```

- `PrimeCollision.negative_shift_ne` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.negative_shift_ne {k n a b e : ℕ} (hk : 3 ≤ k) (hkn : k < n) (hb : 0 < b) (hr : b * n = a * k + e) :
  n ^ b ≠ 2 ^ e * k ^ a
```

- `PrimeCollision.flat_factor_ne` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.flat_factor_ne {n k a b e q : ℕ} (hk : 0 < k) (hkn : k < n) (hb : 0 < b) (hq : ¬q ∣ 2)
  (hq1 : n.factorization q = 1) (hr : a * k = b * n + e) : k ^ a ≠ 2 ^ e * n ^ b
```

- `PrimeCollision.radical_bound` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.radical_bound {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hr : a * x = b * y + e) (ha0 : 0 < a) (h : x ^ a = 2 ^ e * y ^ b) : ∏ p ∈ y.primeFactors, p ≤ L * T
```

- `PrimeCollision.refined_bound` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.refined_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hgood : L * T < ∏ q ∈ n.primeFactors, q ∨ ∃ q, ¬q ∣ 2 ∧ n.factorization q = 1) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.lift_shared` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.lift_shared {p k n a b e v : ℕ} (hp : Nat.Prime p) (hkp : k < p) (hk : 0 < k) (ha : 0 < a) (hap : a < p)
  (hd : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) (hr : a * k = b * n + e) (he : k ^ a = 2 ^ e * n ^ b) :
  p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.normalize_relation` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.normalize_relation {n k q : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) :
  have t := k.factorization q;
  have l := n.factorization q;
  0 < t ∧ t < l ∧ ∃ h, 0 < h ∧ l * k = t * n + h ∧ k ^ l = 2 ^ h * n ^ t
```

- `PrimeCollision.related_size` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_size {n k q L u : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
  (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u) (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) :
  k.factorization q < u ∧ 2 * u * k ≤ n
```

- `PrimeCollision.ratio_strict` · line 467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ratio_strict {k j : ℕ} (hk : 2 ≤ k) (hkj : k < j) : j * 2 ^ k < k * 2 ^ j
```

- `PrimeCollision.related_unique` · line 478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_unique {n k j q : ℕ} (hr : Related n k) (hs : Related n j) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (ht : k.factorization q = j.factorization q) : k = j
```

- `PrimeCollision.no_power_two` · line 501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_power_two {n k p D T : ℕ} (hr : Related n k) (hp : 2 ^ D * n ^ T < p) (hkn : D ≤ k) (hN : n ≤ T * D)
  (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n) (hpow : ∃ j, n = 2 ^ j) : False
```

- `PrimeCollision.large_prime_structure` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.large_prime_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k)
  (hpn : p ∣ 2 ^ n - n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hp : Nat.Prime p) (hTn : T ≤ n) (hlarge : 2 ^ D * n ^ T < p) :
  (¬∃ j, n = 2 ^ j) ∧ Related n k ∧ ∀ (v : ℕ), p ^ v ∣ 2 ^ n - n → p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.related_sum` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum {n L u : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) :
  2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.cover_estimate` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_estimate {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * B ^ smallCount m B
```

- `PrimeCollision.small_prime_mass` · line 634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass {n L u D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n)
  (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.related_data` · line 663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_data {n k q L : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
  (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) :
  2 * k ≤ n ∧
    L ^ 2 < 2 ^ k.factorization 2 ∧
      ∃ t h,
        0 < t ∧
          t ≤ n.factorization q ∧ h ≤ L ^ 2 ∧ n.factorization q * k = t * n + h ∧ k ^ n.factorization q = 2 ^ h * n ^ t
```

- `PrimeCollision.small_diff_eq` · line 743 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.small_diff_eq {x y b : ℕ} (hx : b ∣ x) (hy : b ∣ y) (h1 : x < y + b) (h2 : y < x + b) : x = y
```

- `PrimeCollision.related_eq` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_eq {n k j q L : ℕ} (hr : Related n k) (hs : Related n j) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) : k = j
```

- `PrimeCollision.related_sum_sharp` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum_sharp {n L : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L)
  (hbig : L ^ 5 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.small_prime_mass_sharp` · line 816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass_sharp {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.small_count_lower` · line 846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_count_lower {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) :
  n ≤ n / 2 + (D + L * T) * smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.checkUp_spec` · line 891 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.checkUp_spec {f : ℕ → Bool} {m i : ℕ} (h : checkUp f m = true) (hi : 0 < i) (hle : i ≤ m) : f i = true
```

- `PrimeCollision.checked_ne` · line 901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.checked_ne (hc : okRelations = true) {l t i j h A k n : ℕ} (hl : l ≤ 15) (ht : 0 < t) (ht5 : t ≤ 5)
  (htl : t < l) (hi : 0 < i) (hi24 : i ≤ 24) (hj : j ≤ 24) (hh : h = l * i - t * j) (hb : 3 ^ t ≤ h)
  (hd : 2 ^ min i j ∣ h) (ha : 1 < A) (had : A ∣ h) (hk : k = 2 ^ i * A) (hk3 : 3 ≤ k) (hkn : k < n)
  (hr : l * k = t * n + h) : k ^ l ≠ 2 ^ h * n ^ t
```

- `PrimeCollision.factor_bound` · line 926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.factor_bound {n q L : ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hb : n ≤ q ^ L) : n.factorization q ≤ L
```

- `PrimeCollision.no_small_relation` · line 931 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_small_relation (hc : okRelations = true) {n k q : ℕ} (hr : Related n k) (hq : Nat.Prime q)
  (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hN : n ≤ 2 ^ 24) : False
```

- `PrimeCollision.log_fifth_estimate` · line 1000 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.log_fifth_estimate {d : ℕ} (hd : 24 ≤ d) : (d + 1) ^ 5 < 2 ^ d
```

- `PrimeCollision.sum_bound` · line 1010 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sum_bound (hc : okRelations = true) {n : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) {s : Finset ℕ}
  (hs : ∀ k ∈ s, Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.uniform_mass` · line 1029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_mass (hc : okRelations = true) {n D T : ℕ} (hn : 0 < n) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hT : T ≤ n) (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.uniform_count` · line 1057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_count (hc : okRelations = true) {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) : n ≤ n / 2 + (D + L * T) * smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.cover_part` · line 1083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_part {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * smallPart m B
```

1 more declarations are in [`data.lean`](lean/data.lean).

### [`dataCheck.lean`](lean/unverified/dataCheck.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ 0
> numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
>   ℕ
> due to the absence of the instance above
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `checkUp_spec` · line 22 · unverified · axioms unavailable

```lean
theorem checkUp_spec {f : ℕ → Bool} {m i : ℕ} (h : checkUp f m = true)
    (hi : 0 < i) (hle : i ≤ m) : f i = true
```

- `checked_ne` · line 32 · unverified · axioms unavailable

```lean
theorem checked_ne (hc : okRelations = true)
    {l t i j h A k n : ℕ}
    (hl : l ≤ 15) (ht : 0 < t) (ht5 : t ≤ 5) (htl : t < l)
    (hi : 0 < i) (hi24 : i ≤ 24) (hj : j ≤ 24)
    (hh : h = l*i-t*j) (hb : 3^t ≤ h) (hd : 2^min i j ∣ h)
    (ha : 1 < A) (had : A ∣ h) (hk : k = 2^i*A)
    (hk3 : 3 ≤ k) (hkn : k < n) (hr : l*k = t*n+h) : k^l ≠ 2^h*n^t
```

- `factor_bound` · line 57 · unverified · axioms unavailable

```lean
theorem factor_bound {n q L : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hb : n ≤ q^L) : n.factorization q ≤ L
```

- `no_small_relation` · line 62 · unverified · axioms unavailable

```lean
theorem no_small_relation (hc : okRelations = true) {n k q : ℕ}
    (hr : Related n k) (hq : q.Prime) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
    (hN : n ≤ 2^24) : False
```

- `log_fifth_estimate` · line 131 · unverified · axioms unavailable

```lean
theorem log_fifth_estimate {d : ℕ} (hd : 24 ≤ d) : (d+1)^5 < 2^d
```

- `sum_bound` · line 141 · unverified · axioms unavailable

```lean
theorem sum_bound (hc : okRelations = true) {n : ℕ} (hn : 0 < n)
    (hpow : ¬ ∃ j : ℕ, n = 2^j) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) :
    2 * ∑ k ∈ s, k ≤ n
```

- `uniform_mass` · line 160 · unverified · axioms unavailable

```lean
theorem uniform_mass (hc : okRelations = true) {n D T : ℕ} (hn : 0 < n)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    2^n-n ≤ 2^(n/2) * (2^D*n^T) ^ smallCount (2^n-n) (2^D*n^T)
```

- `uniform_count` · line 188 · unverified · axioms unavailable

```lean
theorem uniform_count (hc : okRelations = true) {n L D T : ℕ} (hn : 0 < n)
    (hL : n ≤ 2^L)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    n ≤ n/2 + (D+L*T) * smallCount (2^n-n) (2^D*n^T) + 1
```

- `cover_part` · line 214 · unverified · axioms unavailable

```lean
theorem cover_part {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
    (h : ∀ p v : ℕ, p.Prime → B < p → p ∣ m → p^v ∣ m → p^v ∣ A) :
    m ≤ A * smallPart m B
```

- `uniform_part` · line 236 · unverified · axioms unavailable

```lean
theorem uniform_part (hc : okRelations = true) {n D T : ℕ} (hn : 0 < n)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    2^n-n ≤ 2^(n/2) * smallPart (2^n-n) (2^D*n^T)
```

### [`delete.lean`](lean/delete.lean)

**verified (not standalone, imports `clean.lean`).**

- `PrimeCollision.cofactor_product` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cofactor_product {X p : ℕ} (hx : 0 < X) (hp : Nat.Prime p) :
  PrimeCollision.PairGrid.cofactor X p = ∏ q ∈ X.primeFactors.erase p, q ^ X.factorization q
```

- `PrimeCollision.cofactor_log` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cofactor_log {n L X M p : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hh : PrimeCollision.PairGrid.Portion n L M X) (hp : Nat.Prime p) (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  Nat.log 2 (PrimeCollision.PairGrid.cofactor X p) ≤
    2 * L * PrimeCollision.rootWidth n L * PrimeCollision.countExcept (2 ^ n - n) p
```

- `PrimeCollision.residual_count` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.residual_count {n L p : ℕ} (h : PrimeCollision.PairGrid.Large n L) (hp : Nat.Prime p)
  (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  n < L ^ 26 * (2 * L * PrimeCollision.rootWidth n L * PrimeCollision.countExcept (2 ^ n - n) p + 1)
```

- `PrimeCollision.residual_square` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.residual_square {n L p : ℕ} (h : PrimeCollision.PairGrid.Large n L) (hp : Nat.Prime p)
  (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) : n < 64 * L ^ 53 * PrimeCollision.countExcept (2 ^ n - n) p ^ 2
```

- `PrimeCollision.primitive_after_deletion` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_after_deletion {n p : ℕ} (hn : 2 ^ 1024 ≤ n) (hp : Nat.Prime p)
  (hc : 64 * (Nat.log 2 n + 1) ^ 53 * PrimeCollision.countExcept (2 ^ n - n) p ^ 2 ≤ n) :
  ∃ q, OMA.S_oeis_a242292.Prim n q
```

### [`detapi.lean`](lean/unverified/detapi.lean)

**unverified — fails.**

First error

> Unknown identifier `det_vandermonde_ne_zero_iff_injective`

No named theorems or lemmas found.

### [`dominant.lean`](lean/dominant.lean)

**verified (not standalone, imports `quot.lean`).**

- `PrimeCollision.PairGrid.no_large_relation` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.no_large_relation {n k L : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hr : PrimeCollision.Related n k) (hpow : ¬∃ j, n = 2 ^ j) (hk : n ≤ 3 * k) : False
```

- `PrimeCollision.PairGrid.dominant_size` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.dominant_size {n L X Y a : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (he : 2 ^ PrimeCollision.PairGrid.shift n - PrimeCollision.PairGrid.rest n = X * Y) (hy : Y ≤ X) (ha : X ≤ 2 ^ a) :
  n ≤ 3 * a
```

- `PrimeCollision.PairGrid.old_at` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.old_at {n p : ℕ} (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) (hp : Nat.Prime p)
  (hd : p ∣ 2 ^ n - n) : ∃ k, 0 < k ∧ k < n ∧ p ∣ 2 ^ k - k
```

- `PrimeCollision.PairGrid.dominant_bound` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.dominant_bound {n L p v Y : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) (hp : Nat.Prime p) (hv : 0 < v)
  (he : 2 ^ PrimeCollision.PairGrid.shift n - PrimeCollision.PairGrid.rest n = p ^ v * Y) (hy : Y ≤ p ^ v) :
  p ≤ 2 ^ (2560 * L)
```

- `PrimeCollision.PairGrid.height_fit` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.height_fit {n L q : ℕ} (h : PrimeCollision.PairGrid.Large n L) (hq : Nat.Prime q)
  (hsmall : q ≤ PrimeCollision.PairGrid.threshold n L) :
  16 * PrimeCollision.PairGrid.cost (2560 * L) (Nat.log 2 q + 1) L + L ≤ PrimeCollision.PairGrid.shift n
```

- `PrimeCollision.PairGrid.factor_bit` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.factor_bit {p v a : ℕ} (hp : Nat.Prime p) (h : p ^ v ≤ 2 ^ a) :
  v ≤ a ∧ (Nat.log 2 p + 1) * v ≤ 2 * a
```

- `PrimeCollision.PairGrid.small_impossible` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.small_impossible {n L p q v w : ℕ} (h : PrimeCollision.PairGrid.Large n L) (hp : Nat.Prime p)
  (hq : Nat.Prime q) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (hv : 0 < v)
  (he : 2 ^ PrimeCollision.PairGrid.shift n - PrimeCollision.PairGrid.rest n = p ^ v * q ^ w)
  (hn : n ≤ 3 * (2560 * L * v)) (hsmall : q ≤ PrimeCollision.PairGrid.threshold n L) : False
```

- `PrimeCollision.PairGrid.both_impossible` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.both_impossible {n L p q v w : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) (hp : Nat.Prime p) (hq : Nat.Prime q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
  (hpq : p ≠ q) (hv : 0 < v) (hw : 0 < w)
  (he : 2 ^ PrimeCollision.PairGrid.shift n - PrimeCollision.PairGrid.rest n = p ^ v * q ^ w) (hy : q ^ w ≤ p ^ v) :
  False
```

### [`encode.lean`](lean/encode.lean)

**verified (not standalone, imports `analytic.lean`, `fdiff.lean`).**

- `PrimeCollision.RealGrid.layer_pos` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.layer_pos {T S D : ℕ} (a : PrimeCollision.RealGrid.Arr T S D) (v X r : ℕ) :
  0 ≤ PrimeCollision.RealGrid.layer a v X r
```

- `PrimeCollision.RealGrid.layer_bound` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.layer_bound {T S D X v : ℕ} (a : PrimeCollision.RealGrid.Arr T S D) (r : ℕ) (hv : 0 < v)
  (hX : 0 < X) (hx : X ^ T ≤ 2 ^ D) (hs : S * X ≤ v * D) (hc : T * S ≤ 2 ^ D) :
  PrimeCollision.RealGrid.layer a v X r ≤ (2 ^ D) ^ 4
```

- `PrimeCollision.RealGrid.layer_eq` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.layer_eq {T S D X : ℕ} (a : PrimeCollision.RealGrid.Arr T S D) (v x : ℕ) (hX : 0 < X) :
  ∑ r ∈ Finset.range (T + 8 * D), PrimeCollision.RealGrid.layer a v X r * (↑x / ↑X) ^ r =
    PrimeCollision.RealGrid.approx a v x
```

- `PrimeCollision.RealGrid.code_bound` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.code_bound {T S D X v : ℕ} (a : PrimeCollision.RealGrid.Arr T S D) (r : ℕ) (hv : 0 < v)
  (hX : 0 < X) (hx : X ^ T ≤ 2 ^ D) (hs : S * X ≤ v * D) (hc : T * S ≤ 2 ^ D) (hd : 0 < D) :
  PrimeCollision.RealGrid.code a v X r < 2 ^ (8 * D)
```

- `PrimeCollision.RealGrid.collide` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.collide {T S D X v : ℕ} (hv : 0 < v) (hX : 0 < X) (hx : X ^ T ≤ 2 ^ D) (hs : S * X ≤ v * D)
  (hc : T * S ≤ 2 ^ D) (hd : 0 < D) (ht : T ≤ D) (hlo : 100 * D ≤ T * S) :
  ∃ a b, a ≠ b ∧ ∀ r < T + 8 * D, PrimeCollision.RealGrid.code a v X r = PrimeCollision.RealGrid.code b v X r
```

- `PrimeCollision.RealGrid.close_layer` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.close_layer {T S D X v : ℕ} (a b : PrimeCollision.RealGrid.Arr T S D) (r : ℕ)
  (he : PrimeCollision.RealGrid.code a v X r = PrimeCollision.RealGrid.code b v X r) :
  (2 ^ D) ^ 3 * |PrimeCollision.RealGrid.layer a v X r - PrimeCollision.RealGrid.layer b v X r| ≤ 1
```

- `PrimeCollision.RealGrid.close_approx` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.close_approx {T S D X v x : ℕ} (a b : PrimeCollision.RealGrid.Arr T S D) (hX : 0 < X)
  (hx : x ≤ X) (hl : T + 8 * D ≤ 2 ^ D)
  (he : ∀ r < T + 8 * D, PrimeCollision.RealGrid.code a v X r = PrimeCollision.RealGrid.code b v X r) :
  (2 ^ D) ^ 3 * |PrimeCollision.RealGrid.approx a v x - PrimeCollision.RealGrid.approx b v x| ≤ 2 ^ D
```

- `PrimeCollision.RealGrid.close_integer` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.close_integer {T S D X v p N i j : ℕ} (a : PrimeCollision.RealGrid.Arr T S D) (hv : 0 < v)
  (hp : p ^ v ≤ 2 ^ N) (hb : 2 ^ (8 * D) * (2 ^ N - p ^ v) ≤ 2 ^ N) (hj : j * S ≤ v) (hi : i * v + j * N ≤ X)
  (hX : 0 < X) (hx : X ^ T ≤ 2 ^ D) (hs : S * X ≤ v * D) (hc : T * S ≤ 2 ^ D) :
  (2 ^ D) ^ 8 *
      |↑(PrimeCollision.ZeroGrid.polyVal (PrimeCollision.RealGrid.coef a) (i * v + j * N) (2 ^ i * p ^ j)) -
          PrimeCollision.RealGrid.approx a v (i * v + j * N)| ≤
    (2 ^ D) ^ 5
```

- `PrimeCollision.RealGrid.same_integer` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.same_integer {B x y : ℝ} {a b : ℤ} (hb : 2 ≤ B) (h1 : B ^ 8 * |↑a - x| ≤ B ^ 5)
  (h2 : B ^ 8 * |↑b - y| ≤ B ^ 5) (h3 : B ^ 3 * |x - y| ≤ B) : a = b
```

- `PrimeCollision.RealGrid.near_vanish` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.near_vanish {T S D X v p N : ℕ} (hv : 0 < v) (hp : p ^ v ≤ 2 ^ N)
  (hb : 2 ^ (8 * D) * (2 ^ N - p ^ v) ≤ 2 ^ N) (hX : 0 < X) (hx : X ^ T ≤ 2 ^ D) (hs : S * X ≤ v * D)
  (hc : T * S ≤ 2 ^ D) (hd : 0 < D) (ht : T ≤ D) (hlo : 100 * D ≤ T * S) :
  ∃ c,
    c ≠ 0 ∧
      ∀ (i j : ℕ), j * S ≤ v → i * v + j * N ≤ X → PrimeCollision.ZeroGrid.polyVal c (i * v + j * N) (2 ^ i * p ^ j) = 0
```

### [`example2.lean`](lean/unverified/example2.lean)

**unverified — fails.**

First error

> unknown tactic

- `big_prime_lifts` · line 3 · unverified · axioms unavailable

```lean
theorem big_prime_lifts :
    80464 < (88607 : ℕ) ∧ Prim 38480 88607 ∧
    ¬ 88607^2 ∣ (2^38480-38480 : ℕ) ∧ 88607^2 ∣ (2^80464-80464 : ℕ) ∧
    ¬ 88607^3 ∣ (2^80464-80464 : ℕ)
```

### [`extra0.lean`](lean/unverified/extra0.lean)

**unverified — fails.**

First error

> Unknown identifier `blockProd`

- `extraC0` · line 8 · unverified · axioms unavailable

```lean
theorem extraC0 : fastSweep 65537 12 extraW0 = true
```

### [`extra1.lean`](lean/unverified/extra1.lean)

**unverified — fails.**

First error

> Unknown identifier `blockProd`

- `extraC1` · line 8 · unverified · axioms unavailable

```lean
theorem extraC1 : fastSweep 69633 12 extraW1 = true
```

### [`extra2.lean`](lean/unverified/extra2.lean)

**unverified — fails.**

First error

> Unknown identifier `blockProd`

- `extraC2` · line 8 · unverified · axioms unavailable

```lean
theorem extraC2 : fastSweep 73729 12 extraW2 = true
```

### [`extra3.lean`](lean/unverified/extra3.lean)

**unverified — fails.**

First error

> Unknown identifier `blockProd`

- `extraC3` · line 8 · unverified · axioms unavailable

```lean
theorem extraC3 : fastSweep 77825 12 extraW3 = true
```

### [`extraBody.lean`](lean/unverified/extraBody.lean)

**unverified — fails.**

First error

> unknown namespace `Finset`

- `approx_weight` · line 5 · unverified · axioms unavailable

```lean
theorem approx_weight {u v t m r : ℝ} {y s : ℕ} (hd : 0 < D) (hu : 0 ≤ u)
    (hU : exp u ≤ (2:ℝ)^D) (hV : exp v ≤ (2:ℝ)^D) (ht : 0 ≤ t) (ht' : t ≤ exp v)
    (hT : ((2:ℝ)^D)^16 * (exp v - t) ≤ ((2:ℝ)^D)^2)
    (hm : 0 ≤ m) (hm' : m ≤ ((2:ℝ)^D)^2) (hr : exp r ≤ (2:ℝ)^D) (hg : Good D y s (r+(u+v))) :
    ((2:ℝ)^D)^5 * |m*(y:ℝ)^s - m*(exp r*(trunc u (16*D)*t))| ≤ 1
```

- `weighted_vanish` · line 46 · unverified · axioms unavailable

```lean
theorem weighted_vanish {Z : ℕ} (θ μ γ : Fin S → ℝ)
    (hG : ∀ s, exp (γ s) ≤ (2:ℝ)^D) (ht : ∀ s, 0 ≤ θ s) (hu : ∀ s, 0 ≤ μ s)
    (hU : ∀ s, exp (θ s*X) ≤ (2:ℝ)^D) (hV : ∀ s, exp (μ s*Z) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hT : X^T ≤ 2^D) (hZ : 0 < Z) (hT' : Z^T ≤ 2^D) (hd : 0 < D)
    (hc : S*(T*T) ≤ 2^D) (hm : 12*((T+16*D)*(T+16*D)) < S*(T*T)) :
    ∃ c : Fin S → ZeroGrid.Coef T T, c ≠ 0 ∧ ∀ x z y : ℕ, x ≤ X → z ≤ Z →
      (∀ s, Good D y s.val (γ s+(θ s*x+μ s*z))) →
      ∑ s : Fin S, ZeroGrid.polyVal (c s) x z * (y:ℤ)^s.val = 0
```

- `offset_line` · line 101 · unverified · axioms unavailable

```lean
theorem offset_line [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ) (θ μ γ : ℝ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hr : ∀ i, 0 ≤ (γ + rate θ μ x z i))
    (hb : ∀ i (s : Fin S), exp (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z i))) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z j))))
    {s : Finset Point} (hs : s ⊆ univ.image (point x z)) (ha : Aligned s)
    (hbig : S*T < s.card) : False
```

- `offset_contra` · line 128 · unverified · axioms unavailable

```lean
theorem offset_contra [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ)
    (a b : Fin S → ℕ) (θ μ γ : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ θ) (hu : 0 ≤ μ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (ha : ∀ i j, z i + a j ≤ N)
    (hy : Function.Injective y) (hp : ∀ i, 0 < y i) (hb : ∀ i, 0 < b i)
    (hbi : Function.Injective b)
    (hG : ∀ s : Fin S, exp (s.val*(γ+γ)) ≤ (2:ℝ)^D)
    (hU : ∀ s : Fin S, exp (s.val*θ*M) ≤ (2:ℝ)^D)
    (hV : ∀ s : Fin S, exp (s.val*μ*N) ≤ (2:ℝ)^D)
    (hB : ∀ i (s : Fin S), exp (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z i))) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z j))))
    (hg' : ∀ i j (s : Fin S), Good D (b j*y i) s.val
      (s.val*(γ+γ)+(s.val*θ*x i + s.val*μ*↑(z i+a j))))
    (hfew : ((univ.image (point x z)).offDiag.image delta).card ≤ 8*(univ.image (point x z)).card)
    (hbig : 128*(4*(S*T))^2 ≤ (univ.image (point x z)).card) : False
```

- `near_power_relative` · line 161 · unverified · axioms unavailable

```lean
theorem near_power_relative {v N p q L : ℕ} (hl : 2 ≤ L) (hnL : N ≤ 2^L)
    (hp : 2 ≤ p) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    (h : p^v ≤ 2^N) (hm : N ≤ L*v) (hb : 2^(2^44*L^3)*(2^N-p^v) ≤ 2^N) :
    v < 2^40*L^2
```

- `pow_relative` · line 223 · unverified · axioms unavailable

```lean
theorem pow_relative (h : A ≤ B) (hg : U*(B-A) ≤ B) (r : ℕ) :
    U*(B^r-A^r) ≤ r*B^r
```

- `lift_ratio` · line 237 · unverified · axioms unavailable

```lean
theorem lift_ratio (hB : 0 < B) (h : A ≤ B) (hg : 2^(32*D)*(B-A) ≤ B)
    (hr : r ≤ 2^(16*D)) (he : P*B^r = R*A^r) :
    P ≤ R ∧ 2^(16*D)*(R-P) ≤ R
```

- `collide_id` · line 253 · unverified · axioms unavailable

```lean
theorem collide_id (hp : 0 < p) (hi : i ≤ N*r+i') (hj : j' ≤ v*r+j)
    (he : 2^i*p^j*d^r = 2^i'*p^j'*e^r) :
    p^(v*r+j-j')*(2^N*d)^r = 2^(N*r+i'-i)*(p^v*e)^r
```

- `Near.lower` · line 283 · unverified · axioms unavailable

```lean
theorem Near.lower (h : Near p d e v N L) : 2*side L ≤ v ∧ 2*(2^40*(4*L)^2) ≤ v
```

- `Near.precise` · line 293 · unverified · axioms unavailable

```lean
theorem Near.precise (h : Near p d e v N L) :
    L ≤ 16*prec L ∧ 2^44*(4*L)^3 ≤ 16*prec L
```

- `collide_absurd` · line 302 · unverified · axioms unavailable

```lean
theorem collide_absurd (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    (hr : 0 < r) (hr' : r ≤ side L)
    (hi : i ≤ side L) (hi' : i' ≤ side L) (hj' : j' ≤ side L)
    (he : 2^i*p^j*d^r = 2^i'*p^j'*e^r) : False
```

- `mult_pos` · line 341 · unverified · axioms unavailable

```lean
theorem mult_pos (hd : 0 < d) (he : 0 < e) (K k : ℕ) : 0 < mult d e K k
```

- `mult_strict` · line 344 · unverified · axioms unavailable

```lean
theorem mult_strict (he : 0 < e) (hd : e < d) {i j K : ℕ} (hij : i < j) (hj : j ≤ K) :
    mult d e K i < mult d e K j
```

- `unequal_last` · line 353 · unverified · axioms unavailable

```lean
theorem unequal_last (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    {k k' : ℕ} (hi : i ≤ side L) (hi' : i' ≤ side L) (hj' : j' ≤ side L)
    (hk : k ≤ side L) (hk' : k' < k)
    (he : ordinate p d e (side L) i j k = ordinate p d e (side L) i' j' k') : False
```

- `y_injective` · line 369 · unverified · axioms unavailable

```lean
theorem y_injective (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2) :
    Function.Injective (y (K := side L) p d e)
```

- `mu_pos` · line 399 · unverified · axioms unavailable

```lean
theorem mu_pos (he : 0 < e) (hd : e < d) : 0 ≤ mu v d e
```

- `off_pos` · line 404 · unverified · axioms unavailable

```lean
theorem off_pos (he : 0 < e) : 0 ≤ off K e
```

- `exp_denom` · line 407 · unverified · axioms unavailable

```lean
theorem exp_denom (he : 0 < e) (hd : 0 < d) (hv : 0 < v) (K x z s : ℕ) :
    exp ((s:ℝ)*(off K e+(slope v 2*x+mu v d e*z)))^v * (e:ℝ)^(z*s) =
      ((e:ℝ)^(K*v)*((2:ℝ)^x * (d:ℝ)^z))^s
```

- `rational_good` · line 421 · unverified · axioms unavailable

```lean
theorem rational_good (hp : 0 < p) (hd : 0 < d) (he : 0 < e) (hv : 0 < v)
    (hlo : p^v*e ≤ 2^N*d) (hhi : 2^(16*D)*(2^N*d-p^v*e) ≤ 2^N*d)
    (hj : j*s ≤ v) (hk : k ≤ K) (i : ℕ) :
    Good D (ordinate p d e K i j k) s
      ((s:ℝ)*(off K e+(slope v 2*↑(i*v+j*N)+mu v d e*↑(k*v+j))))
```

- `height_nonneg` · line 443 · unverified · axioms unavailable

```lean
theorem height_nonneg (he : 0 < e) (hd : e < d) (K x z : ℕ) :
    0 ≤ height v d e K x z
```

- `height_mono` · line 448 · unverified · axioms unavailable

```lean
theorem height_mono {x z X Z : ℕ} (he : 0 < e) (hd : e < d)
    (hx : x ≤ X) (hz : z ≤ Z) :
    height v d e K x z ≤ height v d e K X Z
```

- `height_limit` · line 454 · unverified · axioms unavailable

```lean
theorem height_limit {x z : ℕ} (he : 0 < e) (hd : e < d) (hv : 0 < v) (hc : d ≤ 2^L)
    (h : s*(K*L*v+x+L*z) ≤ v*D) :
    exp (s*height v d e K x z) ≤ (2:ℝ)^D
```

- `ordinate_mul` · line 475 · unverified · axioms unavailable

```lean
theorem ordinate_mul {k' K' i' j' : ℕ} (hk : k ≤ K) (hk' : k' ≤ K') :
    ordinate p d e K i j k * ordinate p d e K' i' j' k' =
      ordinate p d e (K+K') (i+i') (j+j') (k+k')
```

- `Near.pos` · line 484 · unverified · axioms unavailable

```lean
theorem Near.pos (h : Near p d e v N L) : 0 < v ∧ 0 < p ∧ 0 < d
```

- `Near.approx` · line 488 · unverified · axioms unavailable

```lean
theorem Near.approx (h : Near p d e v N L) (hj : j*s ≤ v) (hk : k ≤ K) (i : ℕ) :
    Good (prec L) (ordinate p d e K i j k) s
      ((s:ℝ)*height v d e K (i*v+j*N) (k*v+j))
```

- `good_pair` · line 495 · unverified · axioms unavailable

```lean
theorem good_pair (h : Near p d e v N L) (hJ : 2*K*S ≤ v)
    (a b : Cube K) (s : Fin S) :
    Good (prec L) (y p d e a * y p d e b) s.val ((s.val:ℝ)*
      ((off K e + rate (slope v 2) (mu v d e) (first v N) (z v) a) +
        (off K e + rate (slope v 2) (mu v d e) (first v N) (z v) b)))
```

- `good_shift` · line 509 · unverified · axioms unavailable

```lean
theorem good_shift (h : Near p d e v N L) (hJ : 2*K*S ≤ v) (hs : S ≤ K)
    (a : Cube K) (b s : Fin S) :
    Good (prec L) (mult d e K b.val * y p d e a) s.val
      ((s.val:ℝ)*(off K e+off K e) +
        (s.val*slope v 2*first v N a+s.val*mu v d e*↑(z v a+b.val*v)))
```

- `cube_few` · line 537 · unverified · axioms unavailable

```lean
theorem cube_few :
    ((cubePoints v N K).offDiag.image delta).card ≤ 8*(K*(K*K))
```

- `cube_card` · line 560 · unverified · axioms unavailable

```lean
theorem cube_card (h : K ≤ v) : (cubePoints v N K).card = K*(K*K)
```

- `cube_bounds` · line 577 · unverified · axioms unavailable

```lean
theorem cube_bounds (h : Near p d e v N L) (hs : S ≤ K) (a : Cube K) {j : ℕ} (hj : j ≤ S) :
    first v N a ≤ 2*K*L*v ∧ z v a + j*v ≤ 4*K*v
```

- `height_limits` · line 591 · unverified · axioms unavailable

```lean
theorem height_limits (h : Near p d e v N L)
    (hh : 2*S*(K*L*v+M+L*Z) ≤ v*D) (s : Fin S) :
    exp (s.val*(off K e+off K e)) ≤ (2:ℝ)^D ∧
    exp (s.val*slope v 2*M) ≤ (2:ℝ)^D ∧
    exp (s.val*mu v d e*Z) ≤ (2:ℝ)^D ∧
    ∀ x z : ℕ, x ≤ M → z ≤ Z →
      exp (s.val*(height v d e K x z+height v d e K x z)) ≤ (2:ℝ)^D
```

- `cube_contra` · line 627 · unverified · axioms unavailable

```lean
theorem cube_contra (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬q ∣ 2)
    (hs : S ≤ side L) (hJ : 2*side L*S ≤ v)
    (hsz : Sizes S T (prec L) (2*side L*L*v) (4*side L*v))
    (hh : 2*S*(side L*L*v+2*side L*L*v+L*(4*side L*v)) ≤ v*prec L)
    (hbig : 128*(4*(S*T))^2 ≤ side L*(side L*side L)) : False
```

- `rational_impossible` · line 656 · unverified · axioms unavailable

```lean
theorem rational_impossible (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p)
    (hq2 : ¬q ∣ 2) : False
```

- `height_log` · line 706 · unverified · axioms unavailable

```lean
theorem height_log (hb : 1024 ≤ b) (hm : b^64 ≤ m) : 2^180*(4*b)^20 ≤ m
```

- `shift_size` · line 713 · unverified · axioms unavailable

```lean
theorem shift_size (hb : 1024 ≤ b) (hbm : 2^180*(4*b)^20 ≤ m)
    (hn : m ≤ N+5*b+1) (hnv : N ≤ 4*b*v) :
    2^180*(4*b)^18 ≤ v ∧ side (4*b) ≤ N ∧ 32*prec (4*b)+2*b ≤ N
```

- `quotient_coeff` · line 732 · unverified · axioms unavailable

```lean
theorem quotient_coeff (hb : 0 < b) (hm : m ≤ 2^b) (ht : t ≤ m)
    (hl : 0 < l) (hc : C ≤ m^2) (hv : 0 < v)
    (hu : 2^N*l ≤ C^v*t+m^2) : N ≤ 4*b*v
```

- `near_relation` · line 750 · unverified · axioms unavailable

```lean
theorem near_relation (hb : 1024 ≤ b) (hm : m ≤ 2^b) (hbm : b^64 ≤ m)
    (hN : N ≤ m) (hn : m ≤ N+5*b+1)
    (hc : C ≤ m^2) (hp : 2 ≤ C) (ht : 0 < t) (htl : t < l) (hl : l ≤ m)
    (hv : 0 < v) (hvm : v ≤ m)
    (hlo : C^v*t ≤ 2^N*l) (hhi : 2^N*l ≤ C^v*t+m^2) :
    Near C l t v N (4*b)
```

- `relation_bounds` · line 766 · unverified · axioms unavailable

```lean
theorem relation_bounds {a : ℕ}
    (he : e < d) (hr : r < u) (hh : a ≤ m^2)
    (hx : l*(2^u*C^e) = t*(2^r*C^d)+a) (hc : 0 < C) :
    C^(d-e)*t ≤ 2^(u-r)*l ∧ 2^(u-r)*l ≤ C^(d-e)*t+m^2
```

- `relation_indices` · line 785 · unverified · axioms unavailable

```lean
theorem relation_indices {a : ℕ} (hn : 2^(m-1) ≤ n) (hm : m ≤ 2^b)
    (hk : k = 2^u*C^e) (hc : C^e ≤ m^2)
    (ht : 0 < t) (hl : l ≤ m) (hx : l*k = t*n+a)
    (hru : r < u) (hr : 2^r ≤ m^2) : m ≤ u-r+5*b+1
```

- `twos_bounds` · line 800 · unverified · axioms unavailable

```lean
theorem twos_bounds {a : ℕ} (hn : 2^r ∣ n) (hk : 2^u ∣ k) (hx : l*k = t*n+a)
    (ha : 0 < a) (hh : a ≤ m^2) (hu : m^2 < 2^u) :
    r < u ∧ 2^r ≤ m^2
```

60 more declarations are in [`extraBody.lean`](lean/unverified/extraBody.lean).

### [`extraProof.lean`](lean/extraProof.lean)

**verified.**

- `PrimeCollision.term_dvd_block` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.term_dvd_block {n s d : ℕ} (h : s ≤ n) (h' : n < s + 2 ^ d) : term n ∣ blockProd s d
```

- `PrimeCollision.leaf_certificate` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.leaf_certificate {w n : ℕ} (h : ¬∃ p, Prim n p)
  (hw : ∀ (p : ℕ), Nat.Prime p → p ∣ term n → (∃ k, 0 < k ∧ k < n ∧ p ∣ term k) → p ∣ w) :
  w.gcd (term n) ^ n % term n = 0
```

- `PrimeCollision.sweep_sound` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sweep_sound {n s d w : ℕ} (hlo : s ≤ n) (hhi : n < s + 2 ^ d)
  (hw : ∀ (p k : ℕ), p ∣ term n → 0 < k → k < s → p ∣ term k → p ∣ w) (hs : sweep s d w = true) (h : ¬∃ p, Prim n p) :
  n ∈ {1, 5, 16}
```

- `PrimeCollision.prefix_by_sweep` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.prefix_by_sweep {d : ℕ} (hd : sweep 1 d 1 = true) {n : ℕ} (hn : 0 < n) (hup : n ≤ 2 ^ d)
  (h : ¬∃ p, Prim n p) : n ∈ {1, 5, 16}
```

- `PrimeCollision.fastLeaf_false` · line 107 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.fastLeaf_false {g m n : ℕ} (hgm : g ∣ m) (h : g ^ n % m = 0) : fastLeaf m g n = false
```

- `PrimeCollision.fast_implies_sweep` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.fast_implies_sweep {s d w : ℕ} (h : fastSweep s d w = true) : sweep s d w = true
```

- `PrimeCollision.mergeRem_dvd` · line 139 · verified · axioms `propext`

```lean
PrimeCollision.mergeRem_dvd {p P A B : ℕ} (hp : p ∣ P) (h : p ∣ A ∨ p ∣ B) : p ∣ mergeRem P A B
```

- `PrimeCollision.block_65537_aux` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.block_65537_aux (hc : fastSweep 65537 12 extraW0 = true) {n : ℕ} (hn : 65537 ≤ n) (hu : n ≤ 69632)
  (h : ¬∃ p, Prim n p) : n ∈ {1, 5, 16}
```

- `PrimeCollision.extend_69632` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.extend_69632 (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 65536 → (¬∃ p, Prim x p) → x ∈ {1, 5, 16})
  (hc : fastSweep 65537 12 extraW0 = true) {x : ℕ} (hx : 0 < x) (hu : x ≤ 69632) (h : ¬∃ p, Prim x p) : x ∈ {1, 5, 16}
```

- `PrimeCollision.block_69633_aux` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.block_69633_aux (hc : fastSweep 69633 12 extraW1 = true) {n : ℕ} (hn : 69633 ≤ n) (hu : n ≤ 73728)
  (h : ¬∃ p, Prim n p) : n ∈ {1, 5, 16}
```

- `PrimeCollision.extend_73728` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.extend_73728 (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 69632 → (¬∃ p, Prim x p) → x ∈ {1, 5, 16})
  (hc : fastSweep 69633 12 extraW1 = true) {x : ℕ} (hx : 0 < x) (hu : x ≤ 73728) (h : ¬∃ p, Prim x p) : x ∈ {1, 5, 16}
```

- `PrimeCollision.block_73729_aux` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.block_73729_aux (hc : fastSweep 73729 12 extraW2 = true) {n : ℕ} (hn : 73729 ≤ n) (hu : n ≤ 77824)
  (h : ¬∃ p, Prim n p) : n ∈ {1, 5, 16}
```

- `PrimeCollision.extend_77824` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.extend_77824 (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 73728 → (¬∃ p, Prim x p) → x ∈ {1, 5, 16})
  (hc : fastSweep 73729 12 extraW2 = true) {x : ℕ} (hx : 0 < x) (hu : x ≤ 77824) (h : ¬∃ p, Prim x p) : x ∈ {1, 5, 16}
```

- `PrimeCollision.block_77825_aux` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.block_77825_aux (hc : fastSweep 77825 12 extraW3 = true) {n : ℕ} (hn : 77825 ≤ n) (hu : n ≤ 81920)
  (h : ¬∃ p, Prim n p) : n ∈ {1, 5, 16}
```

- `PrimeCollision.extend_81920` · line 310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.extend_81920 (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 77824 → (¬∃ p, Prim x p) → x ∈ {1, 5, 16})
  (hc : fastSweep 77825 12 extraW3 = true) {x : ℕ} (hx : 0 < x) (hu : x ≤ 81920) (h : ¬∃ p, Prim x p) : x ∈ {1, 5, 16}
```

### [`extraRun0.lean`](lean/extraRun0.lean)

**verified.**

- `PrimeCollision.term_dvd_block` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.term_dvd_block {n s d : ℕ} (h : s ≤ n) (h' : n < s + 2 ^ d) : term n ∣ blockProd s d
```

- `PrimeCollision.leaf_certificate` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.leaf_certificate {w n : ℕ} (h : ¬∃ p, Prim n p)
  (hw : ∀ (p : ℕ), Nat.Prime p → p ∣ term n → (∃ k, 0 < k ∧ k < n ∧ p ∣ term k) → p ∣ w) :
  w.gcd (term n) ^ n % term n = 0
```

- `PrimeCollision.sweep_sound` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sweep_sound {n s d w : ℕ} (hlo : s ≤ n) (hhi : n < s + 2 ^ d)
  (hw : ∀ (p k : ℕ), p ∣ term n → 0 < k → k < s → p ∣ term k → p ∣ w) (hs : sweep s d w = true) (h : ¬∃ p, Prim n p) :
  n ∈ {1, 5, 16}
```

- `PrimeCollision.prefix_by_sweep` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.prefix_by_sweep {d : ℕ} (hd : sweep 1 d 1 = true) {n : ℕ} (hn : 0 < n) (hup : n ≤ 2 ^ d)
  (h : ¬∃ p, Prim n p) : n ∈ {1, 5, 16}
```

- `PrimeCollision.fastLeaf_false` · line 107 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.fastLeaf_false {g m n : ℕ} (hgm : g ∣ m) (h : g ^ n % m = 0) : fastLeaf m g n = false
```

- `PrimeCollision.fast_implies_sweep` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.fast_implies_sweep {s d w : ℕ} (h : fastSweep s d w = true) : sweep s d w = true
```

- `PrimeCollision.extraC0` · line 145 · verified · axioms `propext`

```lean
PrimeCollision.extraC0 : fastSweep 65537 12 extraW0 = true
```

### [`extraRun1.lean`](lean/extraRun1.lean)

**verified.**

- `PrimeCollision.term_dvd_block` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.term_dvd_block {n s d : ℕ} (h : s ≤ n) (h' : n < s + 2 ^ d) : term n ∣ blockProd s d
```

- `PrimeCollision.leaf_certificate` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.leaf_certificate {w n : ℕ} (h : ¬∃ p, Prim n p)
  (hw : ∀ (p : ℕ), Nat.Prime p → p ∣ term n → (∃ k, 0 < k ∧ k < n ∧ p ∣ term k) → p ∣ w) :
  w.gcd (term n) ^ n % term n = 0
```

- `PrimeCollision.sweep_sound` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sweep_sound {n s d w : ℕ} (hlo : s ≤ n) (hhi : n < s + 2 ^ d)
  (hw : ∀ (p k : ℕ), p ∣ term n → 0 < k → k < s → p ∣ term k → p ∣ w) (hs : sweep s d w = true) (h : ¬∃ p, Prim n p) :
  n ∈ {1, 5, 16}
```

- `PrimeCollision.prefix_by_sweep` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.prefix_by_sweep {d : ℕ} (hd : sweep 1 d 1 = true) {n : ℕ} (hn : 0 < n) (hup : n ≤ 2 ^ d)
  (h : ¬∃ p, Prim n p) : n ∈ {1, 5, 16}
```

- `PrimeCollision.fastLeaf_false` · line 107 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.fastLeaf_false {g m n : ℕ} (hgm : g ∣ m) (h : g ^ n % m = 0) : fastLeaf m g n = false
```

- `PrimeCollision.fast_implies_sweep` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.fast_implies_sweep {s d w : ℕ} (h : fastSweep s d w = true) : sweep s d w = true
```

- `PrimeCollision.extraC1` · line 145 · verified · axioms `propext`

```lean
PrimeCollision.extraC1 : fastSweep 69633 12 extraW1 = true
```

### [`extraRun2.lean`](lean/extraRun2.lean)

**verified.**

- `PrimeCollision.term_dvd_block` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.term_dvd_block {n s d : ℕ} (h : s ≤ n) (h' : n < s + 2 ^ d) : term n ∣ blockProd s d
```

- `PrimeCollision.leaf_certificate` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.leaf_certificate {w n : ℕ} (h : ¬∃ p, Prim n p)
  (hw : ∀ (p : ℕ), Nat.Prime p → p ∣ term n → (∃ k, 0 < k ∧ k < n ∧ p ∣ term k) → p ∣ w) :
  w.gcd (term n) ^ n % term n = 0
```

- `PrimeCollision.sweep_sound` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sweep_sound {n s d w : ℕ} (hlo : s ≤ n) (hhi : n < s + 2 ^ d)
  (hw : ∀ (p k : ℕ), p ∣ term n → 0 < k → k < s → p ∣ term k → p ∣ w) (hs : sweep s d w = true) (h : ¬∃ p, Prim n p) :
  n ∈ {1, 5, 16}
```

- `PrimeCollision.prefix_by_sweep` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.prefix_by_sweep {d : ℕ} (hd : sweep 1 d 1 = true) {n : ℕ} (hn : 0 < n) (hup : n ≤ 2 ^ d)
  (h : ¬∃ p, Prim n p) : n ∈ {1, 5, 16}
```

- `PrimeCollision.fastLeaf_false` · line 107 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.fastLeaf_false {g m n : ℕ} (hgm : g ∣ m) (h : g ^ n % m = 0) : fastLeaf m g n = false
```

- `PrimeCollision.fast_implies_sweep` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.fast_implies_sweep {s d w : ℕ} (h : fastSweep s d w = true) : sweep s d w = true
```

- `PrimeCollision.extraC2` · line 145 · verified · axioms `propext`

```lean
PrimeCollision.extraC2 : fastSweep 73729 12 extraW2 = true
```

### [`extraRun3.lean`](lean/extraRun3.lean)

**verified.**

- `PrimeCollision.term_dvd_block` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.term_dvd_block {n s d : ℕ} (h : s ≤ n) (h' : n < s + 2 ^ d) : term n ∣ blockProd s d
```

- `PrimeCollision.leaf_certificate` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.leaf_certificate {w n : ℕ} (h : ¬∃ p, Prim n p)
  (hw : ∀ (p : ℕ), Nat.Prime p → p ∣ term n → (∃ k, 0 < k ∧ k < n ∧ p ∣ term k) → p ∣ w) :
  w.gcd (term n) ^ n % term n = 0
```

- `PrimeCollision.sweep_sound` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sweep_sound {n s d w : ℕ} (hlo : s ≤ n) (hhi : n < s + 2 ^ d)
  (hw : ∀ (p k : ℕ), p ∣ term n → 0 < k → k < s → p ∣ term k → p ∣ w) (hs : sweep s d w = true) (h : ¬∃ p, Prim n p) :
  n ∈ {1, 5, 16}
```

- `PrimeCollision.prefix_by_sweep` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.prefix_by_sweep {d : ℕ} (hd : sweep 1 d 1 = true) {n : ℕ} (hn : 0 < n) (hup : n ≤ 2 ^ d)
  (h : ¬∃ p, Prim n p) : n ∈ {1, 5, 16}
```

- `PrimeCollision.fastLeaf_false` · line 107 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.fastLeaf_false {g m n : ℕ} (hgm : g ∣ m) (h : g ^ n % m = 0) : fastLeaf m g n = false
```

- `PrimeCollision.fast_implies_sweep` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.fast_implies_sweep {s d w : ℕ} (h : fastSweep s d w = true) : sweep s d w = true
```

- `PrimeCollision.extraC3` · line 145 · verified · axioms `propext`

```lean
PrimeCollision.extraC3 : fastSweep 77825 12 extraW3 = true
```

### [`far.lean`](lean/unverified/far.lean)

**unverified — fails.**

First error

> Unknown identifier `Ico`

- `fiber_estimate` · line 7 · unverified · axioms unavailable

```lean
theorem fiber_estimate {S : Finset ℕ} {a H : ℕ} (ha : 0 < a)
    (hd : ∀ x ∈ S, ∀ y ∈ S, a*y ≤ a*x+H) :
    S.card ≤ H/a+1
```

- `one_near_card` · line 23 · unverified · axioms unavailable

```lean
theorem one_near_card {a H : ℕ} (n : ℕ) (ha : 0 < a) (hah : a ≤ H) :
    (nearOne n a H).card ≤ 4*H
```

- `near_card` · line 74 · unverified · axioms unavailable

```lean
theorem near_card {R H : ℕ} (n : ℕ) (hr : R ≤ H) :
    (nearSet n R H).card ≤ 4*R*H
```

- `no_power_two_ratio` · line 83 · unverified · axioms unavailable

```lean
theorem no_power_two_ratio {n k p D T : ℕ} (hr : Related n k)
    (hp : 2^D*n^T < p) (hN : n ≤ T*k)
    (hpk : p ∣ 2^k-k) (hpn : p ∣ 2^n-n)
    (hpow : ∃ j : ℕ, n = 2^j) : False
```

- `near_short` · line 118 · unverified · axioms unavailable

```lean
theorem near_short {n k H R : ℕ} (h : k ∈ nearSet n R H) (hkd : H ≤ k) :
    ∃ a b e : ℕ, 0 < a ∧ a ≤ R ∧ 0 < b ∧ b ≤ R ∧ e < H ∧
      (a*k = b*n+e ∨ b*n = a*k+e)
```

- `near_structure` · line 142 · unverified · axioms unavailable

```lean
theorem near_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n)
    (hpk : p ∣ 2^k - k) (hpn : p ∣ 2^n - n)
    (hnear : k ∈ nearSet n T D) (hD : 3 ≤ D)
    (hlarge : 2^D*n^T < p) :
    (¬ ∃ j : ℕ, n = 2^j) ∧ Related n k
```

- `all_rel_product` · line 192 · unverified · axioms unavailable

```lean
theorem all_rel_product (hc : okRelations = true) {n : ℕ} (hn : 0 < n) :
    ∏ k ∈ relSet n, overlap n k ≤ 2^(n/2)
```

- `prime_sources` · line 205 · unverified · axioms unavailable

```lean
theorem prime_sources {n A D T H R : ℕ}
    (hn : 0 < n) (hN : n ≤ T*D) (hD : 3 ≤ D) (hH : 3 ≤ H)
    (h : ¬∃ p, Prim n p) :
    rad (2^n-n) ∣ primorial A * (∏ k ∈ relSet n, overlap n k) *
      (∏ k ∈ nearSmall n H R, overlap n k) *
      ∏ k ∈ suppliers n A (2^D*n^T) \ nearSet n R H, overlap n k
```

- `overlap_prod` · line 249 · unverified · axioms unavailable

```lean
theorem overlap_prod {n L D T Z : ℕ} {S : Finset ℕ}
    (hL : n ≤ 2^L) (hz : S.card ≤ Z) (hs : ∀ k ∈ S, overlap n k ≤ 2^D*n^T) :
    ∏ k ∈ S, overlap n k ≤ 2^((D+L*T)*Z)
```

- `split_sources_bound` · line 261 · unverified · axioms unavailable

```lean
theorem split_sources_bound (hc : okRelations = true) {n L D T H R : ℕ} (A : ℕ)
    (hn : 0 < n) (hL : n ≤ 2^L) (hN : n ≤ T*D) (hD : 3 ≤ D) (hH : 3 ≤ H)
    (hR : R ≤ H) (h : ¬∃ p, Prim n p) :
    rad (2^n-n) ≤ 2^(2*A+n/2+(H+L*R)*(4*R*H)+
      (D+L*T)*(suppliers n A (2^D*n^T) \ nearSet n R H).card)
```

- `many_far` · line 283 · unverified · axioms unavailable

```lean
theorem many_far (hc : okRelations = true) {n L D T H R : ℕ}
    (hn : 0 < n) (hL : n ≤ 2^L) (hN : n ≤ T*D) (hD : 3 ≤ D) (hH : 3 ≤ H)
    (hR : R ≤ H) (hsize : 64*R*H*(H+L*R) ≤ n)
    (hr : 2^(7*n) ≤ rad (2^n-n)^8) (h : ¬∃ p, Prim n p) :
    n ≤ 4*(D+L*T)*(suppliers n (n/32) (2^D*n^T) \ nearSet n R H).card
```

- `sq_log_estimate` · line 308 · unverified · axioms unavailable

```lean
theorem sq_log_estimate {d : ℕ} (hd : 16 ≤ d) : 128*(d+1)^2 ≤ 2^d
```

- `param_bounds` · line 315 · unverified · axioms unavailable

```lean
theorem param_bounds {n : ℕ} (hn : 65536 < n) :
    n ≤ 2^bits n ∧ n ≤ orderLimit n * gapLimit n ∧ 3 ≤ gapLimit n ∧ orderLimit n ≤ n ∧
    3 ≤ bandWidth n ∧ denomLimit n ≤ bandWidth n ∧
    64*denomLimit n*bandWidth n*(bandWidth n+bits n*denomLimit n) ≤ n
```

- `tail_obstruction` · line 350 · unverified · axioms unavailable

```lean
theorem tail_obstruction (hc : okRelations = true) {n : ℕ} (hn : 65536 < n)
    (h : ¬∃ p, Prim n p) : TailObstruction n
```

### [`farRun.lean`](lean/farRun.lean)

**verified.**

- `PrimeCollision.short_relation` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.short_relation {k n T D : ℕ} (hk : D ≤ k) (hkn : k < n) (hD : 0 < D) (hN : n ≤ T * D) :
  ∃ a b e, 0 < a ∧ a ≤ T ∧ 0 < b ∧ b ≤ T ∧ e < D ∧ (a * k = b * n + e ∨ b * n = a * k + e)
```

- `PrimeCollision.shift_ne` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shift_ne {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hbig : (L * T) ^ T < y) (hr : a * x = b * y + e) : x ^ a ≠ 2 ^ e * y ^ b
```

- `PrimeCollision.unshifted_ne` · line 85 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.unshifted_ne {k n a b T : ℕ} (hkn : k < n) (ha : a ≤ T) (hb : 0 < b) (hbig : T ^ T < k)
  (hr : a * k = b * n) : k ^ a ≠ n ^ b
```

- `PrimeCollision.shift_mod` · line 108 · verified · axioms `propext`

```lean
PrimeCollision.shift_mod {p x y a b e : ℕ} (hx : x ≡ 2 ^ x [MOD p]) (hy : y ≡ 2 ^ y [MOD p]) (hr : a * x = b * y + e) :
  x ^ a ≡ 2 ^ e * y ^ b [MOD p]
```

- `PrimeCollision.pow_congr` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pow_congr {x p : ℕ} (h : p ∣ 2 ^ x - x) : x ≡ 2 ^ x [MOD p]
```

- `PrimeCollision.shared_bound` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shared_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.primitive_of_large` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_large {n p D T L : ℕ} (hp : Nat.Prime p) (hpn : p ∣ 2 ^ n - n) (hL : 0 < L)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) (hpD : 2 ^ D * n ^ T < p) : Prim n p
```

- `PrimeCollision.many_factors` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.many_factors {n D T L : ℕ} (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D)
  (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ (2 ^ D * n ^ T) ^ (2 ^ n - n).primeFactorsList.length
```

- `PrimeCollision.primitive_of_few` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_few {n D T L r : ℕ} (hn : 0 < n) (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : (L * T) ^ T < D) (hr : (2 ^ n - n).primeFactorsList.length ≤ r) (hsize : (D + L * T) * r + 1 < n) :
  ∃ p, Prim n p
```

- `PrimeCollision.power_ratio_step` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio_step {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) : (m + 1) ^ k < k * m ^ k
```

- `PrimeCollision.power_ratio` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio {k n : ℕ} (hk : 3 ≤ k) (hkn : k < n) : n ^ k < k ^ n
```

- `PrimeCollision.negative_shift_ne` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.negative_shift_ne {k n a b e : ℕ} (hk : 3 ≤ k) (hkn : k < n) (hb : 0 < b) (hr : b * n = a * k + e) :
  n ^ b ≠ 2 ^ e * k ^ a
```

- `PrimeCollision.flat_factor_ne` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.flat_factor_ne {n k a b e q : ℕ} (hk : 0 < k) (hkn : k < n) (hb : 0 < b) (hq : ¬q ∣ 2)
  (hq1 : n.factorization q = 1) (hr : a * k = b * n + e) : k ^ a ≠ 2 ^ e * n ^ b
```

- `PrimeCollision.radical_bound` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.radical_bound {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hr : a * x = b * y + e) (ha0 : 0 < a) (h : x ^ a = 2 ^ e * y ^ b) : ∏ p ∈ y.primeFactors, p ≤ L * T
```

- `PrimeCollision.refined_bound` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.refined_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hgood : L * T < ∏ q ∈ n.primeFactors, q ∨ ∃ q, ¬q ∣ 2 ∧ n.factorization q = 1) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.lift_shared` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.lift_shared {p k n a b e v : ℕ} (hp : Nat.Prime p) (hkp : k < p) (hk : 0 < k) (ha : 0 < a) (hap : a < p)
  (hd : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) (hr : a * k = b * n + e) (he : k ^ a = 2 ^ e * n ^ b) :
  p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.normalize_relation` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.normalize_relation {n k q : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) :
  have t := k.factorization q;
  have l := n.factorization q;
  0 < t ∧ t < l ∧ ∃ h, 0 < h ∧ l * k = t * n + h ∧ k ^ l = 2 ^ h * n ^ t
```

- `PrimeCollision.related_size` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_size {n k q L u : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
  (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u) (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) :
  k.factorization q < u ∧ 2 * u * k ≤ n
```

- `PrimeCollision.ratio_strict` · line 467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ratio_strict {k j : ℕ} (hk : 2 ≤ k) (hkj : k < j) : j * 2 ^ k < k * 2 ^ j
```

- `PrimeCollision.related_unique` · line 478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_unique {n k j q : ℕ} (hr : Related n k) (hs : Related n j) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (ht : k.factorization q = j.factorization q) : k = j
```

- `PrimeCollision.no_power_two` · line 501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_power_two {n k p D T : ℕ} (hr : Related n k) (hp : 2 ^ D * n ^ T < p) (hkn : D ≤ k) (hN : n ≤ T * D)
  (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n) (hpow : ∃ j, n = 2 ^ j) : False
```

- `PrimeCollision.large_prime_structure` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.large_prime_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k)
  (hpn : p ∣ 2 ^ n - n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hp : Nat.Prime p) (hTn : T ≤ n) (hlarge : 2 ^ D * n ^ T < p) :
  (¬∃ j, n = 2 ^ j) ∧ Related n k ∧ ∀ (v : ℕ), p ^ v ∣ 2 ^ n - n → p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.related_sum` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum {n L u : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) :
  2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.cover_estimate` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_estimate {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * B ^ smallCount m B
```

- `PrimeCollision.small_prime_mass` · line 634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass {n L u D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n)
  (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.related_data` · line 663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_data {n k q L : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
  (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) :
  2 * k ≤ n ∧
    L ^ 2 < 2 ^ k.factorization 2 ∧
      ∃ t h,
        0 < t ∧
          t ≤ n.factorization q ∧ h ≤ L ^ 2 ∧ n.factorization q * k = t * n + h ∧ k ^ n.factorization q = 2 ^ h * n ^ t
```

- `PrimeCollision.small_diff_eq` · line 743 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.small_diff_eq {x y b : ℕ} (hx : b ∣ x) (hy : b ∣ y) (h1 : x < y + b) (h2 : y < x + b) : x = y
```

- `PrimeCollision.related_eq` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_eq {n k j q L : ℕ} (hr : Related n k) (hs : Related n j) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) : k = j
```

- `PrimeCollision.related_sum_sharp` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum_sharp {n L : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L)
  (hbig : L ^ 5 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.small_prime_mass_sharp` · line 816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass_sharp {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.small_count_lower` · line 846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_count_lower {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) :
  n ≤ n / 2 + (D + L * T) * smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.checkUp_spec` · line 891 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.checkUp_spec {f : ℕ → Bool} {m i : ℕ} (h : checkUp f m = true) (hi : 0 < i) (hle : i ≤ m) : f i = true
```

- `PrimeCollision.checked_ne` · line 901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.checked_ne (hc : okRelations = true) {l t i j h A k n : ℕ} (hl : l ≤ 15) (ht : 0 < t) (ht5 : t ≤ 5)
  (htl : t < l) (hi : 0 < i) (hi24 : i ≤ 24) (hj : j ≤ 24) (hh : h = l * i - t * j) (hb : 3 ^ t ≤ h)
  (hd : 2 ^ min i j ∣ h) (ha : 1 < A) (had : A ∣ h) (hk : k = 2 ^ i * A) (hk3 : 3 ≤ k) (hkn : k < n)
  (hr : l * k = t * n + h) : k ^ l ≠ 2 ^ h * n ^ t
```

- `PrimeCollision.factor_bound` · line 926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.factor_bound {n q L : ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hb : n ≤ q ^ L) : n.factorization q ≤ L
```

- `PrimeCollision.no_small_relation` · line 931 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_small_relation (hc : okRelations = true) {n k q : ℕ} (hr : Related n k) (hq : Nat.Prime q)
  (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hN : n ≤ 2 ^ 24) : False
```

- `PrimeCollision.log_fifth_estimate` · line 1000 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.log_fifth_estimate {d : ℕ} (hd : 24 ≤ d) : (d + 1) ^ 5 < 2 ^ d
```

- `PrimeCollision.sum_bound` · line 1010 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sum_bound (hc : okRelations = true) {n : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) {s : Finset ℕ}
  (hs : ∀ k ∈ s, Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.uniform_mass` · line 1029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_mass (hc : okRelations = true) {n D T : ℕ} (hn : 0 < n) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hT : T ≤ n) (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.uniform_count` · line 1057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_count (hc : okRelations = true) {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) : n ≤ n / 2 + (D + L * T) * smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.cover_part` · line 1083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_part {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * smallPart m B
```

30 more declarations are in [`farRun.lean`](lean/farRun.lean).

### [`fast.lean`](lean/unverified/fast.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LT ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

No named theorems or lemmas found.

### [`fastProof.lean`](lean/unverified/fastProof.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   Dvd ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `fastLeaf_false` · line 1 · unverified · axioms unavailable

```lean
theorem fastLeaf_false {g m n : ℕ} (hgm : g ∣ m)
    (h : g^n % m = 0) : fastLeaf m g n = false
```

- `fast_implies_sweep` · line 13 · unverified · axioms unavailable

```lean
theorem fast_implies_sweep {s d w : ℕ} (h : fastSweep s d w = true) :
    sweep s d w = true
```

### [`fdiff.lean`](lean/fdiff.lean)

**verified.**

- `PrimeCollision.ZeroGrid.delta_add` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.delta_add (d r : ℕ) (f g : ℕ → ℤ) (x : ℕ) :
  PrimeCollision.ZeroGrid.delta d r (fun y => f y + g y) x =
    PrimeCollision.ZeroGrid.delta d r f x + PrimeCollision.ZeroGrid.delta d r g x
```

- `PrimeCollision.ZeroGrid.delta_mul` · line 20 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.delta_mul (d r : ℕ) (c : ℤ) (f : ℕ → ℤ) (x : ℕ) :
  PrimeCollision.ZeroGrid.delta d r (fun y => c * f y) x = c * PrimeCollision.ZeroGrid.delta d r f x
```

- `PrimeCollision.ZeroGrid.delta_sum` · line 28 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.delta_sum {ι : Type} (d r : ℕ) (s : Finset ι) (f : ι → ℕ → ℤ) (x : ℕ) :
  PrimeCollision.ZeroGrid.delta d r (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, PrimeCollision.ZeroGrid.delta d r (f i) x
```

- `PrimeCollision.ZeroGrid.delta_all` · line 36 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.delta_all {d r : ℕ} {M : ℤ} (hd : 0 < d) (f : ℕ → ℤ)
  (h : ∀ (x : ℕ), M ∣ PrimeCollision.ZeroGrid.delta d r f x) (hi : ∀ x < d * r, M ∣ f x) (x : ℕ) : M ∣ f x
```

- `PrimeCollision.ZeroGrid.basis_step` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.basis_step (a b d x : ℕ) :
  PrimeCollision.ZeroGrid.basisSeq a b (x + d) - PrimeCollision.ZeroGrid.basisSeq a b x =
    (2 ^ (d * b) - 1) * PrimeCollision.ZeroGrid.basisSeq a b x +
      ∑ i ∈ Finset.range a, ↑d ^ (a - i) * ↑(a.choose i) * 2 ^ (d * b) * PrimeCollision.ZeroGrid.basisSeq i b x
```

- `PrimeCollision.ZeroGrid.delta_dvd` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.delta_dvd {p d : ℕ} (hd : ↑p ∣ 2 ^ d - 1) (a b w r : ℕ) (hr : a + w ≤ r) (x : ℕ) :
  ↑p ^ w ∣ PrimeCollision.ZeroGrid.delta d r (PrimeCollision.ZeroGrid.basisSeq a b) x
```

- `PrimeCollision.ZeroGrid.poly_exp` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.poly_exp {T S : ℕ} (c : PrimeCollision.ZeroGrid.Coef T S) (x : ℕ) :
  PrimeCollision.ZeroGrid.polyVal c x (2 ^ x) = ∑ i, c i * PrimeCollision.ZeroGrid.basisSeq (↑i.1) (↑i.2) x
```

- `PrimeCollision.ZeroGrid.poly_all` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.poly_all {T S p w d : ℕ} (hd : ↑p ∣ 2 ^ d - 1) (hd' : 0 < d)
  (c : PrimeCollision.ZeroGrid.Coef T S) (hi : ∀ x < d * (T + w), ↑p ^ w ∣ PrimeCollision.ZeroGrid.polyVal c x (2 ^ x))
  (x : ℕ) : ↑p ^ w ∣ PrimeCollision.ZeroGrid.polyVal c x (2 ^ x)
```

- `PrimeCollision.ZeroGrid.poly_sub` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.poly_sub {T S : ℕ} (a b : PrimeCollision.ZeroGrid.Coef T S) (x y : ℕ) :
  PrimeCollision.ZeroGrid.polyVal (a - b) x y =
    PrimeCollision.ZeroGrid.polyVal a x y - PrimeCollision.ZeroGrid.polyVal b x y
```

- `PrimeCollision.ZeroGrid.poly_exists` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.poly_exists {T S p w d Z : ℕ} (hp : 0 < p) (hd : ↑p ∣ 2 ^ d - 1) (hd' : 0 < d)
  (hcard : (p ^ w) ^ (d * (T + w)) < Z ^ (T * S)) :
  ∃ c,
    c ≠ 0 ∧ (∀ (i : Fin T × Fin S), (c i).natAbs ≤ Z) ∧ ∀ (x : ℕ), ↑p ^ w ∣ PrimeCollision.ZeroGrid.polyVal c x (2 ^ x)
```

- `PrimeCollision.ZeroGrid.poly_bound` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.poly_bound {T S x y Z X Y : ℕ} {c : PrimeCollision.ZeroGrid.Coef T S}
  (hc : ∀ (i : Fin T × Fin S), (c i).natAbs ≤ Z) (hx : x ≤ X) (hy : y ≤ Y) (hx' : 0 < X) (hy' : 0 < Y) :
  (PrimeCollision.ZeroGrid.polyVal c x y).natAbs ≤ T * S * (Z * (X ^ T * Y ^ S))
```

- `PrimeCollision.ZeroGrid.poly_mod` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.poly_mod {T S M x y z : ℕ} (c : PrimeCollision.ZeroGrid.Coef T S) (h : y ≡ z [MOD M]) :
  PrimeCollision.ZeroGrid.polyVal c x y ≡ PrimeCollision.ZeroGrid.polyVal c x z [ZMOD ↑M]
```

### [`finish.lean`](lean/unverified/finish.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LT ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `of_square_mass` · line 2 · unverified · axioms unavailable

```lean
theorem of_square_mass
    (hs : ∀ n : ℕ, 81920 < n → TailObstruction n →
      (∀ q : ℕ, q^2 ∣ 2^n-n → q^16 ≤ 2^(n-8)) ∧
      (distantMass n^4 < 2^n ∨
        (n ∉ allExceptional (bits n) ∧ distantMass n^4 < 2^(3*n)))) :
    ∀ n : ℕ, 0 < n → (¬∃ p, Prim n p) → n ∈ ({1,5,16} : Finset ℕ)
```

### [`finite.lean`](lean/unverified/finite.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a242292`

- `term_dvd_block` · line 18 · unverified · axioms unavailable

```lean
theorem term_dvd_block {n s d : ℕ} (h : s ≤ n) (h' : n < s+2^d) :
    term n ∣ blockProd s d
```

- `leaf_certificate` · line 31 · unverified · axioms unavailable

```lean
theorem leaf_certificate {w n : ℕ} (h : ¬∃ p : ℕ, Prim n p)
    (hw : ∀ p : ℕ, p.Prime → p ∣ term n →
      (∃ k, 0 < k ∧ k < n ∧ p ∣ term k) → p ∣ w) :
    (Nat.gcd w (term n))^n % term n = 0
```

- `sweep_sound` · line 51 · unverified · axioms unavailable

```lean
theorem sweep_sound {n s d w : ℕ}
    (hlo : s ≤ n) (hhi : n < s+2^d)
    (hw : ∀ p k, p ∣ term n → 0 < k → k < s → p ∣ term k → p ∣ w)
    (hs : sweep s d w = true) (h : ¬∃ p : ℕ, Prim n p) :
    n ∈ ({1,5,16} : Finset ℕ)
```

- `prefix_by_sweep` · line 84 · unverified · axioms unavailable

```lean
theorem prefix_by_sweep {d : ℕ} (hd : sweep 1 d 1 = true) {n : ℕ}
    (hn : 0 < n) (hup : n ≤ 2^d) (h : ¬∃ p : ℕ, Prim n p) :
    n ∈ ({1,5,16} : Finset ℕ)
```

### [`fixed.lean`](lean/fixed.lean)

**verified.**

- `PrimeCollision.short_relation` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.short_relation {k n T D : ℕ} (hk : D ≤ k) (hkn : k < n) (hD : 0 < D) (hN : n ≤ T * D) :
  ∃ a b e, 0 < a ∧ a ≤ T ∧ 0 < b ∧ b ≤ T ∧ e < D ∧ (a * k = b * n + e ∨ b * n = a * k + e)
```

- `PrimeCollision.shift_ne` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shift_ne {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hbig : (L * T) ^ T < y) (hr : a * x = b * y + e) : x ^ a ≠ 2 ^ e * y ^ b
```

- `PrimeCollision.unshifted_ne` · line 84 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.unshifted_ne {k n a b T : ℕ} (hkn : k < n) (ha : a ≤ T) (hb : 0 < b) (hbig : T ^ T < k)
  (hr : a * k = b * n) : k ^ a ≠ n ^ b
```

- `PrimeCollision.shift_mod` · line 106 · verified · axioms `propext`

```lean
PrimeCollision.shift_mod {p x y a b e : ℕ} (hx : x ≡ 2 ^ x [MOD p]) (hy : y ≡ 2 ^ y [MOD p]) (hr : a * x = b * y + e) :
  x ^ a ≡ 2 ^ e * y ^ b [MOD p]
```

- `PrimeCollision.pow_congr` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pow_congr {x p : ℕ} (h : p ∣ 2 ^ x - x) : x ≡ 2 ^ x [MOD p]
```

- `PrimeCollision.shared_bound` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shared_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.primitive_of_large` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_large {n p D T L : ℕ} (hp : Nat.Prime p) (hpn : p ∣ 2 ^ n - n) (hL : 0 < L)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) (hpD : 2 ^ D * n ^ T < p) : OMA.S_oeis_a242292.Prim n p
```

- `PrimeCollision.many_factors` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.many_factors {n D T L : ℕ} (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D)
  (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) : 2 ^ n - n ≤ (2 ^ D * n ^ T) ^ (2 ^ n - n).primeFactorsList.length
```

- `PrimeCollision.primitive_of_few` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_few {n D T L r : ℕ} (hn : 0 < n) (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : (L * T) ^ T < D) (hr : (2 ^ n - n).primeFactorsList.length ≤ r) (hsize : (D + L * T) * r + 1 < n) :
  ∃ p, OMA.S_oeis_a242292.Prim n p
```

- `PrimeCollision.power_ratio_step` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio_step {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) : (m + 1) ^ k < k * m ^ k
```

- `PrimeCollision.power_ratio` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio {k n : ℕ} (hk : 3 ≤ k) (hkn : k < n) : n ^ k < k ^ n
```

- `PrimeCollision.negative_shift_ne` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.negative_shift_ne {k n a b e : ℕ} (hk : 3 ≤ k) (hkn : k < n) (hb : 0 < b) (hr : b * n = a * k + e) :
  n ^ b ≠ 2 ^ e * k ^ a
```

- `PrimeCollision.flat_factor_ne` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.flat_factor_ne {n k a b e q : ℕ} (hk : 0 < k) (hkn : k < n) (hb : 0 < b) (hq : ¬q ∣ 2)
  (hq1 : n.factorization q = 1) (hr : a * k = b * n + e) : k ^ a ≠ 2 ^ e * n ^ b
```

- `PrimeCollision.radical_bound` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.radical_bound {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hr : a * x = b * y + e) (ha0 : 0 < a) (h : x ^ a = 2 ^ e * y ^ b) : ∏ p ∈ y.primeFactors, p ≤ L * T
```

- `PrimeCollision.refined_bound` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.refined_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hgood : L * T < ∏ q ∈ n.primeFactors, q ∨ ∃ q, ¬q ∣ 2 ∧ n.factorization q = 1) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.lift_shared` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.lift_shared {p k n a b e v : ℕ} (hp : Nat.Prime p) (hkp : k < p) (hk : 0 < k) (ha : 0 < a) (hap : a < p)
  (hd : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) (hr : a * k = b * n + e) (he : k ^ a = 2 ^ e * n ^ b) :
  p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.normalize_relation` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.normalize_relation {n k q : ℕ} (hr : PrimeCollision.Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) :
  have t := k.factorization q;
  have l := n.factorization q;
  0 < t ∧ t < l ∧ ∃ h, 0 < h ∧ l * k = t * n + h ∧ k ^ l = 2 ^ h * n ^ t
```

- `PrimeCollision.related_size` · line 395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_size {n k q L u : ℕ} (hr : PrimeCollision.Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u) (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) :
  k.factorization q < u ∧ 2 * u * k ≤ n
```

- `PrimeCollision.ratio_strict` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ratio_strict {k j : ℕ} (hk : 2 ≤ k) (hkj : k < j) : j * 2 ^ k < k * 2 ^ j
```

- `PrimeCollision.related_unique` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_unique {n k j q : ℕ} (hr : PrimeCollision.Related n k) (hs : PrimeCollision.Related n j)
  (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (ht : k.factorization q = j.factorization q) : k = j
```

- `PrimeCollision.no_power_two` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_power_two {n k p D T : ℕ} (hr : PrimeCollision.Related n k) (hp : 2 ^ D * n ^ T < p) (hkn : D ≤ k)
  (hN : n ≤ T * D) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n) (hpow : ∃ j, n = 2 ^ j) : False
```

- `PrimeCollision.large_prime_structure` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.large_prime_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k)
  (hpn : p ∣ 2 ^ n - n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hp : Nat.Prime p) (hTn : T ≤ n) (hlarge : 2 ^ D * n ^ T < p) :
  (¬∃ j, n = 2 ^ j) ∧ PrimeCollision.Related n k ∧ ∀ (v : ℕ), p ^ v ∣ 2 ^ n - n → p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.related_sum` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum {n L u : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) {s : Finset ℕ}
  (hs : ∀ k ∈ s, PrimeCollision.Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.cover_estimate` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_estimate {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * B ^ PrimeCollision.smallCount m B
```

- `PrimeCollision.small_prime_mass` · line 617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass {n L u D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n)
  (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.related_data` · line 645 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_data {n k q L : ℕ} (hr : PrimeCollision.Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) :
  2 * k ≤ n ∧
    L ^ 2 < 2 ^ k.factorization 2 ∧
      ∃ t h,
        0 < t ∧
          t ≤ n.factorization q ∧ h ≤ L ^ 2 ∧ n.factorization q * k = t * n + h ∧ k ^ n.factorization q = 2 ^ h * n ^ t
```

- `PrimeCollision.small_diff_eq` · line 724 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.small_diff_eq {x y b : ℕ} (hx : b ∣ x) (hy : b ∣ y) (h1 : x < y + b) (h2 : y < x + b) : x = y
```

- `PrimeCollision.related_eq` · line 730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_eq {n k j q L : ℕ} (hr : PrimeCollision.Related n k) (hs : PrimeCollision.Related n j)
  (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) : k = j
```

- `PrimeCollision.related_sum_sharp` · line 776 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum_sharp {n L : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L)
  (hbig : L ^ 5 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, PrimeCollision.Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.small_prime_mass_sharp` · line 795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass_sharp {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.small_count_lower` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_count_lower {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  n ≤ n / 2 + (D + L * T) * PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.checkUp_spec` · line 868 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.checkUp_spec {f : ℕ → Bool} {m i : ℕ} (h : PrimeCollision.checkUp f m = true) (hi : 0 < i)
  (hle : i ≤ m) : f i = true
```

- `PrimeCollision.checked_ne` · line 878 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.checked_ne (hc : PrimeCollision.okRelations = true) {l t i j h A k n : ℕ} (hl : l ≤ 15) (ht : 0 < t)
  (ht5 : t ≤ 5) (htl : t < l) (hi : 0 < i) (hi24 : i ≤ 24) (hj : j ≤ 24) (hh : h = l * i - t * j) (hb : 3 ^ t ≤ h)
  (hd : 2 ^ min i j ∣ h) (ha : 1 < A) (had : A ∣ h) (hk : k = 2 ^ i * A) (hk3 : 3 ≤ k) (hkn : k < n)
  (hr : l * k = t * n + h) : k ^ l ≠ 2 ^ h * n ^ t
```

- `PrimeCollision.factor_bound` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.factor_bound {n q L : ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hb : n ≤ q ^ L) : n.factorization q ≤ L
```

- `PrimeCollision.no_small_relation` · line 908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_small_relation (hc : PrimeCollision.okRelations = true) {n k q : ℕ} (hr : PrimeCollision.Related n k)
  (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hN : n ≤ 2 ^ 24) : False
```

- `PrimeCollision.log_fifth_estimate` · line 976 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.log_fifth_estimate {d : ℕ} (hd : 24 ≤ d) : (d + 1) ^ 5 < 2 ^ d
```

- `PrimeCollision.sum_bound` · line 986 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sum_bound (hc : PrimeCollision.okRelations = true) {n : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j)
  {s : Finset ℕ} (hs : ∀ k ∈ s, PrimeCollision.Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.uniform_mass` · line 1004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_mass (hc : PrimeCollision.okRelations = true) {n D T : ℕ} (hn : 0 < n) (hN : n ≤ T * D)
  (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.uniform_count` · line 1030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_count (hc : PrimeCollision.okRelations = true) {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  n ≤ n / 2 + (D + L * T) * PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.cover_part` · line 1055 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_part {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * PrimeCollision.smallPart m B
```

13 more declarations are in [`fixed.lean`](lean/fixed.lean).

### [`flex.lean`](lean/flex.lean)

**verified (not standalone, imports `fraction.lean`).**

- `PrimeCollision.PairGrid.Window.toLarge` · line 6 · verified · axioms `propext`

```lean
PrimeCollision.PairGrid.Window.toLarge {n L A : ℕ} (self : Window n L A) : Large n L
```

- `PrimeCollision.PairGrid.Window.log` · line 7 · verified · axioms `propext`

```lean
PrimeCollision.PairGrid.Window.log {n L A : ℕ} (self : Window n L A) : 2 ^ L ≤ n ^ 2
```

- `PrimeCollision.PairGrid.Window.low` · line 8 · verified · axioms `propext`

```lean
PrimeCollision.PairGrid.Window.low {n L A : ℕ} (self : Window n L A) : L ≤ A
```

- `PrimeCollision.PairGrid.Window.highCut` · line 9 · verified · axioms `propext`

```lean
PrimeCollision.PairGrid.Window.highCut {n L A : ℕ} (self : Window n L A) : A ≤ n
```

- `PrimeCollision.PairGrid.Window.cube` · line 10 · verified · axioms `propext`

```lean
PrimeCollision.PairGrid.Window.cube {n L A : ℕ} (self : Window n L A) : n * L ^ 32 ≤ A ^ 4
```

- `PrimeCollision.PairGrid.Window.mass` · line 11 · verified · axioms `propext`

```lean
PrimeCollision.PairGrid.Window.mass {n L A : ℕ} (self : Window n L A) : 2 ^ 51 * L ^ 26 * A ^ 2 ≤ n
```

- `PrimeCollision.PairGrid.Window.small_cube` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Window.small_cube {n L A q : ℕ} (h : Window n L A) (hq : q ^ 32 < 2 ^ L) : q ^ 3 * L ^ 4 ≤ A
```

- `PrimeCollision.PairGrid.Window.power_cap` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Window.power_cap {n L A p : ℕ} (h : Window n L A) (hp : Nat.Prime p) (hpa : p ≤ A) :
  p ^ (2 ^ n - n).factorization p ≤ 2 ^ (2 ^ 49 * A)
```

- `PrimeCollision.PairGrid.Window.product_cap` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Window.product_cap {n L A X : ℕ} (h : Window n L A) (hd : X ∣ 2 ^ n - n) {s : Finset ℕ}
  (hs : s ⊆ X.primeFactors) (hc : ∀ q ∈ s, q ≤ A) : ∏ q ∈ s, q ^ X.factorization q ≤ 2 ^ (2 ^ 49 * A ^ 2)
```

- `PrimeCollision.PairGrid.Window.another` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Window.another {n L A X M p : ℕ} (h : Window n L A) (hh : Portion n L M X)
  (hbad : ¬∃ p, Prim n p) (hp : Nat.Prime p) : ∃ q ∈ highPrimes X A, q ≠ p
```

- `PrimeCollision.PairGrid.Window.two` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Window.two {n L A X M : ℕ} (h : Window n L A) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
  (hs : #(highPrimes X A) ≤ 2) : ∃ p q, p ≠ q ∧ highPrimes X A = {p, q}
```

- `PrimeCollision.PairGrid.high_split` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.high_split {A q X p : ℕ} (hx : 0 < X) (hpq : p ≠ q) (hs : highPrimes X A = {p, q}) :
  X = p ^ X.factorization p * q ^ X.factorization q * smallPart X A
```

- `PrimeCollision.PairGrid.Window.each` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Window.each {n L A q X M p : ℕ} (h : Window n L A) (hh : Portion n L M X)
  (hbad : ¬∃ p, Prim n p) (hp : Nat.Prime p) (hq : Nat.Prime q) (h1 : q ∣ X)
  (he : X = p ^ X.factorization p * q ^ X.factorization q * smallPart X A) :
  q ≤ 2 ^ (5120 * L ^ 27) ∧ n < 2 ^ 16 * L ^ 53 * X.factorization q
```

### [`fraction.lean`](lean/fraction.lean)

**verified (not standalone, imports `steep.lean`).**

- `PrimeCollision.PairGrid.Portion.fraction_cap` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.fraction_cap {n L p M X v B : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hh : PrimeCollision.PairGrid.Portion n L M X) (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) (hp : Nat.Prime p)
  (hv : 0 < v) (hx : p ^ v ∣ X) (hb : 0 < B) (hn : 8 * B < n) (he : ∀ (a : ℕ), p ^ v ≤ 2 ^ a → n ≤ B * a) :
  p ≤ 2 ^ (640 * B * L)
```

- `PrimeCollision.PairGrid.Portion.secondary_cap` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.Portion.secondary_cap {n L p M X v : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hh : PrimeCollision.PairGrid.Portion n L M X) (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) (hp : Nat.Prime p)
  (hv : 0 < v) (hx : p ^ v ∣ X) (he : n < 4 * L ^ 26 * (Nat.log 2 (p ^ v) + 1)) : p ≤ 2 ^ (5120 * L ^ 27)
```

### [`gap.lean`](lean/unverified/gap.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a242292`

- `pair_count` · line 6 · unverified · axioms unavailable

```lean
theorem pair_count {S : Finset ℕ} {g : ℕ → ℕ} {R : ℕ}
    (hb : ∀ x ∈ S, ∀ y ∈ S, x < y → g (y-x) < R)
    (hi : ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x < y → u < v →
      g (y-x) = g (v-u) → x = u ∧ y = v) :
    S.card*S.card ≤ S.card + R*2
```

- `pair_mod` · line 34 · unverified · axioms unavailable

```lean
theorem pair_mod {x y u v M : ℕ} (hx : M ∣ 2^x-x) (hy : M ∣ 2^y-y)
    (hu : M ∣ 2^u-u) (hv : M ∣ 2^v-v) (hxy : x < y) (huv : u < v)
    (hle : y-x ≤ v-u) :
    2^(v-u-(y-x)) * (y*u) ≡ x*v [MOD M]
```

- `equal_gap` · line 51 · unverified · axioms unavailable

```lean
theorem equal_gap {x y u v M R : ℕ} (hx : M ∣ 2^x-x) (hy : M ∣ 2^y-y)
    (hu : M ∣ 2^u-u) (hv : M ∣ 2^v-v) (hxy : x < y) (huv : u < v)
    (he : y-x = v-u) (hd : y-x < R) (hx1 : x-u < R) (hu1 : u-x < R)
    (hM : R*R ≤ M) : x = u ∧ y = v
```

- `block_low` · line 73 · unverified · axioms unavailable

```lean
theorem block_low {S : Finset ℕ} {j M c : ℕ} (hM : 2^(4*j) ≤ M)
    (hd : ∀ x ∈ S, M ∣ 2^x-x) (hc : ∀ x ∈ S, x / 4^j = c) :
    S.card ≤ 2 * 2^j
```

- `low_hits` · line 97 · unverified · axioms unavailable

```lean
theorem low_hits {S : Finset ℕ} {j m M : ℕ} (hjm : j ≤ m)
    (hM : 2^(4*j) ≤ M) (hx : ∀ x ∈ S, x < 4^m)
    (hd : ∀ x ∈ S, M ∣ 2^x-x) :
    S.card ≤ 2 * 2^j * 4^(m-j)
```

- `large_gap` · line 111 · unverified · axioms unavailable

```lean
theorem large_gap {x y u v M m b : ℕ} (hx : M ∣ 2^x-x) (hy : M ∣ 2^y-y)
    (hu : M ∣ 2^u-u) (hv : M ∣ 2^v-v) (hxy : x < y) (huv : u < v)
    (hyb : y < 4^m) (hvb : v < 4^m) (hsep : Odd x ∧ Odd v ∨ v < 2*u)
    (hM : 2^(max (8*m) b) ≤ M)
    (hle : y-x ≤ v-u) (hclose : 2*(v-u-(y-x)) < b) :
    x = u ∧ y = v
```

- `high_hits` · line 147 · unverified · axioms unavailable

```lean
theorem high_hits {S : Finset ℕ} {j m M : ℕ} (hjm : j ≤ m)
    (hM : 2^(max (8*m) (4^j)) ≤ M) (hx : ∀ x ∈ S, x < 4^m)
    (ho : Separated S) (hd : ∀ x ∈ S, M ∣ 2^x-x) :
    S.card ≤ 4 * 2^(m-j)
```

- `wt_bound` · line 181 · unverified · axioms unavailable

```lean
theorem wt_bound (p x : ℕ) : wt p x ≤ x
```

- `common_power` · line 187 · unverified · axioms unavailable

```lean
theorem common_power {S : Finset ℕ} {p b : ℕ} (hp : p.Prime)
    (hb : ∀ x ∈ S, b ≤ wt p x) :
    ∃ M : ℕ, 2^b ≤ M ∧ ∀ x ∈ S, M ∣ 2^x-x
```

- `weight_levels` · line 199 · unverified · axioms unavailable

```lean
theorem weight_levels {w m : ℕ} (hw : w < 4^m) :
    w ≤ (∑ j ∈ range m, if 16*j ≤ w then 16 else 0) +
      ∑ j ∈ range m, if max (8*m) (4^j) ≤ w then 4^(j+1) else 0
```

- `low_sum_bound` · line 228 · unverified · axioms unavailable

```lean
theorem low_sum_bound {S : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) :
    (∑ x ∈ S, ∑ j ∈ range m, if 16*j ≤ wt p x then 16 else 0) ≤ 64 * 4^m
```

- `high_sum_bound` · line 266 · unverified · axioms unavailable

```lean
theorem high_sum_bound {S : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) (ho : Separated S) :
    (∑ x ∈ S, ∑ j ∈ range m, if max (8*m) (4^j) ≤ wt p x then 4^(j+1) else 0)
      ≤ 16 * 4^m
```

- `weight_sum` · line 295 · unverified · axioms unavailable

```lean
theorem weight_sum {S : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) (ho : Separated S) :
    (∑ x ∈ S, wt p x) ≤ 80 * 4^m
```

- `prime_contribution` · line 303 · unverified · axioms unavailable

```lean
theorem prime_contribution {S : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) (ho : Separated S) :
    p^(∏ x ∈ S, (2^x-x)).factorization p ≤ 2^(81 * 4^m)
```

- `product_lower` · line 322 · unverified · axioms unavailable

```lean
theorem product_lower {S : Finset ℕ} {b : ℕ} (hb : ∀ x ∈ S, b+1 ≤ x) :
    2^(b*S.card) ≤ ∏ x ∈ S, (2^x-x)
```

- `support_bound` · line 340 · unverified · axioms unavailable

```lean
theorem support_bound {S : Finset ℕ} {m b : ℕ} (hx : ∀ x ∈ S, x < 4^m)
    (ho : Separated S) (hb : ∀ x ∈ S, b+1 ≤ x) :
    b*S.card ≤ 81 * 4^m * (∏ x ∈ S, (2^x-x)).primeFactors.card
```

- `termsProd_pos` · line 360 · unverified · axioms unavailable

```lean
theorem termsProd_pos (s : Finset ℕ) : 0 < termsProd s
```

- `slice_bounds` · line 363 · unverified · axioms unavailable

```lean
theorem slice_bounds {x m : ℕ} (hx : x ∈ slice m) :
    x < 4^(m+1) ∧ Odd x ∧ 2*4^m+1 ≤ x
```

- `slice_support` · line 370 · unverified · axioms unavailable

```lean
theorem slice_support (m : ℕ) :
    4^m ≤ 162 * (termsProd (slice m)).primeFactors.card
```

- `earlier_support` · line 387 · unverified · axioms unavailable

```lean
theorem earlier_support {r : ℕ} (hr : 0 < r) :
    Nat.log 2 r * (termsProd (Icc 1 r)).primeFactors.card ≤ 2 * r^2
```

- `gap_bound` · line 417 · unverified · axioms unavailable

```lean
theorem gap_bound {r m : ℕ} (hr : 0 < r) (hsize : 324*r^2 < Nat.log 2 r * 4^m) :
    ∃ n p : ℕ, r < n ∧ n < 4^(m+1) ∧ Prim n p
```

- `quadratic_window` · line 442 · unverified · axioms unavailable

```lean
theorem quadratic_window {r : ℕ} (hr : 2 ≤ r) :
    ∃ n p : ℕ, r < n ∧ n * Nat.log 2 r < 5184 * r^2 ∧ Prim n p
```

- `sum_qPart_bound` · line 466 · unverified · axioms unavailable

```lean
theorem sum_qPart_bound {S Q : Finset ℕ} {m : ℕ} (hp : ∀ p ∈ Q, p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) (ho : Separated S) :
    (∏ x ∈ S, qPart Q (2^x-x)) ≤ 2^(81*4^m*Q.card)
```

- `concentrated_bound` · line 478 · unverified · axioms unavailable

```lean
theorem concentrated_bound {S Q : Finset ℕ} {m b : ℕ}
    (hp : ∀ p ∈ Q, p.Prime)
    (hx : ∀ x ∈ S, 4^m ≤ x ∧ x < 2*4^m)
    (hmass : ∀ x ∈ S, 2^b ≤ qPart Q (2^x-x)) :
    b*S.card ≤ 324*4^m*Q.card
```

- `concentration_card` · line 496 · unverified · axioms unavailable

```lean
theorem concentration_card {S Q : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hp : ∀ p ∈ Q, p.Prime)
    (hx : ∀ x ∈ S, 4^m ≤ x ∧ x < 2*4^m)
    (hmass : ∀ x ∈ S, 2^(4^(m-1)) ≤ qPart Q (2^x-x)) :
    S.card ≤ 1296*Q.card
```

- `heavy_card` · line 512 · unverified · axioms unavailable

```lean
theorem heavy_card {m : ℕ} (hm : 0 < m) :
    (heavy m).card ≤ 1296*(2*4^m).primeCounting
```

- `mem_good` · line 523 · unverified · axioms unavailable

```lean
theorem mem_good {N k : ℕ} : k ∈ good N ↔ k < N ∧ 0 < k ∧ ∃ p, Prim k p
```

- `prime_first` · line 527 · unverified · axioms unavailable

```lean
theorem prime_first {S : Finset ℕ} {p N : ℕ}
    (hS : ∀ x ∈ S, 0 < x ∧ x < N)
    (hp : p ∈ (termsProd S).primeFactors) :
    ∃ k ∈ good N, p ∈ (2^k-k).primeFactors
```

- `big_count` · line 544 · unverified · axioms unavailable

```lean
theorem big_count (m k : ℕ) : m*(bigFactors m k).card ≤ k
```

- `support_from_good` · line 554 · unverified · axioms unavailable

```lean
theorem support_from_good {S : Finset ℕ} {N : ℕ} (m : ℕ)
    (hS : ∀ x ∈ S, 0 < x ∧ x < N) :
    m * (termsProd S).primeFactors.card ≤ m*2^m + ∑ k ∈ good N, k
```

- `weighted_good` · line 573 · unverified · axioms unavailable

```lean
theorem weighted_good {m : ℕ} (hm : 11 ≤ m) :
    m*4^m ≤ 1296 * ∑ k ∈ good (4^m), k
```

- `limited_sum` · line 593 · unverified · axioms unavailable

```lean
theorem limited_sum (a B t : ℕ) :
    (∑ j ∈ range t, if a*4^j < B then a*4^j else 0) ≤ 2*B
```

- `scaled_good` · line 612 · unverified · axioms unavailable

```lean
theorem scaled_good {M j : ℕ} (hM : 11 ≤ M) (hj : j < M) :
    M*4^(2*M) ≤ 1296 * ∑ k ∈ good (4^(2*M)),
      if k*4^j < 4^(2*M) then k*4^j else 0
```

- `good_count` · line 635 · unverified · axioms unavailable

```lean
theorem good_count {M : ℕ} (hM : 11 ≤ M) :
    M^2 ≤ 2592 * (good (4^(2*M))).card
```

### [`gapApi.lean`](lean/unverified/gapApi.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Prime.dvd_finset_prod_iff`

No named theorems or lemmas found.

### [`gapChecks.lean`](lean/unverified/gapChecks.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.log_le_of_le_pow`

No named theorems or lemmas found.

### [`gapOdd.lean`](lean/unverified/gapOdd.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a242292`

- `pair_count` · line 6 · unverified · axioms unavailable

```lean
theorem pair_count {S : Finset ℕ} {g : ℕ → ℕ} {R : ℕ}
    (hb : ∀ x ∈ S, ∀ y ∈ S, x < y → g (y-x) < R)
    (hi : ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x < y → u < v →
      g (y-x) = g (v-u) → x = u ∧ y = v) :
    S.card*S.card ≤ S.card + R*2
```

- `pair_mod` · line 34 · unverified · axioms unavailable

```lean
theorem pair_mod {x y u v M : ℕ} (hx : M ∣ 2^x-x) (hy : M ∣ 2^y-y)
    (hu : M ∣ 2^u-u) (hv : M ∣ 2^v-v) (hxy : x < y) (huv : u < v)
    (hle : y-x ≤ v-u) :
    2^(v-u-(y-x)) * (y*u) ≡ x*v [MOD M]
```

- `equal_gap` · line 51 · unverified · axioms unavailable

```lean
theorem equal_gap {x y u v M R : ℕ} (hx : M ∣ 2^x-x) (hy : M ∣ 2^y-y)
    (hu : M ∣ 2^u-u) (hv : M ∣ 2^v-v) (hxy : x < y) (huv : u < v)
    (he : y-x = v-u) (hd : y-x < R) (hx1 : x-u < R) (hu1 : u-x < R)
    (hM : R*R ≤ M) : x = u ∧ y = v
```

- `block_low` · line 73 · unverified · axioms unavailable

```lean
theorem block_low {S : Finset ℕ} {j M c : ℕ} (hM : 2^(4*j) ≤ M)
    (hd : ∀ x ∈ S, M ∣ 2^x-x) (hc : ∀ x ∈ S, x / 4^j = c) :
    S.card ≤ 2 * 2^j
```

- `low_hits` · line 97 · unverified · axioms unavailable

```lean
theorem low_hits {S : Finset ℕ} {j m M : ℕ} (hjm : j ≤ m)
    (hM : 2^(4*j) ≤ M) (hx : ∀ x ∈ S, x < 4^m)
    (hd : ∀ x ∈ S, M ∣ 2^x-x) :
    S.card ≤ 2 * 2^j * 4^(m-j)
```

- `large_gap` · line 111 · unverified · axioms unavailable

```lean
theorem large_gap {x y u v M m b : ℕ} (hx : M ∣ 2^x-x) (hy : M ∣ 2^y-y)
    (hu : M ∣ 2^u-u) (hv : M ∣ 2^v-v) (hxy : x < y) (huv : u < v)
    (hyb : y < 4^m) (hvb : v < 4^m) (ho : Odd x) (hvO : Odd v)
    (hM : 2^(max (8*m) b) ≤ M)
    (hle : y-x ≤ v-u) (hclose : 2*(v-u-(y-x)) < b) :
    x = u ∧ y = v
```

- `high_hits` · line 137 · unverified · axioms unavailable

```lean
theorem high_hits {S : Finset ℕ} {j m M : ℕ} (hjm : j ≤ m)
    (hM : 2^(max (8*m) (4^j)) ≤ M) (hx : ∀ x ∈ S, x < 4^m)
    (ho : ∀ x ∈ S, Odd x) (hd : ∀ x ∈ S, M ∣ 2^x-x) :
    S.card ≤ 4 * 2^(m-j)
```

- `wt_bound` · line 171 · unverified · axioms unavailable

```lean
theorem wt_bound (p x : ℕ) : wt p x ≤ x
```

- `common_power` · line 177 · unverified · axioms unavailable

```lean
theorem common_power {S : Finset ℕ} {p b : ℕ} (hp : p.Prime)
    (hb : ∀ x ∈ S, b ≤ wt p x) :
    ∃ M : ℕ, 2^b ≤ M ∧ ∀ x ∈ S, M ∣ 2^x-x
```

- `weight_levels` · line 189 · unverified · axioms unavailable

```lean
theorem weight_levels {w m : ℕ} (hw : w < 4^m) :
    w ≤ (∑ j ∈ range m, if 16*j ≤ w then 16 else 0) +
      ∑ j ∈ range m, if max (8*m) (4^j) ≤ w then 4^(j+1) else 0
```

- `low_sum_bound` · line 218 · unverified · axioms unavailable

```lean
theorem low_sum_bound {S : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) :
    (∑ x ∈ S, ∑ j ∈ range m, if 16*j ≤ wt p x then 16 else 0) ≤ 64 * 4^m
```

- `high_sum_bound` · line 256 · unverified · axioms unavailable

```lean
theorem high_sum_bound {S : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) (ho : ∀ x ∈ S, Odd x) :
    (∑ x ∈ S, ∑ j ∈ range m, if max (8*m) (4^j) ≤ wt p x then 4^(j+1) else 0)
      ≤ 16 * 4^m
```

- `weight_sum` · line 285 · unverified · axioms unavailable

```lean
theorem weight_sum {S : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) (ho : ∀ x ∈ S, Odd x) :
    (∑ x ∈ S, wt p x) ≤ 80 * 4^m
```

- `prime_contribution` · line 293 · unverified · axioms unavailable

```lean
theorem prime_contribution {S : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) (ho : ∀ x ∈ S, Odd x) :
    p^(∏ x ∈ S, (2^x-x)).factorization p ≤ 2^(81 * 4^m)
```

- `product_lower` · line 312 · unverified · axioms unavailable

```lean
theorem product_lower {S : Finset ℕ} {b : ℕ} (hb : ∀ x ∈ S, b+1 ≤ x) :
    2^(b*S.card) ≤ ∏ x ∈ S, (2^x-x)
```

- `support_bound` · line 330 · unverified · axioms unavailable

```lean
theorem support_bound {S : Finset ℕ} {m b : ℕ} (hx : ∀ x ∈ S, x < 4^m)
    (ho : ∀ x ∈ S, Odd x) (hb : ∀ x ∈ S, b+1 ≤ x) :
    b*S.card ≤ 81 * 4^m * (∏ x ∈ S, (2^x-x)).primeFactors.card
```

- `termsProd_pos` · line 350 · unverified · axioms unavailable

```lean
theorem termsProd_pos (s : Finset ℕ) : 0 < termsProd s
```

- `slice_bounds` · line 353 · unverified · axioms unavailable

```lean
theorem slice_bounds {x m : ℕ} (hx : x ∈ slice m) :
    x < 4^(m+1) ∧ Odd x ∧ 2*4^m+1 ≤ x
```

- `slice_support` · line 360 · unverified · axioms unavailable

```lean
theorem slice_support (m : ℕ) :
    4^m ≤ 162 * (termsProd (slice m)).primeFactors.card
```

- `earlier_support` · line 377 · unverified · axioms unavailable

```lean
theorem earlier_support {r : ℕ} (hr : 0 < r) :
    Nat.log 2 r * (termsProd (Icc 1 r)).primeFactors.card ≤ 2 * r^2
```

- `gap_bound` · line 407 · unverified · axioms unavailable

```lean
theorem gap_bound {r m : ℕ} (hr : 0 < r) (hsize : 324*r^2 < Nat.log 2 r * 4^m) :
    ∃ n p : ℕ, r < n ∧ n < 4^(m+1) ∧ Prim n p
```

- `quadratic_window` · line 432 · unverified · axioms unavailable

```lean
theorem quadratic_window {r : ℕ} (hr : 2 ≤ r) :
    ∃ n p : ℕ, r < n ∧ n * Nat.log 2 r < 5184 * r^2 ∧ Prim n p
```

### [`general.lean`](lean/general.lean)

**verified (not standalone, imports `oldall.lean`).**

- `PrimeCollision.PairGrid.y_inj_coprime` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.y_inj_coprime {p q I J K O : ℕ} (hp : Nat.Prime p) (hq : 1 < q) (hp2 : p ≠ 2)
  (hq2 : Nat.Coprime 2 q) (hpq : p.Coprime q) : Function.Injective (PrimeCollision.PairGrid.yCoord p q O)
```

- `PrimeCollision.PairGrid.box_count_general` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.box_count_general {p q v w N D S M Z b I J K O : ℕ} (hp : Nat.Prime p) (hq : 1 < q)
  (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : p.Coprime q) (hv : 0 < v) (hb : q ≤ 2 ^ b) (hs : 0 < S) (hd' : 0 < D)
  (ho : J * w ≤ O * v) (hJ : 2 * J * S ≤ v) (hm : I * v + J * N ≤ M) (hz : (O + K + S) * v ≤ Z)
  (hd : 2 * S * (M + b * Z) ≤ v * D) (hg : PrimeCollision.PairGrid.Gap D (p ^ v * q ^ w) (2 ^ N)) :
  (PrimeCollision.PairGrid.points v N w O I J K).card = I * (J * K)
```

- `PrimeCollision.PairGrid.box_absurd_general` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.box_absurd_general {p q v w N D S T M Z b I J K O : ℕ} (hp : Nat.Prime p) (hq : 1 < q)
  (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : p.Coprime q) (hv : 0 < v) (hb : q ≤ 2 ^ b) (hs : 0 < S)
  (hsz : PrimeCollision.Plane.Sizes S T D M Z) (ho : J * w ≤ O * v) (hJ : 2 * J * S ≤ v) (hm : I * v + J * N ≤ M)
  (hz : (O + K + S) * v ≤ Z) (hd : 2 * S * (M + b * Z) ≤ v * D)
  (hg : PrimeCollision.PairGrid.Gap D (p ^ v * q ^ w) (2 ^ N)) (hbig : 128 * (4 * (S * T)) ^ 2 ≤ I * (J * K)) : False
```

- `PrimeCollision.PairGrid.pair_gap_general` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.pair_gap_general {p q v w N b L a : ℕ} (hp : Nat.Prime p) (hq : 1 < q) (hp2 : p ≠ 2)
  (hq2 : Nat.Coprime 2 q) (hpq : p.Coprime q) (ha : 0 < a) (hb : 0 < b) (hq' : q ≤ 2 ^ b) (hv : 0 < v) (hl : 2 ≤ L)
  (hn : N ≤ 2 ^ L) (hv' : v ≤ 2 ^ L) (hn' : N ≤ 4 * a * v) (hw : b * w ≤ 8 * a * v)
  (hc : PrimeCollision.PairGrid.cost a b L ≤ N) :
  ¬PrimeCollision.PairGrid.Gap (PrimeCollision.PairGrid.cost a b L) (p ^ v * q ^ w) (2 ^ N)
```

### [`goodApi.lean`](lean/goodApi.lean)

**verified (not standalone, imports `groups.lean`).**

- `PrimeCollision.termsProd_pos` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.termsProd_pos (s : Finset ℕ) : 0 < PrimeCollision.termsProd s
```

- `PrimeCollision.mem_good` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.mem_good {N k : ℕ} : k ∈ PrimeCollision.good N ↔ k < N ∧ 0 < k ∧ ∃ p, OMA.S_oeis_a242292.Prim k p
```

### [`groups.lean`](lean/groups.lean)

**verified (not standalone, imports `above.lean`, `composite.lean`).**

- `PrimeCollision.tail_dvd` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.tail_dvd {X : ℕ} (hx : 0 < X) (A p : ℕ) : PrimeCollision.tailPart X A p ∣ X
```

- `PrimeCollision.tail_primes` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.tail_primes {p q X A : ℕ} (hq : Nat.Prime q) (hd : q ∣ PrimeCollision.tailPart X A p) : A < q ∧ q ≠ p
```

- `PrimeCollision.tail_size` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.tail_size {n L p X M : ℕ} (h : PrimeCollision.PairGrid.Large n L) (hn : 2 ^ L ≤ n ^ 2)
  (hh : PrimeCollision.PairGrid.Portion n L M X) (hp : Nat.Prime p) (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  n < 2 * L ^ 26 * Nat.log 2 (PrimeCollision.tailPart X (PrimeCollision.cut n L) p)
```

- `PrimeCollision.blocked_transfer` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.blocked_transfer {n k L p X M : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hh : PrimeCollision.PairGrid.Portion n L M X) (hp : Nat.Prime p) (hpX : p ∣ X) (hpL : L < p)
  (hr : PrimeCollision.Related n k) (hnp : ¬∃ j, n = 2 ^ j) (hpk : p ∣ 2 ^ k - k) : False
```

- `PrimeCollision.free_group` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.free_group {n k M v L q h : ℕ} (hnL : n ≤ 2 ^ L) (hl : 2 ≤ L) (hk : 0 < k) (hkn : k < n)
  (hc : M.Coprime 2) (hq : 0 < q) (hnq : n ≤ q * h) (hm : M ∣ (2 ^ k - k) ^ v) (hn : M ∣ 2 ^ n - n) :
  (¬∃ j, n = 2 ^ j) ∧ PrimeCollision.Related n k ∨ M ≤ 2 ^ max (80 * q * L * v) (4 * h)
```

- `PrimeCollision.group_max` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.group_max {n k L X M Y T D : ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hh : PrimeCollision.PairGrid.Portion n L M X) (hk : 0 < k) (hkn : k < n) (hy : Y ∣ X)
  (ha : PrimeCollision.Above (PrimeCollision.cut n L) Y) (ht : 0 < T) (hd : n ≤ T * D) (v : ℕ) :
  PrimeCollision.earlierGroup Y k v ≤ 2 ^ (80 * T * L * v + 4 * D)
```

- `PrimeCollision.tail_groups` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.tail_groups {n p A Y : ℕ} {s : Finset ℕ} {R : ℕ → ℕ} (h : PrimeCollision.Supplied n A p s R)
  (hy : Y ∣ 2 ^ n - n) (ha : ∀ (q : ℕ), Nat.Prime q → q ∣ Y → A < q ∧ q ≠ p) :
  Y ≤ ∏ k ∈ s, PrimeCollision.earlierGroup Y k (R k)
```

- `PrimeCollision.supplied_estimate` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.supplied_estimate {n L p T D : ℕ} {s : Finset ℕ} {R : ℕ → ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hn : 2 ^ L ≤ n ^ 2) (hp : Nat.Prime p) (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p)
  (hs : PrimeCollision.Supplied n (PrimeCollision.cut n L) p s R) (ht : 0 < T) (hd : n ≤ T * D) :
  n < 2 * L ^ 26 * (80 * T * L * ∑ k ∈ s, R k + s.card * (4 * D))
```

- `PrimeCollision.supplied_count` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.supplied_count {n L p : ℕ} {s : Finset ℕ} {R : ℕ → ℕ} (h : PrimeCollision.PairGrid.Large n L)
  (hn : 2 ^ L ≤ n ^ 2) (hp : Nat.Prime p) (hbad : ¬∃ p, OMA.S_oeis_a242292.Prim n p)
  (hs : PrimeCollision.Supplied n (PrimeCollision.cut n L) p s R) : n < 10240 * L ^ 53 * s.card * ∑ k ∈ s, R k
```

- `PrimeCollision.primitive_from_supply` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_from_supply {n p : ℕ} {s : Finset ℕ} {R : ℕ → ℕ} (hn : 2 ^ 1024 ≤ n) (hp : Nat.Prime p)
  (hs : PrimeCollision.Supplied n (PrimeCollision.cut n (Nat.log 2 n + 1)) p s R)
  (hsize : 10240 * (Nat.log 2 n + 1) ^ 53 * s.card * ∑ k ∈ s, R k ≤ n) : ∃ q, OMA.S_oeis_a242292.Prim n q
```

### [`growth.lean`](lean/growth.lean)

**verified (not standalone, imports `agg2.lean`, `composite.lean`).**

- `PrimeCollision.growth_lower` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.growth_lower (hc : okRelations = true) {n A L : ℕ} (hn : 8 ≤ n) (hl : 2 ≤ L) (hnL : n ≤ 2 ^ L)
  (ha : n ≤ A ^ 2) (ha2 : 2 ≤ A) (hsmall : smallPart (2 ^ n - n) A ^ 8 < 2 ^ n) (h : ¬∃ p, Prim n p) :
  n < 32768 * L * #(sourceSet n A) * growthTotal n A
```

- `PrimeCollision.growth_obstruction` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.growth_obstruction (hc : okRelations = true) {n m : ℕ} (hm : 2 ^ 50 ≤ m) (hl : 4 ^ (2 * m - 2) < n)
  (hu : n ≤ 4 ^ (2 * m)) (h : ¬∃ p, Prim n p) : n < 131072 * m * #(sourceSet n (4 ^ m)) * growthTotal n (4 ^ m)
```

### [`ia.lean`](lean/unverified/ia.lean)

**unverified — fails.**

First error

> Unknown constant `Int.ModEq.cancel_left_of_coprime`

No named theorems or lemmas found.

### [`interp.lean`](lean/interp.lean)

**verified.**

- `PrimeCollision.icoeff_shift` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.icoeff_shift (B : ℕ) (D : Finset ℕ) (t : ℤ) (j : ℕ) :
  ↑(j + 1) * icoeff (B + 1) D t (j + 1) = ↑(B + 1) * icoeff B D (t + 1) j
```

- `PrimeCollision.isum_step` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.isum_step (B : ℕ) {D : Finset ℕ} {u : ℕ} (hu : u ∉ D) (t x y : ℤ) :
  isum (B + 1) (insert u D) t x y = (↑B + 1) * x * isum B D (t + 1) x y + (t - ↑u) * isum (B + 1) D t x y
```

- `PrimeCollision.isum_dvd` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.isum_dvd (B : ℕ) (D : Finset ℕ) (t x y : ℤ) : (x - y) ^ (B - #D) ∣ isum B D t x y
```

- `PrimeCollision.icoeff_vanish` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.icoeff_vanish {B j : ℕ} {D : Finset ℕ} (hj : j ∈ D) : icoeff B D 0 j = 0
```

- `PrimeCollision.icoeff_nonzero` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.icoeff_nonzero {B j : ℕ} {D : Finset ℕ} (hj : j ∉ D) (hb : j ≤ B) : icoeff B D 0 j ≠ 0
```

- `PrimeCollision.factor_prod_size` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.factor_prod_size {B j : ℕ} {D : Finset ℕ} (hj : j ≤ B) (hd : D ⊆ range (B + 1)) :
  (∏ u ∈ D, (↑j + 0 - ↑u)).natAbs ≤ B ^ #D
```

- `PrimeCollision.icoeff_size` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.icoeff_size {B j n : ℕ} {D : Finset ℕ} (hj : j ≤ B) (hd : D ⊆ range (B + 1)) (hb : B ≤ n) (hn : 0 < n)
  (hc : #D ≤ B) : (icoeff B D 0 j).natAbs ≤ 2 ^ B * n ^ B
```

- `PrimeCollision.IGrid.sub` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.sub {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) :
  D ⊆ range (B + 1)
```

- `PrimeCollision.IGrid.cards` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.cards {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) :
  #D + v ≤ B
```

- `PrimeCollision.IGrid.center` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.center {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) : H ∉ D
```

- `PrimeCollision.IGrid.small` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.small {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) : H ≤ B
```

- `PrimeCollision.IGrid.fcenter` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.fcenter {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) :
  f H = H
```

- `PrimeCollision.IGrid.tcenter` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.tcenter {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) :
  t H = 0
```

- `PrimeCollision.IGrid.valid` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.valid {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) (j : ℕ) :
  j ≤ B → j ∉ D → f j ≤ B ∧ t j ≤ W ∧ (j ≠ H → A < t j) ∧ j * k + H * n = H * k + f j * n + t j
```

- `PrimeCollision.IGrid.term_bound` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.term_bound {n k v B H A W L : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t)
  (hb : B ≤ n) (hkn : k < n) (hn : n ≤ 2 ^ L) {j : ℕ} (hj : j ≤ B) (_hd : j ∉ D) :
  (iterm B D k n f t j).natAbs ≤ 2 ^ (B + L * B + t j + L * (B - j) + L * f j)
```

- `PrimeCollision.IGrid.center_bound` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.center_bound {n k v B H A W L : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t)
  (hb : B ≤ n) (hkn : k < n) (hn : n ≤ 2 ^ L) : (iterm B D k n f t H).natAbs ≤ 2 ^ (B + 2 * L * B)
```

- `PrimeCollision.IGrid.size` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.size {n k v B H A W L : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t)
  (hb : B ≤ n) (hkn : k < n) (hn : n ≤ 2 ^ L) : (iaux B D k n f t).natAbs ≤ 2 ^ (2 * B + 3 * L * B + W)
```

- `PrimeCollision.IGrid.ne_zero` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.ne_zero {n k v B H A W L : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t)
  (hb : B ≤ n) (hk : 0 < k) (hkn : k < n) (hn : n ≤ 2 ^ L) (ha : B + 2 * L * B ≤ A) : iaux B D k n f t ≠ 0
```

- `PrimeCollision.int_exp_dvd` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.int_exp_dvd {a p : ℕ} (h : p ∣ 2 ^ a - a) : ↑p ∣ 2 ^ a - ↑a
```

- `PrimeCollision.IGrid.modEq` · line 201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.modEq {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t) {r : ℕ}
  (hr : r ∣ 2 ^ n - n) : 2 ^ (H * k) * iaux B D k n f t ≡ 2 ^ (H * n) * isum B D 0 (2 ^ k) ↑k [ZMOD ↑r]
```

- `PrimeCollision.IGrid.dvd` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.dvd {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t) {p : ℕ}
  (hp : p.Coprime 2) (hk : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) : p ^ v ∣ (iaux B D k n f t).natAbs
```

- `PrimeCollision.IGrid.bound` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.bound {n k v B H A W L : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t) {p : ℕ}
  (hp : p.Coprime 2) (hk : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) (hb : B ≤ n) (hk' : 0 < k) (hkn : k < n)
  (hl : n ≤ 2 ^ L) (ha : B + 2 * L * B ≤ A) : p ^ v ≤ 2 ^ (2 * B + 3 * L * B + W)
```

- `PrimeCollision.igrid_of_points` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.igrid_of_points {n k v B H A W : ℕ} {S : Finset ℕ} (hsub : S ⊆ range (B + 1)) (hcard : v < #S)
  (hh : H ≤ B) (hpts : ∀ j ∈ S, ∃ g w, g ≤ B ∧ w ≤ W ∧ A < w ∧ j * k + H * n = H * k + g * n + w) :
  ∃ D f t, IGrid n k v B H A W D f t
```

- `PrimeCollision.ibin` · line 285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ibin {n h q : ℕ} (hn : 0 < n) (hh : 0 < h) (hcov : n ≤ q * h) (v k : ℕ) :
  ∃ S i₀, v < #S ∧ i₀ ≤ v * q ∧ ∀ i ∈ S, i ≤ v * q ∧ i₀ * k % n ≤ i * k % n ∧ i * k % n < i₀ * k % n + h
```

- `PrimeCollision.shifted_grid` · line 310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shifted_grid {n k v A h q x y z w d : ℕ} (hkn : k < n) (hh : 0 < h) (hcov : n ≤ q * h)
  (hx : x ≤ 2 * (v * q)) (hy : y ≤ 2 * (v * q)) (hz : z ≤ 2 * (v * q)) (hw : w ≤ 2 * (v * q))
  (he : x * k + w * n = y * k + z * n + d) (hd : A < d) (hd' : d ≤ A + h) :
  ∃ D f t, IGrid n k v (6 * (v * q)) (3 * (v * q)) A (A + 2 * h) D f t
```

- `PrimeCollision.multiplied_grid` · line 354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.multiplied_grid {n k v L h q x y z w e : ℕ} (hkn : k < n) (hh : 0 < h) (hcov : n ≤ q * h) (hv : 0 < v)
  (hx : x ≤ q) (hy : y ≤ q) (hz : z ≤ q) (hw : w ≤ q) (he : x * k + w * n = y * k + z * n + e) (hlo : 16 * q * L < e)
  (hhi : e < h) : ∃ D f t, IGrid n k v (6 * (v * q)) (3 * (v * q)) (16 * (v * q) * L) (16 * (v * q) * L + 2 * h) D f t
```

### [`interpApi.lean`](lean/unverified/interpApi.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.succ_mul_choose_eq`

No named theorems or lemmas found.

### [`lift.lean`](lean/unverified/lift.lean)

**unverified — fails.**

First error

> Details omitted by the publication scan.

- `square_zero_expansion` · line 1 · unverified · axioms unavailable

```lean
theorem square_zero_expansion {R : Type*} [CommRing R] {x : R} (h : x*x = 0)
    (a : ℕ) : (1-x)^a = 1 - (a:R)*x
```

- `Rows.lift_linear` · line 9 · unverified · axioms unavailable

```lean
theorem Rows.lift_linear {R : Type*} [CommRing R] {n k a b c d r s : ℕ}
    (w : Rows n k a b c d r s) (hn : IsUnit (n:R)) (hk : IsUnit (k:R))
    {x y : R} (hx : (1-x)*(k:R)^a = 2^r*(n:R)^b)
    (hy : (1-y)*(n:R)^d = 2^s*(k:R)^c)
    (hxx : x*x = 0) (hyy : y*y = 0) (hxy : x*y = 0) :
    (2:R)^n = (n:R) ↔ (c:R)*x + (a:R)*y = 0
```

- `mod_multiple` · line 37 · unverified · axioms unavailable

```lean
theorem mod_multiple {M u v : ℕ} (h : M ∣ diffNat u v) :
    (M : ZMod (M^2)) ∣ (u : ZMod (M^2)) - v
```

- `mod_product_zero` · line 46 · unverified · axioms unavailable

```lean
theorem mod_product_zero {M : ℕ} {x y : ZMod (M^2)} (hx : (M : ZMod (M^2)) ∣ x)
    (hy : (M : ZMod (M^2)) ∣ y) : x*y = 0
```

- `Rows.double` · line 52 · unverified · axioms unavailable

```lean
theorem Rows.double {n k a b c d r s M : ℕ} (w : Rows n k a b c d r s)
    (hn : M.Coprime n) (hk : M.Coprime k)
    (hg : M ∣ pairedGcd n k a b c d r s) :
    let A : ZMod (M^2)
```

### [`lift2.lean`](lean/unverified/lift2.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   Dvd ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `mod_multiple` · line 2 · unverified · axioms unavailable

```lean
theorem mod_multiple {M u v : ℕ} (h : M ∣ diffNat u v) :
    (M : ZMod (M^2)) ∣ (u : ZMod (M^2)) - v
```

- `mod_product_zero` · line 11 · unverified · axioms unavailable

```lean
theorem mod_product_zero {M : ℕ} {x y : ZMod (M^2)} (hx : (M : ZMod (M^2)) ∣ x)
    (hy : (M : ZMod (M^2)) ∣ y) : x*y = 0
```

- `Rows.double` · line 17 · unverified · axioms unavailable

```lean
theorem Rows.double {n k a b c d r s M : ℕ} (w : Rows n k a b c d r s)
    (hn : M.Coprime n) (hk : M.Coprime k)
    (hg : M ∣ pairedGcd n k a b c d r s) :
    let A : ZMod (M^2)
```

### [`liftRun.lean`](lean/liftRun.lean)

**verified.**

- `PrimeCollision.short_relation` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.short_relation {k n T D : ℕ} (hk : D ≤ k) (hkn : k < n) (hD : 0 < D) (hN : n ≤ T * D) :
  ∃ a b e, 0 < a ∧ a ≤ T ∧ 0 < b ∧ b ≤ T ∧ e < D ∧ (a * k = b * n + e ∨ b * n = a * k + e)
```

- `PrimeCollision.shift_ne` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shift_ne {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hbig : (L * T) ^ T < y) (hr : a * x = b * y + e) : x ^ a ≠ 2 ^ e * y ^ b
```

- `PrimeCollision.unshifted_ne` · line 85 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.unshifted_ne {k n a b T : ℕ} (hkn : k < n) (ha : a ≤ T) (hb : 0 < b) (hbig : T ^ T < k)
  (hr : a * k = b * n) : k ^ a ≠ n ^ b
```

- `PrimeCollision.shift_mod` · line 108 · verified · axioms `propext`

```lean
PrimeCollision.shift_mod {p x y a b e : ℕ} (hx : x ≡ 2 ^ x [MOD p]) (hy : y ≡ 2 ^ y [MOD p]) (hr : a * x = b * y + e) :
  x ^ a ≡ 2 ^ e * y ^ b [MOD p]
```

- `PrimeCollision.pow_congr` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pow_congr {x p : ℕ} (h : p ∣ 2 ^ x - x) : x ≡ 2 ^ x [MOD p]
```

- `PrimeCollision.shared_bound` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shared_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.primitive_of_large` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_large {n p D T L : ℕ} (hp : Nat.Prime p) (hpn : p ∣ 2 ^ n - n) (hL : 0 < L)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) (hpD : 2 ^ D * n ^ T < p) : Prim n p
```

- `PrimeCollision.many_factors` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.many_factors {n D T L : ℕ} (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D)
  (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ (2 ^ D * n ^ T) ^ (2 ^ n - n).primeFactorsList.length
```

- `PrimeCollision.primitive_of_few` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_few {n D T L r : ℕ} (hn : 0 < n) (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : (L * T) ^ T < D) (hr : (2 ^ n - n).primeFactorsList.length ≤ r) (hsize : (D + L * T) * r + 1 < n) :
  ∃ p, Prim n p
```

- `PrimeCollision.power_ratio_step` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio_step {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) : (m + 1) ^ k < k * m ^ k
```

- `PrimeCollision.power_ratio` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio {k n : ℕ} (hk : 3 ≤ k) (hkn : k < n) : n ^ k < k ^ n
```

- `PrimeCollision.negative_shift_ne` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.negative_shift_ne {k n a b e : ℕ} (hk : 3 ≤ k) (hkn : k < n) (hb : 0 < b) (hr : b * n = a * k + e) :
  n ^ b ≠ 2 ^ e * k ^ a
```

- `PrimeCollision.flat_factor_ne` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.flat_factor_ne {n k a b e q : ℕ} (hk : 0 < k) (hkn : k < n) (hb : 0 < b) (hq : ¬q ∣ 2)
  (hq1 : n.factorization q = 1) (hr : a * k = b * n + e) : k ^ a ≠ 2 ^ e * n ^ b
```

- `PrimeCollision.radical_bound` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.radical_bound {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hr : a * x = b * y + e) (ha0 : 0 < a) (h : x ^ a = 2 ^ e * y ^ b) : ∏ p ∈ y.primeFactors, p ≤ L * T
```

- `PrimeCollision.refined_bound` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.refined_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hgood : L * T < ∏ q ∈ n.primeFactors, q ∨ ∃ q, ¬q ∣ 2 ∧ n.factorization q = 1) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.lift_shared` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.lift_shared {p k n a b e v : ℕ} (hp : Nat.Prime p) (hkp : k < p) (hk : 0 < k) (ha : 0 < a) (hap : a < p)
  (hd : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) (hr : a * k = b * n + e) (he : k ^ a = 2 ^ e * n ^ b) :
  p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.normalize_relation` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.normalize_relation {n k q : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) :
  have t := k.factorization q;
  have l := n.factorization q;
  0 < t ∧ t < l ∧ ∃ h, 0 < h ∧ l * k = t * n + h ∧ k ^ l = 2 ^ h * n ^ t
```

- `PrimeCollision.related_size` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_size {n k q L u : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
  (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u) (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) :
  k.factorization q < u ∧ 2 * u * k ≤ n
```

- `PrimeCollision.ratio_strict` · line 467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ratio_strict {k j : ℕ} (hk : 2 ≤ k) (hkj : k < j) : j * 2 ^ k < k * 2 ^ j
```

- `PrimeCollision.related_unique` · line 478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_unique {n k j q : ℕ} (hr : Related n k) (hs : Related n j) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (ht : k.factorization q = j.factorization q) : k = j
```

- `PrimeCollision.no_power_two` · line 501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_power_two {n k p D T : ℕ} (hr : Related n k) (hp : 2 ^ D * n ^ T < p) (hkn : D ≤ k) (hN : n ≤ T * D)
  (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n) (hpow : ∃ j, n = 2 ^ j) : False
```

- `PrimeCollision.large_prime_structure` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.large_prime_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k)
  (hpn : p ∣ 2 ^ n - n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hp : Nat.Prime p) (hTn : T ≤ n) (hlarge : 2 ^ D * n ^ T < p) :
  (¬∃ j, n = 2 ^ j) ∧ Related n k ∧ ∀ (v : ℕ), p ^ v ∣ 2 ^ n - n → p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.related_sum` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum {n L u : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) :
  2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.cover_estimate` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_estimate {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * B ^ smallCount m B
```

- `PrimeCollision.small_prime_mass` · line 634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass {n L u D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n)
  (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.related_data` · line 663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_data {n k q L : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
  (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) :
  2 * k ≤ n ∧
    L ^ 2 < 2 ^ k.factorization 2 ∧
      ∃ t h,
        0 < t ∧
          t ≤ n.factorization q ∧ h ≤ L ^ 2 ∧ n.factorization q * k = t * n + h ∧ k ^ n.factorization q = 2 ^ h * n ^ t
```

- `PrimeCollision.small_diff_eq` · line 743 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.small_diff_eq {x y b : ℕ} (hx : b ∣ x) (hy : b ∣ y) (h1 : x < y + b) (h2 : y < x + b) : x = y
```

- `PrimeCollision.related_eq` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_eq {n k j q L : ℕ} (hr : Related n k) (hs : Related n j) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) : k = j
```

- `PrimeCollision.related_sum_sharp` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum_sharp {n L : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L)
  (hbig : L ^ 5 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.small_prime_mass_sharp` · line 816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass_sharp {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.small_count_lower` · line 846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_count_lower {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) :
  n ≤ n / 2 + (D + L * T) * smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.checkUp_spec` · line 891 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.checkUp_spec {f : ℕ → Bool} {m i : ℕ} (h : checkUp f m = true) (hi : 0 < i) (hle : i ≤ m) : f i = true
```

- `PrimeCollision.checked_ne` · line 901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.checked_ne (hc : okRelations = true) {l t i j h A k n : ℕ} (hl : l ≤ 15) (ht : 0 < t) (ht5 : t ≤ 5)
  (htl : t < l) (hi : 0 < i) (hi24 : i ≤ 24) (hj : j ≤ 24) (hh : h = l * i - t * j) (hb : 3 ^ t ≤ h)
  (hd : 2 ^ min i j ∣ h) (ha : 1 < A) (had : A ∣ h) (hk : k = 2 ^ i * A) (hk3 : 3 ≤ k) (hkn : k < n)
  (hr : l * k = t * n + h) : k ^ l ≠ 2 ^ h * n ^ t
```

- `PrimeCollision.factor_bound` · line 926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.factor_bound {n q L : ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hb : n ≤ q ^ L) : n.factorization q ≤ L
```

- `PrimeCollision.no_small_relation` · line 931 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_small_relation (hc : okRelations = true) {n k q : ℕ} (hr : Related n k) (hq : Nat.Prime q)
  (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hN : n ≤ 2 ^ 24) : False
```

- `PrimeCollision.log_fifth_estimate` · line 1000 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.log_fifth_estimate {d : ℕ} (hd : 24 ≤ d) : (d + 1) ^ 5 < 2 ^ d
```

- `PrimeCollision.sum_bound` · line 1010 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sum_bound (hc : okRelations = true) {n : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) {s : Finset ℕ}
  (hs : ∀ k ∈ s, Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.uniform_mass` · line 1029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_mass (hc : okRelations = true) {n D T : ℕ} (hn : 0 < n) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hT : T ≤ n) (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.uniform_count` · line 1057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_count (hc : okRelations = true) {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) : n ≤ n / 2 + (D + L * T) * smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.cover_part` · line 1083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_part {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * smallPart m B
```

83 more declarations are in [`liftRun.lean`](lean/liftRun.lean).

### [`liftpower.lean`](lean/unverified/liftpower.lean)

**unverified — fails.**

First error

> unknown tactic

- `short_grid_or_related` · line 2 · unverified · axioms unavailable

```lean
theorem short_grid_or_related {n k p v L q h : ℕ} (hnL : n ≤ 2^L) (hk : 0 < k) (hkn : k < n)
    (hp : p.Prime) (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q*h)
    (hlarge : 2^(80*q*L) < p) (hpk : p ∣ 2^k-k) (hpn : p^v ∣ 2^n-n) :
    (Related n k ∧ p^v ∣ 2^k-k) ∨
    ∃ D f t, IGrid n k v (6*(v*q)) (3*(v*q)) (16*(v*q)*L) (16*(v*q)*L+2*h) D f t
```

- `lifted_power_bound` · line 57 · unverified · axioms unavailable

```lean
theorem lifted_power_bound {n k p v L q h : ℕ} (hnL : n ≤ 2^L) (hk : 0 < k) (hkn : k < n)
    (hp : p.Prime) (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q*h)
    (hlarge : 2^(80*q*L) < p) (hpk : p ∣ 2^k-k) (hpn : p^v ∣ 2^n-n) :
    (Related n k ∧ p^v ∣ 2^k-k) ∨ p^v ≤ 2^(4*h)
```

### [`lightFinal.lean`](lean/lightFinal.lean)

**verified.**

- `PrimeCollision.short_relation` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.short_relation {k n T D : ℕ} (hk : D ≤ k) (hkn : k < n) (hD : 0 < D) (hN : n ≤ T * D) :
  ∃ a b e, 0 < a ∧ a ≤ T ∧ 0 < b ∧ b ≤ T ∧ e < D ∧ (a * k = b * n + e ∨ b * n = a * k + e)
```

- `PrimeCollision.shift_ne` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shift_ne {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hbig : (L * T) ^ T < y) (hr : a * x = b * y + e) : x ^ a ≠ 2 ^ e * y ^ b
```

- `PrimeCollision.unshifted_ne` · line 84 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.unshifted_ne {k n a b T : ℕ} (hkn : k < n) (ha : a ≤ T) (hb : 0 < b) (hbig : T ^ T < k)
  (hr : a * k = b * n) : k ^ a ≠ n ^ b
```

- `PrimeCollision.shift_mod` · line 106 · verified · axioms `propext`

```lean
PrimeCollision.shift_mod {p x y a b e : ℕ} (hx : x ≡ 2 ^ x [MOD p]) (hy : y ≡ 2 ^ y [MOD p]) (hr : a * x = b * y + e) :
  x ^ a ≡ 2 ^ e * y ^ b [MOD p]
```

- `PrimeCollision.pow_congr` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pow_congr {x p : ℕ} (h : p ∣ 2 ^ x - x) : x ≡ 2 ^ x [MOD p]
```

- `PrimeCollision.shared_bound` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shared_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.primitive_of_large` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_large {n p D T L : ℕ} (hp : Nat.Prime p) (hpn : p ∣ 2 ^ n - n) (hL : 0 < L)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) (hpD : 2 ^ D * n ^ T < p) : OMA.S_oeis_a242292.Prim n p
```

- `PrimeCollision.many_factors` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.many_factors {n D T L : ℕ} (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D)
  (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) : 2 ^ n - n ≤ (2 ^ D * n ^ T) ^ (2 ^ n - n).primeFactorsList.length
```

- `PrimeCollision.primitive_of_few` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_few {n D T L r : ℕ} (hn : 0 < n) (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : (L * T) ^ T < D) (hr : (2 ^ n - n).primeFactorsList.length ≤ r) (hsize : (D + L * T) * r + 1 < n) :
  ∃ p, OMA.S_oeis_a242292.Prim n p
```

- `PrimeCollision.power_ratio_step` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio_step {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) : (m + 1) ^ k < k * m ^ k
```

- `PrimeCollision.power_ratio` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio {k n : ℕ} (hk : 3 ≤ k) (hkn : k < n) : n ^ k < k ^ n
```

- `PrimeCollision.negative_shift_ne` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.negative_shift_ne {k n a b e : ℕ} (hk : 3 ≤ k) (hkn : k < n) (hb : 0 < b) (hr : b * n = a * k + e) :
  n ^ b ≠ 2 ^ e * k ^ a
```

- `PrimeCollision.flat_factor_ne` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.flat_factor_ne {n k a b e q : ℕ} (hk : 0 < k) (hkn : k < n) (hb : 0 < b) (hq : ¬q ∣ 2)
  (hq1 : n.factorization q = 1) (hr : a * k = b * n + e) : k ^ a ≠ 2 ^ e * n ^ b
```

- `PrimeCollision.radical_bound` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.radical_bound {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hr : a * x = b * y + e) (ha0 : 0 < a) (h : x ^ a = 2 ^ e * y ^ b) : ∏ p ∈ y.primeFactors, p ≤ L * T
```

- `PrimeCollision.refined_bound` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.refined_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hgood : L * T < ∏ q ∈ n.primeFactors, q ∨ ∃ q, ¬q ∣ 2 ∧ n.factorization q = 1) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.lift_shared` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.lift_shared {p k n a b e v : ℕ} (hp : Nat.Prime p) (hkp : k < p) (hk : 0 < k) (ha : 0 < a) (hap : a < p)
  (hd : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) (hr : a * k = b * n + e) (he : k ^ a = 2 ^ e * n ^ b) :
  p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.normalize_relation` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.normalize_relation {n k q : ℕ} (hr : PrimeCollision.Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) :
  have t := k.factorization q;
  have l := n.factorization q;
  0 < t ∧ t < l ∧ ∃ h, 0 < h ∧ l * k = t * n + h ∧ k ^ l = 2 ^ h * n ^ t
```

- `PrimeCollision.related_size` · line 395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_size {n k q L u : ℕ} (hr : PrimeCollision.Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u) (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) :
  k.factorization q < u ∧ 2 * u * k ≤ n
```

- `PrimeCollision.ratio_strict` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ratio_strict {k j : ℕ} (hk : 2 ≤ k) (hkj : k < j) : j * 2 ^ k < k * 2 ^ j
```

- `PrimeCollision.related_unique` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_unique {n k j q : ℕ} (hr : PrimeCollision.Related n k) (hs : PrimeCollision.Related n j)
  (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (ht : k.factorization q = j.factorization q) : k = j
```

- `PrimeCollision.no_power_two` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_power_two {n k p D T : ℕ} (hr : PrimeCollision.Related n k) (hp : 2 ^ D * n ^ T < p) (hkn : D ≤ k)
  (hN : n ≤ T * D) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n) (hpow : ∃ j, n = 2 ^ j) : False
```

- `PrimeCollision.large_prime_structure` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.large_prime_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k)
  (hpn : p ∣ 2 ^ n - n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hp : Nat.Prime p) (hTn : T ≤ n) (hlarge : 2 ^ D * n ^ T < p) :
  (¬∃ j, n = 2 ^ j) ∧ PrimeCollision.Related n k ∧ ∀ (v : ℕ), p ^ v ∣ 2 ^ n - n → p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.related_sum` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum {n L u : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) {s : Finset ℕ}
  (hs : ∀ k ∈ s, PrimeCollision.Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.cover_estimate` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_estimate {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * B ^ PrimeCollision.smallCount m B
```

- `PrimeCollision.small_prime_mass` · line 617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass {n L u D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n)
  (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.related_data` · line 645 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_data {n k q L : ℕ} (hr : PrimeCollision.Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) :
  2 * k ≤ n ∧
    L ^ 2 < 2 ^ k.factorization 2 ∧
      ∃ t h,
        0 < t ∧
          t ≤ n.factorization q ∧ h ≤ L ^ 2 ∧ n.factorization q * k = t * n + h ∧ k ^ n.factorization q = 2 ^ h * n ^ t
```

- `PrimeCollision.small_diff_eq` · line 724 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.small_diff_eq {x y b : ℕ} (hx : b ∣ x) (hy : b ∣ y) (h1 : x < y + b) (h2 : y < x + b) : x = y
```

- `PrimeCollision.related_eq` · line 730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_eq {n k j q L : ℕ} (hr : PrimeCollision.Related n k) (hs : PrimeCollision.Related n j)
  (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) : k = j
```

- `PrimeCollision.related_sum_sharp` · line 776 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum_sharp {n L : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L)
  (hbig : L ^ 5 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, PrimeCollision.Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.small_prime_mass_sharp` · line 795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass_sharp {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.small_count_lower` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_count_lower {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  n ≤ n / 2 + (D + L * T) * PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.checkUp_spec` · line 868 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.checkUp_spec {f : ℕ → Bool} {m i : ℕ} (h : PrimeCollision.checkUp f m = true) (hi : 0 < i)
  (hle : i ≤ m) : f i = true
```

- `PrimeCollision.checked_ne` · line 878 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.checked_ne (hc : PrimeCollision.okRelations = true) {l t i j h A k n : ℕ} (hl : l ≤ 15) (ht : 0 < t)
  (ht5 : t ≤ 5) (htl : t < l) (hi : 0 < i) (hi24 : i ≤ 24) (hj : j ≤ 24) (hh : h = l * i - t * j) (hb : 3 ^ t ≤ h)
  (hd : 2 ^ min i j ∣ h) (ha : 1 < A) (had : A ∣ h) (hk : k = 2 ^ i * A) (hk3 : 3 ≤ k) (hkn : k < n)
  (hr : l * k = t * n + h) : k ^ l ≠ 2 ^ h * n ^ t
```

- `PrimeCollision.factor_bound` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.factor_bound {n q L : ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hb : n ≤ q ^ L) : n.factorization q ≤ L
```

- `PrimeCollision.no_small_relation` · line 908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_small_relation (hc : PrimeCollision.okRelations = true) {n k q : ℕ} (hr : PrimeCollision.Related n k)
  (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hN : n ≤ 2 ^ 24) : False
```

- `PrimeCollision.log_fifth_estimate` · line 976 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.log_fifth_estimate {d : ℕ} (hd : 24 ≤ d) : (d + 1) ^ 5 < 2 ^ d
```

- `PrimeCollision.sum_bound` · line 986 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sum_bound (hc : PrimeCollision.okRelations = true) {n : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j)
  {s : Finset ℕ} (hs : ∀ k ∈ s, PrimeCollision.Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.uniform_mass` · line 1004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_mass (hc : PrimeCollision.okRelations = true) {n D T : ℕ} (hn : 0 < n) (hN : n ≤ T * D)
  (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.uniform_count` · line 1030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_count (hc : PrimeCollision.okRelations = true) {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, OMA.S_oeis_a242292.Prim n p) :
  n ≤ n / 2 + (D + L * T) * PrimeCollision.smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.cover_part` · line 1055 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_part {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * PrimeCollision.smallPart m B
```

179 more declarations are in [`lightFinal.lean`](lean/lightFinal.lean).

### [`linePoly.lean`](lean/linePoly.lean)

**verified (not standalone, imports `axis.lean`, `vdm.lean`).**

- `PrimeCollision.RealGrid.line_degree` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.line_degree {S T : ℕ} (c : Fin S × Fin T → ℤ) (s : Fin S) :
  (PrimeCollision.RealGrid.linePoly c s).natDegree ≤ T
```

- `PrimeCollision.RealGrid.line_ne` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.line_ne {S T : ℕ} {c : Fin S × Fin T → ℤ} (hc : c ≠ 0) :
  ∃ s, PrimeCollision.RealGrid.linePoly c s ≠ 0
```

- `PrimeCollision.RealGrid.sum_impossible` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.sum_impossible {U : Type} [Fintype U] {S T : ℕ} (x y : U → ℕ) (hx : Function.Injective x)
  (hy : Function.Injective y) (hp : ∀ (i : U), 0 < y i) (hbig : S * T < Fintype.card U) (ht : 0 < T)
  {c : Fin S × Fin T → ℤ} (hc : c ≠ 0)
  (he : ∀ (i j : U), ∑ s, (∑ a, ↑(c (s, a)) * ↑(x i + x j) ^ ↑a) * ↑(y i * y j) ^ ↑s = 0) : False
```

- `PrimeCollision.RealGrid.orient_line` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.orient_line {U : Type} [Fintype U] {X₀ : ℕ} [Nonempty U] (t : U → ℕ) (ht : Function.Injective t)
  (hX : ∀ (i : U), t i ≤ X₀) (α β : ℝ) :
  ∃ u m c lo hi,
    Function.Injective u ∧ 0 ≤ m ∧ u lo = 0 ∧ u hi ≤ X₀ ∧ ∀ (i : U), u i ≤ u hi ∧ α * ↑(t i) + β = m * ↑(u i) + c
```

- `PrimeCollision.RealGrid.line_forbidden` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.RealGrid.line_forbidden {U : Type} [Fintype U] {S T D X₀ : ℕ} (t y : U → ℕ) (r : U → ℝ) (α β : ℝ)
  (hin : Function.Injective t) (hy : Function.Injective y) (hp : ∀ (i : U), 0 < y i) (hx : ∀ (i : U), t i ≤ X₀)
  (hr : ∀ (i : U), 0 ≤ r i) (he : ∀ (i : U), r i = α * ↑(t i) + β)
  (hb : ∀ (i : U) (s : Fin S), Real.exp (↑↑s * (r i + r i)) ≤ 2 ^ D)
  (hg : ∀ (i j : U) (s : Fin S), PrimeCollision.RealGrid.Good D (y i * y j) (↑s) (↑↑s * (r i + r j)))
  (hT : (2 * X₀) ^ T ≤ 2 ^ D) (hd : 0 < D) (hc : S * T ≤ 2 ^ D) (hm : 12 * (T + 16 * D) < S * T)
  (hbig : S * T < Fintype.card U) : False
```

### [`lprun.lean`](lean/lprun.lean)

**verified.**

- `PrimeCollision.short_relation` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.short_relation {k n T D : ℕ} (hk : D ≤ k) (hkn : k < n) (hD : 0 < D) (hN : n ≤ T * D) :
  ∃ a b e, 0 < a ∧ a ≤ T ∧ 0 < b ∧ b ≤ T ∧ e < D ∧ (a * k = b * n + e ∨ b * n = a * k + e)
```

- `PrimeCollision.shift_mod` · line 60 · verified · axioms `propext`

```lean
PrimeCollision.shift_mod {p x y a b e : ℕ} (hx : x ≡ 2 ^ x [MOD p]) (hy : y ≡ 2 ^ y [MOD p]) (hr : a * x = b * y + e) :
  x ^ a ≡ 2 ^ e * y ^ b [MOD p]
```

- `PrimeCollision.pow_congr` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pow_congr {x p : ℕ} (h : p ∣ 2 ^ x - x) : x ≡ 2 ^ x [MOD p]
```

- `PrimeCollision.power_ratio_step` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio_step {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) : (m + 1) ^ k < k * m ^ k
```

- `PrimeCollision.power_ratio` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio {k n : ℕ} (hk : 3 ≤ k) (hkn : k < n) : n ^ k < k ^ n
```

- `PrimeCollision.negative_shift_ne` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.negative_shift_ne {k n a b e : ℕ} (hk : 3 ≤ k) (hkn : k < n) (hb : 0 < b) (hr : b * n = a * k + e) :
  n ^ b ≠ 2 ^ e * k ^ a
```

- `PrimeCollision.lift_shared` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.lift_shared {p k n a b e v : ℕ} (hp : Nat.Prime p) (hkp : k < p) (hk : 0 < k) (ha : 0 < a) (hap : a < p)
  (hd : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) (hr : a * k = b * n + e) (he : k ^ a = 2 ^ e * n ^ b) :
  p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.icoeff_shift` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.icoeff_shift (B : ℕ) (D : Finset ℕ) (t : ℤ) (j : ℕ) :
  ↑(j + 1) * icoeff (B + 1) D t (j + 1) = ↑(B + 1) * icoeff B D (t + 1) j
```

- `PrimeCollision.isum_step` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.isum_step (B : ℕ) {D : Finset ℕ} {u : ℕ} (hu : u ∉ D) (t x y : ℤ) :
  isum (B + 1) (insert u D) t x y = (↑B + 1) * x * isum B D (t + 1) x y + (t - ↑u) * isum (B + 1) D t x y
```

- `PrimeCollision.isum_dvd` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.isum_dvd (B : ℕ) (D : Finset ℕ) (t x y : ℤ) : (x - y) ^ (B - #D) ∣ isum B D t x y
```

- `PrimeCollision.icoeff_vanish` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.icoeff_vanish {B j : ℕ} {D : Finset ℕ} (hj : j ∈ D) : icoeff B D 0 j = 0
```

- `PrimeCollision.icoeff_nonzero` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.icoeff_nonzero {B j : ℕ} {D : Finset ℕ} (hj : j ∉ D) (hb : j ≤ B) : icoeff B D 0 j ≠ 0
```

- `PrimeCollision.factor_prod_size` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.factor_prod_size {B j : ℕ} {D : Finset ℕ} (hj : j ≤ B) (hd : D ⊆ range (B + 1)) :
  (∏ u ∈ D, (↑j + 0 - ↑u)).natAbs ≤ B ^ #D
```

- `PrimeCollision.icoeff_size` · line 232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.icoeff_size {B j n : ℕ} {D : Finset ℕ} (hj : j ≤ B) (hd : D ⊆ range (B + 1)) (hb : B ≤ n) (hn : 0 < n)
  (hc : #D ≤ B) : (icoeff B D 0 j).natAbs ≤ 2 ^ B * n ^ B
```

- `PrimeCollision.IGrid.sub` · line 244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.sub {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) :
  D ⊆ range (B + 1)
```

- `PrimeCollision.IGrid.cards` · line 245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.cards {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) :
  #D + v ≤ B
```

- `PrimeCollision.IGrid.center` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.center {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) : H ∉ D
```

- `PrimeCollision.IGrid.small` · line 247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.small {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) : H ≤ B
```

- `PrimeCollision.IGrid.fcenter` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.fcenter {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) :
  f H = H
```

- `PrimeCollision.IGrid.tcenter` · line 249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.tcenter {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) :
  t H = 0
```

- `PrimeCollision.IGrid.valid` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.valid {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (self : IGrid n k v B H A W D f t) (j : ℕ) :
  j ≤ B → j ∉ D → f j ≤ B ∧ t j ≤ W ∧ (j ≠ H → A < t j) ∧ j * k + H * n = H * k + f j * n + t j
```

- `PrimeCollision.IGrid.term_bound` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.term_bound {n k v B H A W L : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t)
  (hb : B ≤ n) (hkn : k < n) (hn : n ≤ 2 ^ L) {j : ℕ} (hj : j ≤ B) (_hd : j ∉ D) :
  (iterm B D k n f t j).natAbs ≤ 2 ^ (B + L * B + t j + L * (B - j) + L * f j)
```

- `PrimeCollision.IGrid.center_bound` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.center_bound {n k v B H A W L : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t)
  (hb : B ≤ n) (hkn : k < n) (hn : n ≤ 2 ^ L) : (iterm B D k n f t H).natAbs ≤ 2 ^ (B + 2 * L * B)
```

- `PrimeCollision.IGrid.size` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.size {n k v B H A W L : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t)
  (hb : B ≤ n) (hkn : k < n) (hn : n ≤ 2 ^ L) : (iaux B D k n f t).natAbs ≤ 2 ^ (2 * B + 3 * L * B + W)
```

- `PrimeCollision.IGrid.ne_zero` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.ne_zero {n k v B H A W L : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t)
  (hb : B ≤ n) (hk : 0 < k) (hkn : k < n) (hn : n ≤ 2 ^ L) (ha : B + 2 * L * B ≤ A) : iaux B D k n f t ≠ 0
```

- `PrimeCollision.int_exp_dvd` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.int_exp_dvd {a p : ℕ} (h : p ∣ 2 ^ a - a) : ↑p ∣ 2 ^ a - ↑a
```

- `PrimeCollision.IGrid.modEq` · line 334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.modEq {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t) {r : ℕ}
  (hr : r ∣ 2 ^ n - n) : 2 ^ (H * k) * iaux B D k n f t ≡ 2 ^ (H * n) * isum B D 0 (2 ^ k) ↑k [ZMOD ↑r]
```

- `PrimeCollision.IGrid.dvd` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.dvd {n k v B H A W : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t) {p : ℕ}
  (hp : p.Coprime 2) (hk : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) : p ^ v ∣ (iaux B D k n f t).natAbs
```

- `PrimeCollision.IGrid.bound` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.IGrid.bound {n k v B H A W L : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ} (hg : IGrid n k v B H A W D f t) {p : ℕ}
  (hp : p.Coprime 2) (hk : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) (hb : B ≤ n) (hk' : 0 < k) (hkn : k < n)
  (hl : n ≤ 2 ^ L) (ha : B + 2 * L * B ≤ A) : p ^ v ≤ 2 ^ (2 * B + 3 * L * B + W)
```

- `PrimeCollision.igrid_of_points` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.igrid_of_points {n k v B H A W : ℕ} {S : Finset ℕ} (hsub : S ⊆ range (B + 1)) (hcard : v < #S)
  (hh : H ≤ B) (hpts : ∀ j ∈ S, ∃ g w, g ≤ B ∧ w ≤ W ∧ A < w ∧ j * k + H * n = H * k + g * n + w) :
  ∃ D f t, IGrid n k v B H A W D f t
```

- `PrimeCollision.ibin` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ibin {n h q : ℕ} (hn : 0 < n) (hh : 0 < h) (hcov : n ≤ q * h) (v k : ℕ) :
  ∃ S i₀, v < #S ∧ i₀ ≤ v * q ∧ ∀ i ∈ S, i ≤ v * q ∧ i₀ * k % n ≤ i * k % n ∧ i * k % n < i₀ * k % n + h
```

- `PrimeCollision.shifted_grid` · line 443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shifted_grid {n k v A h q x y z w d : ℕ} (hkn : k < n) (hh : 0 < h) (hcov : n ≤ q * h)
  (hx : x ≤ 2 * (v * q)) (hy : y ≤ 2 * (v * q)) (hz : z ≤ 2 * (v * q)) (hw : w ≤ 2 * (v * q))
  (he : x * k + w * n = y * k + z * n + d) (hd : A < d) (hd' : d ≤ A + h) :
  ∃ D f t, IGrid n k v (6 * (v * q)) (3 * (v * q)) A (A + 2 * h) D f t
```

- `PrimeCollision.multiplied_grid` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.multiplied_grid {n k v L h q x y z w e : ℕ} (hkn : k < n) (hh : 0 < h) (hcov : n ≤ q * h) (hv : 0 < v)
  (hx : x ≤ q) (hy : y ≤ q) (hz : z ≤ q) (hw : w ≤ q) (he : x * k + w * n = y * k + z * n + e) (hlo : 16 * q * L < e)
  (hhi : e < h) : ∃ D f t, IGrid n k v (6 * (v * q)) (3 * (v * q)) (16 * (v * q) * L) (16 * (v * q) * L + 2 * h) D f t
```

- `PrimeCollision.short_grid_or_related` · line 513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.short_grid_or_related {n k p v L q h : ℕ} (hnL : n ≤ 2 ^ L) (hk : 0 < k) (hkn : k < n) (hp : Nat.Prime p)
  (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q * h) (hlarge : 2 ^ (80 * q * L) < p) (hpk : p ∣ 2 ^ k - k)
  (hpn : p ^ v ∣ 2 ^ n - n) :
  Related n k ∧ p ^ v ∣ 2 ^ k - k ∨
    ∃ D f t, IGrid n k v (6 * (v * q)) (3 * (v * q)) (16 * (v * q) * L) (16 * (v * q) * L + 2 * h) D f t
```

- `PrimeCollision.lifted_power_bound` · line 568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.lifted_power_bound {n k p v L q h : ℕ} (hnL : n ≤ 2 ^ L) (hk : 0 < k) (hkn : k < n) (hp : Nat.Prime p)
  (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q * h) (hlarge : 2 ^ (80 * q * L) < p) (hpk : p ∣ 2 ^ k - k)
  (hpn : p ^ v ∣ 2 ^ n - n) : Related n k ∧ p ^ v ∣ 2 ^ k - k ∨ p ^ v ≤ 2 ^ (4 * h)
```

### [`lteapi.lean`](lean/unverified/lteapi.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Prime.dvd_prime`

No named theorems or lemmas found.

### [`mapi.lean`](lean/unverified/mapi.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.gcd_pow_left`

No named theorems or lemmas found.

### [`merRun.lean`](lean/merRun.lean)

**verified.**

- `PrimeCollision.pow_congr` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pow_congr {x p : ℕ} (h : p ∣ 2 ^ x - x) : x ≡ 2 ^ x [MOD p]
```

- `PrimeCollision.before_mersenne` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.before_mersenne {r d : ℕ} (hd : 2 ≤ d) (hr : r < d) : 2 ^ r < mersenne d
```

- `PrimeCollision.mer_reduce` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.mer_reduce (k d : ℕ) : 2 ^ k ≡ 2 ^ (k % d) [MOD mersenne d]
```

- `PrimeCollision.mer_iff` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.mer_iff {d k : ℕ} (hd : 2 ≤ d) (hk : k < mersenne d) :
  mersenne d ∣ 2 ^ k - k ↔ ∃ r, 0 < r ∧ r < d ∧ k = 2 ^ r ∧ d ∣ 2 ^ r - r
```

- `PrimeCollision.First.mersenne_first` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.First.mersenne_first {n d : ℕ} (h : First n d) (hnd : n < d) : First (2 ^ n) (mersenne d)
```

- `PrimeCollision.mersenne_primitive` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.mersenne_primitive {n d : ℕ} (h : First n d) (hnd : n < d) (hp : Nat.Prime (mersenne d)) :
  Prim (2 ^ n) (mersenne d)
```

- `PrimeCollision.first_of_finite` · line 72 · verified · axioms `propext`

```lean
PrimeCollision.first_of_finite {n d : ℕ} (hn : 0 < n) (hd : d ∣ 2 ^ n - n)
  (h : ∀ (k : Fin n), 0 < ↑k → ¬d ∣ 2 ^ ↑k - ↑k) : First n d
```

- `PrimeCollision.mersenne_2203` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.mersenne_2203 : Prim (2 ^ 1277) (mersenne 2203)
```

- `PrimeCollision.mersenne_2281` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.mersenne_2281 : Prim (2 ^ 1277) (mersenne 2281)
```

- `PrimeCollision.two_at_1277` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.two_at_1277 : ∃ p q, p < q ∧ Prim (2 ^ 1277) p ∧ Prim (2 ^ 1277) q
```

- `PrimeCollision.term_mono` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.term_mono : Monotone fun k => 2 ^ k - k
```

- `PrimeCollision.first_large_divisor` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.first_large_divisor {m d : ℕ} (hm : 0 < m) (hd : d ∣ 2 ^ m - m) (hlarge : 2 ^ (m - 1) - (m - 1) < d) :
  First m d
```

- `PrimeCollision.exp_growth` · line 113 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.exp_growth {m : ℕ} (hm : 4 ≤ m) : 4 * m ≤ 2 ^ m
```

- `PrimeCollision.first_half` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.first_half {m : ℕ} (hm : 4 ≤ m) (he : Even m) : First (2 ^ m) (mersenne ((2 ^ m - m) / 2))
```

- `PrimeCollision.first_full` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.first_full {m : ℕ} (hm : 3 ≤ m) : First (2 ^ m) (mersenne (2 ^ m - m))
```

### [`merheader.lean`](lean/merheader.lean)

**verified.**

- `PrimeCollision.pow_congr` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pow_congr {x p : ℕ} (h : p ∣ 2 ^ x - x) : x ≡ 2 ^ x [MOD p]
```

### [`mers.lean`](lean/unverified/mers.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LT ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `before_mersenne` · line 5 · unverified · axioms unavailable

```lean
theorem before_mersenne {r d : ℕ} (hd : 2 ≤ d) (hr : r < d) :
    2^r < mersenne d
```

- `mer_reduce` · line 13 · unverified · axioms unavailable

```lean
theorem mer_reduce (k d : ℕ) : 2^k ≡ 2^(k%d) [MOD mersenne d]
```

- `mer_iff` · line 19 · unverified · axioms unavailable

```lean
theorem mer_iff {d k : ℕ} (hd : 2 ≤ d) (hk : k < mersenne d) :
    mersenne d ∣ 2^k-k ↔ ∃ r : ℕ, 0 < r ∧ r < d ∧ k = 2^r ∧ d ∣ 2^r-r
```

- `First.mersenne_first` · line 42 · unverified · axioms unavailable

```lean
theorem First.mersenne_first {n d : ℕ} (h : First n d) (hnd : n < d) :
    First (2^n) (mersenne d)
```

- `mersenne_primitive` · line 53 · unverified · axioms unavailable

```lean
theorem mersenne_primitive {n d : ℕ} (h : First n d) (hnd : n < d)
    (hp : (mersenne d).Prime) : Prim (2^n) (mersenne d)
```

- `first_of_finite` · line 57 · unverified · axioms unavailable

```lean
theorem first_of_finite {n d : ℕ} (hn : 0 < n) (hd : d ∣ 2^n-n)
    (h : ∀ k : Fin n, 0 < k.val → ¬ d ∣ 2^k.val-k.val) : First n d
```

- `mersenne_2203` · line 63 · unverified · axioms unavailable

```lean
theorem mersenne_2203 : Prim (2^1277) (mersenne 2203)
```

- `mersenne_2281` · line 73 · unverified · axioms unavailable

```lean
theorem mersenne_2281 : Prim (2^1277) (mersenne 2281)
```

- `two_at_1277` · line 80 · unverified · axioms unavailable

```lean
theorem two_at_1277 :
    ∃ p q : ℕ, p < q ∧ Prim (2^1277) p ∧ Prim (2^1277) q
```

- `term_mono` · line 84 · unverified · axioms unavailable

```lean
theorem term_mono : Monotone (fun k : ℕ => 2^k-k)
```

- `first_large_divisor` · line 91 · unverified · axioms unavailable

```lean
theorem first_large_divisor {m d : ℕ} (hm : 0 < m) (hd : d ∣ 2^m-m)
    (hlarge : 2^(m-1)-(m-1) < d) : First m d
```

- `exp_growth` · line 98 · unverified · axioms unavailable

```lean
theorem exp_growth {m : ℕ} (hm : 4 ≤ m) : 4*m ≤ 2^m
```

- `first_half` · line 103 · unverified · axioms unavailable

```lean
theorem first_half {m : ℕ} (hm : 4 ≤ m) (he : Even m) :
    First (2^m) (mersenne ((2^m-m)/2))
```

- `first_full` · line 111 · unverified · axioms unavailable

```lean
theorem first_full {m : ℕ} (hm : 3 ≤ m) :
    First (2^m) (mersenne (2^m-m))
```

### [`mixRun.lean`](lean/mixRun.lean)

**verified.**

- `PrimeCollision.short_relation` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.short_relation {k n T D : ℕ} (hk : D ≤ k) (hkn : k < n) (hD : 0 < D) (hN : n ≤ T * D) :
  ∃ a b e, 0 < a ∧ a ≤ T ∧ 0 < b ∧ b ≤ T ∧ e < D ∧ (a * k = b * n + e ∨ b * n = a * k + e)
```

- `PrimeCollision.shift_ne` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shift_ne {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hbig : (L * T) ^ T < y) (hr : a * x = b * y + e) : x ^ a ≠ 2 ^ e * y ^ b
```

- `PrimeCollision.unshifted_ne` · line 85 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.unshifted_ne {k n a b T : ℕ} (hkn : k < n) (ha : a ≤ T) (hb : 0 < b) (hbig : T ^ T < k)
  (hr : a * k = b * n) : k ^ a ≠ n ^ b
```

- `PrimeCollision.shift_mod` · line 108 · verified · axioms `propext`

```lean
PrimeCollision.shift_mod {p x y a b e : ℕ} (hx : x ≡ 2 ^ x [MOD p]) (hy : y ≡ 2 ^ y [MOD p]) (hr : a * x = b * y + e) :
  x ^ a ≡ 2 ^ e * y ^ b [MOD p]
```

- `PrimeCollision.pow_congr` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.pow_congr {x p : ℕ} (h : p ∣ 2 ^ x - x) : x ≡ 2 ^ x [MOD p]
```

- `PrimeCollision.shared_bound` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.shared_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.primitive_of_large` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_large {n p D T L : ℕ} (hp : Nat.Prime p) (hpn : p ∣ 2 ^ n - n) (hL : 0 < L)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D) (hpD : 2 ^ D * n ^ T < p) : Prim n p
```

- `PrimeCollision.many_factors` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.many_factors {n D T L : ℕ} (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : (L * T) ^ T < D)
  (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ (2 ^ D * n ^ T) ^ (2 ^ n - n).primeFactorsList.length
```

- `PrimeCollision.primitive_of_few` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_of_few {n D T L r : ℕ} (hn : 0 < n) (hL : 0 < L) (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : (L * T) ^ T < D) (hr : (2 ^ n - n).primeFactorsList.length ≤ r) (hsize : (D + L * T) * r + 1 < n) :
  ∃ p, Prim n p
```

- `PrimeCollision.power_ratio_step` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio_step {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) : (m + 1) ^ k < k * m ^ k
```

- `PrimeCollision.power_ratio` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.power_ratio {k n : ℕ} (hk : 3 ≤ k) (hkn : k < n) : n ^ k < k ^ n
```

- `PrimeCollision.negative_shift_ne` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.negative_shift_ne {k n a b e : ℕ} (hk : 3 ≤ k) (hkn : k < n) (hb : 0 < b) (hr : b * n = a * k + e) :
  n ^ b ≠ 2 ^ e * k ^ a
```

- `PrimeCollision.flat_factor_ne` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.flat_factor_ne {n k a b e q : ℕ} (hk : 0 < k) (hkn : k < n) (hb : 0 < b) (hq : ¬q ∣ 2)
  (hq1 : n.factorization q = 1) (hr : a * k = b * n + e) : k ^ a ≠ 2 ^ e * n ^ b
```

- `PrimeCollision.radical_bound` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.radical_bound {x y a b e L T : ℕ} (hx : x ≤ 2 ^ L) (hy : 0 < y) (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
  (hr : a * x = b * y + e) (ha0 : 0 < a) (h : x ^ a = 2 ^ e * y ^ b) : ∏ p ∈ y.primeFactors, p ≤ L * T
```

- `PrimeCollision.refined_bound` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.refined_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hlog : n ≤ 2 ^ L) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hgood : L * T < ∏ q ∈ n.primeFactors, q ∨ ∃ q, ¬q ∣ 2 ∧ n.factorization q = 1) : p ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.lift_shared` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.lift_shared {p k n a b e v : ℕ} (hp : Nat.Prime p) (hkp : k < p) (hk : 0 < k) (ha : 0 < a) (hap : a < p)
  (hd : p ∣ 2 ^ k - k) (hn : p ^ v ∣ 2 ^ n - n) (hr : a * k = b * n + e) (he : k ^ a = 2 ^ e * n ^ b) :
  p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.normalize_relation` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.normalize_relation {n k q : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n) :
  have t := k.factorization q;
  have l := n.factorization q;
  0 < t ∧ t < l ∧ ∃ h, 0 < h ∧ l * k = t * n + h ∧ k ^ l = 2 ^ h * n ^ t
```

- `PrimeCollision.related_size` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_size {n k q L u : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
  (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u) (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) :
  k.factorization q < u ∧ 2 * u * k ≤ n
```

- `PrimeCollision.ratio_strict` · line 467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ratio_strict {k j : ℕ} (hk : 2 ≤ k) (hkj : k < j) : j * 2 ^ k < k * 2 ^ j
```

- `PrimeCollision.related_unique` · line 478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_unique {n k j q : ℕ} (hr : Related n k) (hs : Related n j) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (ht : k.factorization q = j.factorization q) : k = j
```

- `PrimeCollision.no_power_two` · line 501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_power_two {n k p D T : ℕ} (hr : Related n k) (hp : 2 ^ D * n ^ T < p) (hkn : D ≤ k) (hN : n ≤ T * D)
  (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n) (hpow : ∃ j, n = 2 ^ j) : False
```

- `PrimeCollision.large_prime_structure` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.large_prime_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k)
  (hpn : p ∣ 2 ^ n - n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hp : Nat.Prime p) (hTn : T ≤ n) (hlarge : 2 ^ D * n ^ T < p) :
  (¬∃ j, n = 2 ^ j) ∧ Related n k ∧ ∀ (v : ℕ), p ^ v ∣ 2 ^ n - n → p ^ v ∣ 2 ^ k - k
```

- `PrimeCollision.related_sum` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum {n L u : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) :
  2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.cover_estimate` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_estimate {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * B ^ smallCount m B
```

- `PrimeCollision.small_prime_mass` · line 634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass {n L u D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hu : L ^ 2 < 2 ^ u)
  (hbig : (L ^ 2) ^ (4 * u) < n) (hlarge : 4 * u * L ^ 2 < n) (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n)
  (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.related_data` · line 663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_data {n k q L : ℕ} (hr : Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
  (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) :
  2 * k ≤ n ∧
    L ^ 2 < 2 ^ k.factorization 2 ∧
      ∃ t h,
        0 < t ∧
          t ≤ n.factorization q ∧ h ≤ L ^ 2 ∧ n.factorization q * k = t * n + h ∧ k ^ n.factorization q = 2 ^ h * n ^ t
```

- `PrimeCollision.small_diff_eq` · line 743 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.small_diff_eq {x y b : ℕ} (hx : b ∣ x) (hy : b ∣ y) (h1 : x < y + b) (h2 : y < x + b) : x = y
```

- `PrimeCollision.related_eq` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_eq {n k j q L : ℕ} (hr : Related n k) (hs : Related n j) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2)
  (hd : q ∣ n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) : k = j
```

- `PrimeCollision.related_sum_sharp` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.related_sum_sharp {n L : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L)
  (hbig : L ^ 5 < n) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.small_prime_mass_sharp` · line 816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_prime_mass_sharp {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) :
  2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.small_count_lower` · line 846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.small_count_lower {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) :
  n ≤ n / 2 + (D + L * T) * smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.checkUp_spec` · line 891 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.checkUp_spec {f : ℕ → Bool} {m i : ℕ} (h : checkUp f m = true) (hi : 0 < i) (hle : i ≤ m) : f i = true
```

- `PrimeCollision.checked_ne` · line 901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.checked_ne (hc : okRelations = true) {l t i j h A k n : ℕ} (hl : l ≤ 15) (ht : 0 < t) (ht5 : t ≤ 5)
  (htl : t < l) (hi : 0 < i) (hi24 : i ≤ 24) (hj : j ≤ 24) (hh : h = l * i - t * j) (hb : 3 ^ t ≤ h)
  (hd : 2 ^ min i j ∣ h) (ha : 1 < A) (had : A ∣ h) (hk : k = 2 ^ i * A) (hk3 : 3 ≤ k) (hkn : k < n)
  (hr : l * k = t * n + h) : k ^ l ≠ 2 ^ h * n ^ t
```

- `PrimeCollision.factor_bound` · line 926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.factor_bound {n q L : ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hb : n ≤ q ^ L) : n.factorization q ≤ L
```

- `PrimeCollision.no_small_relation` · line 931 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.no_small_relation (hc : okRelations = true) {n k q : ℕ} (hr : Related n k) (hq : Nat.Prime q)
  (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hN : n ≤ 2 ^ 24) : False
```

- `PrimeCollision.log_fifth_estimate` · line 1000 · verified · axioms `Quot.sound`, `propext`

```lean
PrimeCollision.log_fifth_estimate {d : ℕ} (hd : 24 ≤ d) : (d + 1) ^ 5 < 2 ^ d
```

- `PrimeCollision.sum_bound` · line 1010 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.sum_bound (hc : okRelations = true) {n : ℕ} (hn : 0 < n) (hpow : ¬∃ j, n = 2 ^ j) {s : Finset ℕ}
  (hs : ∀ k ∈ s, Related n k) : 2 * ∑ k ∈ s, k ≤ n
```

- `PrimeCollision.uniform_mass` · line 1029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_mass (hc : okRelations = true) {n D T : ℕ} (hn : 0 < n) (hN : n ≤ T * D) (hD : 3 ≤ D)
  (hT : T ≤ n) (h : ¬∃ p, Prim n p) : 2 ^ n - n ≤ 2 ^ (n / 2) * (2 ^ D * n ^ T) ^ smallCount (2 ^ n - n) (2 ^ D * n ^ T)
```

- `PrimeCollision.uniform_count` · line 1057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.uniform_count (hc : okRelations = true) {n L D T : ℕ} (hn : 0 < n) (hL : n ≤ 2 ^ L) (hN : n ≤ T * D)
  (hD : 3 ≤ D) (hT : T ≤ n) (h : ¬∃ p, Prim n p) : n ≤ n / 2 + (D + L * T) * smallCount (2 ^ n - n) (2 ^ D * n ^ T) + 1
```

- `PrimeCollision.cover_part` · line 1083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.cover_part {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
  (h : ∀ (p v : ℕ), Nat.Prime p → B < p → p ∣ m → p ^ v ∣ m → p ^ v ∣ A) : m ≤ A * smallPart m B
```

32 more declarations are in [`mixRun.lean`](lean/mixRun.lean).

### [`mixed.lean`](lean/unverified/mixed.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ 0
> numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
>   ℕ
> due to the absence of the instance above
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `part_eq` · line 2 · unverified · axioms unavailable

```lean
theorem part_eq (B z : ℕ) (hz : z ≠ 0) : smallPart z B = qPart B.primesLE z
```

- `split_part` · line 17 · unverified · axioms unavailable

```lean
theorem split_part {m n B : ℕ} (hB : 2*4^m ≤ B) :
    smallPart (2^n-n) B =
    qPart (medium m n B) (2^n-n) * qPart (2*4^m).primesLE (2^n-n)
```

- `medium_necessary` · line 33 · unverified · axioms unavailable

```lean
theorem medium_necessary (hc : okRelations = true)
    {m n D T : ℕ} (hm : 0 < m) (hx : 4^m ≤ n ∧ n < 2*4^m)
    (hlight : n ∉ heavy m) (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (hnp : ¬∃ p, Prim n p) :
    2^(4^(m-1)-1) ≤ qPart (medium m n (2^D*n^T)) (2^n-n) ∧
    ∀ p ∈ medium m n (2^D*n^T), ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k
```

- `pi_bound` · line 71 · unverified · axioms unavailable

```lean
theorem pi_bound (m : ℕ) : m * (2*4^m).primeCounting ≤ 5*4^m
```

- `heavy_sparse` · line 93 · unverified · axioms unavailable

```lean
theorem heavy_sparse {m : ℕ} (hm : 0 < m) : m * (heavy m).card ≤ 6480*4^m
```

### [`modApi.lean`](lean/modApi.lean)

**verified (not standalone, imports `rbound.lean`).**

- `PrimeCollision.modulus_structure` · line 3 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.modulus_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2 ^ k - k) (hpn : p ∣ 2 ^ n - n)
  (hN : n ≤ T * D) (hD : 3 ≤ D) (hlarge : 2 ^ D * n ^ T < p) : (¬∃ j, n = 2 ^ j) ∧ PrimeCollision.Related n k
```

### [`normalize.lean`](lean/normalize.lean)

**verified (not standalone, imports `pairSize.lean`, `single.lean`).**

- `PrimeCollision.PairGrid.split_two` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.split_two (n : ℕ) : 2 ^ n.factorization 2 * PrimeCollision.PairGrid.rest n = n
```

- `PrimeCollision.PairGrid.rest_le` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.rest_le (n : ℕ) : PrimeCollision.PairGrid.rest n ≤ n
```

- `PrimeCollision.PairGrid.rest_pos` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.rest_pos {n : ℕ} (hn : 0 < n) : 0 < PrimeCollision.PairGrid.rest n
```

- `PrimeCollision.PairGrid.two_lt` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.two_lt {n : ℕ} (hn : 0 < n) : n.factorization 2 < n
```

- `PrimeCollision.PairGrid.split_sub` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.split_sub {n : ℕ} (hn : 0 < n) :
  2 ^ n - n = 2 ^ n.factorization 2 * (2 ^ PrimeCollision.PairGrid.shift n - PrimeCollision.PairGrid.rest n)
```

- `PrimeCollision.PairGrid.rest_lt` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.rest_lt {n : ℕ} (hn : 0 < n) :
  PrimeCollision.PairGrid.rest n < 2 ^ PrimeCollision.PairGrid.shift n
```

- `PrimeCollision.PairGrid.rest_coprime` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.rest_coprime {n : ℕ} (hn : 0 < n) :
  Nat.Coprime 2 (2 ^ PrimeCollision.PairGrid.shift n - PrimeCollision.PairGrid.rest n)
```

- `PrimeCollision.PairGrid.sub_factor_two` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.sub_factor_two {n : ℕ} (hn : 0 < n) : (2 ^ n - n).factorization 2 = n.factorization 2
```

- `PrimeCollision.PairGrid.prime_odd` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.prime_odd {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) : Nat.Coprime 2 p
```

- `PrimeCollision.PairGrid.odd_split` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.odd_split {p q z : ℕ} (hz : 0 < z) (hpq : p ≠ q) (he : z.primeFactors.erase 2 = {p, q}) :
  z = 2 ^ z.factorization 2 * (p ^ z.factorization p * q ^ z.factorization q)
```

- `PrimeCollision.PairGrid.reduced` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.reduced {n k t l h : ℕ} (hn : 0 < n) (he : l * k = t * n + h) (hpow : k ^ l = 2 ^ h * n ^ t) :
  l * PrimeCollision.PairGrid.shift k = t * PrimeCollision.PairGrid.shift n ∧
    PrimeCollision.PairGrid.rest k ^ l = PrimeCollision.PairGrid.rest n ^ t
```

- `PrimeCollision.PairGrid.common_base` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.common_base {L t l N M E F : ℕ} (ht : 0 < t) (htl : t < l) (hL : l ≤ L) (h : l * M = t * N)
  (he : F ^ l = E ^ t) : ∃ g C d e, 0 < e ∧ e < d ∧ d ≤ L ∧ d.Coprime e ∧ N = g * d ∧ M = g * e ∧ E = C ^ d ∧ F = C ^ e
```

- `PrimeCollision.PairGrid.common_divisor` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.common_divisor {d e A B R : ℕ} (hA : A.Coprime R) (hle : B ≤ A) (hc : d.Coprime e)
  (hd : R ∣ A ^ d - B ^ d) (he : R ∣ A ^ e - B ^ e) : R ∣ A - B
```

- `PrimeCollision.PairGrid.quotient_power` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.quotient_power {d e p v A B R : ℕ} (hp : Nat.Prime p) (hc : A.Coprime R) (hle : B < A)
  (hde : d.Coprime e) (he : R ∣ A ^ e - B ^ e) (h : A ^ d - B ^ d = p ^ v * R) (hr : 0 < R) :
  ∃ j ≤ v, (A - B) * p ^ j = A ^ d - B ^ d
```

- `PrimeCollision.PairGrid.normalized_relation` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.normalized_relation {n k L : ℕ} (hr : PrimeCollision.Related n k) (hpow : ¬∃ j, n = 2 ^ j)
  (hn : n ≤ 2 ^ L) : ∃ t l h, 0 < t ∧ t < l ∧ l ≤ L ∧ 0 < h ∧ l * k = t * n + h ∧ k ^ l = 2 ^ h * n ^ t
```

- `PrimeCollision.PairGrid.exception_power` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.PairGrid.exception_power {n k L p q v w : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hq2 : q ≠ 2)
  (hn : n ≤ 2 ^ L) (hr : PrimeCollision.Related n k) (hpow : ¬∃ j, n = 2 ^ j)
  (h : 2 ^ PrimeCollision.PairGrid.shift n - PrimeCollision.PairGrid.rest n = p ^ v * q ^ w) (hd : q ^ w ∣ 2 ^ k - k) :
  ∃ g C d j,
    2 ≤ d ∧
      d ≤ L ∧
        PrimeCollision.PairGrid.shift n = g * d ∧
          PrimeCollision.PairGrid.rest n = C ^ d ∧
            C < 2 ^ g ∧
              j ≤ v ∧ (2 ^ g - C) * p ^ j = 2 ^ PrimeCollision.PairGrid.shift n - PrimeCollision.PairGrid.rest n
```

### [`oddApi.lean`](lean/oddApi.lean)

**verified (not standalone, imports `cube.lean`).**

- `PrimeCollision.odd_witness` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.odd_witness {n : ℕ} (hn : 0 < n) (h : ¬∃ j, n = 2 ^ j) : ∃ q, Nat.Prime q ∧ ¬q ∣ 2 ∧ q ∣ n
```

- `PrimeCollision.odd_bounds` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.odd_bounds {n k q L : ℕ} (hr : PrimeCollision.Related n k) (hq : Nat.Prime q) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
  (hL : n ≤ 2 ^ L) (hL2 : 2 ≤ L) (hbig : L ^ 5 < n) :
  have t := k.factorization q;
  have l := n.factorization q;
  0 < t ∧
    t < l ∧
      l ≤ L ∧
        PrimeCollision.oddPart k ≤ L ^ 2 ∧
          L ^ 3 < PrimeCollision.oddPart n ∧ ∃ h ≤ L ^ 2, l * k = t * n + h ∧ k ^ l = 2 ^ h * n ^ t
```

### [`offset.lean`](lean/offset.lean)

**verified (not standalone, imports `weight.lean`).**

- `PrimeCollision.Plane.offset_line` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.Plane.offset_line {U : Type} {T S D M N : ℕ} [Fintype U] (hsz : PrimeCollision.Plane.Sizes S T D M N)
  (x z y : U → ℕ) (θ μ γ : ℝ) (hx : ∀ (i : U), x i ≤ M) (hz : ∀ (i : U), z i ≤ N) (hy : Function.Injective y)
  (hp : ∀ (i : U), 0 < y i) (hr : ∀ (i : U), 0 ≤ γ + PrimeCollision.Plane.rate θ μ x z i)
  (hb :
    ∀ (i : U) (s : Fin S),
      Real.exp (↑↑s * (γ + PrimeCollision.Plane.rate θ μ x z i + (γ + PrimeCollision.Plane.rate θ μ x z i))) ≤ 2 ^ D)
  (hg :
    ∀ (i j : U) (s : Fin S),
      PrimeCollision.RealGrid.Good D (y i * y j) (↑s)
        (↑↑s * (γ + PrimeCollision.Plane.rate θ μ x z i + (γ + PrimeCollision.Plane.rate θ μ x z j))))
  {s : Finset PrimeCollision.Plane.Point} (hs : s ⊆ Finset.image (PrimeCollision.Plane.point x z) Finset.univ)
  (ha : PrimeCollision.Plane.Aligned s) (hbig : S * T < s.card) : False
```

- `PrimeCollision.Plane.offset_contra` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.Plane.offset_contra {U : Type} {T S D M N : ℕ} [Fintype U] (hsz : PrimeCollision.Plane.Sizes S T D M N)
  (x z y : U → ℕ) (a b : Fin S → ℕ) (θ μ γ : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ θ) (hu : 0 ≤ μ) (hx : ∀ (i : U), x i ≤ M)
  (hz : ∀ (i : U), z i ≤ N) (ha : ∀ (i : U) (j : Fin S), z i + a j ≤ N) (hy : Function.Injective y)
  (hp : ∀ (i : U), 0 < y i) (hb : ∀ (i : Fin S), 0 < b i) (hbi : Function.Injective b)
  (hG : ∀ (s : Fin S), Real.exp (↑↑s * (γ + γ)) ≤ 2 ^ D) (hU : ∀ (s : Fin S), Real.exp (↑↑s * θ * ↑M) ≤ 2 ^ D)
  (hV : ∀ (s : Fin S), Real.exp (↑↑s * μ * ↑N) ≤ 2 ^ D)
  (hB :
    ∀ (i : U) (s : Fin S),
      Real.exp (↑↑s * (γ + PrimeCollision.Plane.rate θ μ x z i + (γ + PrimeCollision.Plane.rate θ μ x z i))) ≤ 2 ^ D)
  (hg :
    ∀ (i j : U) (s : Fin S),
      PrimeCollision.RealGrid.Good D (y i * y j) (↑s)
        (↑↑s * (γ + PrimeCollision.Plane.rate θ μ x z i + (γ + PrimeCollision.Plane.rate θ μ x z j))))
  (hg' :
    ∀ (i : U) (j s : Fin S),
      PrimeCollision.RealGrid.Good D (b j * y i) (↑s) (↑↑s * (γ + γ) + (↑↑s * θ * ↑(x i) + ↑↑s * μ * ↑(z i + a j))))
  (hfew :
    (Finset.image PrimeCollision.Plane.delta (Finset.image (PrimeCollision.Plane.point x z) Finset.univ).offDiag).card ≤
      8 * (Finset.image (PrimeCollision.Plane.point x z) Finset.univ).card)
  (hbig : 128 * (4 * (S * T)) ^ 2 ≤ (Finset.image (PrimeCollision.Plane.point x z) Finset.univ).card) : False
```

### [`oldall.lean`](lean/oldall.lean)

**verified (not standalone, imports `modApi.lean`).**

- `PrimeCollision.overlap_limit` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.overlap_limit {n k D T : ℕ} (hn : 2 ^ 1024 ≤ Nat.log 2 n + 1) (hk : 0 < k) (hkn : k < n) (hD : 3 ≤ D)
  (hT : n ≤ T * D) : PrimeCollision.overlap n k ≤ 2 ^ D * n ^ T
```

- `PrimeCollision.primitive_large` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.primitive_large {n D T p : ℕ} (hn : 2 ^ 1024 ≤ Nat.log 2 n + 1) (hp : Nat.Prime p) (hd : p ∣ 2 ^ n - n)
  (hD : 3 ≤ D) (hT : n ≤ T * D) (hl : 2 ^ D * n ^ T < p) : OMA.S_oeis_a242292.Prim n p
```

- `PrimeCollision.root_params` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.root_params {n L : ℕ} (h : PrimeCollision.PairGrid.Large n L) :
  3 ≤ L * PrimeCollision.rootWidth n L ∧
    n ≤ PrimeCollision.rootWidth n L * (L * PrimeCollision.rootWidth n L) ∧
      PrimeCollision.rootWidth n L ≤ n ∧ L * PrimeCollision.rootWidth n L ^ 2 ≤ 4 * n
```

- `PrimeCollision.old_limit` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.old_limit {n k : ℕ} (hn : 2 ^ 1024 ≤ Nat.log 2 n + 1) (hk : 0 < k) (hkn : k < n) :
  have L := Nat.log 2 n + 1;
  PrimeCollision.overlap n k ≤ 2 ^ (2 * L * PrimeCollision.rootWidth n L)
```

### [`oneclass.lean`](lean/oneclass.lean)

**verified (not standalone, imports `rgrid.lean`, `smallpower.lean`).**

- `PrimeCollision.ZeroGrid.delta_at_mul` · line 7 · verified · axioms `propext`

```lean
PrimeCollision.ZeroGrid.delta_at_mul (d r : ℕ) (f : ℕ → ℤ) (x : ℕ) :
  PrimeCollision.ZeroGrid.delta 1 r (fun t => f (d * t)) x = PrimeCollision.ZeroGrid.delta d r f (d * x)
```

- `PrimeCollision.ZeroGrid.poly_class` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.poly_class {T S p w d : ℕ} (hd : ↑p ∣ 2 ^ d - 1) (c : PrimeCollision.ZeroGrid.Coef T S)
  (hi : ∀ x < T + w, ↑p ^ w ∣ PrimeCollision.ZeroGrid.polyVal c (d * x) (2 ^ (d * x))) (x : ℕ) :
  d ∣ x → ↑p ^ w ∣ PrimeCollision.ZeroGrid.polyVal c x (2 ^ x)
```

- `PrimeCollision.ZeroGrid.class_exists` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.class_exists {T S p w d Z : ℕ} (hp : 0 < p) (hd : ↑p ∣ 2 ^ d - 1)
  (hcard : (p ^ w) ^ (T + w) < Z ^ (T * S)) :
  ∃ c,
    c ≠ 0 ∧
      (∀ (i : Fin T × Fin S), (c i).natAbs ≤ Z) ∧
        ∀ (x : ℕ), d ∣ x → ↑p ^ w ∣ PrimeCollision.ZeroGrid.polyVal c x (2 ^ x)
```

- `PrimeCollision.ZeroGrid.class_modulus_bound` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.class_modulus_bound {n p d A J T S Z m w R q : ℕ} (hn : 0 < n) (ha : A * d ≤ n) (hj : J ≤ n)
  (hm : A * J = m * m) (hq : Nat.Prime q) (hqn : q ∣ n) (hq2 : ¬q ∣ 2) (hr : 0 < R) (hp : 0 < p) (hd : ↑p ∣ 2 ^ d - 1)
  (hd' : 0 < d) (hcard : (p ^ w) ^ (T + w) < Z ^ (T * S)) (hbig : (2 * m + R) * (T + R ^ 2 * S) < R * (m * m))
  (h : p ^ w ∣ 2 ^ n - n) : p ^ w ≤ T * S * (Z * ((n ^ 2) ^ T * (2 ^ (A * d) * n ^ J) ^ S))
```

- `PrimeCollision.ZeroGrid.class_size` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.class_size {n p d A J T S Z c : ℕ} (hp : 2 ≤ p) (hc : 0 < c) (hn : n ≤ p ^ c) (_hs : 0 < S)
  (hj : 0 < J) (ht : T = J * S) (hy : 2 ^ (A * d) ≤ p ^ (c * J)) :
  T * S * (Z * ((n ^ 2) ^ T * (2 ^ (A * d) * n ^ J) ^ S)) ≤ Z * p ^ (6 * c * T)
```

- `PrimeCollision.ZeroGrid.class_power` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.class_power {n p d c q b v : ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hqn : q ∣ n) (hq2 : ¬q ∣ 2)
  (hp : 2 ≤ p) (hd : ↑p ∣ 2 ^ d - 1) (hd' : 0 < d) (hc : 0 < c) (hnc : n ≤ p ^ c) (hb : 0 < b)
  (hdb : 2 ^ d ≤ p ^ (c * b ^ 2)) (h : p ^ v ∣ 2 ^ n - n) : v < 36864000 * c ^ 4 * b ^ 2
```

- `PrimeCollision.ZeroGrid.period_sqrt` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.period_sqrt {L : ℕ} (hl : 0 < L) (d : ℕ) : ∃ b, 0 < b ∧ d < L * b ^ 2 ∧ L * b ^ 2 ≤ 4 * (d + L)
```

- `PrimeCollision.ZeroGrid.linear_period` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCollision.ZeroGrid.linear_period {n p d c v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2 ^ L) (hp : Nat.Prime p)
  (hp2 : p ≠ 2) (hpn : p ≤ n) (hd : p ∣ 2 ^ d - 1) (hd' : 0 < d) (hc : 0 < c) (hpc : 2 ^ L ≤ p ^ c)
  (h : p ^ v ∣ 2 ^ n - n) : p ^ v ≤ 2 ^ (147456000 * c ^ 4 * (d + L))
```

### [`pair.lean`](lean/unverified/pair.lean)

**unverified — fails.**

First error

> Details omitted by the publication scan.

33 declarations are in [`pair.lean`](lean/unverified/pair.lean).

### [`pairApi.lean`](lean/unverified/pairApi.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.factorization_sub_of_not_dvd`

No named theorems or lemmas found.

### [`pairRun.lean`](lean/pairRun.lean)

**verified.**

118 declarations are in [`pairRun.lean`](lean/pairRun.lean).

### [`pairSize.lean`](lean/pairSize.lean)

**verified (not standalone, imports `box.lean`).**

6 declarations are in [`pairSize.lean`](lean/pairSize.lean).

### [`paramApi.lean`](lean/unverified/paramApi.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.nthRoot_le`

No named theorems or lemmas found.

### [`partial.lean`](lean/unverified/partial.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a242292`

31 declarations are in [`partial.lean`](lean/unverified/partial.lean).

### [`peak.lean`](lean/unverified/peak.lean)

**unverified — fails.**

First error

> Details omitted by the publication scan.

19 declarations are in [`peak.lean`](lean/unverified/peak.lean).

### [`peakOrig.lean`](lean/unverified/peakOrig.lean)

**unverified — fails.**

First error

> Details omitted by the publication scan.

15 declarations are in [`peakOrig.lean`](lean/unverified/peakOrig.lean).

### [`peakRun.lean`](lean/peakRun.lean)

**verified.**

114 declarations are in [`peakRun.lean`](lean/peakRun.lean).

### [`peakTwo.lean`](lean/peakTwo.lean)

**verified (not standalone, imports `goodApi.lean`).**

9 declarations are in [`peakTwo.lean`](lean/peakTwo.lean).

### [`perfect.lean`](lean/perfect.lean)

**verified (not standalone, imports `rect.lean`).**

6 declarations are in [`perfect.lean`](lean/perfect.lean).

### [`plane.lean`](lean/plane.lean)

**verified (not standalone, imports `bivar.lean`, `vdm.lean`).**

16 declarations are in [`plane.lean`](lean/plane.lean).

### [`planeCount.lean`](lean/planeCount.lean)

**verified (not standalone, imports `plane.lean`).**

11 declarations are in [`planeCount.lean`](lean/planeCount.lean).

### [`planePoly.lean`](lean/planePoly.lean)

**verified (not standalone, imports `linePoly.lean`, `shear.lean`, `smallpower.lean`).**

13 declarations are in [`planePoly.lean`](lean/planePoly.lean).

### [`precise.lean`](lean/precise.lean)

**verified (not standalone, imports `offset.lean`).**

1 declarations are in [`precise.lean`](lean/precise.lean).

### [`primeRun.lean`](lean/primeRun.lean)

**verified.**

6 declarations are in [`primeRun.lean`](lean/primeRun.lean).

### [`primeTest.lean`](lean/unverified/primeTest.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ 0
> numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
>   ℕ
> due to the absence of the instance above
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

5 declarations are in [`primeTest.lean`](lean/unverified/primeTest.lean).

### [`provefast.lean`](lean/provefast.lean)

**verified.**

6 declarations are in [`provefast.lean`](lean/provefast.lean).

### [`quickAll.lean`](lean/quickAll.lean)

**verified.**

477 declarations are in [`quickAll.lean`](lean/quickAll.lean).

### [`quot.lean`](lean/quot.lean)

**verified (not standalone, imports `normalize.lean`).**

12 declarations are in [`quot.lean`](lean/quot.lean).

### [`r2assembly.lean`](lean/unverified/r2assembly.lean)

**unverified — fails.**

First error

> 20-minute limit reached

622 declarations are in [`r2assembly.lean`](lean/unverified/r2assembly.lean).

### [`r2base.lean`](lean/unverified/r2base.lean)

**unverified — fails.**

First error

> 20-minute limit reached

357 declarations are in [`r2base.lean`](lean/unverified/r2base.lean).

### [`r2body.lean`](lean/unverified/r2body.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a242292`

119 declarations are in [`r2body.lean`](lean/unverified/r2body.lean).

### [`r2post.lean`](lean/unverified/r2post.lean)

**unverified — fails.**

First error

> unknown namespace `Finset`

165 declarations are in [`r2post.lean`](lean/unverified/r2post.lean).

### [`r2test.lean`](lean/r2test.lean)

**verified.**

477 declarations are in [`r2test.lean`](lean/r2test.lean).

### [`r2wide.lean`](lean/unverified/r2wide.lean)

**unverified — fails.**

First error

> 20-minute limit reached

522 declarations are in [`r2wide.lean`](lean/unverified/r2wide.lean).

### [`rank.lean`](lean/rank.lean)

**verified (not standalone, imports `encode.lean`).**

4 declarations are in [`rank.lean`](lean/rank.lean).

### [`rational.lean`](lean/rational.lean)

**verified (not standalone, imports `collide.lean`).**

12 declarations are in [`rational.lean`](lean/rational.lean).

### [`rbound.lean`](lean/rbound.lean)

**verified (not standalone, imports `oddApi.lean`).**

9 declarations are in [`rbound.lean`](lean/rbound.lean).

### [`realPair.lean`](lean/realPair.lean)

**verified (not standalone, imports `planePoly.lean`).**

11 declarations are in [`realPair.lean`](lean/realPair.lean).

### [`reapi.lean`](lean/unverified/reapi.lean)

**unverified — fails.**

First error

> Unknown constant `Real.hasSum_pow_div_factorial`

No named theorems or lemmas found.

### [`rect.lean`](lean/rect.lean)

**verified (not standalone, imports `encode.lean`, `smallpower.lean`).**

10 declarations are in [`rect.lean`](lean/rect.lean).

### [`relatedCheck.lean`](lean/unverified/relatedCheck.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ 0
> numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
>   ℕ
> due to the absence of the instance above
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

1 declarations are in [`relatedCheck.lean`](lean/unverified/relatedCheck.lean).

### [`rgrid.lean`](lean/rgrid.lean)

**verified (not standalone, imports `bivar.lean`).**

10 declarations are in [`rgrid.lean`](lean/rgrid.lean).

### [`round1.lean`](lean/unverified/round1.lean)

**unverified — fails.**

First error

> 20-minute limit reached

238 declarations are in [`round1.lean`](lean/unverified/round1.lean).

### [`round2.lean`](lean/unverified/round2.lean)

**unverified — fails.**

First error

> 20-minute limit reached

622 declarations are in [`round2.lean`](lean/unverified/round2.lean).

### [`run.lean`](lean/run.lean)

**verified.**

31 declarations are in [`run.lean`](lean/run.lean).

### [`runExample2.lean`](lean/runExample2.lean)

**verified.**

4 declarations are in [`runExample2.lean`](lean/runExample2.lean).

### [`runcheck.lean`](lean/runcheck.lean)

**verified.**

1 declarations are in [`runcheck.lean`](lean/runcheck.lean).

### [`rungap.lean`](lean/rungap.lean)

**verified.**

35 declarations are in [`rungap.lean`](lean/rungap.lean).

### [`Salvage.lean`](lean/unverified/Salvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

622 declarations are in [`Salvage.lean`](lean/unverified/Salvage.lean).

### [`scan.lean`](lean/unverified/scan.lean)

**unverified — fails.**

First error

> 20-minute limit reached

No named theorems or lemmas found.

### [`shear.lean`](lean/shear.lean)

**verified (not standalone, imports `planeCount.lean`).**

5 declarations are in [`shear.lean`](lean/shear.lean).

### [`single.lean`](lean/single.lean)

**verified (not standalone, imports `count2.lean`, `perfect.lean`).**

6 declarations are in [`single.lean`](lean/single.lean).

### [`smallpower.lean`](lean/smallpower.lean)

**verified (not standalone, imports `bivar.lean`, `fdiff.lean`).**

15 declarations are in [`smallpower.lean`](lean/smallpower.lean).

### [`sourceAPI.lean`](lean/unverified/sourceAPI.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.squarefree_prod_primeFactors`

No named theorems or lemmas found.

### [`sourceRun.lean`](lean/sourceRun.lean)

**verified.**

56 declarations are in [`sourceRun.lean`](lean/sourceRun.lean).

### [`sources.lean`](lean/unverified/sources.lean)

**unverified — fails.**

First error

> unknown tactic

6 declarations are in [`sources.lean`](lean/unverified/sources.lean).

### [`sparse.lean`](lean/unverified/sparse.lean)

**unverified — fails.**

First error

> Invalid field notation: Field projection operates on types of the form `C ...` where C is a constant. The expression
>   n
> has type `ℕ` which does not have the necessary form.

14 declarations are in [`sparse.lean`](lean/unverified/sparse.lean).

### [`sparseInterval.lean`](lean/unverified/sparseInterval.lean)

**unverified — fails.**

First error

> Invalid field notation: Field projection operates on types of the form `C ...` where C is a constant. The expression
>   n
> has type `ℕ` which does not have the necessary form.

7 declarations are in [`sparseInterval.lean`](lean/unverified/sparseInterval.lean).

### [`sparseRun.lean`](lean/sparseRun.lean)

**verified.**

61 declarations are in [`sparseRun.lean`](lean/sparseRun.lean).

### [`specific.lean`](lean/unverified/specific.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a242292`

3 declarations are in [`specific.lean`](lean/unverified/specific.lean).

### [`specificRun.lean`](lean/specificRun.lean)

**verified.**

4 declarations are in [`specificRun.lean`](lean/specificRun.lean).

### [`steep.lean`](lean/steep.lean)

**verified (not standalone, imports `peakTwo.lean`).**

4 declarations are in [`steep.lean`](lean/steep.lean).

### [`testfinite.lean`](lean/testfinite.lean)

**verified.**

4 declarations are in [`testfinite.lean`](lean/testfinite.lean).

### [`twoOdd.lean`](lean/twoOdd.lean)

**verified (not standalone, imports `dominant.lean`).**

1 declarations are in [`twoOdd.lean`](lean/twoOdd.lean).

### [`upper.lean`](lean/unverified/upper.lean)

**unverified — fails.**

First error

> Function expected at
>   fastSweep
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   32769
> 
> Hint: The identifier `fastSweep` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

2 declarations are in [`upper.lean`](lean/unverified/upper.lean).

### [`upperRun.lean`](lean/unverified/upperRun.lean)

**unverified — fails.**

First error

> Tactic `decide` failed. The elaborator is able to reduce the `Decidable` instance, but the kernel fails with:
> 
>   (kernel) the kernel refused a `Nat` numeral because its size exceeds the maximum; increase the LEAN_NAT_MAX_SIZE environment variable to allow it

8 declarations are in [`upperRun.lean`](lean/unverified/upperRun.lean).

### [`vdm.lean`](lean/vdm.lean)

**verified.**

10 declarations are in [`vdm.lean`](lean/vdm.lean).

### [`weight.lean`](lean/weight.lean)

**verified (not standalone, imports `twoOdd.lean`).**

2 declarations are in [`weight.lean`](lean/weight.lean).

### [`wider.lean`](lean/unverified/wider.lean)

**unverified — fails.**

First error

> Invalid field notation: Field projection operates on types of the form `C ...` where C is a constant. The expression
>   n
> has type `ℕ` which does not have the necessary form.

4 declarations are in [`wider.lean`](lean/unverified/wider.lean).

### [`wrap.lean`](lean/unverified/wrap.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LT ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

3 declarations are in [`wrap.lean`](lean/unverified/wrap.lean).

## Beaten and unfiled work

- [`oeis-a242292.lean`](unfiled/oeis-a242292.lean) · unfiled · Proof attempt for A242292: Least prime divisor of 2^n - n which does not divide any 2^k - k with 0 < k < n, or 1 if such a primitive prime divisor of 2^n - n · `type_of% @OMA.S_oeis_a242292.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
