# oeis-a262944

A262944: Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x^4 - y*(y+1)/2 is a square or a pentagonal number.

[Left to Solve](https://lefttosolve.com/p/oeis-a262944) · [OEIS A262944](https://oeis.org/A262944)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T11:39:37Z
- Time spent · 119 min
- Outcome · released (gap)

**Approach.** Verify the finite range by bit masks. Count representations of 8r+1 and 6r+1 by binary quadratic norms for r = n − x⁴. Sieve the fourth-power shifts and use Fourier estimates with local solution counts to bound the exceptional set.

**Where it broke.** QuarticShift.Remaining requires 4 + ∑ correction(n − x⁴) ≤ ∑ gross(n − x⁴) for every Candidate n. The sieve allows each shift to have its own pair of large inert prime divisors of odd exponent. The Fourier bound on the number of candidates is relative to the interval size, so it cannot exclude an isolated exception.

**Salvage.** `QuarticShift.smallNorm`, `QuarticShift.intNorm`, `QuarticShift.normOfRoot`, `QuarticShift.local_iff_norm`, `QuarticShift.parity2`, `QuarticShift.squareRep`, `QuarticShift.squareLocal`, `QuarticShift.squareP`, `QuarticShift.pentIdentity`, `QuarticShift.triIdentity`, `QuarticShift.pentFromOK`, `QuarticShift.orient`, `QuarticShift.sevenPent`, `QuarticShift.sevenP`, `QuarticShift.finitePairs`, `QuarticShift.hitP`, `QuarticShift.twoHits`, `QuarticShift.normMul`, `QuarticShift.normSquare`, `QuarticShift.noBad`, `QuarticShift.normOfNoBad`, `QuarticShift.bad_dvd`, `QuarticShift.bad_residue`, `QuarticShift.twoBad`, `QuarticShift.avoids`, `QuarticShift.avoidSquare`, `QuarticShift.siftClass`, `QuarticShift.siftMany`, `QuarticShift.obstruction`, `QuarticShift.tail_obstruction`, `QuarticShift.doubleShift`, `QuarticShift.doubleLocal`, `QuarticShift.greedy`, `QuarticShift.greedyQuartic`, `QuarticShift.greedySquare`, `QuarticShift.nearDouble`, `QuarticShift.inertBoth`, `QuarticShift.inertBlocks`, `QuarticShift.pentNorm`, `QuarticShift.progressionBlock`, `QuarticShift.avoidFinite`, `QuarticShift.unboundedShift`, `QuarticShift.Binary.base_sound`, `QuarticShift.Binary.first`, `QuarticShift.Binary.second`, `QuarticShift.Binary.realize`, `QuarticShift.Binary.realizeTri`, `QuarticShift.Binary.positive`, `QuarticShift.Binary.multiple`, `QuarticShift.Binary.cert_sound`, `QuarticShift.Binary.checked`, `QuarticShift.Binary.prefixRange`, `QuarticShift.splits3`, `QuarticShift.local3`, `QuarticShift.local2`, `QuarticShift.sectorSigns`, `QuarticShift.sectorPent`, `QuarticShift.goodPair`, `QuarticShift.Density.fibers`, `QuarticShift.Density.vandermonde`, `QuarticShift.Density.fewRoots`, `QuarticShift.Density.rootBound`, `QuarticShift.Density.doubleF`, `QuarticShift.Density.coeffs`, `QuarticShift.Density.cop`, `QuarticShift.Density.heightBounds`, `QuarticShift.Density.collision`, `QuarticShift.Density.collisionLine`, `QuarticShift.Density.extPair`, `QuarticShift.Density.copDiv`, `QuarticShift.Density.divEqual`, `QuarticShift.Density.strip_card`, `QuarticShift.Density.strip_mem`, `QuarticShift.Density.slotInj`, `QuarticShift.Density.heightCount`, `QuarticShift.Density.fixedCount`, `QuarticShift.Density.chunkCount`, `QuarticShift.Density.bandCount`, `QuarticShift.Density.offCount`, `QuarticShift.Density.diagCount`, `QuarticShift.Density.collisionCount`, `QuarticShift.Density.imageSquare`, `QuarticShift.Density.boxLower`, `QuarticShift.Density.boxUpper`, `QuarticShift.Density.manyDouble`, `QuarticShift.Progressions.Rcongr`, `QuarticShift.Progressions.primeStart`, `QuarticShift.Progressions.correction`, `QuarticShift.Progressions.liftOne`, `QuarticShift.Progressions.primePower`, `QuarticShift.Progressions.allModuli`, `QuarticShift.Progressions.rotateDouble`, `QuarticShift.Progressions.rotateMod`, `QuarticShift.Progressions.rotatedBound`, `QuarticShift.Progressions.residueDouble`, `QuarticShift.Progressions.frequentDouble`, `QuarticShift.Sieve.primorialDiv`, `QuarticShift.Sieve.logSum`, `QuarticShift.Sieve.sumWeights`, `QuarticShift.Sieve.rate_pos`, `QuarticShift.Sieve.width_le`, `QuarticShift.Sieve.width_ge`, `QuarticShift.Sieve.tBound`, `QuarticShift.Sieve.admissible`, `QuarticShift.Sieve.half`, `QuarticShift.Sieve.largeFactor`, `QuarticShift.Sieve.vPos`, `QuarticShift.Sieve.tPos`, `QuarticShift.Sieve.compareV`, `QuarticShift.Sieve.restrictApprox`, `QuarticShift.Sieve.siftDiff`, `QuarticShift.Sieve.estimateTwo`, `QuarticShift.Sieve.estimateSmall`, `QuarticShift.Sieve.estimateStart`, `QuarticShift.Sieve.combine`, `QuarticShift.Sieve.estimateStep`, `QuarticShift.Sieve.ceiling`, `QuarticShift.Sieve.positive`, `QuarticShift.Sieve.combineCongr`, `QuarticShift.Sieve.residueError`, `QuarticShift.Sieve.tupleError`, `QuarticShift.Sieve.approximation`, `QuarticShift.Sieve.avoidSet`, `QuarticShift.Sieve.quarticCard`, `QuarticShift.Sieve.quarticMem`, `QuarticShift.Sieve.roughProgression`, `QuarticShift.Sieve.relative`, `QuarticShift.Sieve.extraCost`, `QuarticShift.Sieve.avoidMore`, `QuarticShift.Sieve.roughExtra`, `QuarticShift.Sieve.fiveTable`, `QuarticShift.Sieve.atFive`, `QuarticShift.Sieve.atSeven`, `QuarticShift.Sieve.atOther`, `QuarticShift.Sieve.baseChoice`, `QuarticShift.Sieve.stepProd`, `QuarticShift.Sieve.stepNZ`, `QuarticShift.Sieve.baseProg`, `QuarticShift.Sieve.quarticSize`, `QuarticShift.Sieve.quarticContains`, `QuarticShift.Sieve.bothSize`, `QuarticShift.Sieve.roughBoth`, `QuarticShift.Sieve.pairedSelection`, `QuarticShift.Sieve.nineteen`, `QuarticShift.Sieve.jointFromBase`, `QuarticShift.Sieve.twoJoint`, `QuarticShift.Sieve.memFlaws`, `QuarticShift.Sieve.cardDefects`, `QuarticShift.Sieve.defectsBound`, `QuarticShift.Sieve.stripFlaws`, `QuarticShift.Sieve.factorsParity`, `QuarticShift.Sieve.even2`, `QuarticShift.Sieve.bad3residue`, `QuarticShift.Sieve.even3`, `QuarticShift.Sieve.separate`, `QuarticShift.Sieve.zeroFlaws`, `QuarticShift.Sieve.sevenClear`, `QuarticShift.Sieve.narrowJoint`, `QuarticShift.Sieve.narrowObstruction`, `QuarticShift.Sieve.stripBlock`, `QuarticShift.Sieve.fromStrip`, `QuarticShift.Sieve.twoRough`, `QuarticShift.Sieve.memTrouble`, `QuarticShift.Sieve.cardCost`, `QuarticShift.Sieve.costBound`, `QuarticShift.Sieve.splitTrouble`, `QuarticShift.Sieve.selected`, `QuarticShift.Sieve.gapOfMiss`, `QuarticShift.Sieve.newGap`, `QuarticShift.Sieve.disjointGaps`, `QuarticShift.Waves.closeTwo`, `QuarticShift.Waves.firstDenom`, `QuarticShift.Waves.minimalGap`, `QuarticShift.Waves.integerCount`, `QuarticShift.Waves.concentration`, `QuarticShift.Waves.phase_add`, `QuarticShift.Waves.phase_norm`, `QuarticShift.Waves.phase_int`, `QuarticShift.Waves.phase_neg`, `QuarticShift.Waves.phase_sub`, `QuarticShift.Waves.waveBound`, `QuarticShift.Waves.phaseLower`, `QuarticShift.Waves.linearBound`, `QuarticShift.Waves.triangleSum`, `QuarticShift.Waves.scale_pos`, `QuarticShift.Waves.levelBound`, `QuarticShift.Waves.largeLevel`, `QuarticShift.Waves.Near.mono`, `QuarticShift.Waves.quadraticInverse`, `QuarticShift.Waves.commonDenom`, `QuarticShift.Waves.liftArc`, `QuarticShift.Waves.manyDiff`, `QuarticShift.Waves.boost_ge`, `QuarticShift.Waves.quarticInverse`, `QuarticShift.Waves.arcPiece`, `QuarticShift.Waves.arcCount`, `QuarticShift.Waves.amp_mem`, `QuarticShift.Waves.amp_big`, `QuarticShift.Waves.scaleSmall`, `QuarticShift.Waves.qlevel`, `QuarticShift.Waves.Arc.increase`, `QuarticShift.Waves.quarticArc`, `QuarticShift.Waves.quarticCount`, `QuarticShift.Waves.quadraticArc`, `QuarticShift.Waves.quadraticCount`, `QuarticShift.Waves.layerMajor`, `QuarticShift.Waves.fourthCancel`, `QuarticShift.Waves.fourConst`, `QuarticShift.Waves.massConst`, `QuarticShift.Waves.fourthSmall`, `QuarticShift.Waves.polyScale`, `QuarticShift.Waves.massNonneg`, `QuarticShift.Waves.massBand`, `QuarticShift.Waves.massLe`, `QuarticShift.Waves.massTail`, `QuarticShift.Waves.massTotal`, `QuarticShift.Waves.phaseSmall`, `QuarticShift.Waves.shiftBound`, `QuarticShift.Waves.phaseScale`, `QuarticShift.Waves.nontrivial`, `QuarticShift.Waves.gridChar`, `QuarticShift.Waves.specParseval`, `QuarticShift.Waves.seriesFactor`, `QuarticShift.Waves.seriesNorm`, `QuarticShift.Waves.valueBound`, `QuarticShift.Waves.visitsEq`, `QuarticShift.Waves.visitsDiff`, `QuarticShift.Waves.shiftSize`, `QuarticShift.Waves.visitsBound`, `QuarticShift.Counts.coordBound`, `QuarticShift.Counts.memPts`, `QuarticShift.Counts.rotNorm`, `QuarticShift.Counts.rotRot`, `QuarticShift.Counts.dilInj`, `QuarticShift.Counts.rotInj`, `QuarticShift.Counts.unscale`, `QuarticShift.Counts.memRot`, `QuarticShift.Counts.splitData`, `QuarticShift.Counts.redEq`, `QuarticShift.Counts.preimage`, `QuarticShift.Counts.unionRot`, `QuarticShift.Counts.rotBoth`, `QuarticShift.Counts.commonEmpty`, `QuarticShift.Counts.commonCard`, `QuarticShift.Counts.splitRec`, `QuarticShift.Counts.inertRec`, `QuarticShift.Counts.primePart`, `QuarticShift.Counts.removeFactor`, `QuarticShift.Counts.countOne`, `QuarticShift.Counts.countFormula`, `QuarticShift.Counts.signedNorm`, `QuarticShift.Counts.characteristic`, `QuarticShift.Counts.signedPoint`, `QuarticShift.Counts.memBase`, `QuarticShift.Counts.memSquareY`, `QuarticShift.Counts.memSigns`, `QuarticShift.Counts.cardSigns`, `QuarticShift.Counts.fiberEq`, `QuarticShift.Counts.boundarySize`, `QuarticShift.Counts.fiberSize`, `QuarticShift.Counts.countBase`, `QuarticShift.Counts.squareCount`, `QuarticShift.Counts.modThree`, `QuarticShift.Counts.orientedCount`, `QuarticShift.Counts.orientedEquiv`, `QuarticShift.Counts.pentSound`, `QuarticShift.Counts.recover`, `QuarticShift.Counts.memPentY`, `QuarticShift.Counts.pentInjective`, `QuarticShift.Counts.pentCount`, `QuarticShift.Counts.indexCount`, `QuarticShift.Counts.memIndices`, `QuarticShift.Counts.memPairs`, `QuarticShift.Counts.countSum`, `QuarticShift.Counts.exactCount`, `QuarticShift.Counts.oneIndex`, `QuarticShift.Counts.sqLimit`, `QuarticShift.Counts.oneIfInert`, `QuarticShift.Counts.factorDv`, `QuarticShift.Counts.atMostOneSplit`, `QuarticShift.Counts.allInert`, `QuarticShift.Counts.smallMult`, `QuarticShift.Counts.multPos`, `QuarticShift.Counts.onlyShift`, `QuarticShift.Counts.primitiveSquare`, `QuarticShift.Counts.noInert`, `QuarticShift.Counts.squareMiss`, `QuarticShift.Counts.flipInj`, `QuarticShift.Counts.flipMem`, `QuarticShift.Counts.admitIf`, `QuarticShift.Counts.orientRot`, `QuarticShift.Counts.rotNonneg`, `QuarticShift.Counts.coverFour`, `QuarticShift.Counts.passedSub`, `QuarticShift.Counts.passedBound`, `QuarticShift.Counts.sectorCount`, `QuarticShift.Counts.sectorUnit`, `QuarticShift.Counts.primeSectorCount`, `QuarticShift.Counts.pentLimit`, `QuarticShift.Counts.primeSectorSingle`, `QuarticShift.Boundary.slopeEq`, `QuarticShift.Boundary.bendEq`, `QuarticShift.Boundary.thirdEq`, `QuarticShift.Boundary.slopeBound`, `QuarticShift.Boundary.bendBound`, `QuarticShift.Boundary.thirdInt`, `QuarticShift.Boundary.thirdImpossible`, `QuarticShift.Boundary.fourSmall`, `QuarticShift.Boundary.chunk`, `QuarticShift.Boundary.farEnd`, `QuarticShift.Boundary.highCount`, `QuarticShift.Boundary.sparse`, `QuarticShift.Counts.atEdge`, `QuarticShift.Counts.edgeCard`, `QuarticShift.Counts.positiveBound`, `QuarticShift.Counts.rawCover`, `QuarticShift.Counts.rawPassedSub`, `QuarticShift.Counts.rawPassedBound`, `QuarticShift.Counts.rawSector`, `QuarticShift.Counts.singleWeight`, `QuarticShift.Counts.squareLoss`, `QuarticShift.Counts.totalBound`, `QuarticShift.Counts.sufficient`, `QuarticShift.Counts.guaranteedLe`, `QuarticShift.Counts.lowerLe`, `QuarticShift.of_arithmetic`, `QuarticShift.Counts.squareGuaranteed`, `QuarticShift.LocalMany.startAt`, `QuarticShift.LocalMany.fixedX`, `QuarticShift.LocalMany.unitOfAvoid`, `QuarticShift.LocalMany.readyUnit`, `QuarticShift.LocalMany.rotation`, `QuarticShift.LocalMany.rotateEq`, `QuarticShift.LocalMany.rotateDot`, `QuarticShift.LocalMany.rotateDet`, `QuarticShift.LocalMany.rotationInj`, `QuarticShift.LocalMany.countSolutions`, `QuarticShift.LocalMany.densityLower`, `QuarticShift.LocalMany.rootCount`, `QuarticShift.LocalMany.rootContains`, `QuarticShift.LocalMany.manyAvoid`, `QuarticShift.LocalMany.baseRegular`, `QuarticShift.LocalMany.lengthBig`, `QuarticShift.LocalMany.modulusPos`, `QuarticShift.LocalMany.covers`, `QuarticShift.LocalMany.boundedPrime`, `QuarticShift.LocalMany.solLower`, `QuarticShift.LocalMany.blockLt`, `QuarticShift.LocalMany.blockEq`, `QuarticShift.LocalMany.scaled`, `QuarticShift.LocalMany.room`, `QuarticShift.LocalMany.inWindow`, `QuarticShift.LocalMany.lastWindow`, `QuarticShift.LocalMany.getHit`, `QuarticShift.LocalMany.hitsLower`, `QuarticShift.LocalMany.compareHits`, `QuarticShift.LocalMany.zeroValues`, `QuarticShift.LocalMany.visitsUpper`, `QuarticShift.LocalMany.hitWeight`, `QuarticShift.LocalMany.exceptionalBound`, `QuarticShift.LocalMany.blocks`, `QuarticShift.LocalMany.windowSize`, `QuarticShift.LocalMany.chooseScale`, `QuarticShift.LocalMany.thinBand`, `QuarticShift.LocalMany.excMono`, `QuarticShift.LocalMany.excSmall`, `QuarticShift.LocalMany.prefixBounded`, `QuarticShift.LocalMany.limitCover`, `QuarticShift.LocalMany.lowerGrowth`, `QuarticShift.LocalMany.growth`, `QuarticShift.LocalMany.densityZero`, `QuarticShift.candidateOfSmall`, `QuarticShift.rare`, `QuarticShift.exactReduction`, `QuarticShift.of_cover`

**Closeness (self-estimate).** 20/100

**Recorded Lean result.** No elaboration or kernel error in salvage.lean. QuarticShift.exactReduction proves equivalence to QuarticShift.Remaining. No proof of that proposition was obtained.

**Dead-end summary.**

DEAD END: The remaining step is a pointwise lower bound for the number of distinct pairs at a possible exceptional input.

The declarations below are in the namespace `QuarticShift` in `salvage.lean`.

* `Binary.prefixRange` verifies the full claim for 0 < n < 1048576 by a kernel computation with binary masks.
* `Counts.exactCount` gives twice a(n) as a sum of multiplicities less corrections. For r = n − x⁴, the two multiplicities come from the norms 8r+1 and 6r+1. The corrections enforce the sign restrictions, remove the zero triangular index and subtract the overlap of the two branches.
* `Counts.lowerLe` bounds a(n) below by a sum using only prime factorizations, square indicators and a sector test on prime divisors. `of_arithmetic` would finish the proof if this lower bound always reached two for n ≥ 1048576.
* `LocalMany.growth` proves that for each B > 0 there are D > 0 and N such that for every X ≥ N at most X/B integers n < X satisfy a(n) ≤ 1 or D a(n)⁴ ≤ n. The proof uses exponential sum estimates and lower bounds on modular solution counts. `LocalMany.lowerGrowth` proves this even for the arithmetic lower bound.
* `Sieve.narrowObstruction` shows that any failure above the verified range gives a shift with nonsquare r and 24r+1, with at least two inert primes of odd exponent dividing 8r+1. At that shift each obstructing prime p for either norm satisfies p^3242 > 8n+1. `Sieve.disjointGaps` produces many mutually disjoint obstruction sets at sufficiently large scales.

The final reduction `exactReduction` proves equivalence to `Remaining`. For every n satisfying `Candidate`, the sum of `Counts.gross` over the shifts must be at least four more than the sum of `Counts.correction`. These candidates satisfy the sieve restrictions and have arithmetic lower bound at most one. The lemma `rare` proves that their natural density is zero.

The sieve permits different large inert prime pairs to obstruct different shifts. The norm congruences force even parity but permit two such primes. A fixed finite list of shifts cannot suffice by `unboundedShift`, which gives arbitrarily large n missing the whole list. The estimate for the exceptional set controls its proportion and still permits isolated exceptions. None of these arguments establishes `Remaining`.

Numerical enumeration found no counterexample. The rounded lower bound last fell below two at 19559 in a search through 20000000. A separate search found two distinct first coordinates throughout 14345 ≤ n < 2^30. These searches are separate from the kernel verification.

**Logged details.**

- 2026-12-13T11:39:37Z · released · 119m

**Lean files.** [`QuarticBase.lean`](lean/QuarticBase.lean), [`apptest.lean`](lean/unverified/apptest.lean), [`bits.lean`](lean/bits.lean), [`bittest.lean`](lean/bittest.lean), [`both.lean`](lean/both.lean), [`checks.lean`](lean/unverified/checks.lean), [`dens.lean`](lean/dens.lean), [`edgetest.lean`](lean/edgetest.lean), [`exp.lean`](lean/exp.lean), [`extest.lean`](lean/extest.lean), [`four.lean`](lean/four.lean), [`full.lean`](lean/unverified/full.lean), [`localtest.lean`](lean/unverified/localtest.lean), [`mod.lean`](lean/mod.lean), [`normtest.lean`](lean/unverified/normtest.lean), [`pp.lean`](lean/unverified/pp.lean), [`probe.lean`](lean/unverified/probe.lean), [`q.lean`](lean/unverified/q.lean), [`qq.lean`](lean/unverified/qq.lean), [`qs.lean`](lean/unverified/qs.lean), [`Salvage.lean`](lean/unverified/Salvage.lean), [`sprobe.lean`](lean/unverified/sprobe.lean), [`st.lean`](lean/st.lean), [`st2.lean`](lean/unverified/st2.lean), [`sv.lean`](lean/unverified/sv.lean), [`tailtest.lean`](lean/unverified/tailtest.lean), [`test.lean`](lean/test.lean)

## Lemma index

### [`QuarticBase.lean`](lean/QuarticBase.lean)

**verified.**

- `QuarticShift.smallNorm` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.smallNorm {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (hns : m.sqrt * m.sqrt < m) (h : IsSquare (-↑d)) :
  ∃ a b, 0 < a ^ 2 + ↑d * b ^ 2 ∧ ↑m ∣ a ^ 2 + ↑d * b ^ 2 ∧ a ^ 2 + ↑d * b ^ 2 < (↑d + 1) * ↑m
```

- `QuarticShift.intNorm` · line 72 · verified · axioms `propext`

```lean
QuarticShift.intNorm {d m : ℕ} (a b : ℤ) (he : ↑m = a ^ 2 + ↑d * b ^ 2) : QuarticShift.NormRep d m
```

- `QuarticShift.normOfRoot` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.normOfRoot {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : IsSquare (-↑d)) : QuarticShift.NormRep d m
```

- `QuarticShift.local_iff_norm` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local_iff_norm {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) :
  QuarticShift.LocalNorm d m ↔ QuarticShift.NormRep d m
```

- `QuarticShift.parity2` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.parity2 {r u v : ℕ} (h : 8 * r + 1 = u ^ 2 + 2 * v ^ 2) : u % 2 = 1 ∧ v % 2 = 0
```

- `QuarticShift.squareRep` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareRep {r : ℕ} (h : QuarticShift.LocalNorm 2 (8 * r + 1)) : ∃ y k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.squareLocal` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareLocal {r : ℕ} (h : ∃ y k, y * (y + 1) / 2 + k ^ 2 = r) : QuarticShift.LocalNorm 2 (8 * r + 1)
```

- `QuarticShift.squareP` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareP {r x : ℕ} (h : QuarticShift.LocalNorm 2 (8 * r + 1)) (hr : ¬IsSquare r) : ∃ y, P (x ^ 4 + r) x y
```

- `QuarticShift.pentIdentity` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentIdentity (k : ℕ) : (6 * ↑k - 1) ^ 2 = 24 * ↑(k * (3 * k - 1) / 2) + 1
```

- `QuarticShift.triIdentity` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.triIdentity (y : ℕ) : (2 * ↑y + 1) ^ 2 = 8 * ↑(y * (y + 1) / 2) + 1
```

- `QuarticShift.pentFromOK` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentFromOK {r : ℕ} {u v : ℤ} (h : QuarticShift.PentOK r u v) :
  ∃ y k, 0 < y ∧ 2 * ↑y + 1 = |v| ∧ y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.orient` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.orient {r m f : ℕ} (he : 6 * r + 1 = f * m) (hf : f % 6 = 1) (h : QuarticShift.LocalNorm 3 m) :
  ∃ a b, ↑m = a ^ 2 + 3 * b ^ 2 ∧ 0 ≤ b ∧ a % 3 = 1 ∧ (a + b) % 2 = 1
```

- `QuarticShift.sevenPent` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sevenPent {r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : QuarticShift.LocalNorm 3 m) :
  ∃ u v, QuarticShift.PentOK r u v
```

- `QuarticShift.sevenP` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sevenP {x r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : QuarticShift.LocalNorm 3 m) : ∃ y, P (x ^ 4 + r) x y
```

- `QuarticShift.finitePairs` · line 274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.finitePairs (n : ℕ) : {t | P n t.1 t.2}.Finite
```

- `QuarticShift.hitP` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.hitP {n x : ℕ} (h : QuarticShift.Hit n x) : ∃ y, P n x y
```

- `QuarticShift.twoHits` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.twoHits {n x z : ℕ} (hne : x ≠ z) (h : QuarticShift.Hit n x) (h' : QuarticShift.Hit n z) : 1 < a n
```

- `QuarticShift.normMul` · line 299 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.normMul {d m n : ℕ} (hm : QuarticShift.NormRep d m) (hn : QuarticShift.NormRep d n) :
  QuarticShift.NormRep d (m * n)
```

- `QuarticShift.normSquare` · line 306 · verified · axioms `propext`

```lean
QuarticShift.normSquare (d c : ℕ) : QuarticShift.NormRep d (c ^ 2)
```

- `QuarticShift.noBad` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.noBad {d m : ℕ} (h : QuarticShift.LocalNorm d m) (hm : 0 < m) (p : ℕ) : ¬QuarticShift.Bad d m p
```

- `QuarticShift.normOfNoBad` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.normOfNoBad {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : ∀ (p : ℕ), ¬QuarticShift.Bad d m p) :
  QuarticShift.NormRep d m
```

- `QuarticShift.bad_dvd` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.bad_dvd {d m p : ℕ} (h : QuarticShift.Bad d m p) : p ∣ m
```

- `QuarticShift.bad_residue` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.bad_residue {r p : ℕ} (h : QuarticShift.Bad 2 (8 * r + 1) p) : p % 8 = 5 ∨ p % 8 = 7
```

- `QuarticShift.twoBad` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.twoBad {r : ℕ} (hn : ¬QuarticShift.LocalNorm 2 (8 * r + 1)) :
  ∃ p q, p ≠ q ∧ QuarticShift.Bad 2 (8 * r + 1) p ∧ QuarticShift.Bad 2 (8 * r + 1) q
```

- `QuarticShift.avoids` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoids {p n r x : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (he : n = x ^ 4 + r)
  (ht : x ≡ QuarticShift.trial n p [MOD p]) : ¬p ∣ 8 * r + 1
```

- `QuarticShift.avoidSquare` · line 429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoidSquare (n : ℕ) : ∃ i, ∀ (x r : ℕ), n = x ^ 4 + r → x ≡ i [MOD 11] → ¬IsSquare r
```

- `QuarticShift.siftClass` · line 447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.siftClass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) (n : ℕ) :
  ∃ u < QuarticShift.period s, ∀ (x : ℕ), x ^ 4 ≤ n → x ≡ u [MOD QuarticShift.period s] → QuarticShift.Sifted s n x
```

- `QuarticShift.siftMany` · line 474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.siftMany (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) {n : ℕ}
  (hn : (2 * QuarticShift.period s) ^ 4 ≤ n) : ∃ x z, x ≠ z ∧ QuarticShift.Sifted s n x ∧ QuarticShift.Sifted s n z
```

- `QuarticShift.obstruction` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.obstruction {s : Finset ℕ} {n x : ℕ} (hs : QuarticShift.Sifted s n x) (hf : ¬QuarticShift.Hit n x) :
  QuarticShift.Blocked s n x
```

- `QuarticShift.tail_obstruction` · line 494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.tail_obstruction (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) {n : ℕ}
  (hn : (2 * QuarticShift.period s) ^ 4 ≤ n) (hf : a n ≤ 1) : ∃ x, QuarticShift.Blocked s n x ∧ ¬QuarticShift.Hit n x
```

- `QuarticShift.doubleShift` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleShift (x y k : ℕ) (h : 0 < y + k) : 1 < a (x ^ 4 + 9 * (k ^ 2 + y * (y + 1) / 2) + 1)
```

- `QuarticShift.doubleLocal` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleLocal {x m : ℕ} (hm : 0 < m) (h : QuarticShift.LocalNorm 2 (8 * m + 1)) : 1 < a (x ^ 4 + 9 * m + 1)
```

- `QuarticShift.greedy` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedy {f : ℕ → ℕ} {n : ℕ} (hf : ∀ (i : ℕ), i ≤ f i) (h : f 0 ≤ n) : ∃ i, f i ≤ n ∧ n < f (i + 1)
```

- `QuarticShift.greedyQuartic` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedyQuartic {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t ^ 16) : ∃ x, x ^ 4 + 10 ≤ n ∧ n < x ^ 4 + 4 * t ^ 12 + 10
```

- `QuarticShift.greedySquare` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedySquare {n t x : ℕ} (ht : 2 ≤ t) (hx : x ^ 4 + 10 ≤ n) (hx' : n < x ^ 4 + 4 * t ^ 12 + 10) :
  ∃ k, 0 < k ∧ x ^ 4 + 9 * k ^ 2 + 1 ≤ n ∧ n < x ^ 4 + 9 * k ^ 2 + 1 + 9 * (2 * t ^ 6 + 1)
```

- `QuarticShift.nearDouble` · line 572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.nearDouble {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t ^ 16) : ∃ m ≤ n, n < m + 27 * t ^ 3 ∧ 1 < a m
```

- `QuarticShift.inertBoth` · line 597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.inertBoth {p : ℕ} (hp : Nat.Prime p) (hp5 : p % 24 = 5) : ¬IsSquare (-2) ∧ ¬IsSquare (-3)
```

- `QuarticShift.inertBlocks` · line 615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.inertBlocks {p m d : ℕ} (hp : Nat.Prime p) (hn : ¬IsSquare (-↑d)) (hdiv : p ∣ m)
  (he : QuarticShift.NormRep d m) : p ^ 2 ∣ m
```

- `QuarticShift.pentNorm` · line 629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentNorm {y k r : ℕ} (hr : y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r) :
  QuarticShift.NormRep 3 (4 * (6 * r + 1))
```

- `QuarticShift.progressionBlock` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.progressionBlock (a m x c : ℕ) (hm : 0 < m) (hc : c = 8 ∨ c = 6) :
  ∃ b l,
    0 < l ∧
      ∀ (n : ℕ),
        n ≡ b [MOD l] →
          n ≡ a [MOD m] ∧ ∀ (r : ℕ), n = x ^ 4 + r → ¬QuarticShift.NormRep (if c = 8 then 2 else 3) (4 * (c * r + 1))
```

106 more declarations are in [`QuarticBase.lean`](lean/QuarticBase.lean).

### [`apptest.lean`](lean/unverified/apptest.lean)

**unverified — fails.**

First error

> Application type mismatch: The argument
>   h
> has type
>   ℕ
> of sort `Type` but is expected to have type
>   ?m.323 ∈ trouble t
> of sort `Prop` in the application
>   hb' ?m.323 h

- `smallNorm` · line 24 · unverified · axioms unavailable

```lean
lemma smallNorm {d m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hns : m.sqrt * m.sqrt < m) (h : IsSquare (-(d : ZMod m))) :
    ∃ a b : ℤ, 0 < a ^ 2 + (d : ℤ) * b ^ 2 ∧
      (m : ℤ) ∣ a ^ 2 + (d : ℤ) * b ^ 2 ∧
      a ^ 2 + (d : ℤ) * b ^ 2 < ((d : ℤ) + 1) * m
```

- `intNorm` · line 72 · unverified · axioms unavailable

```lean
lemma intNorm {d m : ℕ} (a b : ℤ) (he : (m : ℤ) = a^2 + d * b^2) :
    NormRep d m
```

- `normOfRoot` · line 78 · unverified · axioms unavailable

```lean
lemma normOfRoot {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1)
    (h : IsSquare (-(d : ZMod m))) : NormRep d m
```

- `local_iff_norm` · line 116 · unverified · axioms unavailable

```lean
lemma local_iff_norm {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) :
    LocalNorm d m ↔ NormRep d m
```

- `parity2` · line 145 · unverified · axioms unavailable

```lean
lemma parity2 {r u v : ℕ} (h : 8*r+1 = u^2+2*v^2) :
    u % 2 = 1 ∧ v % 2 = 0
```

- `squareRep` · line 154 · unverified · axioms unavailable

```lean
lemma squareRep {r : ℕ} (h : LocalNorm 2 (8*r+1)) :
    ∃ y k : ℕ, y*(y+1)/2 + k^2 = r
```

- `squareLocal` · line 164 · unverified · axioms unavailable

```lean
lemma squareLocal {r : ℕ} (h : ∃ y k : ℕ, y*(y+1)/2 + k^2 = r) :
    LocalNorm 2 (8*r+1)
```

- `squareP` · line 173 · unverified · axioms unavailable

```lean
lemma squareP {r x : ℕ} (h : LocalNorm 2 (8*r+1)) (hr : ¬ IsSquare r) :
    ∃ y, P (x^4+r) x y
```

- `pentIdentity` · line 182 · unverified · axioms unavailable

```lean
lemma pentIdentity (k : ℕ) : (6*(k:ℤ)-1)^2 = 24*((k*(3*k-1)/2:ℕ):ℤ)+1
```

- `triIdentity` · line 195 · unverified · axioms unavailable

```lean
lemma triIdentity (y : ℕ) : (2*(y:ℤ)+1)^2 = 8*((y*(y+1)/2:ℕ):ℤ)+1
```

- `pentFromOK` · line 203 · unverified · axioms unavailable

```lean
lemma pentFromOK {r : ℕ} {u v : ℤ} (h : PentOK r u v) :
    ∃ y k : ℕ, 0 < y ∧ (2*(y:ℤ)+1 = |v|) ∧ y*(y+1)/2 + k*(3*k-1)/2 = r
```

- `orient` · line 222 · unverified · axioms unavailable

```lean
lemma orient {r m f : ℕ} (he : 6*r+1 = f*m) (hf : f % 6 = 1)
    (h : LocalNorm 3 m) :
    ∃ a b : ℤ, (m:ℤ) = a^2 + 3*b^2 ∧ 0 ≤ b ∧ a % 3 = 1 ∧ (a+b) % 2 = 1
```

- `sevenPent` · line 250 · unverified · axioms unavailable

```lean
lemma sevenPent {r m : ℕ} (he : 6*r+1 = 7*m) (h : LocalNorm 3 m) :
    ∃ u v, PentOK r u v
```

- `sevenP` · line 268 · unverified · axioms unavailable

```lean
lemma sevenP {x r m : ℕ} (he : 6*r+1 = 7*m) (h : LocalNorm 3 m) :
    ∃ y, P (x^4+r) x y
```

- `finitePairs` · line 274 · unverified · axioms unavailable

```lean
lemma finitePairs (n : ℕ) : Set.Finite {t : ℕ × ℕ | P n t.1 t.2}
```

- `hitP` · line 286 · unverified · axioms unavailable

```lean
lemma hitP {n x : ℕ} (h : Hit n x) : ∃ y, P n x y
```

- `twoHits` · line 292 · unverified · axioms unavailable

```lean
lemma twoHits {n x z : ℕ} (hne : x ≠ z) (h : Hit n x) (h' : Hit n z) :
    1 < a n
```

- `normMul` · line 299 · unverified · axioms unavailable

```lean
lemma normMul {d m n : ℕ} (hm : NormRep d m) (hn : NormRep d n) : NormRep d (m*n)
```

- `normSquare` · line 306 · unverified · axioms unavailable

```lean
lemma normSquare (d c : ℕ) : NormRep d (c^2)
```

- `noBad` · line 312 · unverified · axioms unavailable

```lean
lemma noBad {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) (p : ℕ) : ¬ Bad d m p
```

- `normOfNoBad` · line 328 · unverified · axioms unavailable

```lean
lemma normOfNoBad {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1)
    (h : ∀ p, ¬ Bad d m p) : NormRep d m
```

- `bad_dvd` · line 356 · unverified · axioms unavailable

```lean
lemma bad_dvd {d m p : ℕ} (h : Bad d m p) : p ∣ m
```

- `bad_residue` · line 362 · unverified · axioms unavailable

```lean
lemma bad_residue {r p : ℕ} (h : Bad 2 (8*r+1) p) : p % 8 = 5 ∨ p % 8 = 7
```

- `twoBad` · line 372 · unverified · axioms unavailable

```lean
lemma twoBad {r : ℕ} (hn : ¬LocalNorm 2 (8*r+1)) :
    ∃ p q, p ≠ q ∧ Bad 2 (8*r+1) p ∧ Bad 2 (8*r+1) q
```

- `avoids` · line 412 · unverified · axioms unavailable

```lean
lemma avoids {p n r x : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2)
    (he : n = x^4 + r) (ht : x ≡ trial n p [MOD p]) : ¬p ∣ 8*r+1
```

- `avoidSquare` · line 429 · unverified · axioms unavailable

```lean
lemma avoidSquare (n : ℕ) : ∃ i : ℕ, ∀ x r : ℕ,
    n = x^4+r → x ≡ i [MOD 11] → ¬IsSquare r
```

- `siftClass` · line 447 · unverified · axioms unavailable

```lean
lemma siftClass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p%8 = 5 ∨ p%8 = 7))
    (n : ℕ) : ∃ u < period s, ∀ x : ℕ, x^4 ≤ n → x ≡ u [MOD period s] → Sifted s n x
```

- `siftMany` · line 474 · unverified · axioms unavailable

```lean
lemma siftMany (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p%8 = 5 ∨ p%8 = 7))
    {n : ℕ} (hn : (2*period s)^4 ≤ n) :
    ∃ x z, x ≠ z ∧ Sifted s n x ∧ Sifted s n z
```

- `obstruction` · line 487 · unverified · axioms unavailable

```lean
lemma obstruction {s : Finset ℕ} {n x : ℕ} (hs : Sifted s n x) (hf : ¬ Hit n x) :
    Blocked s n x
```

- `tail_obstruction` · line 494 · unverified · axioms unavailable

```lean
lemma tail_obstruction (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ (p%8 = 5 ∨ p%8 = 7))
    {n : ℕ} (hn : (2*period s)^4 ≤ n) (hf : a n ≤ 1) :
    ∃ x, Blocked s n x ∧ ¬ Hit n x
```

- `doubleShift` · line 504 · unverified · axioms unavailable

```lean
lemma doubleShift (x y k : ℕ) (h : 0 < y+k) :
    1 < a (x^4 + 9*(k^2 + y*(y+1)/2) + 1)
```

- `doubleLocal` · line 526 · unverified · axioms unavailable

```lean
lemma doubleLocal {x m : ℕ} (hm : 0 < m) (h : LocalNorm 2 (8*m+1)) :
    1 < a (x^4 + 9*m + 1)
```

- `greedy` · line 535 · unverified · axioms unavailable

```lean
lemma greedy {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, i ≤ f i) (h : f 0 ≤ n) :
    ∃ i, f i ≤ n ∧ n < f (i+1)
```

- `greedyQuartic` · line 543 · unverified · axioms unavailable

```lean
lemma greedyQuartic {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t^16) :
    ∃ x, x^4+10 ≤ n ∧ n < x^4+4*t^12+10
```

- `greedySquare` · line 558 · unverified · axioms unavailable

```lean
lemma greedySquare {n t x : ℕ} (ht : 2 ≤ t)
    (hx : x^4+10 ≤ n) (hx' : n < x^4+4*t^12+10) :
    ∃ k, 0 < k ∧ x^4+9*k^2+1 ≤ n ∧ n < x^4+9*k^2+1+9*(2*t^6+1)
```

- `nearDouble` · line 572 · unverified · axioms unavailable

```lean
lemma nearDouble {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t^16) :
    ∃ m ≤ n, n < m+27*t^3 ∧ 1 < a m
```

- `inertBoth` · line 597 · unverified · axioms unavailable

```lean
lemma inertBoth {p : ℕ} (hp : Nat.Prime p) (hp5 : p % 24 = 5) :
    ¬ IsSquare (-2 : ZMod p) ∧ ¬ IsSquare (-3 : ZMod p)
```

- `inertBlocks` · line 615 · unverified · axioms unavailable

```lean
lemma inertBlocks {p m d : ℕ} (hp : Nat.Prime p) (hn : ¬ IsSquare (-(d:ZMod p)))
    (hdiv : p ∣ m) (he : NormRep d m) : p^2 ∣ m
```

- `pentNorm` · line 629 · unverified · axioms unavailable

```lean
lemma pentNorm {y k r : ℕ} (hr : y*(y+1)/2 + k*(3*k-1)/2 = r) :
    NormRep 3 (4*(6*r+1))
```

- `progressionBlock` · line 636 · unverified · axioms unavailable

```lean
lemma progressionBlock (a m x c : ℕ) (hm : 0 < m) (hc : c = 8 ∨ c = 6) :
    ∃ b l : ℕ, 0 < l ∧ ∀ n : ℕ, n ≡ b [MOD l] → n ≡ a [MOD m] ∧
      ∀ r, n = x^4+r → ¬ NormRep (if c = 8 then 2 else 3) (4*(c*r+1))
```

42 more declarations are in [`apptest.lean`](lean/unverified/apptest.lean).

### [`bits.lean`](lean/bits.lean)

**verified.**

No named theorems or lemmas found.

### [`bittest.lean`](lean/bittest.lean)

**verified.**

- `QuarticShift.finitePairs` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.finitePairs (n : ℕ) : {t | P n t.1 t.2}.Finite
```

- `QuarticShift.Binary.base_sound` · line 51 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.base_sound {k n : ℕ} (h : (Binary.bases k).testBit n = true) :
  ∃ j, j ^ 2 = n ∨ j * (3 * j - 1) / 2 = n
```

- `QuarticShift.Binary.first` · line 63 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.first {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ} (h : (Binary.shifts a f m).1.testBit n = true) :
  ∃ i < m, ∃ r, f i + r = n ∧ a.1.testBit r = true
```

- `QuarticShift.Binary.second` · line 76 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.second {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ} (h : (Binary.shifts a f m).2.testBit n = true) :
  (∃ i r, f i + r = n ∧ a.2.testBit r = true) ∨
    ∃ i j r s, i ≠ j ∧ f i + r = n ∧ f j + s = n ∧ a.1.testBit r = true ∧ a.1.testBit s = true
```

- `QuarticShift.Binary.realize` · line 91 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.realize {x k i r n : ℕ} (he : x ^ 4 + (Binary.tri i + r) = n)
  (hb : (Binary.bases k).testBit r = true) : P n x (i + 1)
```

- `QuarticShift.Binary.realizeTri` · line 100 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.realizeTri {x k y r n : ℕ} (he : x ^ 4 + r = n)
  (hb : (Binary.shifts (Binary.bases k, 0) Binary.tri y).1.testBit r = true) : ∃ i, P n x i
```

- `QuarticShift.Binary.positive` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.positive {k y x n : ℕ} (h : (Binary.cover k y x).1.testBit n = true) : 0 < a n
```

- `QuarticShift.Binary.multiple` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.multiple {k y x n : ℕ} (h : (Binary.cover k y x).2.testBit n = true) : 1 < a n
```

- `QuarticShift.Binary.cert_sound` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.cert_sound {k y x N : ℕ} (hc : Binary.cert k y x N = true) (n : ℕ) (hn : 0 < n) (hlt : n < N) :
  (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.Binary.checked` · line 149 · verified · axioms `propext`

```lean
QuarticShift.Binary.checked : Binary.cert 1024 1448 32 1048576 = true
```

- `QuarticShift.Binary.prefixRange` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.prefixRange (n : ℕ) (hn : 0 < n) (hlt : n < 1048576) :
  (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

### [`both.lean`](lean/both.lean)

**verified.**

- `QuarticShift.smallNorm` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.smallNorm {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (hns : m.sqrt * m.sqrt < m) (h : IsSquare (-↑d)) :
  ∃ a b, 0 < a ^ 2 + ↑d * b ^ 2 ∧ ↑m ∣ a ^ 2 + ↑d * b ^ 2 ∧ a ^ 2 + ↑d * b ^ 2 < (↑d + 1) * ↑m
```

- `QuarticShift.intNorm` · line 72 · verified · axioms `propext`

```lean
QuarticShift.intNorm {d m : ℕ} (a b : ℤ) (he : ↑m = a ^ 2 + ↑d * b ^ 2) : NormRep d m
```

- `QuarticShift.normOfRoot` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.normOfRoot {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : IsSquare (-↑d)) : NormRep d m
```

- `QuarticShift.local_iff_norm` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local_iff_norm {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) : LocalNorm d m ↔ NormRep d m
```

- `QuarticShift.parity2` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.parity2 {r u v : ℕ} (h : 8 * r + 1 = u ^ 2 + 2 * v ^ 2) : u % 2 = 1 ∧ v % 2 = 0
```

- `QuarticShift.squareRep` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareRep {r : ℕ} (h : LocalNorm 2 (8 * r + 1)) : ∃ y k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.squareLocal` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareLocal {r : ℕ} (h : ∃ y k, y * (y + 1) / 2 + k ^ 2 = r) : LocalNorm 2 (8 * r + 1)
```

- `QuarticShift.squareP` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareP {r x : ℕ} (h : LocalNorm 2 (8 * r + 1)) (hr : ¬IsSquare r) : ∃ y, P (x ^ 4 + r) x y
```

- `QuarticShift.pentIdentity` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentIdentity (k : ℕ) : (6 * ↑k - 1) ^ 2 = 24 * ↑(k * (3 * k - 1) / 2) + 1
```

- `QuarticShift.triIdentity` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.triIdentity (y : ℕ) : (2 * ↑y + 1) ^ 2 = 8 * ↑(y * (y + 1) / 2) + 1
```

- `QuarticShift.pentFromOK` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentFromOK {r : ℕ} {u v : ℤ} (h : PentOK r u v) :
  ∃ y k, 0 < y ∧ 2 * ↑y + 1 = |v| ∧ y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.orient` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.orient {r m f : ℕ} (he : 6 * r + 1 = f * m) (hf : f % 6 = 1) (h : LocalNorm 3 m) :
  ∃ a b, ↑m = a ^ 2 + 3 * b ^ 2 ∧ 0 ≤ b ∧ a % 3 = 1 ∧ (a + b) % 2 = 1
```

- `QuarticShift.sevenPent` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sevenPent {r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : LocalNorm 3 m) : ∃ u v, PentOK r u v
```

- `QuarticShift.sevenP` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sevenP {x r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : LocalNorm 3 m) : ∃ y, P (x ^ 4 + r) x y
```

- `QuarticShift.finitePairs` · line 274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.finitePairs (n : ℕ) : {t | P n t.1 t.2}.Finite
```

- `QuarticShift.hitP` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.hitP {n x : ℕ} (h : Hit n x) : ∃ y, P n x y
```

- `QuarticShift.twoHits` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.twoHits {n x z : ℕ} (hne : x ≠ z) (h : Hit n x) (h' : Hit n z) : 1 < a n
```

- `QuarticShift.normMul` · line 299 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.normMul {d m n : ℕ} (hm : NormRep d m) (hn : NormRep d n) : NormRep d (m * n)
```

- `QuarticShift.normSquare` · line 306 · verified · axioms `propext`

```lean
QuarticShift.normSquare (d c : ℕ) : NormRep d (c ^ 2)
```

- `QuarticShift.noBad` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.noBad {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) (p : ℕ) : ¬Bad d m p
```

- `QuarticShift.normOfNoBad` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.normOfNoBad {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : ∀ (p : ℕ), ¬Bad d m p) : NormRep d m
```

- `QuarticShift.bad_dvd` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.bad_dvd {d m p : ℕ} (h : Bad d m p) : p ∣ m
```

- `QuarticShift.bad_residue` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.bad_residue {r p : ℕ} (h : Bad 2 (8 * r + 1) p) : p % 8 = 5 ∨ p % 8 = 7
```

- `QuarticShift.twoBad` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.twoBad {r : ℕ} (hn : ¬LocalNorm 2 (8 * r + 1)) : ∃ p q, p ≠ q ∧ Bad 2 (8 * r + 1) p ∧ Bad 2 (8 * r + 1) q
```

- `QuarticShift.avoids` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoids {p n r x : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (he : n = x ^ 4 + r) (ht : x ≡ trial n p [MOD p]) :
  ¬p ∣ 8 * r + 1
```

- `QuarticShift.avoidSquare` · line 429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoidSquare (n : ℕ) : ∃ i, ∀ (x r : ℕ), n = x ^ 4 + r → x ≡ i [MOD 11] → ¬IsSquare r
```

- `QuarticShift.siftClass` · line 447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.siftClass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) (n : ℕ) :
  ∃ u < period s, ∀ (x : ℕ), x ^ 4 ≤ n → x ≡ u [MOD period s] → Sifted s n x
```

- `QuarticShift.siftMany` · line 474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.siftMany (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) {n : ℕ}
  (hn : (2 * period s) ^ 4 ≤ n) : ∃ x z, x ≠ z ∧ Sifted s n x ∧ Sifted s n z
```

- `QuarticShift.obstruction` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.obstruction {s : Finset ℕ} {n x : ℕ} (hs : Sifted s n x) (hf : ¬Hit n x) : Blocked s n x
```

- `QuarticShift.tail_obstruction` · line 494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.tail_obstruction (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) {n : ℕ}
  (hn : (2 * period s) ^ 4 ≤ n) (hf : a n ≤ 1) : ∃ x, Blocked s n x ∧ ¬Hit n x
```

- `QuarticShift.doubleShift` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleShift (x y k : ℕ) (h : 0 < y + k) : 1 < a (x ^ 4 + 9 * (k ^ 2 + y * (y + 1) / 2) + 1)
```

- `QuarticShift.doubleLocal` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleLocal {x m : ℕ} (hm : 0 < m) (h : LocalNorm 2 (8 * m + 1)) : 1 < a (x ^ 4 + 9 * m + 1)
```

- `QuarticShift.greedy` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedy {f : ℕ → ℕ} {n : ℕ} (hf : ∀ (i : ℕ), i ≤ f i) (h : f 0 ≤ n) : ∃ i, f i ≤ n ∧ n < f (i + 1)
```

- `QuarticShift.greedyQuartic` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedyQuartic {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t ^ 16) : ∃ x, x ^ 4 + 10 ≤ n ∧ n < x ^ 4 + 4 * t ^ 12 + 10
```

- `QuarticShift.greedySquare` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedySquare {n t x : ℕ} (ht : 2 ≤ t) (hx : x ^ 4 + 10 ≤ n) (hx' : n < x ^ 4 + 4 * t ^ 12 + 10) :
  ∃ k, 0 < k ∧ x ^ 4 + 9 * k ^ 2 + 1 ≤ n ∧ n < x ^ 4 + 9 * k ^ 2 + 1 + 9 * (2 * t ^ 6 + 1)
```

- `QuarticShift.nearDouble` · line 572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.nearDouble {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t ^ 16) : ∃ m ≤ n, n < m + 27 * t ^ 3 ∧ 1 < a m
```

- `QuarticShift.inertBoth` · line 597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.inertBoth {p : ℕ} (hp : Nat.Prime p) (hp5 : p % 24 = 5) : ¬IsSquare (-2) ∧ ¬IsSquare (-3)
```

- `QuarticShift.inertBlocks` · line 615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.inertBlocks {p m d : ℕ} (hp : Nat.Prime p) (hn : ¬IsSquare (-↑d)) (hdiv : p ∣ m) (he : NormRep d m) :
  p ^ 2 ∣ m
```

- `QuarticShift.pentNorm` · line 629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentNorm {y k r : ℕ} (hr : y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r) : NormRep 3 (4 * (6 * r + 1))
```

- `QuarticShift.progressionBlock` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.progressionBlock (a m x c : ℕ) (hm : 0 < m) (hc : c = 8 ∨ c = 6) :
  ∃ b l,
    0 < l ∧
      ∀ (n : ℕ),
        n ≡ b [MOD l] → n ≡ a [MOD m] ∧ ∀ (r : ℕ), n = x ^ 4 + r → ¬NormRep (if c = 8 then 2 else 3) (4 * (c * r + 1))
```

71 more declarations are in [`both.lean`](lean/both.lean).

### [`checks.lean`](lean/unverified/checks.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.ordProj`

No named theorems or lemmas found.

### [`dens.lean`](lean/dens.lean)

**verified.**

- `QuarticShift.triIdentity` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.triIdentity (y : ℕ) : (2 * ↑y + 1) ^ 2 = 8 * ↑(y * (y + 1) / 2) + 1
```

- `QuarticShift.finitePairs` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.finitePairs (n : ℕ) : {t | P n t.1 t.2}.Finite
```

- `QuarticShift.doubleShift` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleShift (x y k : ℕ) (h : 0 < y + k) : 1 < a (x ^ 4 + 9 * (k ^ 2 + y * (y + 1) / 2) + 1)
```

- `QuarticShift.Density.fibers` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.fibers {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β} (f : α → β)
  (hm : ∀ a ∈ s, f a ∈ t) {B : ℕ} (h : ∀ b ∈ t, ∀ (v : Finset α), (∀ x ∈ v, x ∈ s ∧ f x = b) → v.card ≤ B) :
  s.card ≤ t.card * B
```

- `QuarticShift.Density.vandermonde` · line 65 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Density.vandermonde {x g a b c d e : ℕ} (ha : ↑g ∣ ↑a ^ 4 - ↑x ^ 4) (hb : ↑g ∣ ↑b ^ 4 - ↑x ^ 4)
  (hc : ↑g ∣ ↑c ^ 4 - ↑x ^ 4) (hd : ↑g ∣ ↑d ^ 4 - ↑x ^ 4) (he : ↑g ∣ ↑e ^ 4 - ↑x ^ 4) :
  ↑g ∣
    (↑b - ↑a) * (↑c - ↑a) * (↑d - ↑a) * (↑e - ↑a) * (↑c - ↑b) * (↑d - ↑b) * (↑e - ↑b) * (↑d - ↑c) * (↑e - ↑c) *
      (↑e - ↑d)
```

- `QuarticShift.Density.fewRoots` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.fewRoots {g t x : ℕ} (hgt : t ^ 10 ≤ g) (s : Finset ℕ) (j : ℕ)
  (hs : ∀ w ∈ s, w / t = j ∧ ↑g ∣ ↑w ^ 4 - ↑x ^ 4) (ht : 0 < t) : s.card ≤ 4
```

- `QuarticShift.Density.rootBound` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.rootBound {g t H : ℕ} (x : ℕ) (hgt : t ^ 10 ≤ g) (ht : 0 < t) (hh : t ≤ H) :
  (Density.roots x g H).card * t ≤ 8 * H
```

- `QuarticShift.Density.doubleF` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.doubleF (p : Density.Point) : 1 < a (Density.F p)
```

- `QuarticShift.Density.coeffs` · line 165 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Density.coeffs (p : Density.Pair) :
  ↑(Density.G p) * Density.A p = Density.du p ∧ ↑(Density.G p) * Density.B p = Density.dv p
```

- `QuarticShift.Density.cop` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.cop (p : Density.Pair) (hg : 0 < Density.G p) : (Density.A p).natAbs.Coprime (Density.B p).natAbs
```

- `QuarticShift.Density.heightBounds` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.heightBounds {p : Density.Pair} {M x : ℕ} (hp : Density.Fits M x p) (hg : 0 < Density.G p) :
  0 < Density.height p ∧ Density.height p * Density.G p ≤ M
```

- `QuarticShift.Density.collision` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.collision {p : Density.Pair} {M x : ℕ} (hp : Density.Fits M x p) :
  ↑(Density.W p) ^ 4 - ↑x ^ 4 = 9 * ↑(Density.G p) * Density.linearPart p
```

- `QuarticShift.Density.collisionLine` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.collisionLine {p q : Density.Pair} {M x : ℕ} (hp : Density.Fits M x p) (hq : Density.Fits M x q)
  (hg : 0 < Density.G p) (hw : Density.W p = Density.W q) (hgg : Density.G p = Density.G q)
  (ha : Density.A p = Density.A q) (hb : Density.B p = Density.B q) :
  Density.A p * (2 * ↑(Density.U p) - 2 * ↑(Density.U q)) + Density.B p * (4 * ↑(Density.V p) - 4 * ↑(Density.V q)) = 0
```

- `QuarticShift.Density.extPair` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Density.extPair {p q : Density.Pair} {M x : ℕ} (hp : Density.Fits M x p) (hq : Density.Fits M x q)
  (hw : Density.W p = Density.W q) (hgg : Density.G p = Density.G q) (ha : Density.A p = Density.A q)
  (hb : Density.B p = Density.B q) (hu : Density.U p = Density.U q) (hv : Density.V p = Density.V q) : p = q
```

- `QuarticShift.Density.copDiv` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.copDiv {a b s t : ℤ} (hc : a.natAbs.Coprime b.natAbs) (h : a * s + b * t = 0) : ↑a.natAbs ∣ t
```

- `QuarticShift.Density.divEqual` · line 245 · verified · axioms `propext`

```lean
QuarticShift.Density.divEqual {a b h : ℕ} (hd : ↑h ∣ ↑a - ↑b) (he : a / h = b / h) : a = b
```

- `QuarticShift.Density.strip_card` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.strip_card {h : ℕ} (hh : 0 < h) : (Density.strip h).card ≤ 12 * h
```

- `QuarticShift.Density.strip_mem` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.strip_mem (p : Density.Pair) : (Density.A p, Density.B p) ∈ Density.strip (Density.height p)
```

- `QuarticShift.Density.slotInj` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.slotInj {p q : Density.Pair} {M x : ℕ} (hp : Density.Fits M x p) (hq : Density.Fits M x q)
  (hg : 0 < Density.G p) (hw : Density.W p = Density.W q) (hgg : Density.G p = Density.G q)
  (ha : Density.A p = Density.A q) (hb : Density.B p = Density.B q) (he : Density.slot p = Density.slot q) : p = q
```

- `QuarticShift.Density.heightCount` · line 298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.heightCount {M x w g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hm : h ≤ M) (s : Finset Density.Pair)
  (hs : ∀ p ∈ s, Density.Fits M x p ∧ Density.W p = w ∧ Density.G p = g ∧ Density.height p = h) : s.card ≤ 60 * M
```

- `QuarticShift.Density.fixedCount` · line 325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.fixedCount {M x w g : ℕ} (hg : 0 < g) (s : Finset Density.Pair)
  (hs : ∀ p ∈ s, Density.Fits M x p ∧ Density.W p = w ∧ Density.G p = g) : s.card ≤ M / g * (60 * M)
```

- `QuarticShift.Density.chunkCount` · line 347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.chunkCount {H t g x : ℕ} (ht : 0 < t) (htH : t ≤ H) (htg : t ^ 10 ≤ g) (s : Finset Density.Pair)
  (hs : ∀ p ∈ s, Density.Valid H x p ∧ Density.G p = g) : s.card ≤ 8 * H / t * (H ^ 2 / t ^ 10 * (60 * H ^ 2))
```

- `QuarticShift.Density.bandCount` · line 368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.bandCount {H t x : ℕ} (ht : 0 < t) (htH : t ≤ H) (s : Finset Density.Pair)
  (hs : ∀ p ∈ s, Density.Valid H x p ∧ t ^ 10 ≤ Density.G p ∧ Density.G p < (2 * t) ^ 10) : s.card * t ≤ 491520 * H ^ 5
```

- `QuarticShift.Density.offCount` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.offCount {H x t : ℕ} (ht : 0 < t) (s : Finset Density.Pair)
  (hs : ∀ p ∈ s, Density.Valid H x p ∧ t ^ 10 ≤ Density.G p) : s.card * t ≤ 983040 * H ^ 5
```

- `QuarticShift.Density.diagCount` · line 416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.diagCount {H x : ℕ} (s : Finset Density.Pair)
  (hs : ∀ p ∈ s, Density.Valid H x p ∧ Density.G p = 0) : s.card ≤ H ^ 4
```

- `QuarticShift.Density.collisionCount` · line 445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.collisionCount {H : ℕ} (s : Finset Density.Pair)
  (hs : ∀ p ∈ s, Density.X p < H ∧ Density.Valid H (Density.X p) p) : s.card ≤ 983041 * H ^ 6
```

- `QuarticShift.Density.imageSquare` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.imageSquare (s : Finset Density.Point) :
  s.card ^ 2 ≤ (Finset.image Density.F s).card * {p ∈ s ×ˢ s | Density.F p.1 = Density.F p.2}.card
```

- `QuarticShift.Density.boxLower` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.boxLower (H : ℕ) : H ^ 4 ≤ 983041 * (Finset.image Density.F (Density.box H)).card
```

- `QuarticShift.Density.boxUpper` · line 508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.boxUpper {H : ℕ} {p : Density.Point} (hp : p ∈ Density.box H) : Density.F p < 64 * H ^ 4
```

- `QuarticShift.Density.manyDouble` · line 522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.manyDouble (H : ℕ) : H ^ 4 ≤ 983041 * {n ∈ Finset.range (64 * H ^ 4) | 1 < a n}.card
```

### [`edgetest.lean`](lean/edgetest.lean)

**verified.**

- `QuarticShift.Boundary.slopeEq` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.slopeEq {x y a b A c : ℝ} (hx : a ^ 2 + c * x ^ 4 = A) (hy : b ^ 2 + c * y ^ 4 = A)
  (hxy : x < y) : (y - x) * Boundary.slope x y a b = a - b ∧ (a + b) * Boundary.slope x y a b = c * Boundary.h3 x y
```

- `QuarticShift.Boundary.bendEq` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.bendEq {x y z a b e c u v : ℝ} (hx : (y - x) * u = a - b) (hy : (z - y) * v = b - e)
  (hu : (a + b) * u = c * Boundary.h3 x y) (hv : (b + e) * v = c * Boundary.h3 y z) (hxz : x < z) :
  (z - x) * Boundary.bend x z u v = v - u ∧ (a + e) * Boundary.bend x z u v = c * Boundary.h2 x y z + u * v
```

- `QuarticShift.Boundary.thirdEq` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdEq {x y z w a b e f c u v q i j : ℝ} (hx : (y - x) * u = a - b) (hz : (w - z) * q = e - f)
  (hi : (z - x) * i = v - u) (hj : (w - y) * j = q - v) (hi' : (a + e) * i = c * Boundary.h2 x y z + u * v)
  (hj' : (b + f) * j = c * Boundary.h2 y z w + v * q) :
  (a + f) * (j - i) = (w - x) * (c * (x + y + z + w) + u * j + i * q)
```

- `QuarticShift.Boundary.slopeBound` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.slopeBound {x y a b u t c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ t ^ 32) (ht : 1 ≤ t)
  (ha : t ^ 62 ≤ a) (hb : t ^ 62 ≤ b) (hc : 0 < c) (hc' : c ≤ 24) (hu : (a + b) * u = c * Boundary.h3 x y) :
  0 < u ∧ u ≤ 96 * t ^ 34
```

- `QuarticShift.Boundary.bendBound` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.bendBound {x y z a e u v i t c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ t ^ 32)
  (ht : 1 ≤ t) (ha : t ^ 62 ≤ a) (he : t ^ 62 ≤ e) (hc : 0 < c) (hc' : c ≤ 24) (hu : 0 < u ∧ u ≤ 96 * t ^ 34)
  (hv : 0 < v ∧ v ≤ 96 * t ^ 34) (hi : (a + e) * i = c * Boundary.h2 x y z + u * v) : 0 < i ∧ i ≤ 9360 * t ^ 6
```

- `QuarticShift.Boundary.thirdInt` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdInt {x y z w a b e f : ℕ} {u v q i j : ℝ} (hx : (↑y - ↑x) * u = ↑a - ↑b)
  (hy : (↑z - ↑y) * v = ↑b - ↑e) (hz : (↑w - ↑z) * q = ↑e - ↑f) (hi : (↑z - ↑x) * i = v - u)
  (hj : (↑w - ↑y) * j = q - v) : ∃ k, Boundary.det ↑x ↑y ↑z ↑w * (j - i) = ↑k
```

- `QuarticShift.Boundary.thirdImpossible` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdImpossible {x y z w a f c i j u q t : ℝ} (hx : 0 ≤ x) (h1 : x < y) (h2 : y < z) (h3 : z < w)
  (hw : w ≤ t ^ 32) (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (hgap : w - x < t) (ha : t ^ 62 ≤ a) (hf : t ^ 62 ≤ f)
  (hi : 0 < i ∧ i ≤ 9360 * t ^ 6) (hj : 0 < j ∧ j ≤ 9360 * t ^ 6) (hu : 0 < u ∧ u ≤ 96 * t ^ 34)
  (hq : 0 < q ∧ q ≤ 96 * t ^ 34) (he : (a + f) * (j - i) = (w - x) * (c * (x + y + z + w) + u * j + i * q))
  (hInt : ∃ k, Boundary.det x y z w * (j - i) = ↑k) : False
```

- `QuarticShift.Boundary.fourSmall` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.fourSmall {t c A x y z w a b e f : ℕ} (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w ≤ t ^ 32)
  (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (hgap : w < x + t) (ha : t ^ 62 ≤ a) (hb : t ^ 62 ≤ b) (he : t ^ 62 ≤ e)
  (hf : t ^ 62 ≤ f) (hx1 : a ^ 2 + c * x ^ 4 = A) (hy1 : b ^ 2 + c * y ^ 4 = A) (hz1 : e ^ 2 + c * z ^ 4 = A)
  (hw1 : f ^ 2 + c * w ^ 4 = A) : False
```

- `QuarticShift.Boundary.chunk` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.chunk {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ x / t = j ∧ t ^ 62 ≤ f x ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ 3
```

- `QuarticShift.Boundary.farEnd` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.farEnd {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (s : Finset ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, t ^ 31 ≤ x ∧ f x < t ^ 62 ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ t ^ 31
```

- `QuarticShift.Boundary.highCount` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.highCount {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ t ^ 62 ≤ f x ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ (t ^ 31 + 1) * 3
```

- `QuarticShift.Boundary.sparse` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.sparse {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ ∃ y, y ^ 2 + c * x ^ 4 = A) : s.card ≤ 6 * t ^ 31
```

### [`exp.lean`](lean/exp.lean)

**verified.**

- `exp1` · line 3 · verified · axioms `Quot.sound`, `propext`

```lean
exp1 (n Z : ℕ) (hl : n < (770 * (Z + 1) ^ 800) ^ 4) : 8 * n + 1 < 9 * (770 * (Z + 1) ^ 800) ^ 4
```

- `exp2` · line 5 · verified · axioms `propext`

```lean
exp2 (p Z : ℕ) (h2 : 9 ≤ p ^ 2) (h7 : 770 ≤ p ^ 7) (hz : Z < p) :
  9 * (770 * (Z + 1) ^ 800) ^ 4 ≤ p ^ 2 * (p ^ 7 * p ^ 800) ^ 4
```

- `exp3` · line 9 · verified · axioms `propext`

```lean
exp3 (p : ℕ) : p ^ 2 * (p ^ 7 * p ^ 800) ^ 4 = p ^ 3230
```

### [`extest.lean`](lean/extest.lean)

**verified.**

- `QuarticShift.Sieve.primorialDiv` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) : ∏ p ∈ s, p ^ (n / p) ∣ n.factorial
```

- `QuarticShift.Sieve.logSum` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
  ∑ p ∈ s, ↑(n / p) * Real.log ↑p ≤ ↑n * Real.log ↑n
```

- `QuarticShift.Sieve.sumWeights` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
  (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z ^ 2 ∧ w p * ↑p ≤ 32) : ∑ p ∈ s, w p ≤ 128
```

- `QuarticShift.Sieve.rate_pos` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.rate_pos (p : ℕ) : 0 < rate p
```

- `QuarticShift.Sieve.width_le` · line 80 · verified · axioms none

```lean
QuarticShift.Sieve.width_le (p : ℕ) : width p ≤ 8
```

- `QuarticShift.Sieve.width_ge` · line 81 · verified · axioms none

```lean
QuarticShift.Sieve.width_ge (p : ℕ) : 4 ≤ width p
```

- `QuarticShift.Sieve.tBound` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : Correct w z s) : T w z s ≤ 2 ^ 192
```

- `QuarticShift.Sieve.admissible` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.admissible {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) {p : ℕ} (hp : p ∈ s) :
  w p ≤ 1 / 2 ∧ 3 ≤ rate p * (1 - w p)
```

- `QuarticShift.Sieve.half` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) {p : ℕ} (hp : p ∈ s) : w p ≤ 1 / 2
```

- `QuarticShift.Sieve.largeFactor` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.largeFactor (r w : ℝ) (hw : 0 ≤ w) (hr : 3 ≤ r * (1 - w)) : 1 + 2 * w ≤ (1 + r * w) * (1 - w)
```

- `QuarticShift.Sieve.vPos` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < V w s
```

- `QuarticShift.Sieve.tPos` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < T w z s
```

- `QuarticShift.Sieve.compareV` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) :
  V w ({x ∈ s | x ≤ z}) ≤ T w z s * V w s
```

- `QuarticShift.Sieve.restrictApprox` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.restrictApprox {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
  (ha : Approx F w u (insert p P) X D) (hp : p ∉ P) : Approx F w ({i ∈ u | F p i = true}) P (X * w p) (D * (↑p * w p))
```

- `QuarticShift.Sieve.siftDiff` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.siftDiff (F : Event) (u P : Finset ℕ) (p : ℕ) :
  ↑(#(sift F u (insert p P))) = ↑(#(sift F u P)) - ↑(#(sift F ({i ∈ u | F p i = true}) P))
```

- `QuarticShift.Sieve.estimateTwo` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateTwo : Estimate 2
```

- `QuarticShift.Sieve.estimateSmall` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) {F : Event} {w : ℕ → ℝ} {P : Finset ℕ}
  (hs : Correct w b P) {k : ℕ} {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + k) ≤ X)
  (ha : Approx F w u P X D) : 2 ^ k * |↑(#(sift F u P)) - X * V w P| ≤ X * V w P
```

- `QuarticShift.Sieve.estimateStart` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) {F : Event} {w : ℕ → ℝ} {P : Finset ℕ}
  (hs : Correct w (b ^ 2) P) {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + 0) ≤ X)
  (ha : Approx F w u P X D) : 2 ^ 0 * |↑(#(sift F u P)) - X * V w P| ≤ 2 * T w (b ^ 2) P * (X * V w P)
```

- `QuarticShift.Sieve.combine` · line 288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combine {r x y X T w V : ℝ} {k : ℕ} (h1 : 2 ^ (k + 1) * |x - X * V| ≤ 2 * T * (X * V))
  (h2 : 2 ^ k * |y - X * w * V| ≤ 2 * T * (X * w * V)) (hw : 0 ≤ w) (hl : 3 ≤ r * (1 - w)) :
  2 ^ (k + 1) * |x - y - X * ((1 - w) * V)| ≤ 2 * ((1 + r * w) * T) * (X * ((1 - w) * V))
```

- `QuarticShift.Sieve.estimateStep` · line 302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) : Estimate (b ^ 2)
```

- `QuarticShift.Sieve.ceiling` · line 351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b ^ 2 ∧ Estimate b
```

- `QuarticShift.Sieve.positive` · line 371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.positive {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ} (hz : 2 ≤ Z)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p * ↑p ≤ ↑(width p)) (hx : Z ^ 800 ≤ X)
  (ha : Approx F w u P (↑X) 1) : (sift F u P).Nonempty
```

- `QuarticShift.Sieve.combineCongr` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h : ∀ p ∈ s, x ≡ a [MOD p]) :
  x ≡ a [MOD ∏ p ∈ s, p]
```

- `QuarticShift.Sieve.residueError` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.residueError (N m a : ℕ) (hm : 0 < m) : |↑(#({x ∈ range N | x ≡ a [MOD m]})) - ↑N / ↑m| ≤ 1
```

- `QuarticShift.Sieve.tupleError` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p) (t : (p : ℕ) → p ∈ Q → ZMod p) :
  |↑(#({i ∈ range N | tuple Q i = t})) - ↑N / ↑(∏ p ∈ Q, p)| ≤ 1
```

- `QuarticShift.Sieve.approximation` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.approximation (A : Residues) (N : ℕ) (P : Finset ℕ) (hs : ∀ p ∈ P, Nat.Prime p) :
  Approx (event A) (weight A) (range N) P (↑N) 1
```

- `QuarticShift.Sieve.avoidSet` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidSet {P : Finset ℕ} {Z N : ℕ} (A : Residues) (hz : 2 ≤ Z) (hN : Z ^ 800 ≤ N)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ #(A p) ≤ width p) : ∃ i < N, ∀ p ∈ P, ↑i ∉ A p
```

- `QuarticShift.Sieve.quarticCard` · line 533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticCard (n a p : ℕ) (hp : Nat.Prime p) : #(quarticSet n a p) ≤ 4
```

- `QuarticShift.Sieve.quarticMem` · line 539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p) (he : n = (a + 385 * i) ^ 4 + r)
  (hd : p ∣ 8 * r + 1) : ↑i ∈ quarticSet n a p
```

- `QuarticShift.Sieve.roughProgression` · line 560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
  ∃ i < Z ^ 800, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8 * r + 1
```

- `QuarticShift.Sieve.relative` · line 576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.relative {A : Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z) (hs : Allowed A Z P)
  (hd : 0 ≤ D) (hx : D * ↑Z ^ 800 ≤ X) (ha : Approx (event A) (weight A) u P X D) :
  have M := X * V (weight A) P;
  M ≤ 2 * ↑(#(sift (event A) u P)) ∧ ↑(#(sift (event A) u P)) ≤ 2 * M
```

- `QuarticShift.Sieve.extraCost` · line 602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.extraCost {A : Residues} {P : Finset ℕ} {Z q R : ℕ} (hz : 2 ≤ Z) (hs : Allowed A Z P)
  (hq : Nat.Prime q) (hl : Z < q) (hb : #(A q) ≤ R) :
  ↑(#({i ∈ sift (event A) (range (Z ^ 801)) P | event A q i = true})) ≤ 2 * ↑R * ↑Z ^ 800 * V (weight A) P
```

- `QuarticShift.Sieve.avoidMore` · line 646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidMore {A : Residues} {P E : Finset ℕ} {Z R : ℕ} (hz : 2 ≤ Z) (hs : Allowed A Z P)
  (hE : ∀ p ∈ E, Nat.Prime p ∧ Z < p ∧ #(A p) ≤ R) (hsize : 4 * R * #E < Z) : ∃ i < Z ^ 801, ∀ p ∈ P ∪ E, ↑i ∉ A p
```

- `QuarticShift.Sieve.roughExtra` · line 695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ) (hE : 16 * #E < Z) :
  ∃ i < Z ^ 801, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z ∨ p ∈ E → ¬p ∣ 8 * r + 1
```

### [`four.lean`](lean/four.lean)

**verified.**

- `QuarticShift.Waves.closeTwo` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.closeTwo {s : Finset ℕ} {ε : ℝ} (e : ℕ → ℝ) (hε : 0 < ε) (hL : 2 ≤ #s) (he : ∀ h ∈ s, |e h| ≤ ε) :
  ∃ i ∈ s, ∃ j ∈ s, i < j ∧ |e j - e i| * ↑(#s) ≤ 5 * ε
```

- `QuarticShift.Waves.firstDenom` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.firstDenom {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ range M) (hε : 0 < ε) (hL : 2 ≤ #s)
  (he : ∀ h ∈ s, Near (↑h * α) ε) : ∃ q, 0 < q ∧ q ≤ M ∧ Near (↑q * α) (5 * ε / ↑(#s))
```

- `QuarticShift.Waves.minimalGap` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.minimalGap {α T : ℝ} {q i j : ℕ} {a b c : ℤ} (ha : |↑q * α - ↑a| ≤ T)
  (hmin : ∀ (m : ℕ), 0 < m → m < q → ¬Near (↑m * α) T) (hij : i < j) (hd : j - i < q)
  (ht : ↑q * b - a * ↑i = ↑q * c - a * ↑j) : False
```

- `QuarticShift.Waves.integerCount` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.integerCount (R : ℝ) (hr : 0 ≤ R) : ↑(#(Icc (-⌊R⌋) ⌊R⌋)) ≤ 2 * R + 1
```

- `QuarticShift.Waves.concentration` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.concentration {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ range M) (hε : 0 < ε) (hL : 2 ≤ #s)
  (hsize : 32 * ↑M * ε < ↑(#s)) (he : ∀ h ∈ s, Near (↑h * α) ε) :
  ∃ q, 0 < q ∧ q * #s ≤ 8 * M ∧ Near (↑q * α) (5 * ε / ↑(#s))
```

- `QuarticShift.Waves.phase_add` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_add (x y : ℝ) : phase (x + y) = phase x * phase y
```

- `QuarticShift.Waves.phase_norm` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_norm (x : ℝ) : ‖phase x‖ = 1
```

- `QuarticShift.Waves.phase_int` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_int (a : ℤ) : phase ↑a = 1
```

- `QuarticShift.Waves.phase_neg` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_neg (x : ℝ) : phase (-x) = (starRingEnd ℂ) (phase x)
```

- `QuarticShift.Waves.phase_sub` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_sub (x y : ℝ) : phase (x - y) = phase x * (starRingEnd ℂ) (phase y)
```

- `QuarticShift.Waves.waveBound` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.waveBound (P : ℕ → ℝ) (N : ℕ) : ‖wave P N‖ ≤ ↑N
```

- `QuarticShift.Waves.phaseLower` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseLower (x : ℝ) : 4 * |x - ↑(round x)| ≤ ‖phase x - 1‖
```

- `QuarticShift.Waves.linearBound` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.linearBound {P : ℕ → ℝ} {α β : ℝ} (h : ∀ (i : ℕ), P i = α * ↑i + β) (N : ℕ) :
  ‖wave P N‖ * |α - ↑(round α)| ≤ 1
```

- `QuarticShift.Waves.triangleSum` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.triangleSum (P : ℕ → ℝ) (N : ℕ) : ‖wave P N‖ ^ 2 ≤ 2 * ∑ h ∈ range N, ‖wave (delta P h) (N - h)‖
```

- `QuarticShift.Waves.scale_pos` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.scale_pos {M : ℕ} (hM : 0 < M) (i : ℕ) : 0 < scale M i
```

- `QuarticShift.Waves.levelBound` · line 264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.levelBound (F : ℕ → ℝ) {M N : ℕ} (hM : 0 < M) (hf : ∀ (h : ℕ), F h ≤ ↑M) (J : ℕ) :
  ∑ h ∈ range N, F h ≤ ↑N * scale M J + ∑ j ∈ range J, ↑(#(level F N M j)) * scale M j
```

- `QuarticShift.Waves.largeLevel` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.largeLevel {P : ℕ → ℝ} {N M K J : ℕ} (hN : N ≤ M) (hM : 0 < M) (hk : 0 < K) (hJ : 4 * K ^ 2 ≤ 2 ^ J)
  (h : ↑M ≤ ↑K * ‖wave P N‖) :
  have F := fun i => ‖wave (delta P i) (N - i)‖;
  ∃ i < J, M * 2 ^ i ≤ 4 * J * K ^ 2 * #(level F N M i)
```

- `QuarticShift.Waves.Near.mono` · line 331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.Near.mono {x t r : ℝ} (h : Near x t) (ht : t ≤ r) : Near x r
```

- `QuarticShift.Waves.quadraticInverse` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticInverse {P : ℕ → ℝ} {N M K J : ℕ} {α β γ : ℝ}
  (hp : ∀ (i : ℕ), P i = α * ↑i ^ 2 + β * ↑i + γ) (hN : N ≤ M) (hk : 0 < K) (hJ : 4 * K ^ 2 ≤ 2 ^ J)
  (hM : 256 * J * K ^ 2 < M) (h : ↑M ≤ ↑K * ‖wave P N‖) : Arc α M 2 (256 * J * K ^ 2)
```

- `QuarticShift.Waves.commonDenom` · line 395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.commonDenom {D : ℕ} (hD : 0 < D) (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ h ∈ s, 0 < f h ∧ f h ≤ D) :
  ∃ q, 0 < q ∧ q ≤ D ∧ #s ≤ D * #({h ∈ s | f h = q})
```

- `QuarticShift.Waves.liftArc` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.liftArc {α : ℝ} {B D M d : ℕ} (hD : 0 < D) (hd : 0 < d) (hM : boost B D < M) {s : Finset ℕ}
  (hs : s ⊆ range M) (hc : M ≤ B * #s) (ha : ∀ h ∈ s, Arc (↑h * α) M d D) : Arc α M (d + 1) (boost B D)
```

- `QuarticShift.Waves.manyDiff` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.manyDiff {P : ℕ → ℝ} {N M K : ℕ} (hN : N ≤ M) (hm : 0 < M) (h : ↑M ≤ ↑K * ‖wave P N‖) :
  ∃ s ⊆ range M, M ≤ 4 * K ^ 2 * #s ∧ ∀ i ∈ s, ↑M ≤ ↑(4 * K ^ 2) * ‖wave (delta P i) (N - i)‖
```

- `QuarticShift.Waves.boost_ge` · line 478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.boost_ge {B : ℕ} (hB : 0 < B) (D : ℕ) : D ≤ boost B D
```

- `QuarticShift.Waves.quarticInverse` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticInverse {M K J : ℕ} {α : ℝ} (hk : 0 < K) (hj : 0 < J)
  (hJ : 4 * (4 * (4 * K ^ 2) ^ 2) ^ 2 ≤ 2 ^ J) (hM : quarticScale K J < M)
  (h : ↑M ≤ ↑K * ‖wave (fun i => α * ↑i ^ 4) M‖) : Arc α M 4 (12 * quarticScale K J)
```

- `QuarticShift.Waves.arcPiece` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.arcPiece {W q D : ℕ} (hq : 0 < q) (hD : q ≤ D) (hW : 8 * D < W) :
  #({b ∈ range W | Near (↑q * freq W b) (8 * ↑D / ↑W)}) ≤ 38 * D
```

- `QuarticShift.Waves.arcCount` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.arcCount {W M d D : ℕ} (hW : W = 8 * M ^ d) : #({b ∈ range W | Arc (freq W b) M d D}) ≤ 38 * D ^ 2
```

- `QuarticShift.Waves.amp_mem` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.amp_mem (P : ℕ → ℝ) {M : ℕ} (hm : 0 < M) : amp P M ∈ Set.Icc 0 1
```

- `QuarticShift.Waves.amp_big` · line 603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.amp_big {P : ℕ → ℝ} {M j : ℕ} (hm : 0 < M) (h : 1 / 2 ^ j ≤ amp P M) : ↑M ≤ ↑(2 ^ j) * ‖wave P M‖
```

- `QuarticShift.Waves.scaleSmall` · line 610 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Waves.scaleSmall (j : ℕ) : 12 * quarticScale (2 ^ j) (14 + 8 * j) ≤ rad j
```

- `QuarticShift.Waves.qlevel` · line 621 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Waves.qlevel (j : ℕ) : 4 * (4 * (4 * (2 ^ j) ^ 2) ^ 2) ^ 2 ≤ 2 ^ (14 + 8 * j)
```

- `QuarticShift.Waves.Arc.increase` · line 629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.Arc.increase {α : ℝ} {M d D E : ℕ} (h : Arc α M d D) (hle : D ≤ E) : Arc α M d E
```

- `QuarticShift.Waves.quarticArc` · line 634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticArc {H W b j : ℕ} (hH : rad j < H) (h : 1 / 2 ^ j ≤ Xamp H W b) : Arc (freq W b) H 4 (rad j)
```

- `QuarticShift.Waves.quarticCount` · line 641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticCount {H W : ℕ} (hW : W = 8 * H ^ 4) (j : ℕ) :
  #({b ∈ range W | 1 / 2 ^ j ≤ Xamp H W b}) ≤ 2 ^ (1000 * (j + 1))
```

- `QuarticShift.Waves.quadraticArc` · line 659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticArc {c l M W b j : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 2) (hM : qrad j < M)
  (h : 1 / 2 ^ j ≤ Qamp c l M W b) : Arc (freq W b) M 2 (2 * qrad j)
```

- `QuarticShift.Waves.quadraticCount` · line 672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticCount {M W c : ℕ} (hW : W = 8 * M ^ 2) (hc : 1 ≤ c) (hc' : c ≤ 2) (l j : ℕ) :
  #({b ∈ range W | 1 / 2 ^ j ≤ Qamp c l M W b}) ≤ 2 ^ 26 * (j + 1) ^ 2 * (2 ^ j) ^ 4
```

- `QuarticShift.Waves.layerMajor` · line 690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.layerMajor (F : ℕ → ℝ) {s : Finset ℕ} (hF : ∀ b ∈ s, 0 ≤ F b ∧ F b ≤ 1) (J m : ℕ) :
  ∑ b ∈ s, F b ^ m ≤ ↑(#s) * (1 / 2 ^ J) ^ m + ∑ i ∈ range J, ↑(#({b ∈ s | 1 / 2 ^ (i + 1) ≤ F b})) * (1 / 2 ^ i) ^ m
```

- `QuarticShift.Waves.fourthCancel` · line 710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourthCancel {i J : ℕ} (hi : ↑i + 1 ≤ ↑J) :
  ↑(2 ^ 26 * (i + 1 + 1) ^ 2 * (2 ^ (i + 1)) ^ 4) * (1 / 2 ^ i) ^ 4 ≤ 2 ^ 30 * (↑J + 1) ^ 2
```

- `QuarticShift.Waves.fourConst` · line 721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourConst (x : ℝ) (hx : 0 ≤ x) :
  1 + 250 * (x + 1) * (2 ^ 30 * (250 * (x + 1) + 1) ^ 2) ≤ 2 ^ 56 * (x + 1) ^ 3
```

- `QuarticShift.Waves.massConst` · line 725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massConst {x t : ℝ} (y z : ℝ) (h1 : 0 ≤ x) (h : x ≤ t) :
  x ^ 2 * y ^ 2 * z ^ 2 ≤ t ^ 2 * (y ^ 4 + z ^ 4)
```

- `QuarticShift.Waves.fourthSmall` · line 732 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourthSmall {M W c : ℕ} (hM : 0 < M) (hW : W = 8 * M ^ 2) (hc : 1 ≤ c) (hc' : c ≤ 2) (l j : ℕ)
  {s : Finset ℕ} (hs : s ⊆ range W) (hs' : #s ≤ 2 ^ (1000 * (j + 1))) :
  ∑ b ∈ s, Qamp c l M W b ^ 4 ≤ 2 ^ 56 * (↑j + 1) ^ 3
```

19 more declarations are in [`four.lean`](lean/four.lean).

### [`full.lean`](lean/unverified/full.lean)

**unverified — contains sorry/admit.**

- `QuarticShift.smallNorm` · line 24 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.smallNorm {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (hns : m.sqrt * m.sqrt < m) (h : IsSquare (-↑d)) :
  ∃ a b, 0 < a ^ 2 + ↑d * b ^ 2 ∧ ↑m ∣ a ^ 2 + ↑d * b ^ 2 ∧ a ^ 2 + ↑d * b ^ 2 < (↑d + 1) * ↑m
```

- `QuarticShift.intNorm` · line 72 · unverified · axioms `propext`

```lean
QuarticShift.intNorm {d m : ℕ} (a b : ℤ) (he : ↑m = a ^ 2 + ↑d * b ^ 2) : QuarticShift.NormRep d m
```

- `QuarticShift.normOfRoot` · line 78 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.normOfRoot {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : IsSquare (-↑d)) : QuarticShift.NormRep d m
```

- `QuarticShift.local_iff_norm` · line 116 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local_iff_norm {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) :
  QuarticShift.LocalNorm d m ↔ QuarticShift.NormRep d m
```

- `QuarticShift.parity2` · line 145 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.parity2 {r u v : ℕ} (h : 8 * r + 1 = u ^ 2 + 2 * v ^ 2) : u % 2 = 1 ∧ v % 2 = 0
```

- `QuarticShift.squareRep` · line 154 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareRep {r : ℕ} (h : QuarticShift.LocalNorm 2 (8 * r + 1)) : ∃ y k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.squareLocal` · line 164 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareLocal {r : ℕ} (h : ∃ y k, y * (y + 1) / 2 + k ^ 2 = r) : QuarticShift.LocalNorm 2 (8 * r + 1)
```

- `QuarticShift.squareP` · line 173 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareP {r x : ℕ} (h : QuarticShift.LocalNorm 2 (8 * r + 1)) (hr : ¬IsSquare r) : ∃ y, P (x ^ 4 + r) x y
```

- `QuarticShift.pentIdentity` · line 182 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentIdentity (k : ℕ) : (6 * ↑k - 1) ^ 2 = 24 * ↑(k * (3 * k - 1) / 2) + 1
```

- `QuarticShift.triIdentity` · line 195 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.triIdentity (y : ℕ) : (2 * ↑y + 1) ^ 2 = 8 * ↑(y * (y + 1) / 2) + 1
```

- `QuarticShift.pentFromOK` · line 203 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentFromOK {r : ℕ} {u v : ℤ} (h : QuarticShift.PentOK r u v) :
  ∃ y k, 0 < y ∧ 2 * ↑y + 1 = |v| ∧ y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.orient` · line 222 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.orient {r m f : ℕ} (he : 6 * r + 1 = f * m) (hf : f % 6 = 1) (h : QuarticShift.LocalNorm 3 m) :
  ∃ a b, ↑m = a ^ 2 + 3 * b ^ 2 ∧ 0 ≤ b ∧ a % 3 = 1 ∧ (a + b) % 2 = 1
```

- `QuarticShift.sevenPent` · line 250 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sevenPent {r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : QuarticShift.LocalNorm 3 m) :
  ∃ u v, QuarticShift.PentOK r u v
```

- `QuarticShift.sevenP` · line 268 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sevenP {x r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : QuarticShift.LocalNorm 3 m) : ∃ y, P (x ^ 4 + r) x y
```

- `QuarticShift.finitePairs` · line 274 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.finitePairs (n : ℕ) : {t | P n t.1 t.2}.Finite
```

- `QuarticShift.hitP` · line 286 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.hitP {n x : ℕ} (h : QuarticShift.Hit n x) : ∃ y, P n x y
```

- `QuarticShift.twoHits` · line 292 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.twoHits {n x z : ℕ} (hne : x ≠ z) (h : QuarticShift.Hit n x) (h' : QuarticShift.Hit n z) : 1 < a n
```

- `QuarticShift.normMul` · line 299 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.normMul {d m n : ℕ} (hm : QuarticShift.NormRep d m) (hn : QuarticShift.NormRep d n) :
  QuarticShift.NormRep d (m * n)
```

- `QuarticShift.normSquare` · line 306 · unverified · axioms `propext`

```lean
QuarticShift.normSquare (d c : ℕ) : QuarticShift.NormRep d (c ^ 2)
```

- `QuarticShift.noBad` · line 312 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.noBad {d m : ℕ} (h : QuarticShift.LocalNorm d m) (hm : 0 < m) (p : ℕ) : ¬QuarticShift.Bad d m p
```

- `QuarticShift.normOfNoBad` · line 328 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.normOfNoBad {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : ∀ (p : ℕ), ¬QuarticShift.Bad d m p) :
  QuarticShift.NormRep d m
```

- `QuarticShift.bad_dvd` · line 356 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.bad_dvd {d m p : ℕ} (h : QuarticShift.Bad d m p) : p ∣ m
```

- `QuarticShift.bad_residue` · line 362 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.bad_residue {r p : ℕ} (h : QuarticShift.Bad 2 (8 * r + 1) p) : p % 8 = 5 ∨ p % 8 = 7
```

- `QuarticShift.twoBad` · line 372 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.twoBad {r : ℕ} (hn : ¬QuarticShift.LocalNorm 2 (8 * r + 1)) :
  ∃ p q, p ≠ q ∧ QuarticShift.Bad 2 (8 * r + 1) p ∧ QuarticShift.Bad 2 (8 * r + 1) q
```

- `QuarticShift.avoids` · line 412 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoids {p n r x : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (he : n = x ^ 4 + r)
  (ht : x ≡ QuarticShift.trial n p [MOD p]) : ¬p ∣ 8 * r + 1
```

- `QuarticShift.avoidSquare` · line 429 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoidSquare (n : ℕ) : ∃ i, ∀ (x r : ℕ), n = x ^ 4 + r → x ≡ i [MOD 11] → ¬IsSquare r
```

- `QuarticShift.siftClass` · line 447 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.siftClass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) (n : ℕ) :
  ∃ u < QuarticShift.period s, ∀ (x : ℕ), x ^ 4 ≤ n → x ≡ u [MOD QuarticShift.period s] → QuarticShift.Sifted s n x
```

- `QuarticShift.siftMany` · line 474 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.siftMany (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) {n : ℕ}
  (hn : (2 * QuarticShift.period s) ^ 4 ≤ n) : ∃ x z, x ≠ z ∧ QuarticShift.Sifted s n x ∧ QuarticShift.Sifted s n z
```

- `QuarticShift.obstruction` · line 487 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.obstruction {s : Finset ℕ} {n x : ℕ} (hs : QuarticShift.Sifted s n x) (hf : ¬QuarticShift.Hit n x) :
  QuarticShift.Blocked s n x
```

- `QuarticShift.tail_obstruction` · line 494 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.tail_obstruction (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) {n : ℕ}
  (hn : (2 * QuarticShift.period s) ^ 4 ≤ n) (hf : a n ≤ 1) : ∃ x, QuarticShift.Blocked s n x ∧ ¬QuarticShift.Hit n x
```

- `QuarticShift.doubleShift` · line 504 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleShift (x y k : ℕ) (h : 0 < y + k) : 1 < a (x ^ 4 + 9 * (k ^ 2 + y * (y + 1) / 2) + 1)
```

- `QuarticShift.doubleLocal` · line 526 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleLocal {x m : ℕ} (hm : 0 < m) (h : QuarticShift.LocalNorm 2 (8 * m + 1)) : 1 < a (x ^ 4 + 9 * m + 1)
```

- `QuarticShift.greedy` · line 535 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedy {f : ℕ → ℕ} {n : ℕ} (hf : ∀ (i : ℕ), i ≤ f i) (h : f 0 ≤ n) : ∃ i, f i ≤ n ∧ n < f (i + 1)
```

- `QuarticShift.greedyQuartic` · line 543 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedyQuartic {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t ^ 16) : ∃ x, x ^ 4 + 10 ≤ n ∧ n < x ^ 4 + 4 * t ^ 12 + 10
```

- `QuarticShift.greedySquare` · line 558 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedySquare {n t x : ℕ} (ht : 2 ≤ t) (hx : x ^ 4 + 10 ≤ n) (hx' : n < x ^ 4 + 4 * t ^ 12 + 10) :
  ∃ k, 0 < k ∧ x ^ 4 + 9 * k ^ 2 + 1 ≤ n ∧ n < x ^ 4 + 9 * k ^ 2 + 1 + 9 * (2 * t ^ 6 + 1)
```

- `QuarticShift.nearDouble` · line 572 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.nearDouble {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t ^ 16) : ∃ m ≤ n, n < m + 27 * t ^ 3 ∧ 1 < a m
```

- `QuarticShift.inertBoth` · line 597 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.inertBoth {p : ℕ} (hp : Nat.Prime p) (hp5 : p % 24 = 5) : ¬IsSquare (-2) ∧ ¬IsSquare (-3)
```

- `QuarticShift.inertBlocks` · line 615 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.inertBlocks {p m d : ℕ} (hp : Nat.Prime p) (hn : ¬IsSquare (-↑d)) (hdiv : p ∣ m)
  (he : QuarticShift.NormRep d m) : p ^ 2 ∣ m
```

- `QuarticShift.pentNorm` · line 629 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentNorm {y k r : ℕ} (hr : y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r) :
  QuarticShift.NormRep 3 (4 * (6 * r + 1))
```

- `QuarticShift.progressionBlock` · line 636 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.progressionBlock (a m x c : ℕ) (hm : 0 < m) (hc : c = 8 ∨ c = 6) :
  ∃ b l,
    0 < l ∧
      ∀ (n : ℕ),
        n ≡ b [MOD l] →
          n ≡ a [MOD m] ∧ ∀ (r : ℕ), n = x ^ 4 + r → ¬QuarticShift.NormRep (if c = 8 then 2 else 3) (4 * (c * r + 1))
```

335 more declarations are in [`full.lean`](lean/unverified/full.lean).

### [`localtest.lean`](lean/unverified/localtest.lean)

**unverified (not standalone, imports `QuarticBase.lean`) — contains sorry/admit.**

- `QuarticShift.Binary.base_sound` · line 31 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.base_sound {k n : ℕ} (h : (Binary.bases k).testBit n = true) :
  ∃ j, j ^ 2 = n ∨ j * (3 * j - 1) / 2 = n
```

- `QuarticShift.Binary.first` · line 43 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.first {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ} (h : (Binary.shifts a f m).1.testBit n = true) :
  ∃ i < m, ∃ r, f i + r = n ∧ a.1.testBit r = true
```

- `QuarticShift.Binary.second` · line 56 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.second {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ} (h : (Binary.shifts a f m).2.testBit n = true) :
  (∃ i r, f i + r = n ∧ a.2.testBit r = true) ∨
    ∃ i j r s, i ≠ j ∧ f i + r = n ∧ f j + s = n ∧ a.1.testBit r = true ∧ a.1.testBit s = true
```

- `QuarticShift.Binary.realize` · line 71 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.realize {x k i r n : ℕ} (he : x ^ 4 + (Binary.tri i + r) = n)
  (hb : (Binary.bases k).testBit r = true) : P n x (i + 1)
```

- `QuarticShift.Binary.realizeTri` · line 80 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.realizeTri {x k y r n : ℕ} (he : x ^ 4 + r = n)
  (hb : (Binary.shifts (Binary.bases k, 0) Binary.tri y).1.testBit r = true) : ∃ i, P n x i
```

- `QuarticShift.Binary.positive` · line 86 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.positive {k y x n : ℕ} (h : (Binary.cover k y x).1.testBit n = true) : 0 < a n
```

- `QuarticShift.Binary.multiple` · line 91 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.multiple {k y x n : ℕ} (h : (Binary.cover k y x).2.testBit n = true) : 1 < a n
```

- `QuarticShift.Binary.cert_sound` · line 102 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.cert_sound {k y x N : ℕ} (hc : Binary.cert k y x N = true) (n : ℕ) (hn : 0 < n) (hlt : n < N) :
  (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.Binary.checked` · line 129 · unverified · axioms `propext`

```lean
QuarticShift.Binary.checked : Binary.cert 1024 1448 32 1048576 = true
```

- `QuarticShift.Binary.prefixRange` · line 131 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.prefixRange (n : ℕ) (hn : 0 < n) (hlt : n < 1048576) :
  (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.splits3` · line 138 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.splits3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 1) : IsSquare (-3)
```

- `QuarticShift.local3` · line 166 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local3 {m : ℕ} (hm : m % 6 = 1) (h : Clear3 m) : LocalNorm 3 m
```

- `QuarticShift.local2` · line 176 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local2 {r : ℕ} (h : Clear2 (8 * r + 1)) : LocalNorm 2 (8 * r + 1)
```

- `QuarticShift.sectorSigns` · line 185 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sectorSigns {f : ℕ} (h : Sector f) (a : ℤ) :
  ∃ u v, u ^ 2 + 3 * v ^ 2 = 4 * ↑f ∧ u % 6 = 5 ∧ v % 2 = 1 ∧ 0 ≤ u * a ∧ 0 ≤ v
```

- `QuarticShift.sectorPent` · line 206 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sectorPent {r f m : ℕ} (he : 6 * r + 1 = f * m) (hf : Sector f) (hm : Clear3 m)
  (hns : ¬IsSquare (24 * r + 1)) : ∃ u v, PentOK r u v
```

- `QuarticShift.goodPair` · line 252 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.goodPair {n x : ℕ} (h : GoodShift n x) : ∃ y, P n x y
```

- `QuarticShift.Counts.coordBound` · line 271 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.coordBound {a : ℤ} {m : ℕ} (h : a ^ 2 ≤ ↑m) : a ∈ Finset.Icc (-↑m) ↑m
```

- `QuarticShift.Counts.memPts` · line 284 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPts {d m : ℕ} (hd : 0 < d) {z : Counts.Pt} : z ∈ Counts.pts d m ↔ z.1 ^ 2 + ↑d * z.2 ^ 2 = ↑m
```

- `QuarticShift.Counts.rotNorm` · line 296 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotNorm {d p : ℕ} {u v : ℤ} (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (z : Counts.Pt) :
  (Counts.rot d u v z).1 ^ 2 + ↑d * (Counts.rot d u v z).2 ^ 2 = ↑p * (z.1 ^ 2 + ↑d * z.2 ^ 2)
```

- `QuarticShift.Counts.rotRot` · line 300 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotRot {d p : ℕ} {u v : ℤ} (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (z : Counts.Pt) :
  Counts.rot d u (-v) (Counts.rot d u v z) = Counts.dil p z
```

- `QuarticShift.Counts.dilInj` · line 304 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.dilInj {p : ℕ} (hp : 0 < p) : Function.Injective (Counts.dil p)
```

- `QuarticShift.Counts.rotInj` · line 310 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotInj {d p : ℕ} {u v : ℤ} (hp : 0 < p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p) :
  Function.Injective (Counts.rot d u v)
```

- `QuarticShift.Counts.unscale` · line 316 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.unscale {d p m : ℕ} {z : Counts.Pt} (hd : 0 < d) (hp : 0 < p) (hz : z ∈ Counts.pts d (p * m))
  (h : ↑p ∣ z.1 ∧ ↑p ∣ z.2) : ∃ k, m = p * k ∧ z ∈ Finset.image (Counts.dil p) (Counts.pts d k)
```

- `QuarticShift.Counts.memRot` · line 330 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memRot {d p m : ℕ} {u v : ℤ} (hd : 0 < d) (hp : 0 < p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p)
  {z : Counts.Pt} :
  z ∈ Finset.image (Counts.rot d u v) (Counts.pts d m) ↔
    z ∈ Counts.pts d (p * m) ∧ ↑p ∣ (Counts.rot d u (-v) z).1 ∧ ↑p ∣ (Counts.rot d u (-v) z).2
```

- `QuarticShift.Counts.splitData` · line 352 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.splitData {d p : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hr : IsSquare (-↑d)) : ∃ u v, u ^ 2 + ↑d * v ^ 2 = ↑p ∧ ↑u ≠ 0
```

- `QuarticShift.Counts.redEq` · line 369 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.redEq {d p m : ℕ} {z : Counts.Pt} (hd : 0 < d) (hz : z ∈ Counts.pts d (p * m)) :
  ↑z.1 ^ 2 + ↑d * ↑z.2 ^ 2 = 0
```

- `QuarticShift.Counts.preimage` · line 375 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.preimage {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (hu : ↑u ≠ 0)
  (z : Counts.Pt) (he : ↑u * ↑z.1 + ↑d * ↑v * ↑z.2 = 0) : Counts.divBoth p (Counts.rot d u (-v) z)
```

- `QuarticShift.Counts.unionRot` · line 389 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.unionRot {d p : ℕ} {u v : ℤ} (hd : 0 < d) (hp : Nat.Prime p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p)
  (hu : ↑u ≠ 0) (m : ℕ) :
  Finset.image (Counts.rot d u v) (Counts.pts d m) ∪ Finset.image (Counts.rot d u (-v)) (Counts.pts d m) =
    Counts.pts d (p * m)
```

- `QuarticShift.Counts.rotBoth` · line 409 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotBoth {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (ho : p ≠ 2) (hu : ↑u ≠ 0) (z : Counts.Pt) :
  Counts.divBoth p (Counts.rot d u (-v) z) ∧ Counts.divBoth p (Counts.rot d u (- -v) z) ↔ Counts.divBoth p z
```

- `QuarticShift.Counts.commonEmpty` · line 431 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.commonEmpty {d p m : ℕ} (hd : 0 < d) (hp : 0 < p) (h : ¬p ∣ m) : (Counts.common d p m).card = 0
```

- `QuarticShift.Counts.commonCard` · line 440 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.commonCard {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (m : ℕ) :
  (Counts.common d p (p * m)).card = Counts.C d m
```

- `QuarticShift.Counts.splitRec` · line 457 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.splitRec {d p : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hr : IsSquare (-↑d)) (m : ℕ) : Counts.C d (p * m) + (Counts.common d p m).card = 2 * Counts.C d m
```

- `QuarticShift.Counts.inertRec` · line 474 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.inertRec {d p : ℕ} (hd : 0 < d) (hp : Nat.Prime p) (hr : ¬IsSquare (-↑d)) (m : ℕ) :
  Counts.C d (p * m) = (Counts.common d p m).card
```

- `QuarticShift.Counts.primePart` · line 498 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primePart {d p b : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hb : ¬p ∣ b) (e : ℕ) : Counts.C d (p ^ e * b) = Counts.factor d p e * Counts.C d b
```

- `QuarticShift.Counts.removeFactor` · line 523 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.removeFactor {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hdiv : p ∣ m) (d : ℕ) :
  Counts.mult d m = Counts.factor d p (m.factorization p) * Counts.mult d (m / p ^ m.factorization p)
```

- `QuarticShift.Counts.countOne` · line 544 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countOne {d : ℕ} (hd : d = 2 ∨ d = 3) : Counts.C d 1 = 2
```

- `QuarticShift.Counts.countFormula` · line 547 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countFormula {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (hc : m.Coprime d) :
  Counts.C d m = 2 * Counts.mult d m
```

- `QuarticShift.Counts.signedNorm` · line 578 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.signedNorm {r : ℕ} {z : Counts.Pt} (h : z ∈ Counts.pts 2 (8 * r + 1)) :
  8 * r + 1 = z.1.natAbs ^ 2 + 2 * z.2.natAbs ^ 2
```

- `QuarticShift.Counts.characteristic` · line 585 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.characteristic {r : ℕ} {z : Counts.Pt} (h : z ∈ Counts.pts 2 (8 * r + 1)) :
  z.1.natAbs = 2 * Counts.index z + 1 ∧ ∃ k, z.2.natAbs = 2 * k ∧ Counts.index z * (Counts.index z + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.signedPoint` · line 597 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.signedPoint {r y k : ℕ} (h : y * (y + 1) / 2 + k ^ 2 = r) :
  (↑(2 * y + 1), ↑(2 * k)) ∈ Counts.pts 2 (8 * r + 1)
```

118 more declarations are in [`localtest.lean`](lean/unverified/localtest.lean).

### [`mod.lean`](lean/mod.lean)

**verified.**

- `QuarticShift.triIdentity` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.triIdentity (y : ℕ) : (2 * ↑y + 1) ^ 2 = 8 * ↑(y * (y + 1) / 2) + 1
```

- `QuarticShift.finitePairs` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.finitePairs (n : ℕ) : {t | P n t.1 t.2}.Finite
```

- `QuarticShift.Progressions.Rcongr` · line 34 · verified · axioms `propext`

```lean
QuarticShift.Progressions.Rcongr {m x k v a b c : ℕ} (hx : x ≡ a [MOD m]) (hk : k ≡ b [MOD m]) (hv : v ≡ c [MOD m]) :
  Progressions.R x k v ≡ Progressions.R a b c [MOD m]
```

- `QuarticShift.Progressions.primeStart` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.primeStart (p n : ℕ) (hp : Nat.Prime p) :
  ∃ x k v, Progressions.Regular p n x ∧ Progressions.R x k v ≡ n [MOD p]
```

- `QuarticShift.Progressions.correction` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.correction {p n x k v : ℕ} (hp : Nat.Prime p) (hr : Progressions.Regular p n x)
  (h : Progressions.R x k v ≡ n [MOD p]) (a : ℤ) : ∃ i j, ↑p ∣ a - 2 * ↑k * ↑i - (4 * ↑v + 1) * ↑j
```

- `QuarticShift.Progressions.liftOne` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.liftOne {p n x k v m : ℕ} (hp : Nat.Prime p) (hr : Progressions.Regular p n x) (hd : p ∣ m)
  (h : Progressions.R x k v ≡ n [MOD m]) : ∃ u w, Progressions.R x u w ≡ n [MOD m * p]
```

- `QuarticShift.Progressions.primePower` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.primePower (p n e : ℕ) (hp : Nat.Prime p) : ∃ x k v, Progressions.R x k v ≡ n [MOD p ^ e]
```

- `QuarticShift.Progressions.allModuli` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.allModuli (m n : ℕ) (hm : 0 < m) : ∃ x k v, Progressions.R x k v ≡ n [MOD m]
```

- `QuarticShift.Progressions.rotateDouble` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotateDouble (m x k v : ℕ) (h : 2 * v + 1 < 4 * m * k) : 1 < a (Progressions.rotated m x k v)
```

- `QuarticShift.Progressions.rotateMod` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotateMod (m x k v : ℕ) : Progressions.rotated m x k v ≡ Progressions.R x k v [MOD m]
```

- `QuarticShift.Progressions.rotatedBound` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotatedBound {m x k v : ℕ} (hx : x < m) (hk : k < 2 * m) (hv : v < m) :
  Progressions.rotated m x k v < 65 * m ^ 4
```

- `QuarticShift.Progressions.residueDouble` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.residueDouble (m n : ℕ) (hm : 0 < m) : ∃ N < 65 * m ^ 4, N ≡ n [MOD m] ∧ 1 < a N
```

- `QuarticShift.Progressions.frequentDouble` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.frequentDouble (m n L : ℕ) (hm : 0 < m) : ∃ N > L, N ≡ n [MOD m] ∧ 1 < a N
```

### [`normtest.lean`](lean/unverified/normtest.lean)

**unverified (not standalone, imports `QuarticBase.lean`) — contains sorry/admit.**

- `QuarticShift.splits3` · line 5 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.splits3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 1) : IsSquare (-3)
```

- `QuarticShift.local3` · line 33 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local3 {m : ℕ} (hm : m % 6 = 1) (h : Clear3 m) : LocalNorm 3 m
```

- `QuarticShift.local2` · line 43 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local2 {r : ℕ} (h : Clear2 (8 * r + 1)) : LocalNorm 2 (8 * r + 1)
```

- `QuarticShift.sectorSigns` · line 52 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sectorSigns {f : ℕ} (h : Sector f) (a : ℤ) :
  ∃ u v, u ^ 2 + 3 * v ^ 2 = 4 * ↑f ∧ u % 6 = 5 ∧ v % 2 = 1 ∧ 0 ≤ u * a ∧ 0 ≤ v
```

- `QuarticShift.sectorPent` · line 73 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sectorPent {r f m : ℕ} (he : 6 * r + 1 = f * m) (hf : Sector f) (hm : Clear3 m)
  (hns : ¬IsSquare (24 * r + 1)) : ∃ u v, PentOK r u v
```

- `QuarticShift.goodPair` · line 119 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.goodPair {n x : ℕ} (h : GoodShift n x) : ∃ y, P n x y
```

- `QuarticShift.Counts.coordBound` · line 138 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.coordBound {a : ℤ} {m : ℕ} (h : a ^ 2 ≤ ↑m) : a ∈ Finset.Icc (-↑m) ↑m
```

- `QuarticShift.Counts.memPts` · line 151 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPts {d m : ℕ} (hd : 0 < d) {z : Counts.Pt} : z ∈ Counts.pts d m ↔ z.1 ^ 2 + ↑d * z.2 ^ 2 = ↑m
```

- `QuarticShift.Counts.rotNorm` · line 163 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotNorm {d p : ℕ} {u v : ℤ} (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (z : Counts.Pt) :
  (Counts.rot d u v z).1 ^ 2 + ↑d * (Counts.rot d u v z).2 ^ 2 = ↑p * (z.1 ^ 2 + ↑d * z.2 ^ 2)
```

- `QuarticShift.Counts.rotRot` · line 167 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotRot {d p : ℕ} {u v : ℤ} (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (z : Counts.Pt) :
  Counts.rot d u (-v) (Counts.rot d u v z) = Counts.dil p z
```

- `QuarticShift.Counts.dilInj` · line 171 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.dilInj {p : ℕ} (hp : 0 < p) : Function.Injective (Counts.dil p)
```

- `QuarticShift.Counts.rotInj` · line 177 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotInj {d p : ℕ} {u v : ℤ} (hp : 0 < p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p) :
  Function.Injective (Counts.rot d u v)
```

- `QuarticShift.Counts.unscale` · line 183 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.unscale {d p m : ℕ} {z : Counts.Pt} (hd : 0 < d) (hp : 0 < p) (hz : z ∈ Counts.pts d (p * m))
  (h : ↑p ∣ z.1 ∧ ↑p ∣ z.2) : ∃ k, m = p * k ∧ z ∈ Finset.image (Counts.dil p) (Counts.pts d k)
```

- `QuarticShift.Counts.memRot` · line 197 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memRot {d p m : ℕ} {u v : ℤ} (hd : 0 < d) (hp : 0 < p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p)
  {z : Counts.Pt} :
  z ∈ Finset.image (Counts.rot d u v) (Counts.pts d m) ↔
    z ∈ Counts.pts d (p * m) ∧ ↑p ∣ (Counts.rot d u (-v) z).1 ∧ ↑p ∣ (Counts.rot d u (-v) z).2
```

- `QuarticShift.Counts.splitData` · line 219 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.splitData {d p : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hr : IsSquare (-↑d)) : ∃ u v, u ^ 2 + ↑d * v ^ 2 = ↑p ∧ ↑u ≠ 0
```

- `QuarticShift.Counts.redEq` · line 236 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.redEq {d p m : ℕ} {z : Counts.Pt} (hd : 0 < d) (hz : z ∈ Counts.pts d (p * m)) :
  ↑z.1 ^ 2 + ↑d * ↑z.2 ^ 2 = 0
```

- `QuarticShift.Counts.preimage` · line 242 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.preimage {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (hu : ↑u ≠ 0)
  (z : Counts.Pt) (he : ↑u * ↑z.1 + ↑d * ↑v * ↑z.2 = 0) : Counts.divBoth p (Counts.rot d u (-v) z)
```

- `QuarticShift.Counts.unionRot` · line 256 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.unionRot {d p : ℕ} {u v : ℤ} (hd : 0 < d) (hp : Nat.Prime p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p)
  (hu : ↑u ≠ 0) (m : ℕ) :
  Finset.image (Counts.rot d u v) (Counts.pts d m) ∪ Finset.image (Counts.rot d u (-v)) (Counts.pts d m) =
    Counts.pts d (p * m)
```

- `QuarticShift.Counts.rotBoth` · line 276 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotBoth {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (ho : p ≠ 2) (hu : ↑u ≠ 0) (z : Counts.Pt) :
  Counts.divBoth p (Counts.rot d u (-v) z) ∧ Counts.divBoth p (Counts.rot d u (- -v) z) ↔ Counts.divBoth p z
```

- `QuarticShift.Counts.commonEmpty` · line 298 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.commonEmpty {d p m : ℕ} (hd : 0 < d) (hp : 0 < p) (h : ¬p ∣ m) : (Counts.common d p m).card = 0
```

- `QuarticShift.Counts.commonCard` · line 307 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.commonCard {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (m : ℕ) :
  (Counts.common d p (p * m)).card = Counts.C d m
```

- `QuarticShift.Counts.splitRec` · line 324 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.splitRec {d p : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hr : IsSquare (-↑d)) (m : ℕ) : Counts.C d (p * m) + (Counts.common d p m).card = 2 * Counts.C d m
```

- `QuarticShift.Counts.inertRec` · line 341 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.inertRec {d p : ℕ} (hd : 0 < d) (hp : Nat.Prime p) (hr : ¬IsSquare (-↑d)) (m : ℕ) :
  Counts.C d (p * m) = (Counts.common d p m).card
```

- `QuarticShift.Counts.primePart` · line 365 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primePart {d p b : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hb : ¬p ∣ b) (e : ℕ) : Counts.C d (p ^ e * b) = Counts.factor d p e * Counts.C d b
```

- `QuarticShift.Counts.removeFactor` · line 390 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.removeFactor {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hdiv : p ∣ m) (d : ℕ) :
  Counts.mult d m = Counts.factor d p (m.factorization p) * Counts.mult d (m / p ^ m.factorization p)
```

- `QuarticShift.Counts.countOne` · line 411 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countOne {d : ℕ} (hd : d = 2 ∨ d = 3) : Counts.C d 1 = 2
```

- `QuarticShift.Counts.countFormula` · line 414 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countFormula {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (hc : m.Coprime d) :
  Counts.C d m = 2 * Counts.mult d m
```

- `QuarticShift.Counts.signedNorm` · line 445 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.signedNorm {r : ℕ} {z : Counts.Pt} (h : z ∈ Counts.pts 2 (8 * r + 1)) :
  8 * r + 1 = z.1.natAbs ^ 2 + 2 * z.2.natAbs ^ 2
```

- `QuarticShift.Counts.characteristic` · line 452 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.characteristic {r : ℕ} {z : Counts.Pt} (h : z ∈ Counts.pts 2 (8 * r + 1)) :
  z.1.natAbs = 2 * Counts.index z + 1 ∧ ∃ k, z.2.natAbs = 2 * k ∧ Counts.index z * (Counts.index z + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.signedPoint` · line 464 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.signedPoint {r y k : ℕ} (h : y * (y + 1) / 2 + k ^ 2 = r) :
  (↑(2 * y + 1), ↑(2 * k)) ∈ Counts.pts 2 (8 * r + 1)
```

- `QuarticShift.Counts.memBase` · line 472 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memBase {r y : ℕ} : y ∈ Counts.base r ↔ ∃ k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.memSquareY` · line 482 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memSquareY {r y : ℕ} : y ∈ Counts.squareY r ↔ 0 < y ∧ ∃ k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.memSigns` · line 488 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memSigns {z : ℤ} {n : ℕ} : z ∈ Counts.signs n ↔ z.natAbs = n
```

- `QuarticShift.Counts.cardSigns` · line 492 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.cardSigns {n : ℕ} (h : 0 < n) : (Counts.signs n).card = 2
```

- `QuarticShift.Counts.fiberEq` · line 497 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.fiberEq {r y k : ℕ} (hk : y * (y + 1) / 2 + k ^ 2 = r) :
  Counts.fiber r y = Counts.signs (2 * y + 1) ×ˢ Counts.signs (2 * k)
```

- `QuarticShift.Counts.boundarySize` · line 518 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.boundarySize (r : ℕ) : (Counts.boundary r).card = Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.fiberSize` · line 540 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.fiberSize {r y : ℕ} (hy : y ∈ Counts.base r) :
  ((Counts.fiber r y).card + if (2 * y + 1) ^ 2 = 8 * r + 1 then 2 else 0) = 4
```

- `QuarticShift.Counts.countBase` · line 552 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countBase (r : ℕ) : 2 * (Counts.base r).card = Counts.mult 2 (8 * r + 1) + Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.squareCount` · line 563 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareCount (r : ℕ) :
  2 * (Counts.squareY r).card + 2 * Counts.sqTag r = Counts.mult 2 (8 * r + 1) + Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.modThree` · line 578 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.modThree {r : ℕ} {z : Counts.Pt} (hz : z ∈ Counts.pts 3 (6 * r + 1)) : z.1 % 3 ≠ 0
```

60 more declarations are in [`normtest.lean`](lean/unverified/normtest.lean).

### [`pp.lean`](lean/unverified/pp.lean)

**unverified — fails.**

First error

> Unknown constant `Finset.prod_pow_eq_pow_sum'`

No named theorems or lemmas found.

### [`probe.lean`](lean/unverified/probe.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.sq_sqrt`

No named theorems or lemmas found.

### [`q.lean`](lean/unverified/q.lean)

**unverified — fails.**

First error

> Unknown constant `Finset.filter_card_add_filter_neg_card_eq_card`

No named theorems or lemmas found.

### [`qq.lean`](lean/unverified/qq.lean)

**unverified — fails.**

First error

> Unknown identifier `degree_quadratic_of_ne_zero`

No named theorems or lemmas found.

### [`qs.lean`](lean/unverified/qs.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.factorization_factorial_eq_sum_div_pow`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/unverified/Salvage.lean)

**unverified — contains sorry/admit.**

- `QuarticShift.smallNorm` · line 24 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.smallNorm {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (hns : m.sqrt * m.sqrt < m) (h : IsSquare (-↑d)) :
  ∃ a b, 0 < a ^ 2 + ↑d * b ^ 2 ∧ ↑m ∣ a ^ 2 + ↑d * b ^ 2 ∧ a ^ 2 + ↑d * b ^ 2 < (↑d + 1) * ↑m
```

- `QuarticShift.intNorm` · line 72 · unverified · axioms `propext`

```lean
QuarticShift.intNorm {d m : ℕ} (a b : ℤ) (he : ↑m = a ^ 2 + ↑d * b ^ 2) : QuarticShift.NormRep d m
```

- `QuarticShift.normOfRoot` · line 78 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.normOfRoot {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : IsSquare (-↑d)) : QuarticShift.NormRep d m
```

- `QuarticShift.local_iff_norm` · line 116 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local_iff_norm {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) :
  QuarticShift.LocalNorm d m ↔ QuarticShift.NormRep d m
```

- `QuarticShift.parity2` · line 145 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.parity2 {r u v : ℕ} (h : 8 * r + 1 = u ^ 2 + 2 * v ^ 2) : u % 2 = 1 ∧ v % 2 = 0
```

- `QuarticShift.squareRep` · line 154 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareRep {r : ℕ} (h : QuarticShift.LocalNorm 2 (8 * r + 1)) : ∃ y k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.squareLocal` · line 164 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareLocal {r : ℕ} (h : ∃ y k, y * (y + 1) / 2 + k ^ 2 = r) : QuarticShift.LocalNorm 2 (8 * r + 1)
```

- `QuarticShift.squareP` · line 173 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareP {r x : ℕ} (h : QuarticShift.LocalNorm 2 (8 * r + 1)) (hr : ¬IsSquare r) : ∃ y, P (x ^ 4 + r) x y
```

- `QuarticShift.pentIdentity` · line 182 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentIdentity (k : ℕ) : (6 * ↑k - 1) ^ 2 = 24 * ↑(k * (3 * k - 1) / 2) + 1
```

- `QuarticShift.triIdentity` · line 195 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.triIdentity (y : ℕ) : (2 * ↑y + 1) ^ 2 = 8 * ↑(y * (y + 1) / 2) + 1
```

- `QuarticShift.pentFromOK` · line 203 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentFromOK {r : ℕ} {u v : ℤ} (h : QuarticShift.PentOK r u v) :
  ∃ y k, 0 < y ∧ 2 * ↑y + 1 = |v| ∧ y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.orient` · line 222 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.orient {r m f : ℕ} (he : 6 * r + 1 = f * m) (hf : f % 6 = 1) (h : QuarticShift.LocalNorm 3 m) :
  ∃ a b, ↑m = a ^ 2 + 3 * b ^ 2 ∧ 0 ≤ b ∧ a % 3 = 1 ∧ (a + b) % 2 = 1
```

- `QuarticShift.sevenPent` · line 250 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sevenPent {r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : QuarticShift.LocalNorm 3 m) :
  ∃ u v, QuarticShift.PentOK r u v
```

- `QuarticShift.sevenP` · line 268 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sevenP {x r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : QuarticShift.LocalNorm 3 m) : ∃ y, P (x ^ 4 + r) x y
```

- `QuarticShift.finitePairs` · line 274 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.finitePairs (n : ℕ) : {t | P n t.1 t.2}.Finite
```

- `QuarticShift.hitP` · line 286 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.hitP {n x : ℕ} (h : QuarticShift.Hit n x) : ∃ y, P n x y
```

- `QuarticShift.twoHits` · line 292 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.twoHits {n x z : ℕ} (hne : x ≠ z) (h : QuarticShift.Hit n x) (h' : QuarticShift.Hit n z) : 1 < a n
```

- `QuarticShift.normMul` · line 299 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.normMul {d m n : ℕ} (hm : QuarticShift.NormRep d m) (hn : QuarticShift.NormRep d n) :
  QuarticShift.NormRep d (m * n)
```

- `QuarticShift.normSquare` · line 306 · unverified · axioms `propext`

```lean
QuarticShift.normSquare (d c : ℕ) : QuarticShift.NormRep d (c ^ 2)
```

- `QuarticShift.noBad` · line 312 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.noBad {d m : ℕ} (h : QuarticShift.LocalNorm d m) (hm : 0 < m) (p : ℕ) : ¬QuarticShift.Bad d m p
```

- `QuarticShift.normOfNoBad` · line 328 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.normOfNoBad {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : ∀ (p : ℕ), ¬QuarticShift.Bad d m p) :
  QuarticShift.NormRep d m
```

- `QuarticShift.bad_dvd` · line 356 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.bad_dvd {d m p : ℕ} (h : QuarticShift.Bad d m p) : p ∣ m
```

- `QuarticShift.bad_residue` · line 362 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.bad_residue {r p : ℕ} (h : QuarticShift.Bad 2 (8 * r + 1) p) : p % 8 = 5 ∨ p % 8 = 7
```

- `QuarticShift.twoBad` · line 372 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.twoBad {r : ℕ} (hn : ¬QuarticShift.LocalNorm 2 (8 * r + 1)) :
  ∃ p q, p ≠ q ∧ QuarticShift.Bad 2 (8 * r + 1) p ∧ QuarticShift.Bad 2 (8 * r + 1) q
```

- `QuarticShift.avoids` · line 412 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoids {p n r x : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (he : n = x ^ 4 + r)
  (ht : x ≡ QuarticShift.trial n p [MOD p]) : ¬p ∣ 8 * r + 1
```

- `QuarticShift.avoidSquare` · line 429 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoidSquare (n : ℕ) : ∃ i, ∀ (x r : ℕ), n = x ^ 4 + r → x ≡ i [MOD 11] → ¬IsSquare r
```

- `QuarticShift.siftClass` · line 447 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.siftClass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) (n : ℕ) :
  ∃ u < QuarticShift.period s, ∀ (x : ℕ), x ^ 4 ≤ n → x ≡ u [MOD QuarticShift.period s] → QuarticShift.Sifted s n x
```

- `QuarticShift.siftMany` · line 474 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.siftMany (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) {n : ℕ}
  (hn : (2 * QuarticShift.period s) ^ 4 ≤ n) : ∃ x z, x ≠ z ∧ QuarticShift.Sifted s n x ∧ QuarticShift.Sifted s n z
```

- `QuarticShift.obstruction` · line 487 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.obstruction {s : Finset ℕ} {n x : ℕ} (hs : QuarticShift.Sifted s n x) (hf : ¬QuarticShift.Hit n x) :
  QuarticShift.Blocked s n x
```

- `QuarticShift.tail_obstruction` · line 494 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.tail_obstruction (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) {n : ℕ}
  (hn : (2 * QuarticShift.period s) ^ 4 ≤ n) (hf : a n ≤ 1) : ∃ x, QuarticShift.Blocked s n x ∧ ¬QuarticShift.Hit n x
```

- `QuarticShift.doubleShift` · line 504 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleShift (x y k : ℕ) (h : 0 < y + k) : 1 < a (x ^ 4 + 9 * (k ^ 2 + y * (y + 1) / 2) + 1)
```

- `QuarticShift.doubleLocal` · line 526 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleLocal {x m : ℕ} (hm : 0 < m) (h : QuarticShift.LocalNorm 2 (8 * m + 1)) : 1 < a (x ^ 4 + 9 * m + 1)
```

- `QuarticShift.greedy` · line 535 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedy {f : ℕ → ℕ} {n : ℕ} (hf : ∀ (i : ℕ), i ≤ f i) (h : f 0 ≤ n) : ∃ i, f i ≤ n ∧ n < f (i + 1)
```

- `QuarticShift.greedyQuartic` · line 543 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedyQuartic {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t ^ 16) : ∃ x, x ^ 4 + 10 ≤ n ∧ n < x ^ 4 + 4 * t ^ 12 + 10
```

- `QuarticShift.greedySquare` · line 558 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedySquare {n t x : ℕ} (ht : 2 ≤ t) (hx : x ^ 4 + 10 ≤ n) (hx' : n < x ^ 4 + 4 * t ^ 12 + 10) :
  ∃ k, 0 < k ∧ x ^ 4 + 9 * k ^ 2 + 1 ≤ n ∧ n < x ^ 4 + 9 * k ^ 2 + 1 + 9 * (2 * t ^ 6 + 1)
```

- `QuarticShift.nearDouble` · line 572 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.nearDouble {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t ^ 16) : ∃ m ≤ n, n < m + 27 * t ^ 3 ∧ 1 < a m
```

- `QuarticShift.inertBoth` · line 597 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.inertBoth {p : ℕ} (hp : Nat.Prime p) (hp5 : p % 24 = 5) : ¬IsSquare (-2) ∧ ¬IsSquare (-3)
```

- `QuarticShift.inertBlocks` · line 615 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.inertBlocks {p m d : ℕ} (hp : Nat.Prime p) (hn : ¬IsSquare (-↑d)) (hdiv : p ∣ m)
  (he : QuarticShift.NormRep d m) : p ^ 2 ∣ m
```

- `QuarticShift.pentNorm` · line 629 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentNorm {y k r : ℕ} (hr : y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r) :
  QuarticShift.NormRep 3 (4 * (6 * r + 1))
```

- `QuarticShift.progressionBlock` · line 636 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.progressionBlock (a m x c : ℕ) (hm : 0 < m) (hc : c = 8 ∨ c = 6) :
  ∃ b l,
    0 < l ∧
      ∀ (n : ℕ),
        n ≡ b [MOD l] →
          n ≡ a [MOD m] ∧ ∀ (r : ℕ), n = x ^ 4 + r → ¬QuarticShift.NormRep (if c = 8 then 2 else 3) (4 * (c * r + 1))
```

335 more declarations are in [`Salvage.lean`](lean/unverified/Salvage.lean).

### [`sprobe.lean`](lean/unverified/sprobe.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.pow_dvd_iff_le_factorization`

No named theorems or lemmas found.

### [`st.lean`](lean/st.lean)

**verified.**

- `QuarticShift.smallNorm` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.smallNorm {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (hns : m.sqrt * m.sqrt < m) (h : IsSquare (-↑d)) :
  ∃ a b, 0 < a ^ 2 + ↑d * b ^ 2 ∧ ↑m ∣ a ^ 2 + ↑d * b ^ 2 ∧ a ^ 2 + ↑d * b ^ 2 < (↑d + 1) * ↑m
```

- `QuarticShift.intNorm` · line 72 · verified · axioms `propext`

```lean
QuarticShift.intNorm {d m : ℕ} (a b : ℤ) (he : ↑m = a ^ 2 + ↑d * b ^ 2) : NormRep d m
```

- `QuarticShift.normOfRoot` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.normOfRoot {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : IsSquare (-↑d)) : NormRep d m
```

- `QuarticShift.local_iff_norm` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local_iff_norm {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) : LocalNorm d m ↔ NormRep d m
```

- `QuarticShift.parity2` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.parity2 {r u v : ℕ} (h : 8 * r + 1 = u ^ 2 + 2 * v ^ 2) : u % 2 = 1 ∧ v % 2 = 0
```

- `QuarticShift.squareRep` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareRep {r : ℕ} (h : LocalNorm 2 (8 * r + 1)) : ∃ y k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.squareLocal` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareLocal {r : ℕ} (h : ∃ y k, y * (y + 1) / 2 + k ^ 2 = r) : LocalNorm 2 (8 * r + 1)
```

- `QuarticShift.squareP` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareP {r x : ℕ} (h : LocalNorm 2 (8 * r + 1)) (hr : ¬IsSquare r) : ∃ y, P (x ^ 4 + r) x y
```

- `QuarticShift.pentIdentity` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentIdentity (k : ℕ) : (6 * ↑k - 1) ^ 2 = 24 * ↑(k * (3 * k - 1) / 2) + 1
```

- `QuarticShift.triIdentity` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.triIdentity (y : ℕ) : (2 * ↑y + 1) ^ 2 = 8 * ↑(y * (y + 1) / 2) + 1
```

- `QuarticShift.pentFromOK` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentFromOK {r : ℕ} {u v : ℤ} (h : PentOK r u v) :
  ∃ y k, 0 < y ∧ 2 * ↑y + 1 = |v| ∧ y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.orient` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.orient {r m f : ℕ} (he : 6 * r + 1 = f * m) (hf : f % 6 = 1) (h : LocalNorm 3 m) :
  ∃ a b, ↑m = a ^ 2 + 3 * b ^ 2 ∧ 0 ≤ b ∧ a % 3 = 1 ∧ (a + b) % 2 = 1
```

- `QuarticShift.sevenPent` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sevenPent {r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : LocalNorm 3 m) : ∃ u v, PentOK r u v
```

- `QuarticShift.sevenP` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sevenP {x r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : LocalNorm 3 m) : ∃ y, P (x ^ 4 + r) x y
```

- `QuarticShift.finitePairs` · line 274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.finitePairs (n : ℕ) : {t | P n t.1 t.2}.Finite
```

- `QuarticShift.hitP` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.hitP {n x : ℕ} (h : Hit n x) : ∃ y, P n x y
```

- `QuarticShift.twoHits` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.twoHits {n x z : ℕ} (hne : x ≠ z) (h : Hit n x) (h' : Hit n z) : 1 < a n
```

- `QuarticShift.normMul` · line 299 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.normMul {d m n : ℕ} (hm : NormRep d m) (hn : NormRep d n) : NormRep d (m * n)
```

- `QuarticShift.normSquare` · line 306 · verified · axioms `propext`

```lean
QuarticShift.normSquare (d c : ℕ) : NormRep d (c ^ 2)
```

- `QuarticShift.noBad` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.noBad {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) (p : ℕ) : ¬Bad d m p
```

- `QuarticShift.normOfNoBad` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.normOfNoBad {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : ∀ (p : ℕ), ¬Bad d m p) : NormRep d m
```

- `QuarticShift.bad_dvd` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.bad_dvd {d m p : ℕ} (h : Bad d m p) : p ∣ m
```

- `QuarticShift.bad_residue` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.bad_residue {r p : ℕ} (h : Bad 2 (8 * r + 1) p) : p % 8 = 5 ∨ p % 8 = 7
```

- `QuarticShift.twoBad` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.twoBad {r : ℕ} (hn : ¬LocalNorm 2 (8 * r + 1)) : ∃ p q, p ≠ q ∧ Bad 2 (8 * r + 1) p ∧ Bad 2 (8 * r + 1) q
```

- `QuarticShift.avoids` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoids {p n r x : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (he : n = x ^ 4 + r) (ht : x ≡ trial n p [MOD p]) :
  ¬p ∣ 8 * r + 1
```

- `QuarticShift.avoidSquare` · line 429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoidSquare (n : ℕ) : ∃ i, ∀ (x r : ℕ), n = x ^ 4 + r → x ≡ i [MOD 11] → ¬IsSquare r
```

- `QuarticShift.siftClass` · line 447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.siftClass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) (n : ℕ) :
  ∃ u < period s, ∀ (x : ℕ), x ^ 4 ≤ n → x ≡ u [MOD period s] → Sifted s n x
```

- `QuarticShift.siftMany` · line 474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.siftMany (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) {n : ℕ}
  (hn : (2 * period s) ^ 4 ≤ n) : ∃ x z, x ≠ z ∧ Sifted s n x ∧ Sifted s n z
```

- `QuarticShift.obstruction` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.obstruction {s : Finset ℕ} {n x : ℕ} (hs : Sifted s n x) (hf : ¬Hit n x) : Blocked s n x
```

- `QuarticShift.tail_obstruction` · line 494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.tail_obstruction (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) {n : ℕ}
  (hn : (2 * period s) ^ 4 ≤ n) (hf : a n ≤ 1) : ∃ x, Blocked s n x ∧ ¬Hit n x
```

- `QuarticShift.doubleShift` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleShift (x y k : ℕ) (h : 0 < y + k) : 1 < a (x ^ 4 + 9 * (k ^ 2 + y * (y + 1) / 2) + 1)
```

- `QuarticShift.doubleLocal` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleLocal {x m : ℕ} (hm : 0 < m) (h : LocalNorm 2 (8 * m + 1)) : 1 < a (x ^ 4 + 9 * m + 1)
```

- `QuarticShift.greedy` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedy {f : ℕ → ℕ} {n : ℕ} (hf : ∀ (i : ℕ), i ≤ f i) (h : f 0 ≤ n) : ∃ i, f i ≤ n ∧ n < f (i + 1)
```

- `QuarticShift.greedyQuartic` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedyQuartic {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t ^ 16) : ∃ x, x ^ 4 + 10 ≤ n ∧ n < x ^ 4 + 4 * t ^ 12 + 10
```

- `QuarticShift.greedySquare` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedySquare {n t x : ℕ} (ht : 2 ≤ t) (hx : x ^ 4 + 10 ≤ n) (hx' : n < x ^ 4 + 4 * t ^ 12 + 10) :
  ∃ k, 0 < k ∧ x ^ 4 + 9 * k ^ 2 + 1 ≤ n ∧ n < x ^ 4 + 9 * k ^ 2 + 1 + 9 * (2 * t ^ 6 + 1)
```

- `QuarticShift.nearDouble` · line 572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.nearDouble {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t ^ 16) : ∃ m ≤ n, n < m + 27 * t ^ 3 ∧ 1 < a m
```

- `QuarticShift.inertBoth` · line 597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.inertBoth {p : ℕ} (hp : Nat.Prime p) (hp5 : p % 24 = 5) : ¬IsSquare (-2) ∧ ¬IsSquare (-3)
```

- `QuarticShift.inertBlocks` · line 615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.inertBlocks {p m d : ℕ} (hp : Nat.Prime p) (hn : ¬IsSquare (-↑d)) (hdiv : p ∣ m) (he : NormRep d m) :
  p ^ 2 ∣ m
```

- `QuarticShift.pentNorm` · line 629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentNorm {y k r : ℕ} (hr : y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r) : NormRep 3 (4 * (6 * r + 1))
```

- `QuarticShift.progressionBlock` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.progressionBlock (a m x c : ℕ) (hm : 0 < m) (hc : c = 8 ∨ c = 6) :
  ∃ b l,
    0 < l ∧
      ∀ (n : ℕ),
        n ≡ b [MOD l] → n ≡ a [MOD m] ∧ ∀ (r : ℕ), n = x ^ 4 + r → ¬NormRep (if c = 8 then 2 else 3) (4 * (c * r + 1))
```

28 more declarations are in [`st.lean`](lean/st.lean).

### [`st2.lean`](lean/unverified/st2.lean)

**unverified — fails.**

First error

> (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached
> 
> Note: Use `set_option maxHeartbeats <num>` to set the limit.
> 
> Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.

- `smallNorm` · line 24 · unverified · axioms unavailable

```lean
lemma smallNorm {d m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hns : m.sqrt * m.sqrt < m) (h : IsSquare (-(d : ZMod m))) :
    ∃ a b : ℤ, 0 < a ^ 2 + (d : ℤ) * b ^ 2 ∧
      (m : ℤ) ∣ a ^ 2 + (d : ℤ) * b ^ 2 ∧
      a ^ 2 + (d : ℤ) * b ^ 2 < ((d : ℤ) + 1) * m
```

- `intNorm` · line 72 · unverified · axioms unavailable

```lean
lemma intNorm {d m : ℕ} (a b : ℤ) (he : (m : ℤ) = a^2 + d * b^2) :
    NormRep d m
```

- `normOfRoot` · line 78 · unverified · axioms unavailable

```lean
lemma normOfRoot {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1)
    (h : IsSquare (-(d : ZMod m))) : NormRep d m
```

- `local_iff_norm` · line 116 · unverified · axioms unavailable

```lean
lemma local_iff_norm {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) :
    LocalNorm d m ↔ NormRep d m
```

- `parity2` · line 145 · unverified · axioms unavailable

```lean
lemma parity2 {r u v : ℕ} (h : 8*r+1 = u^2+2*v^2) :
    u % 2 = 1 ∧ v % 2 = 0
```

- `squareRep` · line 154 · unverified · axioms unavailable

```lean
lemma squareRep {r : ℕ} (h : LocalNorm 2 (8*r+1)) :
    ∃ y k : ℕ, y*(y+1)/2 + k^2 = r
```

- `squareLocal` · line 164 · unverified · axioms unavailable

```lean
lemma squareLocal {r : ℕ} (h : ∃ y k : ℕ, y*(y+1)/2 + k^2 = r) :
    LocalNorm 2 (8*r+1)
```

- `squareP` · line 173 · unverified · axioms unavailable

```lean
lemma squareP {r x : ℕ} (h : LocalNorm 2 (8*r+1)) (hr : ¬ IsSquare r) :
    ∃ y, P (x^4+r) x y
```

- `pentIdentity` · line 182 · unverified · axioms unavailable

```lean
lemma pentIdentity (k : ℕ) : (6*(k:ℤ)-1)^2 = 24*((k*(3*k-1)/2:ℕ):ℤ)+1
```

- `triIdentity` · line 195 · unverified · axioms unavailable

```lean
lemma triIdentity (y : ℕ) : (2*(y:ℤ)+1)^2 = 8*((y*(y+1)/2:ℕ):ℤ)+1
```

- `pentFromOK` · line 203 · unverified · axioms unavailable

```lean
lemma pentFromOK {r : ℕ} {u v : ℤ} (h : PentOK r u v) :
    ∃ y k : ℕ, 0 < y ∧ (2*(y:ℤ)+1 = |v|) ∧ y*(y+1)/2 + k*(3*k-1)/2 = r
```

- `orient` · line 222 · unverified · axioms unavailable

```lean
lemma orient {r m f : ℕ} (he : 6*r+1 = f*m) (hf : f % 6 = 1)
    (h : LocalNorm 3 m) :
    ∃ a b : ℤ, (m:ℤ) = a^2 + 3*b^2 ∧ 0 ≤ b ∧ a % 3 = 1 ∧ (a+b) % 2 = 1
```

- `sevenPent` · line 250 · unverified · axioms unavailable

```lean
lemma sevenPent {r m : ℕ} (he : 6*r+1 = 7*m) (h : LocalNorm 3 m) :
    ∃ u v, PentOK r u v
```

- `sevenP` · line 268 · unverified · axioms unavailable

```lean
lemma sevenP {x r m : ℕ} (he : 6*r+1 = 7*m) (h : LocalNorm 3 m) :
    ∃ y, P (x^4+r) x y
```

- `finitePairs` · line 274 · unverified · axioms unavailable

```lean
lemma finitePairs (n : ℕ) : Set.Finite {t : ℕ × ℕ | P n t.1 t.2}
```

- `hitP` · line 286 · unverified · axioms unavailable

```lean
lemma hitP {n x : ℕ} (h : Hit n x) : ∃ y, P n x y
```

- `twoHits` · line 292 · unverified · axioms unavailable

```lean
lemma twoHits {n x z : ℕ} (hne : x ≠ z) (h : Hit n x) (h' : Hit n z) :
    1 < a n
```

- `normMul` · line 299 · unverified · axioms unavailable

```lean
lemma normMul {d m n : ℕ} (hm : NormRep d m) (hn : NormRep d n) : NormRep d (m*n)
```

- `normSquare` · line 306 · unverified · axioms unavailable

```lean
lemma normSquare (d c : ℕ) : NormRep d (c^2)
```

- `noBad` · line 312 · unverified · axioms unavailable

```lean
lemma noBad {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) (p : ℕ) : ¬ Bad d m p
```

- `normOfNoBad` · line 328 · unverified · axioms unavailable

```lean
lemma normOfNoBad {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1)
    (h : ∀ p, ¬ Bad d m p) : NormRep d m
```

- `bad_dvd` · line 356 · unverified · axioms unavailable

```lean
lemma bad_dvd {d m p : ℕ} (h : Bad d m p) : p ∣ m
```

- `bad_residue` · line 362 · unverified · axioms unavailable

```lean
lemma bad_residue {r p : ℕ} (h : Bad 2 (8*r+1) p) : p % 8 = 5 ∨ p % 8 = 7
```

- `twoBad` · line 372 · unverified · axioms unavailable

```lean
lemma twoBad {r : ℕ} (hn : ¬LocalNorm 2 (8*r+1)) :
    ∃ p q, p ≠ q ∧ Bad 2 (8*r+1) p ∧ Bad 2 (8*r+1) q
```

- `avoids` · line 412 · unverified · axioms unavailable

```lean
lemma avoids {p n r x : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2)
    (he : n = x^4 + r) (ht : x ≡ trial n p [MOD p]) : ¬p ∣ 8*r+1
```

- `avoidSquare` · line 429 · unverified · axioms unavailable

```lean
lemma avoidSquare (n : ℕ) : ∃ i : ℕ, ∀ x r : ℕ,
    n = x^4+r → x ≡ i [MOD 11] → ¬IsSquare r
```

- `siftClass` · line 447 · unverified · axioms unavailable

```lean
lemma siftClass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p%8 = 5 ∨ p%8 = 7))
    (n : ℕ) : ∃ u < period s, ∀ x : ℕ, x^4 ≤ n → x ≡ u [MOD period s] → Sifted s n x
```

- `siftMany` · line 474 · unverified · axioms unavailable

```lean
lemma siftMany (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p%8 = 5 ∨ p%8 = 7))
    {n : ℕ} (hn : (2*period s)^4 ≤ n) :
    ∃ x z, x ≠ z ∧ Sifted s n x ∧ Sifted s n z
```

- `obstruction` · line 487 · unverified · axioms unavailable

```lean
lemma obstruction {s : Finset ℕ} {n x : ℕ} (hs : Sifted s n x) (hf : ¬ Hit n x) :
    Blocked s n x
```

- `tail_obstruction` · line 494 · unverified · axioms unavailable

```lean
lemma tail_obstruction (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ (p%8 = 5 ∨ p%8 = 7))
    {n : ℕ} (hn : (2*period s)^4 ≤ n) (hf : a n ≤ 1) :
    ∃ x, Blocked s n x ∧ ¬ Hit n x
```

- `doubleShift` · line 504 · unverified · axioms unavailable

```lean
lemma doubleShift (x y k : ℕ) (h : 0 < y+k) :
    1 < a (x^4 + 9*(k^2 + y*(y+1)/2) + 1)
```

- `doubleLocal` · line 526 · unverified · axioms unavailable

```lean
lemma doubleLocal {x m : ℕ} (hm : 0 < m) (h : LocalNorm 2 (8*m+1)) :
    1 < a (x^4 + 9*m + 1)
```

- `greedy` · line 535 · unverified · axioms unavailable

```lean
lemma greedy {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, i ≤ f i) (h : f 0 ≤ n) :
    ∃ i, f i ≤ n ∧ n < f (i+1)
```

- `greedyQuartic` · line 543 · unverified · axioms unavailable

```lean
lemma greedyQuartic {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t^16) :
    ∃ x, x^4+10 ≤ n ∧ n < x^4+4*t^12+10
```

- `greedySquare` · line 558 · unverified · axioms unavailable

```lean
lemma greedySquare {n t x : ℕ} (ht : 2 ≤ t)
    (hx : x^4+10 ≤ n) (hx' : n < x^4+4*t^12+10) :
    ∃ k, 0 < k ∧ x^4+9*k^2+1 ≤ n ∧ n < x^4+9*k^2+1+9*(2*t^6+1)
```

- `nearDouble` · line 572 · unverified · axioms unavailable

```lean
lemma nearDouble {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t^16) :
    ∃ m ≤ n, n < m+27*t^3 ∧ 1 < a m
```

- `inertBoth` · line 597 · unverified · axioms unavailable

```lean
lemma inertBoth {p : ℕ} (hp : Nat.Prime p) (hp5 : p % 24 = 5) :
    ¬ IsSquare (-2 : ZMod p) ∧ ¬ IsSquare (-3 : ZMod p)
```

- `inertBlocks` · line 615 · unverified · axioms unavailable

```lean
lemma inertBlocks {p m d : ℕ} (hp : Nat.Prime p) (hn : ¬ IsSquare (-(d:ZMod p)))
    (hdiv : p ∣ m) (he : NormRep d m) : p^2 ∣ m
```

- `pentNorm` · line 629 · unverified · axioms unavailable

```lean
lemma pentNorm {y k r : ℕ} (hr : y*(y+1)/2 + k*(3*k-1)/2 = r) :
    NormRep 3 (4*(6*r+1))
```

- `progressionBlock` · line 636 · unverified · axioms unavailable

```lean
lemma progressionBlock (a m x c : ℕ) (hm : 0 < m) (hc : c = 8 ∨ c = 6) :
    ∃ b l : ℕ, 0 < l ∧ ∀ n : ℕ, n ≡ b [MOD l] → n ≡ a [MOD m] ∧
      ∀ r, n = x^4+r → ¬ NormRep (if c = 8 then 2 else 3) (4*(c*r+1))
```

29 more declarations are in [`st2.lean`](lean/unverified/st2.lean).

### [`sv.lean`](lean/unverified/sv.lean)

**unverified — fails.**

First error

> failed to prove positivity/nonnegativity/nonzeroness

- `primorialDiv` · line 10 · unverified · axioms unavailable

```lean
lemma primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ s, p^(n/p)) ∣ n.factorial
```

- `logSum` · line 30 · unverified · axioms unavailable

```lean
lemma logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ s, (↑(n/p):ℝ) * Real.log p ≤ (n:ℝ) * Real.log n
```

- `sumWeights` · line 41 · unverified · axioms unavailable

```lean
lemma sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z^2 ∧ w p * p ≤ 32) :
    ∑ p ∈ s, w p ≤ 128
```

- `rate_pos` · line 77 · unverified · axioms unavailable

```lean
lemma rate_pos (p : ℕ) : 0 < rate p
```

- `width_le` · line 80 · unverified · axioms unavailable

```lean
lemma width_le (p : ℕ) : width p ≤ 8
```

- `width_ge` · line 81 · unverified · axioms unavailable

```lean
lemma width_ge (p : ℕ) : 4 ≤ width p
```

- `tBound` · line 91 · unverified · axioms unavailable

```lean
lemma tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : Correct w z s) :
    T w z s ≤ 2^192
```

- `admissible` · line 119 · unverified · axioms unavailable

```lean
lemma admissible {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2 ∧ 3 ≤ rate p * (1-w p)
```

- `half` · line 134 · unverified · axioms unavailable

```lean
lemma half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2
```

- `largeFactor` · line 137 · unverified · axioms unavailable

```lean
lemma largeFactor (r w : ℝ) (hw : 0 ≤ w) (hr : 3 ≤ r*(1-w)) :
    1 + 2*w ≤ (1+r*w)*(1-w)
```

- `vPos` · line 140 · unverified · axioms unavailable

```lean
lemma vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < V w s
```

- `tPos` · line 143 · unverified · axioms unavailable

```lean
lemma tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < T w z s
```

- `compareV` · line 149 · unverified · axioms unavailable

```lean
lemma compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) :
    V w (s.filter (· ≤ z)) ≤ T w z s * V w s
```

- `restrictApprox` · line 182 · unverified · axioms unavailable

```lean
lemma restrictApprox {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
    (ha : Approx F w u (insert p P) X D) (hp : p ∉ P) :
    Approx F w (u.filter (fun i => F p i)) P (X*w p) (D*(p*w p))
```

- `siftDiff` · line 193 · unverified · axioms unavailable

```lean
lemma siftDiff (F : Event) (u P : Finset ℕ) (p : ℕ) :
    ((sift F u (insert p P)).card:ℝ) =
      (sift F u P).card - ((sift F (u.filter (fun i => F p i)) P).card : ℝ)
```

- `estimateTwo` · line 210 · unverified · axioms unavailable

```lean
lemma estimateTwo : Estimate 2
```

- `estimateSmall` · line 229 · unverified · axioms unavailable

```lean
lemma estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w b P)
    {k : ℕ} {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+k) ≤ X) (ha : Approx F w u P X D) :
    2^k * |((sift F u P).card:ℝ) - X*V w P| ≤ X*V w P
```

- `estimateStart` · line 250 · unverified · axioms unavailable

```lean
lemma estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w (b^2) P)
    {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+0) ≤ X) (ha : Approx F w u P X D) :
    2^0 * |((sift F u P).card:ℝ) - X*V w P| ≤ 2*T w (b^2) P*(X*V w P)
```

- `combine` · line 287 · unverified · axioms unavailable

```lean
lemma combine {r x y X T w V : ℝ} {k : ℕ}
    (h1 : 2^(k+1)*|x-X*V| ≤ 2*T*(X*V))
    (h2 : 2^k*|y-X*w*V| ≤ 2*T*(X*w*V))
    (hw : 0 ≤ w) (hl : 3 ≤ r*(1-w)) :
    2^(k+1)*|x-y-X*((1-w)*V)| ≤ 2*((1+r*w)*T)*(X*((1-w)*V))
```

- `estimateStep` · line 301 · unverified · axioms unavailable

```lean
lemma estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) : Estimate (b^2)
```

- `ceiling` · line 350 · unverified · axioms unavailable

```lean
lemma ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b^2 ∧ Estimate b
```

- `positive` · line 370 · unverified · axioms unavailable

```lean
lemma positive {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ}
    (hz : 2 ≤ Z)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p*p ≤ width p)
    (hx : Z^800 ≤ X) (ha : Approx F w u P X 1) : (sift F u P).Nonempty
```

- `combineCongr` · line 391 · unverified · axioms unavailable

```lean
lemma combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ p ∈ s, x ≡ a [MOD p]) : x ≡ a [MOD ∏ p ∈ s, p]
```

- `residueError` · line 405 · unverified · axioms unavailable

```lean
lemma residueError (N m a : ℕ) (hm : 0 < m) :
    |(((range N).filter (fun x => x ≡ a [MOD m])).card:ℝ) - N/(m:ℝ)| ≤ 1
```

- `tupleError` · line 455 · unverified · axioms unavailable

```lean
lemma tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p)
    (t : (p : ℕ) → p ∈ Q → ZMod p) :
    |(((range N).filter (fun i => tuple Q i = t)).card:ℝ) - N/((∏ p ∈ Q, p : ℕ):ℝ)| ≤ 1
```

- `approximation` · line 486 · unverified · axioms unavailable

```lean
lemma approximation (A : Residues) (N : ℕ) (P : Finset ℕ)
    (hs : ∀ p ∈ P, Nat.Prime p) : Approx (event A) (weight A) (range N) P N 1
```

- `avoidSet` · line 510 · unverified · axioms unavailable

```lean
lemma avoidSet {P : Finset ℕ} {Z N : ℕ} (A : Residues) (hz : 2 ≤ Z) (hN : Z^800 ≤ N)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ width p) :
    ∃ i < N, ∀ p ∈ P, (i:ZMod p) ∉ A p
```

- `quarticCard` · line 532 · unverified · axioms unavailable

```lean
lemma quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (quarticSet n a p).card ≤ 4
```

- `quarticMem` · line 538 · unverified · axioms unavailable

```lean
lemma quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p)
    (he : n = (a+385*i)^4+r) (hd : p ∣ 8*r+1) : (i:ZMod p) ∈ quarticSet n a p
```

- `roughProgression` · line 559 · unverified · axioms unavailable

```lean
lemma roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
    ∃ i < Z^800, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8*r+1
```

### [`tailtest.lean`](lean/unverified/tailtest.lean)

**unverified — fails.**

First error

> Type mismatch
>   this
> has type
>   u = 6 * (u / 6) + 5
> of sort `Prop` but is expected to have type
>   ℤ
> of sort `Type`

- `smallNorm` · line 24 · unverified · axioms unavailable

```lean
lemma smallNorm {d m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hns : m.sqrt * m.sqrt < m) (h : IsSquare (-(d : ZMod m))) :
    ∃ a b : ℤ, 0 < a ^ 2 + (d : ℤ) * b ^ 2 ∧
      (m : ℤ) ∣ a ^ 2 + (d : ℤ) * b ^ 2 ∧
      a ^ 2 + (d : ℤ) * b ^ 2 < ((d : ℤ) + 1) * m
```

- `intNorm` · line 72 · unverified · axioms unavailable

```lean
lemma intNorm {d m : ℕ} (a b : ℤ) (he : (m : ℤ) = a^2 + d * b^2) :
    NormRep d m
```

- `normOfRoot` · line 78 · unverified · axioms unavailable

```lean
lemma normOfRoot {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1)
    (h : IsSquare (-(d : ZMod m))) : NormRep d m
```

- `local_iff_norm` · line 116 · unverified · axioms unavailable

```lean
lemma local_iff_norm {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) :
    LocalNorm d m ↔ NormRep d m
```

- `parity2` · line 145 · unverified · axioms unavailable

```lean
lemma parity2 {r u v : ℕ} (h : 8*r+1 = u^2+2*v^2) :
    u % 2 = 1 ∧ v % 2 = 0
```

- `squareRep` · line 154 · unverified · axioms unavailable

```lean
lemma squareRep {r : ℕ} (h : LocalNorm 2 (8*r+1)) :
    ∃ y k : ℕ, y*(y+1)/2 + k^2 = r
```

- `squareLocal` · line 164 · unverified · axioms unavailable

```lean
lemma squareLocal {r : ℕ} (h : ∃ y k : ℕ, y*(y+1)/2 + k^2 = r) :
    LocalNorm 2 (8*r+1)
```

- `squareP` · line 173 · unverified · axioms unavailable

```lean
lemma squareP {r x : ℕ} (h : LocalNorm 2 (8*r+1)) (hr : ¬ IsSquare r) :
    ∃ y, P (x^4+r) x y
```

- `pentIdentity` · line 182 · unverified · axioms unavailable

```lean
lemma pentIdentity (k : ℕ) : (6*(k:ℤ)-1)^2 = 24*((k*(3*k-1)/2:ℕ):ℤ)+1
```

- `triIdentity` · line 195 · unverified · axioms unavailable

```lean
lemma triIdentity (y : ℕ) : (2*(y:ℤ)+1)^2 = 8*((y*(y+1)/2:ℕ):ℤ)+1
```

- `pentFromOK` · line 203 · unverified · axioms unavailable

```lean
lemma pentFromOK {r : ℕ} {u v : ℤ} (h : PentOK r u v) :
    ∃ y k : ℕ, 0 < y ∧ (2*(y:ℤ)+1 = |v|) ∧ y*(y+1)/2 + k*(3*k-1)/2 = r
```

- `orient` · line 222 · unverified · axioms unavailable

```lean
lemma orient {r m f : ℕ} (he : 6*r+1 = f*m) (hf : f % 6 = 1)
    (h : LocalNorm 3 m) :
    ∃ a b : ℤ, (m:ℤ) = a^2 + 3*b^2 ∧ 0 ≤ b ∧ a % 3 = 1 ∧ (a+b) % 2 = 1
```

- `sevenPent` · line 250 · unverified · axioms unavailable

```lean
lemma sevenPent {r m : ℕ} (he : 6*r+1 = 7*m) (h : LocalNorm 3 m) :
    ∃ u v, PentOK r u v
```

- `sevenP` · line 268 · unverified · axioms unavailable

```lean
lemma sevenP {x r m : ℕ} (he : 6*r+1 = 7*m) (h : LocalNorm 3 m) :
    ∃ y, P (x^4+r) x y
```

- `finitePairs` · line 274 · unverified · axioms unavailable

```lean
lemma finitePairs (n : ℕ) : Set.Finite {t : ℕ × ℕ | P n t.1 t.2}
```

- `hitP` · line 286 · unverified · axioms unavailable

```lean
lemma hitP {n x : ℕ} (h : Hit n x) : ∃ y, P n x y
```

- `twoHits` · line 292 · unverified · axioms unavailable

```lean
lemma twoHits {n x z : ℕ} (hne : x ≠ z) (h : Hit n x) (h' : Hit n z) :
    1 < a n
```

- `normMul` · line 299 · unverified · axioms unavailable

```lean
lemma normMul {d m n : ℕ} (hm : NormRep d m) (hn : NormRep d n) : NormRep d (m*n)
```

- `normSquare` · line 306 · unverified · axioms unavailable

```lean
lemma normSquare (d c : ℕ) : NormRep d (c^2)
```

- `noBad` · line 312 · unverified · axioms unavailable

```lean
lemma noBad {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) (p : ℕ) : ¬ Bad d m p
```

- `normOfNoBad` · line 328 · unverified · axioms unavailable

```lean
lemma normOfNoBad {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1)
    (h : ∀ p, ¬ Bad d m p) : NormRep d m
```

- `bad_dvd` · line 356 · unverified · axioms unavailable

```lean
lemma bad_dvd {d m p : ℕ} (h : Bad d m p) : p ∣ m
```

- `bad_residue` · line 362 · unverified · axioms unavailable

```lean
lemma bad_residue {r p : ℕ} (h : Bad 2 (8*r+1) p) : p % 8 = 5 ∨ p % 8 = 7
```

- `twoBad` · line 372 · unverified · axioms unavailable

```lean
lemma twoBad {r : ℕ} (hn : ¬LocalNorm 2 (8*r+1)) :
    ∃ p q, p ≠ q ∧ Bad 2 (8*r+1) p ∧ Bad 2 (8*r+1) q
```

- `avoids` · line 412 · unverified · axioms unavailable

```lean
lemma avoids {p n r x : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2)
    (he : n = x^4 + r) (ht : x ≡ trial n p [MOD p]) : ¬p ∣ 8*r+1
```

- `avoidSquare` · line 429 · unverified · axioms unavailable

```lean
lemma avoidSquare (n : ℕ) : ∃ i : ℕ, ∀ x r : ℕ,
    n = x^4+r → x ≡ i [MOD 11] → ¬IsSquare r
```

- `siftClass` · line 447 · unverified · axioms unavailable

```lean
lemma siftClass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p%8 = 5 ∨ p%8 = 7))
    (n : ℕ) : ∃ u < period s, ∀ x : ℕ, x^4 ≤ n → x ≡ u [MOD period s] → Sifted s n x
```

- `siftMany` · line 474 · unverified · axioms unavailable

```lean
lemma siftMany (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p%8 = 5 ∨ p%8 = 7))
    {n : ℕ} (hn : (2*period s)^4 ≤ n) :
    ∃ x z, x ≠ z ∧ Sifted s n x ∧ Sifted s n z
```

- `obstruction` · line 487 · unverified · axioms unavailable

```lean
lemma obstruction {s : Finset ℕ} {n x : ℕ} (hs : Sifted s n x) (hf : ¬ Hit n x) :
    Blocked s n x
```

- `tail_obstruction` · line 494 · unverified · axioms unavailable

```lean
lemma tail_obstruction (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ (p%8 = 5 ∨ p%8 = 7))
    {n : ℕ} (hn : (2*period s)^4 ≤ n) (hf : a n ≤ 1) :
    ∃ x, Blocked s n x ∧ ¬ Hit n x
```

- `doubleShift` · line 504 · unverified · axioms unavailable

```lean
lemma doubleShift (x y k : ℕ) (h : 0 < y+k) :
    1 < a (x^4 + 9*(k^2 + y*(y+1)/2) + 1)
```

- `doubleLocal` · line 526 · unverified · axioms unavailable

```lean
lemma doubleLocal {x m : ℕ} (hm : 0 < m) (h : LocalNorm 2 (8*m+1)) :
    1 < a (x^4 + 9*m + 1)
```

- `greedy` · line 535 · unverified · axioms unavailable

```lean
lemma greedy {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, i ≤ f i) (h : f 0 ≤ n) :
    ∃ i, f i ≤ n ∧ n < f (i+1)
```

- `greedyQuartic` · line 543 · unverified · axioms unavailable

```lean
lemma greedyQuartic {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t^16) :
    ∃ x, x^4+10 ≤ n ∧ n < x^4+4*t^12+10
```

- `greedySquare` · line 558 · unverified · axioms unavailable

```lean
lemma greedySquare {n t x : ℕ} (ht : 2 ≤ t)
    (hx : x^4+10 ≤ n) (hx' : n < x^4+4*t^12+10) :
    ∃ k, 0 < k ∧ x^4+9*k^2+1 ≤ n ∧ n < x^4+9*k^2+1+9*(2*t^6+1)
```

- `nearDouble` · line 572 · unverified · axioms unavailable

```lean
lemma nearDouble {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t^16) :
    ∃ m ≤ n, n < m+27*t^3 ∧ 1 < a m
```

- `inertBoth` · line 597 · unverified · axioms unavailable

```lean
lemma inertBoth {p : ℕ} (hp : Nat.Prime p) (hp5 : p % 24 = 5) :
    ¬ IsSquare (-2 : ZMod p) ∧ ¬ IsSquare (-3 : ZMod p)
```

- `inertBlocks` · line 615 · unverified · axioms unavailable

```lean
lemma inertBlocks {p m d : ℕ} (hp : Nat.Prime p) (hn : ¬ IsSquare (-(d:ZMod p)))
    (hdiv : p ∣ m) (he : NormRep d m) : p^2 ∣ m
```

- `pentNorm` · line 629 · unverified · axioms unavailable

```lean
lemma pentNorm {y k r : ℕ} (hr : y*(y+1)/2 + k*(3*k-1)/2 = r) :
    NormRep 3 (4*(6*r+1))
```

- `progressionBlock` · line 636 · unverified · axioms unavailable

```lean
lemma progressionBlock (a m x c : ℕ) (hm : 0 < m) (hc : c = 8 ∨ c = 6) :
    ∃ b l : ℕ, 0 < l ∧ ∀ n : ℕ, n ≡ b [MOD l] → n ≡ a [MOD m] ∧
      ∀ r, n = x^4+r → ¬ NormRep (if c = 8 then 2 else 3) (4*(c*r+1))
```

8 more declarations are in [`tailtest.lean`](lean/unverified/tailtest.lean).

### [`test.lean`](lean/test.lean)

**verified.**

- `QuarticShift.smallNorm` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.smallNorm {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (hns : m.sqrt * m.sqrt < m) (h : IsSquare (-↑d)) :
  ∃ a b, 0 < a ^ 2 + ↑d * b ^ 2 ∧ ↑m ∣ a ^ 2 + ↑d * b ^ 2 ∧ a ^ 2 + ↑d * b ^ 2 < (↑d + 1) * ↑m
```

- `QuarticShift.intNorm` · line 72 · verified · axioms `propext`

```lean
QuarticShift.intNorm {d m : ℕ} (a b : ℤ) (he : ↑m = a ^ 2 + ↑d * b ^ 2) : NormRep d m
```

- `QuarticShift.normOfRoot` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.normOfRoot {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : IsSquare (-↑d)) : NormRep d m
```

- `QuarticShift.local_iff_norm` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local_iff_norm {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) : LocalNorm d m ↔ NormRep d m
```

- `QuarticShift.parity2` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.parity2 {r u v : ℕ} (h : 8 * r + 1 = u ^ 2 + 2 * v ^ 2) : u % 2 = 1 ∧ v % 2 = 0
```

- `QuarticShift.squareRep` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareRep {r : ℕ} (h : LocalNorm 2 (8 * r + 1)) : ∃ y k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.squareLocal` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareLocal {r : ℕ} (h : ∃ y k, y * (y + 1) / 2 + k ^ 2 = r) : LocalNorm 2 (8 * r + 1)
```

- `QuarticShift.squareP` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.squareP {r x : ℕ} (h : LocalNorm 2 (8 * r + 1)) (hr : ¬IsSquare r) : ∃ y, P (x ^ 4 + r) x y
```

- `QuarticShift.pentIdentity` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentIdentity (k : ℕ) : (6 * ↑k - 1) ^ 2 = 24 * ↑(k * (3 * k - 1) / 2) + 1
```

- `QuarticShift.triIdentity` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.triIdentity (y : ℕ) : (2 * ↑y + 1) ^ 2 = 8 * ↑(y * (y + 1) / 2) + 1
```

- `QuarticShift.pentFromOK` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentFromOK {r : ℕ} {u v : ℤ} (h : PentOK r u v) :
  ∃ y k, 0 < y ∧ 2 * ↑y + 1 = |v| ∧ y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.orient` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.orient {r m f : ℕ} (he : 6 * r + 1 = f * m) (hf : f % 6 = 1) (h : LocalNorm 3 m) :
  ∃ a b, ↑m = a ^ 2 + 3 * b ^ 2 ∧ 0 ≤ b ∧ a % 3 = 1 ∧ (a + b) % 2 = 1
```

- `QuarticShift.sevenPent` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sevenPent {r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : LocalNorm 3 m) : ∃ u v, PentOK r u v
```

- `QuarticShift.sevenP` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sevenP {x r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : LocalNorm 3 m) : ∃ y, P (x ^ 4 + r) x y
```

- `QuarticShift.finitePairs` · line 274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.finitePairs (n : ℕ) : {t | P n t.1 t.2}.Finite
```

- `QuarticShift.hitP` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.hitP {n x : ℕ} (h : Hit n x) : ∃ y, P n x y
```

- `QuarticShift.twoHits` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.twoHits {n x z : ℕ} (hne : x ≠ z) (h : Hit n x) (h' : Hit n z) : 1 < a n
```

- `QuarticShift.normMul` · line 299 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.normMul {d m n : ℕ} (hm : NormRep d m) (hn : NormRep d n) : NormRep d (m * n)
```

- `QuarticShift.normSquare` · line 306 · verified · axioms `propext`

```lean
QuarticShift.normSquare (d c : ℕ) : NormRep d (c ^ 2)
```

- `QuarticShift.noBad` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.noBad {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) (p : ℕ) : ¬Bad d m p
```

- `QuarticShift.normOfNoBad` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.normOfNoBad {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : ∀ (p : ℕ), ¬Bad d m p) : NormRep d m
```

- `QuarticShift.bad_dvd` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.bad_dvd {d m p : ℕ} (h : Bad d m p) : p ∣ m
```

- `QuarticShift.bad_residue` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.bad_residue {r p : ℕ} (h : Bad 2 (8 * r + 1) p) : p % 8 = 5 ∨ p % 8 = 7
```

- `QuarticShift.twoBad` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.twoBad {r : ℕ} (hn : ¬LocalNorm 2 (8 * r + 1)) : ∃ p q, p ≠ q ∧ Bad 2 (8 * r + 1) p ∧ Bad 2 (8 * r + 1) q
```

- `QuarticShift.avoids` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoids {p n r x : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (he : n = x ^ 4 + r) (ht : x ≡ trial n p [MOD p]) :
  ¬p ∣ 8 * r + 1
```

- `QuarticShift.avoidSquare` · line 429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoidSquare (n : ℕ) : ∃ i, ∀ (x r : ℕ), n = x ^ 4 + r → x ≡ i [MOD 11] → ¬IsSquare r
```

- `QuarticShift.siftClass` · line 447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.siftClass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) (n : ℕ) :
  ∃ u < period s, ∀ (x : ℕ), x ^ 4 ≤ n → x ≡ u [MOD period s] → Sifted s n x
```

- `QuarticShift.siftMany` · line 474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.siftMany (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) {n : ℕ}
  (hn : (2 * period s) ^ 4 ≤ n) : ∃ x z, x ≠ z ∧ Sifted s n x ∧ Sifted s n z
```

- `QuarticShift.obstruction` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.obstruction {s : Finset ℕ} {n x : ℕ} (hs : Sifted s n x) (hf : ¬Hit n x) : Blocked s n x
```

- `QuarticShift.tail_obstruction` · line 494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.tail_obstruction (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p % 8 = 5 ∨ p % 8 = 7)) {n : ℕ}
  (hn : (2 * period s) ^ 4 ≤ n) (hf : a n ≤ 1) : ∃ x, Blocked s n x ∧ ¬Hit n x
```

- `QuarticShift.doubleShift` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleShift (x y k : ℕ) (h : 0 < y + k) : 1 < a (x ^ 4 + 9 * (k ^ 2 + y * (y + 1) / 2) + 1)
```

- `QuarticShift.doubleLocal` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.doubleLocal {x m : ℕ} (hm : 0 < m) (h : LocalNorm 2 (8 * m + 1)) : 1 < a (x ^ 4 + 9 * m + 1)
```

- `QuarticShift.greedy` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedy {f : ℕ → ℕ} {n : ℕ} (hf : ∀ (i : ℕ), i ≤ f i) (h : f 0 ≤ n) : ∃ i, f i ≤ n ∧ n < f (i + 1)
```

- `QuarticShift.greedyQuartic` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedyQuartic {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t ^ 16) : ∃ x, x ^ 4 + 10 ≤ n ∧ n < x ^ 4 + 4 * t ^ 12 + 10
```

- `QuarticShift.greedySquare` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.greedySquare {n t x : ℕ} (ht : 2 ≤ t) (hx : x ^ 4 + 10 ≤ n) (hx' : n < x ^ 4 + 4 * t ^ 12 + 10) :
  ∃ k, 0 < k ∧ x ^ 4 + 9 * k ^ 2 + 1 ≤ n ∧ n < x ^ 4 + 9 * k ^ 2 + 1 + 9 * (2 * t ^ 6 + 1)
```

- `QuarticShift.nearDouble` · line 572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.nearDouble {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t ^ 16) : ∃ m ≤ n, n < m + 27 * t ^ 3 ∧ 1 < a m
```

- `QuarticShift.inertBoth` · line 597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.inertBoth {p : ℕ} (hp : Nat.Prime p) (hp5 : p % 24 = 5) : ¬IsSquare (-2) ∧ ¬IsSquare (-3)
```

- `QuarticShift.inertBlocks` · line 615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.inertBlocks {p m d : ℕ} (hp : Nat.Prime p) (hn : ¬IsSquare (-↑d)) (hdiv : p ∣ m) (he : NormRep d m) :
  p ^ 2 ∣ m
```

- `QuarticShift.pentNorm` · line 629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.pentNorm {y k r : ℕ} (hr : y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r) : NormRep 3 (4 * (6 * r + 1))
```

- `QuarticShift.progressionBlock` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.progressionBlock (a m x c : ℕ) (hm : 0 < m) (hc : c = 8 ∨ c = 6) :
  ∃ b l,
    0 < l ∧
      ∀ (n : ℕ),
        n ≡ b [MOD l] → n ≡ a [MOD m] ∧ ∀ (r : ℕ), n = x ^ 4 + r → ¬NormRep (if c = 8 then 2 else 3) (4 * (c * r + 1))
```

2 more declarations are in [`test.lean`](lean/test.lean).

## Beaten and unfiled work

- [`oeis-a262944.lean`](unfiled/oeis-a262944.lean) · unfiled · Proof attempt for A262944: Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x^4 - y*(y+1)/2 is a square or a pentagonal number. · `type_of% @OMA.S_oeis_a262944.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
