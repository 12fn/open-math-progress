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

- `QuarticShift.avoidFinite` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoidFinite (B : ℕ) : ∃ a m, 0 < m ∧ ∀ (n : ℕ), n ≡ a [MOD m] → ∀ x < B, ∀ (y : ℕ), ¬P n x y
```

- `QuarticShift.unboundedShift` · line 690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.unboundedShift (B L : ℕ) : ∃ n > L, ∀ x < B, ∀ (y : ℕ), ¬P n x y
```

- `QuarticShift.Progressions.Rcongr` · line 699 · verified · axioms `propext`

```lean
QuarticShift.Progressions.Rcongr {m x k v a b c : ℕ} (hx : x ≡ a [MOD m]) (hk : k ≡ b [MOD m]) (hv : v ≡ c [MOD m]) :
  QuarticShift.Progressions.R x k v ≡ QuarticShift.Progressions.R a b c [MOD m]
```

- `QuarticShift.Progressions.primeStart` · line 707 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.primeStart (p n : ℕ) (hp : Nat.Prime p) :
  ∃ x k v, QuarticShift.Progressions.Regular p n x ∧ QuarticShift.Progressions.R x k v ≡ n [MOD p]
```

- `QuarticShift.Progressions.correction` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.correction {p n x k v : ℕ} (hp : Nat.Prime p) (hr : QuarticShift.Progressions.Regular p n x)
  (h : QuarticShift.Progressions.R x k v ≡ n [MOD p]) (a : ℤ) : ∃ i j, ↑p ∣ a - 2 * ↑k * ↑i - (4 * ↑v + 1) * ↑j
```

- `QuarticShift.Progressions.liftOne` · line 766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.liftOne {p n x k v m : ℕ} (hp : Nat.Prime p) (hr : QuarticShift.Progressions.Regular p n x)
  (hd : p ∣ m) (h : QuarticShift.Progressions.R x k v ≡ n [MOD m]) :
  ∃ u w, QuarticShift.Progressions.R x u w ≡ n [MOD m * p]
```

- `QuarticShift.Progressions.primePower` · line 778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.primePower (p n e : ℕ) (hp : Nat.Prime p) :
  ∃ x k v, QuarticShift.Progressions.R x k v ≡ n [MOD p ^ e]
```

- `QuarticShift.Progressions.allModuli` · line 791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.allModuli (m n : ℕ) (hm : 0 < m) : ∃ x k v, QuarticShift.Progressions.R x k v ≡ n [MOD m]
```

- `QuarticShift.Progressions.rotateDouble` · line 806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotateDouble (m x k v : ℕ) (h : 2 * v + 1 < 4 * m * k) :
  1 < a (QuarticShift.Progressions.rotated m x k v)
```

- `QuarticShift.Progressions.rotateMod` · line 828 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotateMod (m x k v : ℕ) :
  QuarticShift.Progressions.rotated m x k v ≡ QuarticShift.Progressions.R x k v [MOD m]
```

- `QuarticShift.Progressions.rotatedBound` · line 832 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotatedBound {m x k v : ℕ} (hx : x < m) (hk : k < 2 * m) (hv : v < m) :
  QuarticShift.Progressions.rotated m x k v < 65 * m ^ 4
```

- `QuarticShift.Progressions.residueDouble` · line 844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.residueDouble (m n : ℕ) (hm : 0 < m) : ∃ N < 65 * m ^ 4, N ≡ n [MOD m] ∧ 1 < a N
```

- `QuarticShift.Progressions.frequentDouble` · line 857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.frequentDouble (m n L : ℕ) (hm : 0 < m) : ∃ N > L, N ≡ n [MOD m] ∧ 1 < a N
```

- `QuarticShift.Sieve.primorialDiv` · line 880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) : ∏ p ∈ s, p ^ (n / p) ∣ n.factorial
```

- `QuarticShift.Sieve.logSum` · line 900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
  ∑ p ∈ s, ↑(n / p) * Real.log ↑p ≤ ↑n * Real.log ↑n
```

- `QuarticShift.Sieve.sumWeights` · line 911 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
  (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z ^ 2 ∧ w p * ↑p ≤ 32) : ∑ p ∈ s, w p ≤ 128
```

- `QuarticShift.Sieve.rate_pos` · line 947 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.rate_pos (p : ℕ) : 0 < QuarticShift.Sieve.rate p
```

- `QuarticShift.Sieve.width_le` · line 950 · verified · axioms none

```lean
QuarticShift.Sieve.width_le (p : ℕ) : QuarticShift.Sieve.width p ≤ 8
```

- `QuarticShift.Sieve.width_ge` · line 951 · verified · axioms none

```lean
QuarticShift.Sieve.width_ge (p : ℕ) : 4 ≤ QuarticShift.Sieve.width p
```

- `QuarticShift.Sieve.tBound` · line 961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : QuarticShift.Sieve.Correct w z s) :
  QuarticShift.Sieve.T w z s ≤ 2 ^ 192
```

- `QuarticShift.Sieve.admissible` · line 989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.admissible {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) {p : ℕ}
  (hp : p ∈ s) : w p ≤ 1 / 2 ∧ 3 ≤ QuarticShift.Sieve.rate p * (1 - w p)
```

- `QuarticShift.Sieve.half` · line 1004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) {p : ℕ}
  (hp : p ∈ s) : w p ≤ 1 / 2
```

- `QuarticShift.Sieve.largeFactor` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.largeFactor (r w : ℝ) (hw : 0 ≤ w) (hr : 3 ≤ r * (1 - w)) : 1 + 2 * w ≤ (1 + r * w) * (1 - w)
```

- `QuarticShift.Sieve.vPos` · line 1010 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) :
  0 < QuarticShift.Sieve.V w s
```

- `QuarticShift.Sieve.tPos` · line 1013 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) :
  0 < QuarticShift.Sieve.T w z s
```

- `QuarticShift.Sieve.compareV` · line 1020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) :
  QuarticShift.Sieve.V w ({x ∈ s | x ≤ z}) ≤ QuarticShift.Sieve.T w z s * QuarticShift.Sieve.V w s
```

- `QuarticShift.Sieve.restrictApprox` · line 1053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.restrictApprox {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
  (ha : QuarticShift.Sieve.Approx F w u (insert p P) X D) (hp : p ∉ P) :
  QuarticShift.Sieve.Approx F w ({i ∈ u | F p i = true}) P (X * w p) (D * (↑p * w p))
```

- `QuarticShift.Sieve.siftDiff` · line 1064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.siftDiff (F : QuarticShift.Sieve.Event) (u P : Finset ℕ) (p : ℕ) :
  ↑(QuarticShift.Sieve.sift F u (insert p P)).card =
    ↑(QuarticShift.Sieve.sift F u P).card - ↑(QuarticShift.Sieve.sift F ({i ∈ u | F p i = true}) P).card
```

- `QuarticShift.Sieve.estimateTwo` · line 1081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateTwo : QuarticShift.Sieve.Estimate 2
```

- `QuarticShift.Sieve.estimateSmall` · line 1100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : QuarticShift.Sieve.Estimate b)
  {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : QuarticShift.Sieve.Correct w b P) {k : ℕ}
  {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + k) ≤ X)
  (ha : QuarticShift.Sieve.Approx F w u P X D) :
  2 ^ k * |↑(QuarticShift.Sieve.sift F u P).card - X * QuarticShift.Sieve.V w P| ≤ X * QuarticShift.Sieve.V w P
```

- `QuarticShift.Sieve.estimateStart` · line 1121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : QuarticShift.Sieve.Estimate b)
  {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : QuarticShift.Sieve.Correct w (b ^ 2) P) {u : Finset ℕ}
  {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + 0) ≤ X) (ha : QuarticShift.Sieve.Approx F w u P X D) :
  2 ^ 0 * |↑(QuarticShift.Sieve.sift F u P).card - X * QuarticShift.Sieve.V w P| ≤
    2 * QuarticShift.Sieve.T w (b ^ 2) P * (X * QuarticShift.Sieve.V w P)
```

- `QuarticShift.Sieve.combine` · line 1158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combine {r x y X T w V : ℝ} {k : ℕ} (h1 : 2 ^ (k + 1) * |x - X * V| ≤ 2 * T * (X * V))
  (h2 : 2 ^ k * |y - X * w * V| ≤ 2 * T * (X * w * V)) (hw : 0 ≤ w) (hl : 3 ≤ r * (1 - w)) :
  2 ^ (k + 1) * |x - y - X * ((1 - w) * V)| ≤ 2 * ((1 + r * w) * T) * (X * ((1 - w) * V))
```

- `QuarticShift.Sieve.estimateStep` · line 1172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : QuarticShift.Sieve.Estimate b) :
  QuarticShift.Sieve.Estimate (b ^ 2)
```

- `QuarticShift.Sieve.ceiling` · line 1221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b ^ 2 ∧ QuarticShift.Sieve.Estimate b
```

- `QuarticShift.Sieve.positive` · line 1241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.positive {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ} (hz : 2 ≤ Z)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p * ↑p ≤ ↑(QuarticShift.Sieve.width p)) (hx : Z ^ 800 ≤ X)
  (ha : QuarticShift.Sieve.Approx F w u P (↑X) 1) : (QuarticShift.Sieve.sift F u P).Nonempty
```

- `QuarticShift.Sieve.combineCongr` · line 1262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h : ∀ p ∈ s, x ≡ a [MOD p]) :
  x ≡ a [MOD ∏ p ∈ s, p]
```

- `QuarticShift.Sieve.residueError` · line 1276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.residueError (N m a : ℕ) (hm : 0 < m) : |↑{x ∈ Finset.range N | x ≡ a [MOD m]}.card - ↑N / ↑m| ≤ 1
```

- `QuarticShift.Sieve.tupleError` · line 1326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p) (t : (p : ℕ) → p ∈ Q → ZMod p) :
  |↑{i ∈ Finset.range N | QuarticShift.Sieve.tuple Q i = t}.card - ↑N / ↑(∏ p ∈ Q, p)| ≤ 1
```

- `QuarticShift.Sieve.approximation` · line 1357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.approximation (A : QuarticShift.Sieve.Residues) (N : ℕ) (P : Finset ℕ) (hs : ∀ p ∈ P, Nat.Prime p) :
  QuarticShift.Sieve.Approx (QuarticShift.Sieve.event A) (QuarticShift.Sieve.weight A) (Finset.range N) P (↑N) 1
```

- `QuarticShift.Sieve.avoidSet` · line 1381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidSet {P : Finset ℕ} {Z N : ℕ} (A : QuarticShift.Sieve.Residues) (hz : 2 ≤ Z) (hN : Z ^ 800 ≤ N)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ QuarticShift.Sieve.width p) : ∃ i < N, ∀ p ∈ P, ↑i ∉ A p
```

- `QuarticShift.Sieve.quarticCard` · line 1403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (QuarticShift.Sieve.quarticSet n a p).card ≤ 4
```

- `QuarticShift.Sieve.quarticMem` · line 1409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p) (he : n = (a + 385 * i) ^ 4 + r)
  (hd : p ∣ 8 * r + 1) : ↑i ∈ QuarticShift.Sieve.quarticSet n a p
```

- `QuarticShift.Sieve.roughProgression` · line 1430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
  ∃ i < Z ^ 800, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8 * r + 1
```

- `QuarticShift.Sieve.relative` · line 1446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.relative {A : QuarticShift.Sieve.Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z)
  (hs : QuarticShift.Sieve.Allowed A Z P) (hd : 0 ≤ D) (hx : D * ↑Z ^ 800 ≤ X)
  (ha : QuarticShift.Sieve.Approx (QuarticShift.Sieve.event A) (QuarticShift.Sieve.weight A) u P X D) :
  have M := X * QuarticShift.Sieve.V (QuarticShift.Sieve.weight A) P;
  M ≤ 2 * ↑(QuarticShift.Sieve.sift (QuarticShift.Sieve.event A) u P).card ∧
    ↑(QuarticShift.Sieve.sift (QuarticShift.Sieve.event A) u P).card ≤ 2 * M
```

- `QuarticShift.Sieve.extraCost` · line 1472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.extraCost {A : QuarticShift.Sieve.Residues} {P : Finset ℕ} {Z q R : ℕ} (hz : 2 ≤ Z)
  (hs : QuarticShift.Sieve.Allowed A Z P) (hq : Nat.Prime q) (hl : Z < q) (hb : (A q).card ≤ R) :
  ↑{i ∈ QuarticShift.Sieve.sift (QuarticShift.Sieve.event A) (Finset.range (Z ^ 801)) P |
          QuarticShift.Sieve.event A q i = true}.card ≤
    2 * ↑R * ↑Z ^ 800 * QuarticShift.Sieve.V (QuarticShift.Sieve.weight A) P
```

- `QuarticShift.Sieve.avoidMore` · line 1516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidMore {A : QuarticShift.Sieve.Residues} {P E : Finset ℕ} {Z R : ℕ} (hz : 2 ≤ Z)
  (hs : QuarticShift.Sieve.Allowed A Z P) (hE : ∀ p ∈ E, Nat.Prime p ∧ Z < p ∧ (A p).card ≤ R)
  (hsize : 4 * R * E.card < Z) : ∃ i < Z ^ 801, ∀ p ∈ P ∪ E, ↑i ∉ A p
```

- `QuarticShift.Sieve.roughExtra` · line 1565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ) (hE : 16 * E.card < Z) :
  ∃ i < Z ^ 801, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z ∨ p ∈ E → ¬p ∣ 8 * r + 1
```

- `QuarticShift.Waves.closeTwo` · line 1598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.closeTwo {s : Finset ℕ} {ε : ℝ} (e : ℕ → ℝ) (hε : 0 < ε) (hL : 2 ≤ s.card)
  (he : ∀ h ∈ s, |e h| ≤ ε) : ∃ i ∈ s, ∃ j ∈ s, i < j ∧ |e j - e i| * ↑s.card ≤ 5 * ε
```

- `QuarticShift.Waves.firstDenom` · line 1629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.firstDenom {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ Finset.range M) (hε : 0 < ε) (hL : 2 ≤ s.card)
  (he : ∀ h ∈ s, QuarticShift.Waves.Near (↑h * α) ε) :
  ∃ q, 0 < q ∧ q ≤ M ∧ QuarticShift.Waves.Near (↑q * α) (5 * ε / ↑s.card)
```

- `QuarticShift.Waves.minimalGap` · line 1640 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.minimalGap {α T : ℝ} {q i j : ℕ} {a b c : ℤ} (ha : |↑q * α - ↑a| ≤ T)
  (hmin : ∀ (m : ℕ), 0 < m → m < q → ¬QuarticShift.Waves.Near (↑m * α) T) (hij : i < j) (hd : j - i < q)
  (ht : ↑q * b - a * ↑i = ↑q * c - a * ↑j) : False
```

- `QuarticShift.Waves.integerCount` · line 1658 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.integerCount (R : ℝ) (hr : 0 ≤ R) : ↑(Finset.Icc (-⌊R⌋) ⌊R⌋).card ≤ 2 * R + 1
```

- `QuarticShift.Waves.concentration` · line 1667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.concentration {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ Finset.range M) (hε : 0 < ε)
  (hL : 2 ≤ s.card) (hsize : 32 * ↑M * ε < ↑s.card) (he : ∀ h ∈ s, QuarticShift.Waves.Near (↑h * α) ε) :
  ∃ q, 0 < q ∧ q * s.card ≤ 8 * M ∧ QuarticShift.Waves.Near (↑q * α) (5 * ε / ↑s.card)
```

- `QuarticShift.Waves.phase_add` · line 1733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_add (x y : ℝ) :
  QuarticShift.Waves.phase (x + y) = QuarticShift.Waves.phase x * QuarticShift.Waves.phase y
```

- `QuarticShift.Waves.phase_norm` · line 1740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_norm (x : ℝ) : ‖QuarticShift.Waves.phase x‖ = 1
```

- `QuarticShift.Waves.phase_int` · line 1742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_int (a : ℤ) : QuarticShift.Waves.phase ↑a = 1
```

- `QuarticShift.Waves.phase_neg` · line 1748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_neg (x : ℝ) : QuarticShift.Waves.phase (-x) = (starRingEnd ℂ) (QuarticShift.Waves.phase x)
```

- `QuarticShift.Waves.phase_sub` · line 1753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_sub (x y : ℝ) :
  QuarticShift.Waves.phase (x - y) = QuarticShift.Waves.phase x * (starRingEnd ℂ) (QuarticShift.Waves.phase y)
```

- `QuarticShift.Waves.waveBound` · line 1756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.waveBound (P : ℕ → ℝ) (N : ℕ) : ‖QuarticShift.Waves.wave P N‖ ≤ ↑N
```

- `QuarticShift.Waves.phaseLower` · line 1760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseLower (x : ℝ) : 4 * |x - ↑(round x)| ≤ ‖QuarticShift.Waves.phase x - 1‖
```

- `QuarticShift.Waves.linearBound` · line 1778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.linearBound {P : ℕ → ℝ} {α β : ℝ} (h : ∀ (i : ℕ), P i = α * ↑i + β) (N : ℕ) :
  ‖QuarticShift.Waves.wave P N‖ * |α - ↑(round α)| ≤ 1
```

- `QuarticShift.Waves.triangleSum` · line 1798 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.triangleSum (P : ℕ → ℝ) (N : ℕ) :
  ‖QuarticShift.Waves.wave P N‖ ^ 2 ≤
    2 * ∑ h ∈ Finset.range N, ‖QuarticShift.Waves.wave (QuarticShift.Waves.delta P h) (N - h)‖
```

- `QuarticShift.Waves.scale_pos` · line 1846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.scale_pos {M : ℕ} (hM : 0 < M) (i : ℕ) : 0 < QuarticShift.Waves.scale M i
```

- `QuarticShift.Waves.levelBound` · line 1850 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.levelBound (F : ℕ → ℝ) {M N : ℕ} (hM : 0 < M) (hf : ∀ (h : ℕ), F h ≤ ↑M) (J : ℕ) :
  ∑ h ∈ Finset.range N, F h ≤
    ↑N * QuarticShift.Waves.scale M J +
      ∑ j ∈ Finset.range J, ↑(QuarticShift.Waves.level F N M j).card * QuarticShift.Waves.scale M j
```

- `QuarticShift.Waves.largeLevel` · line 1869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.largeLevel {P : ℕ → ℝ} {N M K J : ℕ} (hN : N ≤ M) (hM : 0 < M) (hk : 0 < K) (hJ : 4 * K ^ 2 ≤ 2 ^ J)
  (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave P N‖) :
  have F := fun i => ‖QuarticShift.Waves.wave (QuarticShift.Waves.delta P i) (N - i)‖;
  ∃ i < J, M * 2 ^ i ≤ 4 * J * K ^ 2 * (QuarticShift.Waves.level F N M i).card
```

- `QuarticShift.Waves.Near.mono` · line 1917 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.Near.mono {x t r : ℝ} (h : QuarticShift.Waves.Near x t) (ht : t ≤ r) : QuarticShift.Waves.Near x r
```

- `QuarticShift.Waves.quadraticInverse` · line 1921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticInverse {P : ℕ → ℝ} {N M K J : ℕ} {α β γ : ℝ}
  (hp : ∀ (i : ℕ), P i = α * ↑i ^ 2 + β * ↑i + γ) (hN : N ≤ M) (hk : 0 < K) (hJ : 4 * K ^ 2 ≤ 2 ^ J)
  (hM : 256 * J * K ^ 2 < M) (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave P N‖) :
  QuarticShift.Waves.Arc α M 2 (256 * J * K ^ 2)
```

- `QuarticShift.Waves.commonDenom` · line 1981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.commonDenom {D : ℕ} (hD : 0 < D) (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ h ∈ s, 0 < f h ∧ f h ≤ D) :
  ∃ q, 0 < q ∧ q ≤ D ∧ s.card ≤ D * {h ∈ s | f h = q}.card
```

- `QuarticShift.Waves.liftArc` · line 1995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.liftArc {α : ℝ} {B D M d : ℕ} (hD : 0 < D) (hd : 0 < d) (hM : QuarticShift.Waves.boost B D < M)
  {s : Finset ℕ} (hs : s ⊆ Finset.range M) (hc : M ≤ B * s.card) (ha : ∀ h ∈ s, QuarticShift.Waves.Arc (↑h * α) M d D) :
  QuarticShift.Waves.Arc α M (d + 1) (QuarticShift.Waves.boost B D)
```

- `QuarticShift.Waves.manyDiff` · line 2034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.manyDiff {P : ℕ → ℝ} {N M K : ℕ} (hN : N ≤ M) (hm : 0 < M)
  (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave P N‖) :
  ∃ s ⊆ Finset.range M,
    M ≤ 4 * K ^ 2 * s.card ∧
      ∀ i ∈ s, ↑M ≤ ↑(4 * K ^ 2) * ‖QuarticShift.Waves.wave (QuarticShift.Waves.delta P i) (N - i)‖
```

- `QuarticShift.Waves.boost_ge` · line 2064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.boost_ge {B : ℕ} (hB : 0 < B) (D : ℕ) : D ≤ QuarticShift.Waves.boost B D
```

- `QuarticShift.Waves.quarticInverse` · line 2073 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticInverse {M K J : ℕ} {α : ℝ} (hk : 0 < K) (hj : 0 < J)
  (hJ : 4 * (4 * (4 * K ^ 2) ^ 2) ^ 2 ≤ 2 ^ J) (hM : QuarticShift.Waves.quarticScale K J < M)
  (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave (fun i => α * ↑i ^ 4) M‖) :
  QuarticShift.Waves.Arc α M 4 (12 * QuarticShift.Waves.quarticScale K J)
```

- `QuarticShift.Waves.arcPiece` · line 2112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.arcPiece {W q D : ℕ} (hq : 0 < q) (hD : q ≤ D) (hW : 8 * D < W) :
  {b ∈ Finset.range W | QuarticShift.Waves.Near (↑q * QuarticShift.Waves.freq W b) (8 * ↑D / ↑W)}.card ≤ 38 * D
```

- `QuarticShift.Waves.arcCount` · line 2165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.arcCount {W M d D : ℕ} (hW : W = 8 * M ^ d) :
  {b ∈ Finset.range W | QuarticShift.Waves.Arc (QuarticShift.Waves.freq W b) M d D}.card ≤ 38 * D ^ 2
```

- `QuarticShift.Waves.amp_mem` · line 2186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.amp_mem (P : ℕ → ℝ) {M : ℕ} (hm : 0 < M) : QuarticShift.Waves.amp P M ∈ Set.Icc 0 1
```

- `QuarticShift.Waves.amp_big` · line 2189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.amp_big {P : ℕ → ℝ} {M j : ℕ} (hm : 0 < M) (h : 1 / 2 ^ j ≤ QuarticShift.Waves.amp P M) :
  ↑M ≤ ↑(2 ^ j) * ‖QuarticShift.Waves.wave P M‖
```

- `QuarticShift.Waves.scaleSmall` · line 2196 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Waves.scaleSmall (j : ℕ) :
  12 * QuarticShift.Waves.quarticScale (2 ^ j) (14 + 8 * j) ≤ QuarticShift.Waves.rad j
```

- `QuarticShift.Waves.qlevel` · line 2207 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Waves.qlevel (j : ℕ) : 4 * (4 * (4 * (2 ^ j) ^ 2) ^ 2) ^ 2 ≤ 2 ^ (14 + 8 * j)
```

- `QuarticShift.Waves.Arc.increase` · line 2215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.Arc.increase {α : ℝ} {M d D E : ℕ} (h : QuarticShift.Waves.Arc α M d D) (hle : D ≤ E) :
  QuarticShift.Waves.Arc α M d E
```

- `QuarticShift.Waves.quarticArc` · line 2220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticArc {H W b j : ℕ} (hH : QuarticShift.Waves.rad j < H)
  (h : 1 / 2 ^ j ≤ QuarticShift.Waves.Xamp H W b) :
  QuarticShift.Waves.Arc (QuarticShift.Waves.freq W b) H 4 (QuarticShift.Waves.rad j)
```

- `QuarticShift.Waves.quarticCount` · line 2227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticCount {H W : ℕ} (hW : W = 8 * H ^ 4) (j : ℕ) :
  {b ∈ Finset.range W | 1 / 2 ^ j ≤ QuarticShift.Waves.Xamp H W b}.card ≤ 2 ^ (1000 * (j + 1))
```

- `QuarticShift.Waves.quadraticArc` · line 2245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticArc {c l M W b j : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 2) (hM : QuarticShift.Waves.qrad j < M)
  (h : 1 / 2 ^ j ≤ QuarticShift.Waves.Qamp c l M W b) :
  QuarticShift.Waves.Arc (QuarticShift.Waves.freq W b) M 2 (2 * QuarticShift.Waves.qrad j)
```

- `QuarticShift.Waves.quadraticCount` · line 2258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticCount {M W c : ℕ} (hW : W = 8 * M ^ 2) (hc : 1 ≤ c) (hc' : c ≤ 2) (l j : ℕ) :
  {b ∈ Finset.range W | 1 / 2 ^ j ≤ QuarticShift.Waves.Qamp c l M W b}.card ≤ 2 ^ 26 * (j + 1) ^ 2 * (2 ^ j) ^ 4
```

- `QuarticShift.Waves.layerMajor` · line 2276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.layerMajor (F : ℕ → ℝ) {s : Finset ℕ} (hF : ∀ b ∈ s, 0 ≤ F b ∧ F b ≤ 1) (J m : ℕ) :
  ∑ b ∈ s, F b ^ m ≤
    ↑s.card * (1 / 2 ^ J) ^ m + ∑ i ∈ Finset.range J, ↑{b ∈ s | 1 / 2 ^ (i + 1) ≤ F b}.card * (1 / 2 ^ i) ^ m
```

- `QuarticShift.Waves.fourthCancel` · line 2296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourthCancel {i J : ℕ} (hi : ↑i + 1 ≤ ↑J) :
  ↑(2 ^ 26 * (i + 1 + 1) ^ 2 * (2 ^ (i + 1)) ^ 4) * (1 / 2 ^ i) ^ 4 ≤ 2 ^ 30 * (↑J + 1) ^ 2
```

- `QuarticShift.Waves.fourConst` · line 2307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourConst (x : ℝ) (hx : 0 ≤ x) :
  1 + 250 * (x + 1) * (2 ^ 30 * (250 * (x + 1) + 1) ^ 2) ≤ 2 ^ 56 * (x + 1) ^ 3
```

- `QuarticShift.Waves.massConst` · line 2311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massConst {x t : ℝ} (y z : ℝ) (h1 : 0 ≤ x) (h : x ≤ t) :
  x ^ 2 * y ^ 2 * z ^ 2 ≤ t ^ 2 * (y ^ 4 + z ^ 4)
```

- `QuarticShift.Waves.fourthSmall` · line 2318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourthSmall {M W c : ℕ} (hM : 0 < M) (hW : W = 8 * M ^ 2) (hc : 1 ≤ c) (hc' : c ≤ 2) (l j : ℕ)
  {s : Finset ℕ} (hs : s ⊆ Finset.range W) (hs' : s.card ≤ 2 ^ (1000 * (j + 1))) :
  ∑ b ∈ s, QuarticShift.Waves.Qamp c l M W b ^ 4 ≤ 2 ^ 56 * (↑j + 1) ^ 3
```

- `QuarticShift.Waves.polyScale` · line 2341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.polyScale (j : ℕ) : (↑j + 1 + 1) ^ 3 ≤ 32 * 2 ^ j
```

- `QuarticShift.Waves.massNonneg` · line 2355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massNonneg (H W b : ℕ) : 0 ≤ QuarticShift.Waves.mass H W b
```

- `QuarticShift.Waves.massBand` · line 2358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massBand {H W j : ℕ} {s : Finset ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) (hs : s ⊆ Finset.range W)
  (hx : ∀ b ∈ s, QuarticShift.Waves.Xamp H W b ≤ 1 / 2 ^ j)
  (hl : ∀ b ∈ s, 1 / 2 ^ (j + 1) ≤ QuarticShift.Waves.Xamp H W b) :
  ∑ b ∈ s, QuarticShift.Waves.mass H W b ≤ 2 ^ 62 / 2 ^ j
```

- `QuarticShift.Waves.massLe` · line 2382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massLe {H W b : ℕ} (hH : 0 < H) : QuarticShift.Waves.mass H W b ≤ QuarticShift.Waves.Xamp H W b ^ 2
```

- `QuarticShift.Waves.massTail` · line 2390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massTail {H W : ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) (j : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range W)
  (hx : ∀ b ∈ s, QuarticShift.Waves.Xamp H W b ≤ 1 / 2 ^ j) : ∑ b ∈ s, QuarticShift.Waves.mass H W b ≤ 2 ^ 63 / 2 ^ j
```

- `QuarticShift.Waves.massTotal` · line 2423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massTotal {H W : ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) :
  ∑ b ∈ Finset.range W, QuarticShift.Waves.mass H W b ≤ 2 ^ 63
```

- `QuarticShift.Waves.phaseSmall` · line 2434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseSmall {t H W b j : ℕ} (hH : QuarticShift.Waves.rad j < H)
  (ht : QuarticShift.Waves.ShiftOK H j t) (hb : 1 / 2 ^ j ≤ QuarticShift.Waves.Xamp H W b) :
  ‖QuarticShift.Waves.phase (↑t * QuarticShift.Waves.freq W b) - 1‖ ≤ 1 / 2 ^ j
```

- `QuarticShift.Waves.shiftBound` · line 2457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.shiftBound {H W j t : ℕ} (hH : QuarticShift.Waves.rad j < H) (hW : W = 8 * H ^ 4)
  (ht : QuarticShift.Waves.ShiftOK H j t) : ∑ b ∈ Finset.range W, QuarticShift.Waves.shiftCost H W t b ≤ 2 ^ 66 / 2 ^ j
```

- `QuarticShift.Waves.phaseScale` · line 2487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseScale (x : ℝ) (n : ℕ) : QuarticShift.Waves.phase (↑n * x) = QuarticShift.Waves.phase x ^ n
```

- `QuarticShift.Waves.nontrivial` · line 2494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.nontrivial {x : ℝ} (hx : -1 < x) (hx' : x < 1) (hx0 : x ≠ 0) : QuarticShift.Waves.phase x ≠ 1
```

- `QuarticShift.Waves.gridChar` · line 2505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.gridChar {W i j : ℕ} (hi : i < W) (hj : j < W) :
  ∑ b ∈ Finset.range W, QuarticShift.Waves.phase ((↑i - ↑j) * QuarticShift.Waves.freq W b) = if i = j then ↑W else 0
```

- `QuarticShift.Waves.specParseval` · line 2532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.specParseval {s : Finset ℕ} {W : ℕ} (hs : s ⊆ Finset.range W) :
  ∑ b ∈ Finset.range W, ‖QuarticShift.Waves.spec s W b‖ ^ 2 = ↑W * ↑s.card
```

- `QuarticShift.Waves.seriesFactor` · line 2557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.seriesFactor (H W b : ℕ) :
  QuarticShift.Waves.series H W b =
    QuarticShift.Waves.wave (fun i => QuarticShift.Waves.freq W b * ↑i ^ 4) H *
        QuarticShift.Waves.wave
          (fun i => 1 * QuarticShift.Waves.freq W b * ↑i ^ 2 + 0 * QuarticShift.Waves.freq W b * ↑i) (H ^ 2) *
      QuarticShift.Waves.wave (fun i => 2 * QuarticShift.Waves.freq W b * ↑i ^ 2 + 1 * QuarticShift.Waves.freq W b * ↑i)
        (H ^ 2)
```

- `QuarticShift.Waves.seriesNorm` · line 2575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.seriesNorm {H : ℕ} (hH : 0 < H) (W b : ℕ) :
  ‖QuarticShift.Waves.series H W b‖ ^ 2 = ↑H ^ 10 * QuarticShift.Waves.mass H W b
```

- `QuarticShift.Waves.valueBound` · line 2582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.valueBound {H : ℕ} {p : ℕ × ℕ × ℕ} (h : p ∈ QuarticShift.Waves.triples H) :
  QuarticShift.Waves.value p < 5 * H ^ 4
```

- `QuarticShift.Waves.visitsEq` · line 2597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsEq {s : Finset ℕ} {H W t : ℕ} (hW : W = 8 * H ^ 4) (ht : t ≤ H ^ 4) (hs : s ⊆ Finset.range W) :
  ↑(QuarticShift.Waves.visits H t s) * ↑W =
    ∑ b ∈ Finset.range W,
      QuarticShift.Waves.phase (↑t * QuarticShift.Waves.freq W b) * QuarticShift.Waves.series H W b *
        (starRingEnd ℂ) (QuarticShift.Waves.spec s W b)
```

- `QuarticShift.Waves.visitsDiff` · line 2626 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsDiff {s : Finset ℕ} {H W t : ℕ} (hW : W = 8 * H ^ 4) (ht : t ≤ H ^ 4)
  (hs : s ⊆ Finset.range W) :
  (↑(QuarticShift.Waves.visits H t s) - ↑(QuarticShift.Waves.visits H 0 s)) * ↑W =
    ∑ b ∈ Finset.range W,
      (QuarticShift.Waves.phase (↑t * QuarticShift.Waves.freq W b) - 1) * QuarticShift.Waves.series H W b *
        (starRingEnd ℂ) (QuarticShift.Waves.spec s W b)
```

- `QuarticShift.Waves.shiftSize` · line 2635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.shiftSize {H j t : ℕ} (ht : QuarticShift.Waves.ShiftOK H j t) : t ≤ H ^ 4
```

- `QuarticShift.Waves.visitsBound` · line 2638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsBound {s : Finset ℕ} {H W j t : ℕ} (hH : QuarticShift.Waves.rad j < H) (hW : W = 8 * H ^ 4)
  (ht : QuarticShift.Waves.ShiftOK H j t) (hs : s ⊆ Finset.range W) :
  (↑(QuarticShift.Waves.visits H t s) - ↑(QuarticShift.Waves.visits H 0 s)) ^ 2 ≤ ↑H ^ 10 * (2 ^ 66 / 2 ^ j)
```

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

- `avoidFinite` · line 669 · unverified · axioms unavailable

```lean
lemma avoidFinite (B : ℕ) :
    ∃ a m : ℕ, 0 < m ∧ ∀ n : ℕ, n ≡ a [MOD m] → ∀ x < B, ∀ y, ¬P n x y
```

- `unboundedShift` · line 690 · unverified · axioms unavailable

```lean
lemma unboundedShift (B L : ℕ) : ∃ n > L, ∀ x < B, ∀ y, ¬P n x y
```

- `primorialDiv` · line 701 · unverified · axioms unavailable

```lean
lemma primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ s, p^(n/p)) ∣ n.factorial
```

- `logSum` · line 721 · unverified · axioms unavailable

```lean
lemma logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ s, (↑(n/p):ℝ) * Real.log p ≤ (n:ℝ) * Real.log n
```

- `sumWeights` · line 732 · unverified · axioms unavailable

```lean
lemma sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z^2 ∧ w p * p ≤ 4) :
    ∑ p ∈ s, w p ≤ 16
```

- `tBound` · line 774 · unverified · axioms unavailable

```lean
lemma tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : Correct w z s) :
    T w z s ≤ 2^192
```

- `half` · line 796 · unverified · axioms unavailable

```lean
lemma half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2
```

- `vPos` · line 803 · unverified · axioms unavailable

```lean
lemma vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < V w s
```

- `tPos` · line 806 · unverified · axioms unavailable

```lean
lemma tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < T w z s
```

- `compareV` · line 812 · unverified · axioms unavailable

```lean
lemma compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) :
    V w (s.filter (· ≤ z)) ≤ T w z s * V w s
```

- `restrictApprox` · line 844 · unverified · axioms unavailable

```lean
lemma restrictApprox {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
    (ha : Approx F w u (insert p P) X D) (hp : p ∉ P) :
    Approx F w (u.filter (fun i => F p i)) P (X*w p) (D*(p*w p))
```

- `siftDiff` · line 855 · unverified · axioms unavailable

```lean
lemma siftDiff (F : Event) (u P : Finset ℕ) (p : ℕ) :
    ((sift F u (insert p P)).card:ℝ) =
      (sift F u P).card - ((sift F (u.filter (fun i => F p i)) P).card : ℝ)
```

- `estimateTwo` · line 872 · unverified · axioms unavailable

```lean
lemma estimateTwo : Estimate 2
```

- `estimateSmall` · line 891 · unverified · axioms unavailable

```lean
lemma estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w b P)
    {k : ℕ} {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+k) ≤ X) (ha : Approx F w u P X D) :
    2^k * |((sift F u P).card:ℝ) - X*V w P| ≤ X*V w P
```

- `estimateStart` · line 912 · unverified · axioms unavailable

```lean
lemma estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w (b^2) P)
    {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+0) ≤ X) (ha : Approx F w u P X D) :
    2^0 * |((sift F u P).card:ℝ) - X*V w P| ≤ 2*T w (b^2) P*(X*V w P)
```

- `combine` · line 949 · unverified · axioms unavailable

```lean
lemma combine {x y X T w V : ℝ} {k : ℕ}
    (h1 : 2^(k+1)*|x-X*V| ≤ 2*T*(X*V))
    (h2 : 2^k*|y-X*w*V| ≤ 2*T*(X*w*V))
    (hw : 0 ≤ w) (hl : w ≤ 1/2) :
    2^(k+1)*|x-y-X*((1-w)*V)| ≤ 2*((1+6*w)*T)*(X*((1-w)*V))
```

- `estimateStep` · line 963 · unverified · axioms unavailable

```lean
lemma estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) : Estimate (b^2)
```

- `ceiling` · line 1012 · unverified · axioms unavailable

```lean
lemma ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b^2 ∧ Estimate b
```

- `positive` · line 1032 · unverified · axioms unavailable

```lean
lemma positive {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ}
    (hz : 2 ≤ Z)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p*p ≤ 4)
    (hx : Z^800 ≤ X) (ha : Approx F w u P X 1) : (sift F u P).Nonempty
```

- `combineCongr` · line 1053 · unverified · axioms unavailable

```lean
lemma combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ p ∈ s, x ≡ a [MOD p]) : x ≡ a [MOD ∏ p ∈ s, p]
```

- `residueError` · line 1067 · unverified · axioms unavailable

```lean
lemma residueError (N m a : ℕ) (hm : 0 < m) :
    |(((range N).filter (fun x => x ≡ a [MOD m])).card:ℝ) - N/(m:ℝ)| ≤ 1
```

- `tupleError` · line 1117 · unverified · axioms unavailable

```lean
lemma tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p)
    (t : (p : ℕ) → p ∈ Q → ZMod p) :
    |(((range N).filter (fun i => tuple Q i = t)).card:ℝ) - N/((∏ p ∈ Q, p : ℕ):ℝ)| ≤ 1
```

- `approximation` · line 1148 · unverified · axioms unavailable

```lean
lemma approximation (A : Residues) (N : ℕ) (P : Finset ℕ)
    (hs : ∀ p ∈ P, Nat.Prime p) : Approx (event A) (weight A) (range N) P N 1
```

- `avoidSet` · line 1172 · unverified · axioms unavailable

```lean
lemma avoidSet {P : Finset ℕ} {Z N : ℕ} (A : Residues) (hz : 2 ≤ Z) (hN : Z^800 ≤ N)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ 4) :
    ∃ i < N, ∀ p ∈ P, (i:ZMod p) ∉ A p
```

- `quarticCard` · line 1194 · unverified · axioms unavailable

```lean
lemma quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (quarticSet n a p).card ≤ 4
```

- `quarticMem` · line 1200 · unverified · axioms unavailable

```lean
lemma quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p)
    (he : n = (a+385*i)^4+r) (hd : p ∣ 8*r+1) : (i:ZMod p) ∈ quarticSet n a p
```

- `roughProgression` · line 1221 · unverified · axioms unavailable

```lean
lemma roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
    ∃ i < Z^800, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8*r+1
```

- `relative` · line 1237 · unverified · axioms unavailable

```lean
lemma relative {A : Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hd : 0 ≤ D) (hx : D*(Z:ℝ)^800 ≤ X)
    (ha : Approx (event A) (weight A) u P X D) :
    let M
```

- `extraCost` · line 1263 · unverified · axioms unavailable

```lean
lemma extraCost {A : Residues} {P : Finset ℕ} {Z q : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hq : q.Prime) (hl : Z < q) (hb : (A q).card ≤ 4) :
    (((sift (event A) (range (Z^801)) P).filter (fun i => event A q i)).card:ℝ)
      ≤ 8 * (Z:ℝ)^800 * V (weight A) P
```

- `avoidMore` · line 1306 · unverified · axioms unavailable

```lean
lemma avoidMore {A : Residues} {P E : Finset ℕ} {Z : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hE : ∀ p ∈ E, p.Prime ∧ Z < p ∧ (A p).card ≤ 4)
    (hsize : 16*E.card < Z) :
    ∃ i < Z^801, ∀ p ∈ P ∪ E, (i:ZMod p) ∉ A p
```

- `roughExtra` · line 1354 · unverified · axioms unavailable

```lean
lemma roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ)
    (hE : 16 * E.card < Z) :
    ∃ i < Z^801, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → (p ≤ Z ∨ p ∈ E) → ¬p ∣ 8*r+1
```

- `stripBlock` · line 1381 · unverified · axioms unavailable

```lean
lemma stripBlock {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + 385*Z^800)^4 ≤ n) :
    ∃ x, L ≤ x ∧ x < L+385*Z^800 ∧ Stripped n x Z
```

- `fromStrip` · line 1413 · unverified · axioms unavailable

```lean
lemma fromStrip {Z x n : ℕ} (hl : n < (770*(Z+1)^800)^4)
    (h : Stripped n x Z) : Rough n x
```

- `twoRough` · line 1429 · unverified · axioms unavailable

```lean
lemma twoRough (n : ℕ) (hn : 1048576 ≤ n) : ∃ x z, x ≠ z ∧ Rough n x ∧ Rough n z
```

- `memTrouble` · line 1457 · unverified · axioms unavailable

```lean
lemma memTrouble {p r : ℕ} : p ∈ trouble r ↔ Bad 2 (8*r+1) p
```

- `cardCost` · line 1463 · unverified · axioms unavailable

```lean
lemma cardCost (r : ℕ) : (trouble r).card ≤ cost r
```

- `costBound` · line 1470 · unverified · axioms unavailable

```lean
lemma costBound {n x r : ℕ} (he : n = x^4+r)
    (hh : ∀ p, Bad 2 (8*r+1) p → 8*n+1 < p^3230) : cost r < 3230
```

- `splitTrouble` · line 1490 · unverified · axioms unavailable

```lean
lemma splitTrouble (r : ℕ) :
    ∃ a b : ℕ, 8*r+1 = (∏ p ∈ trouble r,p) * (a^2+2*b^2)
```

- `selected` · line 1527 · unverified · axioms unavailable

```lean
lemma selected {n Z L : ℕ} (hz : 11 ≤ Z) (hL : (L + 385*Z^801)^4 ≤ n)
    (E : Finset ℕ) (hE : 16 * E.card < Z) :
    ∃ x r, L ≤ x ∧ x < L+385*Z^801 ∧ n=x^4+r ∧ ¬ IsSquare r ∧
      ∀ p ∈ trouble r, Z < p ∧ p ∉ E
```

- `gapOfMiss` · line 1559 · unverified · axioms unavailable

```lean
lemma gapOfMiss {n Z x r : ℕ} (hz : 11 ≤ Z) (hhi : n < (770*(Z+1)^801)^4)
    (he : n=x^4+r) (hs : ¬ IsSquare r) (hL : ∀ p ∈ trouble r, Z < p)
    (hf : ¬ ∃ y, P n x y) : Gap n Z r
```

- `newGap` · line 1581 · unverified · axioms unavailable

```lean
lemma newGap {n Z : ℕ} (hz : 11 ≤ Z) (hlo : (770*Z^801)^4 ≤ n)
    (hhi : n < (770*(Z+1)^801)^4) (hf : a n ≤ 1) (E : Finset ℕ) (hE : 16 * E.card < Z) :
    ∃ r, Gap n Z r ∧ Disjoint (trouble r) E
```

- `disjointGaps` · line 1599 · unverified · axioms unavailable

```lean
lemma disjointGaps {n Z : ℕ} (hz : 11 ≤ Z) (hlo : (770*Z^801)^4 ≤ n)
    (hhi : n < (770*(Z+1)^801)^4) (hf : a n ≤ 1) (k : ℕ) (hk : 51680*k ≤ Z) :
    ∃ s : Finset ℕ, s.card = k ∧ (∀ r ∈ s, Gap n Z r) ∧
      ∀ r ∈ s, ∀ t ∈ s, r ≠ t → Disjoint (trouble r) (trouble t)
```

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

- `QuarticShift.avoidFinite` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoidFinite (B : ℕ) : ∃ a m, 0 < m ∧ ∀ (n : ℕ), n ≡ a [MOD m] → ∀ x < B, ∀ (y : ℕ), ¬P n x y
```

- `QuarticShift.unboundedShift` · line 690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.unboundedShift (B L : ℕ) : ∃ n > L, ∀ x < B, ∀ (y : ℕ), ¬P n x y
```

- `QuarticShift.splits3` · line 695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.splits3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 1) : IsSquare (-3)
```

- `QuarticShift.local3` · line 723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local3 {m : ℕ} (hm : m % 6 = 1) (h : Clear3 m) : LocalNorm 3 m
```

- `QuarticShift.local2` · line 733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local2 {r : ℕ} (h : Clear2 (8 * r + 1)) : LocalNorm 2 (8 * r + 1)
```

- `QuarticShift.sectorSigns` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sectorSigns {f : ℕ} (h : Sector f) (a : ℤ) :
  ∃ u v, u ^ 2 + 3 * v ^ 2 = 4 * ↑f ∧ u % 6 = 5 ∧ v % 2 = 1 ∧ 0 ≤ u * a ∧ 0 ≤ v
```

- `QuarticShift.sectorPent` · line 763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sectorPent {r f m : ℕ} (he : 6 * r + 1 = f * m) (hf : Sector f) (hm : Clear3 m)
  (hns : ¬IsSquare (24 * r + 1)) : ∃ u v, PentOK r u v
```

- `QuarticShift.goodPair` · line 809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.goodPair {n x : ℕ} (h : GoodShift n x) : ∃ y, P n x y
```

- `QuarticShift.Sieve.primorialDiv` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) : ∏ p ∈ s, p ^ (n / p) ∣ n.factorial
```

- `QuarticShift.Sieve.logSum` · line 843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
  ∑ p ∈ s, ↑(n / p) * Real.log ↑p ≤ ↑n * Real.log ↑n
```

- `QuarticShift.Sieve.sumWeights` · line 854 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
  (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z ^ 2 ∧ w p * ↑p ≤ 32) : ∑ p ∈ s, w p ≤ 128
```

- `QuarticShift.Sieve.rate_pos` · line 890 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.rate_pos (p : ℕ) : 0 < rate p
```

- `QuarticShift.Sieve.width_le` · line 893 · verified · axioms none

```lean
QuarticShift.Sieve.width_le (p : ℕ) : width p ≤ 8
```

- `QuarticShift.Sieve.width_ge` · line 894 · verified · axioms none

```lean
QuarticShift.Sieve.width_ge (p : ℕ) : 4 ≤ width p
```

- `QuarticShift.Sieve.tBound` · line 904 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : Correct w z s) : T w z s ≤ 2 ^ 192
```

- `QuarticShift.Sieve.admissible` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.admissible {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) {p : ℕ} (hp : p ∈ s) :
  w p ≤ 1 / 2 ∧ 3 ≤ rate p * (1 - w p)
```

- `QuarticShift.Sieve.half` · line 947 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) {p : ℕ} (hp : p ∈ s) : w p ≤ 1 / 2
```

- `QuarticShift.Sieve.largeFactor` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.largeFactor (r w : ℝ) (hw : 0 ≤ w) (hr : 3 ≤ r * (1 - w)) : 1 + 2 * w ≤ (1 + r * w) * (1 - w)
```

- `QuarticShift.Sieve.vPos` · line 953 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < V w s
```

- `QuarticShift.Sieve.tPos` · line 956 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < T w z s
```

- `QuarticShift.Sieve.compareV` · line 963 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) :
  V w ({x ∈ s | x ≤ z}) ≤ T w z s * V w s
```

- `QuarticShift.Sieve.restrictApprox` · line 996 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.restrictApprox {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
  (ha : Approx F w u (insert p P) X D) (hp : p ∉ P) : Approx F w ({i ∈ u | F p i = true}) P (X * w p) (D * (↑p * w p))
```

- `QuarticShift.Sieve.siftDiff` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.siftDiff (F : Event) (u P : Finset ℕ) (p : ℕ) :
  ↑(#(sift F u (insert p P))) = ↑(#(sift F u P)) - ↑(#(sift F ({i ∈ u | F p i = true}) P))
```

- `QuarticShift.Sieve.estimateTwo` · line 1024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateTwo : Estimate 2
```

- `QuarticShift.Sieve.estimateSmall` · line 1043 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) {F : Event} {w : ℕ → ℝ} {P : Finset ℕ}
  (hs : Correct w b P) {k : ℕ} {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + k) ≤ X)
  (ha : Approx F w u P X D) : 2 ^ k * |↑(#(sift F u P)) - X * V w P| ≤ X * V w P
```

- `QuarticShift.Sieve.estimateStart` · line 1064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) {F : Event} {w : ℕ → ℝ} {P : Finset ℕ}
  (hs : Correct w (b ^ 2) P) {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + 0) ≤ X)
  (ha : Approx F w u P X D) : 2 ^ 0 * |↑(#(sift F u P)) - X * V w P| ≤ 2 * T w (b ^ 2) P * (X * V w P)
```

- `QuarticShift.Sieve.combine` · line 1101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combine {r x y X T w V : ℝ} {k : ℕ} (h1 : 2 ^ (k + 1) * |x - X * V| ≤ 2 * T * (X * V))
  (h2 : 2 ^ k * |y - X * w * V| ≤ 2 * T * (X * w * V)) (hw : 0 ≤ w) (hl : 3 ≤ r * (1 - w)) :
  2 ^ (k + 1) * |x - y - X * ((1 - w) * V)| ≤ 2 * ((1 + r * w) * T) * (X * ((1 - w) * V))
```

- `QuarticShift.Sieve.estimateStep` · line 1115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) : Estimate (b ^ 2)
```

- `QuarticShift.Sieve.ceiling` · line 1164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b ^ 2 ∧ Estimate b
```

- `QuarticShift.Sieve.positive` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.positive {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ} (hz : 2 ≤ Z)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p * ↑p ≤ ↑(width p)) (hx : Z ^ 800 ≤ X)
  (ha : Approx F w u P (↑X) 1) : (sift F u P).Nonempty
```

- `QuarticShift.Sieve.combineCongr` · line 1205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h : ∀ p ∈ s, x ≡ a [MOD p]) :
  x ≡ a [MOD ∏ p ∈ s, p]
```

- `QuarticShift.Sieve.residueError` · line 1219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.residueError (N m a : ℕ) (hm : 0 < m) : |↑(#({x ∈ range N | x ≡ a [MOD m]})) - ↑N / ↑m| ≤ 1
```

- `QuarticShift.Sieve.tupleError` · line 1269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p) (t : (p : ℕ) → p ∈ Q → ZMod p) :
  |↑(#({i ∈ range N | tuple Q i = t})) - ↑N / ↑(∏ p ∈ Q, p)| ≤ 1
```

- `QuarticShift.Sieve.approximation` · line 1300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.approximation (A : Residues) (N : ℕ) (P : Finset ℕ) (hs : ∀ p ∈ P, Nat.Prime p) :
  Approx (event A) (weight A) (range N) P (↑N) 1
```

- `QuarticShift.Sieve.avoidSet` · line 1324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidSet {P : Finset ℕ} {Z N : ℕ} (A : Residues) (hz : 2 ≤ Z) (hN : Z ^ 800 ≤ N)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ #(A p) ≤ width p) : ∃ i < N, ∀ p ∈ P, ↑i ∉ A p
```

- `QuarticShift.Sieve.quarticCard` · line 1346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticCard (n a p : ℕ) (hp : Nat.Prime p) : #(quarticSet n a p) ≤ 4
```

- `QuarticShift.Sieve.quarticMem` · line 1352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p) (he : n = (a + 385 * i) ^ 4 + r)
  (hd : p ∣ 8 * r + 1) : ↑i ∈ quarticSet n a p
```

- `QuarticShift.Sieve.roughProgression` · line 1373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
  ∃ i < Z ^ 800, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8 * r + 1
```

- `QuarticShift.Sieve.relative` · line 1389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.relative {A : Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z) (hs : Allowed A Z P)
  (hd : 0 ≤ D) (hx : D * ↑Z ^ 800 ≤ X) (ha : Approx (event A) (weight A) u P X D) :
  have M := X * V (weight A) P;
  M ≤ 2 * ↑(#(sift (event A) u P)) ∧ ↑(#(sift (event A) u P)) ≤ 2 * M
```

- `QuarticShift.Sieve.extraCost` · line 1415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.extraCost {A : Residues} {P : Finset ℕ} {Z q R : ℕ} (hz : 2 ≤ Z) (hs : Allowed A Z P)
  (hq : Nat.Prime q) (hl : Z < q) (hb : #(A q) ≤ R) :
  ↑(#({i ∈ sift (event A) (range (Z ^ 801)) P | event A q i = true})) ≤ 2 * ↑R * ↑Z ^ 800 * V (weight A) P
```

- `QuarticShift.Sieve.avoidMore` · line 1459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidMore {A : Residues} {P E : Finset ℕ} {Z R : ℕ} (hz : 2 ≤ Z) (hs : Allowed A Z P)
  (hE : ∀ p ∈ E, Nat.Prime p ∧ Z < p ∧ #(A p) ≤ R) (hsize : 4 * R * #E < Z) : ∃ i < Z ^ 801, ∀ p ∈ P ∪ E, ↑i ∉ A p
```

- `QuarticShift.Sieve.roughExtra` · line 1508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ) (hE : 16 * #E < Z) :
  ∃ i < Z ^ 801, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z ∨ p ∈ E → ¬p ∣ 8 * r + 1
```

- `QuarticShift.Sieve.fiveTable` · line 1541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.fiveTable (t : ZMod 125) :
  have u := fiveTrial t;
  have A := 8 * (t - u ^ 4) + 1;
  have B := 6 * (t - u ^ 4) + 1;
  (A.val % 5 ≠ 0 ∨ A.val = 25) ∧ B.val % 5 ≠ 0
```

- `QuarticShift.Sieve.atFive` · line 1547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.atFive (n : ℕ) : ∃ i, LocalChoice n 125 i
```

- `QuarticShift.Sieve.atSeven` · line 1580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.atSeven (n : ℕ) : ∃ i, LocalChoice n 7 i
```

- `QuarticShift.Sieve.atOther` · line 1609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.atOther {p : ℕ} [NeZero p] (h : Pass p) (h7 : p ≠ 7) (h125 : p ≠ 125) (n : ℕ) :
  ∃ i, LocalChoice n p i
```

- `QuarticShift.Sieve.baseChoice` · line 1639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.baseChoice (n p : ℕ) (hp : p ∈ baseSet) : ∃ i, LocalChoice n p i
```

- `QuarticShift.Sieve.stepProd` · line 1646 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stepProd : step = ∏ p ∈ baseSet, p
```

- `QuarticShift.Sieve.stepNZ` · line 1648 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stepNZ {p : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p) : ↑step ≠ 0
```

- `QuarticShift.Sieve.baseProg` · line 1664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.baseProg (n : ℕ) : ∃ a < step, ∀ (x r : ℕ), n = x ^ 4 + r → x ≡ a [MOD step] → Base n r
```

- `QuarticShift.Sieve.quarticSize` · line 1702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticSize (n a c p : ℕ) (hp : Nat.Prime p) : #(quartic n a c p) ≤ 4
```

- `QuarticShift.Sieve.quarticContains` · line 1708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticContains {n a p i r c : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p) (hc : c = 6 ∨ c = 8)
  (he : n = (a + step * i) ^ 4 + r) (hd : p ∣ c * r + 1) : ↑i ∈ quartic n a c p
```

- `QuarticShift.Sieve.bothSize` · line 1726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.bothSize (n a p : ℕ) (hp : Nat.Prime p) : #(bothSets n a p) ≤ 8
```

- `QuarticShift.Sieve.roughBoth` · line 1729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughBoth {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) (E : Finset ℕ) (hE : 32 * #E < Z) :
  ∃ i < Z ^ 801,
    ∀ (r : ℕ),
      n = (a + step * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 41 ≤ p → p ≤ Z ∨ p ∈ E → ¬p ∣ 8 * r + 1 ∧ ¬p ∣ 6 * r + 1
```

- `QuarticShift.Sieve.pairedSelection` · line 1755 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.pairedSelection {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + step * Z ^ 801) ^ 4 ≤ n) (E : Finset ℕ)
  (hE : 32 * #E < Z) :
  ∃ x r,
    L ≤ x ∧
      x < L + step * Z ^ 801 ∧
        n = x ^ 4 + r ∧ Base n r ∧ ∀ (p : ℕ), Bad 2 (8 * r + 1) p ∨ Bad 3 (6 * r + 1) p → Z < p ∧ p ∉ E
```

- `QuarticShift.Sieve.nineteen` · line 1790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.nineteen (n : ℕ) :
  ∃ x z, x < 19 ∧ z < 19 ∧ x ≠ z ∧ ∀ (i r : ℕ), i = x ∨ i = z → n = i ^ 4 + r → ¬IsSquare r ∧ ¬IsSquare (24 * r + 1)
```

- `QuarticShift.Sieve.jointFromBase` · line 1820 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.jointFromBase {Z x n r : ℕ} (hl : n < (2 * step * (Z + 1) ^ 801) ^ 4) (he : n = x ^ 4 + r)
  (hb : Base n r) (h : ∀ (p : ℕ), Bad 2 (8 * r + 1) p ∨ Bad 3 (6 * r + 1) p → Z < p) : Joint n x
```

- `QuarticShift.Sieve.twoJoint` · line 1837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.twoJoint (n : ℕ) (hn : 1048576 ≤ n) : ∃ x z, x ≠ z ∧ Joint n x ∧ Joint n z
```

- `QuarticShift.Sieve.memFlaws` · line 1869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.memFlaws {p d m : ℕ} : p ∈ flaws d m ↔ Bad d m p
```

- `QuarticShift.Sieve.cardDefects` · line 1875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.cardDefects (d m : ℕ) : #(flaws d m) ≤ defects d m
```

- `QuarticShift.Sieve.defectsBound` · line 1882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.defectsBound {d m K : ℕ} (hm : 0 < m) (hh : ∀ (p : ℕ), Bad d m p → m < p ^ K) :
  defects d m < K ∨ K = 0
```

- `QuarticShift.Sieve.stripFlaws` · line 1905 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stripFlaws {d m : ℕ} (hd0 : d = 2 ∨ d = 3) (hm : m % 2 = 1) :
  ∃ a b, m = (∏ p ∈ flaws d m, p) * (a ^ 2 + d * b ^ 2)
```

- `QuarticShift.Sieve.factorsParity` · line 1942 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.factorsParity (d m : ℕ) : defects d m % 2 = #(flaws d m) % 2
```

- `QuarticShift.Sieve.even2` · line 1955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.even2 (r : ℕ) : #(flaws 2 (8 * r + 1)) % 2 = 0
```

- `QuarticShift.Sieve.bad3residue` · line 1980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.bad3residue {r p : ℕ} (hp : Bad 3 (6 * r + 1) p) : p % 3 = 2
```

- `QuarticShift.Sieve.even3` · line 1986 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.even3 (r : ℕ) : #(flaws 3 (6 * r + 1)) % 2 = 0
```

- `QuarticShift.Sieve.separate` · line 2006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.separate (r : ℕ) : Disjoint (flaws 2 (8 * r + 1)) (flaws 3 (6 * r + 1))
```

- `QuarticShift.Sieve.zeroFlaws` · line 2015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.zeroFlaws {m d : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (h : #(flaws d m) = 0) : LocalNorm d m
```

- `QuarticShift.Sieve.sevenClear` · line 2024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.sevenClear {r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : LocalNorm 3 (6 * r + 1)) : LocalNorm 3 m
```

- `QuarticShift.Sieve.narrowJoint` · line 2046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.narrowJoint {n x : ℕ} (hx : Joint n x) :
  ∃ r, Narrow n x r ∧ ((2 * step) ^ 4 ≤ n → (∃ k, n ≡ k ^ 4 + 1 [MOD 7]) → 7 ∣ 6 * r + 1)
```

- `QuarticShift.Sieve.narrowObstruction` · line 2060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.narrowObstruction {n : ℕ} (hn : 1048576 ≤ n) (hf : a n ≤ 1) (z : ℕ)
  (hz : ∀ (i y : ℕ), P n i y → i = z) :
  ∃ x r,
    x ≠ z ∧
      Narrow n x r ∧
        2 ≤ #(flaws 2 (8 * r + 1)) ∧ ((2 * step) ^ 4 ≤ n → (∃ k, n ≡ k ^ 4 + 1 [MOD 7]) → 2 ≤ #(flaws 3 (6 * r + 1)))
```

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

- `QuarticShift.Waves.polyScale` · line 755 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.polyScale (j : ℕ) : (↑j + 1 + 1) ^ 3 ≤ 32 * 2 ^ j
```

- `QuarticShift.Waves.massNonneg` · line 769 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massNonneg (H W b : ℕ) : 0 ≤ mass H W b
```

- `QuarticShift.Waves.massBand` · line 772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massBand {H W j : ℕ} {s : Finset ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) (hs : s ⊆ range W)
  (hx : ∀ b ∈ s, Xamp H W b ≤ 1 / 2 ^ j) (hl : ∀ b ∈ s, 1 / 2 ^ (j + 1) ≤ Xamp H W b) :
  ∑ b ∈ s, mass H W b ≤ 2 ^ 62 / 2 ^ j
```

- `QuarticShift.Waves.massLe` · line 796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massLe {H W b : ℕ} (hH : 0 < H) : mass H W b ≤ Xamp H W b ^ 2
```

- `QuarticShift.Waves.massTail` · line 804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massTail {H W : ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) (j : ℕ) (s : Finset ℕ) (hs : s ⊆ range W)
  (hx : ∀ b ∈ s, Xamp H W b ≤ 1 / 2 ^ j) : ∑ b ∈ s, mass H W b ≤ 2 ^ 63 / 2 ^ j
```

- `QuarticShift.Waves.massTotal` · line 837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massTotal {H W : ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) : ∑ b ∈ range W, mass H W b ≤ 2 ^ 63
```

- `QuarticShift.Waves.phaseSmall` · line 848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseSmall {t H W b j : ℕ} (hH : rad j < H) (ht : ShiftOK H j t) (hb : 1 / 2 ^ j ≤ Xamp H W b) :
  ‖phase (↑t * freq W b) - 1‖ ≤ 1 / 2 ^ j
```

- `QuarticShift.Waves.shiftBound` · line 871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.shiftBound {H W j t : ℕ} (hH : rad j < H) (hW : W = 8 * H ^ 4) (ht : ShiftOK H j t) :
  ∑ b ∈ range W, shiftCost H W t b ≤ 2 ^ 66 / 2 ^ j
```

- `QuarticShift.Waves.phaseScale` · line 901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseScale (x : ℝ) (n : ℕ) : phase (↑n * x) = phase x ^ n
```

- `QuarticShift.Waves.nontrivial` · line 908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.nontrivial {x : ℝ} (hx : -1 < x) (hx' : x < 1) (hx0 : x ≠ 0) : phase x ≠ 1
```

- `QuarticShift.Waves.gridChar` · line 919 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.gridChar {W i j : ℕ} (hi : i < W) (hj : j < W) :
  ∑ b ∈ range W, phase ((↑i - ↑j) * freq W b) = if i = j then ↑W else 0
```

- `QuarticShift.Waves.specParseval` · line 946 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.specParseval {s : Finset ℕ} {W : ℕ} (hs : s ⊆ range W) : ∑ b ∈ range W, ‖spec s W b‖ ^ 2 = ↑W * ↑(#s)
```

- `QuarticShift.Waves.seriesFactor` · line 971 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.seriesFactor (H W b : ℕ) :
  series H W b =
    wave (fun i => freq W b * ↑i ^ 4) H * wave (fun i => 1 * freq W b * ↑i ^ 2 + 0 * freq W b * ↑i) (H ^ 2) *
      wave (fun i => 2 * freq W b * ↑i ^ 2 + 1 * freq W b * ↑i) (H ^ 2)
```

- `QuarticShift.Waves.seriesNorm` · line 989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.seriesNorm {H : ℕ} (hH : 0 < H) (W b : ℕ) : ‖series H W b‖ ^ 2 = ↑H ^ 10 * mass H W b
```

- `QuarticShift.Waves.valueBound` · line 996 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.valueBound {H : ℕ} {p : ℕ × ℕ × ℕ} (h : p ∈ triples H) : value p < 5 * H ^ 4
```

- `QuarticShift.Waves.visitsEq` · line 1011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsEq {s : Finset ℕ} {H W t : ℕ} (hW : W = 8 * H ^ 4) (ht : t ≤ H ^ 4) (hs : s ⊆ range W) :
  ↑(visits H t s) * ↑W = ∑ b ∈ range W, phase (↑t * freq W b) * series H W b * (starRingEnd ℂ) (spec s W b)
```

- `QuarticShift.Waves.visitsDiff` · line 1040 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsDiff {s : Finset ℕ} {H W t : ℕ} (hW : W = 8 * H ^ 4) (ht : t ≤ H ^ 4) (hs : s ⊆ range W) :
  (↑(visits H t s) - ↑(visits H 0 s)) * ↑W =
    ∑ b ∈ range W, (phase (↑t * freq W b) - 1) * series H W b * (starRingEnd ℂ) (spec s W b)
```

- `QuarticShift.Waves.shiftSize` · line 1049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.shiftSize {H j t : ℕ} (ht : ShiftOK H j t) : t ≤ H ^ 4
```

- `QuarticShift.Waves.visitsBound` · line 1052 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsBound {s : Finset ℕ} {H W j t : ℕ} (hH : rad j < H) (hW : W = 8 * H ^ 4) (ht : ShiftOK H j t)
  (hs : s ⊆ range W) : (↑(visits H t s) - ↑(visits H 0 s)) ^ 2 ≤ ↑H ^ 10 * (2 ^ 66 / 2 ^ j)
```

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

- `QuarticShift.avoidFinite` · line 669 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoidFinite (B : ℕ) : ∃ a m, 0 < m ∧ ∀ (n : ℕ), n ≡ a [MOD m] → ∀ x < B, ∀ (y : ℕ), ¬P n x y
```

- `QuarticShift.unboundedShift` · line 690 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.unboundedShift (B L : ℕ) : ∃ n > L, ∀ x < B, ∀ (y : ℕ), ¬P n x y
```

- `QuarticShift.Binary.base_sound` · line 721 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.base_sound {k n : ℕ} (h : (QuarticShift.Binary.bases k).testBit n = true) :
  ∃ j, j ^ 2 = n ∨ j * (3 * j - 1) / 2 = n
```

- `QuarticShift.Binary.first` · line 733 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.first {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
  (h : (QuarticShift.Binary.shifts a f m).1.testBit n = true) : ∃ i < m, ∃ r, f i + r = n ∧ a.1.testBit r = true
```

- `QuarticShift.Binary.second` · line 746 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.second {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
  (h : (QuarticShift.Binary.shifts a f m).2.testBit n = true) :
  (∃ i r, f i + r = n ∧ a.2.testBit r = true) ∨
    ∃ i j r s, i ≠ j ∧ f i + r = n ∧ f j + s = n ∧ a.1.testBit r = true ∧ a.1.testBit s = true
```

- `QuarticShift.Binary.realize` · line 761 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.realize {x k i r n : ℕ} (he : x ^ 4 + (QuarticShift.Binary.tri i + r) = n)
  (hb : (QuarticShift.Binary.bases k).testBit r = true) : P n x (i + 1)
```

- `QuarticShift.Binary.realizeTri` · line 770 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.realizeTri {x k y r n : ℕ} (he : x ^ 4 + r = n)
  (hb : (QuarticShift.Binary.shifts (QuarticShift.Binary.bases k, 0) QuarticShift.Binary.tri y).1.testBit r = true) :
  ∃ i, P n x i
```

- `QuarticShift.Binary.positive` · line 776 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.positive {k y x n : ℕ} (h : (QuarticShift.Binary.cover k y x).1.testBit n = true) : 0 < a n
```

- `QuarticShift.Binary.multiple` · line 781 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.multiple {k y x n : ℕ} (h : (QuarticShift.Binary.cover k y x).2.testBit n = true) : 1 < a n
```

- `QuarticShift.Binary.cert_sound` · line 792 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.cert_sound {k y x N : ℕ} (hc : QuarticShift.Binary.cert k y x N = true) (n : ℕ) (hn : 0 < n)
  (hlt : n < N) : (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.Binary.checked` · line 819 · unverified · axioms `propext`

```lean
QuarticShift.Binary.checked : QuarticShift.Binary.cert 1024 1448 32 1048576 = true
```

- `QuarticShift.Binary.prefixRange` · line 821 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.prefixRange (n : ℕ) (hn : 0 < n) (hlt : n < 1048576) :
  (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.splits3` · line 828 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.splits3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 1) : IsSquare (-3)
```

- `QuarticShift.local3` · line 856 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local3 {m : ℕ} (hm : m % 6 = 1) (h : QuarticShift.Clear3 m) : QuarticShift.LocalNorm 3 m
```

- `QuarticShift.local2` · line 866 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local2 {r : ℕ} (h : QuarticShift.Clear2 (8 * r + 1)) : QuarticShift.LocalNorm 2 (8 * r + 1)
```

- `QuarticShift.sectorSigns` · line 875 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sectorSigns {f : ℕ} (h : QuarticShift.Sector f) (a : ℤ) :
  ∃ u v, u ^ 2 + 3 * v ^ 2 = 4 * ↑f ∧ u % 6 = 5 ∧ v % 2 = 1 ∧ 0 ≤ u * a ∧ 0 ≤ v
```

- `QuarticShift.sectorPent` · line 896 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sectorPent {r f m : ℕ} (he : 6 * r + 1 = f * m) (hf : QuarticShift.Sector f) (hm : QuarticShift.Clear3 m)
  (hns : ¬IsSquare (24 * r + 1)) : ∃ u v, QuarticShift.PentOK r u v
```

- `QuarticShift.goodPair` · line 942 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.goodPair {n x : ℕ} (h : QuarticShift.GoodShift n x) : ∃ y, P n x y
```

- `QuarticShift.Density.fibers` · line 954 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.fibers {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β} (f : α → β)
  (hm : ∀ a ∈ s, f a ∈ t) {B : ℕ} (h : ∀ b ∈ t, ∀ (v : Finset α), (∀ x ∈ v, x ∈ s ∧ f x = b) → v.card ≤ B) :
  s.card ≤ t.card * B
```

- `QuarticShift.Density.vandermonde` · line 963 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Density.vandermonde {x g a b c d e : ℕ} (ha : ↑g ∣ ↑a ^ 4 - ↑x ^ 4) (hb : ↑g ∣ ↑b ^ 4 - ↑x ^ 4)
  (hc : ↑g ∣ ↑c ^ 4 - ↑x ^ 4) (hd : ↑g ∣ ↑d ^ 4 - ↑x ^ 4) (he : ↑g ∣ ↑e ^ 4 - ↑x ^ 4) :
  ↑g ∣
    (↑b - ↑a) * (↑c - ↑a) * (↑d - ↑a) * (↑e - ↑a) * (↑c - ↑b) * (↑d - ↑b) * (↑e - ↑b) * (↑d - ↑c) * (↑e - ↑c) *
      (↑e - ↑d)
```

- `QuarticShift.Density.fewRoots` · line 980 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.fewRoots {g t x : ℕ} (hgt : t ^ 10 ≤ g) (s : Finset ℕ) (j : ℕ)
  (hs : ∀ w ∈ s, w / t = j ∧ ↑g ∣ ↑w ^ 4 - ↑x ^ 4) (ht : 0 < t) : s.card ≤ 4
```

- `QuarticShift.Density.rootBound` · line 1019 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.rootBound {g t H : ℕ} (x : ℕ) (hgt : t ^ 10 ≤ g) (ht : 0 < t) (hh : t ≤ H) :
  (QuarticShift.Density.roots x g H).card * t ≤ 8 * H
```

- `QuarticShift.Density.doubleF` · line 1038 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.doubleF (p : QuarticShift.Density.Point) : 1 < a (QuarticShift.Density.F p)
```

- `QuarticShift.Density.coeffs` · line 1063 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Density.coeffs (p : QuarticShift.Density.Pair) :
  ↑(QuarticShift.Density.G p) * QuarticShift.Density.A p = QuarticShift.Density.du p ∧
    ↑(QuarticShift.Density.G p) * QuarticShift.Density.B p = QuarticShift.Density.dv p
```

- `QuarticShift.Density.cop` · line 1071 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.cop (p : QuarticShift.Density.Pair) (hg : 0 < QuarticShift.Density.G p) :
  (QuarticShift.Density.A p).natAbs.Coprime (QuarticShift.Density.B p).natAbs
```

- `QuarticShift.Density.heightBounds` · line 1077 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.heightBounds {p : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p)
  (hg : 0 < QuarticShift.Density.G p) :
  0 < QuarticShift.Density.height p ∧ QuarticShift.Density.height p * QuarticShift.Density.G p ≤ M
```

- `QuarticShift.Density.collision` · line 1096 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.collision {p : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p) :
  ↑(QuarticShift.Density.W p) ^ 4 - ↑x ^ 4 = 9 * ↑(QuarticShift.Density.G p) * QuarticShift.Density.linearPart p
```

- `QuarticShift.Density.collisionLine` · line 1109 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.collisionLine {p q : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p)
  (hq : QuarticShift.Density.Fits M x q) (hg : 0 < QuarticShift.Density.G p)
  (hw : QuarticShift.Density.W p = QuarticShift.Density.W q) (hgg : QuarticShift.Density.G p = QuarticShift.Density.G q)
  (ha : QuarticShift.Density.A p = QuarticShift.Density.A q)
  (hb : QuarticShift.Density.B p = QuarticShift.Density.B q) :
  QuarticShift.Density.A p * (2 * ↑(QuarticShift.Density.U p) - 2 * ↑(QuarticShift.Density.U q)) +
      QuarticShift.Density.B p * (4 * ↑(QuarticShift.Density.V p) - 4 * ↑(QuarticShift.Density.V q)) =
    0
```

- `QuarticShift.Density.extPair` · line 1123 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Density.extPair {p q : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p)
  (hq : QuarticShift.Density.Fits M x q) (hw : QuarticShift.Density.W p = QuarticShift.Density.W q)
  (hgg : QuarticShift.Density.G p = QuarticShift.Density.G q) (ha : QuarticShift.Density.A p = QuarticShift.Density.A q)
  (hb : QuarticShift.Density.B p = QuarticShift.Density.B q) (hu : QuarticShift.Density.U p = QuarticShift.Density.U q)
  (hv : QuarticShift.Density.V p = QuarticShift.Density.V q) : p = q
```

- `QuarticShift.Density.copDiv` · line 1134 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.copDiv {a b s t : ℤ} (hc : a.natAbs.Coprime b.natAbs) (h : a * s + b * t = 0) : ↑a.natAbs ∣ t
```

- `QuarticShift.Density.divEqual` · line 1143 · unverified · axioms `propext`

```lean
QuarticShift.Density.divEqual {a b h : ℕ} (hd : ↑h ∣ ↑a - ↑b) (he : a / h = b / h) : a = b
```

- `QuarticShift.Density.strip_card` · line 1153 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.strip_card {h : ℕ} (hh : 0 < h) : (QuarticShift.Density.strip h).card ≤ 12 * h
```

- `QuarticShift.Density.strip_mem` · line 1161 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.strip_mem (p : QuarticShift.Density.Pair) :
  (QuarticShift.Density.A p, QuarticShift.Density.B p) ∈ QuarticShift.Density.strip (QuarticShift.Density.height p)
```

- `QuarticShift.Density.slotInj` · line 1169 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.slotInj {p q : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p)
  (hq : QuarticShift.Density.Fits M x q) (hg : 0 < QuarticShift.Density.G p)
  (hw : QuarticShift.Density.W p = QuarticShift.Density.W q) (hgg : QuarticShift.Density.G p = QuarticShift.Density.G q)
  (ha : QuarticShift.Density.A p = QuarticShift.Density.A q) (hb : QuarticShift.Density.B p = QuarticShift.Density.B q)
  (he : QuarticShift.Density.slot p = QuarticShift.Density.slot q) : p = q
```

- `QuarticShift.Density.heightCount` · line 1196 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.heightCount {M x w g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hm : h ≤ M)
  (s : Finset QuarticShift.Density.Pair)
  (hs :
    ∀ p ∈ s,
      QuarticShift.Density.Fits M x p ∧
        QuarticShift.Density.W p = w ∧ QuarticShift.Density.G p = g ∧ QuarticShift.Density.height p = h) :
  s.card ≤ 60 * M
```

- `QuarticShift.Density.fixedCount` · line 1223 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.fixedCount {M x w g : ℕ} (hg : 0 < g) (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.Fits M x p ∧ QuarticShift.Density.W p = w ∧ QuarticShift.Density.G p = g) :
  s.card ≤ M / g * (60 * M)
```

- `QuarticShift.Density.chunkCount` · line 1245 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.chunkCount {H t g x : ℕ} (ht : 0 < t) (htH : t ≤ H) (htg : t ^ 10 ≤ g)
  (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.Valid H x p ∧ QuarticShift.Density.G p = g) :
  s.card ≤ 8 * H / t * (H ^ 2 / t ^ 10 * (60 * H ^ 2))
```

- `QuarticShift.Density.bandCount` · line 1266 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.bandCount {H t x : ℕ} (ht : 0 < t) (htH : t ≤ H) (s : Finset QuarticShift.Density.Pair)
  (hs :
    ∀ p ∈ s,
      QuarticShift.Density.Valid H x p ∧ t ^ 10 ≤ QuarticShift.Density.G p ∧ QuarticShift.Density.G p < (2 * t) ^ 10) :
  s.card * t ≤ 491520 * H ^ 5
```

- `QuarticShift.Density.offCount` · line 1285 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.offCount {H x t : ℕ} (ht : 0 < t) (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.Valid H x p ∧ t ^ 10 ≤ QuarticShift.Density.G p) : s.card * t ≤ 983040 * H ^ 5
```

- `QuarticShift.Density.diagCount` · line 1314 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.diagCount {H x : ℕ} (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.Valid H x p ∧ QuarticShift.Density.G p = 0) : s.card ≤ H ^ 4
```

- `QuarticShift.Density.collisionCount` · line 1343 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.collisionCount {H : ℕ} (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.X p < H ∧ QuarticShift.Density.Valid H (QuarticShift.Density.X p) p) :
  s.card ≤ 983041 * H ^ 6
```

- `QuarticShift.Density.imageSquare` · line 1367 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.imageSquare (s : Finset QuarticShift.Density.Point) :
  s.card ^ 2 ≤
    (Finset.image QuarticShift.Density.F s).card *
      {p ∈ s ×ˢ s | QuarticShift.Density.F p.1 = QuarticShift.Density.F p.2}.card
```

- `QuarticShift.Density.boxLower` · line 1388 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.boxLower (H : ℕ) :
  H ^ 4 ≤ 983041 * (Finset.image QuarticShift.Density.F (QuarticShift.Density.box H)).card
```

- `QuarticShift.Density.boxUpper` · line 1406 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.boxUpper {H : ℕ} {p : QuarticShift.Density.Point} (hp : p ∈ QuarticShift.Density.box H) :
  QuarticShift.Density.F p < 64 * H ^ 4
```

- `QuarticShift.Density.manyDouble` · line 1420 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.manyDouble (H : ℕ) : H ^ 4 ≤ 983041 * {n ∈ Finset.range (64 * H ^ 4) | 1 < a n}.card
```

- `QuarticShift.Progressions.Rcongr` · line 1435 · unverified · axioms `propext`

```lean
QuarticShift.Progressions.Rcongr {m x k v a b c : ℕ} (hx : x ≡ a [MOD m]) (hk : k ≡ b [MOD m]) (hv : v ≡ c [MOD m]) :
  QuarticShift.Progressions.R x k v ≡ QuarticShift.Progressions.R a b c [MOD m]
```

- `QuarticShift.Progressions.primeStart` · line 1443 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.primeStart (p n : ℕ) (hp : Nat.Prime p) :
  ∃ x k v, QuarticShift.Progressions.Regular p n x ∧ QuarticShift.Progressions.R x k v ≡ n [MOD p]
```

- `QuarticShift.Progressions.correction` · line 1478 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.correction {p n x k v : ℕ} (hp : Nat.Prime p) (hr : QuarticShift.Progressions.Regular p n x)
  (h : QuarticShift.Progressions.R x k v ≡ n [MOD p]) (a : ℤ) : ∃ i j, ↑p ∣ a - 2 * ↑k * ↑i - (4 * ↑v + 1) * ↑j
```

- `QuarticShift.Progressions.liftOne` · line 1502 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.liftOne {p n x k v m : ℕ} (hp : Nat.Prime p) (hr : QuarticShift.Progressions.Regular p n x)
  (hd : p ∣ m) (h : QuarticShift.Progressions.R x k v ≡ n [MOD m]) :
  ∃ u w, QuarticShift.Progressions.R x u w ≡ n [MOD m * p]
```

- `QuarticShift.Progressions.primePower` · line 1514 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.primePower (p n e : ℕ) (hp : Nat.Prime p) :
  ∃ x k v, QuarticShift.Progressions.R x k v ≡ n [MOD p ^ e]
```

- `QuarticShift.Progressions.allModuli` · line 1527 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.allModuli (m n : ℕ) (hm : 0 < m) : ∃ x k v, QuarticShift.Progressions.R x k v ≡ n [MOD m]
```

- `QuarticShift.Progressions.rotateDouble` · line 1542 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotateDouble (m x k v : ℕ) (h : 2 * v + 1 < 4 * m * k) :
  1 < a (QuarticShift.Progressions.rotated m x k v)
```

- `QuarticShift.Progressions.rotateMod` · line 1564 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotateMod (m x k v : ℕ) :
  QuarticShift.Progressions.rotated m x k v ≡ QuarticShift.Progressions.R x k v [MOD m]
```

- `QuarticShift.Progressions.rotatedBound` · line 1568 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotatedBound {m x k v : ℕ} (hx : x < m) (hk : k < 2 * m) (hv : v < m) :
  QuarticShift.Progressions.rotated m x k v < 65 * m ^ 4
```

- `QuarticShift.Progressions.residueDouble` · line 1580 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.residueDouble (m n : ℕ) (hm : 0 < m) : ∃ N < 65 * m ^ 4, N ≡ n [MOD m] ∧ 1 < a N
```

- `QuarticShift.Progressions.frequentDouble` · line 1593 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.frequentDouble (m n L : ℕ) (hm : 0 < m) : ∃ N > L, N ≡ n [MOD m] ∧ 1 < a N
```

- `QuarticShift.Sieve.primorialDiv` · line 1616 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) : ∏ p ∈ s, p ^ (n / p) ∣ n.factorial
```

- `QuarticShift.Sieve.logSum` · line 1636 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
  ∑ p ∈ s, ↑(n / p) * Real.log ↑p ≤ ↑n * Real.log ↑n
```

- `QuarticShift.Sieve.sumWeights` · line 1647 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
  (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z ^ 2 ∧ w p * ↑p ≤ 32) : ∑ p ∈ s, w p ≤ 128
```

- `QuarticShift.Sieve.rate_pos` · line 1683 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.rate_pos (p : ℕ) : 0 < QuarticShift.Sieve.rate p
```

- `QuarticShift.Sieve.width_le` · line 1686 · unverified · axioms none

```lean
QuarticShift.Sieve.width_le (p : ℕ) : QuarticShift.Sieve.width p ≤ 8
```

- `QuarticShift.Sieve.width_ge` · line 1687 · unverified · axioms none

```lean
QuarticShift.Sieve.width_ge (p : ℕ) : 4 ≤ QuarticShift.Sieve.width p
```

- `QuarticShift.Sieve.tBound` · line 1697 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : QuarticShift.Sieve.Correct w z s) :
  QuarticShift.Sieve.T w z s ≤ 2 ^ 192
```

- `QuarticShift.Sieve.admissible` · line 1725 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.admissible {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) {p : ℕ}
  (hp : p ∈ s) : w p ≤ 1 / 2 ∧ 3 ≤ QuarticShift.Sieve.rate p * (1 - w p)
```

- `QuarticShift.Sieve.half` · line 1740 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) {p : ℕ}
  (hp : p ∈ s) : w p ≤ 1 / 2
```

- `QuarticShift.Sieve.largeFactor` · line 1743 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.largeFactor (r w : ℝ) (hw : 0 ≤ w) (hr : 3 ≤ r * (1 - w)) : 1 + 2 * w ≤ (1 + r * w) * (1 - w)
```

- `QuarticShift.Sieve.vPos` · line 1746 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) :
  0 < QuarticShift.Sieve.V w s
```

- `QuarticShift.Sieve.tPos` · line 1749 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) :
  0 < QuarticShift.Sieve.T w z s
```

- `QuarticShift.Sieve.compareV` · line 1756 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) :
  QuarticShift.Sieve.V w ({x ∈ s | x ≤ z}) ≤ QuarticShift.Sieve.T w z s * QuarticShift.Sieve.V w s
```

- `QuarticShift.Sieve.restrictApprox` · line 1789 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.restrictApprox {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
  (ha : QuarticShift.Sieve.Approx F w u (insert p P) X D) (hp : p ∉ P) :
  QuarticShift.Sieve.Approx F w ({i ∈ u | F p i = true}) P (X * w p) (D * (↑p * w p))
```

- `QuarticShift.Sieve.siftDiff` · line 1800 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.siftDiff (F : QuarticShift.Sieve.Event) (u P : Finset ℕ) (p : ℕ) :
  ↑(QuarticShift.Sieve.sift F u (insert p P)).card =
    ↑(QuarticShift.Sieve.sift F u P).card - ↑(QuarticShift.Sieve.sift F ({i ∈ u | F p i = true}) P).card
```

- `QuarticShift.Sieve.estimateTwo` · line 1817 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateTwo : QuarticShift.Sieve.Estimate 2
```

- `QuarticShift.Sieve.estimateSmall` · line 1836 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : QuarticShift.Sieve.Estimate b)
  {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : QuarticShift.Sieve.Correct w b P) {k : ℕ}
  {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + k) ≤ X)
  (ha : QuarticShift.Sieve.Approx F w u P X D) :
  2 ^ k * |↑(QuarticShift.Sieve.sift F u P).card - X * QuarticShift.Sieve.V w P| ≤ X * QuarticShift.Sieve.V w P
```

- `QuarticShift.Sieve.estimateStart` · line 1857 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : QuarticShift.Sieve.Estimate b)
  {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : QuarticShift.Sieve.Correct w (b ^ 2) P) {u : Finset ℕ}
  {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + 0) ≤ X) (ha : QuarticShift.Sieve.Approx F w u P X D) :
  2 ^ 0 * |↑(QuarticShift.Sieve.sift F u P).card - X * QuarticShift.Sieve.V w P| ≤
    2 * QuarticShift.Sieve.T w (b ^ 2) P * (X * QuarticShift.Sieve.V w P)
```

- `QuarticShift.Sieve.combine` · line 1894 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combine {r x y X T w V : ℝ} {k : ℕ} (h1 : 2 ^ (k + 1) * |x - X * V| ≤ 2 * T * (X * V))
  (h2 : 2 ^ k * |y - X * w * V| ≤ 2 * T * (X * w * V)) (hw : 0 ≤ w) (hl : 3 ≤ r * (1 - w)) :
  2 ^ (k + 1) * |x - y - X * ((1 - w) * V)| ≤ 2 * ((1 + r * w) * T) * (X * ((1 - w) * V))
```

- `QuarticShift.Sieve.estimateStep` · line 1908 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : QuarticShift.Sieve.Estimate b) :
  QuarticShift.Sieve.Estimate (b ^ 2)
```

- `QuarticShift.Sieve.ceiling` · line 1957 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b ^ 2 ∧ QuarticShift.Sieve.Estimate b
```

- `QuarticShift.Sieve.positive` · line 1977 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.positive {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ} (hz : 2 ≤ Z)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p * ↑p ≤ ↑(QuarticShift.Sieve.width p)) (hx : Z ^ 800 ≤ X)
  (ha : QuarticShift.Sieve.Approx F w u P (↑X) 1) : (QuarticShift.Sieve.sift F u P).Nonempty
```

- `QuarticShift.Sieve.combineCongr` · line 1998 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h : ∀ p ∈ s, x ≡ a [MOD p]) :
  x ≡ a [MOD ∏ p ∈ s, p]
```

- `QuarticShift.Sieve.residueError` · line 2012 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.residueError (N m a : ℕ) (hm : 0 < m) : |↑{x ∈ Finset.range N | x ≡ a [MOD m]}.card - ↑N / ↑m| ≤ 1
```

- `QuarticShift.Sieve.tupleError` · line 2062 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p) (t : (p : ℕ) → p ∈ Q → ZMod p) :
  |↑{i ∈ Finset.range N | QuarticShift.Sieve.tuple Q i = t}.card - ↑N / ↑(∏ p ∈ Q, p)| ≤ 1
```

- `QuarticShift.Sieve.approximation` · line 2093 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.approximation (A : QuarticShift.Sieve.Residues) (N : ℕ) (P : Finset ℕ) (hs : ∀ p ∈ P, Nat.Prime p) :
  QuarticShift.Sieve.Approx (QuarticShift.Sieve.event A) (QuarticShift.Sieve.weight A) (Finset.range N) P (↑N) 1
```

- `QuarticShift.Sieve.avoidSet` · line 2117 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidSet {P : Finset ℕ} {Z N : ℕ} (A : QuarticShift.Sieve.Residues) (hz : 2 ≤ Z) (hN : Z ^ 800 ≤ N)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ QuarticShift.Sieve.width p) : ∃ i < N, ∀ p ∈ P, ↑i ∉ A p
```

- `QuarticShift.Sieve.quarticCard` · line 2139 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (QuarticShift.Sieve.quarticSet n a p).card ≤ 4
```

- `QuarticShift.Sieve.quarticMem` · line 2145 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p) (he : n = (a + 385 * i) ^ 4 + r)
  (hd : p ∣ 8 * r + 1) : ↑i ∈ QuarticShift.Sieve.quarticSet n a p
```

- `QuarticShift.Sieve.roughProgression` · line 2166 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
  ∃ i < Z ^ 800, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8 * r + 1
```

- `QuarticShift.Sieve.relative` · line 2182 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.relative {A : QuarticShift.Sieve.Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z)
  (hs : QuarticShift.Sieve.Allowed A Z P) (hd : 0 ≤ D) (hx : D * ↑Z ^ 800 ≤ X)
  (ha : QuarticShift.Sieve.Approx (QuarticShift.Sieve.event A) (QuarticShift.Sieve.weight A) u P X D) :
  have M := X * QuarticShift.Sieve.V (QuarticShift.Sieve.weight A) P;
  M ≤ 2 * ↑(QuarticShift.Sieve.sift (QuarticShift.Sieve.event A) u P).card ∧
    ↑(QuarticShift.Sieve.sift (QuarticShift.Sieve.event A) u P).card ≤ 2 * M
```

- `QuarticShift.Sieve.extraCost` · line 2208 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.extraCost {A : QuarticShift.Sieve.Residues} {P : Finset ℕ} {Z q R : ℕ} (hz : 2 ≤ Z)
  (hs : QuarticShift.Sieve.Allowed A Z P) (hq : Nat.Prime q) (hl : Z < q) (hb : (A q).card ≤ R) :
  ↑{i ∈ QuarticShift.Sieve.sift (QuarticShift.Sieve.event A) (Finset.range (Z ^ 801)) P |
          QuarticShift.Sieve.event A q i = true}.card ≤
    2 * ↑R * ↑Z ^ 800 * QuarticShift.Sieve.V (QuarticShift.Sieve.weight A) P
```

- `QuarticShift.Sieve.avoidMore` · line 2252 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidMore {A : QuarticShift.Sieve.Residues} {P E : Finset ℕ} {Z R : ℕ} (hz : 2 ≤ Z)
  (hs : QuarticShift.Sieve.Allowed A Z P) (hE : ∀ p ∈ E, Nat.Prime p ∧ Z < p ∧ (A p).card ≤ R)
  (hsize : 4 * R * E.card < Z) : ∃ i < Z ^ 801, ∀ p ∈ P ∪ E, ↑i ∉ A p
```

- `QuarticShift.Sieve.roughExtra` · line 2301 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ) (hE : 16 * E.card < Z) :
  ∃ i < Z ^ 801, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z ∨ p ∈ E → ¬p ∣ 8 * r + 1
```

- `QuarticShift.Sieve.fiveTable` · line 2334 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.fiveTable (t : ZMod 125) :
  have u := QuarticShift.Sieve.fiveTrial t;
  have A := 8 * (t - u ^ 4) + 1;
  have B := 6 * (t - u ^ 4) + 1;
  (A.val % 5 ≠ 0 ∨ A.val = 25) ∧ B.val % 5 ≠ 0
```

- `QuarticShift.Sieve.atFive` · line 2340 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.atFive (n : ℕ) : ∃ i, QuarticShift.Sieve.LocalChoice n 125 i
```

- `QuarticShift.Sieve.atSeven` · line 2373 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.atSeven (n : ℕ) : ∃ i, QuarticShift.Sieve.LocalChoice n 7 i
```

- `QuarticShift.Sieve.atOther` · line 2402 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.atOther {p : ℕ} [NeZero p] (h : QuarticShift.Sieve.Pass p) (h7 : p ≠ 7) (h125 : p ≠ 125) (n : ℕ) :
  ∃ i, QuarticShift.Sieve.LocalChoice n p i
```

- `QuarticShift.Sieve.baseChoice` · line 2432 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.baseChoice (n p : ℕ) (hp : p ∈ QuarticShift.Sieve.baseSet) :
  ∃ i, QuarticShift.Sieve.LocalChoice n p i
```

- `QuarticShift.Sieve.stepProd` · line 2439 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stepProd : QuarticShift.Sieve.step = ∏ p ∈ QuarticShift.Sieve.baseSet, p
```

- `QuarticShift.Sieve.stepNZ` · line 2441 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stepNZ {p : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p) : ↑QuarticShift.Sieve.step ≠ 0
```

- `QuarticShift.Sieve.baseProg` · line 2457 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.baseProg (n : ℕ) :
  ∃ a < QuarticShift.Sieve.step,
    ∀ (x r : ℕ), n = x ^ 4 + r → x ≡ a [MOD QuarticShift.Sieve.step] → QuarticShift.Sieve.Base n r
```

- `QuarticShift.Sieve.quarticSize` · line 2495 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticSize (n a c p : ℕ) (hp : Nat.Prime p) : (QuarticShift.Sieve.quartic n a c p).card ≤ 4
```

- `QuarticShift.Sieve.quarticContains` · line 2501 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticContains {n a p i r c : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p) (hc : c = 6 ∨ c = 8)
  (he : n = (a + QuarticShift.Sieve.step * i) ^ 4 + r) (hd : p ∣ c * r + 1) : ↑i ∈ QuarticShift.Sieve.quartic n a c p
```

- `QuarticShift.Sieve.bothSize` · line 2519 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.bothSize (n a p : ℕ) (hp : Nat.Prime p) : (QuarticShift.Sieve.bothSets n a p).card ≤ 8
```

- `QuarticShift.Sieve.roughBoth` · line 2522 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughBoth {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) (E : Finset ℕ) (hE : 32 * E.card < Z) :
  ∃ i < Z ^ 801,
    ∀ (r : ℕ),
      n = (a + QuarticShift.Sieve.step * i) ^ 4 + r →
        ∀ (p : ℕ), Nat.Prime p → 41 ≤ p → p ≤ Z ∨ p ∈ E → ¬p ∣ 8 * r + 1 ∧ ¬p ∣ 6 * r + 1
```

- `QuarticShift.Sieve.pairedSelection` · line 2548 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.pairedSelection {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + QuarticShift.Sieve.step * Z ^ 801) ^ 4 ≤ n)
  (E : Finset ℕ) (hE : 32 * E.card < Z) :
  ∃ x r,
    L ≤ x ∧
      x < L + QuarticShift.Sieve.step * Z ^ 801 ∧
        n = x ^ 4 + r ∧
          QuarticShift.Sieve.Base n r ∧
            ∀ (p : ℕ), QuarticShift.Bad 2 (8 * r + 1) p ∨ QuarticShift.Bad 3 (6 * r + 1) p → Z < p ∧ p ∉ E
```

- `QuarticShift.Sieve.nineteen` · line 2583 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.nineteen (n : ℕ) :
  ∃ x z, x < 19 ∧ z < 19 ∧ x ≠ z ∧ ∀ (i r : ℕ), i = x ∨ i = z → n = i ^ 4 + r → ¬IsSquare r ∧ ¬IsSquare (24 * r + 1)
```

- `QuarticShift.Sieve.jointFromBase` · line 2613 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.jointFromBase {Z x n r : ℕ} (hl : n < (2 * QuarticShift.Sieve.step * (Z + 1) ^ 801) ^ 4)
  (he : n = x ^ 4 + r) (hb : QuarticShift.Sieve.Base n r)
  (h : ∀ (p : ℕ), QuarticShift.Bad 2 (8 * r + 1) p ∨ QuarticShift.Bad 3 (6 * r + 1) p → Z < p) :
  QuarticShift.Sieve.Joint n x
```

- `QuarticShift.Sieve.twoJoint` · line 2630 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.twoJoint (n : ℕ) (hn : 1048576 ≤ n) :
  ∃ x z, x ≠ z ∧ QuarticShift.Sieve.Joint n x ∧ QuarticShift.Sieve.Joint n z
```

- `QuarticShift.Sieve.memFlaws` · line 2662 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.memFlaws {p d m : ℕ} : p ∈ QuarticShift.Sieve.flaws d m ↔ QuarticShift.Bad d m p
```

- `QuarticShift.Sieve.cardDefects` · line 2668 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.cardDefects (d m : ℕ) : (QuarticShift.Sieve.flaws d m).card ≤ QuarticShift.Sieve.defects d m
```

- `QuarticShift.Sieve.defectsBound` · line 2675 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.defectsBound {d m K : ℕ} (hm : 0 < m) (hh : ∀ (p : ℕ), QuarticShift.Bad d m p → m < p ^ K) :
  QuarticShift.Sieve.defects d m < K ∨ K = 0
```

- `QuarticShift.Sieve.stripFlaws` · line 2698 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stripFlaws {d m : ℕ} (hd0 : d = 2 ∨ d = 3) (hm : m % 2 = 1) :
  ∃ a b, m = (∏ p ∈ QuarticShift.Sieve.flaws d m, p) * (a ^ 2 + d * b ^ 2)
```

- `QuarticShift.Sieve.factorsParity` · line 2735 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.factorsParity (d m : ℕ) :
  QuarticShift.Sieve.defects d m % 2 = (QuarticShift.Sieve.flaws d m).card % 2
```

- `QuarticShift.Sieve.even2` · line 2748 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.even2 (r : ℕ) : (QuarticShift.Sieve.flaws 2 (8 * r + 1)).card % 2 = 0
```

- `QuarticShift.Sieve.bad3residue` · line 2773 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.bad3residue {r p : ℕ} (hp : QuarticShift.Bad 3 (6 * r + 1) p) : p % 3 = 2
```

- `QuarticShift.Sieve.even3` · line 2779 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.even3 (r : ℕ) : (QuarticShift.Sieve.flaws 3 (6 * r + 1)).card % 2 = 0
```

- `QuarticShift.Sieve.separate` · line 2799 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.separate (r : ℕ) :
  Disjoint (QuarticShift.Sieve.flaws 2 (8 * r + 1)) (QuarticShift.Sieve.flaws 3 (6 * r + 1))
```

- `QuarticShift.Sieve.zeroFlaws` · line 2808 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.zeroFlaws {m d : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1)
  (h : (QuarticShift.Sieve.flaws d m).card = 0) : QuarticShift.LocalNorm d m
```

- `QuarticShift.Sieve.sevenClear` · line 2817 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.sevenClear {r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : QuarticShift.LocalNorm 3 (6 * r + 1)) :
  QuarticShift.LocalNorm 3 m
```

- `QuarticShift.Sieve.narrowJoint` · line 2839 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.narrowJoint {n x : ℕ} (hx : QuarticShift.Sieve.Joint n x) :
  ∃ r,
    QuarticShift.Sieve.Narrow n x r ∧
      ((2 * QuarticShift.Sieve.step) ^ 4 ≤ n → (∃ k, n ≡ k ^ 4 + 1 [MOD 7]) → 7 ∣ 6 * r + 1)
```

- `QuarticShift.Sieve.narrowObstruction` · line 2853 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.narrowObstruction {n : ℕ} (hn : 1048576 ≤ n) (hf : a n ≤ 1) :
  ∃ x r,
    (∀ (y : ℕ), ¬P n x y) ∧
      QuarticShift.Sieve.Narrow n x r ∧
        2 ≤ (QuarticShift.Sieve.flaws 2 (8 * r + 1)).card ∧
          ((2 * QuarticShift.Sieve.step) ^ 4 ≤ n →
            (∃ k, n ≡ k ^ 4 + 1 [MOD 7]) → 2 ≤ (QuarticShift.Sieve.flaws 3 (6 * r + 1)).card)
```

- `QuarticShift.Sieve.stripBlock` · line 2882 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stripBlock {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + 385 * Z ^ 800) ^ 4 ≤ n) :
  ∃ x, L ≤ x ∧ x < L + 385 * Z ^ 800 ∧ QuarticShift.Sieve.Stripped n x Z
```

- `QuarticShift.Sieve.fromStrip` · line 2914 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.fromStrip {Z x n : ℕ} (hl : n < (770 * (Z + 1) ^ 800) ^ 4) (h : QuarticShift.Sieve.Stripped n x Z) :
  QuarticShift.Sieve.Rough n x
```

- `QuarticShift.Sieve.twoRough` · line 2930 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.twoRough (n : ℕ) (hn : 1048576 ≤ n) :
  ∃ x z, x ≠ z ∧ QuarticShift.Sieve.Rough n x ∧ QuarticShift.Sieve.Rough n z
```

- `QuarticShift.Sieve.memTrouble` · line 2958 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.memTrouble {p r : ℕ} : p ∈ QuarticShift.Sieve.trouble r ↔ QuarticShift.Bad 2 (8 * r + 1) p
```

- `QuarticShift.Sieve.cardCost` · line 2964 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.cardCost (r : ℕ) : (QuarticShift.Sieve.trouble r).card ≤ QuarticShift.Sieve.cost r
```

- `QuarticShift.Sieve.costBound` · line 2971 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.costBound {n x r : ℕ} (he : n = x ^ 4 + r)
  (hh : ∀ (p : ℕ), QuarticShift.Bad 2 (8 * r + 1) p → 8 * n + 1 < p ^ 3230) : QuarticShift.Sieve.cost r < 3230
```

- `QuarticShift.Sieve.splitTrouble` · line 2991 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.splitTrouble (r : ℕ) :
  ∃ a b, 8 * r + 1 = (∏ p ∈ QuarticShift.Sieve.trouble r, p) * (a ^ 2 + 2 * b ^ 2)
```

- `QuarticShift.Sieve.selected` · line 3028 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.selected {n Z L : ℕ} (hz : 11 ≤ Z) (hL : (L + 385 * Z ^ 801) ^ 4 ≤ n) (E : Finset ℕ)
  (hE : 16 * E.card < Z) :
  ∃ x r, L ≤ x ∧ x < L + 385 * Z ^ 801 ∧ n = x ^ 4 + r ∧ ¬IsSquare r ∧ ∀ p ∈ QuarticShift.Sieve.trouble r, Z < p ∧ p ∉ E
```

- `QuarticShift.Sieve.gapOfMiss` · line 3060 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.gapOfMiss {n Z x r : ℕ} (hz : 11 ≤ Z) (hhi : n < (770 * (Z + 1) ^ 801) ^ 4) (he : n = x ^ 4 + r)
  (hs : ¬IsSquare r) (hL : ∀ p ∈ QuarticShift.Sieve.trouble r, Z < p) (hf : ¬∃ y, P n x y) :
  QuarticShift.Sieve.Gap n Z r
```

- `QuarticShift.Sieve.newGap` · line 3082 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.newGap {n Z : ℕ} (hz : 11 ≤ Z) (hlo : (770 * Z ^ 801) ^ 4 ≤ n) (hhi : n < (770 * (Z + 1) ^ 801) ^ 4)
  (hf : a n ≤ 1) (E : Finset ℕ) (hE : 16 * E.card < Z) :
  ∃ r, QuarticShift.Sieve.Gap n Z r ∧ Disjoint (QuarticShift.Sieve.trouble r) E
```

- `QuarticShift.Sieve.disjointGaps` · line 3100 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.disjointGaps {n Z : ℕ} (hz : 11 ≤ Z) (hlo : (770 * Z ^ 801) ^ 4 ≤ n)
  (hhi : n < (770 * (Z + 1) ^ 801) ^ 4) (hf : a n ≤ 1) (k : ℕ) (hk : 51680 * k ≤ Z) :
  ∃ s,
    s.card = k ∧
      (∀ r ∈ s, QuarticShift.Sieve.Gap n Z r) ∧
        ∀ r ∈ s, ∀ t ∈ s, r ≠ t → Disjoint (QuarticShift.Sieve.trouble r) (QuarticShift.Sieve.trouble t)
```

- `QuarticShift.Waves.closeTwo` · line 3143 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.closeTwo {s : Finset ℕ} {ε : ℝ} (e : ℕ → ℝ) (hε : 0 < ε) (hL : 2 ≤ s.card)
  (he : ∀ h ∈ s, |e h| ≤ ε) : ∃ i ∈ s, ∃ j ∈ s, i < j ∧ |e j - e i| * ↑s.card ≤ 5 * ε
```

- `QuarticShift.Waves.firstDenom` · line 3174 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.firstDenom {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ Finset.range M) (hε : 0 < ε) (hL : 2 ≤ s.card)
  (he : ∀ h ∈ s, QuarticShift.Waves.Near (↑h * α) ε) :
  ∃ q, 0 < q ∧ q ≤ M ∧ QuarticShift.Waves.Near (↑q * α) (5 * ε / ↑s.card)
```

- `QuarticShift.Waves.minimalGap` · line 3185 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.minimalGap {α T : ℝ} {q i j : ℕ} {a b c : ℤ} (ha : |↑q * α - ↑a| ≤ T)
  (hmin : ∀ (m : ℕ), 0 < m → m < q → ¬QuarticShift.Waves.Near (↑m * α) T) (hij : i < j) (hd : j - i < q)
  (ht : ↑q * b - a * ↑i = ↑q * c - a * ↑j) : False
```

- `QuarticShift.Waves.integerCount` · line 3203 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.integerCount (R : ℝ) (hr : 0 ≤ R) : ↑(Finset.Icc (-⌊R⌋) ⌊R⌋).card ≤ 2 * R + 1
```

- `QuarticShift.Waves.concentration` · line 3212 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.concentration {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ Finset.range M) (hε : 0 < ε)
  (hL : 2 ≤ s.card) (hsize : 32 * ↑M * ε < ↑s.card) (he : ∀ h ∈ s, QuarticShift.Waves.Near (↑h * α) ε) :
  ∃ q, 0 < q ∧ q * s.card ≤ 8 * M ∧ QuarticShift.Waves.Near (↑q * α) (5 * ε / ↑s.card)
```

- `QuarticShift.Waves.phase_add` · line 3278 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_add (x y : ℝ) :
  QuarticShift.Waves.phase (x + y) = QuarticShift.Waves.phase x * QuarticShift.Waves.phase y
```

- `QuarticShift.Waves.phase_norm` · line 3285 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_norm (x : ℝ) : ‖QuarticShift.Waves.phase x‖ = 1
```

- `QuarticShift.Waves.phase_int` · line 3287 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_int (a : ℤ) : QuarticShift.Waves.phase ↑a = 1
```

- `QuarticShift.Waves.phase_neg` · line 3293 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_neg (x : ℝ) : QuarticShift.Waves.phase (-x) = (starRingEnd ℂ) (QuarticShift.Waves.phase x)
```

- `QuarticShift.Waves.phase_sub` · line 3298 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_sub (x y : ℝ) :
  QuarticShift.Waves.phase (x - y) = QuarticShift.Waves.phase x * (starRingEnd ℂ) (QuarticShift.Waves.phase y)
```

- `QuarticShift.Waves.waveBound` · line 3301 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.waveBound (P : ℕ → ℝ) (N : ℕ) : ‖QuarticShift.Waves.wave P N‖ ≤ ↑N
```

- `QuarticShift.Waves.phaseLower` · line 3305 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseLower (x : ℝ) : 4 * |x - ↑(round x)| ≤ ‖QuarticShift.Waves.phase x - 1‖
```

- `QuarticShift.Waves.linearBound` · line 3323 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.linearBound {P : ℕ → ℝ} {α β : ℝ} (h : ∀ (i : ℕ), P i = α * ↑i + β) (N : ℕ) :
  ‖QuarticShift.Waves.wave P N‖ * |α - ↑(round α)| ≤ 1
```

- `QuarticShift.Waves.triangleSum` · line 3343 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.triangleSum (P : ℕ → ℝ) (N : ℕ) :
  ‖QuarticShift.Waves.wave P N‖ ^ 2 ≤
    2 * ∑ h ∈ Finset.range N, ‖QuarticShift.Waves.wave (QuarticShift.Waves.delta P h) (N - h)‖
```

- `QuarticShift.Waves.scale_pos` · line 3391 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.scale_pos {M : ℕ} (hM : 0 < M) (i : ℕ) : 0 < QuarticShift.Waves.scale M i
```

- `QuarticShift.Waves.levelBound` · line 3395 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.levelBound (F : ℕ → ℝ) {M N : ℕ} (hM : 0 < M) (hf : ∀ (h : ℕ), F h ≤ ↑M) (J : ℕ) :
  ∑ h ∈ Finset.range N, F h ≤
    ↑N * QuarticShift.Waves.scale M J +
      ∑ j ∈ Finset.range J, ↑(QuarticShift.Waves.level F N M j).card * QuarticShift.Waves.scale M j
```

- `QuarticShift.Waves.largeLevel` · line 3414 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.largeLevel {P : ℕ → ℝ} {N M K J : ℕ} (hN : N ≤ M) (hM : 0 < M) (hk : 0 < K) (hJ : 4 * K ^ 2 ≤ 2 ^ J)
  (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave P N‖) :
  have F := fun i => ‖QuarticShift.Waves.wave (QuarticShift.Waves.delta P i) (N - i)‖;
  ∃ i < J, M * 2 ^ i ≤ 4 * J * K ^ 2 * (QuarticShift.Waves.level F N M i).card
```

- `QuarticShift.Waves.Near.mono` · line 3462 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.Near.mono {x t r : ℝ} (h : QuarticShift.Waves.Near x t) (ht : t ≤ r) : QuarticShift.Waves.Near x r
```

- `QuarticShift.Waves.quadraticInverse` · line 3466 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticInverse {P : ℕ → ℝ} {N M K J : ℕ} {α β γ : ℝ}
  (hp : ∀ (i : ℕ), P i = α * ↑i ^ 2 + β * ↑i + γ) (hN : N ≤ M) (hk : 0 < K) (hJ : 4 * K ^ 2 ≤ 2 ^ J)
  (hM : 256 * J * K ^ 2 < M) (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave P N‖) :
  QuarticShift.Waves.Arc α M 2 (256 * J * K ^ 2)
```

- `QuarticShift.Waves.commonDenom` · line 3526 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.commonDenom {D : ℕ} (hD : 0 < D) (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ h ∈ s, 0 < f h ∧ f h ≤ D) :
  ∃ q, 0 < q ∧ q ≤ D ∧ s.card ≤ D * {h ∈ s | f h = q}.card
```

- `QuarticShift.Waves.liftArc` · line 3540 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.liftArc {α : ℝ} {B D M d : ℕ} (hD : 0 < D) (hd : 0 < d) (hM : QuarticShift.Waves.boost B D < M)
  {s : Finset ℕ} (hs : s ⊆ Finset.range M) (hc : M ≤ B * s.card) (ha : ∀ h ∈ s, QuarticShift.Waves.Arc (↑h * α) M d D) :
  QuarticShift.Waves.Arc α M (d + 1) (QuarticShift.Waves.boost B D)
```

- `QuarticShift.Waves.manyDiff` · line 3579 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.manyDiff {P : ℕ → ℝ} {N M K : ℕ} (hN : N ≤ M) (hm : 0 < M)
  (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave P N‖) :
  ∃ s ⊆ Finset.range M,
    M ≤ 4 * K ^ 2 * s.card ∧
      ∀ i ∈ s, ↑M ≤ ↑(4 * K ^ 2) * ‖QuarticShift.Waves.wave (QuarticShift.Waves.delta P i) (N - i)‖
```

- `QuarticShift.Waves.boost_ge` · line 3609 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.boost_ge {B : ℕ} (hB : 0 < B) (D : ℕ) : D ≤ QuarticShift.Waves.boost B D
```

- `QuarticShift.Waves.quarticInverse` · line 3618 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticInverse {M K J : ℕ} {α : ℝ} (hk : 0 < K) (hj : 0 < J)
  (hJ : 4 * (4 * (4 * K ^ 2) ^ 2) ^ 2 ≤ 2 ^ J) (hM : QuarticShift.Waves.quarticScale K J < M)
  (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave (fun i => α * ↑i ^ 4) M‖) :
  QuarticShift.Waves.Arc α M 4 (12 * QuarticShift.Waves.quarticScale K J)
```

- `QuarticShift.Waves.arcPiece` · line 3657 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.arcPiece {W q D : ℕ} (hq : 0 < q) (hD : q ≤ D) (hW : 8 * D < W) :
  {b ∈ Finset.range W | QuarticShift.Waves.Near (↑q * QuarticShift.Waves.freq W b) (8 * ↑D / ↑W)}.card ≤ 38 * D
```

- `QuarticShift.Waves.arcCount` · line 3710 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.arcCount {W M d D : ℕ} (hW : W = 8 * M ^ d) :
  {b ∈ Finset.range W | QuarticShift.Waves.Arc (QuarticShift.Waves.freq W b) M d D}.card ≤ 38 * D ^ 2
```

- `QuarticShift.Waves.amp_mem` · line 3731 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.amp_mem (P : ℕ → ℝ) {M : ℕ} (hm : 0 < M) : QuarticShift.Waves.amp P M ∈ Set.Icc 0 1
```

- `QuarticShift.Waves.amp_big` · line 3734 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.amp_big {P : ℕ → ℝ} {M j : ℕ} (hm : 0 < M) (h : 1 / 2 ^ j ≤ QuarticShift.Waves.amp P M) :
  ↑M ≤ ↑(2 ^ j) * ‖QuarticShift.Waves.wave P M‖
```

- `QuarticShift.Waves.scaleSmall` · line 3741 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Waves.scaleSmall (j : ℕ) :
  12 * QuarticShift.Waves.quarticScale (2 ^ j) (14 + 8 * j) ≤ QuarticShift.Waves.rad j
```

- `QuarticShift.Waves.qlevel` · line 3752 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Waves.qlevel (j : ℕ) : 4 * (4 * (4 * (2 ^ j) ^ 2) ^ 2) ^ 2 ≤ 2 ^ (14 + 8 * j)
```

- `QuarticShift.Waves.Arc.increase` · line 3760 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.Arc.increase {α : ℝ} {M d D E : ℕ} (h : QuarticShift.Waves.Arc α M d D) (hle : D ≤ E) :
  QuarticShift.Waves.Arc α M d E
```

- `QuarticShift.Waves.quarticArc` · line 3765 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticArc {H W b j : ℕ} (hH : QuarticShift.Waves.rad j < H)
  (h : 1 / 2 ^ j ≤ QuarticShift.Waves.Xamp H W b) :
  QuarticShift.Waves.Arc (QuarticShift.Waves.freq W b) H 4 (QuarticShift.Waves.rad j)
```

- `QuarticShift.Waves.quarticCount` · line 3772 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticCount {H W : ℕ} (hW : W = 8 * H ^ 4) (j : ℕ) :
  {b ∈ Finset.range W | 1 / 2 ^ j ≤ QuarticShift.Waves.Xamp H W b}.card ≤ 2 ^ (1000 * (j + 1))
```

- `QuarticShift.Waves.quadraticArc` · line 3790 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticArc {c l M W b j : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 2) (hM : QuarticShift.Waves.qrad j < M)
  (h : 1 / 2 ^ j ≤ QuarticShift.Waves.Qamp c l M W b) :
  QuarticShift.Waves.Arc (QuarticShift.Waves.freq W b) M 2 (2 * QuarticShift.Waves.qrad j)
```

- `QuarticShift.Waves.quadraticCount` · line 3803 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticCount {M W c : ℕ} (hW : W = 8 * M ^ 2) (hc : 1 ≤ c) (hc' : c ≤ 2) (l j : ℕ) :
  {b ∈ Finset.range W | 1 / 2 ^ j ≤ QuarticShift.Waves.Qamp c l M W b}.card ≤ 2 ^ 26 * (j + 1) ^ 2 * (2 ^ j) ^ 4
```

- `QuarticShift.Waves.layerMajor` · line 3821 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.layerMajor (F : ℕ → ℝ) {s : Finset ℕ} (hF : ∀ b ∈ s, 0 ≤ F b ∧ F b ≤ 1) (J m : ℕ) :
  ∑ b ∈ s, F b ^ m ≤
    ↑s.card * (1 / 2 ^ J) ^ m + ∑ i ∈ Finset.range J, ↑{b ∈ s | 1 / 2 ^ (i + 1) ≤ F b}.card * (1 / 2 ^ i) ^ m
```

- `QuarticShift.Waves.fourthCancel` · line 3841 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourthCancel {i J : ℕ} (hi : ↑i + 1 ≤ ↑J) :
  ↑(2 ^ 26 * (i + 1 + 1) ^ 2 * (2 ^ (i + 1)) ^ 4) * (1 / 2 ^ i) ^ 4 ≤ 2 ^ 30 * (↑J + 1) ^ 2
```

- `QuarticShift.Waves.fourConst` · line 3852 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourConst (x : ℝ) (hx : 0 ≤ x) :
  1 + 250 * (x + 1) * (2 ^ 30 * (250 * (x + 1) + 1) ^ 2) ≤ 2 ^ 56 * (x + 1) ^ 3
```

- `QuarticShift.Waves.massConst` · line 3856 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massConst {x t : ℝ} (y z : ℝ) (h1 : 0 ≤ x) (h : x ≤ t) :
  x ^ 2 * y ^ 2 * z ^ 2 ≤ t ^ 2 * (y ^ 4 + z ^ 4)
```

- `QuarticShift.Waves.fourthSmall` · line 3863 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourthSmall {M W c : ℕ} (hM : 0 < M) (hW : W = 8 * M ^ 2) (hc : 1 ≤ c) (hc' : c ≤ 2) (l j : ℕ)
  {s : Finset ℕ} (hs : s ⊆ Finset.range W) (hs' : s.card ≤ 2 ^ (1000 * (j + 1))) :
  ∑ b ∈ s, QuarticShift.Waves.Qamp c l M W b ^ 4 ≤ 2 ^ 56 * (↑j + 1) ^ 3
```

- `QuarticShift.Waves.polyScale` · line 3886 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.polyScale (j : ℕ) : (↑j + 1 + 1) ^ 3 ≤ 32 * 2 ^ j
```

- `QuarticShift.Waves.massNonneg` · line 3900 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massNonneg (H W b : ℕ) : 0 ≤ QuarticShift.Waves.mass H W b
```

- `QuarticShift.Waves.massBand` · line 3903 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massBand {H W j : ℕ} {s : Finset ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) (hs : s ⊆ Finset.range W)
  (hx : ∀ b ∈ s, QuarticShift.Waves.Xamp H W b ≤ 1 / 2 ^ j)
  (hl : ∀ b ∈ s, 1 / 2 ^ (j + 1) ≤ QuarticShift.Waves.Xamp H W b) :
  ∑ b ∈ s, QuarticShift.Waves.mass H W b ≤ 2 ^ 62 / 2 ^ j
```

- `QuarticShift.Waves.massLe` · line 3927 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massLe {H W b : ℕ} (hH : 0 < H) : QuarticShift.Waves.mass H W b ≤ QuarticShift.Waves.Xamp H W b ^ 2
```

- `QuarticShift.Waves.massTail` · line 3935 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massTail {H W : ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) (j : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range W)
  (hx : ∀ b ∈ s, QuarticShift.Waves.Xamp H W b ≤ 1 / 2 ^ j) : ∑ b ∈ s, QuarticShift.Waves.mass H W b ≤ 2 ^ 63 / 2 ^ j
```

- `QuarticShift.Waves.massTotal` · line 3968 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massTotal {H W : ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) :
  ∑ b ∈ Finset.range W, QuarticShift.Waves.mass H W b ≤ 2 ^ 63
```

- `QuarticShift.Waves.phaseSmall` · line 3979 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseSmall {t H W b j : ℕ} (hH : QuarticShift.Waves.rad j < H)
  (ht : QuarticShift.Waves.ShiftOK H j t) (hb : 1 / 2 ^ j ≤ QuarticShift.Waves.Xamp H W b) :
  ‖QuarticShift.Waves.phase (↑t * QuarticShift.Waves.freq W b) - 1‖ ≤ 1 / 2 ^ j
```

- `QuarticShift.Waves.shiftBound` · line 4002 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.shiftBound {H W j t : ℕ} (hH : QuarticShift.Waves.rad j < H) (hW : W = 8 * H ^ 4)
  (ht : QuarticShift.Waves.ShiftOK H j t) : ∑ b ∈ Finset.range W, QuarticShift.Waves.shiftCost H W t b ≤ 2 ^ 66 / 2 ^ j
```

- `QuarticShift.Waves.phaseScale` · line 4032 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseScale (x : ℝ) (n : ℕ) : QuarticShift.Waves.phase (↑n * x) = QuarticShift.Waves.phase x ^ n
```

- `QuarticShift.Waves.nontrivial` · line 4039 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.nontrivial {x : ℝ} (hx : -1 < x) (hx' : x < 1) (hx0 : x ≠ 0) : QuarticShift.Waves.phase x ≠ 1
```

- `QuarticShift.Waves.gridChar` · line 4050 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.gridChar {W i j : ℕ} (hi : i < W) (hj : j < W) :
  ∑ b ∈ Finset.range W, QuarticShift.Waves.phase ((↑i - ↑j) * QuarticShift.Waves.freq W b) = if i = j then ↑W else 0
```

- `QuarticShift.Waves.specParseval` · line 4077 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.specParseval {s : Finset ℕ} {W : ℕ} (hs : s ⊆ Finset.range W) :
  ∑ b ∈ Finset.range W, ‖QuarticShift.Waves.spec s W b‖ ^ 2 = ↑W * ↑s.card
```

- `QuarticShift.Waves.seriesFactor` · line 4102 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.seriesFactor (H W b : ℕ) :
  QuarticShift.Waves.series H W b =
    QuarticShift.Waves.wave (fun i => QuarticShift.Waves.freq W b * ↑i ^ 4) H *
        QuarticShift.Waves.wave
          (fun i => 1 * QuarticShift.Waves.freq W b * ↑i ^ 2 + 0 * QuarticShift.Waves.freq W b * ↑i) (H ^ 2) *
      QuarticShift.Waves.wave (fun i => 2 * QuarticShift.Waves.freq W b * ↑i ^ 2 + 1 * QuarticShift.Waves.freq W b * ↑i)
        (H ^ 2)
```

- `QuarticShift.Waves.seriesNorm` · line 4120 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.seriesNorm {H : ℕ} (hH : 0 < H) (W b : ℕ) :
  ‖QuarticShift.Waves.series H W b‖ ^ 2 = ↑H ^ 10 * QuarticShift.Waves.mass H W b
```

- `QuarticShift.Waves.valueBound` · line 4127 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.valueBound {H : ℕ} {p : ℕ × ℕ × ℕ} (h : p ∈ QuarticShift.Waves.triples H) :
  QuarticShift.Waves.value p < 5 * H ^ 4
```

- `QuarticShift.Waves.visitsEq` · line 4142 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsEq {s : Finset ℕ} {H W t : ℕ} (hW : W = 8 * H ^ 4) (ht : t ≤ H ^ 4) (hs : s ⊆ Finset.range W) :
  ↑(QuarticShift.Waves.visits H t s) * ↑W =
    ∑ b ∈ Finset.range W,
      QuarticShift.Waves.phase (↑t * QuarticShift.Waves.freq W b) * QuarticShift.Waves.series H W b *
        (starRingEnd ℂ) (QuarticShift.Waves.spec s W b)
```

- `QuarticShift.Waves.visitsDiff` · line 4171 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsDiff {s : Finset ℕ} {H W t : ℕ} (hW : W = 8 * H ^ 4) (ht : t ≤ H ^ 4)
  (hs : s ⊆ Finset.range W) :
  (↑(QuarticShift.Waves.visits H t s) - ↑(QuarticShift.Waves.visits H 0 s)) * ↑W =
    ∑ b ∈ Finset.range W,
      (QuarticShift.Waves.phase (↑t * QuarticShift.Waves.freq W b) - 1) * QuarticShift.Waves.series H W b *
        (starRingEnd ℂ) (QuarticShift.Waves.spec s W b)
```

- `QuarticShift.Waves.shiftSize` · line 4180 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.shiftSize {H j t : ℕ} (ht : QuarticShift.Waves.ShiftOK H j t) : t ≤ H ^ 4
```

- `QuarticShift.Waves.visitsBound` · line 4183 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsBound {s : Finset ℕ} {H W j t : ℕ} (hH : QuarticShift.Waves.rad j < H) (hW : W = 8 * H ^ 4)
  (ht : QuarticShift.Waves.ShiftOK H j t) (hs : s ⊆ Finset.range W) :
  (↑(QuarticShift.Waves.visits H t s) - ↑(QuarticShift.Waves.visits H 0 s)) ^ 2 ≤ ↑H ^ 10 * (2 ^ 66 / 2 ^ j)
```

- `QuarticShift.Counts.coordBound` · line 4228 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.coordBound {a : ℤ} {m : ℕ} (h : a ^ 2 ≤ ↑m) : a ∈ Finset.Icc (-↑m) ↑m
```

- `QuarticShift.Counts.memPts` · line 4241 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPts {d m : ℕ} (hd : 0 < d) {z : QuarticShift.Counts.Pt} :
  z ∈ QuarticShift.Counts.pts d m ↔ z.1 ^ 2 + ↑d * z.2 ^ 2 = ↑m
```

- `QuarticShift.Counts.rotNorm` · line 4253 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotNorm {d p : ℕ} {u v : ℤ} (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (z : QuarticShift.Counts.Pt) :
  (QuarticShift.Counts.rot d u v z).1 ^ 2 + ↑d * (QuarticShift.Counts.rot d u v z).2 ^ 2 = ↑p * (z.1 ^ 2 + ↑d * z.2 ^ 2)
```

- `QuarticShift.Counts.rotRot` · line 4257 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotRot {d p : ℕ} {u v : ℤ} (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (z : QuarticShift.Counts.Pt) :
  QuarticShift.Counts.rot d u (-v) (QuarticShift.Counts.rot d u v z) = QuarticShift.Counts.dil p z
```

- `QuarticShift.Counts.dilInj` · line 4261 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.dilInj {p : ℕ} (hp : 0 < p) : Function.Injective (QuarticShift.Counts.dil p)
```

- `QuarticShift.Counts.rotInj` · line 4267 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotInj {d p : ℕ} {u v : ℤ} (hp : 0 < p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p) :
  Function.Injective (QuarticShift.Counts.rot d u v)
```

- `QuarticShift.Counts.unscale` · line 4273 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.unscale {d p m : ℕ} {z : QuarticShift.Counts.Pt} (hd : 0 < d) (hp : 0 < p)
  (hz : z ∈ QuarticShift.Counts.pts d (p * m)) (h : ↑p ∣ z.1 ∧ ↑p ∣ z.2) :
  ∃ k, m = p * k ∧ z ∈ Finset.image (QuarticShift.Counts.dil p) (QuarticShift.Counts.pts d k)
```

- `QuarticShift.Counts.memRot` · line 4287 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memRot {d p m : ℕ} {u v : ℤ} (hd : 0 < d) (hp : 0 < p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p)
  {z : QuarticShift.Counts.Pt} :
  z ∈ Finset.image (QuarticShift.Counts.rot d u v) (QuarticShift.Counts.pts d m) ↔
    z ∈ QuarticShift.Counts.pts d (p * m) ∧
      ↑p ∣ (QuarticShift.Counts.rot d u (-v) z).1 ∧ ↑p ∣ (QuarticShift.Counts.rot d u (-v) z).2
```

- `QuarticShift.Counts.splitData` · line 4309 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.splitData {d p : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hr : IsSquare (-↑d)) : ∃ u v, u ^ 2 + ↑d * v ^ 2 = ↑p ∧ ↑u ≠ 0
```

- `QuarticShift.Counts.redEq` · line 4326 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.redEq {d p m : ℕ} {z : QuarticShift.Counts.Pt} (hd : 0 < d)
  (hz : z ∈ QuarticShift.Counts.pts d (p * m)) : ↑z.1 ^ 2 + ↑d * ↑z.2 ^ 2 = 0
```

- `QuarticShift.Counts.preimage` · line 4332 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.preimage {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (hu : ↑u ≠ 0)
  (z : QuarticShift.Counts.Pt) (he : ↑u * ↑z.1 + ↑d * ↑v * ↑z.2 = 0) :
  QuarticShift.Counts.divBoth p (QuarticShift.Counts.rot d u (-v) z)
```

- `QuarticShift.Counts.unionRot` · line 4346 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.unionRot {d p : ℕ} {u v : ℤ} (hd : 0 < d) (hp : Nat.Prime p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p)
  (hu : ↑u ≠ 0) (m : ℕ) :
  Finset.image (QuarticShift.Counts.rot d u v) (QuarticShift.Counts.pts d m) ∪
      Finset.image (QuarticShift.Counts.rot d u (-v)) (QuarticShift.Counts.pts d m) =
    QuarticShift.Counts.pts d (p * m)
```

- `QuarticShift.Counts.rotBoth` · line 4366 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotBoth {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (ho : p ≠ 2) (hu : ↑u ≠ 0)
  (z : QuarticShift.Counts.Pt) :
  QuarticShift.Counts.divBoth p (QuarticShift.Counts.rot d u (-v) z) ∧
      QuarticShift.Counts.divBoth p (QuarticShift.Counts.rot d u (- -v) z) ↔
    QuarticShift.Counts.divBoth p z
```

- `QuarticShift.Counts.commonEmpty` · line 4388 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.commonEmpty {d p m : ℕ} (hd : 0 < d) (hp : 0 < p) (h : ¬p ∣ m) :
  (QuarticShift.Counts.common d p m).card = 0
```

- `QuarticShift.Counts.commonCard` · line 4397 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.commonCard {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (m : ℕ) :
  (QuarticShift.Counts.common d p (p * m)).card = QuarticShift.Counts.C d m
```

- `QuarticShift.Counts.splitRec` · line 4414 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.splitRec {d p : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hr : IsSquare (-↑d)) (m : ℕ) :
  QuarticShift.Counts.C d (p * m) + (QuarticShift.Counts.common d p m).card = 2 * QuarticShift.Counts.C d m
```

- `QuarticShift.Counts.inertRec` · line 4431 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.inertRec {d p : ℕ} (hd : 0 < d) (hp : Nat.Prime p) (hr : ¬IsSquare (-↑d)) (m : ℕ) :
  QuarticShift.Counts.C d (p * m) = (QuarticShift.Counts.common d p m).card
```

- `QuarticShift.Counts.primePart` · line 4455 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primePart {d p b : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hb : ¬p ∣ b) (e : ℕ) :
  QuarticShift.Counts.C d (p ^ e * b) = QuarticShift.Counts.factor d p e * QuarticShift.Counts.C d b
```

- `QuarticShift.Counts.removeFactor` · line 4480 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.removeFactor {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hdiv : p ∣ m) (d : ℕ) :
  QuarticShift.Counts.mult d m =
    QuarticShift.Counts.factor d p (m.factorization p) * QuarticShift.Counts.mult d (m / p ^ m.factorization p)
```

- `QuarticShift.Counts.countOne` · line 4501 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countOne {d : ℕ} (hd : d = 2 ∨ d = 3) : QuarticShift.Counts.C d 1 = 2
```

- `QuarticShift.Counts.countFormula` · line 4504 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countFormula {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (hc : m.Coprime d) :
  QuarticShift.Counts.C d m = 2 * QuarticShift.Counts.mult d m
```

- `QuarticShift.Counts.signedNorm` · line 4535 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.signedNorm {r : ℕ} {z : QuarticShift.Counts.Pt} (h : z ∈ QuarticShift.Counts.pts 2 (8 * r + 1)) :
  8 * r + 1 = z.1.natAbs ^ 2 + 2 * z.2.natAbs ^ 2
```

- `QuarticShift.Counts.characteristic` · line 4542 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.characteristic {r : ℕ} {z : QuarticShift.Counts.Pt}
  (h : z ∈ QuarticShift.Counts.pts 2 (8 * r + 1)) :
  z.1.natAbs = 2 * QuarticShift.Counts.index z + 1 ∧
    ∃ k, z.2.natAbs = 2 * k ∧ QuarticShift.Counts.index z * (QuarticShift.Counts.index z + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.signedPoint` · line 4554 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.signedPoint {r y k : ℕ} (h : y * (y + 1) / 2 + k ^ 2 = r) :
  (↑(2 * y + 1), ↑(2 * k)) ∈ QuarticShift.Counts.pts 2 (8 * r + 1)
```

- `QuarticShift.Counts.memBase` · line 4562 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memBase {r y : ℕ} : y ∈ QuarticShift.Counts.base r ↔ ∃ k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.memSquareY` · line 4572 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memSquareY {r y : ℕ} : y ∈ QuarticShift.Counts.squareY r ↔ 0 < y ∧ ∃ k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.memSigns` · line 4578 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memSigns {z : ℤ} {n : ℕ} : z ∈ QuarticShift.Counts.signs n ↔ z.natAbs = n
```

- `QuarticShift.Counts.cardSigns` · line 4582 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.cardSigns {n : ℕ} (h : 0 < n) : (QuarticShift.Counts.signs n).card = 2
```

- `QuarticShift.Counts.fiberEq` · line 4587 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.fiberEq {r y k : ℕ} (hk : y * (y + 1) / 2 + k ^ 2 = r) :
  QuarticShift.Counts.fiber r y = QuarticShift.Counts.signs (2 * y + 1) ×ˢ QuarticShift.Counts.signs (2 * k)
```

- `QuarticShift.Counts.boundarySize` · line 4608 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.boundarySize (r : ℕ) : (QuarticShift.Counts.boundary r).card = QuarticShift.Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.fiberSize` · line 4630 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.fiberSize {r y : ℕ} (hy : y ∈ QuarticShift.Counts.base r) :
  ((QuarticShift.Counts.fiber r y).card + if (2 * y + 1) ^ 2 = 8 * r + 1 then 2 else 0) = 4
```

- `QuarticShift.Counts.countBase` · line 4642 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countBase (r : ℕ) :
  2 * (QuarticShift.Counts.base r).card = QuarticShift.Counts.mult 2 (8 * r + 1) + QuarticShift.Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.squareCount` · line 4653 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareCount (r : ℕ) :
  2 * (QuarticShift.Counts.squareY r).card + 2 * QuarticShift.Counts.sqTag r =
    QuarticShift.Counts.mult 2 (8 * r + 1) + QuarticShift.Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.modThree` · line 4668 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.modThree {r : ℕ} {z : QuarticShift.Counts.Pt} (hz : z ∈ QuarticShift.Counts.pts 3 (6 * r + 1)) :
  z.1 % 3 ≠ 0
```

- `QuarticShift.Counts.orientedCount` · line 4678 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientedCount (r : ℕ) :
  (QuarticShift.Counts.oriented r).card = QuarticShift.Counts.mult 3 (6 * r + 1)
```

- `QuarticShift.Counts.orientedEquiv` · line 4714 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientedEquiv {r : ℕ} {z : QuarticShift.Counts.Pt} :
  z ∈ QuarticShift.Counts.pentPts r ↔ QuarticShift.PentOK r (QuarticShift.Counts.u z) (QuarticShift.Counts.v z)
```

- `QuarticShift.Counts.pentSound` · line 4728 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentSound {r : ℕ} {z : QuarticShift.Counts.Pt} (hz : z ∈ QuarticShift.Counts.pentPts r) :
  0 < QuarticShift.Counts.pIndex z ∧
    ∃ k, QuarticShift.Counts.pIndex z * (QuarticShift.Counts.pIndex z + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.Counts.recover` · line 4735 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.recover {r y k : ℕ} (hy : 0 < y) (h : y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r) :
  ∃ z ∈ QuarticShift.Counts.pentPts r, QuarticShift.Counts.pIndex z = y
```

- `QuarticShift.Counts.memPentY` · line 4757 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPentY {r y : ℕ} :
  y ∈ QuarticShift.Counts.pentY r ↔ 0 < y ∧ ∃ k, y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.Counts.pentInjective` · line 4766 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentInjective (r : ℕ) : Set.InjOn QuarticShift.Counts.pIndex ↑(QuarticShift.Counts.pentPts r)
```

- `QuarticShift.Counts.pentCount` · line 4784 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentCount (r : ℕ) :
  (QuarticShift.Counts.pentY r).card + (QuarticShift.Counts.missed r).card = QuarticShift.Counts.mult 3 (6 * r + 1)
```

- `QuarticShift.Counts.indexCount` · line 4794 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.indexCount (r : ℕ) :
  2 * (QuarticShift.Counts.indices r).card + QuarticShift.Counts.correction r = QuarticShift.Counts.gross r
```

- `QuarticShift.Counts.memIndices` · line 4802 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memIndices {x y r : ℕ} : y ∈ QuarticShift.Counts.indices r ↔ P (x ^ 4 + r) x y
```

- `QuarticShift.Counts.memPairs` · line 4815 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPairs {n x y : ℕ} : (x, y) ∈ QuarticShift.Counts.pairs n ↔ P n x y
```

- `QuarticShift.Counts.countSum` · line 4829 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countSum (n : ℕ) :
  a n = ∑ x ∈ QuarticShift.Counts.shifts n, (QuarticShift.Counts.indices (n - x ^ 4)).card
```

- `QuarticShift.Counts.exactCount` · line 4843 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.exactCount (n : ℕ) :
  2 * a n + ∑ x ∈ QuarticShift.Counts.shifts n, QuarticShift.Counts.correction (n - x ^ 4) =
    ∑ x ∈ QuarticShift.Counts.shifts n, QuarticShift.Counts.gross (n - x ^ 4)
```

- `QuarticShift.Counts.oneIndex` · line 4848 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.oneIndex {n x r : ℕ} (he : n = x ^ 4 + r) : (QuarticShift.Counts.indices r).card ≤ a n
```

- `QuarticShift.Counts.sqLimit` · line 4856 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sqLimit {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) :
  QuarticShift.Counts.mult 2 (8 * r + 1) + QuarticShift.Counts.sqTag (8 * r + 1) ≤ 2 + 2 * QuarticShift.Counts.sqTag r
```

- `QuarticShift.Counts.oneIfInert` · line 4864 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.oneIfInert {d m p : ℕ} (h : 0 < QuarticShift.Counts.mult d m) (hp : p ∈ m.primeFactors)
  (hi : ¬QuarticShift.Counts.split d p) : Even (m.factorization p)
```

- `QuarticShift.Counts.factorDv` · line 4873 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.factorDv {m d p : ℕ} (hp : p ∈ m.primeFactors) (hs : QuarticShift.Counts.split d p) :
  m.factorization p + 1 ∣ QuarticShift.Counts.mult d m
```

- `QuarticShift.Counts.atMostOneSplit` · line 4879 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.atMostOneSplit {m d : ℕ} (h : 0 < QuarticShift.Counts.mult d m)
  (hl : QuarticShift.Counts.mult d m ≤ 2) {p : ℕ} (hp : p ∈ m.primeFactors) (hs : QuarticShift.Counts.split d p) :
  m.factorization p = 1 ∧ ∀ q ∈ m.primeFactors, QuarticShift.Counts.split d q → q = p
```

- `QuarticShift.Counts.allInert` · line 4906 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.allInert {m d : ℕ} (h : 0 < QuarticShift.Counts.mult d m)
  (hi : ∀ p ∈ m.primeFactors, ¬QuarticShift.Counts.split d p) (hm : 0 < m) : QuarticShift.Counts.inertSquare d m
```

- `QuarticShift.Counts.smallMult` · line 4923 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.smallMult {d m : ℕ} (hm : 0 < m) (h : 0 < QuarticShift.Counts.mult d m)
  (hl : QuarticShift.Counts.mult d m ≤ 2) :
  QuarticShift.Counts.inertSquare d m ∨
    ∃ p t, Nat.Prime p ∧ QuarticShift.Counts.split d p ∧ m = p * t ∧ QuarticShift.Counts.inertSquare d t
```

- `QuarticShift.Counts.multPos` · line 4947 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.multPos {d m : ℕ} (h : QuarticShift.LocalNorm d m) (hm : 0 < m) : 0 < QuarticShift.Counts.mult d m
```

- `QuarticShift.Counts.onlyShift` · line 4957 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.onlyShift {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) (hr : ¬IsSquare r)
  (hc : QuarticShift.LocalNorm 2 (8 * r + 1)) :
  QuarticShift.Counts.inertSquare 2 (8 * r + 1) ∨
    ∃ p t, Nat.Prime p ∧ QuarticShift.Counts.split 2 p ∧ 8 * r + 1 = p * t ∧ QuarticShift.Counts.inertSquare 2 t
```

- `QuarticShift.Counts.primitiveSquare` · line 4964 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primitiveSquare {r : ℕ} (hs : IsSquare r) (p : ℕ) :
  p ∈ (8 * r + 1).primeFactors → QuarticShift.Counts.split 2 p
```

- `QuarticShift.Counts.noInert` · line 4979 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.noInert {d m : ℕ} (hm : 0 < m) (h : QuarticShift.Counts.inertSquare d m)
  (hs : ∀ p ∈ m.primeFactors, QuarticShift.Counts.split d p) : m = 1
```

- `QuarticShift.Counts.squareMiss` · line 4988 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareMiss {r : ℕ} (hr : IsSquare r) (h : (QuarticShift.Counts.squareY r).card = 0) :
  8 * r + 1 = 1 ∨ Nat.Prime (8 * r + 1)
```

- `QuarticShift.Counts.flipInj` · line 5008 · unverified · axioms `propext`

```lean
QuarticShift.Counts.flipInj : Function.Injective QuarticShift.Counts.flip
```

- `QuarticShift.Counts.flipMem` · line 5012 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.flipMem {s : ℕ} {z : QuarticShift.Counts.Pt} (hz : z ∈ QuarticShift.Counts.oriented s) :
  QuarticShift.Counts.flip z ∈ QuarticShift.Counts.oriented s
```

- `QuarticShift.Counts.admitIf` · line 5019 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.admitIf {r : ℕ} (hn : ¬IsSquare (24 * r + 1)) {z : QuarticShift.Counts.Pt}
  (hz : z ∈ QuarticShift.Counts.oriented r) (hu : 0 ≤ QuarticShift.Counts.u z) : z ∈ QuarticShift.Counts.pentPts r
```

- `QuarticShift.Counts.orientRot` · line 5043 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientRot {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) {z : QuarticShift.Counts.Pt} (hz : z ∈ QuarticShift.Counts.oriented s) :
  QuarticShift.Counts.rot 3 c d z ∈ QuarticShift.Counts.oriented r
```

- `QuarticShift.Counts.rotNonneg` · line 5054 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotNonneg {c d : ℤ} (z : QuarticShift.Counts.Pt) (h : 0 ≤ (-c + 3 * d) * z.1) :
  0 ≤ QuarticShift.Counts.u (QuarticShift.Counts.rot 3 c d z) ∨
    0 ≤ QuarticShift.Counts.u (QuarticShift.Counts.rot 3 c d (QuarticShift.Counts.flip z))
```

- `QuarticShift.Counts.coverFour` · line 5064 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.coverFour {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) (hd : |c| < 3 * d) (hn : ¬IsSquare (24 * r + 1)) :
  QuarticShift.Counts.mult 3 (6 * s + 1) ≤
    2 * ((QuarticShift.Counts.passed r s c d).card + (QuarticShift.Counts.passed r s c (-d)).card)
```

- `QuarticShift.Counts.passedSub` · line 5092 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.passedSub (r s : ℕ) (c d : ℤ) :
  Finset.image (QuarticShift.Counts.rot 3 c d) (QuarticShift.Counts.passed r s c d) ⊆ QuarticShift.Counts.pentPts r
```

- `QuarticShift.Counts.passedBound` · line 5098 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.passedBound {f : ℕ} {c d : ℤ} (hf : 0 < f) (h : c ^ 2 + 3 * d ^ 2 = ↑f) (r s : ℕ) :
  (QuarticShift.Counts.passed r s c d).card ≤ (QuarticShift.Counts.pentY r).card
```

- `QuarticShift.Counts.sectorCount` · line 5105 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sectorCount {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) (hf : QuarticShift.Sector f)
  (hn : ¬IsSquare (24 * r + 1)) : QuarticShift.Counts.mult 3 (6 * s + 1) ≤ 4 * (QuarticShift.Counts.pentY r).card
```

- `QuarticShift.Counts.sectorUnit` · line 5114 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sectorUnit {p : ℕ} (hp : Nat.Prime p) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑p) (hc : c % 3 = 1) :
  ↑c ≠ 0
```

- `QuarticShift.Counts.primeSectorCount` · line 5122 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primeSectorCount {r s p : ℕ} (he : 6 * r + 1 = p * (6 * s + 1)) (hp : Nat.Prime p)
  (hf : QuarticShift.Sector p) (hnd : ¬p ∣ 6 * s + 1) (hn : ¬IsSquare (24 * r + 1)) :
  QuarticShift.Counts.mult 3 (6 * s + 1) ≤ 2 * (QuarticShift.Counts.pentY r).card
```

- `QuarticShift.Counts.pentLimit` · line 5149 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentLimit {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) : (QuarticShift.Counts.pentY r).card ≤ 1
```

- `QuarticShift.Counts.primeSectorSingle` · line 5152 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primeSectorSingle {n x r p s : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1)
  (hf : 6 * r + 1 = p * (6 * s + 1)) (hp : Nat.Prime p) (hsec : QuarticShift.Sector p) (hnd : ¬p ∣ 6 * s + 1)
  (hns : ¬IsSquare (24 * r + 1)) (hl : QuarticShift.LocalNorm 3 (6 * s + 1)) :
  QuarticShift.Counts.inertSquare 3 (6 * s + 1) ∨
    ∃ q t, Nat.Prime q ∧ QuarticShift.Counts.split 3 q ∧ 6 * s + 1 = q * t ∧ QuarticShift.Counts.inertSquare 3 t
```

- `QuarticShift.Boundary.slopeEq` · line 5173 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.slopeEq {x y a b A c : ℝ} (hx : a ^ 2 + c * x ^ 4 = A) (hy : b ^ 2 + c * y ^ 4 = A)
  (hxy : x < y) :
  (y - x) * QuarticShift.Boundary.slope x y a b = a - b ∧
    (a + b) * QuarticShift.Boundary.slope x y a b = c * QuarticShift.Boundary.h3 x y
```

- `QuarticShift.Boundary.bendEq` · line 5183 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.bendEq {x y z a b e c u v : ℝ} (hx : (y - x) * u = a - b) (hy : (z - y) * v = b - e)
  (hu : (a + b) * u = c * QuarticShift.Boundary.h3 x y) (hv : (b + e) * v = c * QuarticShift.Boundary.h3 y z)
  (hxz : x < z) :
  (z - x) * QuarticShift.Boundary.bend x z u v = v - u ∧
    (a + e) * QuarticShift.Boundary.bend x z u v = c * QuarticShift.Boundary.h2 x y z + u * v
```

- `QuarticShift.Boundary.thirdEq` · line 5194 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdEq {x y z w a b e f c u v q i j : ℝ} (hx : (y - x) * u = a - b) (hz : (w - z) * q = e - f)
  (hi : (z - x) * i = v - u) (hj : (w - y) * j = q - v) (hi' : (a + e) * i = c * QuarticShift.Boundary.h2 x y z + u * v)
  (hj' : (b + f) * j = c * QuarticShift.Boundary.h2 y z w + v * q) :
  (a + f) * (j - i) = (w - x) * (c * (x + y + z + w) + u * j + i * q)
```

- `QuarticShift.Boundary.slopeBound` · line 5202 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.slopeBound {x y a b u t c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ t ^ 32) (ht : 1 ≤ t)
  (ha : t ^ 62 ≤ a) (hb : t ^ 62 ≤ b) (hc : 0 < c) (hc' : c ≤ 24)
  (hu : (a + b) * u = c * QuarticShift.Boundary.h3 x y) : 0 < u ∧ u ≤ 96 * t ^ 34
```

- `QuarticShift.Boundary.bendBound` · line 5222 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.bendBound {x y z a e u v i t c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ t ^ 32)
  (ht : 1 ≤ t) (ha : t ^ 62 ≤ a) (he : t ^ 62 ≤ e) (hc : 0 < c) (hc' : c ≤ 24) (hu : 0 < u ∧ u ≤ 96 * t ^ 34)
  (hv : 0 < v ∧ v ≤ 96 * t ^ 34) (hi : (a + e) * i = c * QuarticShift.Boundary.h2 x y z + u * v) :
  0 < i ∧ i ≤ 9360 * t ^ 6
```

- `QuarticShift.Boundary.thirdInt` · line 5255 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdInt {x y z w a b e f : ℕ} {u v q i j : ℝ} (hx : (↑y - ↑x) * u = ↑a - ↑b)
  (hy : (↑z - ↑y) * v = ↑b - ↑e) (hz : (↑w - ↑z) * q = ↑e - ↑f) (hi : (↑z - ↑x) * i = v - u)
  (hj : (↑w - ↑y) * j = q - v) : ∃ k, QuarticShift.Boundary.det ↑x ↑y ↑z ↑w * (j - i) = ↑k
```

- `QuarticShift.Boundary.thirdImpossible` · line 5271 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdImpossible {x y z w a f c i j u q t : ℝ} (hx : 0 ≤ x) (h1 : x < y) (h2 : y < z) (h3 : z < w)
  (hw : w ≤ t ^ 32) (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (hgap : w - x < t) (ha : t ^ 62 ≤ a) (hf : t ^ 62 ≤ f)
  (hi : 0 < i ∧ i ≤ 9360 * t ^ 6) (hj : 0 < j ∧ j ≤ 9360 * t ^ 6) (hu : 0 < u ∧ u ≤ 96 * t ^ 34)
  (hq : 0 < q ∧ q ≤ 96 * t ^ 34) (he : (a + f) * (j - i) = (w - x) * (c * (x + y + z + w) + u * j + i * q))
  (hInt : ∃ k, QuarticShift.Boundary.det x y z w * (j - i) = ↑k) : False
```

- `QuarticShift.Boundary.fourSmall` · line 5328 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.fourSmall {t c A x y z w a b e f : ℕ} (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w ≤ t ^ 32)
  (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (hgap : w < x + t) (ha : t ^ 62 ≤ a) (hb : t ^ 62 ≤ b) (he : t ^ 62 ≤ e)
  (hf : t ^ 62 ≤ f) (hx1 : a ^ 2 + c * x ^ 4 = A) (hy1 : b ^ 2 + c * y ^ 4 = A) (hz1 : e ^ 2 + c * z ^ 4 = A)
  (hw1 : f ^ 2 + c * w ^ 4 = A) : False
```

- `QuarticShift.Boundary.chunk` · line 5363 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.chunk {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ x / t = j ∧ t ^ 62 ≤ f x ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ 3
```

- `QuarticShift.Boundary.farEnd` · line 5380 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.farEnd {t c A : ℕ} (_ht : 4 ≤ t) (hc : 0 < c) (s : Finset ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, t ^ 31 ≤ x ∧ f x < t ^ 62 ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ t ^ 31
```

- `QuarticShift.Boundary.highCount` · line 5407 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.highCount {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ t ^ 62 ≤ f x ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ (t ^ 31 + 1) * 3
```

- `QuarticShift.Boundary.sparse` · line 5427 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.sparse {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ ∃ y, y ^ 2 + c * x ^ 4 = A) : s.card ≤ 6 * t ^ 31
```

- `QuarticShift.Counts.atEdge` · line 5462 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.atEdge {r : ℕ} {z : QuarticShift.Counts.Pt}
  (h : z ∈ QuarticShift.Counts.positivePts r \ QuarticShift.Counts.pentPts r) :
  QuarticShift.Counts.v z ^ 2 = 1 ∧ QuarticShift.Counts.u z ^ 2 = 24 * ↑r + 1 ∧ 0 ≤ QuarticShift.Counts.u z
```

- `QuarticShift.Counts.edgeCard` · line 5485 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.edgeCard (r : ℕ) :
  (QuarticShift.Counts.positivePts r \ QuarticShift.Counts.pentPts r).card ≤ QuarticShift.Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.positiveBound` · line 5508 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.positiveBound (r : ℕ) :
  (QuarticShift.Counts.positivePts r).card ≤ (QuarticShift.Counts.pentY r).card + QuarticShift.Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.rawCover` · line 5517 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawCover {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) (hd : |c| < 3 * d) :
  QuarticShift.Counts.mult 3 (6 * s + 1) ≤
    2 * ((QuarticShift.Counts.rawPassed r s c d).card + (QuarticShift.Counts.rawPassed r s c (-d)).card)
```

- `QuarticShift.Counts.rawPassedSub` · line 5545 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawPassedSub (r s : ℕ) (c d : ℤ) :
  Finset.image (QuarticShift.Counts.rot 3 c d) (QuarticShift.Counts.rawPassed r s c d) ⊆
    QuarticShift.Counts.positivePts r
```

- `QuarticShift.Counts.rawPassedBound` · line 5551 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawPassedBound {f : ℕ} {c d : ℤ} (hf : 0 < f) (h : c ^ 2 + 3 * d ^ 2 = ↑f) (r s : ℕ) :
  (QuarticShift.Counts.rawPassed r s c d).card ≤ (QuarticShift.Counts.positivePts r).card
```

- `QuarticShift.Counts.rawSector` · line 5558 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawSector {r p : ℕ} (hp : Nat.Prime p) (hf : QuarticShift.Sector p) (hd : p ∣ 6 * r + 1) :
  QuarticShift.Counts.mult 3 (6 * r + 1) ≤
    8 * ((QuarticShift.Counts.pentY r).card + QuarticShift.Counts.sqTag (24 * r + 1))
```

- `QuarticShift.Counts.singleWeight` · line 5590 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.singleWeight (r : ℕ) :
  QuarticShift.Counts.weight r ≤
    10 * (QuarticShift.Counts.indices r).card + 2 * QuarticShift.Counts.sqTag r +
      8 * QuarticShift.Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.squareLoss` · line 5602 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareLoss {t n c b : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128) (hc : 0 < c) (hc' : c ≤ 24) :
  ∑ x ∈ QuarticShift.Counts.shifts n, QuarticShift.Counts.sqTag (c * (n - x ^ 4) + b) ≤ 6 * t ^ 31
```

- `QuarticShift.Counts.totalBound` · line 5622 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.totalBound {t n : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128) :
  QuarticShift.Counts.total n ≤ 10 * a n + 60 * t ^ 31
```

- `QuarticShift.Counts.sufficient` · line 5631 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sufficient {t n : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128)
  (hl : 60 * t ^ 31 + 10 < QuarticShift.Counts.total n) : 1 < a n
```

- `QuarticShift.Counts.guaranteedLe` · line 5647 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.guaranteedLe (r : ℕ) : QuarticShift.Counts.guaranteed r ≤ (QuarticShift.Counts.indices r).card
```

- `QuarticShift.Counts.lowerLe` · line 5662 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.lowerLe (n : ℕ) : QuarticShift.Counts.lower n ≤ a n
```

- `QuarticShift.of_arithmetic` · line 5669 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.of_arithmetic (h : ∀ (n : ℕ), 1048576 ≤ n → 2 ≤ QuarticShift.Counts.lower n) (n : ℕ) :
  0 < n → (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (OMA.S_oeis_a262944.a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.Counts.squareGuaranteed` · line 5680 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareGuaranteed (r : ℕ) : (QuarticShift.Counts.squareY r).card ≤ QuarticShift.Counts.guaranteed r
```

- `QuarticShift.LocalMany.startAt` · line 5698 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.startAt {p n x : ℕ} (hp : Nat.Prime p) (hr : QuarticShift.Progressions.Regular p n x) :
  ∃ k v, QuarticShift.Progressions.R x k v ≡ n [MOD p]
```

- `QuarticShift.LocalMany.fixedX` · line 5722 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.fixedX (m n x : ℕ) (hm : 0 < m) (h : QuarticShift.LocalMany.Ready m n x) :
  ∃ k v, QuarticShift.Progressions.R x k v ≡ n [MOD m]
```

- `QuarticShift.LocalMany.unitOfAvoid` · line 5745 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.unitOfAvoid {m k : ℕ} (h : ∀ (p : ℕ), Nat.Prime p → p ∣ m → ¬p ∣ k) : IsUnit ↑k
```

- `QuarticShift.LocalMany.readyUnit` · line 5752 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.readyUnit {m n x k v : ℕ} (hr : QuarticShift.LocalMany.Ready m n x)
  (h : QuarticShift.Progressions.R x k v ≡ n [MOD m]) : IsUnit ((4 * ↑v + 1) ^ 2 + 8 * ↑k ^ 2)
```

- `QuarticShift.LocalMany.rotation` · line 5773 · unverified · axioms `propext`

```lean
QuarticShift.LocalMany.rotation.{u_1} {A : Type u_1} [CommRing A] {k v t : A} (ht : IsUnit (1 + 8 * t ^ 2)) :
  ∃ K V, QuarticShift.LocalMany.RatRotate k v t K V
```

- `QuarticShift.LocalMany.rotateEq` · line 5780 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotateEq.{u_1} {A : Type u_1} [CommRing A] {k v t K V : A} (ht : IsUnit (1 + 8 * t ^ 2))
  (h : QuarticShift.LocalMany.RatRotate k v t K V) : K ^ 2 + 2 * V ^ 2 + V = k ^ 2 + 2 * v ^ 2 + v
```

- `QuarticShift.LocalMany.rotateDot` · line 5789 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotateDot.{u_1} {A : Type u_1} [CommRing A] {k v t K V : A}
  (h : QuarticShift.LocalMany.RatRotate k v t K V) :
  (1 + 8 * t ^ 2) * QuarticShift.LocalMany.dot k v K V = 2 * ((4 * v + 1) ^ 2 + 8 * k ^ 2)
```

- `QuarticShift.LocalMany.rotateDet` · line 5794 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotateDet.{u_1} {A : Type u_1} [CommRing A] {k v t K V : A} (ht : IsUnit (1 + 8 * t ^ 2))
  (h : QuarticShift.LocalMany.RatRotate k v t K V) :
  (4 * v + 1) * K - k * (4 * V + 1) = t * QuarticShift.LocalMany.dot k v K V
```

- `QuarticShift.LocalMany.rotationInj` · line 5799 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotationInj.{u_1} {A : Type u_1} [CommRing A] {k v t s K V : A}
  (hN : IsUnit ((4 * v + 1) ^ 2 + 8 * k ^ 2)) (ht : IsUnit (1 + 8 * t ^ 2)) (hs : IsUnit (1 + 8 * s ^ 2))
  (h : QuarticShift.LocalMany.RatRotate k v t K V) (h' : QuarticShift.LocalMany.RatRotate k v s K V) : 2 * t = 2 * s
```

- `QuarticShift.LocalMany.countSolutions` · line 5810 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.countSolutions {m n : ℕ} (hm : 0 < m) (s r : Finset ℕ)
  (hx : ∀ x ∈ s, x < m ∧ QuarticShift.LocalMany.Ready m n x) (ht : ∀ t ∈ r, 2 * t < m ∧ IsUnit (1 + 8 * ↑t ^ 2)) :
  s.card * r.card ≤ (QuarticShift.LocalMany.solutions m n).card
```

- `QuarticShift.LocalMany.densityLower` · line 5851 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.densityLower {w : ℕ → ℝ} {P : Finset ℕ} (r : ℕ)
  (hs : QuarticShift.Sieve.Correct w (2 ^ 2 ^ r) P) : 1 ≤ 2 ^ (192 * r) * QuarticShift.Sieve.V w P
```

- `QuarticShift.LocalMany.rootCount` · line 5885 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rootCount (n : ℤ) (a c p : ℕ) (hp : Nat.Prime p) :
  (QuarticShift.LocalMany.roots n a c p).card ≤ c
```

- `QuarticShift.LocalMany.rootContains` · line 5891 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rootContains {n : ℤ} {a p i c : ℕ} (hp : Nat.Prime p) (hl : 11 ≤ p) (hc : 0 < c)
  (he : 8 * ↑(a + 105 * i) ^ c = ↑n) : ↑i ∈ QuarticShift.LocalMany.roots n a c p
```

- `QuarticShift.LocalMany.manyAvoid` · line 5911 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.manyAvoid {D U r c : ℕ} (hd : 2 ≤ D) (hD : D ≤ 2 ^ 2 ^ r) (hu : D ^ 800 ≤ U) (hc : 0 < c)
  (hc' : c ≤ 4) (n : ℤ) (a : ℕ) :
  ∃ s,
    U ≤ QuarticShift.LocalMany.loss r * s.card ∧
      ∀ x ∈ s, (∃ i < U, x = a + 105 * i) ∧ ∀ (p : ℕ), Nat.Prime p → 11 ≤ p → p ≤ D → 8 * ↑x ^ c ≠ ↑n
```

- `QuarticShift.LocalMany.baseRegular` · line 5951 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.baseRegular (n : ℕ) :
  ∃ a < 105, ∀ (i p : ℕ), Nat.Prime p → p < 11 → QuarticShift.Progressions.Regular p n (a + 105 * i)
```

- `QuarticShift.LocalMany.lengthBig` · line 5995 · unverified · axioms `propext`

```lean
QuarticShift.LocalMany.lengthBig {D : ℕ} (_hd : 0 < D) : D ^ 800 ≤ QuarticShift.LocalMany.length D
```

- `QuarticShift.LocalMany.modulusPos` · line 5998 · unverified · axioms `propext`

```lean
QuarticShift.LocalMany.modulusPos {D : ℕ} (hd : 0 < D) : 0 < QuarticShift.LocalMany.modulus D
```

- `QuarticShift.LocalMany.covers` · line 6001 · unverified · axioms `propext`

```lean
QuarticShift.LocalMany.covers {D q : ℕ} (hq : 0 < q) (h : q ≤ D) : q ∣ QuarticShift.LocalMany.modulus D
```

- `QuarticShift.LocalMany.boundedPrime` · line 6004 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.boundedPrime {p D : ℕ} (hp : Nat.Prime p) (hl : 11 ≤ p)
  (h : p ∣ QuarticShift.LocalMany.modulus D) (hD : 0 < D) : p ≤ D
```

- `QuarticShift.LocalMany.solLower` · line 6014 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.solLower {D r : ℕ} (hd : 2 ≤ D) (hD : D ≤ 2 ^ 2 ^ r) (n : ℕ) :
  QuarticShift.LocalMany.modulus D ^ 2 ≤
    (210 * QuarticShift.LocalMany.loss r) ^ 2 *
      (QuarticShift.LocalMany.solutions (QuarticShift.LocalMany.modulus D) n).card
```

- `QuarticShift.LocalMany.blockLt` · line 6066 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.blockLt {a m i X : ℕ} (ha : a < m) (hi : i < X) : a + m * i < m * X
```

- `QuarticShift.LocalMany.blockEq` · line 6071 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.blockEq {a b m i j : ℕ} (ha : a < m) (hb : b < m) (h : a + m * i = b + m * j) : a = b ∧ i = j
```

- `QuarticShift.LocalMany.scaled` · line 6077 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.scaled {H x k : ℕ} (hx : 4 * x ≤ H) (hk : 4 * k ≤ H ^ 2) : 256 * (x ^ 4 + k ^ 2) ≤ 17 * H ^ 4
```

- `QuarticShift.LocalMany.room` · line 6083 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.room {H n x k m L : ℕ} (hn : H ^ 4 ≤ 8 * n) (hn' : n < 2 * H ^ 4) (hx : 4 * x ≤ H)
  (hk : 4 * k ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) :
  ∃ v, m * L ≤ v ∧ v < H ^ 2 ∧ QuarticShift.Progressions.R x k v ≤ n ∧ n < QuarticShift.Progressions.R x k (v + 1)
```

- `QuarticShift.LocalMany.inWindow` · line 6109 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.inWindow {H n x k m L v w : ℕ} (h1 : v < H ^ 2) (h2 : QuarticShift.Progressions.R x k v ≤ n)
  (h3 : n < QuarticShift.Progressions.R x k (v + 1)) (hw : w ≤ v) (hw' : v + 1 ≤ w + m * L)
  (hc : QuarticShift.Progressions.R x k w ≡ n [MOD m]) :
  ∃ j < 8 * H ^ 2 * L, QuarticShift.Progressions.R x k w + j * m = n
```

- `QuarticShift.LocalMany.lastWindow` · line 6133 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.lastWindow {M v i : ℕ} (hM : M ≤ v) (hi : i < M) : ∃ w ≤ v, v + 1 ≤ w + M ∧ w % M = i
```

- `QuarticShift.LocalMany.getHit` · line 6145 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.getHit {H m L n X K : ℕ} (hn : H ^ 4 ≤ 8 * n) (hn' : n < 2 * H ^ 4) (hx : 4 * (m * X) ≤ H)
  (hk : 4 * (m * K) ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) (p : ℕ × ℕ × ℕ) (hp : p ∈ QuarticShift.LocalMany.solutions m n)
  (i j l : ℕ) (hi : i < X) (hj : j < K) (hl' : l < L) :
  ∃ w, (p.1 + m * i, p.2.1 + m * j, w) ∈ QuarticShift.LocalMany.hits H m L n ∧ w % (m * L) = p.2.2 + m * l
```

- `QuarticShift.LocalMany.hitsLower` · line 6167 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.hitsLower {H m L n X K : ℕ} (hn : H ^ 4 ≤ 8 * n) (hn' : n < 2 * H ^ 4) (hx : 4 * (m * X) ≤ H)
  (hk : 4 * (m * K) ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) :
  (QuarticShift.LocalMany.solutions m n).card * (X * (K * L)) ≤ (QuarticShift.LocalMany.hits H m L n).card
```

- `QuarticShift.LocalMany.compareHits` · line 6188 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.compareHits (H m L : ℕ) (E : Finset ℕ) :
  ∑ n ∈ E, (QuarticShift.LocalMany.hits H m L n).card ≤
    ∑ j ∈ Finset.range (8 * H ^ 2 * L), QuarticShift.Waves.visits H (j * m) E
```

- `QuarticShift.LocalMany.zeroValues` · line 6203 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.zeroValues {H : ℕ} (E : Finset ℕ) :
  QuarticShift.Waves.visits H 0 E ≤ H ^ 3 + ∑ n ∈ E, QuarticShift.Counts.lower n
```

- `QuarticShift.LocalMany.visitsUpper` · line 6254 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.visitsUpper {u H t : ℕ} {E : Finset ℕ} (hH : QuarticShift.Waves.rad (2 * u) < H) (hu : 2 ^ u ≤ H)
  (ht : QuarticShift.Waves.ShiftOK H (2 * u) t) (hs : E ⊆ Finset.range (8 * H ^ 4))
  (he : ∀ n ∈ E, 2 ^ u * QuarticShift.Counts.lower n ≤ H) : 2 ^ u * QuarticShift.Waves.visits H t E ≤ 2 ^ 34 * H ^ 5
```

- `QuarticShift.LocalMany.hitWeight` · line 6278 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.hitWeight {m H X K L C n : ℕ} (hx : 4 * (m * X) ≤ H) (hk : 4 * (m * K) ≤ H ^ 2)
  (hl : 64 * (m * L) ≤ H ^ 2) (hx' : H ≤ 8 * (m * X)) (hk' : H ^ 2 ≤ 8 * (m * K)) (hn : H ^ 4 ≤ 8 * n)
  (hn' : n < 2 * H ^ 4) (h : m ^ 2 ≤ C ^ 2 * (QuarticShift.LocalMany.solutions m n).card) :
  H ^ 3 * L ≤ 64 * C ^ 2 * (QuarticShift.LocalMany.hits H m L n).card
```

- `QuarticShift.LocalMany.exceptionalBound` · line 6291 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.exceptionalBound {H u m L X K C : ℕ} {E : Finset ℕ} (hH : QuarticShift.Waves.rad (2 * u) < H)
  (hu : 2 ^ u ≤ H) (hC : ∀ (n : ℕ), m ^ 2 ≤ C ^ 2 * (QuarticShift.LocalMany.solutions m n).card) (hx : 4 * (m * X) ≤ H)
  (hk : 4 * (m * K) ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) (hx' : H ≤ 8 * (m * X)) (hk' : H ^ 2 ≤ 8 * (m * K))
  (hL : 0 < L) (ht : ∀ j < 8 * H ^ 2 * L, QuarticShift.Waves.ShiftOK H (2 * u) (j * m))
  (hE : ∀ n ∈ E, H ^ 4 ≤ 8 * n ∧ n < 2 * H ^ 4 ∧ 2 ^ u * QuarticShift.Counts.lower n ≤ H) :
  2 ^ u * E.card ≤ 2 ^ 43 * C ^ 2 * H ^ 4
```

- `QuarticShift.LocalMany.blocks` · line 6319 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.blocks {m H : ℕ} (hm : 0 < m) (h : 4 * m ≤ H) : ∃ X, 4 * (m * X) ≤ H ∧ H ≤ 8 * (m * X)
```

- `QuarticShift.LocalMany.windowSize` · line 6327 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.windowSize {H m j : ℕ} (hm : 0 < m) (h : 64 * m * QuarticShift.Waves.rad j * 2 ^ j ≤ H ^ 2)
  (hd : ∀ (q : ℕ), 0 < q → q ≤ QuarticShift.Waves.rad j → q ∣ m) :
  ∃ L, 0 < L ∧ 64 * (m * L) ≤ H ^ 2 ∧ ∀ i < 8 * H ^ 2 * L, QuarticShift.Waves.ShiftOK H j (i * m)
```

- `QuarticShift.LocalMany.chooseScale` · line 6346 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.chooseScale (B : ℕ) :
  ∃ u r, QuarticShift.Waves.rad (2 * u) ≤ 2 ^ 2 ^ r ∧ B * (2 ^ 43 * (210 * QuarticShift.LocalMany.loss r) ^ 2) ≤ 2 ^ u
```

- `QuarticShift.LocalMany.thinBand` · line 6370 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.thinBand (B : ℕ) :
  ∃ D A,
    0 < D ∧
      ∀ (H : ℕ),
        A ≤ H →
          ∀ (E : Finset ℕ),
            (∀ n ∈ E,
                H ^ 4 ≤ 8 * n ∧
                  n < 2 * H ^ 4 ∧ (QuarticShift.Counts.lower n ≤ 1 ∨ D * QuarticShift.Counts.lower n ^ 4 ≤ n)) →
              B * E.card ≤ H ^ 4
```

- `QuarticShift.LocalMany.excMono` · line 6405 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.excMono {D N M : ℕ} (hn : N ≤ M) :
  QuarticShift.LocalMany.exceptional D N ⊆ QuarticShift.LocalMany.exceptional D M
```

- `QuarticShift.LocalMany.excSmall` · line 6408 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.excSmall (D N : ℕ) : (QuarticShift.LocalMany.exceptional D N).card ≤ N
```

- `QuarticShift.LocalMany.prefixBounded` · line 6413 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.prefixBounded (B : ℕ) :
  ∃ D C,
    0 < D ∧
      ∀ (k : ℕ),
        B * (QuarticShift.LocalMany.exceptional D (QuarticShift.LocalMany.limitBox k)).card ≤
          QuarticShift.LocalMany.limitBox k + C
```

- `QuarticShift.LocalMany.limitCover` · line 6441 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.limitCover {N : ℕ} (hN : 2 ≤ N) :
  ∃ k, N ≤ QuarticShift.LocalMany.limitBox k ∧ QuarticShift.LocalMany.limitBox k ≤ 16 * N
```

- `QuarticShift.LocalMany.lowerGrowth` · line 6456 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.lowerGrowth (B : ℕ) :
  ∃ D N, 0 < D ∧ ∀ (X : ℕ), N ≤ X → B * (QuarticShift.LocalMany.exceptional D X).card ≤ X
```

- `QuarticShift.LocalMany.growth` · line 6467 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.growth (B : ℕ) :
  ∃ D N,
    0 < D ∧
      ∀ (X : ℕ),
        N ≤ X → B * {n ∈ Finset.range X | OMA.S_oeis_a262944.a n ≤ 1 ∨ D * OMA.S_oeis_a262944.a n ^ 4 ≤ n}.card ≤ X
```

- `QuarticShift.LocalMany.densityZero` · line 6477 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.densityZero (B : ℕ) :
  ∃ N, ∀ (X : ℕ), N ≤ X → B * {n ∈ Finset.range X | OMA.S_oeis_a262944.a n ≤ 1}.card ≤ X
```

- `QuarticShift.candidateOfSmall` · line 6496 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.candidateOfSmall {n : ℕ} (hn : 1048576 ≤ n) (ha : a n ≤ 1) : QuarticShift.Candidate n
```

- `QuarticShift.rare` · line 6500 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.rare (B : ℕ) : ∃ N, ∀ (X : ℕ), N ≤ X → B * (Finset.filter QuarticShift.Candidate (Finset.range X)).card ≤ X
```

- `QuarticShift.exactReduction` · line 6512 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.exactReduction :
  (∀ (n : ℕ),
      0 < n →
        (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (OMA.S_oeis_a262944.a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})) ↔
    QuarticShift.Remaining
```

- `QuarticShift.of_cover` · line 6537 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.of_cover (ht : QuarticShift.TailCover) (n : ℕ) :
  0 < n → (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (OMA.S_oeis_a262944.a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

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

- `QuarticShift.Counts.memBase` · line 605 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memBase {r y : ℕ} : y ∈ Counts.base r ↔ ∃ k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.memSquareY` · line 615 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memSquareY {r y : ℕ} : y ∈ Counts.squareY r ↔ 0 < y ∧ ∃ k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.memSigns` · line 621 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memSigns {z : ℤ} {n : ℕ} : z ∈ Counts.signs n ↔ z.natAbs = n
```

- `QuarticShift.Counts.cardSigns` · line 625 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.cardSigns {n : ℕ} (h : 0 < n) : (Counts.signs n).card = 2
```

- `QuarticShift.Counts.fiberEq` · line 630 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.fiberEq {r y k : ℕ} (hk : y * (y + 1) / 2 + k ^ 2 = r) :
  Counts.fiber r y = Counts.signs (2 * y + 1) ×ˢ Counts.signs (2 * k)
```

- `QuarticShift.Counts.boundarySize` · line 651 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.boundarySize (r : ℕ) : (Counts.boundary r).card = Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.fiberSize` · line 673 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.fiberSize {r y : ℕ} (hy : y ∈ Counts.base r) :
  ((Counts.fiber r y).card + if (2 * y + 1) ^ 2 = 8 * r + 1 then 2 else 0) = 4
```

- `QuarticShift.Counts.countBase` · line 685 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countBase (r : ℕ) : 2 * (Counts.base r).card = Counts.mult 2 (8 * r + 1) + Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.squareCount` · line 696 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareCount (r : ℕ) :
  2 * (Counts.squareY r).card + 2 * Counts.sqTag r = Counts.mult 2 (8 * r + 1) + Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.modThree` · line 711 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.modThree {r : ℕ} {z : Counts.Pt} (hz : z ∈ Counts.pts 3 (6 * r + 1)) : z.1 % 3 ≠ 0
```

- `QuarticShift.Counts.orientedCount` · line 721 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientedCount (r : ℕ) : (Counts.oriented r).card = Counts.mult 3 (6 * r + 1)
```

- `QuarticShift.Counts.orientedEquiv` · line 757 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientedEquiv {r : ℕ} {z : Counts.Pt} : z ∈ Counts.pentPts r ↔ PentOK r (Counts.u z) (Counts.v z)
```

- `QuarticShift.Counts.pentSound` · line 771 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentSound {r : ℕ} {z : Counts.Pt} (hz : z ∈ Counts.pentPts r) :
  0 < Counts.pIndex z ∧ ∃ k, Counts.pIndex z * (Counts.pIndex z + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.Counts.recover` · line 778 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.recover {r y k : ℕ} (hy : 0 < y) (h : y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r) :
  ∃ z ∈ Counts.pentPts r, Counts.pIndex z = y
```

- `QuarticShift.Counts.memPentY` · line 800 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPentY {r y : ℕ} : y ∈ Counts.pentY r ↔ 0 < y ∧ ∃ k, y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.Counts.pentInjective` · line 809 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentInjective (r : ℕ) : Set.InjOn Counts.pIndex ↑(Counts.pentPts r)
```

- `QuarticShift.Counts.pentCount` · line 827 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentCount (r : ℕ) : (Counts.pentY r).card + (Counts.missed r).card = Counts.mult 3 (6 * r + 1)
```

- `QuarticShift.Counts.indexCount` · line 837 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.indexCount (r : ℕ) : 2 * (Counts.indices r).card + Counts.correction r = Counts.gross r
```

- `QuarticShift.Counts.memIndices` · line 845 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memIndices {x y r : ℕ} : y ∈ Counts.indices r ↔ P (x ^ 4 + r) x y
```

- `QuarticShift.Counts.memPairs` · line 858 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPairs {n x y : ℕ} : (x, y) ∈ Counts.pairs n ↔ P n x y
```

- `QuarticShift.Counts.countSum` · line 872 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countSum (n : ℕ) : a n = ∑ x ∈ Counts.shifts n, (Counts.indices (n - x ^ 4)).card
```

- `QuarticShift.Counts.exactCount` · line 886 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.exactCount (n : ℕ) :
  2 * a n + ∑ x ∈ Counts.shifts n, Counts.correction (n - x ^ 4) = ∑ x ∈ Counts.shifts n, Counts.gross (n - x ^ 4)
```

- `QuarticShift.Counts.oneIndex` · line 891 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.oneIndex {n x r : ℕ} (he : n = x ^ 4 + r) : (Counts.indices r).card ≤ a n
```

- `QuarticShift.Counts.sqLimit` · line 899 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sqLimit {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) :
  Counts.mult 2 (8 * r + 1) + Counts.sqTag (8 * r + 1) ≤ 2 + 2 * Counts.sqTag r
```

- `QuarticShift.Counts.oneIfInert` · line 907 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.oneIfInert {d m p : ℕ} (h : 0 < Counts.mult d m) (hp : p ∈ m.primeFactors)
  (hi : ¬Counts.split d p) : Even (m.factorization p)
```

- `QuarticShift.Counts.factorDv` · line 916 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.factorDv {m d p : ℕ} (hp : p ∈ m.primeFactors) (hs : Counts.split d p) :
  m.factorization p + 1 ∣ Counts.mult d m
```

- `QuarticShift.Counts.atMostOneSplit` · line 922 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.atMostOneSplit {m d : ℕ} (h : 0 < Counts.mult d m) (hl : Counts.mult d m ≤ 2) {p : ℕ}
  (hp : p ∈ m.primeFactors) (hs : Counts.split d p) :
  m.factorization p = 1 ∧ ∀ q ∈ m.primeFactors, Counts.split d q → q = p
```

- `QuarticShift.Counts.allInert` · line 949 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.allInert {m d : ℕ} (h : 0 < Counts.mult d m) (hi : ∀ p ∈ m.primeFactors, ¬Counts.split d p)
  (hm : 0 < m) : Counts.inertSquare d m
```

- `QuarticShift.Counts.smallMult` · line 966 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.smallMult {d m : ℕ} (hm : 0 < m) (h : 0 < Counts.mult d m) (hl : Counts.mult d m ≤ 2) :
  Counts.inertSquare d m ∨ ∃ p t, Nat.Prime p ∧ Counts.split d p ∧ m = p * t ∧ Counts.inertSquare d t
```

- `QuarticShift.Counts.multPos` · line 990 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.multPos {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) : 0 < Counts.mult d m
```

- `QuarticShift.Counts.onlyShift` · line 1000 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.onlyShift {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) (hr : ¬IsSquare r)
  (hc : LocalNorm 2 (8 * r + 1)) :
  Counts.inertSquare 2 (8 * r + 1) ∨ ∃ p t, Nat.Prime p ∧ Counts.split 2 p ∧ 8 * r + 1 = p * t ∧ Counts.inertSquare 2 t
```

- `QuarticShift.Counts.primitiveSquare` · line 1007 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primitiveSquare {r : ℕ} (hs : IsSquare r) (p : ℕ) : p ∈ (8 * r + 1).primeFactors → Counts.split 2 p
```

- `QuarticShift.Counts.noInert` · line 1022 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.noInert {d m : ℕ} (hm : 0 < m) (h : Counts.inertSquare d m)
  (hs : ∀ p ∈ m.primeFactors, Counts.split d p) : m = 1
```

- `QuarticShift.Counts.squareMiss` · line 1031 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareMiss {r : ℕ} (hr : IsSquare r) (h : (Counts.squareY r).card = 0) :
  8 * r + 1 = 1 ∨ Nat.Prime (8 * r + 1)
```

- `QuarticShift.Counts.flipInj` · line 1051 · unverified · axioms `propext`

```lean
QuarticShift.Counts.flipInj : Function.Injective Counts.flip
```

- `QuarticShift.Counts.flipMem` · line 1055 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.flipMem {s : ℕ} {z : Counts.Pt} (hz : z ∈ Counts.oriented s) : Counts.flip z ∈ Counts.oriented s
```

- `QuarticShift.Counts.admitIf` · line 1062 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.admitIf {r : ℕ} (hn : ¬IsSquare (24 * r + 1)) {z : Counts.Pt} (hz : z ∈ Counts.oriented r)
  (hu : 0 ≤ Counts.u z) : z ∈ Counts.pentPts r
```

- `QuarticShift.Counts.orientRot` · line 1086 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientRot {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) {z : Counts.Pt} (hz : z ∈ Counts.oriented s) : Counts.rot 3 c d z ∈ Counts.oriented r
```

- `QuarticShift.Counts.rotNonneg` · line 1097 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotNonneg {c d : ℤ} (z : Counts.Pt) (h : 0 ≤ (-c + 3 * d) * z.1) :
  0 ≤ Counts.u (Counts.rot 3 c d z) ∨ 0 ≤ Counts.u (Counts.rot 3 c d (Counts.flip z))
```

- `QuarticShift.Counts.coverFour` · line 1107 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.coverFour {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) (hd : |c| < 3 * d) (hn : ¬IsSquare (24 * r + 1)) :
  Counts.mult 3 (6 * s + 1) ≤ 2 * ((Counts.passed r s c d).card + (Counts.passed r s c (-d)).card)
```

- `QuarticShift.Counts.passedSub` · line 1135 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.passedSub (r s : ℕ) (c d : ℤ) :
  Finset.image (Counts.rot 3 c d) (Counts.passed r s c d) ⊆ Counts.pentPts r
```

- `QuarticShift.Counts.passedBound` · line 1141 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.passedBound {f : ℕ} {c d : ℤ} (hf : 0 < f) (h : c ^ 2 + 3 * d ^ 2 = ↑f) (r s : ℕ) :
  (Counts.passed r s c d).card ≤ (Counts.pentY r).card
```

- `QuarticShift.Counts.sectorCount` · line 1148 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sectorCount {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) (hf : Sector f)
  (hn : ¬IsSquare (24 * r + 1)) : Counts.mult 3 (6 * s + 1) ≤ 4 * (Counts.pentY r).card
```

- `QuarticShift.Counts.sectorUnit` · line 1157 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sectorUnit {p : ℕ} (hp : Nat.Prime p) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑p) (hc : c % 3 = 1) :
  ↑c ≠ 0
```

- `QuarticShift.Counts.primeSectorCount` · line 1165 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primeSectorCount {r s p : ℕ} (he : 6 * r + 1 = p * (6 * s + 1)) (hp : Nat.Prime p) (hf : Sector p)
  (hnd : ¬p ∣ 6 * s + 1) (hn : ¬IsSquare (24 * r + 1)) : Counts.mult 3 (6 * s + 1) ≤ 2 * (Counts.pentY r).card
```

- `QuarticShift.Counts.pentLimit` · line 1192 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentLimit {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) : (Counts.pentY r).card ≤ 1
```

- `QuarticShift.Counts.primeSectorSingle` · line 1195 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primeSectorSingle {n x r p s : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1)
  (hf : 6 * r + 1 = p * (6 * s + 1)) (hp : Nat.Prime p) (hsec : Sector p) (hnd : ¬p ∣ 6 * s + 1)
  (hns : ¬IsSquare (24 * r + 1)) (hl : LocalNorm 3 (6 * s + 1)) :
  Counts.inertSquare 3 (6 * s + 1) ∨ ∃ q t, Nat.Prime q ∧ Counts.split 3 q ∧ 6 * s + 1 = q * t ∧ Counts.inertSquare 3 t
```

- `QuarticShift.Boundary.slopeEq` · line 1216 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.slopeEq {x y a b A c : ℝ} (hx : a ^ 2 + c * x ^ 4 = A) (hy : b ^ 2 + c * y ^ 4 = A)
  (hxy : x < y) : (y - x) * Boundary.slope x y a b = a - b ∧ (a + b) * Boundary.slope x y a b = c * Boundary.h3 x y
```

- `QuarticShift.Boundary.bendEq` · line 1226 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.bendEq {x y z a b e c u v : ℝ} (hx : (y - x) * u = a - b) (hy : (z - y) * v = b - e)
  (hu : (a + b) * u = c * Boundary.h3 x y) (hv : (b + e) * v = c * Boundary.h3 y z) (hxz : x < z) :
  (z - x) * Boundary.bend x z u v = v - u ∧ (a + e) * Boundary.bend x z u v = c * Boundary.h2 x y z + u * v
```

- `QuarticShift.Boundary.thirdEq` · line 1237 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdEq {x y z w a b e f c u v q i j : ℝ} (hx : (y - x) * u = a - b) (hz : (w - z) * q = e - f)
  (hi : (z - x) * i = v - u) (hj : (w - y) * j = q - v) (hi' : (a + e) * i = c * Boundary.h2 x y z + u * v)
  (hj' : (b + f) * j = c * Boundary.h2 y z w + v * q) :
  (a + f) * (j - i) = (w - x) * (c * (x + y + z + w) + u * j + i * q)
```

- `QuarticShift.Boundary.slopeBound` · line 1245 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.slopeBound {x y a b u t c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ t ^ 32) (ht : 1 ≤ t)
  (ha : t ^ 62 ≤ a) (hb : t ^ 62 ≤ b) (hc : 0 < c) (hc' : c ≤ 24) (hu : (a + b) * u = c * Boundary.h3 x y) :
  0 < u ∧ u ≤ 96 * t ^ 34
```

- `QuarticShift.Boundary.bendBound` · line 1265 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.bendBound {x y z a e u v i t c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ t ^ 32)
  (ht : 1 ≤ t) (ha : t ^ 62 ≤ a) (he : t ^ 62 ≤ e) (hc : 0 < c) (hc' : c ≤ 24) (hu : 0 < u ∧ u ≤ 96 * t ^ 34)
  (hv : 0 < v ∧ v ≤ 96 * t ^ 34) (hi : (a + e) * i = c * Boundary.h2 x y z + u * v) : 0 < i ∧ i ≤ 9360 * t ^ 6
```

- `QuarticShift.Boundary.thirdInt` · line 1298 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdInt {x y z w a b e f : ℕ} {u v q i j : ℝ} (hx : (↑y - ↑x) * u = ↑a - ↑b)
  (hy : (↑z - ↑y) * v = ↑b - ↑e) (hz : (↑w - ↑z) * q = ↑e - ↑f) (hi : (↑z - ↑x) * i = v - u)
  (hj : (↑w - ↑y) * j = q - v) : ∃ k, Boundary.det ↑x ↑y ↑z ↑w * (j - i) = ↑k
```

- `QuarticShift.Boundary.thirdImpossible` · line 1314 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdImpossible {x y z w a f c i j u q t : ℝ} (hx : 0 ≤ x) (h1 : x < y) (h2 : y < z) (h3 : z < w)
  (hw : w ≤ t ^ 32) (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (hgap : w - x < t) (ha : t ^ 62 ≤ a) (hf : t ^ 62 ≤ f)
  (hi : 0 < i ∧ i ≤ 9360 * t ^ 6) (hj : 0 < j ∧ j ≤ 9360 * t ^ 6) (hu : 0 < u ∧ u ≤ 96 * t ^ 34)
  (hq : 0 < q ∧ q ≤ 96 * t ^ 34) (he : (a + f) * (j - i) = (w - x) * (c * (x + y + z + w) + u * j + i * q))
  (hInt : ∃ k, Boundary.det x y z w * (j - i) = ↑k) : False
```

- `QuarticShift.Boundary.fourSmall` · line 1371 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.fourSmall {t c A x y z w a b e f : ℕ} (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w ≤ t ^ 32)
  (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (hgap : w < x + t) (ha : t ^ 62 ≤ a) (hb : t ^ 62 ≤ b) (he : t ^ 62 ≤ e)
  (hf : t ^ 62 ≤ f) (hx1 : a ^ 2 + c * x ^ 4 = A) (hy1 : b ^ 2 + c * y ^ 4 = A) (hz1 : e ^ 2 + c * z ^ 4 = A)
  (hw1 : f ^ 2 + c * w ^ 4 = A) : False
```

- `QuarticShift.Boundary.chunk` · line 1406 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.chunk {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ x / t = j ∧ t ^ 62 ≤ f x ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ 3
```

- `QuarticShift.Boundary.farEnd` · line 1423 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.farEnd {t c A : ℕ} (_ht : 4 ≤ t) (hc : 0 < c) (s : Finset ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, t ^ 31 ≤ x ∧ f x < t ^ 62 ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ t ^ 31
```

- `QuarticShift.Boundary.highCount` · line 1450 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.highCount {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ t ^ 62 ≤ f x ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ (t ^ 31 + 1) * 3
```

- `QuarticShift.Boundary.sparse` · line 1470 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.sparse {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ ∃ y, y ^ 2 + c * x ^ 4 = A) : s.card ≤ 6 * t ^ 31
```

- `QuarticShift.Counts.atEdge` · line 1505 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.atEdge {r : ℕ} {z : Counts.Pt} (h : z ∈ Counts.positivePts r \ Counts.pentPts r) :
  Counts.v z ^ 2 = 1 ∧ Counts.u z ^ 2 = 24 * ↑r + 1 ∧ 0 ≤ Counts.u z
```

- `QuarticShift.Counts.edgeCard` · line 1528 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.edgeCard (r : ℕ) : (Counts.positivePts r \ Counts.pentPts r).card ≤ Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.positiveBound` · line 1551 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.positiveBound (r : ℕ) :
  (Counts.positivePts r).card ≤ (Counts.pentY r).card + Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.rawCover` · line 1560 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawCover {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) (hd : |c| < 3 * d) :
  Counts.mult 3 (6 * s + 1) ≤ 2 * ((Counts.rawPassed r s c d).card + (Counts.rawPassed r s c (-d)).card)
```

- `QuarticShift.Counts.rawPassedSub` · line 1588 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawPassedSub (r s : ℕ) (c d : ℤ) :
  Finset.image (Counts.rot 3 c d) (Counts.rawPassed r s c d) ⊆ Counts.positivePts r
```

- `QuarticShift.Counts.rawPassedBound` · line 1594 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawPassedBound {f : ℕ} {c d : ℤ} (hf : 0 < f) (h : c ^ 2 + 3 * d ^ 2 = ↑f) (r s : ℕ) :
  (Counts.rawPassed r s c d).card ≤ (Counts.positivePts r).card
```

- `QuarticShift.Counts.rawSector` · line 1601 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawSector {r p : ℕ} (hp : Nat.Prime p) (hf : Sector p) (hd : p ∣ 6 * r + 1) :
  Counts.mult 3 (6 * r + 1) ≤ 8 * ((Counts.pentY r).card + Counts.sqTag (24 * r + 1))
```

- `QuarticShift.Counts.singleWeight` · line 1633 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.singleWeight (r : ℕ) :
  Counts.weight r ≤ 10 * (Counts.indices r).card + 2 * Counts.sqTag r + 8 * Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.squareLoss` · line 1645 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareLoss {t n c b : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128) (hc : 0 < c) (hc' : c ≤ 24) :
  ∑ x ∈ Counts.shifts n, Counts.sqTag (c * (n - x ^ 4) + b) ≤ 6 * t ^ 31
```

- `QuarticShift.Counts.totalBound` · line 1665 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.totalBound {t n : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128) : Counts.total n ≤ 10 * a n + 60 * t ^ 31
```

- `QuarticShift.Counts.sufficient` · line 1674 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sufficient {t n : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128) (hl : 60 * t ^ 31 + 10 < Counts.total n) :
  1 < a n
```

- `QuarticShift.Counts.guaranteedLe` · line 1690 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.guaranteedLe (r : ℕ) : Counts.guaranteed r ≤ (Counts.indices r).card
```

- `QuarticShift.Counts.lowerLe` · line 1705 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.lowerLe (n : ℕ) : Counts.lower n ≤ a n
```

- `QuarticShift.of_arithmetic` · line 1712 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.of_arithmetic (h : ∀ (n : ℕ), 1048576 ≤ n → 2 ≤ Counts.lower n) (n : ℕ) :
  0 < n → (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (OMA.S_oeis_a262944.a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.Counts.squareGuaranteed` · line 1723 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareGuaranteed (r : ℕ) : (Counts.squareY r).card ≤ Counts.guaranteed r
```

- `QuarticShift.LocalMany.startAt` · line 1741 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.startAt {p n x : ℕ} (hp : Nat.Prime p) (hr : Progressions.Regular p n x) :
  ∃ k v, Progressions.R x k v ≡ n [MOD p]
```

- `QuarticShift.LocalMany.fixedX` · line 1765 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.fixedX (m n x : ℕ) (hm : 0 < m) (h : LocalMany.Ready m n x) :
  ∃ k v, Progressions.R x k v ≡ n [MOD m]
```

- `QuarticShift.LocalMany.unitOfAvoid` · line 1788 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.unitOfAvoid {m k : ℕ} (h : ∀ (p : ℕ), Nat.Prime p → p ∣ m → ¬p ∣ k) : IsUnit ↑k
```

- `QuarticShift.LocalMany.readyUnit` · line 1795 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.readyUnit {m n x k v : ℕ} (hr : LocalMany.Ready m n x) (h : Progressions.R x k v ≡ n [MOD m]) :
  IsUnit ((4 * ↑v + 1) ^ 2 + 8 * ↑k ^ 2)
```

- `QuarticShift.LocalMany.rotation` · line 1816 · unverified · axioms `propext`

```lean
QuarticShift.LocalMany.rotation.{u_1} {A : Type u_1} [CommRing A] {k v t : A} (ht : IsUnit (1 + 8 * t ^ 2)) :
  ∃ K V, LocalMany.RatRotate k v t K V
```

- `QuarticShift.LocalMany.rotateEq` · line 1823 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotateEq.{u_1} {A : Type u_1} [CommRing A] {k v t K V : A} (ht : IsUnit (1 + 8 * t ^ 2))
  (h : LocalMany.RatRotate k v t K V) : K ^ 2 + 2 * V ^ 2 + V = k ^ 2 + 2 * v ^ 2 + v
```

- `QuarticShift.LocalMany.rotateDot` · line 1832 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotateDot.{u_1} {A : Type u_1} [CommRing A] {k v t K V : A} (h : LocalMany.RatRotate k v t K V) :
  (1 + 8 * t ^ 2) * LocalMany.dot k v K V = 2 * ((4 * v + 1) ^ 2 + 8 * k ^ 2)
```

- `QuarticShift.LocalMany.rotateDet` · line 1837 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotateDet.{u_1} {A : Type u_1} [CommRing A] {k v t K V : A} (ht : IsUnit (1 + 8 * t ^ 2))
  (h : LocalMany.RatRotate k v t K V) : (4 * v + 1) * K - k * (4 * V + 1) = t * LocalMany.dot k v K V
```

- `QuarticShift.LocalMany.rotationInj` · line 1842 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotationInj.{u_1} {A : Type u_1} [CommRing A] {k v t s K V : A}
  (hN : IsUnit ((4 * v + 1) ^ 2 + 8 * k ^ 2)) (ht : IsUnit (1 + 8 * t ^ 2)) (hs : IsUnit (1 + 8 * s ^ 2))
  (h : LocalMany.RatRotate k v t K V) (h' : LocalMany.RatRotate k v s K V) : 2 * t = 2 * s
```

- `QuarticShift.LocalMany.countSolutions` · line 1853 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.countSolutions {m n : ℕ} (hm : 0 < m) (s r : Finset ℕ)
  (hx : ∀ x ∈ s, x < m ∧ LocalMany.Ready m n x) (ht : ∀ t ∈ r, 2 * t < m ∧ IsUnit (1 + 8 * ↑t ^ 2)) :
  s.card * r.card ≤ (LocalMany.solutions m n).card
```

- `QuarticShift.LocalMany.densityLower` · line 1894 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.densityLower {w : ℕ → ℝ} {P : Finset ℕ} (r : ℕ) (hs : Sieve.Correct w (2 ^ 2 ^ r) P) :
  1 ≤ 2 ^ (192 * r) * Sieve.V w P
```

- `QuarticShift.LocalMany.rootCount` · line 1928 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rootCount (n : ℤ) (a c p : ℕ) (hp : Nat.Prime p) : (LocalMany.roots n a c p).card ≤ c
```

- `QuarticShift.LocalMany.rootContains` · line 1934 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rootContains {n : ℤ} {a p i c : ℕ} (hp : Nat.Prime p) (hl : 11 ≤ p) (hc : 0 < c)
  (he : 8 * ↑(a + 105 * i) ^ c = ↑n) : ↑i ∈ LocalMany.roots n a c p
```

- `QuarticShift.LocalMany.manyAvoid` · line 1954 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.manyAvoid {D U r c : ℕ} (hd : 2 ≤ D) (hD : D ≤ 2 ^ 2 ^ r) (hu : D ^ 800 ≤ U) (hc : 0 < c)
  (hc' : c ≤ 4) (n : ℤ) (a : ℕ) :
  ∃ s,
    U ≤ LocalMany.loss r * s.card ∧
      ∀ x ∈ s, (∃ i < U, x = a + 105 * i) ∧ ∀ (p : ℕ), Nat.Prime p → 11 ≤ p → p ≤ D → 8 * ↑x ^ c ≠ ↑n
```

- `QuarticShift.LocalMany.baseRegular` · line 1994 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.baseRegular (n : ℕ) :
  ∃ a < 105, ∀ (i p : ℕ), Nat.Prime p → p < 11 → Progressions.Regular p n (a + 105 * i)
```

- `QuarticShift.LocalMany.lengthBig` · line 2038 · unverified · axioms `propext`

```lean
QuarticShift.LocalMany.lengthBig {D : ℕ} (_hd : 0 < D) : D ^ 800 ≤ LocalMany.length D
```

- `QuarticShift.LocalMany.modulusPos` · line 2041 · unverified · axioms `propext`

```lean
QuarticShift.LocalMany.modulusPos {D : ℕ} (hd : 0 < D) : 0 < LocalMany.modulus D
```

- `QuarticShift.LocalMany.covers` · line 2044 · unverified · axioms `propext`

```lean
QuarticShift.LocalMany.covers {D q : ℕ} (hq : 0 < q) (h : q ≤ D) : q ∣ LocalMany.modulus D
```

- `QuarticShift.LocalMany.boundedPrime` · line 2047 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.boundedPrime {p D : ℕ} (hp : Nat.Prime p) (hl : 11 ≤ p) (h : p ∣ LocalMany.modulus D)
  (hD : 0 < D) : p ≤ D
```

- `QuarticShift.LocalMany.solLower` · line 2057 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.solLower {D r : ℕ} (hd : 2 ≤ D) (hD : D ≤ 2 ^ 2 ^ r) (n : ℕ) :
  LocalMany.modulus D ^ 2 ≤ (210 * LocalMany.loss r) ^ 2 * (LocalMany.solutions (LocalMany.modulus D) n).card
```

- `QuarticShift.LocalMany.blockLt` · line 2109 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.blockLt {a m i X : ℕ} (ha : a < m) (hi : i < X) : a + m * i < m * X
```

- `QuarticShift.LocalMany.blockEq` · line 2114 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.blockEq {a b m i j : ℕ} (ha : a < m) (hb : b < m) (h : a + m * i = b + m * j) : a = b ∧ i = j
```

- `QuarticShift.LocalMany.scaled` · line 2120 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.scaled {H x k : ℕ} (hx : 4 * x ≤ H) (hk : 4 * k ≤ H ^ 2) : 256 * (x ^ 4 + k ^ 2) ≤ 17 * H ^ 4
```

- `QuarticShift.LocalMany.room` · line 2126 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.room {H n x k m L : ℕ} (hn : H ^ 4 ≤ 8 * n) (hn' : n < 2 * H ^ 4) (hx : 4 * x ≤ H)
  (hk : 4 * k ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) :
  ∃ v, m * L ≤ v ∧ v < H ^ 2 ∧ Progressions.R x k v ≤ n ∧ n < Progressions.R x k (v + 1)
```

- `QuarticShift.LocalMany.inWindow` · line 2152 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.inWindow {H n x k m L v w : ℕ} (h1 : v < H ^ 2) (h2 : Progressions.R x k v ≤ n)
  (h3 : n < Progressions.R x k (v + 1)) (hw : w ≤ v) (hw' : v + 1 ≤ w + m * L) (hc : Progressions.R x k w ≡ n [MOD m]) :
  ∃ j < 8 * H ^ 2 * L, Progressions.R x k w + j * m = n
```

- `QuarticShift.LocalMany.lastWindow` · line 2176 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.lastWindow {M v i : ℕ} (hM : M ≤ v) (hi : i < M) : ∃ w ≤ v, v + 1 ≤ w + M ∧ w % M = i
```

- `QuarticShift.LocalMany.getHit` · line 2188 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.getHit {H m L n X K : ℕ} (hn : H ^ 4 ≤ 8 * n) (hn' : n < 2 * H ^ 4) (hx : 4 * (m * X) ≤ H)
  (hk : 4 * (m * K) ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) (p : ℕ × ℕ × ℕ) (hp : p ∈ LocalMany.solutions m n) (i j l : ℕ)
  (hi : i < X) (hj : j < K) (hl' : l < L) :
  ∃ w, (p.1 + m * i, p.2.1 + m * j, w) ∈ LocalMany.hits H m L n ∧ w % (m * L) = p.2.2 + m * l
```

- `QuarticShift.LocalMany.hitsLower` · line 2210 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.hitsLower {H m L n X K : ℕ} (hn : H ^ 4 ≤ 8 * n) (hn' : n < 2 * H ^ 4) (hx : 4 * (m * X) ≤ H)
  (hk : 4 * (m * K) ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) :
  (LocalMany.solutions m n).card * (X * (K * L)) ≤ (LocalMany.hits H m L n).card
```

- `QuarticShift.LocalMany.compareHits` · line 2231 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.compareHits (H m L : ℕ) (E : Finset ℕ) :
  ∑ n ∈ E, (LocalMany.hits H m L n).card ≤ ∑ j ∈ Finset.range (8 * H ^ 2 * L), Waves.visits H (j * m) E
```

- `QuarticShift.LocalMany.zeroValues` · line 2246 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.zeroValues {H : ℕ} (E : Finset ℕ) : Waves.visits H 0 E ≤ H ^ 3 + ∑ n ∈ E, Counts.lower n
```

- `QuarticShift.LocalMany.visitsUpper` · line 2297 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.visitsUpper {u H t : ℕ} {E : Finset ℕ} (hH : Waves.rad (2 * u) < H) (hu : 2 ^ u ≤ H)
  (ht : Waves.ShiftOK H (2 * u) t) (hs : E ⊆ Finset.range (8 * H ^ 4)) (he : ∀ n ∈ E, 2 ^ u * Counts.lower n ≤ H) :
  2 ^ u * Waves.visits H t E ≤ 2 ^ 34 * H ^ 5
```

- `QuarticShift.LocalMany.hitWeight` · line 2321 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.hitWeight {m H X K L C n : ℕ} (hx : 4 * (m * X) ≤ H) (hk : 4 * (m * K) ≤ H ^ 2)
  (hl : 64 * (m * L) ≤ H ^ 2) (hx' : H ≤ 8 * (m * X)) (hk' : H ^ 2 ≤ 8 * (m * K)) (hn : H ^ 4 ≤ 8 * n)
  (hn' : n < 2 * H ^ 4) (h : m ^ 2 ≤ C ^ 2 * (LocalMany.solutions m n).card) :
  H ^ 3 * L ≤ 64 * C ^ 2 * (LocalMany.hits H m L n).card
```

- `QuarticShift.LocalMany.exceptionalBound` · line 2334 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.exceptionalBound {H u m L X K C : ℕ} {E : Finset ℕ} (hH : Waves.rad (2 * u) < H) (hu : 2 ^ u ≤ H)
  (hC : ∀ (n : ℕ), m ^ 2 ≤ C ^ 2 * (LocalMany.solutions m n).card) (hx : 4 * (m * X) ≤ H) (hk : 4 * (m * K) ≤ H ^ 2)
  (hl : 64 * (m * L) ≤ H ^ 2) (hx' : H ≤ 8 * (m * X)) (hk' : H ^ 2 ≤ 8 * (m * K)) (hL : 0 < L)
  (ht : ∀ j < 8 * H ^ 2 * L, Waves.ShiftOK H (2 * u) (j * m))
  (hE : ∀ n ∈ E, H ^ 4 ≤ 8 * n ∧ n < 2 * H ^ 4 ∧ 2 ^ u * Counts.lower n ≤ H) : 2 ^ u * E.card ≤ 2 ^ 43 * C ^ 2 * H ^ 4
```

- `QuarticShift.LocalMany.blocks` · line 2362 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.blocks {m H : ℕ} (hm : 0 < m) (h : 4 * m ≤ H) : ∃ X, 4 * (m * X) ≤ H ∧ H ≤ 8 * (m * X)
```

- `QuarticShift.LocalMany.windowSize` · line 2370 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.windowSize {H m j : ℕ} (hm : 0 < m) (h : 64 * m * Waves.rad j * 2 ^ j ≤ H ^ 2)
  (hd : ∀ (q : ℕ), 0 < q → q ≤ Waves.rad j → q ∣ m) :
  ∃ L, 0 < L ∧ 64 * (m * L) ≤ H ^ 2 ∧ ∀ i < 8 * H ^ 2 * L, Waves.ShiftOK H j (i * m)
```

- `QuarticShift.LocalMany.chooseScale` · line 2389 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.chooseScale (B : ℕ) :
  ∃ u r, Waves.rad (2 * u) ≤ 2 ^ 2 ^ r ∧ B * (2 ^ 43 * (210 * LocalMany.loss r) ^ 2) ≤ 2 ^ u
```

- `QuarticShift.LocalMany.thinBand` · line 2413 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.thinBand (B : ℕ) :
  ∃ D A,
    0 < D ∧
      ∀ (H : ℕ),
        A ≤ H →
          ∀ (E : Finset ℕ),
            (∀ n ∈ E, H ^ 4 ≤ 8 * n ∧ n < 2 * H ^ 4 ∧ (Counts.lower n ≤ 1 ∨ D * Counts.lower n ^ 4 ≤ n)) →
              B * E.card ≤ H ^ 4
```

- `QuarticShift.LocalMany.excMono` · line 2448 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.excMono {D N M : ℕ} (hn : N ≤ M) : LocalMany.exceptional D N ⊆ LocalMany.exceptional D M
```

- `QuarticShift.LocalMany.excSmall` · line 2451 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.excSmall (D N : ℕ) : (LocalMany.exceptional D N).card ≤ N
```

- `QuarticShift.LocalMany.prefixBounded` · line 2456 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.prefixBounded (B : ℕ) :
  ∃ D C, 0 < D ∧ ∀ (k : ℕ), B * (LocalMany.exceptional D (LocalMany.limitBox k)).card ≤ LocalMany.limitBox k + C
```

- `QuarticShift.LocalMany.limitCover` · line 2484 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.limitCover {N : ℕ} (hN : 2 ≤ N) : ∃ k, N ≤ LocalMany.limitBox k ∧ LocalMany.limitBox k ≤ 16 * N
```

- `QuarticShift.LocalMany.lowerGrowth` · line 2499 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.lowerGrowth (B : ℕ) : ∃ D N, 0 < D ∧ ∀ (X : ℕ), N ≤ X → B * (LocalMany.exceptional D X).card ≤ X
```

- `QuarticShift.LocalMany.growth` · line 2510 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.growth (B : ℕ) :
  ∃ D N,
    0 < D ∧
      ∀ (X : ℕ),
        N ≤ X → B * {n ∈ Finset.range X | OMA.S_oeis_a262944.a n ≤ 1 ∨ D * OMA.S_oeis_a262944.a n ^ 4 ≤ n}.card ≤ X
```

- `QuarticShift.LocalMany.densityZero` · line 2520 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.densityZero (B : ℕ) :
  ∃ N, ∀ (X : ℕ), N ≤ X → B * {n ∈ Finset.range X | OMA.S_oeis_a262944.a n ≤ 1}.card ≤ X
```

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

- `QuarticShift.Counts.orientedCount` · line 588 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientedCount (r : ℕ) : (Counts.oriented r).card = Counts.mult 3 (6 * r + 1)
```

- `QuarticShift.Counts.orientedEquiv` · line 624 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientedEquiv {r : ℕ} {z : Counts.Pt} : z ∈ Counts.pentPts r ↔ PentOK r (Counts.u z) (Counts.v z)
```

- `QuarticShift.Counts.pentSound` · line 638 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentSound {r : ℕ} {z : Counts.Pt} (hz : z ∈ Counts.pentPts r) :
  0 < Counts.pIndex z ∧ ∃ k, Counts.pIndex z * (Counts.pIndex z + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.Counts.recover` · line 645 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.recover {r y k : ℕ} (hy : 0 < y) (h : y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r) :
  ∃ z ∈ Counts.pentPts r, Counts.pIndex z = y
```

- `QuarticShift.Counts.memPentY` · line 667 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPentY {r y : ℕ} : y ∈ Counts.pentY r ↔ 0 < y ∧ ∃ k, y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.Counts.pentInjective` · line 676 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentInjective (r : ℕ) : Set.InjOn Counts.pIndex ↑(Counts.pentPts r)
```

- `QuarticShift.Counts.pentCount` · line 694 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentCount (r : ℕ) : (Counts.pentY r).card + (Counts.missed r).card = Counts.mult 3 (6 * r + 1)
```

- `QuarticShift.Counts.indexCount` · line 704 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.indexCount (r : ℕ) : 2 * (Counts.indices r).card + Counts.correction r = Counts.gross r
```

- `QuarticShift.Counts.memIndices` · line 712 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memIndices {x y r : ℕ} : y ∈ Counts.indices r ↔ P (x ^ 4 + r) x y
```

- `QuarticShift.Counts.memPairs` · line 725 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPairs {n x y : ℕ} : (x, y) ∈ Counts.pairs n ↔ P n x y
```

- `QuarticShift.Counts.countSum` · line 739 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countSum (n : ℕ) : a n = ∑ x ∈ Counts.shifts n, (Counts.indices (n - x ^ 4)).card
```

- `QuarticShift.Counts.exactCount` · line 753 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.exactCount (n : ℕ) :
  2 * a n + ∑ x ∈ Counts.shifts n, Counts.correction (n - x ^ 4) = ∑ x ∈ Counts.shifts n, Counts.gross (n - x ^ 4)
```

- `QuarticShift.Counts.oneIndex` · line 758 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.oneIndex {n x r : ℕ} (he : n = x ^ 4 + r) : (Counts.indices r).card ≤ a n
```

- `QuarticShift.Counts.sqLimit` · line 766 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sqLimit {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) :
  Counts.mult 2 (8 * r + 1) + Counts.sqTag (8 * r + 1) ≤ 2 + 2 * Counts.sqTag r
```

- `QuarticShift.Counts.oneIfInert` · line 774 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.oneIfInert {d m p : ℕ} (h : 0 < Counts.mult d m) (hp : p ∈ m.primeFactors)
  (hi : ¬Counts.split d p) : Even (m.factorization p)
```

- `QuarticShift.Counts.factorDv` · line 783 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.factorDv {m d p : ℕ} (hp : p ∈ m.primeFactors) (hs : Counts.split d p) :
  m.factorization p + 1 ∣ Counts.mult d m
```

- `QuarticShift.Counts.atMostOneSplit` · line 789 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.atMostOneSplit {m d : ℕ} (h : 0 < Counts.mult d m) (hl : Counts.mult d m ≤ 2) {p : ℕ}
  (hp : p ∈ m.primeFactors) (hs : Counts.split d p) :
  m.factorization p = 1 ∧ ∀ q ∈ m.primeFactors, Counts.split d q → q = p
```

- `QuarticShift.Counts.allInert` · line 816 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.allInert {m d : ℕ} (h : 0 < Counts.mult d m) (hi : ∀ p ∈ m.primeFactors, ¬Counts.split d p)
  (hm : 0 < m) : Counts.inertSquare d m
```

- `QuarticShift.Counts.smallMult` · line 833 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.smallMult {d m : ℕ} (hm : 0 < m) (h : 0 < Counts.mult d m) (hl : Counts.mult d m ≤ 2) :
  Counts.inertSquare d m ∨ ∃ p t, Nat.Prime p ∧ Counts.split d p ∧ m = p * t ∧ Counts.inertSquare d t
```

- `QuarticShift.Counts.multPos` · line 857 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.multPos {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) : 0 < Counts.mult d m
```

- `QuarticShift.Counts.onlyShift` · line 867 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.onlyShift {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) (hr : ¬IsSquare r)
  (hc : LocalNorm 2 (8 * r + 1)) :
  Counts.inertSquare 2 (8 * r + 1) ∨ ∃ p t, Nat.Prime p ∧ Counts.split 2 p ∧ 8 * r + 1 = p * t ∧ Counts.inertSquare 2 t
```

- `QuarticShift.Counts.primitiveSquare` · line 874 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primitiveSquare {r : ℕ} (hs : IsSquare r) (p : ℕ) : p ∈ (8 * r + 1).primeFactors → Counts.split 2 p
```

- `QuarticShift.Counts.noInert` · line 889 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.noInert {d m : ℕ} (hm : 0 < m) (h : Counts.inertSquare d m)
  (hs : ∀ p ∈ m.primeFactors, Counts.split d p) : m = 1
```

- `QuarticShift.Counts.squareMiss` · line 898 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareMiss {r : ℕ} (hr : IsSquare r) (h : (Counts.squareY r).card = 0) :
  8 * r + 1 = 1 ∨ Nat.Prime (8 * r + 1)
```

- `QuarticShift.Counts.flipInj` · line 918 · unverified · axioms `propext`

```lean
QuarticShift.Counts.flipInj : Function.Injective Counts.flip
```

- `QuarticShift.Counts.flipMem` · line 922 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.flipMem {s : ℕ} {z : Counts.Pt} (hz : z ∈ Counts.oriented s) : Counts.flip z ∈ Counts.oriented s
```

- `QuarticShift.Counts.admitIf` · line 929 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.admitIf {r : ℕ} (hn : ¬IsSquare (24 * r + 1)) {z : Counts.Pt} (hz : z ∈ Counts.oriented r)
  (hu : 0 ≤ Counts.u z) : z ∈ Counts.pentPts r
```

- `QuarticShift.Counts.orientRot` · line 953 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientRot {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) {z : Counts.Pt} (hz : z ∈ Counts.oriented s) : Counts.rot 3 c d z ∈ Counts.oriented r
```

- `QuarticShift.Counts.rotNonneg` · line 964 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotNonneg {c d : ℤ} (z : Counts.Pt) (h : 0 ≤ (-c + 3 * d) * z.1) :
  0 ≤ Counts.u (Counts.rot 3 c d z) ∨ 0 ≤ Counts.u (Counts.rot 3 c d (Counts.flip z))
```

- `QuarticShift.Counts.coverFour` · line 974 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.coverFour {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) (hd : |c| < 3 * d) (hn : ¬IsSquare (24 * r + 1)) :
  Counts.mult 3 (6 * s + 1) ≤ 2 * ((Counts.passed r s c d).card + (Counts.passed r s c (-d)).card)
```

- `QuarticShift.Counts.passedSub` · line 1002 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.passedSub (r s : ℕ) (c d : ℤ) :
  Finset.image (Counts.rot 3 c d) (Counts.passed r s c d) ⊆ Counts.pentPts r
```

- `QuarticShift.Counts.passedBound` · line 1008 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.passedBound {f : ℕ} {c d : ℤ} (hf : 0 < f) (h : c ^ 2 + 3 * d ^ 2 = ↑f) (r s : ℕ) :
  (Counts.passed r s c d).card ≤ (Counts.pentY r).card
```

- `QuarticShift.Counts.sectorCount` · line 1015 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sectorCount {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) (hf : Sector f)
  (hn : ¬IsSquare (24 * r + 1)) : Counts.mult 3 (6 * s + 1) ≤ 4 * (Counts.pentY r).card
```

- `QuarticShift.Counts.sectorUnit` · line 1024 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sectorUnit {p : ℕ} (hp : Nat.Prime p) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑p) (hc : c % 3 = 1) :
  ↑c ≠ 0
```

- `QuarticShift.Counts.primeSectorCount` · line 1032 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primeSectorCount {r s p : ℕ} (he : 6 * r + 1 = p * (6 * s + 1)) (hp : Nat.Prime p) (hf : Sector p)
  (hnd : ¬p ∣ 6 * s + 1) (hn : ¬IsSquare (24 * r + 1)) : Counts.mult 3 (6 * s + 1) ≤ 2 * (Counts.pentY r).card
```

- `QuarticShift.Counts.pentLimit` · line 1059 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentLimit {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) : (Counts.pentY r).card ≤ 1
```

- `QuarticShift.Counts.primeSectorSingle` · line 1062 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primeSectorSingle {n x r p s : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1)
  (hf : 6 * r + 1 = p * (6 * s + 1)) (hp : Nat.Prime p) (hsec : Sector p) (hnd : ¬p ∣ 6 * s + 1)
  (hns : ¬IsSquare (24 * r + 1)) (hl : LocalNorm 3 (6 * s + 1)) :
  Counts.inertSquare 3 (6 * s + 1) ∨ ∃ q t, Nat.Prime q ∧ Counts.split 3 q ∧ 6 * s + 1 = q * t ∧ Counts.inertSquare 3 t
```

- `QuarticShift.Boundary.slopeEq` · line 1083 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.slopeEq {x y a b A c : ℝ} (hx : a ^ 2 + c * x ^ 4 = A) (hy : b ^ 2 + c * y ^ 4 = A)
  (hxy : x < y) : (y - x) * Boundary.slope x y a b = a - b ∧ (a + b) * Boundary.slope x y a b = c * Boundary.h3 x y
```

- `QuarticShift.Boundary.bendEq` · line 1093 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.bendEq {x y z a b e c u v : ℝ} (hx : (y - x) * u = a - b) (hy : (z - y) * v = b - e)
  (hu : (a + b) * u = c * Boundary.h3 x y) (hv : (b + e) * v = c * Boundary.h3 y z) (hxz : x < z) :
  (z - x) * Boundary.bend x z u v = v - u ∧ (a + e) * Boundary.bend x z u v = c * Boundary.h2 x y z + u * v
```

- `QuarticShift.Boundary.thirdEq` · line 1104 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdEq {x y z w a b e f c u v q i j : ℝ} (hx : (y - x) * u = a - b) (hz : (w - z) * q = e - f)
  (hi : (z - x) * i = v - u) (hj : (w - y) * j = q - v) (hi' : (a + e) * i = c * Boundary.h2 x y z + u * v)
  (hj' : (b + f) * j = c * Boundary.h2 y z w + v * q) :
  (a + f) * (j - i) = (w - x) * (c * (x + y + z + w) + u * j + i * q)
```

- `QuarticShift.Boundary.slopeBound` · line 1112 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.slopeBound {x y a b u t c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ t ^ 32) (ht : 1 ≤ t)
  (ha : t ^ 62 ≤ a) (hb : t ^ 62 ≤ b) (hc : 0 < c) (hc' : c ≤ 24) (hu : (a + b) * u = c * Boundary.h3 x y) :
  0 < u ∧ u ≤ 96 * t ^ 34
```

- `QuarticShift.Boundary.bendBound` · line 1132 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.bendBound {x y z a e u v i t c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ t ^ 32)
  (ht : 1 ≤ t) (ha : t ^ 62 ≤ a) (he : t ^ 62 ≤ e) (hc : 0 < c) (hc' : c ≤ 24) (hu : 0 < u ∧ u ≤ 96 * t ^ 34)
  (hv : 0 < v ∧ v ≤ 96 * t ^ 34) (hi : (a + e) * i = c * Boundary.h2 x y z + u * v) : 0 < i ∧ i ≤ 9360 * t ^ 6
```

- `QuarticShift.Boundary.thirdInt` · line 1165 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdInt {x y z w a b e f : ℕ} {u v q i j : ℝ} (hx : (↑y - ↑x) * u = ↑a - ↑b)
  (hy : (↑z - ↑y) * v = ↑b - ↑e) (hz : (↑w - ↑z) * q = ↑e - ↑f) (hi : (↑z - ↑x) * i = v - u)
  (hj : (↑w - ↑y) * j = q - v) : ∃ k, Boundary.det ↑x ↑y ↑z ↑w * (j - i) = ↑k
```

- `QuarticShift.Boundary.thirdImpossible` · line 1181 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdImpossible {x y z w a f c i j u q t : ℝ} (hx : 0 ≤ x) (h1 : x < y) (h2 : y < z) (h3 : z < w)
  (hw : w ≤ t ^ 32) (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (hgap : w - x < t) (ha : t ^ 62 ≤ a) (hf : t ^ 62 ≤ f)
  (hi : 0 < i ∧ i ≤ 9360 * t ^ 6) (hj : 0 < j ∧ j ≤ 9360 * t ^ 6) (hu : 0 < u ∧ u ≤ 96 * t ^ 34)
  (hq : 0 < q ∧ q ≤ 96 * t ^ 34) (he : (a + f) * (j - i) = (w - x) * (c * (x + y + z + w) + u * j + i * q))
  (hInt : ∃ k, Boundary.det x y z w * (j - i) = ↑k) : False
```

- `QuarticShift.Boundary.fourSmall` · line 1238 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.fourSmall {t c A x y z w a b e f : ℕ} (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w ≤ t ^ 32)
  (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (hgap : w < x + t) (ha : t ^ 62 ≤ a) (hb : t ^ 62 ≤ b) (he : t ^ 62 ≤ e)
  (hf : t ^ 62 ≤ f) (hx1 : a ^ 2 + c * x ^ 4 = A) (hy1 : b ^ 2 + c * y ^ 4 = A) (hz1 : e ^ 2 + c * z ^ 4 = A)
  (hw1 : f ^ 2 + c * w ^ 4 = A) : False
```

- `QuarticShift.Boundary.chunk` · line 1273 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.chunk {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ x / t = j ∧ t ^ 62 ≤ f x ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ 3
```

- `QuarticShift.Boundary.farEnd` · line 1290 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.farEnd {t c A : ℕ} (_ht : 4 ≤ t) (hc : 0 < c) (s : Finset ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, t ^ 31 ≤ x ∧ f x < t ^ 62 ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ t ^ 31
```

- `QuarticShift.Boundary.highCount` · line 1317 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.highCount {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ t ^ 62 ≤ f x ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ (t ^ 31 + 1) * 3
```

- `QuarticShift.Boundary.sparse` · line 1337 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.sparse {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ ∃ y, y ^ 2 + c * x ^ 4 = A) : s.card ≤ 6 * t ^ 31
```

- `QuarticShift.Counts.atEdge` · line 1372 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.atEdge {r : ℕ} {z : Counts.Pt} (h : z ∈ Counts.positivePts r \ Counts.pentPts r) :
  Counts.v z ^ 2 = 1 ∧ Counts.u z ^ 2 = 24 * ↑r + 1 ∧ 0 ≤ Counts.u z
```

- `QuarticShift.Counts.edgeCard` · line 1395 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.edgeCard (r : ℕ) : (Counts.positivePts r \ Counts.pentPts r).card ≤ Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.positiveBound` · line 1418 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.positiveBound (r : ℕ) :
  (Counts.positivePts r).card ≤ (Counts.pentY r).card + Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.rawCover` · line 1427 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawCover {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) (hd : |c| < 3 * d) :
  Counts.mult 3 (6 * s + 1) ≤ 2 * ((Counts.rawPassed r s c d).card + (Counts.rawPassed r s c (-d)).card)
```

- `QuarticShift.Counts.rawPassedSub` · line 1455 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawPassedSub (r s : ℕ) (c d : ℤ) :
  Finset.image (Counts.rot 3 c d) (Counts.rawPassed r s c d) ⊆ Counts.positivePts r
```

- `QuarticShift.Counts.rawPassedBound` · line 1461 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawPassedBound {f : ℕ} {c d : ℤ} (hf : 0 < f) (h : c ^ 2 + 3 * d ^ 2 = ↑f) (r s : ℕ) :
  (Counts.rawPassed r s c d).card ≤ (Counts.positivePts r).card
```

- `QuarticShift.Counts.rawSector` · line 1468 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawSector {r p : ℕ} (hp : Nat.Prime p) (hf : Sector p) (hd : p ∣ 6 * r + 1) :
  Counts.mult 3 (6 * r + 1) ≤ 8 * ((Counts.pentY r).card + Counts.sqTag (24 * r + 1))
```

- `QuarticShift.Counts.singleWeight` · line 1500 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.singleWeight (r : ℕ) :
  Counts.weight r ≤ 10 * (Counts.indices r).card + 2 * Counts.sqTag r + 8 * Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.squareLoss` · line 1512 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareLoss {t n c b : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128) (hc : 0 < c) (hc' : c ≤ 24) :
  ∑ x ∈ Counts.shifts n, Counts.sqTag (c * (n - x ^ 4) + b) ≤ 6 * t ^ 31
```

- `QuarticShift.Counts.totalBound` · line 1532 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.totalBound {t n : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128) : Counts.total n ≤ 10 * a n + 60 * t ^ 31
```

- `QuarticShift.Counts.sufficient` · line 1541 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sufficient {t n : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128) (hl : 60 * t ^ 31 + 10 < Counts.total n) :
  1 < a n
```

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

- `QuarticShift.avoidFinite` · line 669 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoidFinite (B : ℕ) : ∃ a m, 0 < m ∧ ∀ (n : ℕ), n ≡ a [MOD m] → ∀ x < B, ∀ (y : ℕ), ¬P n x y
```

- `QuarticShift.unboundedShift` · line 690 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.unboundedShift (B L : ℕ) : ∃ n > L, ∀ x < B, ∀ (y : ℕ), ¬P n x y
```

- `QuarticShift.Binary.base_sound` · line 721 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.base_sound {k n : ℕ} (h : (QuarticShift.Binary.bases k).testBit n = true) :
  ∃ j, j ^ 2 = n ∨ j * (3 * j - 1) / 2 = n
```

- `QuarticShift.Binary.first` · line 733 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.first {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
  (h : (QuarticShift.Binary.shifts a f m).1.testBit n = true) : ∃ i < m, ∃ r, f i + r = n ∧ a.1.testBit r = true
```

- `QuarticShift.Binary.second` · line 746 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.second {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
  (h : (QuarticShift.Binary.shifts a f m).2.testBit n = true) :
  (∃ i r, f i + r = n ∧ a.2.testBit r = true) ∨
    ∃ i j r s, i ≠ j ∧ f i + r = n ∧ f j + s = n ∧ a.1.testBit r = true ∧ a.1.testBit s = true
```

- `QuarticShift.Binary.realize` · line 761 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.realize {x k i r n : ℕ} (he : x ^ 4 + (QuarticShift.Binary.tri i + r) = n)
  (hb : (QuarticShift.Binary.bases k).testBit r = true) : P n x (i + 1)
```

- `QuarticShift.Binary.realizeTri` · line 770 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.realizeTri {x k y r n : ℕ} (he : x ^ 4 + r = n)
  (hb : (QuarticShift.Binary.shifts (QuarticShift.Binary.bases k, 0) QuarticShift.Binary.tri y).1.testBit r = true) :
  ∃ i, P n x i
```

- `QuarticShift.Binary.positive` · line 776 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.positive {k y x n : ℕ} (h : (QuarticShift.Binary.cover k y x).1.testBit n = true) : 0 < a n
```

- `QuarticShift.Binary.multiple` · line 781 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.multiple {k y x n : ℕ} (h : (QuarticShift.Binary.cover k y x).2.testBit n = true) : 1 < a n
```

- `QuarticShift.Binary.cert_sound` · line 792 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.cert_sound {k y x N : ℕ} (hc : QuarticShift.Binary.cert k y x N = true) (n : ℕ) (hn : 0 < n)
  (hlt : n < N) : (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.Binary.checked` · line 819 · unverified · axioms `propext`

```lean
QuarticShift.Binary.checked : QuarticShift.Binary.cert 1024 1448 32 1048576 = true
```

- `QuarticShift.Binary.prefixRange` · line 821 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.prefixRange (n : ℕ) (hn : 0 < n) (hlt : n < 1048576) :
  (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.splits3` · line 828 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.splits3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 1) : IsSquare (-3)
```

- `QuarticShift.local3` · line 856 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local3 {m : ℕ} (hm : m % 6 = 1) (h : QuarticShift.Clear3 m) : QuarticShift.LocalNorm 3 m
```

- `QuarticShift.local2` · line 866 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local2 {r : ℕ} (h : QuarticShift.Clear2 (8 * r + 1)) : QuarticShift.LocalNorm 2 (8 * r + 1)
```

- `QuarticShift.sectorSigns` · line 875 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sectorSigns {f : ℕ} (h : QuarticShift.Sector f) (a : ℤ) :
  ∃ u v, u ^ 2 + 3 * v ^ 2 = 4 * ↑f ∧ u % 6 = 5 ∧ v % 2 = 1 ∧ 0 ≤ u * a ∧ 0 ≤ v
```

- `QuarticShift.sectorPent` · line 896 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sectorPent {r f m : ℕ} (he : 6 * r + 1 = f * m) (hf : QuarticShift.Sector f) (hm : QuarticShift.Clear3 m)
  (hns : ¬IsSquare (24 * r + 1)) : ∃ u v, QuarticShift.PentOK r u v
```

- `QuarticShift.goodPair` · line 942 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.goodPair {n x : ℕ} (h : QuarticShift.GoodShift n x) : ∃ y, P n x y
```

- `QuarticShift.Density.fibers` · line 954 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.fibers {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β} (f : α → β)
  (hm : ∀ a ∈ s, f a ∈ t) {B : ℕ} (h : ∀ b ∈ t, ∀ (v : Finset α), (∀ x ∈ v, x ∈ s ∧ f x = b) → v.card ≤ B) :
  s.card ≤ t.card * B
```

- `QuarticShift.Density.vandermonde` · line 963 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Density.vandermonde {x g a b c d e : ℕ} (ha : ↑g ∣ ↑a ^ 4 - ↑x ^ 4) (hb : ↑g ∣ ↑b ^ 4 - ↑x ^ 4)
  (hc : ↑g ∣ ↑c ^ 4 - ↑x ^ 4) (hd : ↑g ∣ ↑d ^ 4 - ↑x ^ 4) (he : ↑g ∣ ↑e ^ 4 - ↑x ^ 4) :
  ↑g ∣
    (↑b - ↑a) * (↑c - ↑a) * (↑d - ↑a) * (↑e - ↑a) * (↑c - ↑b) * (↑d - ↑b) * (↑e - ↑b) * (↑d - ↑c) * (↑e - ↑c) *
      (↑e - ↑d)
```

- `QuarticShift.Density.fewRoots` · line 980 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.fewRoots {g t x : ℕ} (hgt : t ^ 10 ≤ g) (s : Finset ℕ) (j : ℕ)
  (hs : ∀ w ∈ s, w / t = j ∧ ↑g ∣ ↑w ^ 4 - ↑x ^ 4) (ht : 0 < t) : s.card ≤ 4
```

- `QuarticShift.Density.rootBound` · line 1019 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.rootBound {g t H : ℕ} (x : ℕ) (hgt : t ^ 10 ≤ g) (ht : 0 < t) (hh : t ≤ H) :
  (QuarticShift.Density.roots x g H).card * t ≤ 8 * H
```

- `QuarticShift.Density.doubleF` · line 1038 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.doubleF (p : QuarticShift.Density.Point) : 1 < a (QuarticShift.Density.F p)
```

- `QuarticShift.Density.coeffs` · line 1063 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Density.coeffs (p : QuarticShift.Density.Pair) :
  ↑(QuarticShift.Density.G p) * QuarticShift.Density.A p = QuarticShift.Density.du p ∧
    ↑(QuarticShift.Density.G p) * QuarticShift.Density.B p = QuarticShift.Density.dv p
```

- `QuarticShift.Density.cop` · line 1071 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.cop (p : QuarticShift.Density.Pair) (hg : 0 < QuarticShift.Density.G p) :
  (QuarticShift.Density.A p).natAbs.Coprime (QuarticShift.Density.B p).natAbs
```

- `QuarticShift.Density.heightBounds` · line 1077 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.heightBounds {p : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p)
  (hg : 0 < QuarticShift.Density.G p) :
  0 < QuarticShift.Density.height p ∧ QuarticShift.Density.height p * QuarticShift.Density.G p ≤ M
```

- `QuarticShift.Density.collision` · line 1096 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.collision {p : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p) :
  ↑(QuarticShift.Density.W p) ^ 4 - ↑x ^ 4 = 9 * ↑(QuarticShift.Density.G p) * QuarticShift.Density.linearPart p
```

- `QuarticShift.Density.collisionLine` · line 1109 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.collisionLine {p q : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p)
  (hq : QuarticShift.Density.Fits M x q) (hg : 0 < QuarticShift.Density.G p)
  (hw : QuarticShift.Density.W p = QuarticShift.Density.W q) (hgg : QuarticShift.Density.G p = QuarticShift.Density.G q)
  (ha : QuarticShift.Density.A p = QuarticShift.Density.A q)
  (hb : QuarticShift.Density.B p = QuarticShift.Density.B q) :
  QuarticShift.Density.A p * (2 * ↑(QuarticShift.Density.U p) - 2 * ↑(QuarticShift.Density.U q)) +
      QuarticShift.Density.B p * (4 * ↑(QuarticShift.Density.V p) - 4 * ↑(QuarticShift.Density.V q)) =
    0
```

- `QuarticShift.Density.extPair` · line 1123 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Density.extPair {p q : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p)
  (hq : QuarticShift.Density.Fits M x q) (hw : QuarticShift.Density.W p = QuarticShift.Density.W q)
  (hgg : QuarticShift.Density.G p = QuarticShift.Density.G q) (ha : QuarticShift.Density.A p = QuarticShift.Density.A q)
  (hb : QuarticShift.Density.B p = QuarticShift.Density.B q) (hu : QuarticShift.Density.U p = QuarticShift.Density.U q)
  (hv : QuarticShift.Density.V p = QuarticShift.Density.V q) : p = q
```

- `QuarticShift.Density.copDiv` · line 1134 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.copDiv {a b s t : ℤ} (hc : a.natAbs.Coprime b.natAbs) (h : a * s + b * t = 0) : ↑a.natAbs ∣ t
```

- `QuarticShift.Density.divEqual` · line 1143 · unverified · axioms `propext`

```lean
QuarticShift.Density.divEqual {a b h : ℕ} (hd : ↑h ∣ ↑a - ↑b) (he : a / h = b / h) : a = b
```

- `QuarticShift.Density.strip_card` · line 1153 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.strip_card {h : ℕ} (hh : 0 < h) : (QuarticShift.Density.strip h).card ≤ 12 * h
```

- `QuarticShift.Density.strip_mem` · line 1161 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.strip_mem (p : QuarticShift.Density.Pair) :
  (QuarticShift.Density.A p, QuarticShift.Density.B p) ∈ QuarticShift.Density.strip (QuarticShift.Density.height p)
```

- `QuarticShift.Density.slotInj` · line 1169 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.slotInj {p q : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p)
  (hq : QuarticShift.Density.Fits M x q) (hg : 0 < QuarticShift.Density.G p)
  (hw : QuarticShift.Density.W p = QuarticShift.Density.W q) (hgg : QuarticShift.Density.G p = QuarticShift.Density.G q)
  (ha : QuarticShift.Density.A p = QuarticShift.Density.A q) (hb : QuarticShift.Density.B p = QuarticShift.Density.B q)
  (he : QuarticShift.Density.slot p = QuarticShift.Density.slot q) : p = q
```

- `QuarticShift.Density.heightCount` · line 1196 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.heightCount {M x w g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hm : h ≤ M)
  (s : Finset QuarticShift.Density.Pair)
  (hs :
    ∀ p ∈ s,
      QuarticShift.Density.Fits M x p ∧
        QuarticShift.Density.W p = w ∧ QuarticShift.Density.G p = g ∧ QuarticShift.Density.height p = h) :
  s.card ≤ 60 * M
```

- `QuarticShift.Density.fixedCount` · line 1223 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.fixedCount {M x w g : ℕ} (hg : 0 < g) (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.Fits M x p ∧ QuarticShift.Density.W p = w ∧ QuarticShift.Density.G p = g) :
  s.card ≤ M / g * (60 * M)
```

- `QuarticShift.Density.chunkCount` · line 1245 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.chunkCount {H t g x : ℕ} (ht : 0 < t) (htH : t ≤ H) (htg : t ^ 10 ≤ g)
  (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.Valid H x p ∧ QuarticShift.Density.G p = g) :
  s.card ≤ 8 * H / t * (H ^ 2 / t ^ 10 * (60 * H ^ 2))
```

- `QuarticShift.Density.bandCount` · line 1266 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.bandCount {H t x : ℕ} (ht : 0 < t) (htH : t ≤ H) (s : Finset QuarticShift.Density.Pair)
  (hs :
    ∀ p ∈ s,
      QuarticShift.Density.Valid H x p ∧ t ^ 10 ≤ QuarticShift.Density.G p ∧ QuarticShift.Density.G p < (2 * t) ^ 10) :
  s.card * t ≤ 491520 * H ^ 5
```

- `QuarticShift.Density.offCount` · line 1285 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.offCount {H x t : ℕ} (ht : 0 < t) (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.Valid H x p ∧ t ^ 10 ≤ QuarticShift.Density.G p) : s.card * t ≤ 983040 * H ^ 5
```

- `QuarticShift.Density.diagCount` · line 1314 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.diagCount {H x : ℕ} (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.Valid H x p ∧ QuarticShift.Density.G p = 0) : s.card ≤ H ^ 4
```

- `QuarticShift.Density.collisionCount` · line 1343 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.collisionCount {H : ℕ} (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.X p < H ∧ QuarticShift.Density.Valid H (QuarticShift.Density.X p) p) :
  s.card ≤ 983041 * H ^ 6
```

- `QuarticShift.Density.imageSquare` · line 1367 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.imageSquare (s : Finset QuarticShift.Density.Point) :
  s.card ^ 2 ≤
    (Finset.image QuarticShift.Density.F s).card *
      {p ∈ s ×ˢ s | QuarticShift.Density.F p.1 = QuarticShift.Density.F p.2}.card
```

- `QuarticShift.Density.boxLower` · line 1388 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.boxLower (H : ℕ) :
  H ^ 4 ≤ 983041 * (Finset.image QuarticShift.Density.F (QuarticShift.Density.box H)).card
```

- `QuarticShift.Density.boxUpper` · line 1406 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.boxUpper {H : ℕ} {p : QuarticShift.Density.Point} (hp : p ∈ QuarticShift.Density.box H) :
  QuarticShift.Density.F p < 64 * H ^ 4
```

- `QuarticShift.Density.manyDouble` · line 1420 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.manyDouble (H : ℕ) : H ^ 4 ≤ 983041 * {n ∈ Finset.range (64 * H ^ 4) | 1 < a n}.card
```

- `QuarticShift.Progressions.Rcongr` · line 1435 · unverified · axioms `propext`

```lean
QuarticShift.Progressions.Rcongr {m x k v a b c : ℕ} (hx : x ≡ a [MOD m]) (hk : k ≡ b [MOD m]) (hv : v ≡ c [MOD m]) :
  QuarticShift.Progressions.R x k v ≡ QuarticShift.Progressions.R a b c [MOD m]
```

- `QuarticShift.Progressions.primeStart` · line 1443 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.primeStart (p n : ℕ) (hp : Nat.Prime p) :
  ∃ x k v, QuarticShift.Progressions.Regular p n x ∧ QuarticShift.Progressions.R x k v ≡ n [MOD p]
```

- `QuarticShift.Progressions.correction` · line 1478 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.correction {p n x k v : ℕ} (hp : Nat.Prime p) (hr : QuarticShift.Progressions.Regular p n x)
  (h : QuarticShift.Progressions.R x k v ≡ n [MOD p]) (a : ℤ) : ∃ i j, ↑p ∣ a - 2 * ↑k * ↑i - (4 * ↑v + 1) * ↑j
```

- `QuarticShift.Progressions.liftOne` · line 1502 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.liftOne {p n x k v m : ℕ} (hp : Nat.Prime p) (hr : QuarticShift.Progressions.Regular p n x)
  (hd : p ∣ m) (h : QuarticShift.Progressions.R x k v ≡ n [MOD m]) :
  ∃ u w, QuarticShift.Progressions.R x u w ≡ n [MOD m * p]
```

- `QuarticShift.Progressions.primePower` · line 1514 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.primePower (p n e : ℕ) (hp : Nat.Prime p) :
  ∃ x k v, QuarticShift.Progressions.R x k v ≡ n [MOD p ^ e]
```

- `QuarticShift.Progressions.allModuli` · line 1527 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.allModuli (m n : ℕ) (hm : 0 < m) : ∃ x k v, QuarticShift.Progressions.R x k v ≡ n [MOD m]
```

- `QuarticShift.Progressions.rotateDouble` · line 1542 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotateDouble (m x k v : ℕ) (h : 2 * v + 1 < 4 * m * k) :
  1 < a (QuarticShift.Progressions.rotated m x k v)
```

- `QuarticShift.Progressions.rotateMod` · line 1564 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotateMod (m x k v : ℕ) :
  QuarticShift.Progressions.rotated m x k v ≡ QuarticShift.Progressions.R x k v [MOD m]
```

- `QuarticShift.Progressions.rotatedBound` · line 1568 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotatedBound {m x k v : ℕ} (hx : x < m) (hk : k < 2 * m) (hv : v < m) :
  QuarticShift.Progressions.rotated m x k v < 65 * m ^ 4
```

- `QuarticShift.Progressions.residueDouble` · line 1580 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.residueDouble (m n : ℕ) (hm : 0 < m) : ∃ N < 65 * m ^ 4, N ≡ n [MOD m] ∧ 1 < a N
```

- `QuarticShift.Progressions.frequentDouble` · line 1593 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.frequentDouble (m n L : ℕ) (hm : 0 < m) : ∃ N > L, N ≡ n [MOD m] ∧ 1 < a N
```

- `QuarticShift.Sieve.primorialDiv` · line 1616 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) : ∏ p ∈ s, p ^ (n / p) ∣ n.factorial
```

- `QuarticShift.Sieve.logSum` · line 1636 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
  ∑ p ∈ s, ↑(n / p) * Real.log ↑p ≤ ↑n * Real.log ↑n
```

- `QuarticShift.Sieve.sumWeights` · line 1647 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
  (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z ^ 2 ∧ w p * ↑p ≤ 32) : ∑ p ∈ s, w p ≤ 128
```

- `QuarticShift.Sieve.rate_pos` · line 1683 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.rate_pos (p : ℕ) : 0 < QuarticShift.Sieve.rate p
```

- `QuarticShift.Sieve.width_le` · line 1686 · unverified · axioms none

```lean
QuarticShift.Sieve.width_le (p : ℕ) : QuarticShift.Sieve.width p ≤ 8
```

- `QuarticShift.Sieve.width_ge` · line 1687 · unverified · axioms none

```lean
QuarticShift.Sieve.width_ge (p : ℕ) : 4 ≤ QuarticShift.Sieve.width p
```

- `QuarticShift.Sieve.tBound` · line 1697 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : QuarticShift.Sieve.Correct w z s) :
  QuarticShift.Sieve.T w z s ≤ 2 ^ 192
```

- `QuarticShift.Sieve.admissible` · line 1725 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.admissible {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) {p : ℕ}
  (hp : p ∈ s) : w p ≤ 1 / 2 ∧ 3 ≤ QuarticShift.Sieve.rate p * (1 - w p)
```

- `QuarticShift.Sieve.half` · line 1740 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) {p : ℕ}
  (hp : p ∈ s) : w p ≤ 1 / 2
```

- `QuarticShift.Sieve.largeFactor` · line 1743 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.largeFactor (r w : ℝ) (hw : 0 ≤ w) (hr : 3 ≤ r * (1 - w)) : 1 + 2 * w ≤ (1 + r * w) * (1 - w)
```

- `QuarticShift.Sieve.vPos` · line 1746 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) :
  0 < QuarticShift.Sieve.V w s
```

- `QuarticShift.Sieve.tPos` · line 1749 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) :
  0 < QuarticShift.Sieve.T w z s
```

- `QuarticShift.Sieve.compareV` · line 1756 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) :
  QuarticShift.Sieve.V w ({x ∈ s | x ≤ z}) ≤ QuarticShift.Sieve.T w z s * QuarticShift.Sieve.V w s
```

- `QuarticShift.Sieve.restrictApprox` · line 1789 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.restrictApprox {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
  (ha : QuarticShift.Sieve.Approx F w u (insert p P) X D) (hp : p ∉ P) :
  QuarticShift.Sieve.Approx F w ({i ∈ u | F p i = true}) P (X * w p) (D * (↑p * w p))
```

- `QuarticShift.Sieve.siftDiff` · line 1800 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.siftDiff (F : QuarticShift.Sieve.Event) (u P : Finset ℕ) (p : ℕ) :
  ↑(QuarticShift.Sieve.sift F u (insert p P)).card =
    ↑(QuarticShift.Sieve.sift F u P).card - ↑(QuarticShift.Sieve.sift F ({i ∈ u | F p i = true}) P).card
```

- `QuarticShift.Sieve.estimateTwo` · line 1817 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateTwo : QuarticShift.Sieve.Estimate 2
```

- `QuarticShift.Sieve.estimateSmall` · line 1836 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : QuarticShift.Sieve.Estimate b)
  {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : QuarticShift.Sieve.Correct w b P) {k : ℕ}
  {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + k) ≤ X)
  (ha : QuarticShift.Sieve.Approx F w u P X D) :
  2 ^ k * |↑(QuarticShift.Sieve.sift F u P).card - X * QuarticShift.Sieve.V w P| ≤ X * QuarticShift.Sieve.V w P
```

- `QuarticShift.Sieve.estimateStart` · line 1857 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : QuarticShift.Sieve.Estimate b)
  {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : QuarticShift.Sieve.Correct w (b ^ 2) P) {u : Finset ℕ}
  {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + 0) ≤ X) (ha : QuarticShift.Sieve.Approx F w u P X D) :
  2 ^ 0 * |↑(QuarticShift.Sieve.sift F u P).card - X * QuarticShift.Sieve.V w P| ≤
    2 * QuarticShift.Sieve.T w (b ^ 2) P * (X * QuarticShift.Sieve.V w P)
```

- `QuarticShift.Sieve.combine` · line 1894 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combine {r x y X T w V : ℝ} {k : ℕ} (h1 : 2 ^ (k + 1) * |x - X * V| ≤ 2 * T * (X * V))
  (h2 : 2 ^ k * |y - X * w * V| ≤ 2 * T * (X * w * V)) (hw : 0 ≤ w) (hl : 3 ≤ r * (1 - w)) :
  2 ^ (k + 1) * |x - y - X * ((1 - w) * V)| ≤ 2 * ((1 + r * w) * T) * (X * ((1 - w) * V))
```

- `QuarticShift.Sieve.estimateStep` · line 1908 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : QuarticShift.Sieve.Estimate b) :
  QuarticShift.Sieve.Estimate (b ^ 2)
```

- `QuarticShift.Sieve.ceiling` · line 1957 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b ^ 2 ∧ QuarticShift.Sieve.Estimate b
```

- `QuarticShift.Sieve.positive` · line 1977 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.positive {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ} (hz : 2 ≤ Z)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p * ↑p ≤ ↑(QuarticShift.Sieve.width p)) (hx : Z ^ 800 ≤ X)
  (ha : QuarticShift.Sieve.Approx F w u P (↑X) 1) : (QuarticShift.Sieve.sift F u P).Nonempty
```

- `QuarticShift.Sieve.combineCongr` · line 1998 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h : ∀ p ∈ s, x ≡ a [MOD p]) :
  x ≡ a [MOD ∏ p ∈ s, p]
```

- `QuarticShift.Sieve.residueError` · line 2012 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.residueError (N m a : ℕ) (hm : 0 < m) : |↑{x ∈ Finset.range N | x ≡ a [MOD m]}.card - ↑N / ↑m| ≤ 1
```

- `QuarticShift.Sieve.tupleError` · line 2062 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p) (t : (p : ℕ) → p ∈ Q → ZMod p) :
  |↑{i ∈ Finset.range N | QuarticShift.Sieve.tuple Q i = t}.card - ↑N / ↑(∏ p ∈ Q, p)| ≤ 1
```

- `QuarticShift.Sieve.approximation` · line 2093 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.approximation (A : QuarticShift.Sieve.Residues) (N : ℕ) (P : Finset ℕ) (hs : ∀ p ∈ P, Nat.Prime p) :
  QuarticShift.Sieve.Approx (QuarticShift.Sieve.event A) (QuarticShift.Sieve.weight A) (Finset.range N) P (↑N) 1
```

- `QuarticShift.Sieve.avoidSet` · line 2117 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidSet {P : Finset ℕ} {Z N : ℕ} (A : QuarticShift.Sieve.Residues) (hz : 2 ≤ Z) (hN : Z ^ 800 ≤ N)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ QuarticShift.Sieve.width p) : ∃ i < N, ∀ p ∈ P, ↑i ∉ A p
```

- `QuarticShift.Sieve.quarticCard` · line 2139 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (QuarticShift.Sieve.quarticSet n a p).card ≤ 4
```

- `QuarticShift.Sieve.quarticMem` · line 2145 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p) (he : n = (a + 385 * i) ^ 4 + r)
  (hd : p ∣ 8 * r + 1) : ↑i ∈ QuarticShift.Sieve.quarticSet n a p
```

- `QuarticShift.Sieve.roughProgression` · line 2166 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
  ∃ i < Z ^ 800, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8 * r + 1
```

- `QuarticShift.Sieve.relative` · line 2182 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.relative {A : QuarticShift.Sieve.Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z)
  (hs : QuarticShift.Sieve.Allowed A Z P) (hd : 0 ≤ D) (hx : D * ↑Z ^ 800 ≤ X)
  (ha : QuarticShift.Sieve.Approx (QuarticShift.Sieve.event A) (QuarticShift.Sieve.weight A) u P X D) :
  have M := X * QuarticShift.Sieve.V (QuarticShift.Sieve.weight A) P;
  M ≤ 2 * ↑(QuarticShift.Sieve.sift (QuarticShift.Sieve.event A) u P).card ∧
    ↑(QuarticShift.Sieve.sift (QuarticShift.Sieve.event A) u P).card ≤ 2 * M
```

- `QuarticShift.Sieve.extraCost` · line 2208 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.extraCost {A : QuarticShift.Sieve.Residues} {P : Finset ℕ} {Z q R : ℕ} (hz : 2 ≤ Z)
  (hs : QuarticShift.Sieve.Allowed A Z P) (hq : Nat.Prime q) (hl : Z < q) (hb : (A q).card ≤ R) :
  ↑{i ∈ QuarticShift.Sieve.sift (QuarticShift.Sieve.event A) (Finset.range (Z ^ 801)) P |
          QuarticShift.Sieve.event A q i = true}.card ≤
    2 * ↑R * ↑Z ^ 800 * QuarticShift.Sieve.V (QuarticShift.Sieve.weight A) P
```

- `QuarticShift.Sieve.avoidMore` · line 2252 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidMore {A : QuarticShift.Sieve.Residues} {P E : Finset ℕ} {Z R : ℕ} (hz : 2 ≤ Z)
  (hs : QuarticShift.Sieve.Allowed A Z P) (hE : ∀ p ∈ E, Nat.Prime p ∧ Z < p ∧ (A p).card ≤ R)
  (hsize : 4 * R * E.card < Z) : ∃ i < Z ^ 801, ∀ p ∈ P ∪ E, ↑i ∉ A p
```

- `QuarticShift.Sieve.roughExtra` · line 2301 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ) (hE : 16 * E.card < Z) :
  ∃ i < Z ^ 801, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z ∨ p ∈ E → ¬p ∣ 8 * r + 1
```

- `QuarticShift.Sieve.fiveTable` · line 2334 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.fiveTable (t : ZMod 125) :
  have u := QuarticShift.Sieve.fiveTrial t;
  have A := 8 * (t - u ^ 4) + 1;
  have B := 6 * (t - u ^ 4) + 1;
  (A.val % 5 ≠ 0 ∨ A.val = 25) ∧ B.val % 5 ≠ 0
```

- `QuarticShift.Sieve.atFive` · line 2340 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.atFive (n : ℕ) : ∃ i, QuarticShift.Sieve.LocalChoice n 125 i
```

- `QuarticShift.Sieve.atSeven` · line 2373 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.atSeven (n : ℕ) : ∃ i, QuarticShift.Sieve.LocalChoice n 7 i
```

- `QuarticShift.Sieve.atOther` · line 2402 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.atOther {p : ℕ} [NeZero p] (h : QuarticShift.Sieve.Pass p) (h7 : p ≠ 7) (h125 : p ≠ 125) (n : ℕ) :
  ∃ i, QuarticShift.Sieve.LocalChoice n p i
```

- `QuarticShift.Sieve.baseChoice` · line 2432 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.baseChoice (n p : ℕ) (hp : p ∈ QuarticShift.Sieve.baseSet) :
  ∃ i, QuarticShift.Sieve.LocalChoice n p i
```

- `QuarticShift.Sieve.stepProd` · line 2439 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stepProd : QuarticShift.Sieve.step = ∏ p ∈ QuarticShift.Sieve.baseSet, p
```

- `QuarticShift.Sieve.stepNZ` · line 2441 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stepNZ {p : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p) : ↑QuarticShift.Sieve.step ≠ 0
```

- `QuarticShift.Sieve.baseProg` · line 2457 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.baseProg (n : ℕ) :
  ∃ a < QuarticShift.Sieve.step,
    ∀ (x r : ℕ), n = x ^ 4 + r → x ≡ a [MOD QuarticShift.Sieve.step] → QuarticShift.Sieve.Base n r
```

- `QuarticShift.Sieve.quarticSize` · line 2495 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticSize (n a c p : ℕ) (hp : Nat.Prime p) : (QuarticShift.Sieve.quartic n a c p).card ≤ 4
```

- `QuarticShift.Sieve.quarticContains` · line 2501 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticContains {n a p i r c : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p) (hc : c = 6 ∨ c = 8)
  (he : n = (a + QuarticShift.Sieve.step * i) ^ 4 + r) (hd : p ∣ c * r + 1) : ↑i ∈ QuarticShift.Sieve.quartic n a c p
```

- `QuarticShift.Sieve.bothSize` · line 2519 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.bothSize (n a p : ℕ) (hp : Nat.Prime p) : (QuarticShift.Sieve.bothSets n a p).card ≤ 8
```

- `QuarticShift.Sieve.roughBoth` · line 2522 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughBoth {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) (E : Finset ℕ) (hE : 32 * E.card < Z) :
  ∃ i < Z ^ 801,
    ∀ (r : ℕ),
      n = (a + QuarticShift.Sieve.step * i) ^ 4 + r →
        ∀ (p : ℕ), Nat.Prime p → 41 ≤ p → p ≤ Z ∨ p ∈ E → ¬p ∣ 8 * r + 1 ∧ ¬p ∣ 6 * r + 1
```

- `QuarticShift.Sieve.pairedSelection` · line 2548 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.pairedSelection {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + QuarticShift.Sieve.step * Z ^ 801) ^ 4 ≤ n)
  (E : Finset ℕ) (hE : 32 * E.card < Z) :
  ∃ x r,
    L ≤ x ∧
      x < L + QuarticShift.Sieve.step * Z ^ 801 ∧
        n = x ^ 4 + r ∧
          QuarticShift.Sieve.Base n r ∧
            ∀ (p : ℕ), QuarticShift.Bad 2 (8 * r + 1) p ∨ QuarticShift.Bad 3 (6 * r + 1) p → Z < p ∧ p ∉ E
```

- `QuarticShift.Sieve.nineteen` · line 2583 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.nineteen (n : ℕ) :
  ∃ x z, x < 19 ∧ z < 19 ∧ x ≠ z ∧ ∀ (i r : ℕ), i = x ∨ i = z → n = i ^ 4 + r → ¬IsSquare r ∧ ¬IsSquare (24 * r + 1)
```

- `QuarticShift.Sieve.jointFromBase` · line 2613 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.jointFromBase {Z x n r : ℕ} (hl : n < (2 * QuarticShift.Sieve.step * (Z + 1) ^ 801) ^ 4)
  (he : n = x ^ 4 + r) (hb : QuarticShift.Sieve.Base n r)
  (h : ∀ (p : ℕ), QuarticShift.Bad 2 (8 * r + 1) p ∨ QuarticShift.Bad 3 (6 * r + 1) p → Z < p) :
  QuarticShift.Sieve.Joint n x
```

- `QuarticShift.Sieve.twoJoint` · line 2630 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.twoJoint (n : ℕ) (hn : 1048576 ≤ n) :
  ∃ x z, x ≠ z ∧ QuarticShift.Sieve.Joint n x ∧ QuarticShift.Sieve.Joint n z
```

- `QuarticShift.Sieve.memFlaws` · line 2662 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.memFlaws {p d m : ℕ} : p ∈ QuarticShift.Sieve.flaws d m ↔ QuarticShift.Bad d m p
```

- `QuarticShift.Sieve.cardDefects` · line 2668 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.cardDefects (d m : ℕ) : (QuarticShift.Sieve.flaws d m).card ≤ QuarticShift.Sieve.defects d m
```

- `QuarticShift.Sieve.defectsBound` · line 2675 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.defectsBound {d m K : ℕ} (hm : 0 < m) (hh : ∀ (p : ℕ), QuarticShift.Bad d m p → m < p ^ K) :
  QuarticShift.Sieve.defects d m < K ∨ K = 0
```

- `QuarticShift.Sieve.stripFlaws` · line 2698 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stripFlaws {d m : ℕ} (hd0 : d = 2 ∨ d = 3) (hm : m % 2 = 1) :
  ∃ a b, m = (∏ p ∈ QuarticShift.Sieve.flaws d m, p) * (a ^ 2 + d * b ^ 2)
```

- `QuarticShift.Sieve.factorsParity` · line 2735 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.factorsParity (d m : ℕ) :
  QuarticShift.Sieve.defects d m % 2 = (QuarticShift.Sieve.flaws d m).card % 2
```

- `QuarticShift.Sieve.even2` · line 2748 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.even2 (r : ℕ) : (QuarticShift.Sieve.flaws 2 (8 * r + 1)).card % 2 = 0
```

- `QuarticShift.Sieve.bad3residue` · line 2773 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.bad3residue {r p : ℕ} (hp : QuarticShift.Bad 3 (6 * r + 1) p) : p % 3 = 2
```

- `QuarticShift.Sieve.even3` · line 2779 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.even3 (r : ℕ) : (QuarticShift.Sieve.flaws 3 (6 * r + 1)).card % 2 = 0
```

- `QuarticShift.Sieve.separate` · line 2799 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.separate (r : ℕ) :
  Disjoint (QuarticShift.Sieve.flaws 2 (8 * r + 1)) (QuarticShift.Sieve.flaws 3 (6 * r + 1))
```

- `QuarticShift.Sieve.zeroFlaws` · line 2808 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.zeroFlaws {m d : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1)
  (h : (QuarticShift.Sieve.flaws d m).card = 0) : QuarticShift.LocalNorm d m
```

- `QuarticShift.Sieve.sevenClear` · line 2817 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.sevenClear {r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : QuarticShift.LocalNorm 3 (6 * r + 1)) :
  QuarticShift.LocalNorm 3 m
```

- `QuarticShift.Sieve.narrowJoint` · line 2839 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.narrowJoint {n x : ℕ} (hx : QuarticShift.Sieve.Joint n x) :
  ∃ r,
    QuarticShift.Sieve.Narrow n x r ∧
      ((2 * QuarticShift.Sieve.step) ^ 4 ≤ n → (∃ k, n ≡ k ^ 4 + 1 [MOD 7]) → 7 ∣ 6 * r + 1)
```

- `QuarticShift.Sieve.narrowObstruction` · line 2853 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.narrowObstruction {n : ℕ} (hn : 1048576 ≤ n) (hf : a n ≤ 1) :
  ∃ x r,
    (∀ (y : ℕ), ¬P n x y) ∧
      QuarticShift.Sieve.Narrow n x r ∧
        2 ≤ (QuarticShift.Sieve.flaws 2 (8 * r + 1)).card ∧
          ((2 * QuarticShift.Sieve.step) ^ 4 ≤ n →
            (∃ k, n ≡ k ^ 4 + 1 [MOD 7]) → 2 ≤ (QuarticShift.Sieve.flaws 3 (6 * r + 1)).card)
```

- `QuarticShift.Sieve.stripBlock` · line 2882 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stripBlock {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + 385 * Z ^ 800) ^ 4 ≤ n) :
  ∃ x, L ≤ x ∧ x < L + 385 * Z ^ 800 ∧ QuarticShift.Sieve.Stripped n x Z
```

- `QuarticShift.Sieve.fromStrip` · line 2914 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.fromStrip {Z x n : ℕ} (hl : n < (770 * (Z + 1) ^ 800) ^ 4) (h : QuarticShift.Sieve.Stripped n x Z) :
  QuarticShift.Sieve.Rough n x
```

- `QuarticShift.Sieve.twoRough` · line 2930 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.twoRough (n : ℕ) (hn : 1048576 ≤ n) :
  ∃ x z, x ≠ z ∧ QuarticShift.Sieve.Rough n x ∧ QuarticShift.Sieve.Rough n z
```

- `QuarticShift.Sieve.memTrouble` · line 2958 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.memTrouble {p r : ℕ} : p ∈ QuarticShift.Sieve.trouble r ↔ QuarticShift.Bad 2 (8 * r + 1) p
```

- `QuarticShift.Sieve.cardCost` · line 2964 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.cardCost (r : ℕ) : (QuarticShift.Sieve.trouble r).card ≤ QuarticShift.Sieve.cost r
```

- `QuarticShift.Sieve.costBound` · line 2971 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.costBound {n x r : ℕ} (he : n = x ^ 4 + r)
  (hh : ∀ (p : ℕ), QuarticShift.Bad 2 (8 * r + 1) p → 8 * n + 1 < p ^ 3230) : QuarticShift.Sieve.cost r < 3230
```

- `QuarticShift.Sieve.splitTrouble` · line 2991 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.splitTrouble (r : ℕ) :
  ∃ a b, 8 * r + 1 = (∏ p ∈ QuarticShift.Sieve.trouble r, p) * (a ^ 2 + 2 * b ^ 2)
```

- `QuarticShift.Sieve.selected` · line 3028 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.selected {n Z L : ℕ} (hz : 11 ≤ Z) (hL : (L + 385 * Z ^ 801) ^ 4 ≤ n) (E : Finset ℕ)
  (hE : 16 * E.card < Z) :
  ∃ x r, L ≤ x ∧ x < L + 385 * Z ^ 801 ∧ n = x ^ 4 + r ∧ ¬IsSquare r ∧ ∀ p ∈ QuarticShift.Sieve.trouble r, Z < p ∧ p ∉ E
```

- `QuarticShift.Sieve.gapOfMiss` · line 3060 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.gapOfMiss {n Z x r : ℕ} (hz : 11 ≤ Z) (hhi : n < (770 * (Z + 1) ^ 801) ^ 4) (he : n = x ^ 4 + r)
  (hs : ¬IsSquare r) (hL : ∀ p ∈ QuarticShift.Sieve.trouble r, Z < p) (hf : ¬∃ y, P n x y) :
  QuarticShift.Sieve.Gap n Z r
```

- `QuarticShift.Sieve.newGap` · line 3082 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.newGap {n Z : ℕ} (hz : 11 ≤ Z) (hlo : (770 * Z ^ 801) ^ 4 ≤ n) (hhi : n < (770 * (Z + 1) ^ 801) ^ 4)
  (hf : a n ≤ 1) (E : Finset ℕ) (hE : 16 * E.card < Z) :
  ∃ r, QuarticShift.Sieve.Gap n Z r ∧ Disjoint (QuarticShift.Sieve.trouble r) E
```

- `QuarticShift.Sieve.disjointGaps` · line 3100 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.disjointGaps {n Z : ℕ} (hz : 11 ≤ Z) (hlo : (770 * Z ^ 801) ^ 4 ≤ n)
  (hhi : n < (770 * (Z + 1) ^ 801) ^ 4) (hf : a n ≤ 1) (k : ℕ) (hk : 51680 * k ≤ Z) :
  ∃ s,
    s.card = k ∧
      (∀ r ∈ s, QuarticShift.Sieve.Gap n Z r) ∧
        ∀ r ∈ s, ∀ t ∈ s, r ≠ t → Disjoint (QuarticShift.Sieve.trouble r) (QuarticShift.Sieve.trouble t)
```

- `QuarticShift.Waves.closeTwo` · line 3143 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.closeTwo {s : Finset ℕ} {ε : ℝ} (e : ℕ → ℝ) (hε : 0 < ε) (hL : 2 ≤ s.card)
  (he : ∀ h ∈ s, |e h| ≤ ε) : ∃ i ∈ s, ∃ j ∈ s, i < j ∧ |e j - e i| * ↑s.card ≤ 5 * ε
```

- `QuarticShift.Waves.firstDenom` · line 3174 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.firstDenom {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ Finset.range M) (hε : 0 < ε) (hL : 2 ≤ s.card)
  (he : ∀ h ∈ s, QuarticShift.Waves.Near (↑h * α) ε) :
  ∃ q, 0 < q ∧ q ≤ M ∧ QuarticShift.Waves.Near (↑q * α) (5 * ε / ↑s.card)
```

- `QuarticShift.Waves.minimalGap` · line 3185 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.minimalGap {α T : ℝ} {q i j : ℕ} {a b c : ℤ} (ha : |↑q * α - ↑a| ≤ T)
  (hmin : ∀ (m : ℕ), 0 < m → m < q → ¬QuarticShift.Waves.Near (↑m * α) T) (hij : i < j) (hd : j - i < q)
  (ht : ↑q * b - a * ↑i = ↑q * c - a * ↑j) : False
```

- `QuarticShift.Waves.integerCount` · line 3203 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.integerCount (R : ℝ) (hr : 0 ≤ R) : ↑(Finset.Icc (-⌊R⌋) ⌊R⌋).card ≤ 2 * R + 1
```

- `QuarticShift.Waves.concentration` · line 3212 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.concentration {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ Finset.range M) (hε : 0 < ε)
  (hL : 2 ≤ s.card) (hsize : 32 * ↑M * ε < ↑s.card) (he : ∀ h ∈ s, QuarticShift.Waves.Near (↑h * α) ε) :
  ∃ q, 0 < q ∧ q * s.card ≤ 8 * M ∧ QuarticShift.Waves.Near (↑q * α) (5 * ε / ↑s.card)
```

- `QuarticShift.Waves.phase_add` · line 3278 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_add (x y : ℝ) :
  QuarticShift.Waves.phase (x + y) = QuarticShift.Waves.phase x * QuarticShift.Waves.phase y
```

- `QuarticShift.Waves.phase_norm` · line 3285 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_norm (x : ℝ) : ‖QuarticShift.Waves.phase x‖ = 1
```

- `QuarticShift.Waves.phase_int` · line 3287 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_int (a : ℤ) : QuarticShift.Waves.phase ↑a = 1
```

- `QuarticShift.Waves.phase_neg` · line 3293 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_neg (x : ℝ) : QuarticShift.Waves.phase (-x) = (starRingEnd ℂ) (QuarticShift.Waves.phase x)
```

- `QuarticShift.Waves.phase_sub` · line 3298 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_sub (x y : ℝ) :
  QuarticShift.Waves.phase (x - y) = QuarticShift.Waves.phase x * (starRingEnd ℂ) (QuarticShift.Waves.phase y)
```

- `QuarticShift.Waves.waveBound` · line 3301 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.waveBound (P : ℕ → ℝ) (N : ℕ) : ‖QuarticShift.Waves.wave P N‖ ≤ ↑N
```

- `QuarticShift.Waves.phaseLower` · line 3305 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseLower (x : ℝ) : 4 * |x - ↑(round x)| ≤ ‖QuarticShift.Waves.phase x - 1‖
```

- `QuarticShift.Waves.linearBound` · line 3323 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.linearBound {P : ℕ → ℝ} {α β : ℝ} (h : ∀ (i : ℕ), P i = α * ↑i + β) (N : ℕ) :
  ‖QuarticShift.Waves.wave P N‖ * |α - ↑(round α)| ≤ 1
```

- `QuarticShift.Waves.triangleSum` · line 3343 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.triangleSum (P : ℕ → ℝ) (N : ℕ) :
  ‖QuarticShift.Waves.wave P N‖ ^ 2 ≤
    2 * ∑ h ∈ Finset.range N, ‖QuarticShift.Waves.wave (QuarticShift.Waves.delta P h) (N - h)‖
```

- `QuarticShift.Waves.scale_pos` · line 3391 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.scale_pos {M : ℕ} (hM : 0 < M) (i : ℕ) : 0 < QuarticShift.Waves.scale M i
```

- `QuarticShift.Waves.levelBound` · line 3395 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.levelBound (F : ℕ → ℝ) {M N : ℕ} (hM : 0 < M) (hf : ∀ (h : ℕ), F h ≤ ↑M) (J : ℕ) :
  ∑ h ∈ Finset.range N, F h ≤
    ↑N * QuarticShift.Waves.scale M J +
      ∑ j ∈ Finset.range J, ↑(QuarticShift.Waves.level F N M j).card * QuarticShift.Waves.scale M j
```

- `QuarticShift.Waves.largeLevel` · line 3414 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.largeLevel {P : ℕ → ℝ} {N M K J : ℕ} (hN : N ≤ M) (hM : 0 < M) (hk : 0 < K) (hJ : 4 * K ^ 2 ≤ 2 ^ J)
  (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave P N‖) :
  have F := fun i => ‖QuarticShift.Waves.wave (QuarticShift.Waves.delta P i) (N - i)‖;
  ∃ i < J, M * 2 ^ i ≤ 4 * J * K ^ 2 * (QuarticShift.Waves.level F N M i).card
```

- `QuarticShift.Waves.Near.mono` · line 3462 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.Near.mono {x t r : ℝ} (h : QuarticShift.Waves.Near x t) (ht : t ≤ r) : QuarticShift.Waves.Near x r
```

- `QuarticShift.Waves.quadraticInverse` · line 3466 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticInverse {P : ℕ → ℝ} {N M K J : ℕ} {α β γ : ℝ}
  (hp : ∀ (i : ℕ), P i = α * ↑i ^ 2 + β * ↑i + γ) (hN : N ≤ M) (hk : 0 < K) (hJ : 4 * K ^ 2 ≤ 2 ^ J)
  (hM : 256 * J * K ^ 2 < M) (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave P N‖) :
  QuarticShift.Waves.Arc α M 2 (256 * J * K ^ 2)
```

- `QuarticShift.Waves.commonDenom` · line 3526 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.commonDenom {D : ℕ} (hD : 0 < D) (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ h ∈ s, 0 < f h ∧ f h ≤ D) :
  ∃ q, 0 < q ∧ q ≤ D ∧ s.card ≤ D * {h ∈ s | f h = q}.card
```

- `QuarticShift.Waves.liftArc` · line 3540 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.liftArc {α : ℝ} {B D M d : ℕ} (hD : 0 < D) (hd : 0 < d) (hM : QuarticShift.Waves.boost B D < M)
  {s : Finset ℕ} (hs : s ⊆ Finset.range M) (hc : M ≤ B * s.card) (ha : ∀ h ∈ s, QuarticShift.Waves.Arc (↑h * α) M d D) :
  QuarticShift.Waves.Arc α M (d + 1) (QuarticShift.Waves.boost B D)
```

- `QuarticShift.Waves.manyDiff` · line 3579 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.manyDiff {P : ℕ → ℝ} {N M K : ℕ} (hN : N ≤ M) (hm : 0 < M)
  (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave P N‖) :
  ∃ s ⊆ Finset.range M,
    M ≤ 4 * K ^ 2 * s.card ∧
      ∀ i ∈ s, ↑M ≤ ↑(4 * K ^ 2) * ‖QuarticShift.Waves.wave (QuarticShift.Waves.delta P i) (N - i)‖
```

- `QuarticShift.Waves.boost_ge` · line 3609 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.boost_ge {B : ℕ} (hB : 0 < B) (D : ℕ) : D ≤ QuarticShift.Waves.boost B D
```

- `QuarticShift.Waves.quarticInverse` · line 3618 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticInverse {M K J : ℕ} {α : ℝ} (hk : 0 < K) (hj : 0 < J)
  (hJ : 4 * (4 * (4 * K ^ 2) ^ 2) ^ 2 ≤ 2 ^ J) (hM : QuarticShift.Waves.quarticScale K J < M)
  (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave (fun i => α * ↑i ^ 4) M‖) :
  QuarticShift.Waves.Arc α M 4 (12 * QuarticShift.Waves.quarticScale K J)
```

- `QuarticShift.Waves.arcPiece` · line 3657 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.arcPiece {W q D : ℕ} (hq : 0 < q) (hD : q ≤ D) (hW : 8 * D < W) :
  {b ∈ Finset.range W | QuarticShift.Waves.Near (↑q * QuarticShift.Waves.freq W b) (8 * ↑D / ↑W)}.card ≤ 38 * D
```

- `QuarticShift.Waves.arcCount` · line 3710 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.arcCount {W M d D : ℕ} (hW : W = 8 * M ^ d) :
  {b ∈ Finset.range W | QuarticShift.Waves.Arc (QuarticShift.Waves.freq W b) M d D}.card ≤ 38 * D ^ 2
```

- `QuarticShift.Waves.amp_mem` · line 3731 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.amp_mem (P : ℕ → ℝ) {M : ℕ} (hm : 0 < M) : QuarticShift.Waves.amp P M ∈ Set.Icc 0 1
```

- `QuarticShift.Waves.amp_big` · line 3734 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.amp_big {P : ℕ → ℝ} {M j : ℕ} (hm : 0 < M) (h : 1 / 2 ^ j ≤ QuarticShift.Waves.amp P M) :
  ↑M ≤ ↑(2 ^ j) * ‖QuarticShift.Waves.wave P M‖
```

- `QuarticShift.Waves.scaleSmall` · line 3741 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Waves.scaleSmall (j : ℕ) :
  12 * QuarticShift.Waves.quarticScale (2 ^ j) (14 + 8 * j) ≤ QuarticShift.Waves.rad j
```

- `QuarticShift.Waves.qlevel` · line 3752 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Waves.qlevel (j : ℕ) : 4 * (4 * (4 * (2 ^ j) ^ 2) ^ 2) ^ 2 ≤ 2 ^ (14 + 8 * j)
```

- `QuarticShift.Waves.Arc.increase` · line 3760 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.Arc.increase {α : ℝ} {M d D E : ℕ} (h : QuarticShift.Waves.Arc α M d D) (hle : D ≤ E) :
  QuarticShift.Waves.Arc α M d E
```

- `QuarticShift.Waves.quarticArc` · line 3765 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticArc {H W b j : ℕ} (hH : QuarticShift.Waves.rad j < H)
  (h : 1 / 2 ^ j ≤ QuarticShift.Waves.Xamp H W b) :
  QuarticShift.Waves.Arc (QuarticShift.Waves.freq W b) H 4 (QuarticShift.Waves.rad j)
```

- `QuarticShift.Waves.quarticCount` · line 3772 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticCount {H W : ℕ} (hW : W = 8 * H ^ 4) (j : ℕ) :
  {b ∈ Finset.range W | 1 / 2 ^ j ≤ QuarticShift.Waves.Xamp H W b}.card ≤ 2 ^ (1000 * (j + 1))
```

- `QuarticShift.Waves.quadraticArc` · line 3790 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticArc {c l M W b j : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 2) (hM : QuarticShift.Waves.qrad j < M)
  (h : 1 / 2 ^ j ≤ QuarticShift.Waves.Qamp c l M W b) :
  QuarticShift.Waves.Arc (QuarticShift.Waves.freq W b) M 2 (2 * QuarticShift.Waves.qrad j)
```

- `QuarticShift.Waves.quadraticCount` · line 3803 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticCount {M W c : ℕ} (hW : W = 8 * M ^ 2) (hc : 1 ≤ c) (hc' : c ≤ 2) (l j : ℕ) :
  {b ∈ Finset.range W | 1 / 2 ^ j ≤ QuarticShift.Waves.Qamp c l M W b}.card ≤ 2 ^ 26 * (j + 1) ^ 2 * (2 ^ j) ^ 4
```

- `QuarticShift.Waves.layerMajor` · line 3821 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.layerMajor (F : ℕ → ℝ) {s : Finset ℕ} (hF : ∀ b ∈ s, 0 ≤ F b ∧ F b ≤ 1) (J m : ℕ) :
  ∑ b ∈ s, F b ^ m ≤
    ↑s.card * (1 / 2 ^ J) ^ m + ∑ i ∈ Finset.range J, ↑{b ∈ s | 1 / 2 ^ (i + 1) ≤ F b}.card * (1 / 2 ^ i) ^ m
```

- `QuarticShift.Waves.fourthCancel` · line 3841 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourthCancel {i J : ℕ} (hi : ↑i + 1 ≤ ↑J) :
  ↑(2 ^ 26 * (i + 1 + 1) ^ 2 * (2 ^ (i + 1)) ^ 4) * (1 / 2 ^ i) ^ 4 ≤ 2 ^ 30 * (↑J + 1) ^ 2
```

- `QuarticShift.Waves.fourConst` · line 3852 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourConst (x : ℝ) (hx : 0 ≤ x) :
  1 + 250 * (x + 1) * (2 ^ 30 * (250 * (x + 1) + 1) ^ 2) ≤ 2 ^ 56 * (x + 1) ^ 3
```

- `QuarticShift.Waves.massConst` · line 3856 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massConst {x t : ℝ} (y z : ℝ) (h1 : 0 ≤ x) (h : x ≤ t) :
  x ^ 2 * y ^ 2 * z ^ 2 ≤ t ^ 2 * (y ^ 4 + z ^ 4)
```

- `QuarticShift.Waves.fourthSmall` · line 3863 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourthSmall {M W c : ℕ} (hM : 0 < M) (hW : W = 8 * M ^ 2) (hc : 1 ≤ c) (hc' : c ≤ 2) (l j : ℕ)
  {s : Finset ℕ} (hs : s ⊆ Finset.range W) (hs' : s.card ≤ 2 ^ (1000 * (j + 1))) :
  ∑ b ∈ s, QuarticShift.Waves.Qamp c l M W b ^ 4 ≤ 2 ^ 56 * (↑j + 1) ^ 3
```

- `QuarticShift.Waves.polyScale` · line 3886 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.polyScale (j : ℕ) : (↑j + 1 + 1) ^ 3 ≤ 32 * 2 ^ j
```

- `QuarticShift.Waves.massNonneg` · line 3900 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massNonneg (H W b : ℕ) : 0 ≤ QuarticShift.Waves.mass H W b
```

- `QuarticShift.Waves.massBand` · line 3903 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massBand {H W j : ℕ} {s : Finset ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) (hs : s ⊆ Finset.range W)
  (hx : ∀ b ∈ s, QuarticShift.Waves.Xamp H W b ≤ 1 / 2 ^ j)
  (hl : ∀ b ∈ s, 1 / 2 ^ (j + 1) ≤ QuarticShift.Waves.Xamp H W b) :
  ∑ b ∈ s, QuarticShift.Waves.mass H W b ≤ 2 ^ 62 / 2 ^ j
```

- `QuarticShift.Waves.massLe` · line 3927 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massLe {H W b : ℕ} (hH : 0 < H) : QuarticShift.Waves.mass H W b ≤ QuarticShift.Waves.Xamp H W b ^ 2
```

- `QuarticShift.Waves.massTail` · line 3935 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massTail {H W : ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) (j : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range W)
  (hx : ∀ b ∈ s, QuarticShift.Waves.Xamp H W b ≤ 1 / 2 ^ j) : ∑ b ∈ s, QuarticShift.Waves.mass H W b ≤ 2 ^ 63 / 2 ^ j
```

- `QuarticShift.Waves.massTotal` · line 3968 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massTotal {H W : ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) :
  ∑ b ∈ Finset.range W, QuarticShift.Waves.mass H W b ≤ 2 ^ 63
```

- `QuarticShift.Waves.phaseSmall` · line 3979 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseSmall {t H W b j : ℕ} (hH : QuarticShift.Waves.rad j < H)
  (ht : QuarticShift.Waves.ShiftOK H j t) (hb : 1 / 2 ^ j ≤ QuarticShift.Waves.Xamp H W b) :
  ‖QuarticShift.Waves.phase (↑t * QuarticShift.Waves.freq W b) - 1‖ ≤ 1 / 2 ^ j
```

- `QuarticShift.Waves.shiftBound` · line 4002 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.shiftBound {H W j t : ℕ} (hH : QuarticShift.Waves.rad j < H) (hW : W = 8 * H ^ 4)
  (ht : QuarticShift.Waves.ShiftOK H j t) : ∑ b ∈ Finset.range W, QuarticShift.Waves.shiftCost H W t b ≤ 2 ^ 66 / 2 ^ j
```

- `QuarticShift.Waves.phaseScale` · line 4032 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseScale (x : ℝ) (n : ℕ) : QuarticShift.Waves.phase (↑n * x) = QuarticShift.Waves.phase x ^ n
```

- `QuarticShift.Waves.nontrivial` · line 4039 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.nontrivial {x : ℝ} (hx : -1 < x) (hx' : x < 1) (hx0 : x ≠ 0) : QuarticShift.Waves.phase x ≠ 1
```

- `QuarticShift.Waves.gridChar` · line 4050 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.gridChar {W i j : ℕ} (hi : i < W) (hj : j < W) :
  ∑ b ∈ Finset.range W, QuarticShift.Waves.phase ((↑i - ↑j) * QuarticShift.Waves.freq W b) = if i = j then ↑W else 0
```

- `QuarticShift.Waves.specParseval` · line 4077 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.specParseval {s : Finset ℕ} {W : ℕ} (hs : s ⊆ Finset.range W) :
  ∑ b ∈ Finset.range W, ‖QuarticShift.Waves.spec s W b‖ ^ 2 = ↑W * ↑s.card
```

- `QuarticShift.Waves.seriesFactor` · line 4102 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.seriesFactor (H W b : ℕ) :
  QuarticShift.Waves.series H W b =
    QuarticShift.Waves.wave (fun i => QuarticShift.Waves.freq W b * ↑i ^ 4) H *
        QuarticShift.Waves.wave
          (fun i => 1 * QuarticShift.Waves.freq W b * ↑i ^ 2 + 0 * QuarticShift.Waves.freq W b * ↑i) (H ^ 2) *
      QuarticShift.Waves.wave (fun i => 2 * QuarticShift.Waves.freq W b * ↑i ^ 2 + 1 * QuarticShift.Waves.freq W b * ↑i)
        (H ^ 2)
```

- `QuarticShift.Waves.seriesNorm` · line 4120 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.seriesNorm {H : ℕ} (hH : 0 < H) (W b : ℕ) :
  ‖QuarticShift.Waves.series H W b‖ ^ 2 = ↑H ^ 10 * QuarticShift.Waves.mass H W b
```

- `QuarticShift.Waves.valueBound` · line 4127 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.valueBound {H : ℕ} {p : ℕ × ℕ × ℕ} (h : p ∈ QuarticShift.Waves.triples H) :
  QuarticShift.Waves.value p < 5 * H ^ 4
```

- `QuarticShift.Waves.visitsEq` · line 4142 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsEq {s : Finset ℕ} {H W t : ℕ} (hW : W = 8 * H ^ 4) (ht : t ≤ H ^ 4) (hs : s ⊆ Finset.range W) :
  ↑(QuarticShift.Waves.visits H t s) * ↑W =
    ∑ b ∈ Finset.range W,
      QuarticShift.Waves.phase (↑t * QuarticShift.Waves.freq W b) * QuarticShift.Waves.series H W b *
        (starRingEnd ℂ) (QuarticShift.Waves.spec s W b)
```

- `QuarticShift.Waves.visitsDiff` · line 4171 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsDiff {s : Finset ℕ} {H W t : ℕ} (hW : W = 8 * H ^ 4) (ht : t ≤ H ^ 4)
  (hs : s ⊆ Finset.range W) :
  (↑(QuarticShift.Waves.visits H t s) - ↑(QuarticShift.Waves.visits H 0 s)) * ↑W =
    ∑ b ∈ Finset.range W,
      (QuarticShift.Waves.phase (↑t * QuarticShift.Waves.freq W b) - 1) * QuarticShift.Waves.series H W b *
        (starRingEnd ℂ) (QuarticShift.Waves.spec s W b)
```

- `QuarticShift.Waves.shiftSize` · line 4180 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.shiftSize {H j t : ℕ} (ht : QuarticShift.Waves.ShiftOK H j t) : t ≤ H ^ 4
```

- `QuarticShift.Waves.visitsBound` · line 4183 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsBound {s : Finset ℕ} {H W j t : ℕ} (hH : QuarticShift.Waves.rad j < H) (hW : W = 8 * H ^ 4)
  (ht : QuarticShift.Waves.ShiftOK H j t) (hs : s ⊆ Finset.range W) :
  (↑(QuarticShift.Waves.visits H t s) - ↑(QuarticShift.Waves.visits H 0 s)) ^ 2 ≤ ↑H ^ 10 * (2 ^ 66 / 2 ^ j)
```

- `QuarticShift.Counts.coordBound` · line 4228 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.coordBound {a : ℤ} {m : ℕ} (h : a ^ 2 ≤ ↑m) : a ∈ Finset.Icc (-↑m) ↑m
```

- `QuarticShift.Counts.memPts` · line 4241 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPts {d m : ℕ} (hd : 0 < d) {z : QuarticShift.Counts.Pt} :
  z ∈ QuarticShift.Counts.pts d m ↔ z.1 ^ 2 + ↑d * z.2 ^ 2 = ↑m
```

- `QuarticShift.Counts.rotNorm` · line 4253 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotNorm {d p : ℕ} {u v : ℤ} (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (z : QuarticShift.Counts.Pt) :
  (QuarticShift.Counts.rot d u v z).1 ^ 2 + ↑d * (QuarticShift.Counts.rot d u v z).2 ^ 2 = ↑p * (z.1 ^ 2 + ↑d * z.2 ^ 2)
```

- `QuarticShift.Counts.rotRot` · line 4257 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotRot {d p : ℕ} {u v : ℤ} (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (z : QuarticShift.Counts.Pt) :
  QuarticShift.Counts.rot d u (-v) (QuarticShift.Counts.rot d u v z) = QuarticShift.Counts.dil p z
```

- `QuarticShift.Counts.dilInj` · line 4261 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.dilInj {p : ℕ} (hp : 0 < p) : Function.Injective (QuarticShift.Counts.dil p)
```

- `QuarticShift.Counts.rotInj` · line 4267 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotInj {d p : ℕ} {u v : ℤ} (hp : 0 < p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p) :
  Function.Injective (QuarticShift.Counts.rot d u v)
```

- `QuarticShift.Counts.unscale` · line 4273 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.unscale {d p m : ℕ} {z : QuarticShift.Counts.Pt} (hd : 0 < d) (hp : 0 < p)
  (hz : z ∈ QuarticShift.Counts.pts d (p * m)) (h : ↑p ∣ z.1 ∧ ↑p ∣ z.2) :
  ∃ k, m = p * k ∧ z ∈ Finset.image (QuarticShift.Counts.dil p) (QuarticShift.Counts.pts d k)
```

- `QuarticShift.Counts.memRot` · line 4287 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memRot {d p m : ℕ} {u v : ℤ} (hd : 0 < d) (hp : 0 < p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p)
  {z : QuarticShift.Counts.Pt} :
  z ∈ Finset.image (QuarticShift.Counts.rot d u v) (QuarticShift.Counts.pts d m) ↔
    z ∈ QuarticShift.Counts.pts d (p * m) ∧
      ↑p ∣ (QuarticShift.Counts.rot d u (-v) z).1 ∧ ↑p ∣ (QuarticShift.Counts.rot d u (-v) z).2
```

- `QuarticShift.Counts.splitData` · line 4309 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.splitData {d p : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hr : IsSquare (-↑d)) : ∃ u v, u ^ 2 + ↑d * v ^ 2 = ↑p ∧ ↑u ≠ 0
```

- `QuarticShift.Counts.redEq` · line 4326 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.redEq {d p m : ℕ} {z : QuarticShift.Counts.Pt} (hd : 0 < d)
  (hz : z ∈ QuarticShift.Counts.pts d (p * m)) : ↑z.1 ^ 2 + ↑d * ↑z.2 ^ 2 = 0
```

- `QuarticShift.Counts.preimage` · line 4332 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.preimage {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (hu : ↑u ≠ 0)
  (z : QuarticShift.Counts.Pt) (he : ↑u * ↑z.1 + ↑d * ↑v * ↑z.2 = 0) :
  QuarticShift.Counts.divBoth p (QuarticShift.Counts.rot d u (-v) z)
```

- `QuarticShift.Counts.unionRot` · line 4346 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.unionRot {d p : ℕ} {u v : ℤ} (hd : 0 < d) (hp : Nat.Prime p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p)
  (hu : ↑u ≠ 0) (m : ℕ) :
  Finset.image (QuarticShift.Counts.rot d u v) (QuarticShift.Counts.pts d m) ∪
      Finset.image (QuarticShift.Counts.rot d u (-v)) (QuarticShift.Counts.pts d m) =
    QuarticShift.Counts.pts d (p * m)
```

- `QuarticShift.Counts.rotBoth` · line 4366 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotBoth {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (ho : p ≠ 2) (hu : ↑u ≠ 0)
  (z : QuarticShift.Counts.Pt) :
  QuarticShift.Counts.divBoth p (QuarticShift.Counts.rot d u (-v) z) ∧
      QuarticShift.Counts.divBoth p (QuarticShift.Counts.rot d u (- -v) z) ↔
    QuarticShift.Counts.divBoth p z
```

- `QuarticShift.Counts.commonEmpty` · line 4388 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.commonEmpty {d p m : ℕ} (hd : 0 < d) (hp : 0 < p) (h : ¬p ∣ m) :
  (QuarticShift.Counts.common d p m).card = 0
```

- `QuarticShift.Counts.commonCard` · line 4397 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.commonCard {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (m : ℕ) :
  (QuarticShift.Counts.common d p (p * m)).card = QuarticShift.Counts.C d m
```

- `QuarticShift.Counts.splitRec` · line 4414 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.splitRec {d p : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hr : IsSquare (-↑d)) (m : ℕ) :
  QuarticShift.Counts.C d (p * m) + (QuarticShift.Counts.common d p m).card = 2 * QuarticShift.Counts.C d m
```

- `QuarticShift.Counts.inertRec` · line 4431 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.inertRec {d p : ℕ} (hd : 0 < d) (hp : Nat.Prime p) (hr : ¬IsSquare (-↑d)) (m : ℕ) :
  QuarticShift.Counts.C d (p * m) = (QuarticShift.Counts.common d p m).card
```

- `QuarticShift.Counts.primePart` · line 4455 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primePart {d p b : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hb : ¬p ∣ b) (e : ℕ) :
  QuarticShift.Counts.C d (p ^ e * b) = QuarticShift.Counts.factor d p e * QuarticShift.Counts.C d b
```

- `QuarticShift.Counts.removeFactor` · line 4480 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.removeFactor {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hdiv : p ∣ m) (d : ℕ) :
  QuarticShift.Counts.mult d m =
    QuarticShift.Counts.factor d p (m.factorization p) * QuarticShift.Counts.mult d (m / p ^ m.factorization p)
```

- `QuarticShift.Counts.countOne` · line 4501 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countOne {d : ℕ} (hd : d = 2 ∨ d = 3) : QuarticShift.Counts.C d 1 = 2
```

- `QuarticShift.Counts.countFormula` · line 4504 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countFormula {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (hc : m.Coprime d) :
  QuarticShift.Counts.C d m = 2 * QuarticShift.Counts.mult d m
```

- `QuarticShift.Counts.signedNorm` · line 4535 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.signedNorm {r : ℕ} {z : QuarticShift.Counts.Pt} (h : z ∈ QuarticShift.Counts.pts 2 (8 * r + 1)) :
  8 * r + 1 = z.1.natAbs ^ 2 + 2 * z.2.natAbs ^ 2
```

- `QuarticShift.Counts.characteristic` · line 4542 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.characteristic {r : ℕ} {z : QuarticShift.Counts.Pt}
  (h : z ∈ QuarticShift.Counts.pts 2 (8 * r + 1)) :
  z.1.natAbs = 2 * QuarticShift.Counts.index z + 1 ∧
    ∃ k, z.2.natAbs = 2 * k ∧ QuarticShift.Counts.index z * (QuarticShift.Counts.index z + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.signedPoint` · line 4554 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.signedPoint {r y k : ℕ} (h : y * (y + 1) / 2 + k ^ 2 = r) :
  (↑(2 * y + 1), ↑(2 * k)) ∈ QuarticShift.Counts.pts 2 (8 * r + 1)
```

- `QuarticShift.Counts.memBase` · line 4562 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memBase {r y : ℕ} : y ∈ QuarticShift.Counts.base r ↔ ∃ k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.memSquareY` · line 4572 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memSquareY {r y : ℕ} : y ∈ QuarticShift.Counts.squareY r ↔ 0 < y ∧ ∃ k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.memSigns` · line 4578 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memSigns {z : ℤ} {n : ℕ} : z ∈ QuarticShift.Counts.signs n ↔ z.natAbs = n
```

- `QuarticShift.Counts.cardSigns` · line 4582 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.cardSigns {n : ℕ} (h : 0 < n) : (QuarticShift.Counts.signs n).card = 2
```

- `QuarticShift.Counts.fiberEq` · line 4587 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.fiberEq {r y k : ℕ} (hk : y * (y + 1) / 2 + k ^ 2 = r) :
  QuarticShift.Counts.fiber r y = QuarticShift.Counts.signs (2 * y + 1) ×ˢ QuarticShift.Counts.signs (2 * k)
```

- `QuarticShift.Counts.boundarySize` · line 4608 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.boundarySize (r : ℕ) : (QuarticShift.Counts.boundary r).card = QuarticShift.Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.fiberSize` · line 4630 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.fiberSize {r y : ℕ} (hy : y ∈ QuarticShift.Counts.base r) :
  ((QuarticShift.Counts.fiber r y).card + if (2 * y + 1) ^ 2 = 8 * r + 1 then 2 else 0) = 4
```

- `QuarticShift.Counts.countBase` · line 4642 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countBase (r : ℕ) :
  2 * (QuarticShift.Counts.base r).card = QuarticShift.Counts.mult 2 (8 * r + 1) + QuarticShift.Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.squareCount` · line 4653 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareCount (r : ℕ) :
  2 * (QuarticShift.Counts.squareY r).card + 2 * QuarticShift.Counts.sqTag r =
    QuarticShift.Counts.mult 2 (8 * r + 1) + QuarticShift.Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.modThree` · line 4668 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.modThree {r : ℕ} {z : QuarticShift.Counts.Pt} (hz : z ∈ QuarticShift.Counts.pts 3 (6 * r + 1)) :
  z.1 % 3 ≠ 0
```

- `QuarticShift.Counts.orientedCount` · line 4678 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientedCount (r : ℕ) :
  (QuarticShift.Counts.oriented r).card = QuarticShift.Counts.mult 3 (6 * r + 1)
```

- `QuarticShift.Counts.orientedEquiv` · line 4714 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientedEquiv {r : ℕ} {z : QuarticShift.Counts.Pt} :
  z ∈ QuarticShift.Counts.pentPts r ↔ QuarticShift.PentOK r (QuarticShift.Counts.u z) (QuarticShift.Counts.v z)
```

- `QuarticShift.Counts.pentSound` · line 4728 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentSound {r : ℕ} {z : QuarticShift.Counts.Pt} (hz : z ∈ QuarticShift.Counts.pentPts r) :
  0 < QuarticShift.Counts.pIndex z ∧
    ∃ k, QuarticShift.Counts.pIndex z * (QuarticShift.Counts.pIndex z + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.Counts.recover` · line 4735 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.recover {r y k : ℕ} (hy : 0 < y) (h : y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r) :
  ∃ z ∈ QuarticShift.Counts.pentPts r, QuarticShift.Counts.pIndex z = y
```

- `QuarticShift.Counts.memPentY` · line 4757 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPentY {r y : ℕ} :
  y ∈ QuarticShift.Counts.pentY r ↔ 0 < y ∧ ∃ k, y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.Counts.pentInjective` · line 4766 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentInjective (r : ℕ) : Set.InjOn QuarticShift.Counts.pIndex ↑(QuarticShift.Counts.pentPts r)
```

- `QuarticShift.Counts.pentCount` · line 4784 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentCount (r : ℕ) :
  (QuarticShift.Counts.pentY r).card + (QuarticShift.Counts.missed r).card = QuarticShift.Counts.mult 3 (6 * r + 1)
```

- `QuarticShift.Counts.indexCount` · line 4794 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.indexCount (r : ℕ) :
  2 * (QuarticShift.Counts.indices r).card + QuarticShift.Counts.correction r = QuarticShift.Counts.gross r
```

- `QuarticShift.Counts.memIndices` · line 4802 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memIndices {x y r : ℕ} : y ∈ QuarticShift.Counts.indices r ↔ P (x ^ 4 + r) x y
```

- `QuarticShift.Counts.memPairs` · line 4815 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPairs {n x y : ℕ} : (x, y) ∈ QuarticShift.Counts.pairs n ↔ P n x y
```

- `QuarticShift.Counts.countSum` · line 4829 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countSum (n : ℕ) :
  a n = ∑ x ∈ QuarticShift.Counts.shifts n, (QuarticShift.Counts.indices (n - x ^ 4)).card
```

- `QuarticShift.Counts.exactCount` · line 4843 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.exactCount (n : ℕ) :
  2 * a n + ∑ x ∈ QuarticShift.Counts.shifts n, QuarticShift.Counts.correction (n - x ^ 4) =
    ∑ x ∈ QuarticShift.Counts.shifts n, QuarticShift.Counts.gross (n - x ^ 4)
```

- `QuarticShift.Counts.oneIndex` · line 4848 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.oneIndex {n x r : ℕ} (he : n = x ^ 4 + r) : (QuarticShift.Counts.indices r).card ≤ a n
```

- `QuarticShift.Counts.sqLimit` · line 4856 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sqLimit {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) :
  QuarticShift.Counts.mult 2 (8 * r + 1) + QuarticShift.Counts.sqTag (8 * r + 1) ≤ 2 + 2 * QuarticShift.Counts.sqTag r
```

- `QuarticShift.Counts.oneIfInert` · line 4864 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.oneIfInert {d m p : ℕ} (h : 0 < QuarticShift.Counts.mult d m) (hp : p ∈ m.primeFactors)
  (hi : ¬QuarticShift.Counts.split d p) : Even (m.factorization p)
```

- `QuarticShift.Counts.factorDv` · line 4873 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.factorDv {m d p : ℕ} (hp : p ∈ m.primeFactors) (hs : QuarticShift.Counts.split d p) :
  m.factorization p + 1 ∣ QuarticShift.Counts.mult d m
```

- `QuarticShift.Counts.atMostOneSplit` · line 4879 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.atMostOneSplit {m d : ℕ} (h : 0 < QuarticShift.Counts.mult d m)
  (hl : QuarticShift.Counts.mult d m ≤ 2) {p : ℕ} (hp : p ∈ m.primeFactors) (hs : QuarticShift.Counts.split d p) :
  m.factorization p = 1 ∧ ∀ q ∈ m.primeFactors, QuarticShift.Counts.split d q → q = p
```

- `QuarticShift.Counts.allInert` · line 4906 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.allInert {m d : ℕ} (h : 0 < QuarticShift.Counts.mult d m)
  (hi : ∀ p ∈ m.primeFactors, ¬QuarticShift.Counts.split d p) (hm : 0 < m) : QuarticShift.Counts.inertSquare d m
```

- `QuarticShift.Counts.smallMult` · line 4923 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.smallMult {d m : ℕ} (hm : 0 < m) (h : 0 < QuarticShift.Counts.mult d m)
  (hl : QuarticShift.Counts.mult d m ≤ 2) :
  QuarticShift.Counts.inertSquare d m ∨
    ∃ p t, Nat.Prime p ∧ QuarticShift.Counts.split d p ∧ m = p * t ∧ QuarticShift.Counts.inertSquare d t
```

- `QuarticShift.Counts.multPos` · line 4947 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.multPos {d m : ℕ} (h : QuarticShift.LocalNorm d m) (hm : 0 < m) : 0 < QuarticShift.Counts.mult d m
```

- `QuarticShift.Counts.onlyShift` · line 4957 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.onlyShift {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) (hr : ¬IsSquare r)
  (hc : QuarticShift.LocalNorm 2 (8 * r + 1)) :
  QuarticShift.Counts.inertSquare 2 (8 * r + 1) ∨
    ∃ p t, Nat.Prime p ∧ QuarticShift.Counts.split 2 p ∧ 8 * r + 1 = p * t ∧ QuarticShift.Counts.inertSquare 2 t
```

- `QuarticShift.Counts.primitiveSquare` · line 4964 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primitiveSquare {r : ℕ} (hs : IsSquare r) (p : ℕ) :
  p ∈ (8 * r + 1).primeFactors → QuarticShift.Counts.split 2 p
```

- `QuarticShift.Counts.noInert` · line 4979 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.noInert {d m : ℕ} (hm : 0 < m) (h : QuarticShift.Counts.inertSquare d m)
  (hs : ∀ p ∈ m.primeFactors, QuarticShift.Counts.split d p) : m = 1
```

- `QuarticShift.Counts.squareMiss` · line 4988 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareMiss {r : ℕ} (hr : IsSquare r) (h : (QuarticShift.Counts.squareY r).card = 0) :
  8 * r + 1 = 1 ∨ Nat.Prime (8 * r + 1)
```

- `QuarticShift.Counts.flipInj` · line 5008 · unverified · axioms `propext`

```lean
QuarticShift.Counts.flipInj : Function.Injective QuarticShift.Counts.flip
```

- `QuarticShift.Counts.flipMem` · line 5012 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.flipMem {s : ℕ} {z : QuarticShift.Counts.Pt} (hz : z ∈ QuarticShift.Counts.oriented s) :
  QuarticShift.Counts.flip z ∈ QuarticShift.Counts.oriented s
```

- `QuarticShift.Counts.admitIf` · line 5019 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.admitIf {r : ℕ} (hn : ¬IsSquare (24 * r + 1)) {z : QuarticShift.Counts.Pt}
  (hz : z ∈ QuarticShift.Counts.oriented r) (hu : 0 ≤ QuarticShift.Counts.u z) : z ∈ QuarticShift.Counts.pentPts r
```

- `QuarticShift.Counts.orientRot` · line 5043 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientRot {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) {z : QuarticShift.Counts.Pt} (hz : z ∈ QuarticShift.Counts.oriented s) :
  QuarticShift.Counts.rot 3 c d z ∈ QuarticShift.Counts.oriented r
```

- `QuarticShift.Counts.rotNonneg` · line 5054 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotNonneg {c d : ℤ} (z : QuarticShift.Counts.Pt) (h : 0 ≤ (-c + 3 * d) * z.1) :
  0 ≤ QuarticShift.Counts.u (QuarticShift.Counts.rot 3 c d z) ∨
    0 ≤ QuarticShift.Counts.u (QuarticShift.Counts.rot 3 c d (QuarticShift.Counts.flip z))
```

- `QuarticShift.Counts.coverFour` · line 5064 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.coverFour {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) (hd : |c| < 3 * d) (hn : ¬IsSquare (24 * r + 1)) :
  QuarticShift.Counts.mult 3 (6 * s + 1) ≤
    2 * ((QuarticShift.Counts.passed r s c d).card + (QuarticShift.Counts.passed r s c (-d)).card)
```

- `QuarticShift.Counts.passedSub` · line 5092 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.passedSub (r s : ℕ) (c d : ℤ) :
  Finset.image (QuarticShift.Counts.rot 3 c d) (QuarticShift.Counts.passed r s c d) ⊆ QuarticShift.Counts.pentPts r
```

- `QuarticShift.Counts.passedBound` · line 5098 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.passedBound {f : ℕ} {c d : ℤ} (hf : 0 < f) (h : c ^ 2 + 3 * d ^ 2 = ↑f) (r s : ℕ) :
  (QuarticShift.Counts.passed r s c d).card ≤ (QuarticShift.Counts.pentY r).card
```

- `QuarticShift.Counts.sectorCount` · line 5105 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sectorCount {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) (hf : QuarticShift.Sector f)
  (hn : ¬IsSquare (24 * r + 1)) : QuarticShift.Counts.mult 3 (6 * s + 1) ≤ 4 * (QuarticShift.Counts.pentY r).card
```

- `QuarticShift.Counts.sectorUnit` · line 5114 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sectorUnit {p : ℕ} (hp : Nat.Prime p) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑p) (hc : c % 3 = 1) :
  ↑c ≠ 0
```

- `QuarticShift.Counts.primeSectorCount` · line 5122 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primeSectorCount {r s p : ℕ} (he : 6 * r + 1 = p * (6 * s + 1)) (hp : Nat.Prime p)
  (hf : QuarticShift.Sector p) (hnd : ¬p ∣ 6 * s + 1) (hn : ¬IsSquare (24 * r + 1)) :
  QuarticShift.Counts.mult 3 (6 * s + 1) ≤ 2 * (QuarticShift.Counts.pentY r).card
```

- `QuarticShift.Counts.pentLimit` · line 5149 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentLimit {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) : (QuarticShift.Counts.pentY r).card ≤ 1
```

- `QuarticShift.Counts.primeSectorSingle` · line 5152 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primeSectorSingle {n x r p s : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1)
  (hf : 6 * r + 1 = p * (6 * s + 1)) (hp : Nat.Prime p) (hsec : QuarticShift.Sector p) (hnd : ¬p ∣ 6 * s + 1)
  (hns : ¬IsSquare (24 * r + 1)) (hl : QuarticShift.LocalNorm 3 (6 * s + 1)) :
  QuarticShift.Counts.inertSquare 3 (6 * s + 1) ∨
    ∃ q t, Nat.Prime q ∧ QuarticShift.Counts.split 3 q ∧ 6 * s + 1 = q * t ∧ QuarticShift.Counts.inertSquare 3 t
```

- `QuarticShift.Boundary.slopeEq` · line 5173 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.slopeEq {x y a b A c : ℝ} (hx : a ^ 2 + c * x ^ 4 = A) (hy : b ^ 2 + c * y ^ 4 = A)
  (hxy : x < y) :
  (y - x) * QuarticShift.Boundary.slope x y a b = a - b ∧
    (a + b) * QuarticShift.Boundary.slope x y a b = c * QuarticShift.Boundary.h3 x y
```

- `QuarticShift.Boundary.bendEq` · line 5183 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.bendEq {x y z a b e c u v : ℝ} (hx : (y - x) * u = a - b) (hy : (z - y) * v = b - e)
  (hu : (a + b) * u = c * QuarticShift.Boundary.h3 x y) (hv : (b + e) * v = c * QuarticShift.Boundary.h3 y z)
  (hxz : x < z) :
  (z - x) * QuarticShift.Boundary.bend x z u v = v - u ∧
    (a + e) * QuarticShift.Boundary.bend x z u v = c * QuarticShift.Boundary.h2 x y z + u * v
```

- `QuarticShift.Boundary.thirdEq` · line 5194 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdEq {x y z w a b e f c u v q i j : ℝ} (hx : (y - x) * u = a - b) (hz : (w - z) * q = e - f)
  (hi : (z - x) * i = v - u) (hj : (w - y) * j = q - v) (hi' : (a + e) * i = c * QuarticShift.Boundary.h2 x y z + u * v)
  (hj' : (b + f) * j = c * QuarticShift.Boundary.h2 y z w + v * q) :
  (a + f) * (j - i) = (w - x) * (c * (x + y + z + w) + u * j + i * q)
```

- `QuarticShift.Boundary.slopeBound` · line 5202 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.slopeBound {x y a b u t c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ t ^ 32) (ht : 1 ≤ t)
  (ha : t ^ 62 ≤ a) (hb : t ^ 62 ≤ b) (hc : 0 < c) (hc' : c ≤ 24)
  (hu : (a + b) * u = c * QuarticShift.Boundary.h3 x y) : 0 < u ∧ u ≤ 96 * t ^ 34
```

- `QuarticShift.Boundary.bendBound` · line 5222 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.bendBound {x y z a e u v i t c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ t ^ 32)
  (ht : 1 ≤ t) (ha : t ^ 62 ≤ a) (he : t ^ 62 ≤ e) (hc : 0 < c) (hc' : c ≤ 24) (hu : 0 < u ∧ u ≤ 96 * t ^ 34)
  (hv : 0 < v ∧ v ≤ 96 * t ^ 34) (hi : (a + e) * i = c * QuarticShift.Boundary.h2 x y z + u * v) :
  0 < i ∧ i ≤ 9360 * t ^ 6
```

- `QuarticShift.Boundary.thirdInt` · line 5255 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdInt {x y z w a b e f : ℕ} {u v q i j : ℝ} (hx : (↑y - ↑x) * u = ↑a - ↑b)
  (hy : (↑z - ↑y) * v = ↑b - ↑e) (hz : (↑w - ↑z) * q = ↑e - ↑f) (hi : (↑z - ↑x) * i = v - u)
  (hj : (↑w - ↑y) * j = q - v) : ∃ k, QuarticShift.Boundary.det ↑x ↑y ↑z ↑w * (j - i) = ↑k
```

- `QuarticShift.Boundary.thirdImpossible` · line 5271 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdImpossible {x y z w a f c i j u q t : ℝ} (hx : 0 ≤ x) (h1 : x < y) (h2 : y < z) (h3 : z < w)
  (hw : w ≤ t ^ 32) (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (hgap : w - x < t) (ha : t ^ 62 ≤ a) (hf : t ^ 62 ≤ f)
  (hi : 0 < i ∧ i ≤ 9360 * t ^ 6) (hj : 0 < j ∧ j ≤ 9360 * t ^ 6) (hu : 0 < u ∧ u ≤ 96 * t ^ 34)
  (hq : 0 < q ∧ q ≤ 96 * t ^ 34) (he : (a + f) * (j - i) = (w - x) * (c * (x + y + z + w) + u * j + i * q))
  (hInt : ∃ k, QuarticShift.Boundary.det x y z w * (j - i) = ↑k) : False
```

- `QuarticShift.Boundary.fourSmall` · line 5328 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.fourSmall {t c A x y z w a b e f : ℕ} (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w ≤ t ^ 32)
  (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (hgap : w < x + t) (ha : t ^ 62 ≤ a) (hb : t ^ 62 ≤ b) (he : t ^ 62 ≤ e)
  (hf : t ^ 62 ≤ f) (hx1 : a ^ 2 + c * x ^ 4 = A) (hy1 : b ^ 2 + c * y ^ 4 = A) (hz1 : e ^ 2 + c * z ^ 4 = A)
  (hw1 : f ^ 2 + c * w ^ 4 = A) : False
```

- `QuarticShift.Boundary.chunk` · line 5363 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.chunk {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ x / t = j ∧ t ^ 62 ≤ f x ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ 3
```

- `QuarticShift.Boundary.farEnd` · line 5380 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.farEnd {t c A : ℕ} (_ht : 4 ≤ t) (hc : 0 < c) (s : Finset ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, t ^ 31 ≤ x ∧ f x < t ^ 62 ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ t ^ 31
```

- `QuarticShift.Boundary.highCount` · line 5407 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.highCount {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ t ^ 62 ≤ f x ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ (t ^ 31 + 1) * 3
```

- `QuarticShift.Boundary.sparse` · line 5427 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.sparse {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ ∃ y, y ^ 2 + c * x ^ 4 = A) : s.card ≤ 6 * t ^ 31
```

- `QuarticShift.Counts.atEdge` · line 5462 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.atEdge {r : ℕ} {z : QuarticShift.Counts.Pt}
  (h : z ∈ QuarticShift.Counts.positivePts r \ QuarticShift.Counts.pentPts r) :
  QuarticShift.Counts.v z ^ 2 = 1 ∧ QuarticShift.Counts.u z ^ 2 = 24 * ↑r + 1 ∧ 0 ≤ QuarticShift.Counts.u z
```

- `QuarticShift.Counts.edgeCard` · line 5485 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.edgeCard (r : ℕ) :
  (QuarticShift.Counts.positivePts r \ QuarticShift.Counts.pentPts r).card ≤ QuarticShift.Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.positiveBound` · line 5508 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.positiveBound (r : ℕ) :
  (QuarticShift.Counts.positivePts r).card ≤ (QuarticShift.Counts.pentY r).card + QuarticShift.Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.rawCover` · line 5517 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawCover {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) (hd : |c| < 3 * d) :
  QuarticShift.Counts.mult 3 (6 * s + 1) ≤
    2 * ((QuarticShift.Counts.rawPassed r s c d).card + (QuarticShift.Counts.rawPassed r s c (-d)).card)
```

- `QuarticShift.Counts.rawPassedSub` · line 5545 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawPassedSub (r s : ℕ) (c d : ℤ) :
  Finset.image (QuarticShift.Counts.rot 3 c d) (QuarticShift.Counts.rawPassed r s c d) ⊆
    QuarticShift.Counts.positivePts r
```

- `QuarticShift.Counts.rawPassedBound` · line 5551 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawPassedBound {f : ℕ} {c d : ℤ} (hf : 0 < f) (h : c ^ 2 + 3 * d ^ 2 = ↑f) (r s : ℕ) :
  (QuarticShift.Counts.rawPassed r s c d).card ≤ (QuarticShift.Counts.positivePts r).card
```

- `QuarticShift.Counts.rawSector` · line 5558 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawSector {r p : ℕ} (hp : Nat.Prime p) (hf : QuarticShift.Sector p) (hd : p ∣ 6 * r + 1) :
  QuarticShift.Counts.mult 3 (6 * r + 1) ≤
    8 * ((QuarticShift.Counts.pentY r).card + QuarticShift.Counts.sqTag (24 * r + 1))
```

- `QuarticShift.Counts.singleWeight` · line 5590 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.singleWeight (r : ℕ) :
  QuarticShift.Counts.weight r ≤
    10 * (QuarticShift.Counts.indices r).card + 2 * QuarticShift.Counts.sqTag r +
      8 * QuarticShift.Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.squareLoss` · line 5602 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareLoss {t n c b : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128) (hc : 0 < c) (hc' : c ≤ 24) :
  ∑ x ∈ QuarticShift.Counts.shifts n, QuarticShift.Counts.sqTag (c * (n - x ^ 4) + b) ≤ 6 * t ^ 31
```

- `QuarticShift.Counts.totalBound` · line 5622 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.totalBound {t n : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128) :
  QuarticShift.Counts.total n ≤ 10 * a n + 60 * t ^ 31
```

- `QuarticShift.Counts.sufficient` · line 5631 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sufficient {t n : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128)
  (hl : 60 * t ^ 31 + 10 < QuarticShift.Counts.total n) : 1 < a n
```

- `QuarticShift.Counts.guaranteedLe` · line 5647 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.guaranteedLe (r : ℕ) : QuarticShift.Counts.guaranteed r ≤ (QuarticShift.Counts.indices r).card
```

- `QuarticShift.Counts.lowerLe` · line 5662 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.lowerLe (n : ℕ) : QuarticShift.Counts.lower n ≤ a n
```

- `QuarticShift.of_arithmetic` · line 5669 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.of_arithmetic (h : ∀ (n : ℕ), 1048576 ≤ n → 2 ≤ QuarticShift.Counts.lower n) (n : ℕ) :
  0 < n → (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (OMA.S_oeis_a262944.a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.Counts.squareGuaranteed` · line 5680 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareGuaranteed (r : ℕ) : (QuarticShift.Counts.squareY r).card ≤ QuarticShift.Counts.guaranteed r
```

- `QuarticShift.LocalMany.startAt` · line 5698 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.startAt {p n x : ℕ} (hp : Nat.Prime p) (hr : QuarticShift.Progressions.Regular p n x) :
  ∃ k v, QuarticShift.Progressions.R x k v ≡ n [MOD p]
```

- `QuarticShift.LocalMany.fixedX` · line 5722 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.fixedX (m n x : ℕ) (hm : 0 < m) (h : QuarticShift.LocalMany.Ready m n x) :
  ∃ k v, QuarticShift.Progressions.R x k v ≡ n [MOD m]
```

- `QuarticShift.LocalMany.unitOfAvoid` · line 5745 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.unitOfAvoid {m k : ℕ} (h : ∀ (p : ℕ), Nat.Prime p → p ∣ m → ¬p ∣ k) : IsUnit ↑k
```

- `QuarticShift.LocalMany.readyUnit` · line 5752 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.readyUnit {m n x k v : ℕ} (hr : QuarticShift.LocalMany.Ready m n x)
  (h : QuarticShift.Progressions.R x k v ≡ n [MOD m]) : IsUnit ((4 * ↑v + 1) ^ 2 + 8 * ↑k ^ 2)
```

- `QuarticShift.LocalMany.rotation` · line 5773 · unverified · axioms `propext`

```lean
QuarticShift.LocalMany.rotation.{u_1} {A : Type u_1} [CommRing A] {k v t : A} (ht : IsUnit (1 + 8 * t ^ 2)) :
  ∃ K V, QuarticShift.LocalMany.RatRotate k v t K V
```

- `QuarticShift.LocalMany.rotateEq` · line 5780 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotateEq.{u_1} {A : Type u_1} [CommRing A] {k v t K V : A} (ht : IsUnit (1 + 8 * t ^ 2))
  (h : QuarticShift.LocalMany.RatRotate k v t K V) : K ^ 2 + 2 * V ^ 2 + V = k ^ 2 + 2 * v ^ 2 + v
```

- `QuarticShift.LocalMany.rotateDot` · line 5789 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotateDot.{u_1} {A : Type u_1} [CommRing A] {k v t K V : A}
  (h : QuarticShift.LocalMany.RatRotate k v t K V) :
  (1 + 8 * t ^ 2) * QuarticShift.LocalMany.dot k v K V = 2 * ((4 * v + 1) ^ 2 + 8 * k ^ 2)
```

- `QuarticShift.LocalMany.rotateDet` · line 5794 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotateDet.{u_1} {A : Type u_1} [CommRing A] {k v t K V : A} (ht : IsUnit (1 + 8 * t ^ 2))
  (h : QuarticShift.LocalMany.RatRotate k v t K V) :
  (4 * v + 1) * K - k * (4 * V + 1) = t * QuarticShift.LocalMany.dot k v K V
```

- `QuarticShift.LocalMany.rotationInj` · line 5799 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotationInj.{u_1} {A : Type u_1} [CommRing A] {k v t s K V : A}
  (hN : IsUnit ((4 * v + 1) ^ 2 + 8 * k ^ 2)) (ht : IsUnit (1 + 8 * t ^ 2)) (hs : IsUnit (1 + 8 * s ^ 2))
  (h : QuarticShift.LocalMany.RatRotate k v t K V) (h' : QuarticShift.LocalMany.RatRotate k v s K V) : 2 * t = 2 * s
```

- `QuarticShift.LocalMany.countSolutions` · line 5810 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.countSolutions {m n : ℕ} (hm : 0 < m) (s r : Finset ℕ)
  (hx : ∀ x ∈ s, x < m ∧ QuarticShift.LocalMany.Ready m n x) (ht : ∀ t ∈ r, 2 * t < m ∧ IsUnit (1 + 8 * ↑t ^ 2)) :
  s.card * r.card ≤ (QuarticShift.LocalMany.solutions m n).card
```

- `QuarticShift.LocalMany.densityLower` · line 5851 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.densityLower {w : ℕ → ℝ} {P : Finset ℕ} (r : ℕ)
  (hs : QuarticShift.Sieve.Correct w (2 ^ 2 ^ r) P) : 1 ≤ 2 ^ (192 * r) * QuarticShift.Sieve.V w P
```

- `QuarticShift.LocalMany.rootCount` · line 5885 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rootCount (n : ℤ) (a c p : ℕ) (hp : Nat.Prime p) :
  (QuarticShift.LocalMany.roots n a c p).card ≤ c
```

- `QuarticShift.LocalMany.rootContains` · line 5891 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rootContains {n : ℤ} {a p i c : ℕ} (hp : Nat.Prime p) (hl : 11 ≤ p) (hc : 0 < c)
  (he : 8 * ↑(a + 105 * i) ^ c = ↑n) : ↑i ∈ QuarticShift.LocalMany.roots n a c p
```

- `QuarticShift.LocalMany.manyAvoid` · line 5911 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.manyAvoid {D U r c : ℕ} (hd : 2 ≤ D) (hD : D ≤ 2 ^ 2 ^ r) (hu : D ^ 800 ≤ U) (hc : 0 < c)
  (hc' : c ≤ 4) (n : ℤ) (a : ℕ) :
  ∃ s,
    U ≤ QuarticShift.LocalMany.loss r * s.card ∧
      ∀ x ∈ s, (∃ i < U, x = a + 105 * i) ∧ ∀ (p : ℕ), Nat.Prime p → 11 ≤ p → p ≤ D → 8 * ↑x ^ c ≠ ↑n
```

- `QuarticShift.LocalMany.baseRegular` · line 5951 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.baseRegular (n : ℕ) :
  ∃ a < 105, ∀ (i p : ℕ), Nat.Prime p → p < 11 → QuarticShift.Progressions.Regular p n (a + 105 * i)
```

- `QuarticShift.LocalMany.lengthBig` · line 5995 · unverified · axioms `propext`

```lean
QuarticShift.LocalMany.lengthBig {D : ℕ} (_hd : 0 < D) : D ^ 800 ≤ QuarticShift.LocalMany.length D
```

- `QuarticShift.LocalMany.modulusPos` · line 5998 · unverified · axioms `propext`

```lean
QuarticShift.LocalMany.modulusPos {D : ℕ} (hd : 0 < D) : 0 < QuarticShift.LocalMany.modulus D
```

- `QuarticShift.LocalMany.covers` · line 6001 · unverified · axioms `propext`

```lean
QuarticShift.LocalMany.covers {D q : ℕ} (hq : 0 < q) (h : q ≤ D) : q ∣ QuarticShift.LocalMany.modulus D
```

- `QuarticShift.LocalMany.boundedPrime` · line 6004 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.boundedPrime {p D : ℕ} (hp : Nat.Prime p) (hl : 11 ≤ p)
  (h : p ∣ QuarticShift.LocalMany.modulus D) (hD : 0 < D) : p ≤ D
```

- `QuarticShift.LocalMany.solLower` · line 6014 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.solLower {D r : ℕ} (hd : 2 ≤ D) (hD : D ≤ 2 ^ 2 ^ r) (n : ℕ) :
  QuarticShift.LocalMany.modulus D ^ 2 ≤
    (210 * QuarticShift.LocalMany.loss r) ^ 2 *
      (QuarticShift.LocalMany.solutions (QuarticShift.LocalMany.modulus D) n).card
```

- `QuarticShift.LocalMany.blockLt` · line 6066 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.blockLt {a m i X : ℕ} (ha : a < m) (hi : i < X) : a + m * i < m * X
```

- `QuarticShift.LocalMany.blockEq` · line 6071 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.blockEq {a b m i j : ℕ} (ha : a < m) (hb : b < m) (h : a + m * i = b + m * j) : a = b ∧ i = j
```

- `QuarticShift.LocalMany.scaled` · line 6077 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.scaled {H x k : ℕ} (hx : 4 * x ≤ H) (hk : 4 * k ≤ H ^ 2) : 256 * (x ^ 4 + k ^ 2) ≤ 17 * H ^ 4
```

- `QuarticShift.LocalMany.room` · line 6083 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.room {H n x k m L : ℕ} (hn : H ^ 4 ≤ 8 * n) (hn' : n < 2 * H ^ 4) (hx : 4 * x ≤ H)
  (hk : 4 * k ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) :
  ∃ v, m * L ≤ v ∧ v < H ^ 2 ∧ QuarticShift.Progressions.R x k v ≤ n ∧ n < QuarticShift.Progressions.R x k (v + 1)
```

- `QuarticShift.LocalMany.inWindow` · line 6109 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.inWindow {H n x k m L v w : ℕ} (h1 : v < H ^ 2) (h2 : QuarticShift.Progressions.R x k v ≤ n)
  (h3 : n < QuarticShift.Progressions.R x k (v + 1)) (hw : w ≤ v) (hw' : v + 1 ≤ w + m * L)
  (hc : QuarticShift.Progressions.R x k w ≡ n [MOD m]) :
  ∃ j < 8 * H ^ 2 * L, QuarticShift.Progressions.R x k w + j * m = n
```

- `QuarticShift.LocalMany.lastWindow` · line 6133 · unverified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.lastWindow {M v i : ℕ} (hM : M ≤ v) (hi : i < M) : ∃ w ≤ v, v + 1 ≤ w + M ∧ w % M = i
```

- `QuarticShift.LocalMany.getHit` · line 6145 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.getHit {H m L n X K : ℕ} (hn : H ^ 4 ≤ 8 * n) (hn' : n < 2 * H ^ 4) (hx : 4 * (m * X) ≤ H)
  (hk : 4 * (m * K) ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) (p : ℕ × ℕ × ℕ) (hp : p ∈ QuarticShift.LocalMany.solutions m n)
  (i j l : ℕ) (hi : i < X) (hj : j < K) (hl' : l < L) :
  ∃ w, (p.1 + m * i, p.2.1 + m * j, w) ∈ QuarticShift.LocalMany.hits H m L n ∧ w % (m * L) = p.2.2 + m * l
```

- `QuarticShift.LocalMany.hitsLower` · line 6167 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.hitsLower {H m L n X K : ℕ} (hn : H ^ 4 ≤ 8 * n) (hn' : n < 2 * H ^ 4) (hx : 4 * (m * X) ≤ H)
  (hk : 4 * (m * K) ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) :
  (QuarticShift.LocalMany.solutions m n).card * (X * (K * L)) ≤ (QuarticShift.LocalMany.hits H m L n).card
```

- `QuarticShift.LocalMany.compareHits` · line 6188 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.compareHits (H m L : ℕ) (E : Finset ℕ) :
  ∑ n ∈ E, (QuarticShift.LocalMany.hits H m L n).card ≤
    ∑ j ∈ Finset.range (8 * H ^ 2 * L), QuarticShift.Waves.visits H (j * m) E
```

- `QuarticShift.LocalMany.zeroValues` · line 6203 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.zeroValues {H : ℕ} (E : Finset ℕ) :
  QuarticShift.Waves.visits H 0 E ≤ H ^ 3 + ∑ n ∈ E, QuarticShift.Counts.lower n
```

- `QuarticShift.LocalMany.visitsUpper` · line 6254 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.visitsUpper {u H t : ℕ} {E : Finset ℕ} (hH : QuarticShift.Waves.rad (2 * u) < H) (hu : 2 ^ u ≤ H)
  (ht : QuarticShift.Waves.ShiftOK H (2 * u) t) (hs : E ⊆ Finset.range (8 * H ^ 4))
  (he : ∀ n ∈ E, 2 ^ u * QuarticShift.Counts.lower n ≤ H) : 2 ^ u * QuarticShift.Waves.visits H t E ≤ 2 ^ 34 * H ^ 5
```

- `QuarticShift.LocalMany.hitWeight` · line 6278 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.hitWeight {m H X K L C n : ℕ} (hx : 4 * (m * X) ≤ H) (hk : 4 * (m * K) ≤ H ^ 2)
  (hl : 64 * (m * L) ≤ H ^ 2) (hx' : H ≤ 8 * (m * X)) (hk' : H ^ 2 ≤ 8 * (m * K)) (hn : H ^ 4 ≤ 8 * n)
  (hn' : n < 2 * H ^ 4) (h : m ^ 2 ≤ C ^ 2 * (QuarticShift.LocalMany.solutions m n).card) :
  H ^ 3 * L ≤ 64 * C ^ 2 * (QuarticShift.LocalMany.hits H m L n).card
```

- `QuarticShift.LocalMany.exceptionalBound` · line 6291 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.exceptionalBound {H u m L X K C : ℕ} {E : Finset ℕ} (hH : QuarticShift.Waves.rad (2 * u) < H)
  (hu : 2 ^ u ≤ H) (hC : ∀ (n : ℕ), m ^ 2 ≤ C ^ 2 * (QuarticShift.LocalMany.solutions m n).card) (hx : 4 * (m * X) ≤ H)
  (hk : 4 * (m * K) ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) (hx' : H ≤ 8 * (m * X)) (hk' : H ^ 2 ≤ 8 * (m * K))
  (hL : 0 < L) (ht : ∀ j < 8 * H ^ 2 * L, QuarticShift.Waves.ShiftOK H (2 * u) (j * m))
  (hE : ∀ n ∈ E, H ^ 4 ≤ 8 * n ∧ n < 2 * H ^ 4 ∧ 2 ^ u * QuarticShift.Counts.lower n ≤ H) :
  2 ^ u * E.card ≤ 2 ^ 43 * C ^ 2 * H ^ 4
```

- `QuarticShift.LocalMany.blocks` · line 6319 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.blocks {m H : ℕ} (hm : 0 < m) (h : 4 * m ≤ H) : ∃ X, 4 * (m * X) ≤ H ∧ H ≤ 8 * (m * X)
```

- `QuarticShift.LocalMany.windowSize` · line 6327 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.windowSize {H m j : ℕ} (hm : 0 < m) (h : 64 * m * QuarticShift.Waves.rad j * 2 ^ j ≤ H ^ 2)
  (hd : ∀ (q : ℕ), 0 < q → q ≤ QuarticShift.Waves.rad j → q ∣ m) :
  ∃ L, 0 < L ∧ 64 * (m * L) ≤ H ^ 2 ∧ ∀ i < 8 * H ^ 2 * L, QuarticShift.Waves.ShiftOK H j (i * m)
```

- `QuarticShift.LocalMany.chooseScale` · line 6346 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.chooseScale (B : ℕ) :
  ∃ u r, QuarticShift.Waves.rad (2 * u) ≤ 2 ^ 2 ^ r ∧ B * (2 ^ 43 * (210 * QuarticShift.LocalMany.loss r) ^ 2) ≤ 2 ^ u
```

- `QuarticShift.LocalMany.thinBand` · line 6370 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.thinBand (B : ℕ) :
  ∃ D A,
    0 < D ∧
      ∀ (H : ℕ),
        A ≤ H →
          ∀ (E : Finset ℕ),
            (∀ n ∈ E,
                H ^ 4 ≤ 8 * n ∧
                  n < 2 * H ^ 4 ∧ (QuarticShift.Counts.lower n ≤ 1 ∨ D * QuarticShift.Counts.lower n ^ 4 ≤ n)) →
              B * E.card ≤ H ^ 4
```

- `QuarticShift.LocalMany.excMono` · line 6405 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.excMono {D N M : ℕ} (hn : N ≤ M) :
  QuarticShift.LocalMany.exceptional D N ⊆ QuarticShift.LocalMany.exceptional D M
```

- `QuarticShift.LocalMany.excSmall` · line 6408 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.excSmall (D N : ℕ) : (QuarticShift.LocalMany.exceptional D N).card ≤ N
```

- `QuarticShift.LocalMany.prefixBounded` · line 6413 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.prefixBounded (B : ℕ) :
  ∃ D C,
    0 < D ∧
      ∀ (k : ℕ),
        B * (QuarticShift.LocalMany.exceptional D (QuarticShift.LocalMany.limitBox k)).card ≤
          QuarticShift.LocalMany.limitBox k + C
```

- `QuarticShift.LocalMany.limitCover` · line 6441 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.limitCover {N : ℕ} (hN : 2 ≤ N) :
  ∃ k, N ≤ QuarticShift.LocalMany.limitBox k ∧ QuarticShift.LocalMany.limitBox k ≤ 16 * N
```

- `QuarticShift.LocalMany.lowerGrowth` · line 6456 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.lowerGrowth (B : ℕ) :
  ∃ D N, 0 < D ∧ ∀ (X : ℕ), N ≤ X → B * (QuarticShift.LocalMany.exceptional D X).card ≤ X
```

- `QuarticShift.LocalMany.growth` · line 6467 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.growth (B : ℕ) :
  ∃ D N,
    0 < D ∧
      ∀ (X : ℕ),
        N ≤ X → B * {n ∈ Finset.range X | OMA.S_oeis_a262944.a n ≤ 1 ∨ D * OMA.S_oeis_a262944.a n ^ 4 ≤ n}.card ≤ X
```

- `QuarticShift.LocalMany.densityZero` · line 6477 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.densityZero (B : ℕ) :
  ∃ N, ∀ (X : ℕ), N ≤ X → B * {n ∈ Finset.range X | OMA.S_oeis_a262944.a n ≤ 1}.card ≤ X
```

- `QuarticShift.candidateOfSmall` · line 6496 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.candidateOfSmall {n : ℕ} (hn : 1048576 ≤ n) (ha : a n ≤ 1) : QuarticShift.Candidate n
```

- `QuarticShift.rare` · line 6500 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.rare (B : ℕ) : ∃ N, ∀ (X : ℕ), N ≤ X → B * (Finset.filter QuarticShift.Candidate (Finset.range X)).card ≤ X
```

- `QuarticShift.exactReduction` · line 6512 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.exactReduction :
  (∀ (n : ℕ),
      0 < n →
        (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (OMA.S_oeis_a262944.a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})) ↔
    QuarticShift.Remaining
```

- `QuarticShift.of_cover` · line 6537 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.of_cover (ht : QuarticShift.TailCover) (n : ℕ) :
  0 < n → (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (OMA.S_oeis_a262944.a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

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

- `QuarticShift.avoidFinite` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoidFinite (B : ℕ) : ∃ a m, 0 < m ∧ ∀ (n : ℕ), n ≡ a [MOD m] → ∀ x < B, ∀ (y : ℕ), ¬P n x y
```

- `QuarticShift.unboundedShift` · line 690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.unboundedShift (B L : ℕ) : ∃ n > L, ∀ x < B, ∀ (y : ℕ), ¬P n x y
```

- `QuarticShift.Sieve.primorialDiv` · line 701 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) : ∏ p ∈ s, p ^ (n / p) ∣ n.factorial
```

- `QuarticShift.Sieve.logSum` · line 721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
  ∑ p ∈ s, ↑(n / p) * Real.log ↑p ≤ ↑n * Real.log ↑n
```

- `QuarticShift.Sieve.sumWeights` · line 732 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
  (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z ^ 2 ∧ w p * ↑p ≤ 4) : ∑ p ∈ s, w p ≤ 16
```

- `QuarticShift.Sieve.tBound` · line 774 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : Correct w z s) : T w z s ≤ 2 ^ 192
```

- `QuarticShift.Sieve.half` · line 796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) {p : ℕ} (hp : p ∈ s) : w p ≤ 1 / 2
```

- `QuarticShift.Sieve.vPos` · line 803 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < V w s
```

- `QuarticShift.Sieve.tPos` · line 806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < T w z s
```

- `QuarticShift.Sieve.compareV` · line 812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) :
  V w ({x ∈ s | x ≤ z}) ≤ T w z s * V w s
```

- `QuarticShift.Sieve.restrictApprox` · line 844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.restrictApprox {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
  (ha : Approx F w u (insert p P) X D) (hp : p ∉ P) : Approx F w ({i ∈ u | F p i = true}) P (X * w p) (D * (↑p * w p))
```

- `QuarticShift.Sieve.siftDiff` · line 855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.siftDiff (F : Event) (u P : Finset ℕ) (p : ℕ) :
  ↑(#(sift F u (insert p P))) = ↑(#(sift F u P)) - ↑(#(sift F ({i ∈ u | F p i = true}) P))
```

- `QuarticShift.Sieve.estimateTwo` · line 872 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateTwo : Estimate 2
```

- `QuarticShift.Sieve.estimateSmall` · line 891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) {F : Event} {w : ℕ → ℝ} {P : Finset ℕ}
  (hs : Correct w b P) {k : ℕ} {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + k) ≤ X)
  (ha : Approx F w u P X D) : 2 ^ k * |↑(#(sift F u P)) - X * V w P| ≤ X * V w P
```

- `QuarticShift.Sieve.estimateStart` · line 912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) {F : Event} {w : ℕ → ℝ} {P : Finset ℕ}
  (hs : Correct w (b ^ 2) P) {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + 0) ≤ X)
  (ha : Approx F w u P X D) : 2 ^ 0 * |↑(#(sift F u P)) - X * V w P| ≤ 2 * T w (b ^ 2) P * (X * V w P)
```

- `QuarticShift.Sieve.combine` · line 949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combine {x y X T w V : ℝ} {k : ℕ} (h1 : 2 ^ (k + 1) * |x - X * V| ≤ 2 * T * (X * V))
  (h2 : 2 ^ k * |y - X * w * V| ≤ 2 * T * (X * w * V)) (hw : 0 ≤ w) (hl : w ≤ 1 / 2) :
  2 ^ (k + 1) * |x - y - X * ((1 - w) * V)| ≤ 2 * ((1 + 6 * w) * T) * (X * ((1 - w) * V))
```

- `QuarticShift.Sieve.estimateStep` · line 963 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) : Estimate (b ^ 2)
```

- `QuarticShift.Sieve.ceiling` · line 1012 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b ^ 2 ∧ Estimate b
```

- `QuarticShift.Sieve.positive` · line 1032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.positive {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ} (hz : 2 ≤ Z)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p * ↑p ≤ 4) (hx : Z ^ 800 ≤ X)
  (ha : Approx F w u P (↑X) 1) : (sift F u P).Nonempty
```

- `QuarticShift.Sieve.combineCongr` · line 1053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h : ∀ p ∈ s, x ≡ a [MOD p]) :
  x ≡ a [MOD ∏ p ∈ s, p]
```

- `QuarticShift.Sieve.residueError` · line 1067 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.residueError (N m a : ℕ) (hm : 0 < m) : |↑(#({x ∈ range N | x ≡ a [MOD m]})) - ↑N / ↑m| ≤ 1
```

- `QuarticShift.Sieve.tupleError` · line 1117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p) (t : (p : ℕ) → p ∈ Q → ZMod p) :
  |↑(#({i ∈ range N | tuple Q i = t})) - ↑N / ↑(∏ p ∈ Q, p)| ≤ 1
```

- `QuarticShift.Sieve.approximation` · line 1148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.approximation (A : Residues) (N : ℕ) (P : Finset ℕ) (hs : ∀ p ∈ P, Nat.Prime p) :
  Approx (event A) (weight A) (range N) P (↑N) 1
```

- `QuarticShift.Sieve.avoidSet` · line 1172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidSet {P : Finset ℕ} {Z N : ℕ} (A : Residues) (hz : 2 ≤ Z) (hN : Z ^ 800 ≤ N)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ #(A p) ≤ 4) : ∃ i < N, ∀ p ∈ P, ↑i ∉ A p
```

- `QuarticShift.Sieve.quarticCard` · line 1194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticCard (n a p : ℕ) (hp : Nat.Prime p) : #(quarticSet n a p) ≤ 4
```

- `QuarticShift.Sieve.quarticMem` · line 1200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p) (he : n = (a + 385 * i) ^ 4 + r)
  (hd : p ∣ 8 * r + 1) : ↑i ∈ quarticSet n a p
```

- `QuarticShift.Sieve.roughProgression` · line 1221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
  ∃ i < Z ^ 800, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8 * r + 1
```

- `QuarticShift.Sieve.stripBlock` · line 1236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stripBlock {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + 385 * Z ^ 800) ^ 4 ≤ n) :
  ∃ x, L ≤ x ∧ x < L + 385 * Z ^ 800 ∧ Stripped n x Z
```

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

- `avoidFinite` · line 669 · unverified · axioms unavailable

```lean
lemma avoidFinite (B : ℕ) :
    ∃ a m : ℕ, 0 < m ∧ ∀ n : ℕ, n ≡ a [MOD m] → ∀ x < B, ∀ y, ¬P n x y
```

- `unboundedShift` · line 690 · unverified · axioms unavailable

```lean
lemma unboundedShift (B L : ℕ) : ∃ n > L, ∀ x < B, ∀ y, ¬P n x y
```

- `primorialDiv` · line 701 · unverified · axioms unavailable

```lean
lemma primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ s, p^(n/p)) ∣ n.factorial
```

- `logSum` · line 721 · unverified · axioms unavailable

```lean
lemma logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ s, (↑(n/p):ℝ) * Real.log p ≤ (n:ℝ) * Real.log n
```

- `sumWeights` · line 732 · unverified · axioms unavailable

```lean
lemma sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z^2 ∧ w p * p ≤ 4) :
    ∑ p ∈ s, w p ≤ 16
```

- `tBound` · line 774 · unverified · axioms unavailable

```lean
lemma tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : Correct w z s) :
    T w z s ≤ 2^192
```

- `half` · line 796 · unverified · axioms unavailable

```lean
lemma half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2
```

- `vPos` · line 803 · unverified · axioms unavailable

```lean
lemma vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < V w s
```

- `tPos` · line 806 · unverified · axioms unavailable

```lean
lemma tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < T w z s
```

- `compareV` · line 812 · unverified · axioms unavailable

```lean
lemma compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) :
    V w (s.filter (· ≤ z)) ≤ T w z s * V w s
```

- `restrictApprox` · line 844 · unverified · axioms unavailable

```lean
lemma restrictApprox {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
    (ha : Approx F w u (insert p P) X D) (hp : p ∉ P) :
    Approx F w (u.filter (fun i => F p i)) P (X*w p) (D*(p*w p))
```

- `siftDiff` · line 855 · unverified · axioms unavailable

```lean
lemma siftDiff (F : Event) (u P : Finset ℕ) (p : ℕ) :
    ((sift F u (insert p P)).card:ℝ) =
      (sift F u P).card - ((sift F (u.filter (fun i => F p i)) P).card : ℝ)
```

- `estimateTwo` · line 872 · unverified · axioms unavailable

```lean
lemma estimateTwo : Estimate 2
```

- `estimateSmall` · line 891 · unverified · axioms unavailable

```lean
lemma estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w b P)
    {k : ℕ} {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+k) ≤ X) (ha : Approx F w u P X D) :
    2^k * |((sift F u P).card:ℝ) - X*V w P| ≤ X*V w P
```

- `estimateStart` · line 912 · unverified · axioms unavailable

```lean
lemma estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w (b^2) P)
    {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+0) ≤ X) (ha : Approx F w u P X D) :
    2^0 * |((sift F u P).card:ℝ) - X*V w P| ≤ 2*T w (b^2) P*(X*V w P)
```

- `combine` · line 949 · unverified · axioms unavailable

```lean
lemma combine {x y X T w V : ℝ} {k : ℕ}
    (h1 : 2^(k+1)*|x-X*V| ≤ 2*T*(X*V))
    (h2 : 2^k*|y-X*w*V| ≤ 2*T*(X*w*V))
    (hw : 0 ≤ w) (hl : w ≤ 1/2) :
    2^(k+1)*|x-y-X*((1-w)*V)| ≤ 2*((1+6*w)*T)*(X*((1-w)*V))
```

- `estimateStep` · line 963 · unverified · axioms unavailable

```lean
lemma estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) : Estimate (b^2)
```

- `ceiling` · line 1012 · unverified · axioms unavailable

```lean
lemma ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b^2 ∧ Estimate b
```

- `positive` · line 1032 · unverified · axioms unavailable

```lean
lemma positive {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ}
    (hz : 2 ≤ Z)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p*p ≤ 4)
    (hx : Z^800 ≤ X) (ha : Approx F w u P X 1) : (sift F u P).Nonempty
```

- `combineCongr` · line 1053 · unverified · axioms unavailable

```lean
lemma combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ p ∈ s, x ≡ a [MOD p]) : x ≡ a [MOD ∏ p ∈ s, p]
```

- `residueError` · line 1067 · unverified · axioms unavailable

```lean
lemma residueError (N m a : ℕ) (hm : 0 < m) :
    |(((range N).filter (fun x => x ≡ a [MOD m])).card:ℝ) - N/(m:ℝ)| ≤ 1
```

- `tupleError` · line 1117 · unverified · axioms unavailable

```lean
lemma tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p)
    (t : (p : ℕ) → p ∈ Q → ZMod p) :
    |(((range N).filter (fun i => tuple Q i = t)).card:ℝ) - N/((∏ p ∈ Q, p : ℕ):ℝ)| ≤ 1
```

- `approximation` · line 1148 · unverified · axioms unavailable

```lean
lemma approximation (A : Residues) (N : ℕ) (P : Finset ℕ)
    (hs : ∀ p ∈ P, Nat.Prime p) : Approx (event A) (weight A) (range N) P N 1
```

- `avoidSet` · line 1172 · unverified · axioms unavailable

```lean
lemma avoidSet {P : Finset ℕ} {Z N : ℕ} (A : Residues) (hz : 2 ≤ Z) (hN : Z^800 ≤ N)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ 4) :
    ∃ i < N, ∀ p ∈ P, (i:ZMod p) ∉ A p
```

- `quarticCard` · line 1194 · unverified · axioms unavailable

```lean
lemma quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (quarticSet n a p).card ≤ 4
```

- `quarticMem` · line 1200 · unverified · axioms unavailable

```lean
lemma quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p)
    (he : n = (a+385*i)^4+r) (hd : p ∣ 8*r+1) : (i:ZMod p) ∈ quarticSet n a p
```

- `roughProgression` · line 1221 · unverified · axioms unavailable

```lean
lemma roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
    ∃ i < Z^800, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8*r+1
```

- `stripBlock` · line 1236 · unverified · axioms unavailable

```lean
lemma stripBlock {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + 385*Z^800)^4 ≤ n) :
    ∃ x, L ≤ x ∧ x < L+385*Z^800 ∧ Stripped n x Z
```

- `fromStrip` · line 1268 · unverified · axioms unavailable

```lean
lemma fromStrip {Z x n : ℕ} (hl : n < (770*(Z+1)^800)^4)
    (h : Stripped n x Z) : Rough n x
```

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

- `avoidFinite` · line 669 · unverified · axioms unavailable

```lean
lemma avoidFinite (B : ℕ) :
    ∃ a m : ℕ, 0 < m ∧ ∀ n : ℕ, n ≡ a [MOD m] → ∀ x < B, ∀ y, ¬P n x y
```

- `unboundedShift` · line 690 · unverified · axioms unavailable

```lean
lemma unboundedShift (B L : ℕ) : ∃ n > L, ∀ x < B, ∀ y, ¬P n x y
```

- `splits3` · line 695 · unverified · axioms unavailable

```lean
lemma splits3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 1) :
    IsSquare (-3 : ZMod p)
```

- `local3` · line 723 · unverified · axioms unavailable

```lean
lemma local3 {m : ℕ} (hm : m % 6 = 1) (h : Clear3 m) : LocalNorm 3 m
```

- `local2` · line 733 · unverified · axioms unavailable

```lean
lemma local2 {r : ℕ} (h : Clear2 (8*r+1)) : LocalNorm 2 (8*r+1)
```

- `sectorSigns` · line 742 · unverified · axioms unavailable

```lean
lemma sectorSigns {f : ℕ} (h : Sector f) (a : ℤ) :
    ∃ u v : ℤ, u^2+3*v^2 = 4*(f:ℤ) ∧ u%6=5 ∧ v%2=1 ∧ 0 ≤ u*a ∧ 0 ≤ v
```

- `sectorPent` · line 763 · unverified · axioms unavailable

```lean
lemma sectorPent {r f m : ℕ} (he : 6*r+1 = f*m) (hf : Sector f)
    (hm : Clear3 m) (hns : ¬IsSquare (24*r+1)) : ∃ u v, PentOK r u v
```

- `goodPair` · line 808 · unverified · axioms unavailable

```lean
lemma goodPair {n x : ℕ} (h : GoodShift n x) : ∃ y, P n x y
```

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

- `QuarticShift.avoidFinite` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.avoidFinite (B : ℕ) : ∃ a m, 0 < m ∧ ∀ (n : ℕ), n ≡ a [MOD m] → ∀ x < B, ∀ (y : ℕ), ¬P n x y
```

- `QuarticShift.unboundedShift` · line 690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.unboundedShift (B L : ℕ) : ∃ n > L, ∀ x < B, ∀ (y : ℕ), ¬P n x y
```

## Beaten and unfiled work

- [`oeis-a262944.lean`](unfiled/oeis-a262944.lean) · unfiled · Proof attempt for A262944: Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x^4 - y*(y+1)/2 is a square or a pentagonal number. · `type_of% @OMA.S_oeis_a262944.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
