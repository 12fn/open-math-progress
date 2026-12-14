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

**Lean files.** [`QuarticBase.lean`](lean/unverified/QuarticBase.lean), [`apptest.lean`](lean/unverified/apptest.lean), [`bits.lean`](lean/unverified/bits.lean), [`bittest.lean`](lean/unverified/bittest.lean), [`both.lean`](lean/unverified/both.lean), [`checks.lean`](lean/unverified/checks.lean), [`dens.lean`](lean/unverified/dens.lean), [`edgetest.lean`](lean/unverified/edgetest.lean), [`exp.lean`](lean/unverified/exp.lean), [`extest.lean`](lean/unverified/extest.lean), [`four.lean`](lean/unverified/four.lean), [`full.lean`](lean/unverified/full.lean), [`localtest.lean`](lean/unverified/localtest.lean), [`mod.lean`](lean/unverified/mod.lean), [`normtest.lean`](lean/unverified/normtest.lean), [`pp.lean`](lean/unverified/pp.lean), [`probe.lean`](lean/unverified/probe.lean), [`q.lean`](lean/unverified/q.lean), [`qq.lean`](lean/unverified/qq.lean), [`qs.lean`](lean/unverified/qs.lean), [`Salvage.lean`](lean/unverified/Salvage.lean), [`sprobe.lean`](lean/unverified/sprobe.lean), [`st.lean`](lean/unverified/st.lean), [`st2.lean`](lean/unverified/st2.lean), [`sv.lean`](lean/unverified/sv.lean), [`tailtest.lean`](lean/unverified/tailtest.lean), [`test.lean`](lean/unverified/test.lean)

## Lemma index

### [`QuarticBase.lean`](lean/unverified/QuarticBase.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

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

- `Rcongr` · line 699 · unverified · axioms unavailable

```lean
lemma Rcongr {m x k v a b c : ℕ} (hx : x ≡ a [MOD m])
    (hk : k ≡ b [MOD m]) (hv : v ≡ c [MOD m]) :
    R x k v ≡ R a b c [MOD m]
```

- `primeStart` · line 707 · unverified · axioms unavailable

```lean
lemma primeStart (p n : ℕ) (hp : p.Prime) :
    ∃ x k v, Regular p n x ∧ R x k v ≡ n [MOD p]
```

- `correction` · line 742 · unverified · axioms unavailable

```lean
lemma correction {p n x k v : ℕ} (hp : p.Prime) (hr : Regular p n x)
    (h : R x k v ≡ n [MOD p]) (a : ℤ) :
    ∃ i j : ℕ, (p:ℤ) ∣ a-2*k*i-(4*(v:ℤ)+1)*j
```

- `liftOne` · line 766 · unverified · axioms unavailable

```lean
lemma liftOne {p n x k v m : ℕ} (hp : p.Prime) (hr : Regular p n x)
    (hd : p ∣ m) (h : R x k v ≡ n [MOD m]) :
    ∃ u w, R x u w ≡ n [MOD m*p]
```

- `primePower` · line 778 · unverified · axioms unavailable

```lean
lemma primePower (p n e : ℕ) (hp : p.Prime) : ∃ x k v, R x k v ≡ n [MOD p^e]
```

- `allModuli` · line 791 · unverified · axioms unavailable

```lean
lemma allModuli (m n : ℕ) (hm : 0 < m) : ∃ x k v, R x k v ≡ n [MOD m]
```

- `rotateDouble` · line 806 · unverified · axioms unavailable

```lean
lemma rotateDouble (m x k v : ℕ) (h : 2*v+1 < 4*m*k) : 1 < a (rotated m x k v)
```

- `rotateMod` · line 828 · unverified · axioms unavailable

```lean
lemma rotateMod (m x k v : ℕ) : rotated m x k v ≡ R x k v [MOD m]
```

- `rotatedBound` · line 832 · unverified · axioms unavailable

```lean
lemma rotatedBound {m x k v : ℕ} (hx : x < m) (hk : k < 2*m) (hv : v < m) :
    rotated m x k v < 65*m^4
```

- `residueDouble` · line 844 · unverified · axioms unavailable

```lean
lemma residueDouble (m n : ℕ) (hm : 0 < m) :
    ∃ N < 65*m^4, N ≡ n [MOD m] ∧ 1 < a N
```

- `frequentDouble` · line 857 · unverified · axioms unavailable

```lean
lemma frequentDouble (m n L : ℕ) (hm : 0 < m) :
    ∃ N > L, N ≡ n [MOD m] ∧ 1 < a N
```

- `primorialDiv` · line 880 · unverified · axioms unavailable

```lean
lemma primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ s, p^(n/p)) ∣ n.factorial
```

- `logSum` · line 900 · unverified · axioms unavailable

```lean
lemma logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ s, (↑(n/p):ℝ) * Real.log p ≤ (n:ℝ) * Real.log n
```

- `sumWeights` · line 911 · unverified · axioms unavailable

```lean
lemma sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z^2 ∧ w p * p ≤ 32) :
    ∑ p ∈ s, w p ≤ 128
```

- `rate_pos` · line 947 · unverified · axioms unavailable

```lean
lemma rate_pos (p : ℕ) : 0 < rate p
```

- `width_le` · line 950 · unverified · axioms unavailable

```lean
lemma width_le (p : ℕ) : width p ≤ 8
```

- `width_ge` · line 951 · unverified · axioms unavailable

```lean
lemma width_ge (p : ℕ) : 4 ≤ width p
```

- `tBound` · line 961 · unverified · axioms unavailable

```lean
lemma tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : Correct w z s) :
    T w z s ≤ 2^192
```

- `admissible` · line 989 · unverified · axioms unavailable

```lean
lemma admissible {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2 ∧ 3 ≤ rate p * (1-w p)
```

- `half` · line 1004 · unverified · axioms unavailable

```lean
lemma half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2
```

- `largeFactor` · line 1007 · unverified · axioms unavailable

```lean
lemma largeFactor (r w : ℝ) (hw : 0 ≤ w) (hr : 3 ≤ r*(1-w)) :
    1 + 2*w ≤ (1+r*w)*(1-w)
```

- `vPos` · line 1010 · unverified · axioms unavailable

```lean
lemma vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < V w s
```

- `tPos` · line 1013 · unverified · axioms unavailable

```lean
lemma tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < T w z s
```

- `compareV` · line 1020 · unverified · axioms unavailable

```lean
lemma compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) :
    V w (s.filter (· ≤ z)) ≤ T w z s * V w s
```

- `restrictApprox` · line 1053 · unverified · axioms unavailable

```lean
lemma restrictApprox {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
    (ha : Approx F w u (insert p P) X D) (hp : p ∉ P) :
    Approx F w (u.filter (fun i => F p i)) P (X*w p) (D*(p*w p))
```

- `siftDiff` · line 1064 · unverified · axioms unavailable

```lean
lemma siftDiff (F : Event) (u P : Finset ℕ) (p : ℕ) :
    ((sift F u (insert p P)).card:ℝ) =
      (sift F u P).card - ((sift F (u.filter (fun i => F p i)) P).card : ℝ)
```

- `estimateTwo` · line 1081 · unverified · axioms unavailable

```lean
lemma estimateTwo : Estimate 2
```

- `estimateSmall` · line 1100 · unverified · axioms unavailable

```lean
lemma estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w b P)
    {k : ℕ} {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+k) ≤ X) (ha : Approx F w u P X D) :
    2^k * |((sift F u P).card:ℝ) - X*V w P| ≤ X*V w P
```

- `estimateStart` · line 1121 · unverified · axioms unavailable

```lean
lemma estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w (b^2) P)
    {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+0) ≤ X) (ha : Approx F w u P X D) :
    2^0 * |((sift F u P).card:ℝ) - X*V w P| ≤ 2*T w (b^2) P*(X*V w P)
```

- `combine` · line 1158 · unverified · axioms unavailable

```lean
lemma combine {r x y X T w V : ℝ} {k : ℕ}
    (h1 : 2^(k+1)*|x-X*V| ≤ 2*T*(X*V))
    (h2 : 2^k*|y-X*w*V| ≤ 2*T*(X*w*V))
    (hw : 0 ≤ w) (hl : 3 ≤ r*(1-w)) :
    2^(k+1)*|x-y-X*((1-w)*V)| ≤ 2*((1+r*w)*T)*(X*((1-w)*V))
```

- `estimateStep` · line 1172 · unverified · axioms unavailable

```lean
lemma estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) : Estimate (b^2)
```

- `ceiling` · line 1221 · unverified · axioms unavailable

```lean
lemma ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b^2 ∧ Estimate b
```

- `positive` · line 1241 · unverified · axioms unavailable

```lean
lemma positive {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ}
    (hz : 2 ≤ Z)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p*p ≤ width p)
    (hx : Z^800 ≤ X) (ha : Approx F w u P X 1) : (sift F u P).Nonempty
```

- `combineCongr` · line 1262 · unverified · axioms unavailable

```lean
lemma combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ p ∈ s, x ≡ a [MOD p]) : x ≡ a [MOD ∏ p ∈ s, p]
```

- `residueError` · line 1276 · unverified · axioms unavailable

```lean
lemma residueError (N m a : ℕ) (hm : 0 < m) :
    |(((range N).filter (fun x => x ≡ a [MOD m])).card:ℝ) - N/(m:ℝ)| ≤ 1
```

- `tupleError` · line 1326 · unverified · axioms unavailable

```lean
lemma tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p)
    (t : (p : ℕ) → p ∈ Q → ZMod p) :
    |(((range N).filter (fun i => tuple Q i = t)).card:ℝ) - N/((∏ p ∈ Q, p : ℕ):ℝ)| ≤ 1
```

- `approximation` · line 1357 · unverified · axioms unavailable

```lean
lemma approximation (A : Residues) (N : ℕ) (P : Finset ℕ)
    (hs : ∀ p ∈ P, Nat.Prime p) : Approx (event A) (weight A) (range N) P N 1
```

- `avoidSet` · line 1381 · unverified · axioms unavailable

```lean
lemma avoidSet {P : Finset ℕ} {Z N : ℕ} (A : Residues) (hz : 2 ≤ Z) (hN : Z^800 ≤ N)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ width p) :
    ∃ i < N, ∀ p ∈ P, (i:ZMod p) ∉ A p
```

- `quarticCard` · line 1403 · unverified · axioms unavailable

```lean
lemma quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (quarticSet n a p).card ≤ 4
```

- `quarticMem` · line 1409 · unverified · axioms unavailable

```lean
lemma quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p)
    (he : n = (a+385*i)^4+r) (hd : p ∣ 8*r+1) : (i:ZMod p) ∈ quarticSet n a p
```

- `roughProgression` · line 1430 · unverified · axioms unavailable

```lean
lemma roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
    ∃ i < Z^800, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8*r+1
```

- `relative` · line 1446 · unverified · axioms unavailable

```lean
lemma relative {A : Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hd : 0 ≤ D) (hx : D*(Z:ℝ)^800 ≤ X)
    (ha : Approx (event A) (weight A) u P X D) :
    let M
```

- `extraCost` · line 1472 · unverified · axioms unavailable

```lean
lemma extraCost {A : Residues} {P : Finset ℕ} {Z q R : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hq : q.Prime) (hl : Z < q) (hb : (A q).card ≤ R) :
    (((sift (event A) (range (Z^801)) P).filter (fun i => event A q i)).card:ℝ)
      ≤ 2 * R * (Z:ℝ)^800 * V (weight A) P
```

- `avoidMore` · line 1516 · unverified · axioms unavailable

```lean
lemma avoidMore {A : Residues} {P E : Finset ℕ} {Z R : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hE : ∀ p ∈ E, p.Prime ∧ Z < p ∧ (A p).card ≤ R)
    (hsize : 4*R*E.card < Z) :
    ∃ i < Z^801, ∀ p ∈ P ∪ E, (i:ZMod p) ∉ A p
```

- `roughExtra` · line 1565 · unverified · axioms unavailable

```lean
lemma roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ)
    (hE : 16 * E.card < Z) :
    ∃ i < Z^801, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → (p ≤ Z ∨ p ∈ E) → ¬p ∣ 8*r+1
```

- `closeTwo` · line 1598 · unverified · axioms unavailable

```lean
lemma closeTwo {s : Finset ℕ} {ε : ℝ} (e : ℕ → ℝ)
    (hε : 0 < ε) (hL : 2 ≤ s.card) (he : ∀ h ∈ s, |e h| ≤ ε) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ |e j-e i| * s.card ≤ 5*ε
```

- `firstDenom` · line 1629 · unverified · axioms unavailable

```lean
lemma firstDenom {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ range M)
    (hε : 0 < ε) (hL : 2 ≤ s.card)
    (he : ∀ h ∈ s, Near (h*α) ε) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ∧ Near (q*α) (5*ε/s.card)
```

- `minimalGap` · line 1640 · unverified · axioms unavailable

```lean
lemma minimalGap {α T : ℝ} {q i j : ℕ} {a b c : ℤ}
    (ha : |q*α-a| ≤ T)
    (hmin : ∀ m : ℕ, 0 < m → m < q → ¬Near (m*α) T)
    (hij : i<j) (hd : j-i<q) (ht : (q:ℤ)*b-a*i = q*c-a*j) : False
```

- `integerCount` · line 1658 · unverified · axioms unavailable

```lean
lemma integerCount (R : ℝ) (hr : 0 ≤ R) :
    ((Icc (-⌊R⌋) ⌊R⌋).card : ℝ) ≤ 2*R+1
```

- `concentration` · line 1667 · unverified · axioms unavailable

```lean
lemma concentration {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ range M)
    (hε : 0 < ε) (hL : 2 ≤ s.card) (hsize : 32*M*ε < s.card)
    (he : ∀ h ∈ s, Near (h*α) ε) :
    ∃ q : ℕ, 0 < q ∧ q*s.card ≤ 8*M ∧ Near (q*α) (5*ε/s.card)
```

- `phase_add` · line 1733 · unverified · axioms unavailable

```lean
lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y
```

- `phase_norm` · line 1740 · unverified · axioms unavailable

```lean
lemma phase_norm (x : ℝ) : ‖phase x‖ = 1
```

- `phase_int` · line 1742 · unverified · axioms unavailable

```lean
lemma phase_int (a : ℤ) : phase a = 1
```

- `phase_neg` · line 1748 · unverified · axioms unavailable

```lean
lemma phase_neg (x : ℝ) : phase (-x) = starRingEnd ℂ (phase x)
```

- `phase_sub` · line 1753 · unverified · axioms unavailable

```lean
lemma phase_sub (x y : ℝ) : phase (x-y) = phase x * starRingEnd ℂ (phase y)
```

- `waveBound` · line 1756 · unverified · axioms unavailable

```lean
lemma waveBound (P : ℕ → ℝ) (N : ℕ) : ‖wave P N‖ ≤ N
```

- `phaseLower` · line 1760 · unverified · axioms unavailable

```lean
lemma phaseLower (x : ℝ) : 4*|x-round x| ≤ ‖phase x-1‖
```

- `linearBound` · line 1778 · unverified · axioms unavailable

```lean
lemma linearBound {P : ℕ → ℝ} {α β : ℝ} (h : ∀ i, P i = α*i+β) (N : ℕ) :
    ‖wave P N‖*|α-round α| ≤ 1
```

- `triangleSum` · line 1798 · unverified · axioms unavailable

```lean
lemma triangleSum (P : ℕ → ℝ) (N : ℕ) :
    ‖wave P N‖^2 ≤ 2 * ∑ h ∈ range N, ‖wave (delta P h) (N-h)‖
```

- `scale_pos` · line 1846 · unverified · axioms unavailable

```lean
lemma scale_pos {M : ℕ} (hM : 0<M) (i : ℕ) : 0 < scale M i
```

- `levelBound` · line 1850 · unverified · axioms unavailable

```lean
lemma levelBound (F : ℕ → ℝ) {M N : ℕ} (hM : 0<M) (hf : ∀ h, F h ≤ M) (J : ℕ) :
    ∑ h ∈ range N, F h ≤ N * scale M J +
      ∑ j ∈ range J, (level F N M j).card * scale M j
```

- `largeLevel` · line 1869 · unverified · axioms unavailable

```lean
lemma largeLevel {P : ℕ → ℝ} {N M K J : ℕ} (hN : N≤M) (hM : 0<M) (hk : 0<K)
    (hJ : 4*K^2 ≤ 2^J) (h : (M:ℝ) ≤ K*‖wave P N‖) :
    let F (i : ℕ)
```

- `Near.mono` · line 1917 · unverified · axioms unavailable

```lean
lemma Near.mono {x t r : ℝ} (h : Near x t) (ht : t ≤ r) : Near x r
```

- `quadraticInverse` · line 1921 · unverified · axioms unavailable

```lean
lemma quadraticInverse {P : ℕ → ℝ} {N M K J : ℕ} {α β γ : ℝ}
    (hp : ∀ i, P i = α*i^2+β*i+γ) (hN : N≤M) (hk : 0<K)
    (hJ : 4*K^2 ≤ 2^J) (hM : 256*J*K^2<M) (h : (M:ℝ) ≤ K*‖wave P N‖) :
    Arc α M 2 (256*J*K^2)
```

- `commonDenom` · line 1981 · unverified · axioms unavailable

```lean
lemma commonDenom {D : ℕ} (hD : 0<D) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ h ∈ s, 0<f h ∧ f h≤D) :
    ∃ q, 0<q ∧ q≤D ∧ s.card ≤ D*(s.filter (fun h => f h=q)).card
```

- `liftArc` · line 1995 · unverified · axioms unavailable

```lean
lemma liftArc {α : ℝ} {B D M d : ℕ} (hD : 0<D) (hd : 0<d)
    (hM : boost B D < M) {s : Finset ℕ} (hs : s ⊆ range M) (hc : M ≤ B*s.card)
    (ha : ∀ h ∈ s, Arc (h*α) M d D) : Arc α M (d+1) (boost B D)
```

- `manyDiff` · line 2034 · unverified · axioms unavailable

```lean
lemma manyDiff {P : ℕ → ℝ} {N M K : ℕ} (hN : N≤M) (hm : 0<M)
    (h : (M:ℝ) ≤ K*‖wave P N‖) :
    ∃ s ⊆ range M, M ≤ 4*K^2*s.card ∧
      ∀ i ∈ s, (M:ℝ) ≤ (↑(4*K^2:ℕ):ℝ)*‖wave (delta P i) (N-i)‖
```

- `boost_ge` · line 2064 · unverified · axioms unavailable

```lean
lemma boost_ge {B : ℕ} (hB : 0<B) (D : ℕ) : D ≤ boost B D
```

- `quarticInverse` · line 2073 · unverified · axioms unavailable

```lean
lemma quarticInverse {M K J : ℕ} {α : ℝ}
    (hk : 0<K) (hj : 0<J) (hJ : 4*(4*(4*K^2)^2)^2 ≤ 2^J)
    (hM : quarticScale K J < M)
    (h : (M:ℝ) ≤ K*‖wave (fun i => α*i^4) M‖) :
    Arc α M 4 (12*quarticScale K J)
```

- `arcPiece` · line 2112 · unverified · axioms unavailable

```lean
lemma arcPiece {W q D : ℕ} (hq : 0<q) (hD : q≤D) (hW : 8*D<W) :
    ((range W).filter (fun b => Near (q*freq W b) (8*(D:ℝ)/W))).card ≤ 38*D
```

- `arcCount` · line 2165 · unverified · axioms unavailable

```lean
lemma arcCount {W M d D : ℕ} (hW : W=8*M^d) :
    ((range W).filter (fun b => Arc (freq W b) M d D)).card ≤ 38*D^2
```

- `amp_mem` · line 2186 · unverified · axioms unavailable

```lean
lemma amp_mem (P : ℕ → ℝ) {M : ℕ} (hm : 0<M) : amp P M ∈ Set.Icc (0:ℝ) 1
```

- `amp_big` · line 2189 · unverified · axioms unavailable

```lean
lemma amp_big {P : ℕ → ℝ} {M j : ℕ} (hm : 0<M) (h : 1/(2:ℝ)^j ≤ amp P M) :
    (M:ℝ) ≤ (↑(2^j:ℕ):ℝ)*‖wave P M‖
```

- `scaleSmall` · line 2196 · unverified · axioms unavailable

```lean
lemma scaleSmall (j : ℕ) : 12 * quarticScale (2^j) (14+8*j) ≤ rad j
```

- `qlevel` · line 2207 · unverified · axioms unavailable

```lean
lemma qlevel (j : ℕ) : 4*(4*(4*(2^j)^2)^2)^2 ≤ (2:ℕ)^(14+8*j)
```

- `Arc.increase` · line 2215 · unverified · axioms unavailable

```lean
lemma Arc.increase {α : ℝ} {M d D E : ℕ} (h : Arc α M d D) (hle : D≤E) :
    Arc α M d E
```

- `quarticArc` · line 2220 · unverified · axioms unavailable

```lean
lemma quarticArc {H W b j : ℕ} (hH : rad j < H) (h : 1/(2:ℝ)^j ≤ Xamp H W b) :
    Arc (freq W b) H 4 (rad j)
```

- `quarticCount` · line 2227 · unverified · axioms unavailable

```lean
lemma quarticCount {H W : ℕ} (hW : W=8*H^4) (j : ℕ) :
    ((range W).filter (fun b => 1/(2:ℝ)^j ≤ Xamp H W b)).card ≤ 2^(1000*(j+1))
```

- `quadraticArc` · line 2245 · unverified · axioms unavailable

```lean
lemma quadraticArc {c l M W b j : ℕ} (hc : 1≤c) (hc' : c≤2) (hM : qrad j < M)
    (h : 1/(2:ℝ)^j ≤ Qamp c l M W b) : Arc (freq W b) M 2 (2*qrad j)
```

- `quadraticCount` · line 2258 · unverified · axioms unavailable

```lean
lemma quadraticCount {M W c : ℕ} (hW : W=8*M^2) (hc : 1≤c) (hc' : c≤2) (l j : ℕ) :
    ((range W).filter (fun b => 1/(2:ℝ)^j ≤ Qamp c l M W b)).card ≤
      2^26*(j+1)^2*(2^j)^4
```

- `layerMajor` · line 2276 · unverified · axioms unavailable

```lean
lemma layerMajor (F : ℕ → ℝ) {s : Finset ℕ} (hF : ∀ b ∈ s, 0 ≤ F b ∧ F b ≤ 1)
    (J m : ℕ) : ∑ b ∈ s, (F b)^m ≤ s.card*(1/(2:ℝ)^J)^m +
      ∑ i ∈ range J, ((s.filter (fun b => 1/(2:ℝ)^(i+1) ≤ F b)).card:ℝ)*(1/(2:ℝ)^i)^m
```

- `fourthCancel` · line 2296 · unverified · axioms unavailable

```lean
lemma fourthCancel {i J : ℕ} (hi : (i:ℝ)+1 ≤ J) :
    (↑(2^26*(i+1+1)^2*(2^(i+1))^4:ℕ):ℝ)*(1/(2:ℝ)^i)^4 ≤
      2^30*((J:ℝ)+1)^2
```

- `fourConst` · line 2307 · unverified · axioms unavailable

```lean
lemma fourConst (x : ℝ) (hx : 0≤x) :
    1+250*(x+1)*(2^30*(250*(x+1)+1)^2) ≤ 2^56*(x+1)^3
```

- `massConst` · line 2311 · unverified · axioms unavailable

```lean
lemma massConst {x t : ℝ} (y z : ℝ) (h1 : 0≤x) (h : x≤t) :
    x^2*y^2*z^2 ≤ t^2*(y^4+z^4)
```

- `fourthSmall` · line 2318 · unverified · axioms unavailable

```lean
lemma fourthSmall {M W c : ℕ} (hM : 0<M) (hW : W=8*M^2) (hc : 1≤c) (hc' : c≤2)
    (l j : ℕ) {s : Finset ℕ} (hs : s ⊆ range W) (hs' : s.card ≤ 2^(1000*(j+1))) :
    ∑ b ∈ s, Qamp c l M W b ^ 4 ≤ (2:ℝ)^56 * (j+1:ℝ)^3
```

- `polyScale` · line 2341 · unverified · axioms unavailable

```lean
lemma polyScale (j : ℕ) : ((j:ℝ)+1+1)^3 ≤ 32*2^j
```

- `massNonneg` · line 2355 · unverified · axioms unavailable

```lean
lemma massNonneg (H W b : ℕ) : 0 ≤ mass H W b
```

- `massBand` · line 2358 · unverified · axioms unavailable

```lean
lemma massBand {H W j : ℕ} {s : Finset ℕ} (hH : 0<H) (hW : W=8*H^4)
    (hs : s ⊆ range W) (hx : ∀ b ∈ s, Xamp H W b ≤ 1/2^j)
    (hl : ∀ b ∈ s, 1/(2:ℝ)^(j+1) ≤ Xamp H W b) :
    ∑ b ∈ s, mass H W b ≤ 2^62/2^j
```

- `massLe` · line 2382 · unverified · axioms unavailable

```lean
lemma massLe {H W b : ℕ} (hH : 0<H) : mass H W b ≤ Xamp H W b ^ 2
```

- `massTail` · line 2390 · unverified · axioms unavailable

```lean
lemma massTail {H W : ℕ} (hH : 0<H) (hW : W=8*H^4)
    (j : ℕ) (s : Finset ℕ) (hs : s ⊆ range W) (hx : ∀ b ∈ s, Xamp H W b ≤ 1/2^j) :
    ∑ b ∈ s, mass H W b ≤ (2:ℝ)^63/2^j
```

- `massTotal` · line 2423 · unverified · axioms unavailable

```lean
lemma massTotal {H W : ℕ} (hH : 0<H) (hW : W=8*H^4) :
    ∑ b ∈ range W, mass H W b ≤ (2:ℝ)^63
```

- `phaseSmall` · line 2434 · unverified · axioms unavailable

```lean
lemma phaseSmall {t H W b j : ℕ} (hH : rad j<H) (ht : ShiftOK H j t)
    (hb : 1/(2:ℝ)^j ≤ Xamp H W b) : ‖phase (t*freq W b)-1‖ ≤ 1/(2:ℝ)^j
```

- `shiftBound` · line 2457 · unverified · axioms unavailable

```lean
lemma shiftBound {H W j t : ℕ} (hH : rad j < H) (hW : W=8*H^4) (ht : ShiftOK H j t) :
    ∑ b ∈ range W, shiftCost H W t b ≤ (2:ℝ)^66/2^j
```

- `phaseScale` · line 2487 · unverified · axioms unavailable

```lean
lemma phaseScale (x : ℝ) (n : ℕ) : phase (n*x) = phase x ^ n
```

- `nontrivial` · line 2494 · unverified · axioms unavailable

```lean
lemma nontrivial {x : ℝ} (hx : -1 < x) (hx' : x < 1) (hx0 : x ≠ 0) :
    phase x ≠ 1
```

- `gridChar` · line 2505 · unverified · axioms unavailable

```lean
lemma gridChar {W i j : ℕ} (hi : i<W) (hj : j<W) :
    ∑ b ∈ range W, phase (((i:ℝ)-j)*freq W b) = if i=j then (W:ℂ) else 0
```

- `specParseval` · line 2532 · unverified · axioms unavailable

```lean
lemma specParseval {s : Finset ℕ} {W : ℕ} (hs : s ⊆ range W) :
    ∑ b ∈ range W, ‖spec s W b‖^2 = (W:ℝ)*s.card
```

- `seriesFactor` · line 2557 · unverified · axioms unavailable

```lean
lemma seriesFactor (H W b : ℕ) :
    series H W b = wave (fun i => freq W b*i^4) H *
      wave (fun i => 1*freq W b*i^2+0*freq W b*i) (H^2) *
      wave (fun i => 2*freq W b*i^2+1*freq W b*i) (H^2)
```

- `seriesNorm` · line 2575 · unverified · axioms unavailable

```lean
lemma seriesNorm {H : ℕ} (hH : 0<H) (W b : ℕ) :
    ‖series H W b‖^2 = (H:ℝ)^10*mass H W b
```

- `valueBound` · line 2582 · unverified · axioms unavailable

```lean
lemma valueBound {H : ℕ} {p : ℕ × ℕ × ℕ} (h : p ∈ triples H) : value p < 5*H^4
```

- `visitsEq` · line 2597 · unverified · axioms unavailable

```lean
lemma visitsEq {s : Finset ℕ} {H W t : ℕ} (hW : W=8*H^4)
    (ht : t ≤ H^4) (hs : s ⊆ range W) :
    (visits H t s:ℂ)*W =
      ∑ b ∈ range W, (phase (t*freq W b)*series H W b) * starRingEnd ℂ (spec s W b)
```

- `visitsDiff` · line 2626 · unverified · axioms unavailable

```lean
lemma visitsDiff {s : Finset ℕ} {H W t : ℕ} (hW : W=8*H^4)
    (ht : t ≤ H^4) (hs : s ⊆ range W) :
    ((visits H t s:ℂ)-visits H 0 s)*W =
      ∑ b ∈ range W, ((phase (t*freq W b)-1)*series H W b) * starRingEnd ℂ (spec s W b)
```

- `shiftSize` · line 2635 · unverified · axioms unavailable

```lean
lemma shiftSize {H j t : ℕ} (ht : ShiftOK H j t) : t≤H^4
```

- `visitsBound` · line 2638 · unverified · axioms unavailable

```lean
lemma visitsBound {s : Finset ℕ} {H W j t : ℕ} (hH : rad j<H) (hW : W=8*H^4)
    (ht : ShiftOK H j t) (hs : s ⊆ range W) :
    ((visits H t s:ℝ)-visits H 0 s)^2 ≤ (H:ℝ)^10*(2^66/2^j)
```

### [`apptest.lean`](lean/unverified/apptest.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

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

### [`bits.lean`](lean/unverified/bits.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`bittest.lean`](lean/unverified/bittest.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `finitePairs` · line 16 · unverified · axioms unavailable

```lean
lemma finitePairs (n : ℕ) : Set.Finite {t : ℕ × ℕ | P n t.1 t.2}
```

- `base_sound` · line 51 · unverified · axioms unavailable

```lean
lemma base_sound {k n : ℕ} (h : (bases k).testBit n) :
    ∃ j : ℕ, j^2 = n ∨ j*(3*j-1)/2 = n
```

- `first` · line 63 · unverified · axioms unavailable

```lean
lemma first {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
    (h : (shifts a f m).1.testBit n) :
    ∃ i < m, ∃ r, f i + r = n ∧ a.1.testBit r
```

- `second` · line 76 · unverified · axioms unavailable

```lean
lemma second {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
    (h : (shifts a f m).2.testBit n) :
    (∃ i r, f i + r = n ∧ a.2.testBit r) ∨
    (∃ i j r s, i ≠ j ∧ f i + r = n ∧ f j + s = n ∧ a.1.testBit r ∧ a.1.testBit s)
```

- `realize` · line 91 · unverified · axioms unavailable

```lean
lemma realize {x k i r n : ℕ} (he : x^4 + (tri i + r) = n) (hb : (bases k).testBit r) :
    P n x (i+1)
```

- `realizeTri` · line 100 · unverified · axioms unavailable

```lean
lemma realizeTri {x k y r n : ℕ} (he : x^4+r = n)
    (hb : (shifts (bases k,0) tri y).1.testBit r) :
    ∃ i, P n x i
```

- `positive` · line 106 · unverified · axioms unavailable

```lean
lemma positive {k y x n : ℕ} (h : (cover k y x).1.testBit n) : 0 < a n
```

- `multiple` · line 111 · unverified · axioms unavailable

```lean
lemma multiple {k y x n : ℕ} (h : (cover k y x).2.testBit n) : 1 < a n
```

- `cert_sound` · line 122 · unverified · axioms unavailable

```lean
lemma cert_sound {k y x N : ℕ} (hc : cert k y x N) (n : ℕ) (hn : 0 < n) (hlt : n < N) :
    (0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ))
```

- `checked` · line 149 · unverified · axioms unavailable

```lean
lemma checked : cert 1024 1448 32 1048576
```

- `prefixRange` · line 151 · unverified · axioms unavailable

```lean
lemma prefixRange (n : ℕ) (hn : 0 < n) (hlt : n < 1048576) :
    (0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ))
```

### [`both.lean`](lean/unverified/both.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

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

- `goodPair` · line 809 · unverified · axioms unavailable

```lean
lemma goodPair {n x : ℕ} (h : GoodShift n x) : ∃ y, P n x y
```

- `primorialDiv` · line 823 · unverified · axioms unavailable

```lean
lemma primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ s, p^(n/p)) ∣ n.factorial
```

- `logSum` · line 843 · unverified · axioms unavailable

```lean
lemma logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ s, (↑(n/p):ℝ) * Real.log p ≤ (n:ℝ) * Real.log n
```

- `sumWeights` · line 854 · unverified · axioms unavailable

```lean
lemma sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z^2 ∧ w p * p ≤ 32) :
    ∑ p ∈ s, w p ≤ 128
```

- `rate_pos` · line 890 · unverified · axioms unavailable

```lean
lemma rate_pos (p : ℕ) : 0 < rate p
```

- `width_le` · line 893 · unverified · axioms unavailable

```lean
lemma width_le (p : ℕ) : width p ≤ 8
```

- `width_ge` · line 894 · unverified · axioms unavailable

```lean
lemma width_ge (p : ℕ) : 4 ≤ width p
```

- `tBound` · line 904 · unverified · axioms unavailable

```lean
lemma tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : Correct w z s) :
    T w z s ≤ 2^192
```

- `admissible` · line 932 · unverified · axioms unavailable

```lean
lemma admissible {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2 ∧ 3 ≤ rate p * (1-w p)
```

- `half` · line 947 · unverified · axioms unavailable

```lean
lemma half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2
```

- `largeFactor` · line 950 · unverified · axioms unavailable

```lean
lemma largeFactor (r w : ℝ) (hw : 0 ≤ w) (hr : 3 ≤ r*(1-w)) :
    1 + 2*w ≤ (1+r*w)*(1-w)
```

- `vPos` · line 953 · unverified · axioms unavailable

```lean
lemma vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < V w s
```

- `tPos` · line 956 · unverified · axioms unavailable

```lean
lemma tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < T w z s
```

- `compareV` · line 963 · unverified · axioms unavailable

```lean
lemma compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) :
    V w (s.filter (· ≤ z)) ≤ T w z s * V w s
```

- `restrictApprox` · line 996 · unverified · axioms unavailable

```lean
lemma restrictApprox {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
    (ha : Approx F w u (insert p P) X D) (hp : p ∉ P) :
    Approx F w (u.filter (fun i => F p i)) P (X*w p) (D*(p*w p))
```

- `siftDiff` · line 1007 · unverified · axioms unavailable

```lean
lemma siftDiff (F : Event) (u P : Finset ℕ) (p : ℕ) :
    ((sift F u (insert p P)).card:ℝ) =
      (sift F u P).card - ((sift F (u.filter (fun i => F p i)) P).card : ℝ)
```

- `estimateTwo` · line 1024 · unverified · axioms unavailable

```lean
lemma estimateTwo : Estimate 2
```

- `estimateSmall` · line 1043 · unverified · axioms unavailable

```lean
lemma estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w b P)
    {k : ℕ} {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+k) ≤ X) (ha : Approx F w u P X D) :
    2^k * |((sift F u P).card:ℝ) - X*V w P| ≤ X*V w P
```

- `estimateStart` · line 1064 · unverified · axioms unavailable

```lean
lemma estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w (b^2) P)
    {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+0) ≤ X) (ha : Approx F w u P X D) :
    2^0 * |((sift F u P).card:ℝ) - X*V w P| ≤ 2*T w (b^2) P*(X*V w P)
```

- `combine` · line 1101 · unverified · axioms unavailable

```lean
lemma combine {r x y X T w V : ℝ} {k : ℕ}
    (h1 : 2^(k+1)*|x-X*V| ≤ 2*T*(X*V))
    (h2 : 2^k*|y-X*w*V| ≤ 2*T*(X*w*V))
    (hw : 0 ≤ w) (hl : 3 ≤ r*(1-w)) :
    2^(k+1)*|x-y-X*((1-w)*V)| ≤ 2*((1+r*w)*T)*(X*((1-w)*V))
```

- `estimateStep` · line 1115 · unverified · axioms unavailable

```lean
lemma estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) : Estimate (b^2)
```

- `ceiling` · line 1164 · unverified · axioms unavailable

```lean
lemma ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b^2 ∧ Estimate b
```

- `positive` · line 1184 · unverified · axioms unavailable

```lean
lemma positive {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ}
    (hz : 2 ≤ Z)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p*p ≤ width p)
    (hx : Z^800 ≤ X) (ha : Approx F w u P X 1) : (sift F u P).Nonempty
```

- `combineCongr` · line 1205 · unverified · axioms unavailable

```lean
lemma combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ p ∈ s, x ≡ a [MOD p]) : x ≡ a [MOD ∏ p ∈ s, p]
```

- `residueError` · line 1219 · unverified · axioms unavailable

```lean
lemma residueError (N m a : ℕ) (hm : 0 < m) :
    |(((range N).filter (fun x => x ≡ a [MOD m])).card:ℝ) - N/(m:ℝ)| ≤ 1
```

- `tupleError` · line 1269 · unverified · axioms unavailable

```lean
lemma tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p)
    (t : (p : ℕ) → p ∈ Q → ZMod p) :
    |(((range N).filter (fun i => tuple Q i = t)).card:ℝ) - N/((∏ p ∈ Q, p : ℕ):ℝ)| ≤ 1
```

- `approximation` · line 1300 · unverified · axioms unavailable

```lean
lemma approximation (A : Residues) (N : ℕ) (P : Finset ℕ)
    (hs : ∀ p ∈ P, Nat.Prime p) : Approx (event A) (weight A) (range N) P N 1
```

- `avoidSet` · line 1324 · unverified · axioms unavailable

```lean
lemma avoidSet {P : Finset ℕ} {Z N : ℕ} (A : Residues) (hz : 2 ≤ Z) (hN : Z^800 ≤ N)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ width p) :
    ∃ i < N, ∀ p ∈ P, (i:ZMod p) ∉ A p
```

- `quarticCard` · line 1346 · unverified · axioms unavailable

```lean
lemma quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (quarticSet n a p).card ≤ 4
```

- `quarticMem` · line 1352 · unverified · axioms unavailable

```lean
lemma quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p)
    (he : n = (a+385*i)^4+r) (hd : p ∣ 8*r+1) : (i:ZMod p) ∈ quarticSet n a p
```

- `roughProgression` · line 1373 · unverified · axioms unavailable

```lean
lemma roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
    ∃ i < Z^800, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8*r+1
```

- `relative` · line 1389 · unverified · axioms unavailable

```lean
lemma relative {A : Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hd : 0 ≤ D) (hx : D*(Z:ℝ)^800 ≤ X)
    (ha : Approx (event A) (weight A) u P X D) :
    let M
```

- `extraCost` · line 1415 · unverified · axioms unavailable

```lean
lemma extraCost {A : Residues} {P : Finset ℕ} {Z q R : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hq : q.Prime) (hl : Z < q) (hb : (A q).card ≤ R) :
    (((sift (event A) (range (Z^801)) P).filter (fun i => event A q i)).card:ℝ)
      ≤ 2 * R * (Z:ℝ)^800 * V (weight A) P
```

- `avoidMore` · line 1459 · unverified · axioms unavailable

```lean
lemma avoidMore {A : Residues} {P E : Finset ℕ} {Z R : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hE : ∀ p ∈ E, p.Prime ∧ Z < p ∧ (A p).card ≤ R)
    (hsize : 4*R*E.card < Z) :
    ∃ i < Z^801, ∀ p ∈ P ∪ E, (i:ZMod p) ∉ A p
```

- `roughExtra` · line 1508 · unverified · axioms unavailable

```lean
lemma roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ)
    (hE : 16 * E.card < Z) :
    ∃ i < Z^801, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → (p ≤ Z ∨ p ∈ E) → ¬p ∣ 8*r+1
```

- `fiveTable` · line 1541 · unverified · axioms unavailable

```lean
lemma fiveTable : ∀ t : ZMod 125,
      let u
```

- `atFive` · line 1547 · unverified · axioms unavailable

```lean
lemma atFive (n : ℕ) : ∃ i, LocalChoice n 125 i
```

- `atSeven` · line 1580 · unverified · axioms unavailable

```lean
lemma atSeven (n : ℕ) : ∃ i, LocalChoice n 7 i
```

- `atOther` · line 1609 · unverified · axioms unavailable

```lean
lemma atOther {p : ℕ} [NeZero p] (h : Pass p) (h7 : p ≠ 7) (h125 : p ≠ 125) (n : ℕ) :
    ∃ i, LocalChoice n p i
```

- `baseChoice` · line 1639 · unverified · axioms unavailable

```lean
lemma baseChoice (n p : ℕ) (hp : p ∈ baseSet) : ∃ i, LocalChoice n p i
```

- `stepProd` · line 1646 · unverified · axioms unavailable

```lean
lemma stepProd : step = ∏ p ∈ baseSet, p
```

- `stepNZ` · line 1648 · unverified · axioms unavailable

```lean
lemma stepNZ {p : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p) : (step:ZMod p) ≠ 0
```

- `baseProg` · line 1664 · unverified · axioms unavailable

```lean
lemma baseProg (n : ℕ) :
    ∃ a < step, ∀ x r, n=x^4+r → x ≡ a [MOD step] → Base n r
```

- `quarticSize` · line 1702 · unverified · axioms unavailable

```lean
lemma quarticSize (n a c p : ℕ) (hp : Nat.Prime p) : (quartic n a c p).card ≤ 4
```

- `quarticContains` · line 1708 · unverified · axioms unavailable

```lean
lemma quarticContains {n a p i r c : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p)
    (hc : c = 6 ∨ c = 8) (he : n = (a+step*i)^4+r) (hd : p ∣ c*r+1) :
    (i:ZMod p) ∈ quartic n a c p
```

- `bothSize` · line 1726 · unverified · axioms unavailable

```lean
lemma bothSize (n a p : ℕ) (hp : Nat.Prime p) : (bothSets n a p).card ≤ 8
```

- `roughBoth` · line 1729 · unverified · axioms unavailable

```lean
lemma roughBoth {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) (E : Finset ℕ)
    (hE : 32 * E.card < Z) :
    ∃ i < Z^801, ∀ r, n = (a+step*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 41 ≤ p → (p ≤ Z ∨ p ∈ E) → ¬p ∣ 8*r+1 ∧ ¬p ∣ 6*r+1
```

- `pairedSelection` · line 1755 · unverified · axioms unavailable

```lean
lemma pairedSelection {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + step*Z^801)^4 ≤ n)
    (E : Finset ℕ) (hE : 32*E.card < Z) :
    ∃ x r, L ≤ x ∧ x < L+step*Z^801 ∧ n=x^4+r ∧ Base n r ∧
      ∀ p, Bad 2 (8*r+1) p ∨ Bad 3 (6*r+1) p → Z < p ∧ p ∉ E
```

- `nineteen` · line 1790 · unverified · axioms unavailable

```lean
lemma nineteen (n : ℕ) :
    ∃ x z : ℕ, x<19 ∧ z<19 ∧ x≠z ∧
    ∀ i r, (i=x ∨ i=z) → n=i^4+r → ¬IsSquare r ∧ ¬IsSquare (24*r+1)
```

- `jointFromBase` · line 1820 · unverified · axioms unavailable

```lean
lemma jointFromBase {Z x n r : ℕ} (hl : n < (2*step*(Z+1)^801)^4)
    (he : n = x^4+r) (hb : Base n r)
    (h : ∀ p, Bad 2 (8*r+1) p ∨ Bad 3 (6*r+1) p → Z < p) : Joint n x
```

- `twoJoint` · line 1837 · unverified · axioms unavailable

```lean
lemma twoJoint (n : ℕ) (hn : 1048576 ≤ n) : ∃ x z, x≠z ∧ Joint n x ∧ Joint n z
```

- `memFlaws` · line 1869 · unverified · axioms unavailable

```lean
lemma memFlaws {p d m : ℕ} : p ∈ flaws d m ↔ Bad d m p
```

- `cardDefects` · line 1875 · unverified · axioms unavailable

```lean
lemma cardDefects (d m : ℕ) : (flaws d m).card ≤ defects d m
```

- `defectsBound` · line 1882 · unverified · axioms unavailable

```lean
lemma defectsBound {d m K : ℕ} (hm : 0 < m)
    (hh : ∀ p, Bad d m p → m < p^K) : defects d m < K ∨ K = 0
```

- `stripFlaws` · line 1905 · unverified · axioms unavailable

```lean
lemma stripFlaws {d m : ℕ} (hd0 : d=2 ∨ d=3) (hm : m%2=1) :
    ∃ a b : ℕ, m = (∏ p ∈ flaws d m,p) * (a^2+d*b^2)
```

- `factorsParity` · line 1942 · unverified · axioms unavailable

```lean
lemma factorsParity (d m : ℕ) : defects d m % 2 = (flaws d m).card % 2
```

- `even2` · line 1955 · unverified · axioms unavailable

```lean
lemma even2 (r : ℕ) : (flaws 2 (8*r+1)).card % 2 = 0
```

- `bad3residue` · line 1980 · unverified · axioms unavailable

```lean
lemma bad3residue {r p : ℕ} (hp : Bad 3 (6*r+1) p) : p%3=2
```

- `even3` · line 1986 · unverified · axioms unavailable

```lean
lemma even3 (r : ℕ) : (flaws 3 (6*r+1)).card % 2 = 0
```

- `separate` · line 2006 · unverified · axioms unavailable

```lean
lemma separate (r : ℕ) : Disjoint (flaws 2 (8*r+1)) (flaws 3 (6*r+1))
```

- `zeroFlaws` · line 2015 · unverified · axioms unavailable

```lean
lemma zeroFlaws {m d : ℕ} (hd : d=2 ∨ d=3) (hm : m%2=1)
    (h : (flaws d m).card = 0) : LocalNorm d m
```

- `sevenClear` · line 2024 · unverified · axioms unavailable

```lean
lemma sevenClear {r m : ℕ} (he : 6*r+1 = 7*m) (h : LocalNorm 3 (6*r+1)) :
    LocalNorm 3 m
```

- `narrowJoint` · line 2046 · unverified · axioms unavailable

```lean
lemma narrowJoint {n x : ℕ} (hx : Joint n x) : ∃ r, Narrow n x r ∧
    ((2*step)^4 ≤ n → (∃ k : ℕ, n ≡ k^4+1 [MOD 7]) → 7 ∣ 6*r+1)
```

- `narrowObstruction` · line 2060 · unverified · axioms unavailable

```lean
lemma narrowObstruction {n : ℕ} (hn : 1048576 ≤ n) (hf : a n ≤ 1) (z : ℕ)
    (hz : ∀ i y, P n i y → i=z) :
    ∃ x r, x ≠ z ∧ Narrow n x r ∧
      2 ≤ (flaws 2 (8*r+1)).card ∧
      ((2*step)^4 ≤ n → (∃ k : ℕ, n ≡ k^4+1 [MOD 7]) → 2 ≤ (flaws 3 (6*r+1)).card)
```

### [`checks.lean`](lean/unverified/checks.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`dens.lean`](lean/unverified/dens.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `triIdentity` · line 16 · unverified · axioms unavailable

```lean
lemma triIdentity (y : ℕ) : (2*(y:ℤ)+1)^2 = 8*((y*(y+1)/2:ℕ):ℤ)+1
```

- `finitePairs` · line 21 · unverified · axioms unavailable

```lean
lemma finitePairs (n : ℕ) : Set.Finite {t : ℕ × ℕ | P n t.1 t.2}
```

- `doubleShift` · line 29 · unverified · axioms unavailable

```lean
lemma doubleShift (x y k : ℕ) (h : 0 < y+k) :
    1 < a (x^4 + 9*(k^2 + y*(y+1)/2) + 1)
```

- `fibers` · line 56 · unverified · axioms unavailable

```lean
lemma fibers {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) (hm : ∀ a ∈ s, f a ∈ t) {B : ℕ}
    (h : ∀ b ∈ t, ∀ v : Finset α, (∀ x ∈ v, x ∈ s ∧ f x = b) → v.card ≤ B) :
    s.card ≤ t.card * B
```

- `vandermonde` · line 65 · unverified · axioms unavailable

```lean
lemma vandermonde {x g a b c d e : ℕ} (ha : (g:ℤ) ∣ (a:ℤ)^4-x^4)
    (hb : (g:ℤ) ∣ (b:ℤ)^4-x^4) (hc : (g:ℤ) ∣ (c:ℤ)^4-x^4)
    (hd : (g:ℤ) ∣ (d:ℤ)^4-x^4) (he : (g:ℤ) ∣ (e:ℤ)^4-x^4) :
    (g:ℤ) ∣ ((b:ℤ)-a)*(c-a:ℤ)*(d-a:ℤ)*(e-a:ℤ)*(c-b:ℤ)*
      (d-b:ℤ)*(e-b:ℤ)*(d-c:ℤ)*(e-c:ℤ)*(e-d:ℤ)
```

- `fewRoots` · line 82 · unverified · axioms unavailable

```lean
lemma fewRoots {g t x : ℕ} (hgt : t^10 ≤ g) (s : Finset ℕ) (j : ℕ)
    (hs : ∀ w ∈ s, w / t = j ∧ (g:ℤ) ∣ (w:ℤ)^4-x^4) (ht : 0 < t) :
    s.card ≤ 4
```

- `rootBound` · line 121 · unverified · axioms unavailable

```lean
lemma rootBound {g t H : ℕ} (x : ℕ) (hgt : t^10 ≤ g) (ht : 0 < t) (hh : t ≤ H) :
    (roots x g H).card * t ≤ 8*H
```

- `doubleF` · line 140 · unverified · axioms unavailable

```lean
lemma doubleF (p : Point) : 1 < a (F p)
```

- `coeffs` · line 165 · unverified · axioms unavailable

```lean
lemma coeffs (p : Pair) : (G p:ℤ) * A p = du p ∧ (G p:ℤ) * B p = dv p
```

- `cop` · line 173 · unverified · axioms unavailable

```lean
lemma cop (p : Pair) (hg : 0 < G p) : (A p).natAbs.Coprime (B p).natAbs
```

- `heightBounds` · line 179 · unverified · axioms unavailable

```lean
lemma heightBounds {p : Pair} {M x : ℕ} (hp : Fits M x p) (hg : 0 < G p) :
    0 < height p ∧ height p * G p ≤ M
```

- `collision` · line 198 · unverified · axioms unavailable

```lean
lemma collision {p : Pair} {M x : ℕ} (hp : Fits M x p) :
    (W p:ℤ)^4 - (x:ℤ)^4 = 9*(G p:ℤ)*linearPart p
```

- `collisionLine` · line 211 · unverified · axioms unavailable

```lean
lemma collisionLine {p q : Pair} {M x : ℕ} (hp : Fits M x p) (hq : Fits M x q)
    (hg : 0 < G p) (hw : W p = W q) (hgg : G p = G q) (ha : A p = A q) (hb : B p = B q) :
    A p * (2*(U p:ℤ)-2*U q) + B p * (4*(V p:ℤ)-4*V q) = 0
```

- `extPair` · line 225 · unverified · axioms unavailable

```lean
lemma extPair {p q : Pair} {M x : ℕ} (hp : Fits M x p) (hq : Fits M x q)
    (hw : W p = W q) (hgg : G p = G q) (ha : A p = A q) (hb : B p = B q)
    (hu : U p = U q) (hv : V p = V q) : p = q
```

- `copDiv` · line 236 · unverified · axioms unavailable

```lean
lemma copDiv {a b s t : ℤ} (hc : a.natAbs.Coprime b.natAbs)
    (h : a*s+b*t = 0) : (a.natAbs:ℤ) ∣ t
```

- `divEqual` · line 245 · unverified · axioms unavailable

```lean
lemma divEqual {a b h : ℕ} (hd : (h:ℤ) ∣ (a:ℤ)-b) (he : a/h = b/h) : a = b
```

- `strip_card` · line 255 · unverified · axioms unavailable

```lean
lemma strip_card {h : ℕ} (hh : 0 < h) : (strip h).card ≤ 12*h
```

- `strip_mem` · line 263 · unverified · axioms unavailable

```lean
lemma strip_mem (p : Pair) : (A p,B p) ∈ strip (height p)
```

- `slotInj` · line 271 · unverified · axioms unavailable

```lean
lemma slotInj {p q : Pair} {M x : ℕ} (hp : Fits M x p) (hq : Fits M x q)
    (hg : 0 < G p) (hw : W p = W q) (hgg : G p = G q) (ha : A p = A q) (hb : B p = B q)
    (he : slot p = slot q) : p = q
```

- `heightCount` · line 298 · unverified · axioms unavailable

```lean
lemma heightCount {M x w g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hm : h ≤ M)
    (s : Finset Pair) (hs : ∀ p ∈ s, Fits M x p ∧ W p=w ∧ G p=g ∧ height p=h) :
    s.card ≤ 60*M
```

- `fixedCount` · line 325 · unverified · axioms unavailable

```lean
lemma fixedCount {M x w g : ℕ} (hg : 0 < g) (s : Finset Pair)
    (hs : ∀ p ∈ s, Fits M x p ∧ W p=w ∧ G p=g) :
    s.card ≤ M/g * (60*M)
```

- `chunkCount` · line 347 · unverified · axioms unavailable

```lean
lemma chunkCount {H t g x : ℕ} (ht : 0 < t) (htH : t ≤ H) (htg : t^10 ≤ g)
    (s : Finset Pair) (hs : ∀ p ∈ s, Valid H x p ∧ G p=g) :
    s.card ≤ (8*H/t) * (H^2/t^10 * (60*H^2))
```

- `bandCount` · line 368 · unverified · axioms unavailable

```lean
lemma bandCount {H t x : ℕ} (ht : 0 < t) (htH : t ≤ H)
    (s : Finset Pair) (hs : ∀ p ∈ s, Valid H x p ∧ t^10 ≤ G p ∧ G p < (2*t)^10) :
    s.card * t ≤ 491520 * H^5
```

- `offCount` · line 387 · unverified · axioms unavailable

```lean
lemma offCount {H x t : ℕ} (ht : 0 < t)
    (s : Finset Pair) (hs : ∀ p ∈ s, Valid H x p ∧ t^10 ≤ G p) :
    s.card * t ≤ 983040 * H^5
```

- `diagCount` · line 416 · unverified · axioms unavailable

```lean
lemma diagCount {H x : ℕ} (s : Finset Pair)
    (hs : ∀ p ∈ s, Valid H x p ∧ G p = 0) : s.card ≤ H^4
```

- `collisionCount` · line 445 · unverified · axioms unavailable

```lean
lemma collisionCount {H : ℕ} (s : Finset Pair)
    (hs : ∀ p ∈ s, X p < H ∧ Valid H (X p) p) : s.card ≤ 983041 * H^6
```

- `imageSquare` · line 469 · unverified · axioms unavailable

```lean
lemma imageSquare (s : Finset Point) :
    s.card ^ 2 ≤ (s.image F).card * ((s ×ˢ s).filter (fun p => F p.1 = F p.2)).card
```

- `boxLower` · line 490 · unverified · axioms unavailable

```lean
lemma boxLower (H : ℕ) : H^4 ≤ 983041 * ((box H).image F).card
```

- `boxUpper` · line 508 · unverified · axioms unavailable

```lean
lemma boxUpper {H : ℕ} {p : Point} (hp : p ∈ box H) : F p < 64*H^4
```

- `manyDouble` · line 522 · unverified · axioms unavailable

```lean
lemma manyDouble (H : ℕ) :
    H^4 ≤ 983041 * ((range (64*H^4)).filter (fun n => 1 < a n)).card
```

### [`edgetest.lean`](lean/unverified/edgetest.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `slopeEq` · line 14 · unverified · axioms unavailable

```lean
lemma slopeEq {x y a b A c : ℝ} (hx : a^2+c*x^4=A) (hy : b^2+c*y^4=A)
    (hxy : x < y) :
    (y-x)*slope x y a b=a-b ∧
    (a+b)*slope x y a b = c*h3 x y
```

- `bendEq` · line 24 · unverified · axioms unavailable

```lean
lemma bendEq {x y z a b e c u v : ℝ} (hx : (y-x)*u=a-b) (hy : (z-y)*v=b-e)
    (hu : (a+b)*u=c*h3 x y) (hv : (b+e)*v=c*h3 y z) (hxz : x<z) :
    (z-x)*bend x z u v=v-u ∧
    (a+e)*bend x z u v=c*h2 x y z+u*v
```

- `thirdEq` · line 35 · unverified · axioms unavailable

```lean
lemma thirdEq {x y z w a b e f c u v q i j : ℝ}
    (hx : (y-x)*u=a-b) (hz : (w-z)*q=e-f)
    (hi : (z-x)*i=v-u) (hj : (w-y)*j=q-v)
    (hi' : (a+e)*i=c*h2 x y z+u*v) (hj' : (b+f)*j=c*h2 y z w+v*q) :
    (a+f)*(j-i)=(w-x)*(c*(x+y+z+w)+u*j+i*q)
```

- `slopeBound` · line 43 · unverified · axioms unavailable

```lean
lemma slopeBound {x y a b u t c : ℝ}
    (hx : 0≤x) (hxy : x < y) (hy : y≤t^32) (ht : 1≤t)
    (ha : t^62≤a) (hb : t^62≤b) (hc : 0 < c) (hc' : c≤24)
    (hu : (a+b)*u=c*h3 x y) : 0 < u ∧ u≤96*t^34
```

- `bendBound` · line 63 · unverified · axioms unavailable

```lean
lemma bendBound {x y z a e u v i t c : ℝ}
    (hx : 0≤x) (hxy : x < y) (hyz : y < z) (hz : z≤t^32) (ht : 1≤t)
    (ha : t^62≤a) (he : t^62≤e) (hc : 0 < c) (hc' : c≤24)
    (hu : 0 < u ∧ u≤96*t^34) (hv : 0 < v ∧ v≤96*t^34)
    (hi : (a+e)*i=c*h2 x y z+u*v) : 0 < i ∧ i≤9360*t^6
```

- `thirdInt` · line 96 · unverified · axioms unavailable

```lean
lemma thirdInt {x y z w a b e f : ℕ} {u v q i j : ℝ}
    (hx : ((y:ℝ)-x)*u=(a:ℝ)-b) (hy : ((z:ℝ)-y)*v=(b:ℝ)-e) (hz : ((w:ℝ)-z)*q=(e:ℝ)-f)
    (hi : ((z:ℝ)-x)*i=v-u) (hj : ((w:ℝ)-y)*j=q-v) :
    ∃ k : ℤ, det x y z w*(j-i) = k
```

- `thirdImpossible` · line 112 · unverified · axioms unavailable

```lean
lemma thirdImpossible {x y z w a f c i j u q t : ℝ}
    (hx : 0≤x) (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w≤t^32) (ht : 4≤t)
    (hc : 0 < c) (hc' : c≤24) (hgap : w-x<t) (ha : t^62≤a) (hf : t^62≤f)
    (hi : 0 < i ∧ i≤9360*t^6) (hj : 0 < j ∧ j≤9360*t^6)
    (hu : 0 < u ∧ u≤96*t^34) (hq : 0 < q ∧ q≤96*t^34)
    (he : (a+f)*(j-i)=(w-x)*(c*(x+y+z+w)+u*j+i*q))
    (hInt : ∃ k : ℤ, det x y z w*(j-i) = k) : False
```

- `fourSmall` · line 169 · unverified · axioms unavailable

```lean
lemma fourSmall {t c A x y z w a b e f : ℕ}
    (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w≤t^32) (ht : 4≤t)
    (hc : 0 < c) (hc' : c≤24) (hgap : w<x+t)
    (ha : t^62≤a) (hb : t^62≤b) (he : t^62≤e) (hf : t^62≤f)
    (hx1 : a^2+c*x^4=A) (hy1 : b^2+c*y^4=A) (hz1 : e^2+c*z^4=A) (hw1 : f^2+c*w^4=A) : False
```

- `chunk` · line 204 · unverified · axioms unavailable

```lean
lemma chunk {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x ≤ t^32 ∧ x/t=j ∧ t^62≤f x ∧ (f x)^2+c*x^4=A) : s.card ≤ 3
```

- `farEnd` · line 221 · unverified · axioms unavailable

```lean
lemma farEnd {t c A : ℕ} (ht : 4≤t) (hc : 0 < c)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, t^31≤x ∧ f x<t^62 ∧ (f x)^2+c*x^4=A) :
    s.card ≤ t^31
```

- `highCount` · line 248 · unverified · axioms unavailable

```lean
lemma highCount {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x ≤ t^32 ∧ t^62≤f x ∧ (f x)^2+c*x^4=A) :
    s.card ≤ (t^31+1)*3
```

- `sparse` · line 268 · unverified · axioms unavailable

```lean
lemma sparse {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (hs : ∀ x ∈ s, x ≤ t^32 ∧ ∃ y : ℕ, y^2+c*x^4=A) :
    s.card ≤ 6*t^31
```

### [`exp.lean`](lean/unverified/exp.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `exp1` · line 3 · unverified · axioms unavailable

```lean
lemma exp1 (n Z : ℕ) (hl : n < (770*(Z+1)^800)^4) : 8*n+1 < 9 * (770*(Z+1)^800)^4
```

- `exp2` · line 5 · unverified · axioms unavailable

```lean
lemma exp2 (p Z : ℕ) (h2 : 9 ≤ p^2) (h7 : 770 ≤ p^7) (hz : Z < p) :
    9 * (770*(Z+1)^800)^4 ≤ p^2 * (p^7*p^800)^4
```

- `exp3` · line 9 · unverified · axioms unavailable

```lean
lemma exp3 (p : ℕ) : p^2 * (p^7*p^800)^4 = p^3230
```

### [`extest.lean`](lean/unverified/extest.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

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

- `compareV` · line 150 · unverified · axioms unavailable

```lean
lemma compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) :
    V w (s.filter (· ≤ z)) ≤ T w z s * V w s
```

- `restrictApprox` · line 183 · unverified · axioms unavailable

```lean
lemma restrictApprox {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
    (ha : Approx F w u (insert p P) X D) (hp : p ∉ P) :
    Approx F w (u.filter (fun i => F p i)) P (X*w p) (D*(p*w p))
```

- `siftDiff` · line 194 · unverified · axioms unavailable

```lean
lemma siftDiff (F : Event) (u P : Finset ℕ) (p : ℕ) :
    ((sift F u (insert p P)).card:ℝ) =
      (sift F u P).card - ((sift F (u.filter (fun i => F p i)) P).card : ℝ)
```

- `estimateTwo` · line 211 · unverified · axioms unavailable

```lean
lemma estimateTwo : Estimate 2
```

- `estimateSmall` · line 230 · unverified · axioms unavailable

```lean
lemma estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w b P)
    {k : ℕ} {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+k) ≤ X) (ha : Approx F w u P X D) :
    2^k * |((sift F u P).card:ℝ) - X*V w P| ≤ X*V w P
```

- `estimateStart` · line 251 · unverified · axioms unavailable

```lean
lemma estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w (b^2) P)
    {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+0) ≤ X) (ha : Approx F w u P X D) :
    2^0 * |((sift F u P).card:ℝ) - X*V w P| ≤ 2*T w (b^2) P*(X*V w P)
```

- `combine` · line 288 · unverified · axioms unavailable

```lean
lemma combine {r x y X T w V : ℝ} {k : ℕ}
    (h1 : 2^(k+1)*|x-X*V| ≤ 2*T*(X*V))
    (h2 : 2^k*|y-X*w*V| ≤ 2*T*(X*w*V))
    (hw : 0 ≤ w) (hl : 3 ≤ r*(1-w)) :
    2^(k+1)*|x-y-X*((1-w)*V)| ≤ 2*((1+r*w)*T)*(X*((1-w)*V))
```

- `estimateStep` · line 302 · unverified · axioms unavailable

```lean
lemma estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) : Estimate (b^2)
```

- `ceiling` · line 351 · unverified · axioms unavailable

```lean
lemma ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b^2 ∧ Estimate b
```

- `positive` · line 371 · unverified · axioms unavailable

```lean
lemma positive {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ}
    (hz : 2 ≤ Z)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p*p ≤ width p)
    (hx : Z^800 ≤ X) (ha : Approx F w u P X 1) : (sift F u P).Nonempty
```

- `combineCongr` · line 392 · unverified · axioms unavailable

```lean
lemma combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ p ∈ s, x ≡ a [MOD p]) : x ≡ a [MOD ∏ p ∈ s, p]
```

- `residueError` · line 406 · unverified · axioms unavailable

```lean
lemma residueError (N m a : ℕ) (hm : 0 < m) :
    |(((range N).filter (fun x => x ≡ a [MOD m])).card:ℝ) - N/(m:ℝ)| ≤ 1
```

- `tupleError` · line 456 · unverified · axioms unavailable

```lean
lemma tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p)
    (t : (p : ℕ) → p ∈ Q → ZMod p) :
    |(((range N).filter (fun i => tuple Q i = t)).card:ℝ) - N/((∏ p ∈ Q, p : ℕ):ℝ)| ≤ 1
```

- `approximation` · line 487 · unverified · axioms unavailable

```lean
lemma approximation (A : Residues) (N : ℕ) (P : Finset ℕ)
    (hs : ∀ p ∈ P, Nat.Prime p) : Approx (event A) (weight A) (range N) P N 1
```

- `avoidSet` · line 511 · unverified · axioms unavailable

```lean
lemma avoidSet {P : Finset ℕ} {Z N : ℕ} (A : Residues) (hz : 2 ≤ Z) (hN : Z^800 ≤ N)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ width p) :
    ∃ i < N, ∀ p ∈ P, (i:ZMod p) ∉ A p
```

- `quarticCard` · line 533 · unverified · axioms unavailable

```lean
lemma quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (quarticSet n a p).card ≤ 4
```

- `quarticMem` · line 539 · unverified · axioms unavailable

```lean
lemma quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p)
    (he : n = (a+385*i)^4+r) (hd : p ∣ 8*r+1) : (i:ZMod p) ∈ quarticSet n a p
```

- `roughProgression` · line 560 · unverified · axioms unavailable

```lean
lemma roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
    ∃ i < Z^800, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8*r+1
```

- `relative` · line 576 · unverified · axioms unavailable

```lean
lemma relative {A : Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hd : 0 ≤ D) (hx : D*(Z:ℝ)^800 ≤ X)
    (ha : Approx (event A) (weight A) u P X D) :
    let M
```

- `extraCost` · line 602 · unverified · axioms unavailable

```lean
lemma extraCost {A : Residues} {P : Finset ℕ} {Z q R : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hq : q.Prime) (hl : Z < q) (hb : (A q).card ≤ R) :
    (((sift (event A) (range (Z^801)) P).filter (fun i => event A q i)).card:ℝ)
      ≤ 2 * R * (Z:ℝ)^800 * V (weight A) P
```

- `avoidMore` · line 646 · unverified · axioms unavailable

```lean
lemma avoidMore {A : Residues} {P E : Finset ℕ} {Z R : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hE : ∀ p ∈ E, p.Prime ∧ Z < p ∧ (A p).card ≤ R)
    (hsize : 4*R*E.card < Z) :
    ∃ i < Z^801, ∀ p ∈ P ∪ E, (i:ZMod p) ∉ A p
```

- `roughExtra` · line 695 · unverified · axioms unavailable

```lean
lemma roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ)
    (hE : 16 * E.card < Z) :
    ∃ i < Z^801, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → (p ≤ Z ∨ p ∈ E) → ¬p ∣ 8*r+1
```

### [`four.lean`](lean/unverified/four.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `closeTwo` · line 12 · unverified · axioms unavailable

```lean
lemma closeTwo {s : Finset ℕ} {ε : ℝ} (e : ℕ → ℝ)
    (hε : 0 < ε) (hL : 2 ≤ s.card) (he : ∀ h ∈ s, |e h| ≤ ε) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ |e j-e i| * s.card ≤ 5*ε
```

- `firstDenom` · line 43 · unverified · axioms unavailable

```lean
lemma firstDenom {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ range M)
    (hε : 0 < ε) (hL : 2 ≤ s.card)
    (he : ∀ h ∈ s, Near (h*α) ε) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ∧ Near (q*α) (5*ε/s.card)
```

- `minimalGap` · line 54 · unverified · axioms unavailable

```lean
lemma minimalGap {α T : ℝ} {q i j : ℕ} {a b c : ℤ}
    (ha : |q*α-a| ≤ T)
    (hmin : ∀ m : ℕ, 0 < m → m < q → ¬Near (m*α) T)
    (hij : i<j) (hd : j-i<q) (ht : (q:ℤ)*b-a*i = q*c-a*j) : False
```

- `integerCount` · line 72 · unverified · axioms unavailable

```lean
lemma integerCount (R : ℝ) (hr : 0 ≤ R) :
    ((Icc (-⌊R⌋) ⌊R⌋).card : ℝ) ≤ 2*R+1
```

- `concentration` · line 81 · unverified · axioms unavailable

```lean
lemma concentration {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ range M)
    (hε : 0 < ε) (hL : 2 ≤ s.card) (hsize : 32*M*ε < s.card)
    (he : ∀ h ∈ s, Near (h*α) ε) :
    ∃ q : ℕ, 0 < q ∧ q*s.card ≤ 8*M ∧ Near (q*α) (5*ε/s.card)
```

- `phase_add` · line 147 · unverified · axioms unavailable

```lean
lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y
```

- `phase_norm` · line 154 · unverified · axioms unavailable

```lean
lemma phase_norm (x : ℝ) : ‖phase x‖ = 1
```

- `phase_int` · line 156 · unverified · axioms unavailable

```lean
lemma phase_int (a : ℤ) : phase a = 1
```

- `phase_neg` · line 162 · unverified · axioms unavailable

```lean
lemma phase_neg (x : ℝ) : phase (-x) = starRingEnd ℂ (phase x)
```

- `phase_sub` · line 167 · unverified · axioms unavailable

```lean
lemma phase_sub (x y : ℝ) : phase (x-y) = phase x * starRingEnd ℂ (phase y)
```

- `waveBound` · line 170 · unverified · axioms unavailable

```lean
lemma waveBound (P : ℕ → ℝ) (N : ℕ) : ‖wave P N‖ ≤ N
```

- `phaseLower` · line 174 · unverified · axioms unavailable

```lean
lemma phaseLower (x : ℝ) : 4*|x-round x| ≤ ‖phase x-1‖
```

- `linearBound` · line 192 · unverified · axioms unavailable

```lean
lemma linearBound {P : ℕ → ℝ} {α β : ℝ} (h : ∀ i, P i = α*i+β) (N : ℕ) :
    ‖wave P N‖*|α-round α| ≤ 1
```

- `triangleSum` · line 212 · unverified · axioms unavailable

```lean
lemma triangleSum (P : ℕ → ℝ) (N : ℕ) :
    ‖wave P N‖^2 ≤ 2 * ∑ h ∈ range N, ‖wave (delta P h) (N-h)‖
```

- `scale_pos` · line 260 · unverified · axioms unavailable

```lean
lemma scale_pos {M : ℕ} (hM : 0<M) (i : ℕ) : 0 < scale M i
```

- `levelBound` · line 264 · unverified · axioms unavailable

```lean
lemma levelBound (F : ℕ → ℝ) {M N : ℕ} (hM : 0<M) (hf : ∀ h, F h ≤ M) (J : ℕ) :
    ∑ h ∈ range N, F h ≤ N * scale M J +
      ∑ j ∈ range J, (level F N M j).card * scale M j
```

- `largeLevel` · line 283 · unverified · axioms unavailable

```lean
lemma largeLevel {P : ℕ → ℝ} {N M K J : ℕ} (hN : N≤M) (hM : 0<M) (hk : 0<K)
    (hJ : 4*K^2 ≤ 2^J) (h : (M:ℝ) ≤ K*‖wave P N‖) :
    let F (i : ℕ)
```

- `Near.mono` · line 331 · unverified · axioms unavailable

```lean
lemma Near.mono {x t r : ℝ} (h : Near x t) (ht : t ≤ r) : Near x r
```

- `quadraticInverse` · line 335 · unverified · axioms unavailable

```lean
lemma quadraticInverse {P : ℕ → ℝ} {N M K J : ℕ} {α β γ : ℝ}
    (hp : ∀ i, P i = α*i^2+β*i+γ) (hN : N≤M) (hk : 0<K)
    (hJ : 4*K^2 ≤ 2^J) (hM : 256*J*K^2<M) (h : (M:ℝ) ≤ K*‖wave P N‖) :
    Arc α M 2 (256*J*K^2)
```

- `commonDenom` · line 395 · unverified · axioms unavailable

```lean
lemma commonDenom {D : ℕ} (hD : 0<D) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ h ∈ s, 0<f h ∧ f h≤D) :
    ∃ q, 0<q ∧ q≤D ∧ s.card ≤ D*(s.filter (fun h => f h=q)).card
```

- `liftArc` · line 409 · unverified · axioms unavailable

```lean
lemma liftArc {α : ℝ} {B D M d : ℕ} (hD : 0<D) (hd : 0<d)
    (hM : boost B D < M) {s : Finset ℕ} (hs : s ⊆ range M) (hc : M ≤ B*s.card)
    (ha : ∀ h ∈ s, Arc (h*α) M d D) : Arc α M (d+1) (boost B D)
```

- `manyDiff` · line 448 · unverified · axioms unavailable

```lean
lemma manyDiff {P : ℕ → ℝ} {N M K : ℕ} (hN : N≤M) (hm : 0<M)
    (h : (M:ℝ) ≤ K*‖wave P N‖) :
    ∃ s ⊆ range M, M ≤ 4*K^2*s.card ∧
      ∀ i ∈ s, (M:ℝ) ≤ (↑(4*K^2:ℕ):ℝ)*‖wave (delta P i) (N-i)‖
```

- `boost_ge` · line 478 · unverified · axioms unavailable

```lean
lemma boost_ge {B : ℕ} (hB : 0<B) (D : ℕ) : D ≤ boost B D
```

- `quarticInverse` · line 487 · unverified · axioms unavailable

```lean
lemma quarticInverse {M K J : ℕ} {α : ℝ}
    (hk : 0<K) (hj : 0<J) (hJ : 4*(4*(4*K^2)^2)^2 ≤ 2^J)
    (hM : quarticScale K J < M)
    (h : (M:ℝ) ≤ K*‖wave (fun i => α*i^4) M‖) :
    Arc α M 4 (12*quarticScale K J)
```

- `arcPiece` · line 526 · unverified · axioms unavailable

```lean
lemma arcPiece {W q D : ℕ} (hq : 0<q) (hD : q≤D) (hW : 8*D<W) :
    ((range W).filter (fun b => Near (q*freq W b) (8*(D:ℝ)/W))).card ≤ 38*D
```

- `arcCount` · line 579 · unverified · axioms unavailable

```lean
lemma arcCount {W M d D : ℕ} (hW : W=8*M^d) :
    ((range W).filter (fun b => Arc (freq W b) M d D)).card ≤ 38*D^2
```

- `amp_mem` · line 600 · unverified · axioms unavailable

```lean
lemma amp_mem (P : ℕ → ℝ) {M : ℕ} (hm : 0<M) : amp P M ∈ Set.Icc (0:ℝ) 1
```

- `amp_big` · line 603 · unverified · axioms unavailable

```lean
lemma amp_big {P : ℕ → ℝ} {M j : ℕ} (hm : 0<M) (h : 1/(2:ℝ)^j ≤ amp P M) :
    (M:ℝ) ≤ (↑(2^j:ℕ):ℝ)*‖wave P M‖
```

- `scaleSmall` · line 610 · unverified · axioms unavailable

```lean
lemma scaleSmall (j : ℕ) : 12 * quarticScale (2^j) (14+8*j) ≤ rad j
```

- `qlevel` · line 621 · unverified · axioms unavailable

```lean
lemma qlevel (j : ℕ) : 4*(4*(4*(2^j)^2)^2)^2 ≤ (2:ℕ)^(14+8*j)
```

- `Arc.increase` · line 629 · unverified · axioms unavailable

```lean
lemma Arc.increase {α : ℝ} {M d D E : ℕ} (h : Arc α M d D) (hle : D≤E) :
    Arc α M d E
```

- `quarticArc` · line 634 · unverified · axioms unavailable

```lean
lemma quarticArc {H W b j : ℕ} (hH : rad j < H) (h : 1/(2:ℝ)^j ≤ Xamp H W b) :
    Arc (freq W b) H 4 (rad j)
```

- `quarticCount` · line 641 · unverified · axioms unavailable

```lean
lemma quarticCount {H W : ℕ} (hW : W=8*H^4) (j : ℕ) :
    ((range W).filter (fun b => 1/(2:ℝ)^j ≤ Xamp H W b)).card ≤ 2^(1000*(j+1))
```

- `quadraticArc` · line 659 · unverified · axioms unavailable

```lean
lemma quadraticArc {c l M W b j : ℕ} (hc : 1≤c) (hc' : c≤2) (hM : qrad j < M)
    (h : 1/(2:ℝ)^j ≤ Qamp c l M W b) : Arc (freq W b) M 2 (2*qrad j)
```

- `quadraticCount` · line 672 · unverified · axioms unavailable

```lean
lemma quadraticCount {M W c : ℕ} (hW : W=8*M^2) (hc : 1≤c) (hc' : c≤2) (l j : ℕ) :
    ((range W).filter (fun b => 1/(2:ℝ)^j ≤ Qamp c l M W b)).card ≤
      2^26*(j+1)^2*(2^j)^4
```

- `layerMajor` · line 690 · unverified · axioms unavailable

```lean
lemma layerMajor (F : ℕ → ℝ) {s : Finset ℕ} (hF : ∀ b ∈ s, 0 ≤ F b ∧ F b ≤ 1)
    (J m : ℕ) : ∑ b ∈ s, (F b)^m ≤ s.card*(1/(2:ℝ)^J)^m +
      ∑ i ∈ range J, ((s.filter (fun b => 1/(2:ℝ)^(i+1) ≤ F b)).card:ℝ)*(1/(2:ℝ)^i)^m
```

- `fourthCancel` · line 710 · unverified · axioms unavailable

```lean
lemma fourthCancel {i J : ℕ} (hi : (i:ℝ)+1 ≤ J) :
    (↑(2^26*(i+1+1)^2*(2^(i+1))^4:ℕ):ℝ)*(1/(2:ℝ)^i)^4 ≤
      2^30*((J:ℝ)+1)^2
```

- `fourConst` · line 721 · unverified · axioms unavailable

```lean
lemma fourConst (x : ℝ) (hx : 0≤x) :
    1+250*(x+1)*(2^30*(250*(x+1)+1)^2) ≤ 2^56*(x+1)^3
```

- `massConst` · line 725 · unverified · axioms unavailable

```lean
lemma massConst {x t : ℝ} (y z : ℝ) (h1 : 0≤x) (h : x≤t) :
    x^2*y^2*z^2 ≤ t^2*(y^4+z^4)
```

- `fourthSmall` · line 732 · unverified · axioms unavailable

```lean
lemma fourthSmall {M W c : ℕ} (hM : 0<M) (hW : W=8*M^2) (hc : 1≤c) (hc' : c≤2)
    (l j : ℕ) {s : Finset ℕ} (hs : s ⊆ range W) (hs' : s.card ≤ 2^(1000*(j+1))) :
    ∑ b ∈ s, Qamp c l M W b ^ 4 ≤ (2:ℝ)^56 * (j+1:ℝ)^3
```

- `polyScale` · line 755 · unverified · axioms unavailable

```lean
lemma polyScale (j : ℕ) : ((j:ℝ)+1+1)^3 ≤ 32*2^j
```

- `massNonneg` · line 769 · unverified · axioms unavailable

```lean
lemma massNonneg (H W b : ℕ) : 0 ≤ mass H W b
```

- `massBand` · line 772 · unverified · axioms unavailable

```lean
lemma massBand {H W j : ℕ} {s : Finset ℕ} (hH : 0<H) (hW : W=8*H^4)
    (hs : s ⊆ range W) (hx : ∀ b ∈ s, Xamp H W b ≤ 1/2^j)
    (hl : ∀ b ∈ s, 1/(2:ℝ)^(j+1) ≤ Xamp H W b) :
    ∑ b ∈ s, mass H W b ≤ 2^62/2^j
```

- `massLe` · line 796 · unverified · axioms unavailable

```lean
lemma massLe {H W b : ℕ} (hH : 0<H) : mass H W b ≤ Xamp H W b ^ 2
```

- `massTail` · line 804 · unverified · axioms unavailable

```lean
lemma massTail {H W : ℕ} (hH : 0<H) (hW : W=8*H^4)
    (j : ℕ) (s : Finset ℕ) (hs : s ⊆ range W) (hx : ∀ b ∈ s, Xamp H W b ≤ 1/2^j) :
    ∑ b ∈ s, mass H W b ≤ (2:ℝ)^63/2^j
```

- `massTotal` · line 837 · unverified · axioms unavailable

```lean
lemma massTotal {H W : ℕ} (hH : 0<H) (hW : W=8*H^4) :
    ∑ b ∈ range W, mass H W b ≤ (2:ℝ)^63
```

- `phaseSmall` · line 848 · unverified · axioms unavailable

```lean
lemma phaseSmall {t H W b j : ℕ} (hH : rad j<H) (ht : ShiftOK H j t)
    (hb : 1/(2:ℝ)^j ≤ Xamp H W b) : ‖phase (t*freq W b)-1‖ ≤ 1/(2:ℝ)^j
```

- `shiftBound` · line 871 · unverified · axioms unavailable

```lean
lemma shiftBound {H W j t : ℕ} (hH : rad j < H) (hW : W=8*H^4) (ht : ShiftOK H j t) :
    ∑ b ∈ range W, shiftCost H W t b ≤ (2:ℝ)^66/2^j
```

- `phaseScale` · line 901 · unverified · axioms unavailable

```lean
lemma phaseScale (x : ℝ) (n : ℕ) : phase (n*x) = phase x ^ n
```

- `nontrivial` · line 908 · unverified · axioms unavailable

```lean
lemma nontrivial {x : ℝ} (hx : -1 < x) (hx' : x < 1) (hx0 : x ≠ 0) :
    phase x ≠ 1
```

- `gridChar` · line 919 · unverified · axioms unavailable

```lean
lemma gridChar {W i j : ℕ} (hi : i<W) (hj : j<W) :
    ∑ b ∈ range W, phase (((i:ℝ)-j)*freq W b) = if i=j then (W:ℂ) else 0
```

- `specParseval` · line 946 · unverified · axioms unavailable

```lean
lemma specParseval {s : Finset ℕ} {W : ℕ} (hs : s ⊆ range W) :
    ∑ b ∈ range W, ‖spec s W b‖^2 = (W:ℝ)*s.card
```

- `seriesFactor` · line 971 · unverified · axioms unavailable

```lean
lemma seriesFactor (H W b : ℕ) :
    series H W b = wave (fun i => freq W b*i^4) H *
      wave (fun i => 1*freq W b*i^2+0*freq W b*i) (H^2) *
      wave (fun i => 2*freq W b*i^2+1*freq W b*i) (H^2)
```

- `seriesNorm` · line 989 · unverified · axioms unavailable

```lean
lemma seriesNorm {H : ℕ} (hH : 0<H) (W b : ℕ) :
    ‖series H W b‖^2 = (H:ℝ)^10*mass H W b
```

- `valueBound` · line 996 · unverified · axioms unavailable

```lean
lemma valueBound {H : ℕ} {p : ℕ × ℕ × ℕ} (h : p ∈ triples H) : value p < 5*H^4
```

- `visitsEq` · line 1011 · unverified · axioms unavailable

```lean
lemma visitsEq {s : Finset ℕ} {H W t : ℕ} (hW : W=8*H^4)
    (ht : t ≤ H^4) (hs : s ⊆ range W) :
    (visits H t s:ℂ)*W =
      ∑ b ∈ range W, (phase (t*freq W b)*series H W b) * starRingEnd ℂ (spec s W b)
```

- `visitsDiff` · line 1040 · unverified · axioms unavailable

```lean
lemma visitsDiff {s : Finset ℕ} {H W t : ℕ} (hW : W=8*H^4)
    (ht : t ≤ H^4) (hs : s ⊆ range W) :
    ((visits H t s:ℂ)-visits H 0 s)*W =
      ∑ b ∈ range W, ((phase (t*freq W b)-1)*series H W b) * starRingEnd ℂ (spec s W b)
```

- `shiftSize` · line 1049 · unverified · axioms unavailable

```lean
lemma shiftSize {H j t : ℕ} (ht : ShiftOK H j t) : t≤H^4
```

- `visitsBound` · line 1052 · unverified · axioms unavailable

```lean
lemma visitsBound {s : Finset ℕ} {H W j t : ℕ} (hH : rad j<H) (hW : W=8*H^4)
    (ht : ShiftOK H j t) (hs : s ⊆ range W) :
    ((visits H t s:ℝ)-visits H 0 s)^2 ≤ (H:ℝ)^10*(2^66/2^j)
```

### [`full.lean`](lean/unverified/full.lean)

**unverified — fails, contains sorry/admit.**

First error

> unknown module prefix 'Plausible'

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

- `base_sound` · line 721 · unverified · axioms unavailable

```lean
lemma base_sound {k n : ℕ} (h : (bases k).testBit n) :
    ∃ j : ℕ, j^2 = n ∨ j*(3*j-1)/2 = n
```

- `first` · line 733 · unverified · axioms unavailable

```lean
lemma first {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
    (h : (shifts a f m).1.testBit n) :
    ∃ i < m, ∃ r, f i + r = n ∧ a.1.testBit r
```

- `second` · line 746 · unverified · axioms unavailable

```lean
lemma second {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
    (h : (shifts a f m).2.testBit n) :
    (∃ i r, f i + r = n ∧ a.2.testBit r) ∨
    (∃ i j r s, i ≠ j ∧ f i + r = n ∧ f j + s = n ∧ a.1.testBit r ∧ a.1.testBit s)
```

- `realize` · line 761 · unverified · axioms unavailable

```lean
lemma realize {x k i r n : ℕ} (he : x^4 + (tri i + r) = n) (hb : (bases k).testBit r) :
    P n x (i+1)
```

- `realizeTri` · line 770 · unverified · axioms unavailable

```lean
lemma realizeTri {x k y r n : ℕ} (he : x^4+r = n)
    (hb : (shifts (bases k,0) tri y).1.testBit r) :
    ∃ i, P n x i
```

- `positive` · line 776 · unverified · axioms unavailable

```lean
lemma positive {k y x n : ℕ} (h : (cover k y x).1.testBit n) : 0 < a n
```

- `multiple` · line 781 · unverified · axioms unavailable

```lean
lemma multiple {k y x n : ℕ} (h : (cover k y x).2.testBit n) : 1 < a n
```

- `cert_sound` · line 792 · unverified · axioms unavailable

```lean
lemma cert_sound {k y x N : ℕ} (hc : cert k y x N) (n : ℕ) (hn : 0 < n) (hlt : n < N) :
    (0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ))
```

- `checked` · line 819 · unverified · axioms unavailable

```lean
lemma checked : cert 1024 1448 32 1048576
```

- `prefixRange` · line 821 · unverified · axioms unavailable

```lean
lemma prefixRange (n : ℕ) (hn : 0 < n) (hlt : n < 1048576) :
    (0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ))
```

- `splits3` · line 828 · unverified · axioms unavailable

```lean
lemma splits3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 1) :
    IsSquare (-3 : ZMod p)
```

- `local3` · line 856 · unverified · axioms unavailable

```lean
lemma local3 {m : ℕ} (hm : m % 6 = 1) (h : Clear3 m) : LocalNorm 3 m
```

- `local2` · line 866 · unverified · axioms unavailable

```lean
lemma local2 {r : ℕ} (h : Clear2 (8*r+1)) : LocalNorm 2 (8*r+1)
```

- `sectorSigns` · line 875 · unverified · axioms unavailable

```lean
lemma sectorSigns {f : ℕ} (h : Sector f) (a : ℤ) :
    ∃ u v : ℤ, u^2+3*v^2 = 4*(f:ℤ) ∧ u%6=5 ∧ v%2=1 ∧ 0 ≤ u*a ∧ 0 ≤ v
```

- `sectorPent` · line 896 · unverified · axioms unavailable

```lean
lemma sectorPent {r f m : ℕ} (he : 6*r+1 = f*m) (hf : Sector f)
    (hm : Clear3 m) (hns : ¬IsSquare (24*r+1)) : ∃ u v, PentOK r u v
```

- `goodPair` · line 942 · unverified · axioms unavailable

```lean
lemma goodPair {n x : ℕ} (h : GoodShift n x) : ∃ y, P n x y
```

- `fibers` · line 954 · unverified · axioms unavailable

```lean
lemma fibers {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) (hm : ∀ a ∈ s, f a ∈ t) {B : ℕ}
    (h : ∀ b ∈ t, ∀ v : Finset α, (∀ x ∈ v, x ∈ s ∧ f x = b) → v.card ≤ B) :
    s.card ≤ t.card * B
```

- `vandermonde` · line 963 · unverified · axioms unavailable

```lean
lemma vandermonde {x g a b c d e : ℕ} (ha : (g:ℤ) ∣ (a:ℤ)^4-x^4)
    (hb : (g:ℤ) ∣ (b:ℤ)^4-x^4) (hc : (g:ℤ) ∣ (c:ℤ)^4-x^4)
    (hd : (g:ℤ) ∣ (d:ℤ)^4-x^4) (he : (g:ℤ) ∣ (e:ℤ)^4-x^4) :
    (g:ℤ) ∣ ((b:ℤ)-a)*(c-a:ℤ)*(d-a:ℤ)*(e-a:ℤ)*(c-b:ℤ)*
      (d-b:ℤ)*(e-b:ℤ)*(d-c:ℤ)*(e-c:ℤ)*(e-d:ℤ)
```

- `fewRoots` · line 980 · unverified · axioms unavailable

```lean
lemma fewRoots {g t x : ℕ} (hgt : t^10 ≤ g) (s : Finset ℕ) (j : ℕ)
    (hs : ∀ w ∈ s, w / t = j ∧ (g:ℤ) ∣ (w:ℤ)^4-x^4) (ht : 0 < t) :
    s.card ≤ 4
```

- `rootBound` · line 1019 · unverified · axioms unavailable

```lean
lemma rootBound {g t H : ℕ} (x : ℕ) (hgt : t^10 ≤ g) (ht : 0 < t) (hh : t ≤ H) :
    (roots x g H).card * t ≤ 8*H
```

- `doubleF` · line 1038 · unverified · axioms unavailable

```lean
lemma doubleF (p : Point) : 1 < a (F p)
```

- `coeffs` · line 1063 · unverified · axioms unavailable

```lean
lemma coeffs (p : Pair) : (G p:ℤ) * A p = du p ∧ (G p:ℤ) * B p = dv p
```

- `cop` · line 1071 · unverified · axioms unavailable

```lean
lemma cop (p : Pair) (hg : 0 < G p) : (A p).natAbs.Coprime (B p).natAbs
```

- `heightBounds` · line 1077 · unverified · axioms unavailable

```lean
lemma heightBounds {p : Pair} {M x : ℕ} (hp : Fits M x p) (hg : 0 < G p) :
    0 < height p ∧ height p * G p ≤ M
```

- `collision` · line 1096 · unverified · axioms unavailable

```lean
lemma collision {p : Pair} {M x : ℕ} (hp : Fits M x p) :
    (W p:ℤ)^4 - (x:ℤ)^4 = 9*(G p:ℤ)*linearPart p
```

- `collisionLine` · line 1109 · unverified · axioms unavailable

```lean
lemma collisionLine {p q : Pair} {M x : ℕ} (hp : Fits M x p) (hq : Fits M x q)
    (hg : 0 < G p) (hw : W p = W q) (hgg : G p = G q) (ha : A p = A q) (hb : B p = B q) :
    A p * (2*(U p:ℤ)-2*U q) + B p * (4*(V p:ℤ)-4*V q) = 0
```

- `extPair` · line 1123 · unverified · axioms unavailable

```lean
lemma extPair {p q : Pair} {M x : ℕ} (hp : Fits M x p) (hq : Fits M x q)
    (hw : W p = W q) (hgg : G p = G q) (ha : A p = A q) (hb : B p = B q)
    (hu : U p = U q) (hv : V p = V q) : p = q
```

- `copDiv` · line 1134 · unverified · axioms unavailable

```lean
lemma copDiv {a b s t : ℤ} (hc : a.natAbs.Coprime b.natAbs)
    (h : a*s+b*t = 0) : (a.natAbs:ℤ) ∣ t
```

- `divEqual` · line 1143 · unverified · axioms unavailable

```lean
lemma divEqual {a b h : ℕ} (hd : (h:ℤ) ∣ (a:ℤ)-b) (he : a/h = b/h) : a = b
```

- `strip_card` · line 1153 · unverified · axioms unavailable

```lean
lemma strip_card {h : ℕ} (hh : 0 < h) : (strip h).card ≤ 12*h
```

- `strip_mem` · line 1161 · unverified · axioms unavailable

```lean
lemma strip_mem (p : Pair) : (A p,B p) ∈ strip (height p)
```

- `slotInj` · line 1169 · unverified · axioms unavailable

```lean
lemma slotInj {p q : Pair} {M x : ℕ} (hp : Fits M x p) (hq : Fits M x q)
    (hg : 0 < G p) (hw : W p = W q) (hgg : G p = G q) (ha : A p = A q) (hb : B p = B q)
    (he : slot p = slot q) : p = q
```

- `heightCount` · line 1196 · unverified · axioms unavailable

```lean
lemma heightCount {M x w g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hm : h ≤ M)
    (s : Finset Pair) (hs : ∀ p ∈ s, Fits M x p ∧ W p=w ∧ G p=g ∧ height p=h) :
    s.card ≤ 60*M
```

- `fixedCount` · line 1223 · unverified · axioms unavailable

```lean
lemma fixedCount {M x w g : ℕ} (hg : 0 < g) (s : Finset Pair)
    (hs : ∀ p ∈ s, Fits M x p ∧ W p=w ∧ G p=g) :
    s.card ≤ M/g * (60*M)
```

- `chunkCount` · line 1245 · unverified · axioms unavailable

```lean
lemma chunkCount {H t g x : ℕ} (ht : 0 < t) (htH : t ≤ H) (htg : t^10 ≤ g)
    (s : Finset Pair) (hs : ∀ p ∈ s, Valid H x p ∧ G p=g) :
    s.card ≤ (8*H/t) * (H^2/t^10 * (60*H^2))
```

- `bandCount` · line 1266 · unverified · axioms unavailable

```lean
lemma bandCount {H t x : ℕ} (ht : 0 < t) (htH : t ≤ H)
    (s : Finset Pair) (hs : ∀ p ∈ s, Valid H x p ∧ t^10 ≤ G p ∧ G p < (2*t)^10) :
    s.card * t ≤ 491520 * H^5
```

- `offCount` · line 1285 · unverified · axioms unavailable

```lean
lemma offCount {H x t : ℕ} (ht : 0 < t)
    (s : Finset Pair) (hs : ∀ p ∈ s, Valid H x p ∧ t^10 ≤ G p) :
    s.card * t ≤ 983040 * H^5
```

- `diagCount` · line 1314 · unverified · axioms unavailable

```lean
lemma diagCount {H x : ℕ} (s : Finset Pair)
    (hs : ∀ p ∈ s, Valid H x p ∧ G p = 0) : s.card ≤ H^4
```

- `collisionCount` · line 1343 · unverified · axioms unavailable

```lean
lemma collisionCount {H : ℕ} (s : Finset Pair)
    (hs : ∀ p ∈ s, X p < H ∧ Valid H (X p) p) : s.card ≤ 983041 * H^6
```

- `imageSquare` · line 1367 · unverified · axioms unavailable

```lean
lemma imageSquare (s : Finset Point) :
    s.card ^ 2 ≤ (s.image F).card * ((s ×ˢ s).filter (fun p => F p.1 = F p.2)).card
```

- `boxLower` · line 1388 · unverified · axioms unavailable

```lean
lemma boxLower (H : ℕ) : H^4 ≤ 983041 * ((box H).image F).card
```

- `boxUpper` · line 1406 · unverified · axioms unavailable

```lean
lemma boxUpper {H : ℕ} {p : Point} (hp : p ∈ box H) : F p < 64*H^4
```

- `manyDouble` · line 1420 · unverified · axioms unavailable

```lean
lemma manyDouble (H : ℕ) :
    H^4 ≤ 983041 * ((range (64*H^4)).filter (fun n => 1 < a n)).card
```

- `Rcongr` · line 1435 · unverified · axioms unavailable

```lean
lemma Rcongr {m x k v a b c : ℕ} (hx : x ≡ a [MOD m])
    (hk : k ≡ b [MOD m]) (hv : v ≡ c [MOD m]) :
    R x k v ≡ R a b c [MOD m]
```

- `primeStart` · line 1443 · unverified · axioms unavailable

```lean
lemma primeStart (p n : ℕ) (hp : p.Prime) :
    ∃ x k v, Regular p n x ∧ R x k v ≡ n [MOD p]
```

- `correction` · line 1478 · unverified · axioms unavailable

```lean
lemma correction {p n x k v : ℕ} (hp : p.Prime) (hr : Regular p n x)
    (h : R x k v ≡ n [MOD p]) (a : ℤ) :
    ∃ i j : ℕ, (p:ℤ) ∣ a-2*k*i-(4*(v:ℤ)+1)*j
```

- `liftOne` · line 1502 · unverified · axioms unavailable

```lean
lemma liftOne {p n x k v m : ℕ} (hp : p.Prime) (hr : Regular p n x)
    (hd : p ∣ m) (h : R x k v ≡ n [MOD m]) :
    ∃ u w, R x u w ≡ n [MOD m*p]
```

- `primePower` · line 1514 · unverified · axioms unavailable

```lean
lemma primePower (p n e : ℕ) (hp : p.Prime) : ∃ x k v, R x k v ≡ n [MOD p^e]
```

- `allModuli` · line 1527 · unverified · axioms unavailable

```lean
lemma allModuli (m n : ℕ) (hm : 0 < m) : ∃ x k v, R x k v ≡ n [MOD m]
```

- `rotateDouble` · line 1542 · unverified · axioms unavailable

```lean
lemma rotateDouble (m x k v : ℕ) (h : 2*v+1 < 4*m*k) : 1 < a (rotated m x k v)
```

- `rotateMod` · line 1564 · unverified · axioms unavailable

```lean
lemma rotateMod (m x k v : ℕ) : rotated m x k v ≡ R x k v [MOD m]
```

- `rotatedBound` · line 1568 · unverified · axioms unavailable

```lean
lemma rotatedBound {m x k v : ℕ} (hx : x < m) (hk : k < 2*m) (hv : v < m) :
    rotated m x k v < 65*m^4
```

- `residueDouble` · line 1580 · unverified · axioms unavailable

```lean
lemma residueDouble (m n : ℕ) (hm : 0 < m) :
    ∃ N < 65*m^4, N ≡ n [MOD m] ∧ 1 < a N
```

- `frequentDouble` · line 1593 · unverified · axioms unavailable

```lean
lemma frequentDouble (m n L : ℕ) (hm : 0 < m) :
    ∃ N > L, N ≡ n [MOD m] ∧ 1 < a N
```

- `primorialDiv` · line 1616 · unverified · axioms unavailable

```lean
lemma primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ s, p^(n/p)) ∣ n.factorial
```

- `logSum` · line 1636 · unverified · axioms unavailable

```lean
lemma logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ s, (↑(n/p):ℝ) * Real.log p ≤ (n:ℝ) * Real.log n
```

- `sumWeights` · line 1647 · unverified · axioms unavailable

```lean
lemma sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z^2 ∧ w p * p ≤ 32) :
    ∑ p ∈ s, w p ≤ 128
```

- `rate_pos` · line 1683 · unverified · axioms unavailable

```lean
lemma rate_pos (p : ℕ) : 0 < rate p
```

- `width_le` · line 1686 · unverified · axioms unavailable

```lean
lemma width_le (p : ℕ) : width p ≤ 8
```

- `width_ge` · line 1687 · unverified · axioms unavailable

```lean
lemma width_ge (p : ℕ) : 4 ≤ width p
```

- `tBound` · line 1697 · unverified · axioms unavailable

```lean
lemma tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : Correct w z s) :
    T w z s ≤ 2^192
```

- `admissible` · line 1725 · unverified · axioms unavailable

```lean
lemma admissible {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2 ∧ 3 ≤ rate p * (1-w p)
```

- `half` · line 1740 · unverified · axioms unavailable

```lean
lemma half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2
```

- `largeFactor` · line 1743 · unverified · axioms unavailable

```lean
lemma largeFactor (r w : ℝ) (hw : 0 ≤ w) (hr : 3 ≤ r*(1-w)) :
    1 + 2*w ≤ (1+r*w)*(1-w)
```

- `vPos` · line 1746 · unverified · axioms unavailable

```lean
lemma vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < V w s
```

- `tPos` · line 1749 · unverified · axioms unavailable

```lean
lemma tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < T w z s
```

- `compareV` · line 1756 · unverified · axioms unavailable

```lean
lemma compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) :
    V w (s.filter (· ≤ z)) ≤ T w z s * V w s
```

- `restrictApprox` · line 1789 · unverified · axioms unavailable

```lean
lemma restrictApprox {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
    (ha : Approx F w u (insert p P) X D) (hp : p ∉ P) :
    Approx F w (u.filter (fun i => F p i)) P (X*w p) (D*(p*w p))
```

- `siftDiff` · line 1800 · unverified · axioms unavailable

```lean
lemma siftDiff (F : Event) (u P : Finset ℕ) (p : ℕ) :
    ((sift F u (insert p P)).card:ℝ) =
      (sift F u P).card - ((sift F (u.filter (fun i => F p i)) P).card : ℝ)
```

- `estimateTwo` · line 1817 · unverified · axioms unavailable

```lean
lemma estimateTwo : Estimate 2
```

- `estimateSmall` · line 1836 · unverified · axioms unavailable

```lean
lemma estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w b P)
    {k : ℕ} {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+k) ≤ X) (ha : Approx F w u P X D) :
    2^k * |((sift F u P).card:ℝ) - X*V w P| ≤ X*V w P
```

- `estimateStart` · line 1857 · unverified · axioms unavailable

```lean
lemma estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w (b^2) P)
    {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+0) ≤ X) (ha : Approx F w u P X D) :
    2^0 * |((sift F u P).card:ℝ) - X*V w P| ≤ 2*T w (b^2) P*(X*V w P)
```

- `combine` · line 1894 · unverified · axioms unavailable

```lean
lemma combine {r x y X T w V : ℝ} {k : ℕ}
    (h1 : 2^(k+1)*|x-X*V| ≤ 2*T*(X*V))
    (h2 : 2^k*|y-X*w*V| ≤ 2*T*(X*w*V))
    (hw : 0 ≤ w) (hl : 3 ≤ r*(1-w)) :
    2^(k+1)*|x-y-X*((1-w)*V)| ≤ 2*((1+r*w)*T)*(X*((1-w)*V))
```

- `estimateStep` · line 1908 · unverified · axioms unavailable

```lean
lemma estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) : Estimate (b^2)
```

- `ceiling` · line 1957 · unverified · axioms unavailable

```lean
lemma ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b^2 ∧ Estimate b
```

- `positive` · line 1977 · unverified · axioms unavailable

```lean
lemma positive {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ}
    (hz : 2 ≤ Z)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p*p ≤ width p)
    (hx : Z^800 ≤ X) (ha : Approx F w u P X 1) : (sift F u P).Nonempty
```

- `combineCongr` · line 1998 · unverified · axioms unavailable

```lean
lemma combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ p ∈ s, x ≡ a [MOD p]) : x ≡ a [MOD ∏ p ∈ s, p]
```

- `residueError` · line 2012 · unverified · axioms unavailable

```lean
lemma residueError (N m a : ℕ) (hm : 0 < m) :
    |(((range N).filter (fun x => x ≡ a [MOD m])).card:ℝ) - N/(m:ℝ)| ≤ 1
```

- `tupleError` · line 2062 · unverified · axioms unavailable

```lean
lemma tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p)
    (t : (p : ℕ) → p ∈ Q → ZMod p) :
    |(((range N).filter (fun i => tuple Q i = t)).card:ℝ) - N/((∏ p ∈ Q, p : ℕ):ℝ)| ≤ 1
```

- `approximation` · line 2093 · unverified · axioms unavailable

```lean
lemma approximation (A : Residues) (N : ℕ) (P : Finset ℕ)
    (hs : ∀ p ∈ P, Nat.Prime p) : Approx (event A) (weight A) (range N) P N 1
```

- `avoidSet` · line 2117 · unverified · axioms unavailable

```lean
lemma avoidSet {P : Finset ℕ} {Z N : ℕ} (A : Residues) (hz : 2 ≤ Z) (hN : Z^800 ≤ N)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ width p) :
    ∃ i < N, ∀ p ∈ P, (i:ZMod p) ∉ A p
```

- `quarticCard` · line 2139 · unverified · axioms unavailable

```lean
lemma quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (quarticSet n a p).card ≤ 4
```

- `quarticMem` · line 2145 · unverified · axioms unavailable

```lean
lemma quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p)
    (he : n = (a+385*i)^4+r) (hd : p ∣ 8*r+1) : (i:ZMod p) ∈ quarticSet n a p
```

- `roughProgression` · line 2166 · unverified · axioms unavailable

```lean
lemma roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
    ∃ i < Z^800, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8*r+1
```

- `relative` · line 2182 · unverified · axioms unavailable

```lean
lemma relative {A : Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hd : 0 ≤ D) (hx : D*(Z:ℝ)^800 ≤ X)
    (ha : Approx (event A) (weight A) u P X D) :
    let M
```

- `extraCost` · line 2208 · unverified · axioms unavailable

```lean
lemma extraCost {A : Residues} {P : Finset ℕ} {Z q R : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hq : q.Prime) (hl : Z < q) (hb : (A q).card ≤ R) :
    (((sift (event A) (range (Z^801)) P).filter (fun i => event A q i)).card:ℝ)
      ≤ 2 * R * (Z:ℝ)^800 * V (weight A) P
```

- `avoidMore` · line 2252 · unverified · axioms unavailable

```lean
lemma avoidMore {A : Residues} {P E : Finset ℕ} {Z R : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hE : ∀ p ∈ E, p.Prime ∧ Z < p ∧ (A p).card ≤ R)
    (hsize : 4*R*E.card < Z) :
    ∃ i < Z^801, ∀ p ∈ P ∪ E, (i:ZMod p) ∉ A p
```

- `roughExtra` · line 2301 · unverified · axioms unavailable

```lean
lemma roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ)
    (hE : 16 * E.card < Z) :
    ∃ i < Z^801, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → (p ≤ Z ∨ p ∈ E) → ¬p ∣ 8*r+1
```

- `fiveTable` · line 2334 · unverified · axioms unavailable

```lean
lemma fiveTable : ∀ t : ZMod 125,
      let u
```

- `atFive` · line 2340 · unverified · axioms unavailable

```lean
lemma atFive (n : ℕ) : ∃ i, LocalChoice n 125 i
```

- `atSeven` · line 2373 · unverified · axioms unavailable

```lean
lemma atSeven (n : ℕ) : ∃ i, LocalChoice n 7 i
```

- `atOther` · line 2402 · unverified · axioms unavailable

```lean
lemma atOther {p : ℕ} [NeZero p] (h : Pass p) (h7 : p ≠ 7) (h125 : p ≠ 125) (n : ℕ) :
    ∃ i, LocalChoice n p i
```

- `baseChoice` · line 2432 · unverified · axioms unavailable

```lean
lemma baseChoice (n p : ℕ) (hp : p ∈ baseSet) : ∃ i, LocalChoice n p i
```

- `stepProd` · line 2439 · unverified · axioms unavailable

```lean
lemma stepProd : step = ∏ p ∈ baseSet, p
```

- `stepNZ` · line 2441 · unverified · axioms unavailable

```lean
lemma stepNZ {p : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p) : (step:ZMod p) ≠ 0
```

- `baseProg` · line 2457 · unverified · axioms unavailable

```lean
lemma baseProg (n : ℕ) :
    ∃ a < step, ∀ x r, n=x^4+r → x ≡ a [MOD step] → Base n r
```

- `quarticSize` · line 2495 · unverified · axioms unavailable

```lean
lemma quarticSize (n a c p : ℕ) (hp : Nat.Prime p) : (quartic n a c p).card ≤ 4
```

- `quarticContains` · line 2501 · unverified · axioms unavailable

```lean
lemma quarticContains {n a p i r c : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p)
    (hc : c = 6 ∨ c = 8) (he : n = (a+step*i)^4+r) (hd : p ∣ c*r+1) :
    (i:ZMod p) ∈ quartic n a c p
```

- `bothSize` · line 2519 · unverified · axioms unavailable

```lean
lemma bothSize (n a p : ℕ) (hp : Nat.Prime p) : (bothSets n a p).card ≤ 8
```

- `roughBoth` · line 2522 · unverified · axioms unavailable

```lean
lemma roughBoth {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) (E : Finset ℕ)
    (hE : 32 * E.card < Z) :
    ∃ i < Z^801, ∀ r, n = (a+step*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 41 ≤ p → (p ≤ Z ∨ p ∈ E) → ¬p ∣ 8*r+1 ∧ ¬p ∣ 6*r+1
```

- `pairedSelection` · line 2548 · unverified · axioms unavailable

```lean
lemma pairedSelection {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + step*Z^801)^4 ≤ n)
    (E : Finset ℕ) (hE : 32*E.card < Z) :
    ∃ x r, L ≤ x ∧ x < L+step*Z^801 ∧ n=x^4+r ∧ Base n r ∧
      ∀ p, Bad 2 (8*r+1) p ∨ Bad 3 (6*r+1) p → Z < p ∧ p ∉ E
```

- `nineteen` · line 2583 · unverified · axioms unavailable

```lean
lemma nineteen (n : ℕ) :
    ∃ x z : ℕ, x<19 ∧ z<19 ∧ x≠z ∧
    ∀ i r, (i=x ∨ i=z) → n=i^4+r → ¬IsSquare r ∧ ¬IsSquare (24*r+1)
```

- `jointFromBase` · line 2613 · unverified · axioms unavailable

```lean
lemma jointFromBase {Z x n r : ℕ} (hl : n < (2*step*(Z+1)^801)^4)
    (he : n = x^4+r) (hb : Base n r)
    (h : ∀ p, Bad 2 (8*r+1) p ∨ Bad 3 (6*r+1) p → Z < p) : Joint n x
```

- `twoJoint` · line 2630 · unverified · axioms unavailable

```lean
lemma twoJoint (n : ℕ) (hn : 1048576 ≤ n) : ∃ x z, x≠z ∧ Joint n x ∧ Joint n z
```

- `memFlaws` · line 2662 · unverified · axioms unavailable

```lean
lemma memFlaws {p d m : ℕ} : p ∈ flaws d m ↔ Bad d m p
```

- `cardDefects` · line 2668 · unverified · axioms unavailable

```lean
lemma cardDefects (d m : ℕ) : (flaws d m).card ≤ defects d m
```

- `defectsBound` · line 2675 · unverified · axioms unavailable

```lean
lemma defectsBound {d m K : ℕ} (hm : 0 < m)
    (hh : ∀ p, Bad d m p → m < p^K) : defects d m < K ∨ K = 0
```

- `stripFlaws` · line 2698 · unverified · axioms unavailable

```lean
lemma stripFlaws {d m : ℕ} (hd0 : d=2 ∨ d=3) (hm : m%2=1) :
    ∃ a b : ℕ, m = (∏ p ∈ flaws d m,p) * (a^2+d*b^2)
```

- `factorsParity` · line 2735 · unverified · axioms unavailable

```lean
lemma factorsParity (d m : ℕ) : defects d m % 2 = (flaws d m).card % 2
```

- `even2` · line 2748 · unverified · axioms unavailable

```lean
lemma even2 (r : ℕ) : (flaws 2 (8*r+1)).card % 2 = 0
```

- `bad3residue` · line 2773 · unverified · axioms unavailable

```lean
lemma bad3residue {r p : ℕ} (hp : Bad 3 (6*r+1) p) : p%3=2
```

- `even3` · line 2779 · unverified · axioms unavailable

```lean
lemma even3 (r : ℕ) : (flaws 3 (6*r+1)).card % 2 = 0
```

- `separate` · line 2799 · unverified · axioms unavailable

```lean
lemma separate (r : ℕ) : Disjoint (flaws 2 (8*r+1)) (flaws 3 (6*r+1))
```

- `zeroFlaws` · line 2808 · unverified · axioms unavailable

```lean
lemma zeroFlaws {m d : ℕ} (hd : d=2 ∨ d=3) (hm : m%2=1)
    (h : (flaws d m).card = 0) : LocalNorm d m
```

- `sevenClear` · line 2817 · unverified · axioms unavailable

```lean
lemma sevenClear {r m : ℕ} (he : 6*r+1 = 7*m) (h : LocalNorm 3 (6*r+1)) :
    LocalNorm 3 m
```

- `narrowJoint` · line 2839 · unverified · axioms unavailable

```lean
lemma narrowJoint {n x : ℕ} (hx : Joint n x) : ∃ r, Narrow n x r ∧
    ((2*step)^4 ≤ n → (∃ k : ℕ, n ≡ k^4+1 [MOD 7]) → 7 ∣ 6*r+1)
```

- `narrowObstruction` · line 2853 · unverified · axioms unavailable

```lean
lemma narrowObstruction {n : ℕ} (hn : 1048576 ≤ n) (hf : a n ≤ 1) :
    ∃ x r, (∀ y, ¬ P n x y) ∧ Narrow n x r ∧
      2 ≤ (flaws 2 (8*r+1)).card ∧
      ((2*step)^4 ≤ n → (∃ k : ℕ, n ≡ k^4+1 [MOD 7]) → 2 ≤ (flaws 3 (6*r+1)).card)
```

- `stripBlock` · line 2882 · unverified · axioms unavailable

```lean
lemma stripBlock {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + 385*Z^800)^4 ≤ n) :
    ∃ x, L ≤ x ∧ x < L+385*Z^800 ∧ Stripped n x Z
```

- `fromStrip` · line 2914 · unverified · axioms unavailable

```lean
lemma fromStrip {Z x n : ℕ} (hl : n < (770*(Z+1)^800)^4)
    (h : Stripped n x Z) : Rough n x
```

- `twoRough` · line 2930 · unverified · axioms unavailable

```lean
lemma twoRough (n : ℕ) (hn : 1048576 ≤ n) : ∃ x z, x ≠ z ∧ Rough n x ∧ Rough n z
```

- `memTrouble` · line 2958 · unverified · axioms unavailable

```lean
lemma memTrouble {p r : ℕ} : p ∈ trouble r ↔ Bad 2 (8*r+1) p
```

- `cardCost` · line 2964 · unverified · axioms unavailable

```lean
lemma cardCost (r : ℕ) : (trouble r).card ≤ cost r
```

- `costBound` · line 2971 · unverified · axioms unavailable

```lean
lemma costBound {n x r : ℕ} (he : n = x^4+r)
    (hh : ∀ p, Bad 2 (8*r+1) p → 8*n+1 < p^3230) : cost r < 3230
```

- `splitTrouble` · line 2991 · unverified · axioms unavailable

```lean
lemma splitTrouble (r : ℕ) :
    ∃ a b : ℕ, 8*r+1 = (∏ p ∈ trouble r,p) * (a^2+2*b^2)
```

- `selected` · line 3028 · unverified · axioms unavailable

```lean
lemma selected {n Z L : ℕ} (hz : 11 ≤ Z) (hL : (L + 385*Z^801)^4 ≤ n)
    (E : Finset ℕ) (hE : 16 * E.card < Z) :
    ∃ x r, L ≤ x ∧ x < L+385*Z^801 ∧ n=x^4+r ∧ ¬ IsSquare r ∧
      ∀ p ∈ trouble r, Z < p ∧ p ∉ E
```

- `gapOfMiss` · line 3060 · unverified · axioms unavailable

```lean
lemma gapOfMiss {n Z x r : ℕ} (hz : 11 ≤ Z) (hhi : n < (770*(Z+1)^801)^4)
    (he : n=x^4+r) (hs : ¬ IsSquare r) (hL : ∀ p ∈ trouble r, Z < p)
    (hf : ¬ ∃ y, P n x y) : Gap n Z r
```

- `newGap` · line 3082 · unverified · axioms unavailable

```lean
lemma newGap {n Z : ℕ} (hz : 11 ≤ Z) (hlo : (770*Z^801)^4 ≤ n)
    (hhi : n < (770*(Z+1)^801)^4) (hf : a n ≤ 1) (E : Finset ℕ) (hE : 16 * E.card < Z) :
    ∃ r, Gap n Z r ∧ Disjoint (trouble r) E
```

- `disjointGaps` · line 3100 · unverified · axioms unavailable

```lean
lemma disjointGaps {n Z : ℕ} (hz : 11 ≤ Z) (hlo : (770*Z^801)^4 ≤ n)
    (hhi : n < (770*(Z+1)^801)^4) (hf : a n ≤ 1) (k : ℕ) (hk : 51680*k ≤ Z) :
    ∃ s : Finset ℕ, s.card = k ∧ (∀ r ∈ s, Gap n Z r) ∧
      ∀ r ∈ s, ∀ t ∈ s, r ≠ t → Disjoint (trouble r) (trouble t)
```

- `closeTwo` · line 3143 · unverified · axioms unavailable

```lean
lemma closeTwo {s : Finset ℕ} {ε : ℝ} (e : ℕ → ℝ)
    (hε : 0 < ε) (hL : 2 ≤ s.card) (he : ∀ h ∈ s, |e h| ≤ ε) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ |e j-e i| * s.card ≤ 5*ε
```

- `firstDenom` · line 3174 · unverified · axioms unavailable

```lean
lemma firstDenom {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ range M)
    (hε : 0 < ε) (hL : 2 ≤ s.card)
    (he : ∀ h ∈ s, Near (h*α) ε) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ∧ Near (q*α) (5*ε/s.card)
```

- `minimalGap` · line 3185 · unverified · axioms unavailable

```lean
lemma minimalGap {α T : ℝ} {q i j : ℕ} {a b c : ℤ}
    (ha : |q*α-a| ≤ T)
    (hmin : ∀ m : ℕ, 0 < m → m < q → ¬Near (m*α) T)
    (hij : i<j) (hd : j-i<q) (ht : (q:ℤ)*b-a*i = q*c-a*j) : False
```

- `integerCount` · line 3203 · unverified · axioms unavailable

```lean
lemma integerCount (R : ℝ) (hr : 0 ≤ R) :
    ((Icc (-⌊R⌋) ⌊R⌋).card : ℝ) ≤ 2*R+1
```

- `concentration` · line 3212 · unverified · axioms unavailable

```lean
lemma concentration {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ range M)
    (hε : 0 < ε) (hL : 2 ≤ s.card) (hsize : 32*M*ε < s.card)
    (he : ∀ h ∈ s, Near (h*α) ε) :
    ∃ q : ℕ, 0 < q ∧ q*s.card ≤ 8*M ∧ Near (q*α) (5*ε/s.card)
```

- `phase_add` · line 3278 · unverified · axioms unavailable

```lean
lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y
```

- `phase_norm` · line 3285 · unverified · axioms unavailable

```lean
lemma phase_norm (x : ℝ) : ‖phase x‖ = 1
```

- `phase_int` · line 3287 · unverified · axioms unavailable

```lean
lemma phase_int (a : ℤ) : phase a = 1
```

- `phase_neg` · line 3293 · unverified · axioms unavailable

```lean
lemma phase_neg (x : ℝ) : phase (-x) = starRingEnd ℂ (phase x)
```

- `phase_sub` · line 3298 · unverified · axioms unavailable

```lean
lemma phase_sub (x y : ℝ) : phase (x-y) = phase x * starRingEnd ℂ (phase y)
```

- `waveBound` · line 3301 · unverified · axioms unavailable

```lean
lemma waveBound (P : ℕ → ℝ) (N : ℕ) : ‖wave P N‖ ≤ N
```

- `phaseLower` · line 3305 · unverified · axioms unavailable

```lean
lemma phaseLower (x : ℝ) : 4*|x-round x| ≤ ‖phase x-1‖
```

- `linearBound` · line 3323 · unverified · axioms unavailable

```lean
lemma linearBound {P : ℕ → ℝ} {α β : ℝ} (h : ∀ i, P i = α*i+β) (N : ℕ) :
    ‖wave P N‖*|α-round α| ≤ 1
```

- `triangleSum` · line 3343 · unverified · axioms unavailable

```lean
lemma triangleSum (P : ℕ → ℝ) (N : ℕ) :
    ‖wave P N‖^2 ≤ 2 * ∑ h ∈ range N, ‖wave (delta P h) (N-h)‖
```

- `scale_pos` · line 3391 · unverified · axioms unavailable

```lean
lemma scale_pos {M : ℕ} (hM : 0<M) (i : ℕ) : 0 < scale M i
```

- `levelBound` · line 3395 · unverified · axioms unavailable

```lean
lemma levelBound (F : ℕ → ℝ) {M N : ℕ} (hM : 0<M) (hf : ∀ h, F h ≤ M) (J : ℕ) :
    ∑ h ∈ range N, F h ≤ N * scale M J +
      ∑ j ∈ range J, (level F N M j).card * scale M j
```

- `largeLevel` · line 3414 · unverified · axioms unavailable

```lean
lemma largeLevel {P : ℕ → ℝ} {N M K J : ℕ} (hN : N≤M) (hM : 0<M) (hk : 0<K)
    (hJ : 4*K^2 ≤ 2^J) (h : (M:ℝ) ≤ K*‖wave P N‖) :
    let F (i : ℕ)
```

- `Near.mono` · line 3462 · unverified · axioms unavailable

```lean
lemma Near.mono {x t r : ℝ} (h : Near x t) (ht : t ≤ r) : Near x r
```

- `quadraticInverse` · line 3466 · unverified · axioms unavailable

```lean
lemma quadraticInverse {P : ℕ → ℝ} {N M K J : ℕ} {α β γ : ℝ}
    (hp : ∀ i, P i = α*i^2+β*i+γ) (hN : N≤M) (hk : 0<K)
    (hJ : 4*K^2 ≤ 2^J) (hM : 256*J*K^2<M) (h : (M:ℝ) ≤ K*‖wave P N‖) :
    Arc α M 2 (256*J*K^2)
```

- `commonDenom` · line 3526 · unverified · axioms unavailable

```lean
lemma commonDenom {D : ℕ} (hD : 0<D) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ h ∈ s, 0<f h ∧ f h≤D) :
    ∃ q, 0<q ∧ q≤D ∧ s.card ≤ D*(s.filter (fun h => f h=q)).card
```

- `liftArc` · line 3540 · unverified · axioms unavailable

```lean
lemma liftArc {α : ℝ} {B D M d : ℕ} (hD : 0<D) (hd : 0<d)
    (hM : boost B D < M) {s : Finset ℕ} (hs : s ⊆ range M) (hc : M ≤ B*s.card)
    (ha : ∀ h ∈ s, Arc (h*α) M d D) : Arc α M (d+1) (boost B D)
```

- `manyDiff` · line 3579 · unverified · axioms unavailable

```lean
lemma manyDiff {P : ℕ → ℝ} {N M K : ℕ} (hN : N≤M) (hm : 0<M)
    (h : (M:ℝ) ≤ K*‖wave P N‖) :
    ∃ s ⊆ range M, M ≤ 4*K^2*s.card ∧
      ∀ i ∈ s, (M:ℝ) ≤ (↑(4*K^2:ℕ):ℝ)*‖wave (delta P i) (N-i)‖
```

- `boost_ge` · line 3609 · unverified · axioms unavailable

```lean
lemma boost_ge {B : ℕ} (hB : 0<B) (D : ℕ) : D ≤ boost B D
```

- `quarticInverse` · line 3618 · unverified · axioms unavailable

```lean
lemma quarticInverse {M K J : ℕ} {α : ℝ}
    (hk : 0<K) (hj : 0<J) (hJ : 4*(4*(4*K^2)^2)^2 ≤ 2^J)
    (hM : quarticScale K J < M)
    (h : (M:ℝ) ≤ K*‖wave (fun i => α*i^4) M‖) :
    Arc α M 4 (12*quarticScale K J)
```

- `arcPiece` · line 3657 · unverified · axioms unavailable

```lean
lemma arcPiece {W q D : ℕ} (hq : 0<q) (hD : q≤D) (hW : 8*D<W) :
    ((range W).filter (fun b => Near (q*freq W b) (8*(D:ℝ)/W))).card ≤ 38*D
```

- `arcCount` · line 3710 · unverified · axioms unavailable

```lean
lemma arcCount {W M d D : ℕ} (hW : W=8*M^d) :
    ((range W).filter (fun b => Arc (freq W b) M d D)).card ≤ 38*D^2
```

- `amp_mem` · line 3731 · unverified · axioms unavailable

```lean
lemma amp_mem (P : ℕ → ℝ) {M : ℕ} (hm : 0<M) : amp P M ∈ Set.Icc (0:ℝ) 1
```

- `amp_big` · line 3734 · unverified · axioms unavailable

```lean
lemma amp_big {P : ℕ → ℝ} {M j : ℕ} (hm : 0<M) (h : 1/(2:ℝ)^j ≤ amp P M) :
    (M:ℝ) ≤ (↑(2^j:ℕ):ℝ)*‖wave P M‖
```

- `scaleSmall` · line 3741 · unverified · axioms unavailable

```lean
lemma scaleSmall (j : ℕ) : 12 * quarticScale (2^j) (14+8*j) ≤ rad j
```

- `qlevel` · line 3752 · unverified · axioms unavailable

```lean
lemma qlevel (j : ℕ) : 4*(4*(4*(2^j)^2)^2)^2 ≤ (2:ℕ)^(14+8*j)
```

- `Arc.increase` · line 3760 · unverified · axioms unavailable

```lean
lemma Arc.increase {α : ℝ} {M d D E : ℕ} (h : Arc α M d D) (hle : D≤E) :
    Arc α M d E
```

- `quarticArc` · line 3765 · unverified · axioms unavailable

```lean
lemma quarticArc {H W b j : ℕ} (hH : rad j < H) (h : 1/(2:ℝ)^j ≤ Xamp H W b) :
    Arc (freq W b) H 4 (rad j)
```

- `quarticCount` · line 3772 · unverified · axioms unavailable

```lean
lemma quarticCount {H W : ℕ} (hW : W=8*H^4) (j : ℕ) :
    ((range W).filter (fun b => 1/(2:ℝ)^j ≤ Xamp H W b)).card ≤ 2^(1000*(j+1))
```

- `quadraticArc` · line 3790 · unverified · axioms unavailable

```lean
lemma quadraticArc {c l M W b j : ℕ} (hc : 1≤c) (hc' : c≤2) (hM : qrad j < M)
    (h : 1/(2:ℝ)^j ≤ Qamp c l M W b) : Arc (freq W b) M 2 (2*qrad j)
```

- `quadraticCount` · line 3803 · unverified · axioms unavailable

```lean
lemma quadraticCount {M W c : ℕ} (hW : W=8*M^2) (hc : 1≤c) (hc' : c≤2) (l j : ℕ) :
    ((range W).filter (fun b => 1/(2:ℝ)^j ≤ Qamp c l M W b)).card ≤
      2^26*(j+1)^2*(2^j)^4
```

- `layerMajor` · line 3821 · unverified · axioms unavailable

```lean
lemma layerMajor (F : ℕ → ℝ) {s : Finset ℕ} (hF : ∀ b ∈ s, 0 ≤ F b ∧ F b ≤ 1)
    (J m : ℕ) : ∑ b ∈ s, (F b)^m ≤ s.card*(1/(2:ℝ)^J)^m +
      ∑ i ∈ range J, ((s.filter (fun b => 1/(2:ℝ)^(i+1) ≤ F b)).card:ℝ)*(1/(2:ℝ)^i)^m
```

- `fourthCancel` · line 3841 · unverified · axioms unavailable

```lean
lemma fourthCancel {i J : ℕ} (hi : (i:ℝ)+1 ≤ J) :
    (↑(2^26*(i+1+1)^2*(2^(i+1))^4:ℕ):ℝ)*(1/(2:ℝ)^i)^4 ≤
      2^30*((J:ℝ)+1)^2
```

- `fourConst` · line 3852 · unverified · axioms unavailable

```lean
lemma fourConst (x : ℝ) (hx : 0≤x) :
    1+250*(x+1)*(2^30*(250*(x+1)+1)^2) ≤ 2^56*(x+1)^3
```

- `massConst` · line 3856 · unverified · axioms unavailable

```lean
lemma massConst {x t : ℝ} (y z : ℝ) (h1 : 0≤x) (h : x≤t) :
    x^2*y^2*z^2 ≤ t^2*(y^4+z^4)
```

- `fourthSmall` · line 3863 · unverified · axioms unavailable

```lean
lemma fourthSmall {M W c : ℕ} (hM : 0<M) (hW : W=8*M^2) (hc : 1≤c) (hc' : c≤2)
    (l j : ℕ) {s : Finset ℕ} (hs : s ⊆ range W) (hs' : s.card ≤ 2^(1000*(j+1))) :
    ∑ b ∈ s, Qamp c l M W b ^ 4 ≤ (2:ℝ)^56 * (j+1:ℝ)^3
```

- `polyScale` · line 3886 · unverified · axioms unavailable

```lean
lemma polyScale (j : ℕ) : ((j:ℝ)+1+1)^3 ≤ 32*2^j
```

- `massNonneg` · line 3900 · unverified · axioms unavailable

```lean
lemma massNonneg (H W b : ℕ) : 0 ≤ mass H W b
```

- `massBand` · line 3903 · unverified · axioms unavailable

```lean
lemma massBand {H W j : ℕ} {s : Finset ℕ} (hH : 0<H) (hW : W=8*H^4)
    (hs : s ⊆ range W) (hx : ∀ b ∈ s, Xamp H W b ≤ 1/2^j)
    (hl : ∀ b ∈ s, 1/(2:ℝ)^(j+1) ≤ Xamp H W b) :
    ∑ b ∈ s, mass H W b ≤ 2^62/2^j
```

- `massLe` · line 3927 · unverified · axioms unavailable

```lean
lemma massLe {H W b : ℕ} (hH : 0<H) : mass H W b ≤ Xamp H W b ^ 2
```

- `massTail` · line 3935 · unverified · axioms unavailable

```lean
lemma massTail {H W : ℕ} (hH : 0<H) (hW : W=8*H^4)
    (j : ℕ) (s : Finset ℕ) (hs : s ⊆ range W) (hx : ∀ b ∈ s, Xamp H W b ≤ 1/2^j) :
    ∑ b ∈ s, mass H W b ≤ (2:ℝ)^63/2^j
```

- `massTotal` · line 3968 · unverified · axioms unavailable

```lean
lemma massTotal {H W : ℕ} (hH : 0<H) (hW : W=8*H^4) :
    ∑ b ∈ range W, mass H W b ≤ (2:ℝ)^63
```

- `phaseSmall` · line 3979 · unverified · axioms unavailable

```lean
lemma phaseSmall {t H W b j : ℕ} (hH : rad j<H) (ht : ShiftOK H j t)
    (hb : 1/(2:ℝ)^j ≤ Xamp H W b) : ‖phase (t*freq W b)-1‖ ≤ 1/(2:ℝ)^j
```

- `shiftBound` · line 4002 · unverified · axioms unavailable

```lean
lemma shiftBound {H W j t : ℕ} (hH : rad j < H) (hW : W=8*H^4) (ht : ShiftOK H j t) :
    ∑ b ∈ range W, shiftCost H W t b ≤ (2:ℝ)^66/2^j
```

- `phaseScale` · line 4032 · unverified · axioms unavailable

```lean
lemma phaseScale (x : ℝ) (n : ℕ) : phase (n*x) = phase x ^ n
```

- `nontrivial` · line 4039 · unverified · axioms unavailable

```lean
lemma nontrivial {x : ℝ} (hx : -1 < x) (hx' : x < 1) (hx0 : x ≠ 0) :
    phase x ≠ 1
```

- `gridChar` · line 4050 · unverified · axioms unavailable

```lean
lemma gridChar {W i j : ℕ} (hi : i<W) (hj : j<W) :
    ∑ b ∈ range W, phase (((i:ℝ)-j)*freq W b) = if i=j then (W:ℂ) else 0
```

- `specParseval` · line 4077 · unverified · axioms unavailable

```lean
lemma specParseval {s : Finset ℕ} {W : ℕ} (hs : s ⊆ range W) :
    ∑ b ∈ range W, ‖spec s W b‖^2 = (W:ℝ)*s.card
```

- `seriesFactor` · line 4102 · unverified · axioms unavailable

```lean
lemma seriesFactor (H W b : ℕ) :
    series H W b = wave (fun i => freq W b*i^4) H *
      wave (fun i => 1*freq W b*i^2+0*freq W b*i) (H^2) *
      wave (fun i => 2*freq W b*i^2+1*freq W b*i) (H^2)
```

- `seriesNorm` · line 4120 · unverified · axioms unavailable

```lean
lemma seriesNorm {H : ℕ} (hH : 0<H) (W b : ℕ) :
    ‖series H W b‖^2 = (H:ℝ)^10*mass H W b
```

- `valueBound` · line 4127 · unverified · axioms unavailable

```lean
lemma valueBound {H : ℕ} {p : ℕ × ℕ × ℕ} (h : p ∈ triples H) : value p < 5*H^4
```

- `visitsEq` · line 4142 · unverified · axioms unavailable

```lean
lemma visitsEq {s : Finset ℕ} {H W t : ℕ} (hW : W=8*H^4)
    (ht : t ≤ H^4) (hs : s ⊆ range W) :
    (visits H t s:ℂ)*W =
      ∑ b ∈ range W, (phase (t*freq W b)*series H W b) * starRingEnd ℂ (spec s W b)
```

- `visitsDiff` · line 4171 · unverified · axioms unavailable

```lean
lemma visitsDiff {s : Finset ℕ} {H W t : ℕ} (hW : W=8*H^4)
    (ht : t ≤ H^4) (hs : s ⊆ range W) :
    ((visits H t s:ℂ)-visits H 0 s)*W =
      ∑ b ∈ range W, ((phase (t*freq W b)-1)*series H W b) * starRingEnd ℂ (spec s W b)
```

- `shiftSize` · line 4180 · unverified · axioms unavailable

```lean
lemma shiftSize {H j t : ℕ} (ht : ShiftOK H j t) : t≤H^4
```

- `visitsBound` · line 4183 · unverified · axioms unavailable

```lean
lemma visitsBound {s : Finset ℕ} {H W j t : ℕ} (hH : rad j<H) (hW : W=8*H^4)
    (ht : ShiftOK H j t) (hs : s ⊆ range W) :
    ((visits H t s:ℝ)-visits H 0 s)^2 ≤ (H:ℝ)^10*(2^66/2^j)
```

- `coordBound` · line 4228 · unverified · axioms unavailable

```lean
lemma coordBound {a : ℤ} {m : ℕ} (h : a^2 ≤ m) : a ∈ Icc (-(m:ℤ)) (m:ℤ)
```

- `memPts` · line 4241 · unverified · axioms unavailable

```lean
lemma memPts {d m : ℕ} (hd : 0<d) {z : Pt} :
    z ∈ pts d m ↔ z.1^2+(d:ℤ)*z.2^2=m
```

- `rotNorm` · line 4253 · unverified · axioms unavailable

```lean
lemma rotNorm {d p : ℕ} {u v : ℤ} (h : u^2+(d:ℤ)*v^2=p) (z : Pt) :
    (rot d u v z).1^2+(d:ℤ)*(rot d u v z).2^2 = (p:ℤ)*(z.1^2+(d:ℤ)*z.2^2)
```

- `rotRot` · line 4257 · unverified · axioms unavailable

```lean
lemma rotRot {d p : ℕ} {u v : ℤ} (h : u^2+(d:ℤ)*v^2=p) (z : Pt) :
    rot d u (-v) (rot d u v z) = dil p z
```

- `dilInj` · line 4261 · unverified · axioms unavailable

```lean
lemma dilInj {p : ℕ} (hp : 0<p) : Function.Injective (dil p)
```

- `rotInj` · line 4267 · unverified · axioms unavailable

```lean
lemma rotInj {d p : ℕ} {u v : ℤ} (hp : 0<p) (h : u^2+(d:ℤ)*v^2=p) :
    Function.Injective (rot d u v)
```

- `unscale` · line 4273 · unverified · axioms unavailable

```lean
lemma unscale {d p m : ℕ} {z : Pt} (hd : 0<d) (hp : 0<p)
    (hz : z ∈ pts d (p*m)) (h : (p:ℤ) ∣ z.1 ∧ (p:ℤ) ∣ z.2) :
    ∃ k, m=p*k ∧ z ∈ (pts d k).image (dil p)
```

- `memRot` · line 4287 · unverified · axioms unavailable

```lean
lemma memRot {d p m : ℕ} {u v : ℤ} (hd : 0<d) (hp : 0<p)
    (h : u^2+(d:ℤ)*v^2=p) {z : Pt} :
    z ∈ (pts d m).image (rot d u v) ↔ z ∈ pts d (p*m) ∧
      (p:ℤ) ∣ (rot d u (-v) z).1 ∧ (p:ℤ) ∣ (rot d u (-v) z).2
```

- `splitData` · line 4309 · unverified · axioms unavailable

```lean
lemma splitData {d p : ℕ} (hd : d=2 ∨ d=3) (hp : Nat.Prime p)
    (ho : p ≠ 2) (hpd : ¬p ∣ d) (hr : IsSquare (-(d:ZMod p))) :
    ∃ u v : ℤ, u^2+(d:ℤ)*v^2=p ∧ (u:ZMod p) ≠ 0
```

- `redEq` · line 4326 · unverified · axioms unavailable

```lean
lemma redEq {d p m : ℕ} {z : Pt} (hd : 0<d) (hz : z ∈ pts d (p*m)) :
    (z.1:ZMod p)^2+d*(z.2:ZMod p)^2=0
```

- `preimage` · line 4332 · unverified · axioms unavailable

```lean
lemma preimage {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p)
    (h : u^2+(d:ℤ)*v^2=p) (hu : (u:ZMod p) ≠ 0) (z : Pt)
    (he : (u:ZMod p)*z.1+d*v*z.2=0) : divBoth p (rot d u (-v) z)
```

- `unionRot` · line 4346 · unverified · axioms unavailable

```lean
lemma unionRot {d p : ℕ} {u v : ℤ} (hd : 0<d) (hp : Nat.Prime p)
    (h : u^2+(d:ℤ)*v^2=p) (hu : (u:ZMod p) ≠ 0) (m : ℕ) :
    (pts d m).image (rot d u v) ∪ (pts d m).image (rot d u (-v)) = pts d (p*m)
```

- `rotBoth` · line 4366 · unverified · axioms unavailable

```lean
lemma rotBoth {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (ho : p ≠ 2)
    (hu : (u:ZMod p) ≠ 0) (z : Pt) :
    divBoth p (rot d u (-v) z) ∧ divBoth p (rot d u (- -v) z) ↔ divBoth p z
```

- `commonEmpty` · line 4388 · unverified · axioms unavailable

```lean
lemma commonEmpty {d p m : ℕ} (hd : 0<d) (hp : 0<p) (h : ¬p ∣ m) :
    (common d p m).card=0
```

- `commonCard` · line 4397 · unverified · axioms unavailable

```lean
lemma commonCard {d p : ℕ} (hd : 0<d) (hp : 0<p) (m : ℕ) :
    (common d p (p*m)).card = C d m
```

- `splitRec` · line 4414 · unverified · axioms unavailable

```lean
lemma splitRec {d p : ℕ} (hd : d=2 ∨ d=3) (hp : Nat.Prime p)
    (ho : p≠2) (hpd : ¬ p ∣ d) (hr : IsSquare (-(d:ZMod p))) (m : ℕ) :
    C d (p*m) + (common d p m).card = 2*C d m
```

- `inertRec` · line 4431 · unverified · axioms unavailable

```lean
lemma inertRec {d p : ℕ} (hd : 0<d) (hp : Nat.Prime p)
    (hr : ¬IsSquare (-(d:ZMod p))) (m : ℕ) :
    C d (p*m) = (common d p m).card
```

- `primePart` · line 4455 · unverified · axioms unavailable

```lean
lemma primePart {d p b : ℕ} (hd : d=2 ∨ d=3) (hp : Nat.Prime p)
    (ho : p≠2) (hpd : ¬ p ∣ d) (hb : ¬p ∣ b) (e : ℕ) :
    C d (p^e*b) = factor d p e * C d b
```

- `removeFactor` · line 4480 · unverified · axioms unavailable

```lean
lemma removeFactor {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hdiv : p ∣ m) (d : ℕ) :
    mult d m = factor d p (m.factorization p) * mult d (m/p^m.factorization p)
```

- `countOne` · line 4501 · unverified · axioms unavailable

```lean
lemma countOne {d : ℕ} (hd : d=2 ∨ d=3) : C d 1 = 2
```

- `countFormula` · line 4504 · unverified · axioms unavailable

```lean
lemma countFormula {d m : ℕ} (hd : d=2 ∨ d=3) (hm : m%2=1) (hc : m.Coprime d) :
    C d m = 2 * mult d m
```

- `signedNorm` · line 4535 · unverified · axioms unavailable

```lean
lemma signedNorm {r : ℕ} {z : Pt} (h : z ∈ pts 2 (8*r+1)) :
    8*r+1 = z.1.natAbs^2+2*z.2.natAbs^2
```

- `characteristic` · line 4542 · unverified · axioms unavailable

```lean
lemma characteristic {r : ℕ} {z : Pt} (h : z ∈ pts 2 (8*r+1)) :
    z.1.natAbs=2*index z+1 ∧ ∃ k, z.2.natAbs=2*k ∧ index z*(index z+1)/2+k^2=r
```

- `signedPoint` · line 4554 · unverified · axioms unavailable

```lean
lemma signedPoint {r y k : ℕ} (h : y*(y+1)/2+k^2=r) :
    (↑(2*y+1:ℕ),↑(2*k:ℕ)) ∈ pts 2 (8*r+1)
```

- `memBase` · line 4562 · unverified · axioms unavailable

```lean
lemma memBase {r y : ℕ} : y ∈ base r ↔ ∃ k, y*(y+1)/2+k^2=r
```

- `memSquareY` · line 4572 · unverified · axioms unavailable

```lean
lemma memSquareY {r y : ℕ} :
    y ∈ squareY r ↔ 0<y ∧ ∃ k, y*(y+1)/2+k^2=r
```

- `memSigns` · line 4578 · unverified · axioms unavailable

```lean
lemma memSigns {z : ℤ} {n : ℕ} : z ∈ signs n ↔ z.natAbs=n
```

- `cardSigns` · line 4582 · unverified · axioms unavailable

```lean
lemma cardSigns {n : ℕ} (h : 0<n) : (signs n).card=2
```

- `fiberEq` · line 4587 · unverified · axioms unavailable

```lean
lemma fiberEq {r y k : ℕ} (hk : y*(y+1)/2+k^2=r) :
    fiber r y = signs (2*y+1) ×ˢ signs (2*k)
```

- `boundarySize` · line 4608 · unverified · axioms unavailable

```lean
lemma boundarySize (r : ℕ) : (boundary r).card = sqTag (8*r+1)
```

- `fiberSize` · line 4630 · unverified · axioms unavailable

```lean
lemma fiberSize {r y : ℕ} (hy : y ∈ base r) :
    (fiber r y).card + (if (2*y+1)^2=8*r+1 then 2 else 0) = 4
```

- `countBase` · line 4642 · unverified · axioms unavailable

```lean
lemma countBase (r : ℕ) : 2*(base r).card = mult 2 (8*r+1)+sqTag (8*r+1)
```

- `squareCount` · line 4653 · unverified · axioms unavailable

```lean
lemma squareCount (r : ℕ) :
    2*(squareY r).card + 2*sqTag r = mult 2 (8*r+1)+sqTag (8*r+1)
```

- `modThree` · line 4668 · unverified · axioms unavailable

```lean
lemma modThree {r : ℕ} {z : Pt} (hz : z ∈ pts 3 (6*r+1)) : z.1%3≠0
```

- `orientedCount` · line 4678 · unverified · axioms unavailable

```lean
lemma orientedCount (r : ℕ) : (oriented r).card = mult 3 (6*r+1)
```

- `orientedEquiv` · line 4714 · unverified · axioms unavailable

```lean
lemma orientedEquiv {r : ℕ} {z : Pt} : z ∈ pentPts r ↔ PentOK r (u z) (v z)
```

- `pentSound` · line 4728 · unverified · axioms unavailable

```lean
lemma pentSound {r : ℕ} {z : Pt} (hz : z ∈ pentPts r) :
    0<pIndex z ∧ ∃ k, pIndex z*(pIndex z+1)/2+k*(3*k-1)/2=r
```

- `recover` · line 4735 · unverified · axioms unavailable

```lean
lemma recover {r y k : ℕ} (hy : 0<y)
    (h : y*(y+1)/2+k*(3*k-1)/2=r) : ∃ z ∈ pentPts r, pIndex z=y
```

- `memPentY` · line 4757 · unverified · axioms unavailable

```lean
lemma memPentY {r y : ℕ} :
    y ∈ pentY r ↔ 0<y ∧ ∃ k, y*(y+1)/2+k*(3*k-1)/2=r
```

- `pentInjective` · line 4766 · unverified · axioms unavailable

```lean
lemma pentInjective (r : ℕ) : Set.InjOn pIndex ↑(pentPts r)
```

- `pentCount` · line 4784 · unverified · axioms unavailable

```lean
lemma pentCount (r : ℕ) : (pentY r).card+(missed r).card = mult 3 (6*r+1)
```

- `indexCount` · line 4794 · unverified · axioms unavailable

```lean
lemma indexCount (r : ℕ) :
    2*(indices r).card + correction r = gross r
```

- `memIndices` · line 4802 · unverified · axioms unavailable

```lean
lemma memIndices {x y r : ℕ} : y ∈ indices r ↔ P (x^4+r) x y
```

- `memPairs` · line 4815 · unverified · axioms unavailable

```lean
lemma memPairs {n x y : ℕ} : (x,y) ∈ pairs n ↔ P n x y
```

- `countSum` · line 4829 · unverified · axioms unavailable

```lean
lemma countSum (n : ℕ) : a n = ∑ x ∈ shifts n, (indices (n-x^4)).card
```

- `exactCount` · line 4843 · unverified · axioms unavailable

```lean
lemma exactCount (n : ℕ) : 2*a n + (∑ x ∈ shifts n, correction (n-x^4)) =
    ∑ x ∈ shifts n, gross (n-x^4)
```

- `oneIndex` · line 4848 · unverified · axioms unavailable

```lean
lemma oneIndex {n x r : ℕ} (he : n=x^4+r) : (indices r).card ≤ a n
```

- `sqLimit` · line 4856 · unverified · axioms unavailable

```lean
lemma sqLimit {n x r : ℕ} (he : n=x^4+r) (hn : a n≤1) :
    mult 2 (8*r+1) + sqTag (8*r+1) ≤ 2+2*sqTag r
```

- `oneIfInert` · line 4864 · unverified · axioms unavailable

```lean
lemma oneIfInert {d m p : ℕ} (h : 0 < mult d m) (hp : p ∈ m.primeFactors)
    (hi : ¬split d p) : Even (m.factorization p)
```

- `factorDv` · line 4873 · unverified · axioms unavailable

```lean
lemma factorDv {m d p : ℕ} (hp : p ∈ m.primeFactors) (hs : split d p) :
    (m.factorization p+1) ∣ mult d m
```

- `atMostOneSplit` · line 4879 · unverified · axioms unavailable

```lean
lemma atMostOneSplit {m d : ℕ} (h : 0 < mult d m) (hl : mult d m≤2)
    {p : ℕ} (hp : p ∈ m.primeFactors) (hs : split d p) :
    m.factorization p = 1 ∧ ∀ q ∈ m.primeFactors, split d q → q=p
```

- `allInert` · line 4906 · unverified · axioms unavailable

```lean
lemma allInert {m d : ℕ} (h : 0 < mult d m)
    (hi : ∀ p ∈ m.primeFactors, ¬split d p) (hm : 0 < m) : inertSquare d m
```

- `smallMult` · line 4923 · unverified · axioms unavailable

```lean
lemma smallMult {d m : ℕ} (hm : 0 < m) (h : 0 < mult d m) (hl : mult d m≤2) :
    inertSquare d m ∨ ∃ p t, Nat.Prime p ∧ split d p ∧ m=p*t ∧ inertSquare d t
```

- `multPos` · line 4947 · unverified · axioms unavailable

```lean
lemma multPos {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) : 0 < mult d m
```

- `onlyShift` · line 4957 · unverified · axioms unavailable

```lean
lemma onlyShift {n x r : ℕ} (he : n=x^4+r) (hn : a n≤1) (hr : ¬IsSquare r)
    (hc : LocalNorm 2 (8*r+1)) :
    inertSquare 2 (8*r+1) ∨ ∃ p t, Nat.Prime p ∧ split 2 p ∧ 8*r+1=p*t ∧ inertSquare 2 t
```

- `primitiveSquare` · line 4964 · unverified · axioms unavailable

```lean
lemma primitiveSquare {r : ℕ} (hs : IsSquare r) :
    ∀ p ∈ (8*r+1).primeFactors, split 2 p
```

- `noInert` · line 4979 · unverified · axioms unavailable

```lean
lemma noInert {d m : ℕ} (hm : 0 < m) (h : inertSquare d m)
    (hs : ∀ p ∈ m.primeFactors, split d p) : m=1
```

- `squareMiss` · line 4988 · unverified · axioms unavailable

```lean
lemma squareMiss {r : ℕ} (hr : IsSquare r) (h : (squareY r).card=0) :
    8*r+1 = 1 ∨ Nat.Prime (8*r+1)
```

- `flipInj` · line 5008 · unverified · axioms unavailable

```lean
lemma flipInj : Function.Injective flip
```

- `flipMem` · line 5012 · unverified · axioms unavailable

```lean
lemma flipMem {s : ℕ} {z : Pt} (hz : z ∈ oriented s) : flip z ∈ oriented s
```

- `admitIf` · line 5019 · unverified · axioms unavailable

```lean
lemma admitIf {r : ℕ} (hn : ¬IsSquare (24*r+1)) {z : Pt} (hz : z ∈ oriented r)
    (hu : 0 ≤ u z) : z ∈ pentPts r
```

- `orientRot` · line 5043 · unverified · axioms unavailable

```lean
lemma orientRot {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    {c d : ℤ} (h : c^2+3*d^2=f) (hc : c%3=1) {z : Pt} (hz : z ∈ oriented s) :
    rot 3 c d z ∈ oriented r
```

- `rotNonneg` · line 5054 · unverified · axioms unavailable

```lean
lemma rotNonneg {c d : ℤ} (z : Pt) (h : 0 ≤ (-c+3*d)*z.1) :
    0 ≤ u (rot 3 c d z) ∨ 0 ≤ u (rot 3 c d (flip z))
```

- `coverFour` · line 5064 · unverified · axioms unavailable

```lean
lemma coverFour {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    {c d : ℤ} (h : c^2+3*d^2=f) (hc : c%3=1) (hd : |c| < 3*d)
    (hn : ¬IsSquare (24*r+1)) :
    mult 3 (6*s+1) ≤ 2*((passed r s c d).card+(passed r s c (-d)).card)
```

- `passedSub` · line 5092 · unverified · axioms unavailable

```lean
lemma passedSub (r s : ℕ) (c d : ℤ) :
    (passed r s c d).image (rot 3 c d) ⊆ pentPts r
```

- `passedBound` · line 5098 · unverified · axioms unavailable

```lean
lemma passedBound {f : ℕ} {c d : ℤ} (hf : 0<f) (h : c^2+3*d^2=f) (r s : ℕ) :
    (passed r s c d).card ≤ (pentY r).card
```

- `sectorCount` · line 5105 · unverified · axioms unavailable

```lean
lemma sectorCount {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    (hf : Sector f) (hn : ¬IsSquare (24*r+1)) :
    mult 3 (6*s+1) ≤ 4*(pentY r).card
```

- `sectorUnit` · line 5114 · unverified · axioms unavailable

```lean
lemma sectorUnit {p : ℕ} (hp : p.Prime) {c d : ℤ}
    (h : c^2+3*d^2=p) (hc : c%3=1) : (c:ZMod p)≠0
```

- `primeSectorCount` · line 5122 · unverified · axioms unavailable

```lean
lemma primeSectorCount {r s p : ℕ} (he : 6*r+1=p*(6*s+1))
    (hp : p.Prime) (hf : Sector p) (hnd : ¬p ∣ 6*s+1) (hn : ¬IsSquare (24*r+1)) :
    mult 3 (6*s+1) ≤ 2*(pentY r).card
```

- `pentLimit` · line 5149 · unverified · axioms unavailable

```lean
lemma pentLimit {n x r : ℕ} (he : n=x^4+r) (hn : a n≤1) : (pentY r).card ≤ 1
```

- `primeSectorSingle` · line 5152 · unverified · axioms unavailable

```lean
lemma primeSectorSingle {n x r p s : ℕ} (he : n=x^4+r) (hn : a n≤1)
    (hf : 6*r+1=p*(6*s+1)) (hp : p.Prime) (hsec : Sector p)
    (hnd : ¬p ∣ 6*s+1) (hns : ¬IsSquare (24*r+1)) (hl : LocalNorm 3 (6*s+1)) :
    inertSquare 3 (6*s+1) ∨ ∃ q t, Nat.Prime q ∧ split 3 q ∧ 6*s+1=q*t ∧ inertSquare 3 t
```

- `slopeEq` · line 5173 · unverified · axioms unavailable

```lean
lemma slopeEq {x y a b A c : ℝ} (hx : a^2+c*x^4=A) (hy : b^2+c*y^4=A)
    (hxy : x < y) :
    (y-x)*slope x y a b=a-b ∧
    (a+b)*slope x y a b = c*h3 x y
```

- `bendEq` · line 5183 · unverified · axioms unavailable

```lean
lemma bendEq {x y z a b e c u v : ℝ} (hx : (y-x)*u=a-b) (hy : (z-y)*v=b-e)
    (hu : (a+b)*u=c*h3 x y) (hv : (b+e)*v=c*h3 y z) (hxz : x<z) :
    (z-x)*bend x z u v=v-u ∧
    (a+e)*bend x z u v=c*h2 x y z+u*v
```

- `thirdEq` · line 5194 · unverified · axioms unavailable

```lean
lemma thirdEq {x y z w a b e f c u v q i j : ℝ}
    (hx : (y-x)*u=a-b) (hz : (w-z)*q=e-f)
    (hi : (z-x)*i=v-u) (hj : (w-y)*j=q-v)
    (hi' : (a+e)*i=c*h2 x y z+u*v) (hj' : (b+f)*j=c*h2 y z w+v*q) :
    (a+f)*(j-i)=(w-x)*(c*(x+y+z+w)+u*j+i*q)
```

- `slopeBound` · line 5202 · unverified · axioms unavailable

```lean
lemma slopeBound {x y a b u t c : ℝ}
    (hx : 0≤x) (hxy : x < y) (hy : y≤t^32) (ht : 1≤t)
    (ha : t^62≤a) (hb : t^62≤b) (hc : 0 < c) (hc' : c≤24)
    (hu : (a+b)*u=c*h3 x y) : 0 < u ∧ u≤96*t^34
```

- `bendBound` · line 5222 · unverified · axioms unavailable

```lean
lemma bendBound {x y z a e u v i t c : ℝ}
    (hx : 0≤x) (hxy : x < y) (hyz : y < z) (hz : z≤t^32) (ht : 1≤t)
    (ha : t^62≤a) (he : t^62≤e) (hc : 0 < c) (hc' : c≤24)
    (hu : 0 < u ∧ u≤96*t^34) (hv : 0 < v ∧ v≤96*t^34)
    (hi : (a+e)*i=c*h2 x y z+u*v) : 0 < i ∧ i≤9360*t^6
```

- `thirdInt` · line 5255 · unverified · axioms unavailable

```lean
lemma thirdInt {x y z w a b e f : ℕ} {u v q i j : ℝ}
    (hx : ((y:ℝ)-x)*u=(a:ℝ)-b) (hy : ((z:ℝ)-y)*v=(b:ℝ)-e) (hz : ((w:ℝ)-z)*q=(e:ℝ)-f)
    (hi : ((z:ℝ)-x)*i=v-u) (hj : ((w:ℝ)-y)*j=q-v) :
    ∃ k : ℤ, det x y z w*(j-i) = k
```

- `thirdImpossible` · line 5271 · unverified · axioms unavailable

```lean
lemma thirdImpossible {x y z w a f c i j u q t : ℝ}
    (hx : 0≤x) (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w≤t^32) (ht : 4≤t)
    (hc : 0 < c) (hc' : c≤24) (hgap : w-x<t) (ha : t^62≤a) (hf : t^62≤f)
    (hi : 0 < i ∧ i≤9360*t^6) (hj : 0 < j ∧ j≤9360*t^6)
    (hu : 0 < u ∧ u≤96*t^34) (hq : 0 < q ∧ q≤96*t^34)
    (he : (a+f)*(j-i)=(w-x)*(c*(x+y+z+w)+u*j+i*q))
    (hInt : ∃ k : ℤ, det x y z w*(j-i) = k) : False
```

- `fourSmall` · line 5328 · unverified · axioms unavailable

```lean
lemma fourSmall {t c A x y z w a b e f : ℕ}
    (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w≤t^32) (ht : 4≤t)
    (hc : 0 < c) (hc' : c≤24) (hgap : w<x+t)
    (ha : t^62≤a) (hb : t^62≤b) (he : t^62≤e) (hf : t^62≤f)
    (hx1 : a^2+c*x^4=A) (hy1 : b^2+c*y^4=A) (hz1 : e^2+c*z^4=A) (hw1 : f^2+c*w^4=A) : False
```

- `chunk` · line 5363 · unverified · axioms unavailable

```lean
lemma chunk {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x ≤ t^32 ∧ x/t=j ∧ t^62≤f x ∧ (f x)^2+c*x^4=A) : s.card ≤ 3
```

- `farEnd` · line 5380 · unverified · axioms unavailable

```lean
lemma farEnd {t c A : ℕ} (_ht : 4≤t) (hc : 0 < c)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, t^31≤x ∧ f x<t^62 ∧ (f x)^2+c*x^4=A) :
    s.card ≤ t^31
```

- `highCount` · line 5407 · unverified · axioms unavailable

```lean
lemma highCount {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x ≤ t^32 ∧ t^62≤f x ∧ (f x)^2+c*x^4=A) :
    s.card ≤ (t^31+1)*3
```

- `sparse` · line 5427 · unverified · axioms unavailable

```lean
lemma sparse {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (hs : ∀ x ∈ s, x ≤ t^32 ∧ ∃ y : ℕ, y^2+c*x^4=A) :
    s.card ≤ 6*t^31
```

- `atEdge` · line 5462 · unverified · axioms unavailable

```lean
lemma atEdge {r : ℕ} {z : Pt} (h : z ∈ positivePts r \ pentPts r) :
    v z ^ 2=1 ∧ u z ^ 2=24*(r:ℤ)+1 ∧ 0≤u z
```

- `edgeCard` · line 5485 · unverified · axioms unavailable

```lean
lemma edgeCard (r : ℕ) : (positivePts r \ pentPts r).card ≤ sqTag (24*r+1)
```

- `positiveBound` · line 5508 · unverified · axioms unavailable

```lean
lemma positiveBound (r : ℕ) : (positivePts r).card ≤ (pentY r).card + sqTag (24*r+1)
```

- `rawCover` · line 5517 · unverified · axioms unavailable

```lean
lemma rawCover {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    {c d : ℤ} (h : c^2+3*d^2=f) (hc : c%3=1) (hd : |c| < 3*d)
    :
    mult 3 (6*s+1) ≤ 2*((rawPassed r s c d).card+(rawPassed r s c (-d)).card)
```

- `rawPassedSub` · line 5545 · unverified · axioms unavailable

```lean
lemma rawPassedSub (r s : ℕ) (c d : ℤ) :
    (rawPassed r s c d).image (rot 3 c d) ⊆ positivePts r
```

- `rawPassedBound` · line 5551 · unverified · axioms unavailable

```lean
lemma rawPassedBound {f : ℕ} {c d : ℤ} (hf : 0<f) (h : c^2+3*d^2=f) (r s : ℕ) :
    (rawPassed r s c d).card ≤ (positivePts r).card
```

- `rawSector` · line 5558 · unverified · axioms unavailable

```lean
lemma rawSector {r p : ℕ} (hp : p.Prime) (hf : Sector p) (hd : p ∣ 6*r+1) :
    mult 3 (6*r+1) ≤ 8*((pentY r).card + sqTag (24*r+1))
```

- `singleWeight` · line 5590 · unverified · axioms unavailable

```lean
lemma singleWeight (r : ℕ) : weight r ≤
    10*(indices r).card + 2*sqTag r + 8*sqTag (24*r+1)
```

- `squareLoss` · line 5602 · unverified · axioms unavailable

```lean
lemma squareLoss {t n c b : ℕ} (ht : 4≤t) (hn : n≤t^128) (hc : 0<c) (hc' : c≤24) :
    ∑ x ∈ shifts n, sqTag (c*(n-x^4)+b) ≤ 6*t^31
```

- `totalBound` · line 5622 · unverified · axioms unavailable

```lean
lemma totalBound {t n : ℕ} (ht : 4≤t) (hn : n≤t^128) :
    total n ≤ 10*a n + 60*t^31
```

- `sufficient` · line 5631 · unverified · axioms unavailable

```lean
lemma sufficient {t n : ℕ} (ht : 4≤t) (hn : n≤t^128)
    (hl : 60*t^31+10 < total n) : 1<a n
```

- `guaranteedLe` · line 5647 · unverified · axioms unavailable

```lean
lemma guaranteedLe (r : ℕ) : guaranteed r ≤ (indices r).card
```

- `lowerLe` · line 5662 · unverified · axioms unavailable

```lean
lemma lowerLe (n : ℕ) : lower n ≤ a n
```

- `of_arithmetic` · line 5669 · unverified · axioms unavailable

```lean
lemma of_arithmetic (h : ∀ n : ℕ, 1048576 ≤ n → 2 ≤ Counts.lower n) :
    ∀ n : ℕ, 0 < n → ((0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ)))
```

- `squareGuaranteed` · line 5680 · unverified · axioms unavailable

```lean
lemma squareGuaranteed (r : ℕ) : (squareY r).card ≤ guaranteed r
```

- `startAt` · line 5698 · unverified · axioms unavailable

```lean
lemma startAt {p n x : ℕ} (hp : p.Prime) (hr : Regular p n x) :
    ∃ k v, R x k v ≡ n [MOD p]
```

- `fixedX` · line 5722 · unverified · axioms unavailable

```lean
lemma fixedX (m n x : ℕ) (hm : 0 < m) (h : Ready m n x) :
    ∃ k v, R x k v ≡ n [MOD m]
```

- `unitOfAvoid` · line 5745 · unverified · axioms unavailable

```lean
lemma unitOfAvoid {m k : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ m → ¬p ∣ k) :
    IsUnit (k:ZMod m)
```

- `readyUnit` · line 5752 · unverified · axioms unavailable

```lean
lemma readyUnit {m n x k v : ℕ} (hr : Ready m n x) (h : R x k v ≡ n [MOD m]) :
    IsUnit ((4*(v:ZMod m)+1)^2+8*(k:ZMod m)^2)
```

- `rotation` · line 5773 · unverified · axioms unavailable

```lean
lemma rotation {k v t : A} (ht : IsUnit (1+8*t^2)) : ∃ K V, RatRotate k v t K V
```

- `rotateEq` · line 5780 · unverified · axioms unavailable

```lean
lemma rotateEq {k v t K V : A} (ht : IsUnit (1+8*t^2)) (h : RatRotate k v t K V) :
    K^2+2*V^2+V = k^2+2*v^2+v
```

- `rotateDot` · line 5789 · unverified · axioms unavailable

```lean
lemma rotateDot {k v t K V : A} (h : RatRotate k v t K V) :
    (1+8*t^2)*dot k v K V = 2*((4*v+1)^2+8*k^2)
```

- `rotateDet` · line 5794 · unverified · axioms unavailable

```lean
lemma rotateDet {k v t K V : A} (ht : IsUnit (1+8*t^2)) (h : RatRotate k v t K V) :
    (4*v+1)*K-k*(4*V+1) = t*dot k v K V
```

- `rotationInj` · line 5799 · unverified · axioms unavailable

```lean
lemma rotationInj {k v t s K V : A} (hN : IsUnit ((4*v+1)^2+8*k^2))
    (ht : IsUnit (1+8*t^2)) (hs : IsUnit (1+8*s^2))
    (h : RatRotate k v t K V) (h' : RatRotate k v s K V) : 2*t=2*s
```

- `countSolutions` · line 5810 · unverified · axioms unavailable

```lean
lemma countSolutions {m n : ℕ} (hm : 0 < m) (s r : Finset ℕ)
    (hx : ∀ x ∈ s, x < m ∧ Ready m n x)
    (ht : ∀ t ∈ r, 2*t < m ∧ IsUnit (1+8*(t:ZMod m)^2)) :
    s.card*r.card ≤ (solutions m n).card
```

- `densityLower` · line 5851 · unverified · axioms unavailable

```lean
lemma densityLower {w : ℕ → ℝ} {P : Finset ℕ} (r : ℕ) (hs : Correct w (2^(2^r)) P) :
    1 ≤ (2:ℝ)^(192*r)*V w P
```

- `rootCount` · line 5885 · unverified · axioms unavailable

```lean
lemma rootCount (n : ℤ) (a c p : ℕ) (hp : Nat.Prime p) : (roots n a c p).card ≤ c
```

- `rootContains` · line 5891 · unverified · axioms unavailable

```lean
lemma rootContains {n : ℤ} {a p i c : ℕ} (hp : Nat.Prime p) (hl : 11 ≤ p) (hc : 0<c)
    (he : (8:ZMod p)*(↑(a+105*i:ℕ):ZMod p)^c = n) : (i:ZMod p) ∈ roots n a c p
```

- `manyAvoid` · line 5911 · unverified · axioms unavailable

```lean
lemma manyAvoid {D U r c : ℕ} (hd : 2≤D) (hD : D ≤ 2^(2^r))
    (hu : D^800 ≤ U) (hc : 0<c) (hc' : c≤4) (n : ℤ) (a : ℕ) :
    ∃ s : Finset ℕ, U ≤ loss r*s.card ∧
      ∀ x ∈ s, (∃ i<U, x=a+105*i) ∧
        ∀ p : ℕ, p.Prime → 11≤p → p≤D → (8:ZMod p)*(x:ZMod p)^c ≠ n
```

- `baseRegular` · line 5951 · unverified · axioms unavailable

```lean
lemma baseRegular (n : ℕ) : ∃ a < 105, ∀ i p : ℕ, p.Prime → p < 11 → Regular p n (a+105*i)
```

- `lengthBig` · line 5995 · unverified · axioms unavailable

```lean
lemma lengthBig {D : ℕ} (_hd : 0<D) : D^800 ≤ length D
```

- `modulusPos` · line 5998 · unverified · axioms unavailable

```lean
lemma modulusPos {D : ℕ} (hd : 0<D) : 0 < modulus D
```

- `covers` · line 6001 · unverified · axioms unavailable

```lean
lemma covers {D q : ℕ} (hq : 0<q) (h : q≤D) : q ∣ modulus D
```

- `boundedPrime` · line 6004 · unverified · axioms unavailable

```lean
lemma boundedPrime {p D : ℕ} (hp : p.Prime) (hl : 11≤p) (h : p ∣ modulus D) (hD : 0<D) : p≤D
```

- `solLower` · line 6014 · unverified · axioms unavailable

```lean
lemma solLower {D r : ℕ} (hd : 2≤D) (hD : D ≤ 2^(2^r)) (n : ℕ) :
    (modulus D)^2 ≤ (210*loss r)^2*(solutions (modulus D) n).card
```

- `blockLt` · line 6066 · unverified · axioms unavailable

```lean
lemma blockLt {a m i X : ℕ} (ha : a < m) (hi : i<X) : a+m*i < m*X
```

- `blockEq` · line 6071 · unverified · axioms unavailable

```lean
lemma blockEq {a b m i j : ℕ} (ha : a < m) (hb : b < m)
    (h : a+m*i=b+m*j) : a=b ∧ i=j
```

- `scaled` · line 6077 · unverified · axioms unavailable

```lean
lemma scaled {H x k : ℕ} (hx : 4*x≤H) (hk : 4*k≤H^2) :
    256*(x^4+k^2) ≤ 17*H^4
```

- `room` · line 6083 · unverified · axioms unavailable

```lean
lemma room {H n x k m L : ℕ} (hn : H^4 ≤ 8*n) (hn' : n < 2*H^4)
    (hx : 4*x ≤ H) (hk : 4*k ≤ H^2) (hl : 64*(m*L) ≤ H^2) :
    ∃ v, m*L ≤ v ∧ v < H^2 ∧ R x k v ≤ n ∧ n < R x k (v+1)
```

- `inWindow` · line 6109 · unverified · axioms unavailable

```lean
lemma inWindow {H n x k m L v w : ℕ} 
    (h1 : v<H^2) (h2 : R x k v ≤ n) (h3 : n<R x k (v+1))
    (hw : w≤v) (hw' : v+1≤w+m*L) (hc : R x k w ≡ n [MOD m]) :
    ∃ j<8*H^2*L, R x k w+j*m=n
```

- `lastWindow` · line 6133 · unverified · axioms unavailable

```lean
lemma lastWindow {M v i : ℕ} (hM : M ≤ v) (hi : i<M) :
    ∃ w ≤ v, v+1 ≤ w+M ∧ w%M=i
```

- `getHit` · line 6145 · unverified · axioms unavailable

```lean
lemma getHit {H m L n X K : ℕ} (hn : H^4 ≤ 8*n) (hn' : n < 2*H^4)
    (hx : 4*(m*X) ≤ H) (hk : 4*(m*K) ≤ H^2) (hl : 64*(m*L) ≤ H^2)
    (p : ℕ × ℕ × ℕ) (hp : p ∈ solutions m n)
    (i j l : ℕ) (hi : i<X) (hj : j<K) (hl' : l<L) :
    ∃ w, (p.1+m*i,p.2.1+m*j,w) ∈ hits H m L n ∧ w%(m*L) = p.2.2+m*l
```

- `hitsLower` · line 6167 · unverified · axioms unavailable

```lean
lemma hitsLower {H m L n X K : ℕ} (hn : H^4 ≤ 8*n) (hn' : n < 2*H^4)
    (hx : 4*(m*X) ≤ H) (hk : 4*(m*K) ≤ H^2) (hl : 64*(m*L) ≤ H^2) :
    (solutions m n).card * (X*(K*L)) ≤ (hits H m L n).card
```

- `compareHits` · line 6188 · unverified · axioms unavailable

```lean
lemma compareHits (H m L : ℕ) (E : Finset ℕ) :
    ∑ n ∈ E, (hits H m L n).card ≤ ∑ j ∈ range (8*H^2*L), visits H (j*m) E
```

- `zeroValues` · line 6203 · unverified · axioms unavailable

```lean
lemma zeroValues {H : ℕ} (E : Finset ℕ) :
    visits H 0 E ≤ H^3 + ∑ n ∈ E, Counts.lower n
```

- `visitsUpper` · line 6254 · unverified · axioms unavailable

```lean
lemma visitsUpper {u H t : ℕ} {E : Finset ℕ} (hH : rad (2*u)<H) (hu : 2^u≤H)
    (ht : ShiftOK H (2*u) t) (hs : E ⊆ range (8*H^4)) (he : ∀ n ∈ E, 2^u*Counts.lower n ≤ H) :
    2^u * visits H t E ≤ 2^34*H^5
```

- `hitWeight` · line 6278 · unverified · axioms unavailable

```lean
lemma hitWeight {m H X K L C n : ℕ}
    (hx : 4*(m*X) ≤ H) (hk : 4*(m*K) ≤ H^2) (hl : 64*(m*L) ≤ H^2)
    (hx' : H ≤ 8*(m*X)) (hk' : H^2 ≤ 8*(m*K))
    (hn : H^4≤8*n) (hn' : n<2*H^4) (h : m^2 ≤ C^2*(solutions m n).card) :
    H^3*L ≤ 64*C^2*(hits H m L n).card
```

- `exceptionalBound` · line 6291 · unverified · axioms unavailable

```lean
lemma exceptionalBound {H u m L X K C : ℕ} {E : Finset ℕ}
    (hH : rad (2*u)<H) (hu : 2^u≤H)
    (hC : ∀ n, m^2 ≤ C^2*(solutions m n).card)
    (hx : 4*(m*X) ≤ H) (hk : 4*(m*K) ≤ H^2) (hl : 64*(m*L) ≤ H^2)
    (hx' : H ≤ 8*(m*X)) (hk' : H^2 ≤ 8*(m*K))
    (hL : 0<L) (ht : ∀ j<8*H^2*L, ShiftOK H (2*u) (j*m))
    (hE : ∀ n ∈ E, H^4≤8*n ∧ n<2*H^4 ∧ 2^u*Counts.lower n ≤ H) :
    2^u*E.card ≤ 2^43*C^2*H^4
```

- `blocks` · line 6319 · unverified · axioms unavailable

```lean
lemma blocks {m H : ℕ} (hm : 0 < m) (h : 4*m≤H) :
    ∃ X, 4*(m*X) ≤ H ∧ H ≤ 8*(m*X)
```

- `windowSize` · line 6327 · unverified · axioms unavailable

```lean
lemma windowSize {H m j : ℕ} (hm : 0 < m)
    (h : 64*m*rad j*2^j ≤ H^2) (hd : ∀ q, 0<q → q≤rad j → q ∣ m) :
    ∃ L, 0<L ∧ 64*(m*L)≤H^2 ∧ ∀ i<8*H^2*L, ShiftOK H j (i*m)
```

- `chooseScale` · line 6346 · unverified · axioms unavailable

```lean
lemma chooseScale (B : ℕ) :
    ∃ u r : ℕ, rad (2*u) ≤ 2^(2^r) ∧ B*(2^43*(210*loss r)^2) ≤ 2^u
```

- `thinBand` · line 6370 · unverified · axioms unavailable

```lean
lemma thinBand (B : ℕ) : ∃ D A : ℕ, 0 < D ∧ ∀ H : ℕ, A≤H → ∀ E : Finset ℕ,
    (∀ n ∈ E, H^4≤8*n ∧ n<2*H^4 ∧ (Counts.lower n ≤ 1 ∨ D*Counts.lower n^4 ≤ n)) → B*E.card ≤ H^4
```

- `excMono` · line 6405 · unverified · axioms unavailable

```lean
lemma excMono {D N M : ℕ} (hn : N ≤ M) : exceptional D N ⊆ exceptional D M
```

- `excSmall` · line 6408 · unverified · axioms unavailable

```lean
lemma excSmall (D N : ℕ) : (exceptional D N).card ≤ N
```

- `prefixBounded` · line 6413 · unverified · axioms unavailable

```lean
lemma prefixBounded (B : ℕ) : ∃ D C : ℕ, 0<D ∧ ∀ k, B*(exceptional D (limitBox k)).card ≤ limitBox k+C
```

- `limitCover` · line 6441 · unverified · axioms unavailable

```lean
lemma limitCover {N : ℕ} (hN : 2≤N) : ∃ k, N ≤ limitBox k ∧ limitBox k ≤ 16*N
```

- `lowerGrowth` · line 6456 · unverified · axioms unavailable

```lean
lemma lowerGrowth (B : ℕ) : ∃ D N : ℕ, 0<D ∧ ∀ X : ℕ, N ≤ X →
    B*(exceptional D X).card ≤ X
```

- `growth` · line 6467 · unverified · axioms unavailable

```lean
lemma growth (B : ℕ) : ∃ D N : ℕ, 0<D ∧ ∀ X : ℕ, N ≤ X →
    B*((range X).filter (fun n => a n ≤ 1 ∨ D*a n^4 ≤ n)).card ≤ X
```

- `densityZero` · line 6477 · unverified · axioms unavailable

```lean
lemma densityZero (B : ℕ) : ∃ N, ∀ X : ℕ, N ≤ X →
    B*((range X).filter (fun n => a n ≤ 1)).card ≤ X
```

- `candidateOfSmall` · line 6496 · unverified · axioms unavailable

```lean
lemma candidateOfSmall {n : ℕ} (hn : 1048576 ≤ n) (ha : a n ≤ 1) : Candidate n
```

- `rare` · line 6500 · unverified · axioms unavailable

```lean
lemma rare (B : ℕ) : ∃ N, ∀ X : ℕ, N ≤ X →
    B*((range X).filter Candidate).card ≤ X
```

- `exactReduction` · line 6512 · unverified · axioms unavailable

```lean
lemma exactReduction : (∀ n : ℕ, 0 < n → ((0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ)))) ↔ Remaining
```

- `of_cover` · line 6537 · unverified · axioms unavailable

```lean
lemma of_cover (ht : TailCover) : ∀ n : ℕ, 0 < n → ((0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ)))
```

### [`localtest.lean`](lean/unverified/localtest.lean)

**unverified (not standalone, imports `QuarticBase.lean`) — fails, contains sorry/admit, imports an unchecked sibling.**

First error

> unknown module prefix 'QuarticBase'

- `base_sound` · line 31 · unverified · axioms unavailable

```lean
lemma base_sound {k n : ℕ} (h : (bases k).testBit n) :
    ∃ j : ℕ, j^2 = n ∨ j*(3*j-1)/2 = n
```

- `first` · line 43 · unverified · axioms unavailable

```lean
lemma first {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
    (h : (shifts a f m).1.testBit n) :
    ∃ i < m, ∃ r, f i + r = n ∧ a.1.testBit r
```

- `second` · line 56 · unverified · axioms unavailable

```lean
lemma second {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
    (h : (shifts a f m).2.testBit n) :
    (∃ i r, f i + r = n ∧ a.2.testBit r) ∨
    (∃ i j r s, i ≠ j ∧ f i + r = n ∧ f j + s = n ∧ a.1.testBit r ∧ a.1.testBit s)
```

- `realize` · line 71 · unverified · axioms unavailable

```lean
lemma realize {x k i r n : ℕ} (he : x^4 + (tri i + r) = n) (hb : (bases k).testBit r) :
    P n x (i+1)
```

- `realizeTri` · line 80 · unverified · axioms unavailable

```lean
lemma realizeTri {x k y r n : ℕ} (he : x^4+r = n)
    (hb : (shifts (bases k,0) tri y).1.testBit r) :
    ∃ i, P n x i
```

- `positive` · line 86 · unverified · axioms unavailable

```lean
lemma positive {k y x n : ℕ} (h : (cover k y x).1.testBit n) : 0 < a n
```

- `multiple` · line 91 · unverified · axioms unavailable

```lean
lemma multiple {k y x n : ℕ} (h : (cover k y x).2.testBit n) : 1 < a n
```

- `cert_sound` · line 102 · unverified · axioms unavailable

```lean
lemma cert_sound {k y x N : ℕ} (hc : cert k y x N) (n : ℕ) (hn : 0 < n) (hlt : n < N) :
    (0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ))
```

- `checked` · line 129 · unverified · axioms unavailable

```lean
lemma checked : cert 1024 1448 32 1048576
```

- `prefixRange` · line 131 · unverified · axioms unavailable

```lean
lemma prefixRange (n : ℕ) (hn : 0 < n) (hlt : n < 1048576) :
    (0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ))
```

- `splits3` · line 138 · unverified · axioms unavailable

```lean
lemma splits3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 1) :
    IsSquare (-3 : ZMod p)
```

- `local3` · line 166 · unverified · axioms unavailable

```lean
lemma local3 {m : ℕ} (hm : m % 6 = 1) (h : Clear3 m) : LocalNorm 3 m
```

- `local2` · line 176 · unverified · axioms unavailable

```lean
lemma local2 {r : ℕ} (h : Clear2 (8*r+1)) : LocalNorm 2 (8*r+1)
```

- `sectorSigns` · line 185 · unverified · axioms unavailable

```lean
lemma sectorSigns {f : ℕ} (h : Sector f) (a : ℤ) :
    ∃ u v : ℤ, u^2+3*v^2 = 4*(f:ℤ) ∧ u%6=5 ∧ v%2=1 ∧ 0 ≤ u*a ∧ 0 ≤ v
```

- `sectorPent` · line 206 · unverified · axioms unavailable

```lean
lemma sectorPent {r f m : ℕ} (he : 6*r+1 = f*m) (hf : Sector f)
    (hm : Clear3 m) (hns : ¬IsSquare (24*r+1)) : ∃ u v, PentOK r u v
```

- `goodPair` · line 252 · unverified · axioms unavailable

```lean
lemma goodPair {n x : ℕ} (h : GoodShift n x) : ∃ y, P n x y
```

- `coordBound` · line 271 · unverified · axioms unavailable

```lean
lemma coordBound {a : ℤ} {m : ℕ} (h : a^2 ≤ m) : a ∈ Icc (-(m:ℤ)) (m:ℤ)
```

- `memPts` · line 284 · unverified · axioms unavailable

```lean
lemma memPts {d m : ℕ} (hd : 0<d) {z : Pt} :
    z ∈ pts d m ↔ z.1^2+(d:ℤ)*z.2^2=m
```

- `rotNorm` · line 296 · unverified · axioms unavailable

```lean
lemma rotNorm {d p : ℕ} {u v : ℤ} (h : u^2+(d:ℤ)*v^2=p) (z : Pt) :
    (rot d u v z).1^2+(d:ℤ)*(rot d u v z).2^2 = (p:ℤ)*(z.1^2+(d:ℤ)*z.2^2)
```

- `rotRot` · line 300 · unverified · axioms unavailable

```lean
lemma rotRot {d p : ℕ} {u v : ℤ} (h : u^2+(d:ℤ)*v^2=p) (z : Pt) :
    rot d u (-v) (rot d u v z) = dil p z
```

- `dilInj` · line 304 · unverified · axioms unavailable

```lean
lemma dilInj {p : ℕ} (hp : 0<p) : Function.Injective (dil p)
```

- `rotInj` · line 310 · unverified · axioms unavailable

```lean
lemma rotInj {d p : ℕ} {u v : ℤ} (hp : 0<p) (h : u^2+(d:ℤ)*v^2=p) :
    Function.Injective (rot d u v)
```

- `unscale` · line 316 · unverified · axioms unavailable

```lean
lemma unscale {d p m : ℕ} {z : Pt} (hd : 0<d) (hp : 0<p)
    (hz : z ∈ pts d (p*m)) (h : (p:ℤ) ∣ z.1 ∧ (p:ℤ) ∣ z.2) :
    ∃ k, m=p*k ∧ z ∈ (pts d k).image (dil p)
```

- `memRot` · line 330 · unverified · axioms unavailable

```lean
lemma memRot {d p m : ℕ} {u v : ℤ} (hd : 0<d) (hp : 0<p)
    (h : u^2+(d:ℤ)*v^2=p) {z : Pt} :
    z ∈ (pts d m).image (rot d u v) ↔ z ∈ pts d (p*m) ∧
      (p:ℤ) ∣ (rot d u (-v) z).1 ∧ (p:ℤ) ∣ (rot d u (-v) z).2
```

- `splitData` · line 352 · unverified · axioms unavailable

```lean
lemma splitData {d p : ℕ} (hd : d=2 ∨ d=3) (hp : Nat.Prime p)
    (ho : p ≠ 2) (hpd : ¬p ∣ d) (hr : IsSquare (-(d:ZMod p))) :
    ∃ u v : ℤ, u^2+(d:ℤ)*v^2=p ∧ (u:ZMod p) ≠ 0
```

- `redEq` · line 369 · unverified · axioms unavailable

```lean
lemma redEq {d p m : ℕ} {z : Pt} (hd : 0<d) (hz : z ∈ pts d (p*m)) :
    (z.1:ZMod p)^2+d*(z.2:ZMod p)^2=0
```

- `preimage` · line 375 · unverified · axioms unavailable

```lean
lemma preimage {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p)
    (h : u^2+(d:ℤ)*v^2=p) (hu : (u:ZMod p) ≠ 0) (z : Pt)
    (he : (u:ZMod p)*z.1+d*v*z.2=0) : divBoth p (rot d u (-v) z)
```

- `unionRot` · line 389 · unverified · axioms unavailable

```lean
lemma unionRot {d p : ℕ} {u v : ℤ} (hd : 0<d) (hp : Nat.Prime p)
    (h : u^2+(d:ℤ)*v^2=p) (hu : (u:ZMod p) ≠ 0) (m : ℕ) :
    (pts d m).image (rot d u v) ∪ (pts d m).image (rot d u (-v)) = pts d (p*m)
```

- `rotBoth` · line 409 · unverified · axioms unavailable

```lean
lemma rotBoth {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (ho : p ≠ 2)
    (hu : (u:ZMod p) ≠ 0) (z : Pt) :
    divBoth p (rot d u (-v) z) ∧ divBoth p (rot d u (- -v) z) ↔ divBoth p z
```

- `commonEmpty` · line 431 · unverified · axioms unavailable

```lean
lemma commonEmpty {d p m : ℕ} (hd : 0<d) (hp : 0<p) (h : ¬p ∣ m) :
    (common d p m).card=0
```

- `commonCard` · line 440 · unverified · axioms unavailable

```lean
lemma commonCard {d p : ℕ} (hd : 0<d) (hp : 0<p) (m : ℕ) :
    (common d p (p*m)).card = C d m
```

- `splitRec` · line 457 · unverified · axioms unavailable

```lean
lemma splitRec {d p : ℕ} (hd : d=2 ∨ d=3) (hp : Nat.Prime p)
    (ho : p≠2) (hpd : ¬ p ∣ d) (hr : IsSquare (-(d:ZMod p))) (m : ℕ) :
    C d (p*m) + (common d p m).card = 2*C d m
```

- `inertRec` · line 474 · unverified · axioms unavailable

```lean
lemma inertRec {d p : ℕ} (hd : 0<d) (hp : Nat.Prime p)
    (hr : ¬IsSquare (-(d:ZMod p))) (m : ℕ) :
    C d (p*m) = (common d p m).card
```

- `primePart` · line 498 · unverified · axioms unavailable

```lean
lemma primePart {d p b : ℕ} (hd : d=2 ∨ d=3) (hp : Nat.Prime p)
    (ho : p≠2) (hpd : ¬ p ∣ d) (hb : ¬p ∣ b) (e : ℕ) :
    C d (p^e*b) = factor d p e * C d b
```

- `removeFactor` · line 523 · unverified · axioms unavailable

```lean
lemma removeFactor {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hdiv : p ∣ m) (d : ℕ) :
    mult d m = factor d p (m.factorization p) * mult d (m/p^m.factorization p)
```

- `countOne` · line 544 · unverified · axioms unavailable

```lean
lemma countOne {d : ℕ} (hd : d=2 ∨ d=3) : C d 1 = 2
```

- `countFormula` · line 547 · unverified · axioms unavailable

```lean
lemma countFormula {d m : ℕ} (hd : d=2 ∨ d=3) (hm : m%2=1) (hc : m.Coprime d) :
    C d m = 2 * mult d m
```

- `signedNorm` · line 578 · unverified · axioms unavailable

```lean
lemma signedNorm {r : ℕ} {z : Pt} (h : z ∈ pts 2 (8*r+1)) :
    8*r+1 = z.1.natAbs^2+2*z.2.natAbs^2
```

- `characteristic` · line 585 · unverified · axioms unavailable

```lean
lemma characteristic {r : ℕ} {z : Pt} (h : z ∈ pts 2 (8*r+1)) :
    z.1.natAbs=2*index z+1 ∧ ∃ k, z.2.natAbs=2*k ∧ index z*(index z+1)/2+k^2=r
```

- `signedPoint` · line 597 · unverified · axioms unavailable

```lean
lemma signedPoint {r y k : ℕ} (h : y*(y+1)/2+k^2=r) :
    (↑(2*y+1:ℕ),↑(2*k:ℕ)) ∈ pts 2 (8*r+1)
```

- `memBase` · line 605 · unverified · axioms unavailable

```lean
lemma memBase {r y : ℕ} : y ∈ base r ↔ ∃ k, y*(y+1)/2+k^2=r
```

- `memSquareY` · line 615 · unverified · axioms unavailable

```lean
lemma memSquareY {r y : ℕ} :
    y ∈ squareY r ↔ 0<y ∧ ∃ k, y*(y+1)/2+k^2=r
```

- `memSigns` · line 621 · unverified · axioms unavailable

```lean
lemma memSigns {z : ℤ} {n : ℕ} : z ∈ signs n ↔ z.natAbs=n
```

- `cardSigns` · line 625 · unverified · axioms unavailable

```lean
lemma cardSigns {n : ℕ} (h : 0<n) : (signs n).card=2
```

- `fiberEq` · line 630 · unverified · axioms unavailable

```lean
lemma fiberEq {r y k : ℕ} (hk : y*(y+1)/2+k^2=r) :
    fiber r y = signs (2*y+1) ×ˢ signs (2*k)
```

- `boundarySize` · line 651 · unverified · axioms unavailable

```lean
lemma boundarySize (r : ℕ) : (boundary r).card = sqTag (8*r+1)
```

- `fiberSize` · line 673 · unverified · axioms unavailable

```lean
lemma fiberSize {r y : ℕ} (hy : y ∈ base r) :
    (fiber r y).card + (if (2*y+1)^2=8*r+1 then 2 else 0) = 4
```

- `countBase` · line 685 · unverified · axioms unavailable

```lean
lemma countBase (r : ℕ) : 2*(base r).card = mult 2 (8*r+1)+sqTag (8*r+1)
```

- `squareCount` · line 696 · unverified · axioms unavailable

```lean
lemma squareCount (r : ℕ) :
    2*(squareY r).card + 2*sqTag r = mult 2 (8*r+1)+sqTag (8*r+1)
```

- `modThree` · line 711 · unverified · axioms unavailable

```lean
lemma modThree {r : ℕ} {z : Pt} (hz : z ∈ pts 3 (6*r+1)) : z.1%3≠0
```

- `orientedCount` · line 721 · unverified · axioms unavailable

```lean
lemma orientedCount (r : ℕ) : (oriented r).card = mult 3 (6*r+1)
```

- `orientedEquiv` · line 757 · unverified · axioms unavailable

```lean
lemma orientedEquiv {r : ℕ} {z : Pt} : z ∈ pentPts r ↔ PentOK r (u z) (v z)
```

- `pentSound` · line 771 · unverified · axioms unavailable

```lean
lemma pentSound {r : ℕ} {z : Pt} (hz : z ∈ pentPts r) :
    0<pIndex z ∧ ∃ k, pIndex z*(pIndex z+1)/2+k*(3*k-1)/2=r
```

- `recover` · line 778 · unverified · axioms unavailable

```lean
lemma recover {r y k : ℕ} (hy : 0<y)
    (h : y*(y+1)/2+k*(3*k-1)/2=r) : ∃ z ∈ pentPts r, pIndex z=y
```

- `memPentY` · line 800 · unverified · axioms unavailable

```lean
lemma memPentY {r y : ℕ} :
    y ∈ pentY r ↔ 0<y ∧ ∃ k, y*(y+1)/2+k*(3*k-1)/2=r
```

- `pentInjective` · line 809 · unverified · axioms unavailable

```lean
lemma pentInjective (r : ℕ) : Set.InjOn pIndex ↑(pentPts r)
```

- `pentCount` · line 827 · unverified · axioms unavailable

```lean
lemma pentCount (r : ℕ) : (pentY r).card+(missed r).card = mult 3 (6*r+1)
```

- `indexCount` · line 837 · unverified · axioms unavailable

```lean
lemma indexCount (r : ℕ) :
    2*(indices r).card + correction r = gross r
```

- `memIndices` · line 845 · unverified · axioms unavailable

```lean
lemma memIndices {x y r : ℕ} : y ∈ indices r ↔ P (x^4+r) x y
```

- `memPairs` · line 858 · unverified · axioms unavailable

```lean
lemma memPairs {n x y : ℕ} : (x,y) ∈ pairs n ↔ P n x y
```

- `countSum` · line 872 · unverified · axioms unavailable

```lean
lemma countSum (n : ℕ) : a n = ∑ x ∈ shifts n, (indices (n-x^4)).card
```

- `exactCount` · line 886 · unverified · axioms unavailable

```lean
lemma exactCount (n : ℕ) : 2*a n + (∑ x ∈ shifts n, correction (n-x^4)) =
    ∑ x ∈ shifts n, gross (n-x^4)
```

- `oneIndex` · line 891 · unverified · axioms unavailable

```lean
lemma oneIndex {n x r : ℕ} (he : n=x^4+r) : (indices r).card ≤ a n
```

- `sqLimit` · line 899 · unverified · axioms unavailable

```lean
lemma sqLimit {n x r : ℕ} (he : n=x^4+r) (hn : a n≤1) :
    mult 2 (8*r+1) + sqTag (8*r+1) ≤ 2+2*sqTag r
```

- `oneIfInert` · line 907 · unverified · axioms unavailable

```lean
lemma oneIfInert {d m p : ℕ} (h : 0 < mult d m) (hp : p ∈ m.primeFactors)
    (hi : ¬split d p) : Even (m.factorization p)
```

- `factorDv` · line 916 · unverified · axioms unavailable

```lean
lemma factorDv {m d p : ℕ} (hp : p ∈ m.primeFactors) (hs : split d p) :
    (m.factorization p+1) ∣ mult d m
```

- `atMostOneSplit` · line 922 · unverified · axioms unavailable

```lean
lemma atMostOneSplit {m d : ℕ} (h : 0 < mult d m) (hl : mult d m≤2)
    {p : ℕ} (hp : p ∈ m.primeFactors) (hs : split d p) :
    m.factorization p = 1 ∧ ∀ q ∈ m.primeFactors, split d q → q=p
```

- `allInert` · line 949 · unverified · axioms unavailable

```lean
lemma allInert {m d : ℕ} (h : 0 < mult d m)
    (hi : ∀ p ∈ m.primeFactors, ¬split d p) (hm : 0 < m) : inertSquare d m
```

- `smallMult` · line 966 · unverified · axioms unavailable

```lean
lemma smallMult {d m : ℕ} (hm : 0 < m) (h : 0 < mult d m) (hl : mult d m≤2) :
    inertSquare d m ∨ ∃ p t, Nat.Prime p ∧ split d p ∧ m=p*t ∧ inertSquare d t
```

- `multPos` · line 990 · unverified · axioms unavailable

```lean
lemma multPos {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) : 0 < mult d m
```

- `onlyShift` · line 1000 · unverified · axioms unavailable

```lean
lemma onlyShift {n x r : ℕ} (he : n=x^4+r) (hn : a n≤1) (hr : ¬IsSquare r)
    (hc : LocalNorm 2 (8*r+1)) :
    inertSquare 2 (8*r+1) ∨ ∃ p t, Nat.Prime p ∧ split 2 p ∧ 8*r+1=p*t ∧ inertSquare 2 t
```

- `primitiveSquare` · line 1007 · unverified · axioms unavailable

```lean
lemma primitiveSquare {r : ℕ} (hs : IsSquare r) :
    ∀ p ∈ (8*r+1).primeFactors, split 2 p
```

- `noInert` · line 1022 · unverified · axioms unavailable

```lean
lemma noInert {d m : ℕ} (hm : 0 < m) (h : inertSquare d m)
    (hs : ∀ p ∈ m.primeFactors, split d p) : m=1
```

- `squareMiss` · line 1031 · unverified · axioms unavailable

```lean
lemma squareMiss {r : ℕ} (hr : IsSquare r) (h : (squareY r).card=0) :
    8*r+1 = 1 ∨ Nat.Prime (8*r+1)
```

- `flipInj` · line 1051 · unverified · axioms unavailable

```lean
lemma flipInj : Function.Injective flip
```

- `flipMem` · line 1055 · unverified · axioms unavailable

```lean
lemma flipMem {s : ℕ} {z : Pt} (hz : z ∈ oriented s) : flip z ∈ oriented s
```

- `admitIf` · line 1062 · unverified · axioms unavailable

```lean
lemma admitIf {r : ℕ} (hn : ¬IsSquare (24*r+1)) {z : Pt} (hz : z ∈ oriented r)
    (hu : 0 ≤ u z) : z ∈ pentPts r
```

- `orientRot` · line 1086 · unverified · axioms unavailable

```lean
lemma orientRot {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    {c d : ℤ} (h : c^2+3*d^2=f) (hc : c%3=1) {z : Pt} (hz : z ∈ oriented s) :
    rot 3 c d z ∈ oriented r
```

- `rotNonneg` · line 1097 · unverified · axioms unavailable

```lean
lemma rotNonneg {c d : ℤ} (z : Pt) (h : 0 ≤ (-c+3*d)*z.1) :
    0 ≤ u (rot 3 c d z) ∨ 0 ≤ u (rot 3 c d (flip z))
```

- `coverFour` · line 1107 · unverified · axioms unavailable

```lean
lemma coverFour {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    {c d : ℤ} (h : c^2+3*d^2=f) (hc : c%3=1) (hd : |c| < 3*d)
    (hn : ¬IsSquare (24*r+1)) :
    mult 3 (6*s+1) ≤ 2*((passed r s c d).card+(passed r s c (-d)).card)
```

- `passedSub` · line 1135 · unverified · axioms unavailable

```lean
lemma passedSub (r s : ℕ) (c d : ℤ) :
    (passed r s c d).image (rot 3 c d) ⊆ pentPts r
```

- `passedBound` · line 1141 · unverified · axioms unavailable

```lean
lemma passedBound {f : ℕ} {c d : ℤ} (hf : 0<f) (h : c^2+3*d^2=f) (r s : ℕ) :
    (passed r s c d).card ≤ (pentY r).card
```

- `sectorCount` · line 1148 · unverified · axioms unavailable

```lean
lemma sectorCount {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    (hf : Sector f) (hn : ¬IsSquare (24*r+1)) :
    mult 3 (6*s+1) ≤ 4*(pentY r).card
```

- `sectorUnit` · line 1157 · unverified · axioms unavailable

```lean
lemma sectorUnit {p : ℕ} (hp : p.Prime) {c d : ℤ}
    (h : c^2+3*d^2=p) (hc : c%3=1) : (c:ZMod p)≠0
```

- `primeSectorCount` · line 1165 · unverified · axioms unavailable

```lean
lemma primeSectorCount {r s p : ℕ} (he : 6*r+1=p*(6*s+1))
    (hp : p.Prime) (hf : Sector p) (hnd : ¬p ∣ 6*s+1) (hn : ¬IsSquare (24*r+1)) :
    mult 3 (6*s+1) ≤ 2*(pentY r).card
```

- `pentLimit` · line 1192 · unverified · axioms unavailable

```lean
lemma pentLimit {n x r : ℕ} (he : n=x^4+r) (hn : a n≤1) : (pentY r).card ≤ 1
```

- `primeSectorSingle` · line 1195 · unverified · axioms unavailable

```lean
lemma primeSectorSingle {n x r p s : ℕ} (he : n=x^4+r) (hn : a n≤1)
    (hf : 6*r+1=p*(6*s+1)) (hp : p.Prime) (hsec : Sector p)
    (hnd : ¬p ∣ 6*s+1) (hns : ¬IsSquare (24*r+1)) (hl : LocalNorm 3 (6*s+1)) :
    inertSquare 3 (6*s+1) ∨ ∃ q t, Nat.Prime q ∧ split 3 q ∧ 6*s+1=q*t ∧ inertSquare 3 t
```

- `slopeEq` · line 1216 · unverified · axioms unavailable

```lean
lemma slopeEq {x y a b A c : ℝ} (hx : a^2+c*x^4=A) (hy : b^2+c*y^4=A)
    (hxy : x < y) :
    (y-x)*slope x y a b=a-b ∧
    (a+b)*slope x y a b = c*h3 x y
```

- `bendEq` · line 1226 · unverified · axioms unavailable

```lean
lemma bendEq {x y z a b e c u v : ℝ} (hx : (y-x)*u=a-b) (hy : (z-y)*v=b-e)
    (hu : (a+b)*u=c*h3 x y) (hv : (b+e)*v=c*h3 y z) (hxz : x<z) :
    (z-x)*bend x z u v=v-u ∧
    (a+e)*bend x z u v=c*h2 x y z+u*v
```

- `thirdEq` · line 1237 · unverified · axioms unavailable

```lean
lemma thirdEq {x y z w a b e f c u v q i j : ℝ}
    (hx : (y-x)*u=a-b) (hz : (w-z)*q=e-f)
    (hi : (z-x)*i=v-u) (hj : (w-y)*j=q-v)
    (hi' : (a+e)*i=c*h2 x y z+u*v) (hj' : (b+f)*j=c*h2 y z w+v*q) :
    (a+f)*(j-i)=(w-x)*(c*(x+y+z+w)+u*j+i*q)
```

- `slopeBound` · line 1245 · unverified · axioms unavailable

```lean
lemma slopeBound {x y a b u t c : ℝ}
    (hx : 0≤x) (hxy : x < y) (hy : y≤t^32) (ht : 1≤t)
    (ha : t^62≤a) (hb : t^62≤b) (hc : 0 < c) (hc' : c≤24)
    (hu : (a+b)*u=c*h3 x y) : 0 < u ∧ u≤96*t^34
```

- `bendBound` · line 1265 · unverified · axioms unavailable

```lean
lemma bendBound {x y z a e u v i t c : ℝ}
    (hx : 0≤x) (hxy : x < y) (hyz : y < z) (hz : z≤t^32) (ht : 1≤t)
    (ha : t^62≤a) (he : t^62≤e) (hc : 0 < c) (hc' : c≤24)
    (hu : 0 < u ∧ u≤96*t^34) (hv : 0 < v ∧ v≤96*t^34)
    (hi : (a+e)*i=c*h2 x y z+u*v) : 0 < i ∧ i≤9360*t^6
```

- `thirdInt` · line 1298 · unverified · axioms unavailable

```lean
lemma thirdInt {x y z w a b e f : ℕ} {u v q i j : ℝ}
    (hx : ((y:ℝ)-x)*u=(a:ℝ)-b) (hy : ((z:ℝ)-y)*v=(b:ℝ)-e) (hz : ((w:ℝ)-z)*q=(e:ℝ)-f)
    (hi : ((z:ℝ)-x)*i=v-u) (hj : ((w:ℝ)-y)*j=q-v) :
    ∃ k : ℤ, det x y z w*(j-i) = k
```

- `thirdImpossible` · line 1314 · unverified · axioms unavailable

```lean
lemma thirdImpossible {x y z w a f c i j u q t : ℝ}
    (hx : 0≤x) (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w≤t^32) (ht : 4≤t)
    (hc : 0 < c) (hc' : c≤24) (hgap : w-x<t) (ha : t^62≤a) (hf : t^62≤f)
    (hi : 0 < i ∧ i≤9360*t^6) (hj : 0 < j ∧ j≤9360*t^6)
    (hu : 0 < u ∧ u≤96*t^34) (hq : 0 < q ∧ q≤96*t^34)
    (he : (a+f)*(j-i)=(w-x)*(c*(x+y+z+w)+u*j+i*q))
    (hInt : ∃ k : ℤ, det x y z w*(j-i) = k) : False
```

- `fourSmall` · line 1371 · unverified · axioms unavailable

```lean
lemma fourSmall {t c A x y z w a b e f : ℕ}
    (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w≤t^32) (ht : 4≤t)
    (hc : 0 < c) (hc' : c≤24) (hgap : w<x+t)
    (ha : t^62≤a) (hb : t^62≤b) (he : t^62≤e) (hf : t^62≤f)
    (hx1 : a^2+c*x^4=A) (hy1 : b^2+c*y^4=A) (hz1 : e^2+c*z^4=A) (hw1 : f^2+c*w^4=A) : False
```

- `chunk` · line 1406 · unverified · axioms unavailable

```lean
lemma chunk {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x ≤ t^32 ∧ x/t=j ∧ t^62≤f x ∧ (f x)^2+c*x^4=A) : s.card ≤ 3
```

- `farEnd` · line 1423 · unverified · axioms unavailable

```lean
lemma farEnd {t c A : ℕ} (_ht : 4≤t) (hc : 0 < c)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, t^31≤x ∧ f x<t^62 ∧ (f x)^2+c*x^4=A) :
    s.card ≤ t^31
```

- `highCount` · line 1450 · unverified · axioms unavailable

```lean
lemma highCount {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x ≤ t^32 ∧ t^62≤f x ∧ (f x)^2+c*x^4=A) :
    s.card ≤ (t^31+1)*3
```

- `sparse` · line 1470 · unverified · axioms unavailable

```lean
lemma sparse {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (hs : ∀ x ∈ s, x ≤ t^32 ∧ ∃ y : ℕ, y^2+c*x^4=A) :
    s.card ≤ 6*t^31
```

- `atEdge` · line 1505 · unverified · axioms unavailable

```lean
lemma atEdge {r : ℕ} {z : Pt} (h : z ∈ positivePts r \ pentPts r) :
    v z ^ 2=1 ∧ u z ^ 2=24*(r:ℤ)+1 ∧ 0≤u z
```

- `edgeCard` · line 1528 · unverified · axioms unavailable

```lean
lemma edgeCard (r : ℕ) : (positivePts r \ pentPts r).card ≤ sqTag (24*r+1)
```

- `positiveBound` · line 1551 · unverified · axioms unavailable

```lean
lemma positiveBound (r : ℕ) : (positivePts r).card ≤ (pentY r).card + sqTag (24*r+1)
```

- `rawCover` · line 1560 · unverified · axioms unavailable

```lean
lemma rawCover {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    {c d : ℤ} (h : c^2+3*d^2=f) (hc : c%3=1) (hd : |c| < 3*d)
    :
    mult 3 (6*s+1) ≤ 2*((rawPassed r s c d).card+(rawPassed r s c (-d)).card)
```

- `rawPassedSub` · line 1588 · unverified · axioms unavailable

```lean
lemma rawPassedSub (r s : ℕ) (c d : ℤ) :
    (rawPassed r s c d).image (rot 3 c d) ⊆ positivePts r
```

- `rawPassedBound` · line 1594 · unverified · axioms unavailable

```lean
lemma rawPassedBound {f : ℕ} {c d : ℤ} (hf : 0<f) (h : c^2+3*d^2=f) (r s : ℕ) :
    (rawPassed r s c d).card ≤ (positivePts r).card
```

- `rawSector` · line 1601 · unverified · axioms unavailable

```lean
lemma rawSector {r p : ℕ} (hp : p.Prime) (hf : Sector p) (hd : p ∣ 6*r+1) :
    mult 3 (6*r+1) ≤ 8*((pentY r).card + sqTag (24*r+1))
```

- `singleWeight` · line 1633 · unverified · axioms unavailable

```lean
lemma singleWeight (r : ℕ) : weight r ≤
    10*(indices r).card + 2*sqTag r + 8*sqTag (24*r+1)
```

- `squareLoss` · line 1645 · unverified · axioms unavailable

```lean
lemma squareLoss {t n c b : ℕ} (ht : 4≤t) (hn : n≤t^128) (hc : 0<c) (hc' : c≤24) :
    ∑ x ∈ shifts n, sqTag (c*(n-x^4)+b) ≤ 6*t^31
```

- `totalBound` · line 1665 · unverified · axioms unavailable

```lean
lemma totalBound {t n : ℕ} (ht : 4≤t) (hn : n≤t^128) :
    total n ≤ 10*a n + 60*t^31
```

- `sufficient` · line 1674 · unverified · axioms unavailable

```lean
lemma sufficient {t n : ℕ} (ht : 4≤t) (hn : n≤t^128)
    (hl : 60*t^31+10 < total n) : 1<a n
```

- `guaranteedLe` · line 1690 · unverified · axioms unavailable

```lean
lemma guaranteedLe (r : ℕ) : guaranteed r ≤ (indices r).card
```

- `lowerLe` · line 1705 · unverified · axioms unavailable

```lean
lemma lowerLe (n : ℕ) : lower n ≤ a n
```

- `of_arithmetic` · line 1712 · unverified · axioms unavailable

```lean
lemma of_arithmetic (h : ∀ n : ℕ, 1048576 ≤ n → 2 ≤ Counts.lower n) :
    ∀ n : ℕ, 0 < n → ((0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ)))
```

- `squareGuaranteed` · line 1723 · unverified · axioms unavailable

```lean
lemma squareGuaranteed (r : ℕ) : (squareY r).card ≤ guaranteed r
```

- `startAt` · line 1741 · unverified · axioms unavailable

```lean
lemma startAt {p n x : ℕ} (hp : p.Prime) (hr : Regular p n x) :
    ∃ k v, R x k v ≡ n [MOD p]
```

- `fixedX` · line 1765 · unverified · axioms unavailable

```lean
lemma fixedX (m n x : ℕ) (hm : 0 < m) (h : Ready m n x) :
    ∃ k v, R x k v ≡ n [MOD m]
```

- `unitOfAvoid` · line 1788 · unverified · axioms unavailable

```lean
lemma unitOfAvoid {m k : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ m → ¬p ∣ k) :
    IsUnit (k:ZMod m)
```

- `readyUnit` · line 1795 · unverified · axioms unavailable

```lean
lemma readyUnit {m n x k v : ℕ} (hr : Ready m n x) (h : R x k v ≡ n [MOD m]) :
    IsUnit ((4*(v:ZMod m)+1)^2+8*(k:ZMod m)^2)
```

- `rotation` · line 1816 · unverified · axioms unavailable

```lean
lemma rotation {k v t : A} (ht : IsUnit (1+8*t^2)) : ∃ K V, RatRotate k v t K V
```

- `rotateEq` · line 1823 · unverified · axioms unavailable

```lean
lemma rotateEq {k v t K V : A} (ht : IsUnit (1+8*t^2)) (h : RatRotate k v t K V) :
    K^2+2*V^2+V = k^2+2*v^2+v
```

- `rotateDot` · line 1832 · unverified · axioms unavailable

```lean
lemma rotateDot {k v t K V : A} (h : RatRotate k v t K V) :
    (1+8*t^2)*dot k v K V = 2*((4*v+1)^2+8*k^2)
```

- `rotateDet` · line 1837 · unverified · axioms unavailable

```lean
lemma rotateDet {k v t K V : A} (ht : IsUnit (1+8*t^2)) (h : RatRotate k v t K V) :
    (4*v+1)*K-k*(4*V+1) = t*dot k v K V
```

- `rotationInj` · line 1842 · unverified · axioms unavailable

```lean
lemma rotationInj {k v t s K V : A} (hN : IsUnit ((4*v+1)^2+8*k^2))
    (ht : IsUnit (1+8*t^2)) (hs : IsUnit (1+8*s^2))
    (h : RatRotate k v t K V) (h' : RatRotate k v s K V) : 2*t=2*s
```

- `countSolutions` · line 1853 · unverified · axioms unavailable

```lean
lemma countSolutions {m n : ℕ} (hm : 0 < m) (s r : Finset ℕ)
    (hx : ∀ x ∈ s, x < m ∧ Ready m n x)
    (ht : ∀ t ∈ r, 2*t < m ∧ IsUnit (1+8*(t:ZMod m)^2)) :
    s.card*r.card ≤ (solutions m n).card
```

- `densityLower` · line 1894 · unverified · axioms unavailable

```lean
lemma densityLower {w : ℕ → ℝ} {P : Finset ℕ} (r : ℕ) (hs : Correct w (2^(2^r)) P) :
    1 ≤ (2:ℝ)^(192*r)*V w P
```

- `rootCount` · line 1928 · unverified · axioms unavailable

```lean
lemma rootCount (n : ℤ) (a c p : ℕ) (hp : Nat.Prime p) : (roots n a c p).card ≤ c
```

- `rootContains` · line 1934 · unverified · axioms unavailable

```lean
lemma rootContains {n : ℤ} {a p i c : ℕ} (hp : Nat.Prime p) (hl : 11 ≤ p) (hc : 0<c)
    (he : (8:ZMod p)*(↑(a+105*i:ℕ):ZMod p)^c = n) : (i:ZMod p) ∈ roots n a c p
```

- `manyAvoid` · line 1954 · unverified · axioms unavailable

```lean
lemma manyAvoid {D U r c : ℕ} (hd : 2≤D) (hD : D ≤ 2^(2^r))
    (hu : D^800 ≤ U) (hc : 0<c) (hc' : c≤4) (n : ℤ) (a : ℕ) :
    ∃ s : Finset ℕ, U ≤ loss r*s.card ∧
      ∀ x ∈ s, (∃ i<U, x=a+105*i) ∧
        ∀ p : ℕ, p.Prime → 11≤p → p≤D → (8:ZMod p)*(x:ZMod p)^c ≠ n
```

- `baseRegular` · line 1994 · unverified · axioms unavailable

```lean
lemma baseRegular (n : ℕ) : ∃ a < 105, ∀ i p : ℕ, p.Prime → p < 11 → Regular p n (a+105*i)
```

- `lengthBig` · line 2038 · unverified · axioms unavailable

```lean
lemma lengthBig {D : ℕ} (_hd : 0<D) : D^800 ≤ length D
```

- `modulusPos` · line 2041 · unverified · axioms unavailable

```lean
lemma modulusPos {D : ℕ} (hd : 0<D) : 0 < modulus D
```

- `covers` · line 2044 · unverified · axioms unavailable

```lean
lemma covers {D q : ℕ} (hq : 0<q) (h : q≤D) : q ∣ modulus D
```

- `boundedPrime` · line 2047 · unverified · axioms unavailable

```lean
lemma boundedPrime {p D : ℕ} (hp : p.Prime) (hl : 11≤p) (h : p ∣ modulus D) (hD : 0<D) : p≤D
```

- `solLower` · line 2057 · unverified · axioms unavailable

```lean
lemma solLower {D r : ℕ} (hd : 2≤D) (hD : D ≤ 2^(2^r)) (n : ℕ) :
    (modulus D)^2 ≤ (210*loss r)^2*(solutions (modulus D) n).card
```

- `blockLt` · line 2109 · unverified · axioms unavailable

```lean
lemma blockLt {a m i X : ℕ} (ha : a < m) (hi : i<X) : a+m*i < m*X
```

- `blockEq` · line 2114 · unverified · axioms unavailable

```lean
lemma blockEq {a b m i j : ℕ} (ha : a < m) (hb : b < m)
    (h : a+m*i=b+m*j) : a=b ∧ i=j
```

- `scaled` · line 2120 · unverified · axioms unavailable

```lean
lemma scaled {H x k : ℕ} (hx : 4*x≤H) (hk : 4*k≤H^2) :
    256*(x^4+k^2) ≤ 17*H^4
```

- `room` · line 2126 · unverified · axioms unavailable

```lean
lemma room {H n x k m L : ℕ} (hn : H^4 ≤ 8*n) (hn' : n < 2*H^4)
    (hx : 4*x ≤ H) (hk : 4*k ≤ H^2) (hl : 64*(m*L) ≤ H^2) :
    ∃ v, m*L ≤ v ∧ v < H^2 ∧ R x k v ≤ n ∧ n < R x k (v+1)
```

- `inWindow` · line 2152 · unverified · axioms unavailable

```lean
lemma inWindow {H n x k m L v w : ℕ} 
    (h1 : v<H^2) (h2 : R x k v ≤ n) (h3 : n<R x k (v+1))
    (hw : w≤v) (hw' : v+1≤w+m*L) (hc : R x k w ≡ n [MOD m]) :
    ∃ j<8*H^2*L, R x k w+j*m=n
```

- `lastWindow` · line 2176 · unverified · axioms unavailable

```lean
lemma lastWindow {M v i : ℕ} (hM : M ≤ v) (hi : i<M) :
    ∃ w ≤ v, v+1 ≤ w+M ∧ w%M=i
```

- `getHit` · line 2188 · unverified · axioms unavailable

```lean
lemma getHit {H m L n X K : ℕ} (hn : H^4 ≤ 8*n) (hn' : n < 2*H^4)
    (hx : 4*(m*X) ≤ H) (hk : 4*(m*K) ≤ H^2) (hl : 64*(m*L) ≤ H^2)
    (p : ℕ × ℕ × ℕ) (hp : p ∈ solutions m n)
    (i j l : ℕ) (hi : i<X) (hj : j<K) (hl' : l<L) :
    ∃ w, (p.1+m*i,p.2.1+m*j,w) ∈ hits H m L n ∧ w%(m*L) = p.2.2+m*l
```

- `hitsLower` · line 2210 · unverified · axioms unavailable

```lean
lemma hitsLower {H m L n X K : ℕ} (hn : H^4 ≤ 8*n) (hn' : n < 2*H^4)
    (hx : 4*(m*X) ≤ H) (hk : 4*(m*K) ≤ H^2) (hl : 64*(m*L) ≤ H^2) :
    (solutions m n).card * (X*(K*L)) ≤ (hits H m L n).card
```

- `compareHits` · line 2231 · unverified · axioms unavailable

```lean
lemma compareHits (H m L : ℕ) (E : Finset ℕ) :
    ∑ n ∈ E, (hits H m L n).card ≤ ∑ j ∈ range (8*H^2*L), visits H (j*m) E
```

- `zeroValues` · line 2246 · unverified · axioms unavailable

```lean
lemma zeroValues {H : ℕ} (E : Finset ℕ) :
    visits H 0 E ≤ H^3 + ∑ n ∈ E, Counts.lower n
```

- `visitsUpper` · line 2297 · unverified · axioms unavailable

```lean
lemma visitsUpper {u H t : ℕ} {E : Finset ℕ} (hH : rad (2*u)<H) (hu : 2^u≤H)
    (ht : ShiftOK H (2*u) t) (hs : E ⊆ range (8*H^4)) (he : ∀ n ∈ E, 2^u*Counts.lower n ≤ H) :
    2^u * visits H t E ≤ 2^34*H^5
```

- `hitWeight` · line 2321 · unverified · axioms unavailable

```lean
lemma hitWeight {m H X K L C n : ℕ}
    (hx : 4*(m*X) ≤ H) (hk : 4*(m*K) ≤ H^2) (hl : 64*(m*L) ≤ H^2)
    (hx' : H ≤ 8*(m*X)) (hk' : H^2 ≤ 8*(m*K))
    (hn : H^4≤8*n) (hn' : n<2*H^4) (h : m^2 ≤ C^2*(solutions m n).card) :
    H^3*L ≤ 64*C^2*(hits H m L n).card
```

- `exceptionalBound` · line 2334 · unverified · axioms unavailable

```lean
lemma exceptionalBound {H u m L X K C : ℕ} {E : Finset ℕ}
    (hH : rad (2*u)<H) (hu : 2^u≤H)
    (hC : ∀ n, m^2 ≤ C^2*(solutions m n).card)
    (hx : 4*(m*X) ≤ H) (hk : 4*(m*K) ≤ H^2) (hl : 64*(m*L) ≤ H^2)
    (hx' : H ≤ 8*(m*X)) (hk' : H^2 ≤ 8*(m*K))
    (hL : 0<L) (ht : ∀ j<8*H^2*L, ShiftOK H (2*u) (j*m))
    (hE : ∀ n ∈ E, H^4≤8*n ∧ n<2*H^4 ∧ 2^u*Counts.lower n ≤ H) :
    2^u*E.card ≤ 2^43*C^2*H^4
```

- `blocks` · line 2362 · unverified · axioms unavailable

```lean
lemma blocks {m H : ℕ} (hm : 0 < m) (h : 4*m≤H) :
    ∃ X, 4*(m*X) ≤ H ∧ H ≤ 8*(m*X)
```

- `windowSize` · line 2370 · unverified · axioms unavailable

```lean
lemma windowSize {H m j : ℕ} (hm : 0 < m)
    (h : 64*m*rad j*2^j ≤ H^2) (hd : ∀ q, 0<q → q≤rad j → q ∣ m) :
    ∃ L, 0<L ∧ 64*(m*L)≤H^2 ∧ ∀ i<8*H^2*L, ShiftOK H j (i*m)
```

- `chooseScale` · line 2389 · unverified · axioms unavailable

```lean
lemma chooseScale (B : ℕ) :
    ∃ u r : ℕ, rad (2*u) ≤ 2^(2^r) ∧ B*(2^43*(210*loss r)^2) ≤ 2^u
```

- `thinBand` · line 2413 · unverified · axioms unavailable

```lean
lemma thinBand (B : ℕ) : ∃ D A : ℕ, 0 < D ∧ ∀ H : ℕ, A≤H → ∀ E : Finset ℕ,
    (∀ n ∈ E, H^4≤8*n ∧ n<2*H^4 ∧ (Counts.lower n ≤ 1 ∨ D*Counts.lower n^4 ≤ n)) → B*E.card ≤ H^4
```

- `excMono` · line 2448 · unverified · axioms unavailable

```lean
lemma excMono {D N M : ℕ} (hn : N ≤ M) : exceptional D N ⊆ exceptional D M
```

- `excSmall` · line 2451 · unverified · axioms unavailable

```lean
lemma excSmall (D N : ℕ) : (exceptional D N).card ≤ N
```

- `prefixBounded` · line 2456 · unverified · axioms unavailable

```lean
lemma prefixBounded (B : ℕ) : ∃ D C : ℕ, 0<D ∧ ∀ k, B*(exceptional D (limitBox k)).card ≤ limitBox k+C
```

- `limitCover` · line 2484 · unverified · axioms unavailable

```lean
lemma limitCover {N : ℕ} (hN : 2≤N) : ∃ k, N ≤ limitBox k ∧ limitBox k ≤ 16*N
```

- `lowerGrowth` · line 2499 · unverified · axioms unavailable

```lean
lemma lowerGrowth (B : ℕ) : ∃ D N : ℕ, 0<D ∧ ∀ X : ℕ, N ≤ X →
    B*(exceptional D X).card ≤ X
```

- `growth` · line 2510 · unverified · axioms unavailable

```lean
lemma growth (B : ℕ) : ∃ D N : ℕ, 0<D ∧ ∀ X : ℕ, N ≤ X →
    B*((range X).filter (fun n => a n ≤ 1 ∨ D*a n^4 ≤ n)).card ≤ X
```

- `densityZero` · line 2520 · unverified · axioms unavailable

```lean
lemma densityZero (B : ℕ) : ∃ N, ∀ X : ℕ, N ≤ X →
    B*((range X).filter (fun n => a n ≤ 1)).card ≤ X
```

### [`mod.lean`](lean/unverified/mod.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `triIdentity` · line 16 · unverified · axioms unavailable

```lean
lemma triIdentity (y : ℕ) : (2*(y:ℤ)+1)^2 = 8*((y*(y+1)/2:ℕ):ℤ)+1
```

- `finitePairs` · line 21 · unverified · axioms unavailable

```lean
lemma finitePairs (n : ℕ) : Set.Finite {t : ℕ × ℕ | P n t.1 t.2}
```

- `Rcongr` · line 34 · unverified · axioms unavailable

```lean
lemma Rcongr {m x k v a b c : ℕ} (hx : x ≡ a [MOD m])
    (hk : k ≡ b [MOD m]) (hv : v ≡ c [MOD m]) :
    R x k v ≡ R a b c [MOD m]
```

- `primeStart` · line 42 · unverified · axioms unavailable

```lean
lemma primeStart (p n : ℕ) (hp : p.Prime) :
    ∃ x k v, Regular p n x ∧ R x k v ≡ n [MOD p]
```

- `correction` · line 77 · unverified · axioms unavailable

```lean
lemma correction {p n x k v : ℕ} (hp : p.Prime) (hr : Regular p n x)
    (h : R x k v ≡ n [MOD p]) (a : ℤ) :
    ∃ i j : ℕ, (p:ℤ) ∣ a-2*k*i-(4*(v:ℤ)+1)*j
```

- `liftOne` · line 101 · unverified · axioms unavailable

```lean
lemma liftOne {p n x k v m : ℕ} (hp : p.Prime) (hr : Regular p n x)
    (hd : p ∣ m) (h : R x k v ≡ n [MOD m]) :
    ∃ u w, R x u w ≡ n [MOD m*p]
```

- `primePower` · line 113 · unverified · axioms unavailable

```lean
lemma primePower (p n e : ℕ) (hp : p.Prime) : ∃ x k v, R x k v ≡ n [MOD p^e]
```

- `allModuli` · line 126 · unverified · axioms unavailable

```lean
lemma allModuli (m n : ℕ) (hm : 0 < m) : ∃ x k v, R x k v ≡ n [MOD m]
```

- `rotateDouble` · line 141 · unverified · axioms unavailable

```lean
lemma rotateDouble (m x k v : ℕ) (h : 2*v+1 < 4*m*k) : 1 < a (rotated m x k v)
```

- `rotateMod` · line 163 · unverified · axioms unavailable

```lean
lemma rotateMod (m x k v : ℕ) : rotated m x k v ≡ R x k v [MOD m]
```

- `rotatedBound` · line 167 · unverified · axioms unavailable

```lean
lemma rotatedBound {m x k v : ℕ} (hx : x < m) (hk : k < 2*m) (hv : v < m) :
    rotated m x k v < 65*m^4
```

- `residueDouble` · line 179 · unverified · axioms unavailable

```lean
lemma residueDouble (m n : ℕ) (hm : 0 < m) :
    ∃ N < 65*m^4, N ≡ n [MOD m] ∧ 1 < a N
```

- `frequentDouble` · line 192 · unverified · axioms unavailable

```lean
lemma frequentDouble (m n L : ℕ) (hm : 0 < m) :
    ∃ N > L, N ≡ n [MOD m] ∧ 1 < a N
```

### [`normtest.lean`](lean/unverified/normtest.lean)

**unverified (not standalone, imports `QuarticBase.lean`) — fails, contains sorry/admit, imports an unchecked sibling.**

First error

> unknown module prefix 'QuarticBase'

- `splits3` · line 5 · unverified · axioms unavailable

```lean
lemma splits3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 1) :
    IsSquare (-3 : ZMod p)
```

- `local3` · line 33 · unverified · axioms unavailable

```lean
lemma local3 {m : ℕ} (hm : m % 6 = 1) (h : Clear3 m) : LocalNorm 3 m
```

- `local2` · line 43 · unverified · axioms unavailable

```lean
lemma local2 {r : ℕ} (h : Clear2 (8*r+1)) : LocalNorm 2 (8*r+1)
```

- `sectorSigns` · line 52 · unverified · axioms unavailable

```lean
lemma sectorSigns {f : ℕ} (h : Sector f) (a : ℤ) :
    ∃ u v : ℤ, u^2+3*v^2 = 4*(f:ℤ) ∧ u%6=5 ∧ v%2=1 ∧ 0 ≤ u*a ∧ 0 ≤ v
```

- `sectorPent` · line 73 · unverified · axioms unavailable

```lean
lemma sectorPent {r f m : ℕ} (he : 6*r+1 = f*m) (hf : Sector f)
    (hm : Clear3 m) (hns : ¬IsSquare (24*r+1)) : ∃ u v, PentOK r u v
```

- `goodPair` · line 119 · unverified · axioms unavailable

```lean
lemma goodPair {n x : ℕ} (h : GoodShift n x) : ∃ y, P n x y
```

- `coordBound` · line 138 · unverified · axioms unavailable

```lean
lemma coordBound {a : ℤ} {m : ℕ} (h : a^2 ≤ m) : a ∈ Icc (-(m:ℤ)) (m:ℤ)
```

- `memPts` · line 151 · unverified · axioms unavailable

```lean
lemma memPts {d m : ℕ} (hd : 0<d) {z : Pt} :
    z ∈ pts d m ↔ z.1^2+(d:ℤ)*z.2^2=m
```

- `rotNorm` · line 163 · unverified · axioms unavailable

```lean
lemma rotNorm {d p : ℕ} {u v : ℤ} (h : u^2+(d:ℤ)*v^2=p) (z : Pt) :
    (rot d u v z).1^2+(d:ℤ)*(rot d u v z).2^2 = (p:ℤ)*(z.1^2+(d:ℤ)*z.2^2)
```

- `rotRot` · line 167 · unverified · axioms unavailable

```lean
lemma rotRot {d p : ℕ} {u v : ℤ} (h : u^2+(d:ℤ)*v^2=p) (z : Pt) :
    rot d u (-v) (rot d u v z) = dil p z
```

- `dilInj` · line 171 · unverified · axioms unavailable

```lean
lemma dilInj {p : ℕ} (hp : 0<p) : Function.Injective (dil p)
```

- `rotInj` · line 177 · unverified · axioms unavailable

```lean
lemma rotInj {d p : ℕ} {u v : ℤ} (hp : 0<p) (h : u^2+(d:ℤ)*v^2=p) :
    Function.Injective (rot d u v)
```

- `unscale` · line 183 · unverified · axioms unavailable

```lean
lemma unscale {d p m : ℕ} {z : Pt} (hd : 0<d) (hp : 0<p)
    (hz : z ∈ pts d (p*m)) (h : (p:ℤ) ∣ z.1 ∧ (p:ℤ) ∣ z.2) :
    ∃ k, m=p*k ∧ z ∈ (pts d k).image (dil p)
```

- `memRot` · line 197 · unverified · axioms unavailable

```lean
lemma memRot {d p m : ℕ} {u v : ℤ} (hd : 0<d) (hp : 0<p)
    (h : u^2+(d:ℤ)*v^2=p) {z : Pt} :
    z ∈ (pts d m).image (rot d u v) ↔ z ∈ pts d (p*m) ∧
      (p:ℤ) ∣ (rot d u (-v) z).1 ∧ (p:ℤ) ∣ (rot d u (-v) z).2
```

- `splitData` · line 219 · unverified · axioms unavailable

```lean
lemma splitData {d p : ℕ} (hd : d=2 ∨ d=3) (hp : Nat.Prime p)
    (ho : p ≠ 2) (hpd : ¬p ∣ d) (hr : IsSquare (-(d:ZMod p))) :
    ∃ u v : ℤ, u^2+(d:ℤ)*v^2=p ∧ (u:ZMod p) ≠ 0
```

- `redEq` · line 236 · unverified · axioms unavailable

```lean
lemma redEq {d p m : ℕ} {z : Pt} (hd : 0<d) (hz : z ∈ pts d (p*m)) :
    (z.1:ZMod p)^2+d*(z.2:ZMod p)^2=0
```

- `preimage` · line 242 · unverified · axioms unavailable

```lean
lemma preimage {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p)
    (h : u^2+(d:ℤ)*v^2=p) (hu : (u:ZMod p) ≠ 0) (z : Pt)
    (he : (u:ZMod p)*z.1+d*v*z.2=0) : divBoth p (rot d u (-v) z)
```

- `unionRot` · line 256 · unverified · axioms unavailable

```lean
lemma unionRot {d p : ℕ} {u v : ℤ} (hd : 0<d) (hp : Nat.Prime p)
    (h : u^2+(d:ℤ)*v^2=p) (hu : (u:ZMod p) ≠ 0) (m : ℕ) :
    (pts d m).image (rot d u v) ∪ (pts d m).image (rot d u (-v)) = pts d (p*m)
```

- `rotBoth` · line 276 · unverified · axioms unavailable

```lean
lemma rotBoth {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (ho : p ≠ 2)
    (hu : (u:ZMod p) ≠ 0) (z : Pt) :
    divBoth p (rot d u (-v) z) ∧ divBoth p (rot d u (- -v) z) ↔ divBoth p z
```

- `commonEmpty` · line 298 · unverified · axioms unavailable

```lean
lemma commonEmpty {d p m : ℕ} (hd : 0<d) (hp : 0<p) (h : ¬p ∣ m) :
    (common d p m).card=0
```

- `commonCard` · line 307 · unverified · axioms unavailable

```lean
lemma commonCard {d p : ℕ} (hd : 0<d) (hp : 0<p) (m : ℕ) :
    (common d p (p*m)).card = C d m
```

- `splitRec` · line 324 · unverified · axioms unavailable

```lean
lemma splitRec {d p : ℕ} (hd : d=2 ∨ d=3) (hp : Nat.Prime p)
    (ho : p≠2) (hpd : ¬ p ∣ d) (hr : IsSquare (-(d:ZMod p))) (m : ℕ) :
    C d (p*m) + (common d p m).card = 2*C d m
```

- `inertRec` · line 341 · unverified · axioms unavailable

```lean
lemma inertRec {d p : ℕ} (hd : 0<d) (hp : Nat.Prime p)
    (hr : ¬IsSquare (-(d:ZMod p))) (m : ℕ) :
    C d (p*m) = (common d p m).card
```

- `primePart` · line 365 · unverified · axioms unavailable

```lean
lemma primePart {d p b : ℕ} (hd : d=2 ∨ d=3) (hp : Nat.Prime p)
    (ho : p≠2) (hpd : ¬ p ∣ d) (hb : ¬p ∣ b) (e : ℕ) :
    C d (p^e*b) = factor d p e * C d b
```

- `removeFactor` · line 390 · unverified · axioms unavailable

```lean
lemma removeFactor {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hdiv : p ∣ m) (d : ℕ) :
    mult d m = factor d p (m.factorization p) * mult d (m/p^m.factorization p)
```

- `countOne` · line 411 · unverified · axioms unavailable

```lean
lemma countOne {d : ℕ} (hd : d=2 ∨ d=3) : C d 1 = 2
```

- `countFormula` · line 414 · unverified · axioms unavailable

```lean
lemma countFormula {d m : ℕ} (hd : d=2 ∨ d=3) (hm : m%2=1) (hc : m.Coprime d) :
    C d m = 2 * mult d m
```

- `signedNorm` · line 445 · unverified · axioms unavailable

```lean
lemma signedNorm {r : ℕ} {z : Pt} (h : z ∈ pts 2 (8*r+1)) :
    8*r+1 = z.1.natAbs^2+2*z.2.natAbs^2
```

- `characteristic` · line 452 · unverified · axioms unavailable

```lean
lemma characteristic {r : ℕ} {z : Pt} (h : z ∈ pts 2 (8*r+1)) :
    z.1.natAbs=2*index z+1 ∧ ∃ k, z.2.natAbs=2*k ∧ index z*(index z+1)/2+k^2=r
```

- `signedPoint` · line 464 · unverified · axioms unavailable

```lean
lemma signedPoint {r y k : ℕ} (h : y*(y+1)/2+k^2=r) :
    (↑(2*y+1:ℕ),↑(2*k:ℕ)) ∈ pts 2 (8*r+1)
```

- `memBase` · line 472 · unverified · axioms unavailable

```lean
lemma memBase {r y : ℕ} : y ∈ base r ↔ ∃ k, y*(y+1)/2+k^2=r
```

- `memSquareY` · line 482 · unverified · axioms unavailable

```lean
lemma memSquareY {r y : ℕ} :
    y ∈ squareY r ↔ 0<y ∧ ∃ k, y*(y+1)/2+k^2=r
```

- `memSigns` · line 488 · unverified · axioms unavailable

```lean
lemma memSigns {z : ℤ} {n : ℕ} : z ∈ signs n ↔ z.natAbs=n
```

- `cardSigns` · line 492 · unverified · axioms unavailable

```lean
lemma cardSigns {n : ℕ} (h : 0<n) : (signs n).card=2
```

- `fiberEq` · line 497 · unverified · axioms unavailable

```lean
lemma fiberEq {r y k : ℕ} (hk : y*(y+1)/2+k^2=r) :
    fiber r y = signs (2*y+1) ×ˢ signs (2*k)
```

- `boundarySize` · line 518 · unverified · axioms unavailable

```lean
lemma boundarySize (r : ℕ) : (boundary r).card = sqTag (8*r+1)
```

- `fiberSize` · line 540 · unverified · axioms unavailable

```lean
lemma fiberSize {r y : ℕ} (hy : y ∈ base r) :
    (fiber r y).card + (if (2*y+1)^2=8*r+1 then 2 else 0) = 4
```

- `countBase` · line 552 · unverified · axioms unavailable

```lean
lemma countBase (r : ℕ) : 2*(base r).card = mult 2 (8*r+1)+sqTag (8*r+1)
```

- `squareCount` · line 563 · unverified · axioms unavailable

```lean
lemma squareCount (r : ℕ) :
    2*(squareY r).card + 2*sqTag r = mult 2 (8*r+1)+sqTag (8*r+1)
```

- `modThree` · line 578 · unverified · axioms unavailable

```lean
lemma modThree {r : ℕ} {z : Pt} (hz : z ∈ pts 3 (6*r+1)) : z.1%3≠0
```

- `orientedCount` · line 588 · unverified · axioms unavailable

```lean
lemma orientedCount (r : ℕ) : (oriented r).card = mult 3 (6*r+1)
```

- `orientedEquiv` · line 624 · unverified · axioms unavailable

```lean
lemma orientedEquiv {r : ℕ} {z : Pt} : z ∈ pentPts r ↔ PentOK r (u z) (v z)
```

- `pentSound` · line 638 · unverified · axioms unavailable

```lean
lemma pentSound {r : ℕ} {z : Pt} (hz : z ∈ pentPts r) :
    0<pIndex z ∧ ∃ k, pIndex z*(pIndex z+1)/2+k*(3*k-1)/2=r
```

- `recover` · line 645 · unverified · axioms unavailable

```lean
lemma recover {r y k : ℕ} (hy : 0<y)
    (h : y*(y+1)/2+k*(3*k-1)/2=r) : ∃ z ∈ pentPts r, pIndex z=y
```

- `memPentY` · line 667 · unverified · axioms unavailable

```lean
lemma memPentY {r y : ℕ} :
    y ∈ pentY r ↔ 0<y ∧ ∃ k, y*(y+1)/2+k*(3*k-1)/2=r
```

- `pentInjective` · line 676 · unverified · axioms unavailable

```lean
lemma pentInjective (r : ℕ) : Set.InjOn pIndex ↑(pentPts r)
```

- `pentCount` · line 694 · unverified · axioms unavailable

```lean
lemma pentCount (r : ℕ) : (pentY r).card+(missed r).card = mult 3 (6*r+1)
```

- `indexCount` · line 704 · unverified · axioms unavailable

```lean
lemma indexCount (r : ℕ) :
    2*(indices r).card + correction r = gross r
```

- `memIndices` · line 712 · unverified · axioms unavailable

```lean
lemma memIndices {x y r : ℕ} : y ∈ indices r ↔ P (x^4+r) x y
```

- `memPairs` · line 725 · unverified · axioms unavailable

```lean
lemma memPairs {n x y : ℕ} : (x,y) ∈ pairs n ↔ P n x y
```

- `countSum` · line 739 · unverified · axioms unavailable

```lean
lemma countSum (n : ℕ) : a n = ∑ x ∈ shifts n, (indices (n-x^4)).card
```

- `exactCount` · line 753 · unverified · axioms unavailable

```lean
lemma exactCount (n : ℕ) : 2*a n + (∑ x ∈ shifts n, correction (n-x^4)) =
    ∑ x ∈ shifts n, gross (n-x^4)
```

- `oneIndex` · line 758 · unverified · axioms unavailable

```lean
lemma oneIndex {n x r : ℕ} (he : n=x^4+r) : (indices r).card ≤ a n
```

- `sqLimit` · line 766 · unverified · axioms unavailable

```lean
lemma sqLimit {n x r : ℕ} (he : n=x^4+r) (hn : a n≤1) :
    mult 2 (8*r+1) + sqTag (8*r+1) ≤ 2+2*sqTag r
```

- `oneIfInert` · line 774 · unverified · axioms unavailable

```lean
lemma oneIfInert {d m p : ℕ} (h : 0 < mult d m) (hp : p ∈ m.primeFactors)
    (hi : ¬split d p) : Even (m.factorization p)
```

- `factorDv` · line 783 · unverified · axioms unavailable

```lean
lemma factorDv {m d p : ℕ} (hp : p ∈ m.primeFactors) (hs : split d p) :
    (m.factorization p+1) ∣ mult d m
```

- `atMostOneSplit` · line 789 · unverified · axioms unavailable

```lean
lemma atMostOneSplit {m d : ℕ} (h : 0 < mult d m) (hl : mult d m≤2)
    {p : ℕ} (hp : p ∈ m.primeFactors) (hs : split d p) :
    m.factorization p = 1 ∧ ∀ q ∈ m.primeFactors, split d q → q=p
```

- `allInert` · line 816 · unverified · axioms unavailable

```lean
lemma allInert {m d : ℕ} (h : 0 < mult d m)
    (hi : ∀ p ∈ m.primeFactors, ¬split d p) (hm : 0 < m) : inertSquare d m
```

- `smallMult` · line 833 · unverified · axioms unavailable

```lean
lemma smallMult {d m : ℕ} (hm : 0 < m) (h : 0 < mult d m) (hl : mult d m≤2) :
    inertSquare d m ∨ ∃ p t, Nat.Prime p ∧ split d p ∧ m=p*t ∧ inertSquare d t
```

- `multPos` · line 857 · unverified · axioms unavailable

```lean
lemma multPos {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) : 0 < mult d m
```

- `onlyShift` · line 867 · unverified · axioms unavailable

```lean
lemma onlyShift {n x r : ℕ} (he : n=x^4+r) (hn : a n≤1) (hr : ¬IsSquare r)
    (hc : LocalNorm 2 (8*r+1)) :
    inertSquare 2 (8*r+1) ∨ ∃ p t, Nat.Prime p ∧ split 2 p ∧ 8*r+1=p*t ∧ inertSquare 2 t
```

- `primitiveSquare` · line 874 · unverified · axioms unavailable

```lean
lemma primitiveSquare {r : ℕ} (hs : IsSquare r) :
    ∀ p ∈ (8*r+1).primeFactors, split 2 p
```

- `noInert` · line 889 · unverified · axioms unavailable

```lean
lemma noInert {d m : ℕ} (hm : 0 < m) (h : inertSquare d m)
    (hs : ∀ p ∈ m.primeFactors, split d p) : m=1
```

- `squareMiss` · line 898 · unverified · axioms unavailable

```lean
lemma squareMiss {r : ℕ} (hr : IsSquare r) (h : (squareY r).card=0) :
    8*r+1 = 1 ∨ Nat.Prime (8*r+1)
```

- `flipInj` · line 918 · unverified · axioms unavailable

```lean
lemma flipInj : Function.Injective flip
```

- `flipMem` · line 922 · unverified · axioms unavailable

```lean
lemma flipMem {s : ℕ} {z : Pt} (hz : z ∈ oriented s) : flip z ∈ oriented s
```

- `admitIf` · line 929 · unverified · axioms unavailable

```lean
lemma admitIf {r : ℕ} (hn : ¬IsSquare (24*r+1)) {z : Pt} (hz : z ∈ oriented r)
    (hu : 0 ≤ u z) : z ∈ pentPts r
```

- `orientRot` · line 953 · unverified · axioms unavailable

```lean
lemma orientRot {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    {c d : ℤ} (h : c^2+3*d^2=f) (hc : c%3=1) {z : Pt} (hz : z ∈ oriented s) :
    rot 3 c d z ∈ oriented r
```

- `rotNonneg` · line 964 · unverified · axioms unavailable

```lean
lemma rotNonneg {c d : ℤ} (z : Pt) (h : 0 ≤ (-c+3*d)*z.1) :
    0 ≤ u (rot 3 c d z) ∨ 0 ≤ u (rot 3 c d (flip z))
```

- `coverFour` · line 974 · unverified · axioms unavailable

```lean
lemma coverFour {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    {c d : ℤ} (h : c^2+3*d^2=f) (hc : c%3=1) (hd : |c| < 3*d)
    (hn : ¬IsSquare (24*r+1)) :
    mult 3 (6*s+1) ≤ 2*((passed r s c d).card+(passed r s c (-d)).card)
```

- `passedSub` · line 1002 · unverified · axioms unavailable

```lean
lemma passedSub (r s : ℕ) (c d : ℤ) :
    (passed r s c d).image (rot 3 c d) ⊆ pentPts r
```

- `passedBound` · line 1008 · unverified · axioms unavailable

```lean
lemma passedBound {f : ℕ} {c d : ℤ} (hf : 0<f) (h : c^2+3*d^2=f) (r s : ℕ) :
    (passed r s c d).card ≤ (pentY r).card
```

- `sectorCount` · line 1015 · unverified · axioms unavailable

```lean
lemma sectorCount {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    (hf : Sector f) (hn : ¬IsSquare (24*r+1)) :
    mult 3 (6*s+1) ≤ 4*(pentY r).card
```

- `sectorUnit` · line 1024 · unverified · axioms unavailable

```lean
lemma sectorUnit {p : ℕ} (hp : p.Prime) {c d : ℤ}
    (h : c^2+3*d^2=p) (hc : c%3=1) : (c:ZMod p)≠0
```

- `primeSectorCount` · line 1032 · unverified · axioms unavailable

```lean
lemma primeSectorCount {r s p : ℕ} (he : 6*r+1=p*(6*s+1))
    (hp : p.Prime) (hf : Sector p) (hnd : ¬p ∣ 6*s+1) (hn : ¬IsSquare (24*r+1)) :
    mult 3 (6*s+1) ≤ 2*(pentY r).card
```

- `pentLimit` · line 1059 · unverified · axioms unavailable

```lean
lemma pentLimit {n x r : ℕ} (he : n=x^4+r) (hn : a n≤1) : (pentY r).card ≤ 1
```

- `primeSectorSingle` · line 1062 · unverified · axioms unavailable

```lean
lemma primeSectorSingle {n x r p s : ℕ} (he : n=x^4+r) (hn : a n≤1)
    (hf : 6*r+1=p*(6*s+1)) (hp : p.Prime) (hsec : Sector p)
    (hnd : ¬p ∣ 6*s+1) (hns : ¬IsSquare (24*r+1)) (hl : LocalNorm 3 (6*s+1)) :
    inertSquare 3 (6*s+1) ∨ ∃ q t, Nat.Prime q ∧ split 3 q ∧ 6*s+1=q*t ∧ inertSquare 3 t
```

- `slopeEq` · line 1083 · unverified · axioms unavailable

```lean
lemma slopeEq {x y a b A c : ℝ} (hx : a^2+c*x^4=A) (hy : b^2+c*y^4=A)
    (hxy : x < y) :
    (y-x)*slope x y a b=a-b ∧
    (a+b)*slope x y a b = c*h3 x y
```

- `bendEq` · line 1093 · unverified · axioms unavailable

```lean
lemma bendEq {x y z a b e c u v : ℝ} (hx : (y-x)*u=a-b) (hy : (z-y)*v=b-e)
    (hu : (a+b)*u=c*h3 x y) (hv : (b+e)*v=c*h3 y z) (hxz : x<z) :
    (z-x)*bend x z u v=v-u ∧
    (a+e)*bend x z u v=c*h2 x y z+u*v
```

- `thirdEq` · line 1104 · unverified · axioms unavailable

```lean
lemma thirdEq {x y z w a b e f c u v q i j : ℝ}
    (hx : (y-x)*u=a-b) (hz : (w-z)*q=e-f)
    (hi : (z-x)*i=v-u) (hj : (w-y)*j=q-v)
    (hi' : (a+e)*i=c*h2 x y z+u*v) (hj' : (b+f)*j=c*h2 y z w+v*q) :
    (a+f)*(j-i)=(w-x)*(c*(x+y+z+w)+u*j+i*q)
```

- `slopeBound` · line 1112 · unverified · axioms unavailable

```lean
lemma slopeBound {x y a b u t c : ℝ}
    (hx : 0≤x) (hxy : x < y) (hy : y≤t^32) (ht : 1≤t)
    (ha : t^62≤a) (hb : t^62≤b) (hc : 0 < c) (hc' : c≤24)
    (hu : (a+b)*u=c*h3 x y) : 0 < u ∧ u≤96*t^34
```

- `bendBound` · line 1132 · unverified · axioms unavailable

```lean
lemma bendBound {x y z a e u v i t c : ℝ}
    (hx : 0≤x) (hxy : x < y) (hyz : y < z) (hz : z≤t^32) (ht : 1≤t)
    (ha : t^62≤a) (he : t^62≤e) (hc : 0 < c) (hc' : c≤24)
    (hu : 0 < u ∧ u≤96*t^34) (hv : 0 < v ∧ v≤96*t^34)
    (hi : (a+e)*i=c*h2 x y z+u*v) : 0 < i ∧ i≤9360*t^6
```

- `thirdInt` · line 1165 · unverified · axioms unavailable

```lean
lemma thirdInt {x y z w a b e f : ℕ} {u v q i j : ℝ}
    (hx : ((y:ℝ)-x)*u=(a:ℝ)-b) (hy : ((z:ℝ)-y)*v=(b:ℝ)-e) (hz : ((w:ℝ)-z)*q=(e:ℝ)-f)
    (hi : ((z:ℝ)-x)*i=v-u) (hj : ((w:ℝ)-y)*j=q-v) :
    ∃ k : ℤ, det x y z w*(j-i) = k
```

- `thirdImpossible` · line 1181 · unverified · axioms unavailable

```lean
lemma thirdImpossible {x y z w a f c i j u q t : ℝ}
    (hx : 0≤x) (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w≤t^32) (ht : 4≤t)
    (hc : 0 < c) (hc' : c≤24) (hgap : w-x<t) (ha : t^62≤a) (hf : t^62≤f)
    (hi : 0 < i ∧ i≤9360*t^6) (hj : 0 < j ∧ j≤9360*t^6)
    (hu : 0 < u ∧ u≤96*t^34) (hq : 0 < q ∧ q≤96*t^34)
    (he : (a+f)*(j-i)=(w-x)*(c*(x+y+z+w)+u*j+i*q))
    (hInt : ∃ k : ℤ, det x y z w*(j-i) = k) : False
```

- `fourSmall` · line 1238 · unverified · axioms unavailable

```lean
lemma fourSmall {t c A x y z w a b e f : ℕ}
    (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w≤t^32) (ht : 4≤t)
    (hc : 0 < c) (hc' : c≤24) (hgap : w<x+t)
    (ha : t^62≤a) (hb : t^62≤b) (he : t^62≤e) (hf : t^62≤f)
    (hx1 : a^2+c*x^4=A) (hy1 : b^2+c*y^4=A) (hz1 : e^2+c*z^4=A) (hw1 : f^2+c*w^4=A) : False
```

- `chunk` · line 1273 · unverified · axioms unavailable

```lean
lemma chunk {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x ≤ t^32 ∧ x/t=j ∧ t^62≤f x ∧ (f x)^2+c*x^4=A) : s.card ≤ 3
```

- `farEnd` · line 1290 · unverified · axioms unavailable

```lean
lemma farEnd {t c A : ℕ} (_ht : 4≤t) (hc : 0 < c)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, t^31≤x ∧ f x<t^62 ∧ (f x)^2+c*x^4=A) :
    s.card ≤ t^31
```

- `highCount` · line 1317 · unverified · axioms unavailable

```lean
lemma highCount {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x ≤ t^32 ∧ t^62≤f x ∧ (f x)^2+c*x^4=A) :
    s.card ≤ (t^31+1)*3
```

- `sparse` · line 1337 · unverified · axioms unavailable

```lean
lemma sparse {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (hs : ∀ x ∈ s, x ≤ t^32 ∧ ∃ y : ℕ, y^2+c*x^4=A) :
    s.card ≤ 6*t^31
```

- `atEdge` · line 1372 · unverified · axioms unavailable

```lean
lemma atEdge {r : ℕ} {z : Pt} (h : z ∈ positivePts r \ pentPts r) :
    v z ^ 2=1 ∧ u z ^ 2=24*(r:ℤ)+1 ∧ 0≤u z
```

- `edgeCard` · line 1395 · unverified · axioms unavailable

```lean
lemma edgeCard (r : ℕ) : (positivePts r \ pentPts r).card ≤ sqTag (24*r+1)
```

- `positiveBound` · line 1418 · unverified · axioms unavailable

```lean
lemma positiveBound (r : ℕ) : (positivePts r).card ≤ (pentY r).card + sqTag (24*r+1)
```

- `rawCover` · line 1427 · unverified · axioms unavailable

```lean
lemma rawCover {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    {c d : ℤ} (h : c^2+3*d^2=f) (hc : c%3=1) (hd : |c| < 3*d)
    :
    mult 3 (6*s+1) ≤ 2*((rawPassed r s c d).card+(rawPassed r s c (-d)).card)
```

- `rawPassedSub` · line 1455 · unverified · axioms unavailable

```lean
lemma rawPassedSub (r s : ℕ) (c d : ℤ) :
    (rawPassed r s c d).image (rot 3 c d) ⊆ positivePts r
```

- `rawPassedBound` · line 1461 · unverified · axioms unavailable

```lean
lemma rawPassedBound {f : ℕ} {c d : ℤ} (hf : 0<f) (h : c^2+3*d^2=f) (r s : ℕ) :
    (rawPassed r s c d).card ≤ (positivePts r).card
```

- `rawSector` · line 1468 · unverified · axioms unavailable

```lean
lemma rawSector {r p : ℕ} (hp : p.Prime) (hf : Sector p) (hd : p ∣ 6*r+1) :
    mult 3 (6*r+1) ≤ 8*((pentY r).card + sqTag (24*r+1))
```

- `singleWeight` · line 1500 · unverified · axioms unavailable

```lean
lemma singleWeight (r : ℕ) : weight r ≤
    10*(indices r).card + 2*sqTag r + 8*sqTag (24*r+1)
```

- `squareLoss` · line 1512 · unverified · axioms unavailable

```lean
lemma squareLoss {t n c b : ℕ} (ht : 4≤t) (hn : n≤t^128) (hc : 0<c) (hc' : c≤24) :
    ∑ x ∈ shifts n, sqTag (c*(n-x^4)+b) ≤ 6*t^31
```

- `totalBound` · line 1532 · unverified · axioms unavailable

```lean
lemma totalBound {t n : ℕ} (ht : 4≤t) (hn : n≤t^128) :
    total n ≤ 10*a n + 60*t^31
```

- `sufficient` · line 1541 · unverified · axioms unavailable

```lean
lemma sufficient {t n : ℕ} (ht : 4≤t) (hn : n≤t^128)
    (hl : 60*t^31+10 < total n) : 1<a n
```

### [`pp.lean`](lean/unverified/pp.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`probe.lean`](lean/unverified/probe.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`q.lean`](lean/unverified/q.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`qq.lean`](lean/unverified/qq.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`qs.lean`](lean/unverified/qs.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`Salvage.lean`](lean/unverified/Salvage.lean)

**unverified — contains sorry/admit.**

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

- `QuarticShift.Binary.base_sound` · line 721 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.base_sound {k n : ℕ} (h : (QuarticShift.Binary.bases k).testBit n = true) :
  ∃ j, j ^ 2 = n ∨ j * (3 * j - 1) / 2 = n
```

- `QuarticShift.Binary.first` · line 733 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.first {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
  (h : (QuarticShift.Binary.shifts a f m).1.testBit n = true) : ∃ i < m, ∃ r, f i + r = n ∧ a.1.testBit r = true
```

- `QuarticShift.Binary.second` · line 746 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.second {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
  (h : (QuarticShift.Binary.shifts a f m).2.testBit n = true) :
  (∃ i r, f i + r = n ∧ a.2.testBit r = true) ∨
    ∃ i j r s, i ≠ j ∧ f i + r = n ∧ f j + s = n ∧ a.1.testBit r = true ∧ a.1.testBit s = true
```

- `QuarticShift.Binary.realize` · line 761 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.realize {x k i r n : ℕ} (he : x ^ 4 + (QuarticShift.Binary.tri i + r) = n)
  (hb : (QuarticShift.Binary.bases k).testBit r = true) : P n x (i + 1)
```

- `QuarticShift.Binary.realizeTri` · line 770 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Binary.realizeTri {x k y r n : ℕ} (he : x ^ 4 + r = n)
  (hb : (QuarticShift.Binary.shifts (QuarticShift.Binary.bases k, 0) QuarticShift.Binary.tri y).1.testBit r = true) :
  ∃ i, P n x i
```

- `QuarticShift.Binary.positive` · line 776 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.positive {k y x n : ℕ} (h : (QuarticShift.Binary.cover k y x).1.testBit n = true) : 0 < a n
```

- `QuarticShift.Binary.multiple` · line 781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.multiple {k y x n : ℕ} (h : (QuarticShift.Binary.cover k y x).2.testBit n = true) : 1 < a n
```

- `QuarticShift.Binary.cert_sound` · line 792 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.cert_sound {k y x N : ℕ} (hc : QuarticShift.Binary.cert k y x N = true) (n : ℕ) (hn : 0 < n)
  (hlt : n < N) : (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.Binary.checked` · line 819 · verified · axioms `propext`

```lean
QuarticShift.Binary.checked : QuarticShift.Binary.cert 1024 1448 32 1048576 = true
```

- `QuarticShift.Binary.prefixRange` · line 821 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Binary.prefixRange (n : ℕ) (hn : 0 < n) (hlt : n < 1048576) :
  (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.splits3` · line 828 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.splits3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 1) : IsSquare (-3)
```

- `QuarticShift.local3` · line 856 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local3 {m : ℕ} (hm : m % 6 = 1) (h : QuarticShift.Clear3 m) : QuarticShift.LocalNorm 3 m
```

- `QuarticShift.local2` · line 866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.local2 {r : ℕ} (h : QuarticShift.Clear2 (8 * r + 1)) : QuarticShift.LocalNorm 2 (8 * r + 1)
```

- `QuarticShift.sectorSigns` · line 875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sectorSigns {f : ℕ} (h : QuarticShift.Sector f) (a : ℤ) :
  ∃ u v, u ^ 2 + 3 * v ^ 2 = 4 * ↑f ∧ u % 6 = 5 ∧ v % 2 = 1 ∧ 0 ≤ u * a ∧ 0 ≤ v
```

- `QuarticShift.sectorPent` · line 896 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.sectorPent {r f m : ℕ} (he : 6 * r + 1 = f * m) (hf : QuarticShift.Sector f) (hm : QuarticShift.Clear3 m)
  (hns : ¬IsSquare (24 * r + 1)) : ∃ u v, QuarticShift.PentOK r u v
```

- `QuarticShift.goodPair` · line 942 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.goodPair {n x : ℕ} (h : QuarticShift.GoodShift n x) : ∃ y, P n x y
```

- `QuarticShift.Density.fibers` · line 954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.fibers {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β} (f : α → β)
  (hm : ∀ a ∈ s, f a ∈ t) {B : ℕ} (h : ∀ b ∈ t, ∀ (v : Finset α), (∀ x ∈ v, x ∈ s ∧ f x = b) → v.card ≤ B) :
  s.card ≤ t.card * B
```

- `QuarticShift.Density.vandermonde` · line 963 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Density.vandermonde {x g a b c d e : ℕ} (ha : ↑g ∣ ↑a ^ 4 - ↑x ^ 4) (hb : ↑g ∣ ↑b ^ 4 - ↑x ^ 4)
  (hc : ↑g ∣ ↑c ^ 4 - ↑x ^ 4) (hd : ↑g ∣ ↑d ^ 4 - ↑x ^ 4) (he : ↑g ∣ ↑e ^ 4 - ↑x ^ 4) :
  ↑g ∣
    (↑b - ↑a) * (↑c - ↑a) * (↑d - ↑a) * (↑e - ↑a) * (↑c - ↑b) * (↑d - ↑b) * (↑e - ↑b) * (↑d - ↑c) * (↑e - ↑c) *
      (↑e - ↑d)
```

- `QuarticShift.Density.fewRoots` · line 980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.fewRoots {g t x : ℕ} (hgt : t ^ 10 ≤ g) (s : Finset ℕ) (j : ℕ)
  (hs : ∀ w ∈ s, w / t = j ∧ ↑g ∣ ↑w ^ 4 - ↑x ^ 4) (ht : 0 < t) : s.card ≤ 4
```

- `QuarticShift.Density.rootBound` · line 1019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.rootBound {g t H : ℕ} (x : ℕ) (hgt : t ^ 10 ≤ g) (ht : 0 < t) (hh : t ≤ H) :
  (QuarticShift.Density.roots x g H).card * t ≤ 8 * H
```

- `QuarticShift.Density.doubleF` · line 1038 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.doubleF (p : QuarticShift.Density.Point) : 1 < a (QuarticShift.Density.F p)
```

- `QuarticShift.Density.coeffs` · line 1063 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Density.coeffs (p : QuarticShift.Density.Pair) :
  ↑(QuarticShift.Density.G p) * QuarticShift.Density.A p = QuarticShift.Density.du p ∧
    ↑(QuarticShift.Density.G p) * QuarticShift.Density.B p = QuarticShift.Density.dv p
```

- `QuarticShift.Density.cop` · line 1071 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.cop (p : QuarticShift.Density.Pair) (hg : 0 < QuarticShift.Density.G p) :
  (QuarticShift.Density.A p).natAbs.Coprime (QuarticShift.Density.B p).natAbs
```

- `QuarticShift.Density.heightBounds` · line 1077 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.heightBounds {p : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p)
  (hg : 0 < QuarticShift.Density.G p) :
  0 < QuarticShift.Density.height p ∧ QuarticShift.Density.height p * QuarticShift.Density.G p ≤ M
```

- `QuarticShift.Density.collision` · line 1096 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.collision {p : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p) :
  ↑(QuarticShift.Density.W p) ^ 4 - ↑x ^ 4 = 9 * ↑(QuarticShift.Density.G p) * QuarticShift.Density.linearPart p
```

- `QuarticShift.Density.collisionLine` · line 1109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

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

- `QuarticShift.Density.extPair` · line 1123 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Density.extPair {p q : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p)
  (hq : QuarticShift.Density.Fits M x q) (hw : QuarticShift.Density.W p = QuarticShift.Density.W q)
  (hgg : QuarticShift.Density.G p = QuarticShift.Density.G q) (ha : QuarticShift.Density.A p = QuarticShift.Density.A q)
  (hb : QuarticShift.Density.B p = QuarticShift.Density.B q) (hu : QuarticShift.Density.U p = QuarticShift.Density.U q)
  (hv : QuarticShift.Density.V p = QuarticShift.Density.V q) : p = q
```

- `QuarticShift.Density.copDiv` · line 1134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.copDiv {a b s t : ℤ} (hc : a.natAbs.Coprime b.natAbs) (h : a * s + b * t = 0) : ↑a.natAbs ∣ t
```

- `QuarticShift.Density.divEqual` · line 1143 · verified · axioms `propext`

```lean
QuarticShift.Density.divEqual {a b h : ℕ} (hd : ↑h ∣ ↑a - ↑b) (he : a / h = b / h) : a = b
```

- `QuarticShift.Density.strip_card` · line 1153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.strip_card {h : ℕ} (hh : 0 < h) : (QuarticShift.Density.strip h).card ≤ 12 * h
```

- `QuarticShift.Density.strip_mem` · line 1161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.strip_mem (p : QuarticShift.Density.Pair) :
  (QuarticShift.Density.A p, QuarticShift.Density.B p) ∈ QuarticShift.Density.strip (QuarticShift.Density.height p)
```

- `QuarticShift.Density.slotInj` · line 1169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.slotInj {p q : QuarticShift.Density.Pair} {M x : ℕ} (hp : QuarticShift.Density.Fits M x p)
  (hq : QuarticShift.Density.Fits M x q) (hg : 0 < QuarticShift.Density.G p)
  (hw : QuarticShift.Density.W p = QuarticShift.Density.W q) (hgg : QuarticShift.Density.G p = QuarticShift.Density.G q)
  (ha : QuarticShift.Density.A p = QuarticShift.Density.A q) (hb : QuarticShift.Density.B p = QuarticShift.Density.B q)
  (he : QuarticShift.Density.slot p = QuarticShift.Density.slot q) : p = q
```

- `QuarticShift.Density.heightCount` · line 1196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.heightCount {M x w g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hm : h ≤ M)
  (s : Finset QuarticShift.Density.Pair)
  (hs :
    ∀ p ∈ s,
      QuarticShift.Density.Fits M x p ∧
        QuarticShift.Density.W p = w ∧ QuarticShift.Density.G p = g ∧ QuarticShift.Density.height p = h) :
  s.card ≤ 60 * M
```

- `QuarticShift.Density.fixedCount` · line 1223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.fixedCount {M x w g : ℕ} (hg : 0 < g) (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.Fits M x p ∧ QuarticShift.Density.W p = w ∧ QuarticShift.Density.G p = g) :
  s.card ≤ M / g * (60 * M)
```

- `QuarticShift.Density.chunkCount` · line 1245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.chunkCount {H t g x : ℕ} (ht : 0 < t) (htH : t ≤ H) (htg : t ^ 10 ≤ g)
  (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.Valid H x p ∧ QuarticShift.Density.G p = g) :
  s.card ≤ 8 * H / t * (H ^ 2 / t ^ 10 * (60 * H ^ 2))
```

- `QuarticShift.Density.bandCount` · line 1266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.bandCount {H t x : ℕ} (ht : 0 < t) (htH : t ≤ H) (s : Finset QuarticShift.Density.Pair)
  (hs :
    ∀ p ∈ s,
      QuarticShift.Density.Valid H x p ∧ t ^ 10 ≤ QuarticShift.Density.G p ∧ QuarticShift.Density.G p < (2 * t) ^ 10) :
  s.card * t ≤ 491520 * H ^ 5
```

- `QuarticShift.Density.offCount` · line 1285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.offCount {H x t : ℕ} (ht : 0 < t) (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.Valid H x p ∧ t ^ 10 ≤ QuarticShift.Density.G p) : s.card * t ≤ 983040 * H ^ 5
```

- `QuarticShift.Density.diagCount` · line 1314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.diagCount {H x : ℕ} (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.Valid H x p ∧ QuarticShift.Density.G p = 0) : s.card ≤ H ^ 4
```

- `QuarticShift.Density.collisionCount` · line 1343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.collisionCount {H : ℕ} (s : Finset QuarticShift.Density.Pair)
  (hs : ∀ p ∈ s, QuarticShift.Density.X p < H ∧ QuarticShift.Density.Valid H (QuarticShift.Density.X p) p) :
  s.card ≤ 983041 * H ^ 6
```

- `QuarticShift.Density.imageSquare` · line 1367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.imageSquare (s : Finset QuarticShift.Density.Point) :
  s.card ^ 2 ≤
    (Finset.image QuarticShift.Density.F s).card *
      {p ∈ s ×ˢ s | QuarticShift.Density.F p.1 = QuarticShift.Density.F p.2}.card
```

- `QuarticShift.Density.boxLower` · line 1388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.boxLower (H : ℕ) :
  H ^ 4 ≤ 983041 * (Finset.image QuarticShift.Density.F (QuarticShift.Density.box H)).card
```

- `QuarticShift.Density.boxUpper` · line 1406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.boxUpper {H : ℕ} {p : QuarticShift.Density.Point} (hp : p ∈ QuarticShift.Density.box H) :
  QuarticShift.Density.F p < 64 * H ^ 4
```

- `QuarticShift.Density.manyDouble` · line 1420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Density.manyDouble (H : ℕ) : H ^ 4 ≤ 983041 * {n ∈ Finset.range (64 * H ^ 4) | 1 < a n}.card
```

- `QuarticShift.Progressions.Rcongr` · line 1435 · verified · axioms `propext`

```lean
QuarticShift.Progressions.Rcongr {m x k v a b c : ℕ} (hx : x ≡ a [MOD m]) (hk : k ≡ b [MOD m]) (hv : v ≡ c [MOD m]) :
  QuarticShift.Progressions.R x k v ≡ QuarticShift.Progressions.R a b c [MOD m]
```

- `QuarticShift.Progressions.primeStart` · line 1443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.primeStart (p n : ℕ) (hp : Nat.Prime p) :
  ∃ x k v, QuarticShift.Progressions.Regular p n x ∧ QuarticShift.Progressions.R x k v ≡ n [MOD p]
```

- `QuarticShift.Progressions.correction` · line 1478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.correction {p n x k v : ℕ} (hp : Nat.Prime p) (hr : QuarticShift.Progressions.Regular p n x)
  (h : QuarticShift.Progressions.R x k v ≡ n [MOD p]) (a : ℤ) : ∃ i j, ↑p ∣ a - 2 * ↑k * ↑i - (4 * ↑v + 1) * ↑j
```

- `QuarticShift.Progressions.liftOne` · line 1502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.liftOne {p n x k v m : ℕ} (hp : Nat.Prime p) (hr : QuarticShift.Progressions.Regular p n x)
  (hd : p ∣ m) (h : QuarticShift.Progressions.R x k v ≡ n [MOD m]) :
  ∃ u w, QuarticShift.Progressions.R x u w ≡ n [MOD m * p]
```

- `QuarticShift.Progressions.primePower` · line 1514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.primePower (p n e : ℕ) (hp : Nat.Prime p) :
  ∃ x k v, QuarticShift.Progressions.R x k v ≡ n [MOD p ^ e]
```

- `QuarticShift.Progressions.allModuli` · line 1527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.allModuli (m n : ℕ) (hm : 0 < m) : ∃ x k v, QuarticShift.Progressions.R x k v ≡ n [MOD m]
```

- `QuarticShift.Progressions.rotateDouble` · line 1542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotateDouble (m x k v : ℕ) (h : 2 * v + 1 < 4 * m * k) :
  1 < a (QuarticShift.Progressions.rotated m x k v)
```

- `QuarticShift.Progressions.rotateMod` · line 1564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotateMod (m x k v : ℕ) :
  QuarticShift.Progressions.rotated m x k v ≡ QuarticShift.Progressions.R x k v [MOD m]
```

- `QuarticShift.Progressions.rotatedBound` · line 1568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.rotatedBound {m x k v : ℕ} (hx : x < m) (hk : k < 2 * m) (hv : v < m) :
  QuarticShift.Progressions.rotated m x k v < 65 * m ^ 4
```

- `QuarticShift.Progressions.residueDouble` · line 1580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.residueDouble (m n : ℕ) (hm : 0 < m) : ∃ N < 65 * m ^ 4, N ≡ n [MOD m] ∧ 1 < a N
```

- `QuarticShift.Progressions.frequentDouble` · line 1593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Progressions.frequentDouble (m n L : ℕ) (hm : 0 < m) : ∃ N > L, N ≡ n [MOD m] ∧ 1 < a N
```

- `QuarticShift.Sieve.primorialDiv` · line 1616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) : ∏ p ∈ s, p ^ (n / p) ∣ n.factorial
```

- `QuarticShift.Sieve.logSum` · line 1636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
  ∑ p ∈ s, ↑(n / p) * Real.log ↑p ≤ ↑n * Real.log ↑n
```

- `QuarticShift.Sieve.sumWeights` · line 1647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
  (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z ^ 2 ∧ w p * ↑p ≤ 32) : ∑ p ∈ s, w p ≤ 128
```

- `QuarticShift.Sieve.rate_pos` · line 1683 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.rate_pos (p : ℕ) : 0 < QuarticShift.Sieve.rate p
```

- `QuarticShift.Sieve.width_le` · line 1686 · verified · axioms none

```lean
QuarticShift.Sieve.width_le (p : ℕ) : QuarticShift.Sieve.width p ≤ 8
```

- `QuarticShift.Sieve.width_ge` · line 1687 · verified · axioms none

```lean
QuarticShift.Sieve.width_ge (p : ℕ) : 4 ≤ QuarticShift.Sieve.width p
```

- `QuarticShift.Sieve.tBound` · line 1697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : QuarticShift.Sieve.Correct w z s) :
  QuarticShift.Sieve.T w z s ≤ 2 ^ 192
```

- `QuarticShift.Sieve.admissible` · line 1725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.admissible {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) {p : ℕ}
  (hp : p ∈ s) : w p ≤ 1 / 2 ∧ 3 ≤ QuarticShift.Sieve.rate p * (1 - w p)
```

- `QuarticShift.Sieve.half` · line 1740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) {p : ℕ}
  (hp : p ∈ s) : w p ≤ 1 / 2
```

- `QuarticShift.Sieve.largeFactor` · line 1743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.largeFactor (r w : ℝ) (hw : 0 ≤ w) (hr : 3 ≤ r * (1 - w)) : 1 + 2 * w ≤ (1 + r * w) * (1 - w)
```

- `QuarticShift.Sieve.vPos` · line 1746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) :
  0 < QuarticShift.Sieve.V w s
```

- `QuarticShift.Sieve.tPos` · line 1749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) :
  0 < QuarticShift.Sieve.T w z s
```

- `QuarticShift.Sieve.compareV` · line 1756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : QuarticShift.Sieve.Correct w z s) :
  QuarticShift.Sieve.V w ({x ∈ s | x ≤ z}) ≤ QuarticShift.Sieve.T w z s * QuarticShift.Sieve.V w s
```

- `QuarticShift.Sieve.restrictApprox` · line 1789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.restrictApprox {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
  (ha : QuarticShift.Sieve.Approx F w u (insert p P) X D) (hp : p ∉ P) :
  QuarticShift.Sieve.Approx F w ({i ∈ u | F p i = true}) P (X * w p) (D * (↑p * w p))
```

- `QuarticShift.Sieve.siftDiff` · line 1800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.siftDiff (F : QuarticShift.Sieve.Event) (u P : Finset ℕ) (p : ℕ) :
  ↑(QuarticShift.Sieve.sift F u (insert p P)).card =
    ↑(QuarticShift.Sieve.sift F u P).card - ↑(QuarticShift.Sieve.sift F ({i ∈ u | F p i = true}) P).card
```

- `QuarticShift.Sieve.estimateTwo` · line 1817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateTwo : QuarticShift.Sieve.Estimate 2
```

- `QuarticShift.Sieve.estimateSmall` · line 1836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : QuarticShift.Sieve.Estimate b)
  {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : QuarticShift.Sieve.Correct w b P) {k : ℕ}
  {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + k) ≤ X)
  (ha : QuarticShift.Sieve.Approx F w u P X D) :
  2 ^ k * |↑(QuarticShift.Sieve.sift F u P).card - X * QuarticShift.Sieve.V w P| ≤ X * QuarticShift.Sieve.V w P
```

- `QuarticShift.Sieve.estimateStart` · line 1857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : QuarticShift.Sieve.Estimate b)
  {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : QuarticShift.Sieve.Correct w (b ^ 2) P) {u : Finset ℕ}
  {X D : ℝ} (hd : 0 ≤ D) (hx : D * (↑(b ^ 2) ^ 2) ^ (200 + 0) ≤ X) (ha : QuarticShift.Sieve.Approx F w u P X D) :
  2 ^ 0 * |↑(QuarticShift.Sieve.sift F u P).card - X * QuarticShift.Sieve.V w P| ≤
    2 * QuarticShift.Sieve.T w (b ^ 2) P * (X * QuarticShift.Sieve.V w P)
```

- `QuarticShift.Sieve.combine` · line 1894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combine {r x y X T w V : ℝ} {k : ℕ} (h1 : 2 ^ (k + 1) * |x - X * V| ≤ 2 * T * (X * V))
  (h2 : 2 ^ k * |y - X * w * V| ≤ 2 * T * (X * w * V)) (hw : 0 ≤ w) (hl : 3 ≤ r * (1 - w)) :
  2 ^ (k + 1) * |x - y - X * ((1 - w) * V)| ≤ 2 * ((1 + r * w) * T) * (X * ((1 - w) * V))
```

- `QuarticShift.Sieve.estimateStep` · line 1908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : QuarticShift.Sieve.Estimate b) :
  QuarticShift.Sieve.Estimate (b ^ 2)
```

- `QuarticShift.Sieve.ceiling` · line 1957 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b ^ 2 ∧ QuarticShift.Sieve.Estimate b
```

- `QuarticShift.Sieve.positive` · line 1977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.positive {F : QuarticShift.Sieve.Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ} (hz : 2 ≤ Z)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p * ↑p ≤ ↑(QuarticShift.Sieve.width p)) (hx : Z ^ 800 ≤ X)
  (ha : QuarticShift.Sieve.Approx F w u P (↑X) 1) : (QuarticShift.Sieve.sift F u P).Nonempty
```

- `QuarticShift.Sieve.combineCongr` · line 1998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h : ∀ p ∈ s, x ≡ a [MOD p]) :
  x ≡ a [MOD ∏ p ∈ s, p]
```

- `QuarticShift.Sieve.residueError` · line 2012 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.residueError (N m a : ℕ) (hm : 0 < m) : |↑{x ∈ Finset.range N | x ≡ a [MOD m]}.card - ↑N / ↑m| ≤ 1
```

- `QuarticShift.Sieve.tupleError` · line 2062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p) (t : (p : ℕ) → p ∈ Q → ZMod p) :
  |↑{i ∈ Finset.range N | QuarticShift.Sieve.tuple Q i = t}.card - ↑N / ↑(∏ p ∈ Q, p)| ≤ 1
```

- `QuarticShift.Sieve.approximation` · line 2093 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.approximation (A : QuarticShift.Sieve.Residues) (N : ℕ) (P : Finset ℕ) (hs : ∀ p ∈ P, Nat.Prime p) :
  QuarticShift.Sieve.Approx (QuarticShift.Sieve.event A) (QuarticShift.Sieve.weight A) (Finset.range N) P (↑N) 1
```

- `QuarticShift.Sieve.avoidSet` · line 2117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidSet {P : Finset ℕ} {Z N : ℕ} (A : QuarticShift.Sieve.Residues) (hz : 2 ≤ Z) (hN : Z ^ 800 ≤ N)
  (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ QuarticShift.Sieve.width p) : ∃ i < N, ∀ p ∈ P, ↑i ∉ A p
```

- `QuarticShift.Sieve.quarticCard` · line 2139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (QuarticShift.Sieve.quarticSet n a p).card ≤ 4
```

- `QuarticShift.Sieve.quarticMem` · line 2145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p) (he : n = (a + 385 * i) ^ 4 + r)
  (hd : p ∣ 8 * r + 1) : ↑i ∈ QuarticShift.Sieve.quarticSet n a p
```

- `QuarticShift.Sieve.roughProgression` · line 2166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
  ∃ i < Z ^ 800, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8 * r + 1
```

- `QuarticShift.Sieve.relative` · line 2182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.relative {A : QuarticShift.Sieve.Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z)
  (hs : QuarticShift.Sieve.Allowed A Z P) (hd : 0 ≤ D) (hx : D * ↑Z ^ 800 ≤ X)
  (ha : QuarticShift.Sieve.Approx (QuarticShift.Sieve.event A) (QuarticShift.Sieve.weight A) u P X D) :
  have M := X * QuarticShift.Sieve.V (QuarticShift.Sieve.weight A) P;
  M ≤ 2 * ↑(QuarticShift.Sieve.sift (QuarticShift.Sieve.event A) u P).card ∧
    ↑(QuarticShift.Sieve.sift (QuarticShift.Sieve.event A) u P).card ≤ 2 * M
```

- `QuarticShift.Sieve.extraCost` · line 2208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.extraCost {A : QuarticShift.Sieve.Residues} {P : Finset ℕ} {Z q R : ℕ} (hz : 2 ≤ Z)
  (hs : QuarticShift.Sieve.Allowed A Z P) (hq : Nat.Prime q) (hl : Z < q) (hb : (A q).card ≤ R) :
  ↑{i ∈ QuarticShift.Sieve.sift (QuarticShift.Sieve.event A) (Finset.range (Z ^ 801)) P |
          QuarticShift.Sieve.event A q i = true}.card ≤
    2 * ↑R * ↑Z ^ 800 * QuarticShift.Sieve.V (QuarticShift.Sieve.weight A) P
```

- `QuarticShift.Sieve.avoidMore` · line 2252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.avoidMore {A : QuarticShift.Sieve.Residues} {P E : Finset ℕ} {Z R : ℕ} (hz : 2 ≤ Z)
  (hs : QuarticShift.Sieve.Allowed A Z P) (hE : ∀ p ∈ E, Nat.Prime p ∧ Z < p ∧ (A p).card ≤ R)
  (hsize : 4 * R * E.card < Z) : ∃ i < Z ^ 801, ∀ p ∈ P ∪ E, ↑i ∉ A p
```

- `QuarticShift.Sieve.roughExtra` · line 2301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ) (hE : 16 * E.card < Z) :
  ∃ i < Z ^ 801, ∀ (r : ℕ), n = (a + 385 * i) ^ 4 + r → ∀ (p : ℕ), Nat.Prime p → 11 < p → p ≤ Z ∨ p ∈ E → ¬p ∣ 8 * r + 1
```

- `QuarticShift.Sieve.fiveTable` · line 2334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.fiveTable (t : ZMod 125) :
  have u := QuarticShift.Sieve.fiveTrial t;
  have A := 8 * (t - u ^ 4) + 1;
  have B := 6 * (t - u ^ 4) + 1;
  (A.val % 5 ≠ 0 ∨ A.val = 25) ∧ B.val % 5 ≠ 0
```

- `QuarticShift.Sieve.atFive` · line 2340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.atFive (n : ℕ) : ∃ i, QuarticShift.Sieve.LocalChoice n 125 i
```

- `QuarticShift.Sieve.atSeven` · line 2373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.atSeven (n : ℕ) : ∃ i, QuarticShift.Sieve.LocalChoice n 7 i
```

- `QuarticShift.Sieve.atOther` · line 2402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.atOther {p : ℕ} [NeZero p] (h : QuarticShift.Sieve.Pass p) (h7 : p ≠ 7) (h125 : p ≠ 125) (n : ℕ) :
  ∃ i, QuarticShift.Sieve.LocalChoice n p i
```

- `QuarticShift.Sieve.baseChoice` · line 2432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.baseChoice (n p : ℕ) (hp : p ∈ QuarticShift.Sieve.baseSet) :
  ∃ i, QuarticShift.Sieve.LocalChoice n p i
```

- `QuarticShift.Sieve.stepProd` · line 2439 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stepProd : QuarticShift.Sieve.step = ∏ p ∈ QuarticShift.Sieve.baseSet, p
```

- `QuarticShift.Sieve.stepNZ` · line 2441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stepNZ {p : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p) : ↑QuarticShift.Sieve.step ≠ 0
```

- `QuarticShift.Sieve.baseProg` · line 2457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.baseProg (n : ℕ) :
  ∃ a < QuarticShift.Sieve.step,
    ∀ (x r : ℕ), n = x ^ 4 + r → x ≡ a [MOD QuarticShift.Sieve.step] → QuarticShift.Sieve.Base n r
```

- `QuarticShift.Sieve.quarticSize` · line 2495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticSize (n a c p : ℕ) (hp : Nat.Prime p) : (QuarticShift.Sieve.quartic n a c p).card ≤ 4
```

- `QuarticShift.Sieve.quarticContains` · line 2501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.quarticContains {n a p i r c : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p) (hc : c = 6 ∨ c = 8)
  (he : n = (a + QuarticShift.Sieve.step * i) ^ 4 + r) (hd : p ∣ c * r + 1) : ↑i ∈ QuarticShift.Sieve.quartic n a c p
```

- `QuarticShift.Sieve.bothSize` · line 2519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.bothSize (n a p : ℕ) (hp : Nat.Prime p) : (QuarticShift.Sieve.bothSets n a p).card ≤ 8
```

- `QuarticShift.Sieve.roughBoth` · line 2522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.roughBoth {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) (E : Finset ℕ) (hE : 32 * E.card < Z) :
  ∃ i < Z ^ 801,
    ∀ (r : ℕ),
      n = (a + QuarticShift.Sieve.step * i) ^ 4 + r →
        ∀ (p : ℕ), Nat.Prime p → 41 ≤ p → p ≤ Z ∨ p ∈ E → ¬p ∣ 8 * r + 1 ∧ ¬p ∣ 6 * r + 1
```

- `QuarticShift.Sieve.pairedSelection` · line 2548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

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

- `QuarticShift.Sieve.nineteen` · line 2583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.nineteen (n : ℕ) :
  ∃ x z, x < 19 ∧ z < 19 ∧ x ≠ z ∧ ∀ (i r : ℕ), i = x ∨ i = z → n = i ^ 4 + r → ¬IsSquare r ∧ ¬IsSquare (24 * r + 1)
```

- `QuarticShift.Sieve.jointFromBase` · line 2613 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.jointFromBase {Z x n r : ℕ} (hl : n < (2 * QuarticShift.Sieve.step * (Z + 1) ^ 801) ^ 4)
  (he : n = x ^ 4 + r) (hb : QuarticShift.Sieve.Base n r)
  (h : ∀ (p : ℕ), QuarticShift.Bad 2 (8 * r + 1) p ∨ QuarticShift.Bad 3 (6 * r + 1) p → Z < p) :
  QuarticShift.Sieve.Joint n x
```

- `QuarticShift.Sieve.twoJoint` · line 2630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.twoJoint (n : ℕ) (hn : 1048576 ≤ n) :
  ∃ x z, x ≠ z ∧ QuarticShift.Sieve.Joint n x ∧ QuarticShift.Sieve.Joint n z
```

- `QuarticShift.Sieve.memFlaws` · line 2662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.memFlaws {p d m : ℕ} : p ∈ QuarticShift.Sieve.flaws d m ↔ QuarticShift.Bad d m p
```

- `QuarticShift.Sieve.cardDefects` · line 2668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.cardDefects (d m : ℕ) : (QuarticShift.Sieve.flaws d m).card ≤ QuarticShift.Sieve.defects d m
```

- `QuarticShift.Sieve.defectsBound` · line 2675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.defectsBound {d m K : ℕ} (hm : 0 < m) (hh : ∀ (p : ℕ), QuarticShift.Bad d m p → m < p ^ K) :
  QuarticShift.Sieve.defects d m < K ∨ K = 0
```

- `QuarticShift.Sieve.stripFlaws` · line 2698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stripFlaws {d m : ℕ} (hd0 : d = 2 ∨ d = 3) (hm : m % 2 = 1) :
  ∃ a b, m = (∏ p ∈ QuarticShift.Sieve.flaws d m, p) * (a ^ 2 + d * b ^ 2)
```

- `QuarticShift.Sieve.factorsParity` · line 2735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.factorsParity (d m : ℕ) :
  QuarticShift.Sieve.defects d m % 2 = (QuarticShift.Sieve.flaws d m).card % 2
```

- `QuarticShift.Sieve.even2` · line 2748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.even2 (r : ℕ) : (QuarticShift.Sieve.flaws 2 (8 * r + 1)).card % 2 = 0
```

- `QuarticShift.Sieve.bad3residue` · line 2773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.bad3residue {r p : ℕ} (hp : QuarticShift.Bad 3 (6 * r + 1) p) : p % 3 = 2
```

- `QuarticShift.Sieve.even3` · line 2779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.even3 (r : ℕ) : (QuarticShift.Sieve.flaws 3 (6 * r + 1)).card % 2 = 0
```

- `QuarticShift.Sieve.separate` · line 2799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.separate (r : ℕ) :
  Disjoint (QuarticShift.Sieve.flaws 2 (8 * r + 1)) (QuarticShift.Sieve.flaws 3 (6 * r + 1))
```

- `QuarticShift.Sieve.zeroFlaws` · line 2808 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.zeroFlaws {m d : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1)
  (h : (QuarticShift.Sieve.flaws d m).card = 0) : QuarticShift.LocalNorm d m
```

- `QuarticShift.Sieve.sevenClear` · line 2817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.sevenClear {r m : ℕ} (he : 6 * r + 1 = 7 * m) (h : QuarticShift.LocalNorm 3 (6 * r + 1)) :
  QuarticShift.LocalNorm 3 m
```

- `QuarticShift.Sieve.narrowJoint` · line 2839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.narrowJoint {n x : ℕ} (hx : QuarticShift.Sieve.Joint n x) :
  ∃ r,
    QuarticShift.Sieve.Narrow n x r ∧
      ((2 * QuarticShift.Sieve.step) ^ 4 ≤ n → (∃ k, n ≡ k ^ 4 + 1 [MOD 7]) → 7 ∣ 6 * r + 1)
```

- `QuarticShift.Sieve.narrowObstruction` · line 2853 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.narrowObstruction {n : ℕ} (hn : 1048576 ≤ n) (hf : a n ≤ 1) :
  ∃ x r,
    (∀ (y : ℕ), ¬P n x y) ∧
      QuarticShift.Sieve.Narrow n x r ∧
        2 ≤ (QuarticShift.Sieve.flaws 2 (8 * r + 1)).card ∧
          ((2 * QuarticShift.Sieve.step) ^ 4 ≤ n →
            (∃ k, n ≡ k ^ 4 + 1 [MOD 7]) → 2 ≤ (QuarticShift.Sieve.flaws 3 (6 * r + 1)).card)
```

- `QuarticShift.Sieve.stripBlock` · line 2882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.stripBlock {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + 385 * Z ^ 800) ^ 4 ≤ n) :
  ∃ x, L ≤ x ∧ x < L + 385 * Z ^ 800 ∧ QuarticShift.Sieve.Stripped n x Z
```

- `QuarticShift.Sieve.fromStrip` · line 2914 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.fromStrip {Z x n : ℕ} (hl : n < (770 * (Z + 1) ^ 800) ^ 4) (h : QuarticShift.Sieve.Stripped n x Z) :
  QuarticShift.Sieve.Rough n x
```

- `QuarticShift.Sieve.twoRough` · line 2930 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.twoRough (n : ℕ) (hn : 1048576 ≤ n) :
  ∃ x z, x ≠ z ∧ QuarticShift.Sieve.Rough n x ∧ QuarticShift.Sieve.Rough n z
```

- `QuarticShift.Sieve.memTrouble` · line 2958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.memTrouble {p r : ℕ} : p ∈ QuarticShift.Sieve.trouble r ↔ QuarticShift.Bad 2 (8 * r + 1) p
```

- `QuarticShift.Sieve.cardCost` · line 2964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.cardCost (r : ℕ) : (QuarticShift.Sieve.trouble r).card ≤ QuarticShift.Sieve.cost r
```

- `QuarticShift.Sieve.costBound` · line 2971 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.costBound {n x r : ℕ} (he : n = x ^ 4 + r)
  (hh : ∀ (p : ℕ), QuarticShift.Bad 2 (8 * r + 1) p → 8 * n + 1 < p ^ 3230) : QuarticShift.Sieve.cost r < 3230
```

- `QuarticShift.Sieve.splitTrouble` · line 2991 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.splitTrouble (r : ℕ) :
  ∃ a b, 8 * r + 1 = (∏ p ∈ QuarticShift.Sieve.trouble r, p) * (a ^ 2 + 2 * b ^ 2)
```

- `QuarticShift.Sieve.selected` · line 3028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.selected {n Z L : ℕ} (hz : 11 ≤ Z) (hL : (L + 385 * Z ^ 801) ^ 4 ≤ n) (E : Finset ℕ)
  (hE : 16 * E.card < Z) :
  ∃ x r, L ≤ x ∧ x < L + 385 * Z ^ 801 ∧ n = x ^ 4 + r ∧ ¬IsSquare r ∧ ∀ p ∈ QuarticShift.Sieve.trouble r, Z < p ∧ p ∉ E
```

- `QuarticShift.Sieve.gapOfMiss` · line 3060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.gapOfMiss {n Z x r : ℕ} (hz : 11 ≤ Z) (hhi : n < (770 * (Z + 1) ^ 801) ^ 4) (he : n = x ^ 4 + r)
  (hs : ¬IsSquare r) (hL : ∀ p ∈ QuarticShift.Sieve.trouble r, Z < p) (hf : ¬∃ y, P n x y) :
  QuarticShift.Sieve.Gap n Z r
```

- `QuarticShift.Sieve.newGap` · line 3082 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.newGap {n Z : ℕ} (hz : 11 ≤ Z) (hlo : (770 * Z ^ 801) ^ 4 ≤ n) (hhi : n < (770 * (Z + 1) ^ 801) ^ 4)
  (hf : a n ≤ 1) (E : Finset ℕ) (hE : 16 * E.card < Z) :
  ∃ r, QuarticShift.Sieve.Gap n Z r ∧ Disjoint (QuarticShift.Sieve.trouble r) E
```

- `QuarticShift.Sieve.disjointGaps` · line 3100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Sieve.disjointGaps {n Z : ℕ} (hz : 11 ≤ Z) (hlo : (770 * Z ^ 801) ^ 4 ≤ n)
  (hhi : n < (770 * (Z + 1) ^ 801) ^ 4) (hf : a n ≤ 1) (k : ℕ) (hk : 51680 * k ≤ Z) :
  ∃ s,
    s.card = k ∧
      (∀ r ∈ s, QuarticShift.Sieve.Gap n Z r) ∧
        ∀ r ∈ s, ∀ t ∈ s, r ≠ t → Disjoint (QuarticShift.Sieve.trouble r) (QuarticShift.Sieve.trouble t)
```

- `QuarticShift.Waves.closeTwo` · line 3143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.closeTwo {s : Finset ℕ} {ε : ℝ} (e : ℕ → ℝ) (hε : 0 < ε) (hL : 2 ≤ s.card)
  (he : ∀ h ∈ s, |e h| ≤ ε) : ∃ i ∈ s, ∃ j ∈ s, i < j ∧ |e j - e i| * ↑s.card ≤ 5 * ε
```

- `QuarticShift.Waves.firstDenom` · line 3174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.firstDenom {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ Finset.range M) (hε : 0 < ε) (hL : 2 ≤ s.card)
  (he : ∀ h ∈ s, QuarticShift.Waves.Near (↑h * α) ε) :
  ∃ q, 0 < q ∧ q ≤ M ∧ QuarticShift.Waves.Near (↑q * α) (5 * ε / ↑s.card)
```

- `QuarticShift.Waves.minimalGap` · line 3185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.minimalGap {α T : ℝ} {q i j : ℕ} {a b c : ℤ} (ha : |↑q * α - ↑a| ≤ T)
  (hmin : ∀ (m : ℕ), 0 < m → m < q → ¬QuarticShift.Waves.Near (↑m * α) T) (hij : i < j) (hd : j - i < q)
  (ht : ↑q * b - a * ↑i = ↑q * c - a * ↑j) : False
```

- `QuarticShift.Waves.integerCount` · line 3203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.integerCount (R : ℝ) (hr : 0 ≤ R) : ↑(Finset.Icc (-⌊R⌋) ⌊R⌋).card ≤ 2 * R + 1
```

- `QuarticShift.Waves.concentration` · line 3212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.concentration {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ Finset.range M) (hε : 0 < ε)
  (hL : 2 ≤ s.card) (hsize : 32 * ↑M * ε < ↑s.card) (he : ∀ h ∈ s, QuarticShift.Waves.Near (↑h * α) ε) :
  ∃ q, 0 < q ∧ q * s.card ≤ 8 * M ∧ QuarticShift.Waves.Near (↑q * α) (5 * ε / ↑s.card)
```

- `QuarticShift.Waves.phase_add` · line 3278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_add (x y : ℝ) :
  QuarticShift.Waves.phase (x + y) = QuarticShift.Waves.phase x * QuarticShift.Waves.phase y
```

- `QuarticShift.Waves.phase_norm` · line 3285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_norm (x : ℝ) : ‖QuarticShift.Waves.phase x‖ = 1
```

- `QuarticShift.Waves.phase_int` · line 3287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_int (a : ℤ) : QuarticShift.Waves.phase ↑a = 1
```

- `QuarticShift.Waves.phase_neg` · line 3293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_neg (x : ℝ) : QuarticShift.Waves.phase (-x) = (starRingEnd ℂ) (QuarticShift.Waves.phase x)
```

- `QuarticShift.Waves.phase_sub` · line 3298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phase_sub (x y : ℝ) :
  QuarticShift.Waves.phase (x - y) = QuarticShift.Waves.phase x * (starRingEnd ℂ) (QuarticShift.Waves.phase y)
```

- `QuarticShift.Waves.waveBound` · line 3301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.waveBound (P : ℕ → ℝ) (N : ℕ) : ‖QuarticShift.Waves.wave P N‖ ≤ ↑N
```

- `QuarticShift.Waves.phaseLower` · line 3305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseLower (x : ℝ) : 4 * |x - ↑(round x)| ≤ ‖QuarticShift.Waves.phase x - 1‖
```

- `QuarticShift.Waves.linearBound` · line 3323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.linearBound {P : ℕ → ℝ} {α β : ℝ} (h : ∀ (i : ℕ), P i = α * ↑i + β) (N : ℕ) :
  ‖QuarticShift.Waves.wave P N‖ * |α - ↑(round α)| ≤ 1
```

- `QuarticShift.Waves.triangleSum` · line 3343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.triangleSum (P : ℕ → ℝ) (N : ℕ) :
  ‖QuarticShift.Waves.wave P N‖ ^ 2 ≤
    2 * ∑ h ∈ Finset.range N, ‖QuarticShift.Waves.wave (QuarticShift.Waves.delta P h) (N - h)‖
```

- `QuarticShift.Waves.scale_pos` · line 3391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.scale_pos {M : ℕ} (hM : 0 < M) (i : ℕ) : 0 < QuarticShift.Waves.scale M i
```

- `QuarticShift.Waves.levelBound` · line 3395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.levelBound (F : ℕ → ℝ) {M N : ℕ} (hM : 0 < M) (hf : ∀ (h : ℕ), F h ≤ ↑M) (J : ℕ) :
  ∑ h ∈ Finset.range N, F h ≤
    ↑N * QuarticShift.Waves.scale M J +
      ∑ j ∈ Finset.range J, ↑(QuarticShift.Waves.level F N M j).card * QuarticShift.Waves.scale M j
```

- `QuarticShift.Waves.largeLevel` · line 3414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.largeLevel {P : ℕ → ℝ} {N M K J : ℕ} (hN : N ≤ M) (hM : 0 < M) (hk : 0 < K) (hJ : 4 * K ^ 2 ≤ 2 ^ J)
  (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave P N‖) :
  have F := fun i => ‖QuarticShift.Waves.wave (QuarticShift.Waves.delta P i) (N - i)‖;
  ∃ i < J, M * 2 ^ i ≤ 4 * J * K ^ 2 * (QuarticShift.Waves.level F N M i).card
```

- `QuarticShift.Waves.Near.mono` · line 3462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.Near.mono {x t r : ℝ} (h : QuarticShift.Waves.Near x t) (ht : t ≤ r) : QuarticShift.Waves.Near x r
```

- `QuarticShift.Waves.quadraticInverse` · line 3466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticInverse {P : ℕ → ℝ} {N M K J : ℕ} {α β γ : ℝ}
  (hp : ∀ (i : ℕ), P i = α * ↑i ^ 2 + β * ↑i + γ) (hN : N ≤ M) (hk : 0 < K) (hJ : 4 * K ^ 2 ≤ 2 ^ J)
  (hM : 256 * J * K ^ 2 < M) (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave P N‖) :
  QuarticShift.Waves.Arc α M 2 (256 * J * K ^ 2)
```

- `QuarticShift.Waves.commonDenom` · line 3526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.commonDenom {D : ℕ} (hD : 0 < D) (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ h ∈ s, 0 < f h ∧ f h ≤ D) :
  ∃ q, 0 < q ∧ q ≤ D ∧ s.card ≤ D * {h ∈ s | f h = q}.card
```

- `QuarticShift.Waves.liftArc` · line 3540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.liftArc {α : ℝ} {B D M d : ℕ} (hD : 0 < D) (hd : 0 < d) (hM : QuarticShift.Waves.boost B D < M)
  {s : Finset ℕ} (hs : s ⊆ Finset.range M) (hc : M ≤ B * s.card) (ha : ∀ h ∈ s, QuarticShift.Waves.Arc (↑h * α) M d D) :
  QuarticShift.Waves.Arc α M (d + 1) (QuarticShift.Waves.boost B D)
```

- `QuarticShift.Waves.manyDiff` · line 3579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.manyDiff {P : ℕ → ℝ} {N M K : ℕ} (hN : N ≤ M) (hm : 0 < M)
  (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave P N‖) :
  ∃ s ⊆ Finset.range M,
    M ≤ 4 * K ^ 2 * s.card ∧
      ∀ i ∈ s, ↑M ≤ ↑(4 * K ^ 2) * ‖QuarticShift.Waves.wave (QuarticShift.Waves.delta P i) (N - i)‖
```

- `QuarticShift.Waves.boost_ge` · line 3609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.boost_ge {B : ℕ} (hB : 0 < B) (D : ℕ) : D ≤ QuarticShift.Waves.boost B D
```

- `QuarticShift.Waves.quarticInverse` · line 3618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticInverse {M K J : ℕ} {α : ℝ} (hk : 0 < K) (hj : 0 < J)
  (hJ : 4 * (4 * (4 * K ^ 2) ^ 2) ^ 2 ≤ 2 ^ J) (hM : QuarticShift.Waves.quarticScale K J < M)
  (h : ↑M ≤ ↑K * ‖QuarticShift.Waves.wave (fun i => α * ↑i ^ 4) M‖) :
  QuarticShift.Waves.Arc α M 4 (12 * QuarticShift.Waves.quarticScale K J)
```

- `QuarticShift.Waves.arcPiece` · line 3657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.arcPiece {W q D : ℕ} (hq : 0 < q) (hD : q ≤ D) (hW : 8 * D < W) :
  {b ∈ Finset.range W | QuarticShift.Waves.Near (↑q * QuarticShift.Waves.freq W b) (8 * ↑D / ↑W)}.card ≤ 38 * D
```

- `QuarticShift.Waves.arcCount` · line 3710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.arcCount {W M d D : ℕ} (hW : W = 8 * M ^ d) :
  {b ∈ Finset.range W | QuarticShift.Waves.Arc (QuarticShift.Waves.freq W b) M d D}.card ≤ 38 * D ^ 2
```

- `QuarticShift.Waves.amp_mem` · line 3731 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.amp_mem (P : ℕ → ℝ) {M : ℕ} (hm : 0 < M) : QuarticShift.Waves.amp P M ∈ Set.Icc 0 1
```

- `QuarticShift.Waves.amp_big` · line 3734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.amp_big {P : ℕ → ℝ} {M j : ℕ} (hm : 0 < M) (h : 1 / 2 ^ j ≤ QuarticShift.Waves.amp P M) :
  ↑M ≤ ↑(2 ^ j) * ‖QuarticShift.Waves.wave P M‖
```

- `QuarticShift.Waves.scaleSmall` · line 3741 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Waves.scaleSmall (j : ℕ) :
  12 * QuarticShift.Waves.quarticScale (2 ^ j) (14 + 8 * j) ≤ QuarticShift.Waves.rad j
```

- `QuarticShift.Waves.qlevel` · line 3752 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Waves.qlevel (j : ℕ) : 4 * (4 * (4 * (2 ^ j) ^ 2) ^ 2) ^ 2 ≤ 2 ^ (14 + 8 * j)
```

- `QuarticShift.Waves.Arc.increase` · line 3760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.Arc.increase {α : ℝ} {M d D E : ℕ} (h : QuarticShift.Waves.Arc α M d D) (hle : D ≤ E) :
  QuarticShift.Waves.Arc α M d E
```

- `QuarticShift.Waves.quarticArc` · line 3765 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticArc {H W b j : ℕ} (hH : QuarticShift.Waves.rad j < H)
  (h : 1 / 2 ^ j ≤ QuarticShift.Waves.Xamp H W b) :
  QuarticShift.Waves.Arc (QuarticShift.Waves.freq W b) H 4 (QuarticShift.Waves.rad j)
```

- `QuarticShift.Waves.quarticCount` · line 3772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quarticCount {H W : ℕ} (hW : W = 8 * H ^ 4) (j : ℕ) :
  {b ∈ Finset.range W | 1 / 2 ^ j ≤ QuarticShift.Waves.Xamp H W b}.card ≤ 2 ^ (1000 * (j + 1))
```

- `QuarticShift.Waves.quadraticArc` · line 3790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticArc {c l M W b j : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 2) (hM : QuarticShift.Waves.qrad j < M)
  (h : 1 / 2 ^ j ≤ QuarticShift.Waves.Qamp c l M W b) :
  QuarticShift.Waves.Arc (QuarticShift.Waves.freq W b) M 2 (2 * QuarticShift.Waves.qrad j)
```

- `QuarticShift.Waves.quadraticCount` · line 3803 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.quadraticCount {M W c : ℕ} (hW : W = 8 * M ^ 2) (hc : 1 ≤ c) (hc' : c ≤ 2) (l j : ℕ) :
  {b ∈ Finset.range W | 1 / 2 ^ j ≤ QuarticShift.Waves.Qamp c l M W b}.card ≤ 2 ^ 26 * (j + 1) ^ 2 * (2 ^ j) ^ 4
```

- `QuarticShift.Waves.layerMajor` · line 3821 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.layerMajor (F : ℕ → ℝ) {s : Finset ℕ} (hF : ∀ b ∈ s, 0 ≤ F b ∧ F b ≤ 1) (J m : ℕ) :
  ∑ b ∈ s, F b ^ m ≤
    ↑s.card * (1 / 2 ^ J) ^ m + ∑ i ∈ Finset.range J, ↑{b ∈ s | 1 / 2 ^ (i + 1) ≤ F b}.card * (1 / 2 ^ i) ^ m
```

- `QuarticShift.Waves.fourthCancel` · line 3841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourthCancel {i J : ℕ} (hi : ↑i + 1 ≤ ↑J) :
  ↑(2 ^ 26 * (i + 1 + 1) ^ 2 * (2 ^ (i + 1)) ^ 4) * (1 / 2 ^ i) ^ 4 ≤ 2 ^ 30 * (↑J + 1) ^ 2
```

- `QuarticShift.Waves.fourConst` · line 3852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourConst (x : ℝ) (hx : 0 ≤ x) :
  1 + 250 * (x + 1) * (2 ^ 30 * (250 * (x + 1) + 1) ^ 2) ≤ 2 ^ 56 * (x + 1) ^ 3
```

- `QuarticShift.Waves.massConst` · line 3856 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massConst {x t : ℝ} (y z : ℝ) (h1 : 0 ≤ x) (h : x ≤ t) :
  x ^ 2 * y ^ 2 * z ^ 2 ≤ t ^ 2 * (y ^ 4 + z ^ 4)
```

- `QuarticShift.Waves.fourthSmall` · line 3863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.fourthSmall {M W c : ℕ} (hM : 0 < M) (hW : W = 8 * M ^ 2) (hc : 1 ≤ c) (hc' : c ≤ 2) (l j : ℕ)
  {s : Finset ℕ} (hs : s ⊆ Finset.range W) (hs' : s.card ≤ 2 ^ (1000 * (j + 1))) :
  ∑ b ∈ s, QuarticShift.Waves.Qamp c l M W b ^ 4 ≤ 2 ^ 56 * (↑j + 1) ^ 3
```

- `QuarticShift.Waves.polyScale` · line 3886 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.polyScale (j : ℕ) : (↑j + 1 + 1) ^ 3 ≤ 32 * 2 ^ j
```

- `QuarticShift.Waves.massNonneg` · line 3900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massNonneg (H W b : ℕ) : 0 ≤ QuarticShift.Waves.mass H W b
```

- `QuarticShift.Waves.massBand` · line 3903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massBand {H W j : ℕ} {s : Finset ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) (hs : s ⊆ Finset.range W)
  (hx : ∀ b ∈ s, QuarticShift.Waves.Xamp H W b ≤ 1 / 2 ^ j)
  (hl : ∀ b ∈ s, 1 / 2 ^ (j + 1) ≤ QuarticShift.Waves.Xamp H W b) :
  ∑ b ∈ s, QuarticShift.Waves.mass H W b ≤ 2 ^ 62 / 2 ^ j
```

- `QuarticShift.Waves.massLe` · line 3927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massLe {H W b : ℕ} (hH : 0 < H) : QuarticShift.Waves.mass H W b ≤ QuarticShift.Waves.Xamp H W b ^ 2
```

- `QuarticShift.Waves.massTail` · line 3935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massTail {H W : ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) (j : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range W)
  (hx : ∀ b ∈ s, QuarticShift.Waves.Xamp H W b ≤ 1 / 2 ^ j) : ∑ b ∈ s, QuarticShift.Waves.mass H W b ≤ 2 ^ 63 / 2 ^ j
```

- `QuarticShift.Waves.massTotal` · line 3968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.massTotal {H W : ℕ} (hH : 0 < H) (hW : W = 8 * H ^ 4) :
  ∑ b ∈ Finset.range W, QuarticShift.Waves.mass H W b ≤ 2 ^ 63
```

- `QuarticShift.Waves.phaseSmall` · line 3979 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseSmall {t H W b j : ℕ} (hH : QuarticShift.Waves.rad j < H)
  (ht : QuarticShift.Waves.ShiftOK H j t) (hb : 1 / 2 ^ j ≤ QuarticShift.Waves.Xamp H W b) :
  ‖QuarticShift.Waves.phase (↑t * QuarticShift.Waves.freq W b) - 1‖ ≤ 1 / 2 ^ j
```

- `QuarticShift.Waves.shiftBound` · line 4002 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.shiftBound {H W j t : ℕ} (hH : QuarticShift.Waves.rad j < H) (hW : W = 8 * H ^ 4)
  (ht : QuarticShift.Waves.ShiftOK H j t) : ∑ b ∈ Finset.range W, QuarticShift.Waves.shiftCost H W t b ≤ 2 ^ 66 / 2 ^ j
```

- `QuarticShift.Waves.phaseScale` · line 4032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.phaseScale (x : ℝ) (n : ℕ) : QuarticShift.Waves.phase (↑n * x) = QuarticShift.Waves.phase x ^ n
```

- `QuarticShift.Waves.nontrivial` · line 4039 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.nontrivial {x : ℝ} (hx : -1 < x) (hx' : x < 1) (hx0 : x ≠ 0) : QuarticShift.Waves.phase x ≠ 1
```

- `QuarticShift.Waves.gridChar` · line 4050 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.gridChar {W i j : ℕ} (hi : i < W) (hj : j < W) :
  ∑ b ∈ Finset.range W, QuarticShift.Waves.phase ((↑i - ↑j) * QuarticShift.Waves.freq W b) = if i = j then ↑W else 0
```

- `QuarticShift.Waves.specParseval` · line 4077 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.specParseval {s : Finset ℕ} {W : ℕ} (hs : s ⊆ Finset.range W) :
  ∑ b ∈ Finset.range W, ‖QuarticShift.Waves.spec s W b‖ ^ 2 = ↑W * ↑s.card
```

- `QuarticShift.Waves.seriesFactor` · line 4102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.seriesFactor (H W b : ℕ) :
  QuarticShift.Waves.series H W b =
    QuarticShift.Waves.wave (fun i => QuarticShift.Waves.freq W b * ↑i ^ 4) H *
        QuarticShift.Waves.wave
          (fun i => 1 * QuarticShift.Waves.freq W b * ↑i ^ 2 + 0 * QuarticShift.Waves.freq W b * ↑i) (H ^ 2) *
      QuarticShift.Waves.wave (fun i => 2 * QuarticShift.Waves.freq W b * ↑i ^ 2 + 1 * QuarticShift.Waves.freq W b * ↑i)
        (H ^ 2)
```

- `QuarticShift.Waves.seriesNorm` · line 4120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.seriesNorm {H : ℕ} (hH : 0 < H) (W b : ℕ) :
  ‖QuarticShift.Waves.series H W b‖ ^ 2 = ↑H ^ 10 * QuarticShift.Waves.mass H W b
```

- `QuarticShift.Waves.valueBound` · line 4127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.valueBound {H : ℕ} {p : ℕ × ℕ × ℕ} (h : p ∈ QuarticShift.Waves.triples H) :
  QuarticShift.Waves.value p < 5 * H ^ 4
```

- `QuarticShift.Waves.visitsEq` · line 4142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsEq {s : Finset ℕ} {H W t : ℕ} (hW : W = 8 * H ^ 4) (ht : t ≤ H ^ 4) (hs : s ⊆ Finset.range W) :
  ↑(QuarticShift.Waves.visits H t s) * ↑W =
    ∑ b ∈ Finset.range W,
      QuarticShift.Waves.phase (↑t * QuarticShift.Waves.freq W b) * QuarticShift.Waves.series H W b *
        (starRingEnd ℂ) (QuarticShift.Waves.spec s W b)
```

- `QuarticShift.Waves.visitsDiff` · line 4171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsDiff {s : Finset ℕ} {H W t : ℕ} (hW : W = 8 * H ^ 4) (ht : t ≤ H ^ 4)
  (hs : s ⊆ Finset.range W) :
  (↑(QuarticShift.Waves.visits H t s) - ↑(QuarticShift.Waves.visits H 0 s)) * ↑W =
    ∑ b ∈ Finset.range W,
      (QuarticShift.Waves.phase (↑t * QuarticShift.Waves.freq W b) - 1) * QuarticShift.Waves.series H W b *
        (starRingEnd ℂ) (QuarticShift.Waves.spec s W b)
```

- `QuarticShift.Waves.shiftSize` · line 4180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.shiftSize {H j t : ℕ} (ht : QuarticShift.Waves.ShiftOK H j t) : t ≤ H ^ 4
```

- `QuarticShift.Waves.visitsBound` · line 4183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Waves.visitsBound {s : Finset ℕ} {H W j t : ℕ} (hH : QuarticShift.Waves.rad j < H) (hW : W = 8 * H ^ 4)
  (ht : QuarticShift.Waves.ShiftOK H j t) (hs : s ⊆ Finset.range W) :
  (↑(QuarticShift.Waves.visits H t s) - ↑(QuarticShift.Waves.visits H 0 s)) ^ 2 ≤ ↑H ^ 10 * (2 ^ 66 / 2 ^ j)
```

- `QuarticShift.Counts.coordBound` · line 4228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.coordBound {a : ℤ} {m : ℕ} (h : a ^ 2 ≤ ↑m) : a ∈ Finset.Icc (-↑m) ↑m
```

- `QuarticShift.Counts.memPts` · line 4241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPts {d m : ℕ} (hd : 0 < d) {z : QuarticShift.Counts.Pt} :
  z ∈ QuarticShift.Counts.pts d m ↔ z.1 ^ 2 + ↑d * z.2 ^ 2 = ↑m
```

- `QuarticShift.Counts.rotNorm` · line 4253 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotNorm {d p : ℕ} {u v : ℤ} (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (z : QuarticShift.Counts.Pt) :
  (QuarticShift.Counts.rot d u v z).1 ^ 2 + ↑d * (QuarticShift.Counts.rot d u v z).2 ^ 2 = ↑p * (z.1 ^ 2 + ↑d * z.2 ^ 2)
```

- `QuarticShift.Counts.rotRot` · line 4257 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotRot {d p : ℕ} {u v : ℤ} (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (z : QuarticShift.Counts.Pt) :
  QuarticShift.Counts.rot d u (-v) (QuarticShift.Counts.rot d u v z) = QuarticShift.Counts.dil p z
```

- `QuarticShift.Counts.dilInj` · line 4261 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.dilInj {p : ℕ} (hp : 0 < p) : Function.Injective (QuarticShift.Counts.dil p)
```

- `QuarticShift.Counts.rotInj` · line 4267 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotInj {d p : ℕ} {u v : ℤ} (hp : 0 < p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p) :
  Function.Injective (QuarticShift.Counts.rot d u v)
```

- `QuarticShift.Counts.unscale` · line 4273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.unscale {d p m : ℕ} {z : QuarticShift.Counts.Pt} (hd : 0 < d) (hp : 0 < p)
  (hz : z ∈ QuarticShift.Counts.pts d (p * m)) (h : ↑p ∣ z.1 ∧ ↑p ∣ z.2) :
  ∃ k, m = p * k ∧ z ∈ Finset.image (QuarticShift.Counts.dil p) (QuarticShift.Counts.pts d k)
```

- `QuarticShift.Counts.memRot` · line 4287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memRot {d p m : ℕ} {u v : ℤ} (hd : 0 < d) (hp : 0 < p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p)
  {z : QuarticShift.Counts.Pt} :
  z ∈ Finset.image (QuarticShift.Counts.rot d u v) (QuarticShift.Counts.pts d m) ↔
    z ∈ QuarticShift.Counts.pts d (p * m) ∧
      ↑p ∣ (QuarticShift.Counts.rot d u (-v) z).1 ∧ ↑p ∣ (QuarticShift.Counts.rot d u (-v) z).2
```

- `QuarticShift.Counts.splitData` · line 4309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.splitData {d p : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hr : IsSquare (-↑d)) : ∃ u v, u ^ 2 + ↑d * v ^ 2 = ↑p ∧ ↑u ≠ 0
```

- `QuarticShift.Counts.redEq` · line 4326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.redEq {d p m : ℕ} {z : QuarticShift.Counts.Pt} (hd : 0 < d)
  (hz : z ∈ QuarticShift.Counts.pts d (p * m)) : ↑z.1 ^ 2 + ↑d * ↑z.2 ^ 2 = 0
```

- `QuarticShift.Counts.preimage` · line 4332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.preimage {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p) (hu : ↑u ≠ 0)
  (z : QuarticShift.Counts.Pt) (he : ↑u * ↑z.1 + ↑d * ↑v * ↑z.2 = 0) :
  QuarticShift.Counts.divBoth p (QuarticShift.Counts.rot d u (-v) z)
```

- `QuarticShift.Counts.unionRot` · line 4346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.unionRot {d p : ℕ} {u v : ℤ} (hd : 0 < d) (hp : Nat.Prime p) (h : u ^ 2 + ↑d * v ^ 2 = ↑p)
  (hu : ↑u ≠ 0) (m : ℕ) :
  Finset.image (QuarticShift.Counts.rot d u v) (QuarticShift.Counts.pts d m) ∪
      Finset.image (QuarticShift.Counts.rot d u (-v)) (QuarticShift.Counts.pts d m) =
    QuarticShift.Counts.pts d (p * m)
```

- `QuarticShift.Counts.rotBoth` · line 4366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotBoth {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (ho : p ≠ 2) (hu : ↑u ≠ 0)
  (z : QuarticShift.Counts.Pt) :
  QuarticShift.Counts.divBoth p (QuarticShift.Counts.rot d u (-v) z) ∧
      QuarticShift.Counts.divBoth p (QuarticShift.Counts.rot d u (- -v) z) ↔
    QuarticShift.Counts.divBoth p z
```

- `QuarticShift.Counts.commonEmpty` · line 4388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.commonEmpty {d p m : ℕ} (hd : 0 < d) (hp : 0 < p) (h : ¬p ∣ m) :
  (QuarticShift.Counts.common d p m).card = 0
```

- `QuarticShift.Counts.commonCard` · line 4397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.commonCard {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (m : ℕ) :
  (QuarticShift.Counts.common d p (p * m)).card = QuarticShift.Counts.C d m
```

- `QuarticShift.Counts.splitRec` · line 4414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.splitRec {d p : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hr : IsSquare (-↑d)) (m : ℕ) :
  QuarticShift.Counts.C d (p * m) + (QuarticShift.Counts.common d p m).card = 2 * QuarticShift.Counts.C d m
```

- `QuarticShift.Counts.inertRec` · line 4431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.inertRec {d p : ℕ} (hd : 0 < d) (hp : Nat.Prime p) (hr : ¬IsSquare (-↑d)) (m : ℕ) :
  QuarticShift.Counts.C d (p * m) = (QuarticShift.Counts.common d p m).card
```

- `QuarticShift.Counts.primePart` · line 4455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primePart {d p b : ℕ} (hd : d = 2 ∨ d = 3) (hp : Nat.Prime p) (ho : p ≠ 2) (hpd : ¬p ∣ d)
  (hb : ¬p ∣ b) (e : ℕ) :
  QuarticShift.Counts.C d (p ^ e * b) = QuarticShift.Counts.factor d p e * QuarticShift.Counts.C d b
```

- `QuarticShift.Counts.removeFactor` · line 4480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.removeFactor {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hdiv : p ∣ m) (d : ℕ) :
  QuarticShift.Counts.mult d m =
    QuarticShift.Counts.factor d p (m.factorization p) * QuarticShift.Counts.mult d (m / p ^ m.factorization p)
```

- `QuarticShift.Counts.countOne` · line 4501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countOne {d : ℕ} (hd : d = 2 ∨ d = 3) : QuarticShift.Counts.C d 1 = 2
```

- `QuarticShift.Counts.countFormula` · line 4504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countFormula {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) (hc : m.Coprime d) :
  QuarticShift.Counts.C d m = 2 * QuarticShift.Counts.mult d m
```

- `QuarticShift.Counts.signedNorm` · line 4535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.signedNorm {r : ℕ} {z : QuarticShift.Counts.Pt} (h : z ∈ QuarticShift.Counts.pts 2 (8 * r + 1)) :
  8 * r + 1 = z.1.natAbs ^ 2 + 2 * z.2.natAbs ^ 2
```

- `QuarticShift.Counts.characteristic` · line 4542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.characteristic {r : ℕ} {z : QuarticShift.Counts.Pt}
  (h : z ∈ QuarticShift.Counts.pts 2 (8 * r + 1)) :
  z.1.natAbs = 2 * QuarticShift.Counts.index z + 1 ∧
    ∃ k, z.2.natAbs = 2 * k ∧ QuarticShift.Counts.index z * (QuarticShift.Counts.index z + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.signedPoint` · line 4554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.signedPoint {r y k : ℕ} (h : y * (y + 1) / 2 + k ^ 2 = r) :
  (↑(2 * y + 1), ↑(2 * k)) ∈ QuarticShift.Counts.pts 2 (8 * r + 1)
```

- `QuarticShift.Counts.memBase` · line 4562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memBase {r y : ℕ} : y ∈ QuarticShift.Counts.base r ↔ ∃ k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.memSquareY` · line 4572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memSquareY {r y : ℕ} : y ∈ QuarticShift.Counts.squareY r ↔ 0 < y ∧ ∃ k, y * (y + 1) / 2 + k ^ 2 = r
```

- `QuarticShift.Counts.memSigns` · line 4578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memSigns {z : ℤ} {n : ℕ} : z ∈ QuarticShift.Counts.signs n ↔ z.natAbs = n
```

- `QuarticShift.Counts.cardSigns` · line 4582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.cardSigns {n : ℕ} (h : 0 < n) : (QuarticShift.Counts.signs n).card = 2
```

- `QuarticShift.Counts.fiberEq` · line 4587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.fiberEq {r y k : ℕ} (hk : y * (y + 1) / 2 + k ^ 2 = r) :
  QuarticShift.Counts.fiber r y = QuarticShift.Counts.signs (2 * y + 1) ×ˢ QuarticShift.Counts.signs (2 * k)
```

- `QuarticShift.Counts.boundarySize` · line 4608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.boundarySize (r : ℕ) : (QuarticShift.Counts.boundary r).card = QuarticShift.Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.fiberSize` · line 4630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.fiberSize {r y : ℕ} (hy : y ∈ QuarticShift.Counts.base r) :
  ((QuarticShift.Counts.fiber r y).card + if (2 * y + 1) ^ 2 = 8 * r + 1 then 2 else 0) = 4
```

- `QuarticShift.Counts.countBase` · line 4642 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countBase (r : ℕ) :
  2 * (QuarticShift.Counts.base r).card = QuarticShift.Counts.mult 2 (8 * r + 1) + QuarticShift.Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.squareCount` · line 4653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareCount (r : ℕ) :
  2 * (QuarticShift.Counts.squareY r).card + 2 * QuarticShift.Counts.sqTag r =
    QuarticShift.Counts.mult 2 (8 * r + 1) + QuarticShift.Counts.sqTag (8 * r + 1)
```

- `QuarticShift.Counts.modThree` · line 4668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.modThree {r : ℕ} {z : QuarticShift.Counts.Pt} (hz : z ∈ QuarticShift.Counts.pts 3 (6 * r + 1)) :
  z.1 % 3 ≠ 0
```

- `QuarticShift.Counts.orientedCount` · line 4678 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientedCount (r : ℕ) :
  (QuarticShift.Counts.oriented r).card = QuarticShift.Counts.mult 3 (6 * r + 1)
```

- `QuarticShift.Counts.orientedEquiv` · line 4714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientedEquiv {r : ℕ} {z : QuarticShift.Counts.Pt} :
  z ∈ QuarticShift.Counts.pentPts r ↔ QuarticShift.PentOK r (QuarticShift.Counts.u z) (QuarticShift.Counts.v z)
```

- `QuarticShift.Counts.pentSound` · line 4728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentSound {r : ℕ} {z : QuarticShift.Counts.Pt} (hz : z ∈ QuarticShift.Counts.pentPts r) :
  0 < QuarticShift.Counts.pIndex z ∧
    ∃ k, QuarticShift.Counts.pIndex z * (QuarticShift.Counts.pIndex z + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.Counts.recover` · line 4735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.recover {r y k : ℕ} (hy : 0 < y) (h : y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r) :
  ∃ z ∈ QuarticShift.Counts.pentPts r, QuarticShift.Counts.pIndex z = y
```

- `QuarticShift.Counts.memPentY` · line 4757 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPentY {r y : ℕ} :
  y ∈ QuarticShift.Counts.pentY r ↔ 0 < y ∧ ∃ k, y * (y + 1) / 2 + k * (3 * k - 1) / 2 = r
```

- `QuarticShift.Counts.pentInjective` · line 4766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentInjective (r : ℕ) : Set.InjOn QuarticShift.Counts.pIndex ↑(QuarticShift.Counts.pentPts r)
```

- `QuarticShift.Counts.pentCount` · line 4784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentCount (r : ℕ) :
  (QuarticShift.Counts.pentY r).card + (QuarticShift.Counts.missed r).card = QuarticShift.Counts.mult 3 (6 * r + 1)
```

- `QuarticShift.Counts.indexCount` · line 4794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.indexCount (r : ℕ) :
  2 * (QuarticShift.Counts.indices r).card + QuarticShift.Counts.correction r = QuarticShift.Counts.gross r
```

- `QuarticShift.Counts.memIndices` · line 4802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memIndices {x y r : ℕ} : y ∈ QuarticShift.Counts.indices r ↔ P (x ^ 4 + r) x y
```

- `QuarticShift.Counts.memPairs` · line 4815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.memPairs {n x y : ℕ} : (x, y) ∈ QuarticShift.Counts.pairs n ↔ P n x y
```

- `QuarticShift.Counts.countSum` · line 4829 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.countSum (n : ℕ) :
  a n = ∑ x ∈ QuarticShift.Counts.shifts n, (QuarticShift.Counts.indices (n - x ^ 4)).card
```

- `QuarticShift.Counts.exactCount` · line 4843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.exactCount (n : ℕ) :
  2 * a n + ∑ x ∈ QuarticShift.Counts.shifts n, QuarticShift.Counts.correction (n - x ^ 4) =
    ∑ x ∈ QuarticShift.Counts.shifts n, QuarticShift.Counts.gross (n - x ^ 4)
```

- `QuarticShift.Counts.oneIndex` · line 4848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.oneIndex {n x r : ℕ} (he : n = x ^ 4 + r) : (QuarticShift.Counts.indices r).card ≤ a n
```

- `QuarticShift.Counts.sqLimit` · line 4856 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sqLimit {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) :
  QuarticShift.Counts.mult 2 (8 * r + 1) + QuarticShift.Counts.sqTag (8 * r + 1) ≤ 2 + 2 * QuarticShift.Counts.sqTag r
```

- `QuarticShift.Counts.oneIfInert` · line 4864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.oneIfInert {d m p : ℕ} (h : 0 < QuarticShift.Counts.mult d m) (hp : p ∈ m.primeFactors)
  (hi : ¬QuarticShift.Counts.split d p) : Even (m.factorization p)
```

- `QuarticShift.Counts.factorDv` · line 4873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.factorDv {m d p : ℕ} (hp : p ∈ m.primeFactors) (hs : QuarticShift.Counts.split d p) :
  m.factorization p + 1 ∣ QuarticShift.Counts.mult d m
```

- `QuarticShift.Counts.atMostOneSplit` · line 4879 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.atMostOneSplit {m d : ℕ} (h : 0 < QuarticShift.Counts.mult d m)
  (hl : QuarticShift.Counts.mult d m ≤ 2) {p : ℕ} (hp : p ∈ m.primeFactors) (hs : QuarticShift.Counts.split d p) :
  m.factorization p = 1 ∧ ∀ q ∈ m.primeFactors, QuarticShift.Counts.split d q → q = p
```

- `QuarticShift.Counts.allInert` · line 4906 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.allInert {m d : ℕ} (h : 0 < QuarticShift.Counts.mult d m)
  (hi : ∀ p ∈ m.primeFactors, ¬QuarticShift.Counts.split d p) (hm : 0 < m) : QuarticShift.Counts.inertSquare d m
```

- `QuarticShift.Counts.smallMult` · line 4923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.smallMult {d m : ℕ} (hm : 0 < m) (h : 0 < QuarticShift.Counts.mult d m)
  (hl : QuarticShift.Counts.mult d m ≤ 2) :
  QuarticShift.Counts.inertSquare d m ∨
    ∃ p t, Nat.Prime p ∧ QuarticShift.Counts.split d p ∧ m = p * t ∧ QuarticShift.Counts.inertSquare d t
```

- `QuarticShift.Counts.multPos` · line 4947 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.multPos {d m : ℕ} (h : QuarticShift.LocalNorm d m) (hm : 0 < m) : 0 < QuarticShift.Counts.mult d m
```

- `QuarticShift.Counts.onlyShift` · line 4957 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.onlyShift {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) (hr : ¬IsSquare r)
  (hc : QuarticShift.LocalNorm 2 (8 * r + 1)) :
  QuarticShift.Counts.inertSquare 2 (8 * r + 1) ∨
    ∃ p t, Nat.Prime p ∧ QuarticShift.Counts.split 2 p ∧ 8 * r + 1 = p * t ∧ QuarticShift.Counts.inertSquare 2 t
```

- `QuarticShift.Counts.primitiveSquare` · line 4964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primitiveSquare {r : ℕ} (hs : IsSquare r) (p : ℕ) :
  p ∈ (8 * r + 1).primeFactors → QuarticShift.Counts.split 2 p
```

- `QuarticShift.Counts.noInert` · line 4979 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.noInert {d m : ℕ} (hm : 0 < m) (h : QuarticShift.Counts.inertSquare d m)
  (hs : ∀ p ∈ m.primeFactors, QuarticShift.Counts.split d p) : m = 1
```

- `QuarticShift.Counts.squareMiss` · line 4988 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareMiss {r : ℕ} (hr : IsSquare r) (h : (QuarticShift.Counts.squareY r).card = 0) :
  8 * r + 1 = 1 ∨ Nat.Prime (8 * r + 1)
```

- `QuarticShift.Counts.flipInj` · line 5008 · verified · axioms `propext`

```lean
QuarticShift.Counts.flipInj : Function.Injective QuarticShift.Counts.flip
```

- `QuarticShift.Counts.flipMem` · line 5012 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.flipMem {s : ℕ} {z : QuarticShift.Counts.Pt} (hz : z ∈ QuarticShift.Counts.oriented s) :
  QuarticShift.Counts.flip z ∈ QuarticShift.Counts.oriented s
```

- `QuarticShift.Counts.admitIf` · line 5019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.admitIf {r : ℕ} (hn : ¬IsSquare (24 * r + 1)) {z : QuarticShift.Counts.Pt}
  (hz : z ∈ QuarticShift.Counts.oriented r) (hu : 0 ≤ QuarticShift.Counts.u z) : z ∈ QuarticShift.Counts.pentPts r
```

- `QuarticShift.Counts.orientRot` · line 5043 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.orientRot {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) {z : QuarticShift.Counts.Pt} (hz : z ∈ QuarticShift.Counts.oriented s) :
  QuarticShift.Counts.rot 3 c d z ∈ QuarticShift.Counts.oriented r
```

- `QuarticShift.Counts.rotNonneg` · line 5054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rotNonneg {c d : ℤ} (z : QuarticShift.Counts.Pt) (h : 0 ≤ (-c + 3 * d) * z.1) :
  0 ≤ QuarticShift.Counts.u (QuarticShift.Counts.rot 3 c d z) ∨
    0 ≤ QuarticShift.Counts.u (QuarticShift.Counts.rot 3 c d (QuarticShift.Counts.flip z))
```

- `QuarticShift.Counts.coverFour` · line 5064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.coverFour {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) (hd : |c| < 3 * d) (hn : ¬IsSquare (24 * r + 1)) :
  QuarticShift.Counts.mult 3 (6 * s + 1) ≤
    2 * ((QuarticShift.Counts.passed r s c d).card + (QuarticShift.Counts.passed r s c (-d)).card)
```

- `QuarticShift.Counts.passedSub` · line 5092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.passedSub (r s : ℕ) (c d : ℤ) :
  Finset.image (QuarticShift.Counts.rot 3 c d) (QuarticShift.Counts.passed r s c d) ⊆ QuarticShift.Counts.pentPts r
```

- `QuarticShift.Counts.passedBound` · line 5098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.passedBound {f : ℕ} {c d : ℤ} (hf : 0 < f) (h : c ^ 2 + 3 * d ^ 2 = ↑f) (r s : ℕ) :
  (QuarticShift.Counts.passed r s c d).card ≤ (QuarticShift.Counts.pentY r).card
```

- `QuarticShift.Counts.sectorCount` · line 5105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sectorCount {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) (hf : QuarticShift.Sector f)
  (hn : ¬IsSquare (24 * r + 1)) : QuarticShift.Counts.mult 3 (6 * s + 1) ≤ 4 * (QuarticShift.Counts.pentY r).card
```

- `QuarticShift.Counts.sectorUnit` · line 5114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sectorUnit {p : ℕ} (hp : Nat.Prime p) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑p) (hc : c % 3 = 1) :
  ↑c ≠ 0
```

- `QuarticShift.Counts.primeSectorCount` · line 5122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primeSectorCount {r s p : ℕ} (he : 6 * r + 1 = p * (6 * s + 1)) (hp : Nat.Prime p)
  (hf : QuarticShift.Sector p) (hnd : ¬p ∣ 6 * s + 1) (hn : ¬IsSquare (24 * r + 1)) :
  QuarticShift.Counts.mult 3 (6 * s + 1) ≤ 2 * (QuarticShift.Counts.pentY r).card
```

- `QuarticShift.Counts.pentLimit` · line 5149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.pentLimit {n x r : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1) : (QuarticShift.Counts.pentY r).card ≤ 1
```

- `QuarticShift.Counts.primeSectorSingle` · line 5152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.primeSectorSingle {n x r p s : ℕ} (he : n = x ^ 4 + r) (hn : a n ≤ 1)
  (hf : 6 * r + 1 = p * (6 * s + 1)) (hp : Nat.Prime p) (hsec : QuarticShift.Sector p) (hnd : ¬p ∣ 6 * s + 1)
  (hns : ¬IsSquare (24 * r + 1)) (hl : QuarticShift.LocalNorm 3 (6 * s + 1)) :
  QuarticShift.Counts.inertSquare 3 (6 * s + 1) ∨
    ∃ q t, Nat.Prime q ∧ QuarticShift.Counts.split 3 q ∧ 6 * s + 1 = q * t ∧ QuarticShift.Counts.inertSquare 3 t
```

- `QuarticShift.Boundary.slopeEq` · line 5173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.slopeEq {x y a b A c : ℝ} (hx : a ^ 2 + c * x ^ 4 = A) (hy : b ^ 2 + c * y ^ 4 = A)
  (hxy : x < y) :
  (y - x) * QuarticShift.Boundary.slope x y a b = a - b ∧
    (a + b) * QuarticShift.Boundary.slope x y a b = c * QuarticShift.Boundary.h3 x y
```

- `QuarticShift.Boundary.bendEq` · line 5183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.bendEq {x y z a b e c u v : ℝ} (hx : (y - x) * u = a - b) (hy : (z - y) * v = b - e)
  (hu : (a + b) * u = c * QuarticShift.Boundary.h3 x y) (hv : (b + e) * v = c * QuarticShift.Boundary.h3 y z)
  (hxz : x < z) :
  (z - x) * QuarticShift.Boundary.bend x z u v = v - u ∧
    (a + e) * QuarticShift.Boundary.bend x z u v = c * QuarticShift.Boundary.h2 x y z + u * v
```

- `QuarticShift.Boundary.thirdEq` · line 5194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdEq {x y z w a b e f c u v q i j : ℝ} (hx : (y - x) * u = a - b) (hz : (w - z) * q = e - f)
  (hi : (z - x) * i = v - u) (hj : (w - y) * j = q - v) (hi' : (a + e) * i = c * QuarticShift.Boundary.h2 x y z + u * v)
  (hj' : (b + f) * j = c * QuarticShift.Boundary.h2 y z w + v * q) :
  (a + f) * (j - i) = (w - x) * (c * (x + y + z + w) + u * j + i * q)
```

- `QuarticShift.Boundary.slopeBound` · line 5202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.slopeBound {x y a b u t c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ t ^ 32) (ht : 1 ≤ t)
  (ha : t ^ 62 ≤ a) (hb : t ^ 62 ≤ b) (hc : 0 < c) (hc' : c ≤ 24)
  (hu : (a + b) * u = c * QuarticShift.Boundary.h3 x y) : 0 < u ∧ u ≤ 96 * t ^ 34
```

- `QuarticShift.Boundary.bendBound` · line 5222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.bendBound {x y z a e u v i t c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ t ^ 32)
  (ht : 1 ≤ t) (ha : t ^ 62 ≤ a) (he : t ^ 62 ≤ e) (hc : 0 < c) (hc' : c ≤ 24) (hu : 0 < u ∧ u ≤ 96 * t ^ 34)
  (hv : 0 < v ∧ v ≤ 96 * t ^ 34) (hi : (a + e) * i = c * QuarticShift.Boundary.h2 x y z + u * v) :
  0 < i ∧ i ≤ 9360 * t ^ 6
```

- `QuarticShift.Boundary.thirdInt` · line 5255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdInt {x y z w a b e f : ℕ} {u v q i j : ℝ} (hx : (↑y - ↑x) * u = ↑a - ↑b)
  (hy : (↑z - ↑y) * v = ↑b - ↑e) (hz : (↑w - ↑z) * q = ↑e - ↑f) (hi : (↑z - ↑x) * i = v - u)
  (hj : (↑w - ↑y) * j = q - v) : ∃ k, QuarticShift.Boundary.det ↑x ↑y ↑z ↑w * (j - i) = ↑k
```

- `QuarticShift.Boundary.thirdImpossible` · line 5271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.thirdImpossible {x y z w a f c i j u q t : ℝ} (hx : 0 ≤ x) (h1 : x < y) (h2 : y < z) (h3 : z < w)
  (hw : w ≤ t ^ 32) (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (hgap : w - x < t) (ha : t ^ 62 ≤ a) (hf : t ^ 62 ≤ f)
  (hi : 0 < i ∧ i ≤ 9360 * t ^ 6) (hj : 0 < j ∧ j ≤ 9360 * t ^ 6) (hu : 0 < u ∧ u ≤ 96 * t ^ 34)
  (hq : 0 < q ∧ q ≤ 96 * t ^ 34) (he : (a + f) * (j - i) = (w - x) * (c * (x + y + z + w) + u * j + i * q))
  (hInt : ∃ k, QuarticShift.Boundary.det x y z w * (j - i) = ↑k) : False
```

- `QuarticShift.Boundary.fourSmall` · line 5328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.fourSmall {t c A x y z w a b e f : ℕ} (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w ≤ t ^ 32)
  (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (hgap : w < x + t) (ha : t ^ 62 ≤ a) (hb : t ^ 62 ≤ b) (he : t ^ 62 ≤ e)
  (hf : t ^ 62 ≤ f) (hx1 : a ^ 2 + c * x ^ 4 = A) (hy1 : b ^ 2 + c * y ^ 4 = A) (hz1 : e ^ 2 + c * z ^ 4 = A)
  (hw1 : f ^ 2 + c * w ^ 4 = A) : False
```

- `QuarticShift.Boundary.chunk` · line 5363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.chunk {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ x / t = j ∧ t ^ 62 ≤ f x ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ 3
```

- `QuarticShift.Boundary.farEnd` · line 5380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.farEnd {t c A : ℕ} (_ht : 4 ≤ t) (hc : 0 < c) (s : Finset ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, t ^ 31 ≤ x ∧ f x < t ^ 62 ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ t ^ 31
```

- `QuarticShift.Boundary.highCount` · line 5407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.highCount {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ) (f : ℕ → ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ t ^ 62 ≤ f x ∧ f x ^ 2 + c * x ^ 4 = A) : s.card ≤ (t ^ 31 + 1) * 3
```

- `QuarticShift.Boundary.sparse` · line 5427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Boundary.sparse {t c A : ℕ} (ht : 4 ≤ t) (hc : 0 < c) (hc' : c ≤ 24) (s : Finset ℕ)
  (hs : ∀ x ∈ s, x ≤ t ^ 32 ∧ ∃ y, y ^ 2 + c * x ^ 4 = A) : s.card ≤ 6 * t ^ 31
```

- `QuarticShift.Counts.atEdge` · line 5462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.atEdge {r : ℕ} {z : QuarticShift.Counts.Pt}
  (h : z ∈ QuarticShift.Counts.positivePts r \ QuarticShift.Counts.pentPts r) :
  QuarticShift.Counts.v z ^ 2 = 1 ∧ QuarticShift.Counts.u z ^ 2 = 24 * ↑r + 1 ∧ 0 ≤ QuarticShift.Counts.u z
```

- `QuarticShift.Counts.edgeCard` · line 5485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.edgeCard (r : ℕ) :
  (QuarticShift.Counts.positivePts r \ QuarticShift.Counts.pentPts r).card ≤ QuarticShift.Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.positiveBound` · line 5508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.positiveBound (r : ℕ) :
  (QuarticShift.Counts.positivePts r).card ≤ (QuarticShift.Counts.pentY r).card + QuarticShift.Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.rawCover` · line 5517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawCover {r s f : ℕ} (he : 6 * r + 1 = f * (6 * s + 1)) {c d : ℤ} (h : c ^ 2 + 3 * d ^ 2 = ↑f)
  (hc : c % 3 = 1) (hd : |c| < 3 * d) :
  QuarticShift.Counts.mult 3 (6 * s + 1) ≤
    2 * ((QuarticShift.Counts.rawPassed r s c d).card + (QuarticShift.Counts.rawPassed r s c (-d)).card)
```

- `QuarticShift.Counts.rawPassedSub` · line 5545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawPassedSub (r s : ℕ) (c d : ℤ) :
  Finset.image (QuarticShift.Counts.rot 3 c d) (QuarticShift.Counts.rawPassed r s c d) ⊆
    QuarticShift.Counts.positivePts r
```

- `QuarticShift.Counts.rawPassedBound` · line 5551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawPassedBound {f : ℕ} {c d : ℤ} (hf : 0 < f) (h : c ^ 2 + 3 * d ^ 2 = ↑f) (r s : ℕ) :
  (QuarticShift.Counts.rawPassed r s c d).card ≤ (QuarticShift.Counts.positivePts r).card
```

- `QuarticShift.Counts.rawSector` · line 5558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.rawSector {r p : ℕ} (hp : Nat.Prime p) (hf : QuarticShift.Sector p) (hd : p ∣ 6 * r + 1) :
  QuarticShift.Counts.mult 3 (6 * r + 1) ≤
    8 * ((QuarticShift.Counts.pentY r).card + QuarticShift.Counts.sqTag (24 * r + 1))
```

- `QuarticShift.Counts.singleWeight` · line 5590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.singleWeight (r : ℕ) :
  QuarticShift.Counts.weight r ≤
    10 * (QuarticShift.Counts.indices r).card + 2 * QuarticShift.Counts.sqTag r +
      8 * QuarticShift.Counts.sqTag (24 * r + 1)
```

- `QuarticShift.Counts.squareLoss` · line 5602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareLoss {t n c b : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128) (hc : 0 < c) (hc' : c ≤ 24) :
  ∑ x ∈ QuarticShift.Counts.shifts n, QuarticShift.Counts.sqTag (c * (n - x ^ 4) + b) ≤ 6 * t ^ 31
```

- `QuarticShift.Counts.totalBound` · line 5622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.totalBound {t n : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128) :
  QuarticShift.Counts.total n ≤ 10 * a n + 60 * t ^ 31
```

- `QuarticShift.Counts.sufficient` · line 5631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.sufficient {t n : ℕ} (ht : 4 ≤ t) (hn : n ≤ t ^ 128)
  (hl : 60 * t ^ 31 + 10 < QuarticShift.Counts.total n) : 1 < a n
```

- `QuarticShift.Counts.guaranteedLe` · line 5647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.guaranteedLe (r : ℕ) : QuarticShift.Counts.guaranteed r ≤ (QuarticShift.Counts.indices r).card
```

- `QuarticShift.Counts.lowerLe` · line 5662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.lowerLe (n : ℕ) : QuarticShift.Counts.lower n ≤ a n
```

- `QuarticShift.of_arithmetic` · line 5669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.of_arithmetic (h : ∀ (n : ℕ), 1048576 ≤ n → 2 ≤ QuarticShift.Counts.lower n) (n : ℕ) :
  0 < n → (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (OMA.S_oeis_a262944.a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

- `QuarticShift.Counts.squareGuaranteed` · line 5680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.Counts.squareGuaranteed (r : ℕ) : (QuarticShift.Counts.squareY r).card ≤ QuarticShift.Counts.guaranteed r
```

- `QuarticShift.LocalMany.startAt` · line 5698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.startAt {p n x : ℕ} (hp : Nat.Prime p) (hr : QuarticShift.Progressions.Regular p n x) :
  ∃ k v, QuarticShift.Progressions.R x k v ≡ n [MOD p]
```

- `QuarticShift.LocalMany.fixedX` · line 5722 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.fixedX (m n x : ℕ) (hm : 0 < m) (h : QuarticShift.LocalMany.Ready m n x) :
  ∃ k v, QuarticShift.Progressions.R x k v ≡ n [MOD m]
```

- `QuarticShift.LocalMany.unitOfAvoid` · line 5745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.unitOfAvoid {m k : ℕ} (h : ∀ (p : ℕ), Nat.Prime p → p ∣ m → ¬p ∣ k) : IsUnit ↑k
```

- `QuarticShift.LocalMany.readyUnit` · line 5752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.readyUnit {m n x k v : ℕ} (hr : QuarticShift.LocalMany.Ready m n x)
  (h : QuarticShift.Progressions.R x k v ≡ n [MOD m]) : IsUnit ((4 * ↑v + 1) ^ 2 + 8 * ↑k ^ 2)
```

- `QuarticShift.LocalMany.rotation` · line 5773 · verified · axioms `propext`

```lean
QuarticShift.LocalMany.rotation.{u_1} {A : Type u_1} [CommRing A] {k v t : A} (ht : IsUnit (1 + 8 * t ^ 2)) :
  ∃ K V, QuarticShift.LocalMany.RatRotate k v t K V
```

- `QuarticShift.LocalMany.rotateEq` · line 5780 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotateEq.{u_1} {A : Type u_1} [CommRing A] {k v t K V : A} (ht : IsUnit (1 + 8 * t ^ 2))
  (h : QuarticShift.LocalMany.RatRotate k v t K V) : K ^ 2 + 2 * V ^ 2 + V = k ^ 2 + 2 * v ^ 2 + v
```

- `QuarticShift.LocalMany.rotateDot` · line 5789 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotateDot.{u_1} {A : Type u_1} [CommRing A] {k v t K V : A}
  (h : QuarticShift.LocalMany.RatRotate k v t K V) :
  (1 + 8 * t ^ 2) * QuarticShift.LocalMany.dot k v K V = 2 * ((4 * v + 1) ^ 2 + 8 * k ^ 2)
```

- `QuarticShift.LocalMany.rotateDet` · line 5794 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotateDet.{u_1} {A : Type u_1} [CommRing A] {k v t K V : A} (ht : IsUnit (1 + 8 * t ^ 2))
  (h : QuarticShift.LocalMany.RatRotate k v t K V) :
  (4 * v + 1) * K - k * (4 * V + 1) = t * QuarticShift.LocalMany.dot k v K V
```

- `QuarticShift.LocalMany.rotationInj` · line 5799 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rotationInj.{u_1} {A : Type u_1} [CommRing A] {k v t s K V : A}
  (hN : IsUnit ((4 * v + 1) ^ 2 + 8 * k ^ 2)) (ht : IsUnit (1 + 8 * t ^ 2)) (hs : IsUnit (1 + 8 * s ^ 2))
  (h : QuarticShift.LocalMany.RatRotate k v t K V) (h' : QuarticShift.LocalMany.RatRotate k v s K V) : 2 * t = 2 * s
```

- `QuarticShift.LocalMany.countSolutions` · line 5810 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.countSolutions {m n : ℕ} (hm : 0 < m) (s r : Finset ℕ)
  (hx : ∀ x ∈ s, x < m ∧ QuarticShift.LocalMany.Ready m n x) (ht : ∀ t ∈ r, 2 * t < m ∧ IsUnit (1 + 8 * ↑t ^ 2)) :
  s.card * r.card ≤ (QuarticShift.LocalMany.solutions m n).card
```

- `QuarticShift.LocalMany.densityLower` · line 5851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.densityLower {w : ℕ → ℝ} {P : Finset ℕ} (r : ℕ)
  (hs : QuarticShift.Sieve.Correct w (2 ^ 2 ^ r) P) : 1 ≤ 2 ^ (192 * r) * QuarticShift.Sieve.V w P
```

- `QuarticShift.LocalMany.rootCount` · line 5885 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rootCount (n : ℤ) (a c p : ℕ) (hp : Nat.Prime p) :
  (QuarticShift.LocalMany.roots n a c p).card ≤ c
```

- `QuarticShift.LocalMany.rootContains` · line 5891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.rootContains {n : ℤ} {a p i c : ℕ} (hp : Nat.Prime p) (hl : 11 ≤ p) (hc : 0 < c)
  (he : 8 * ↑(a + 105 * i) ^ c = ↑n) : ↑i ∈ QuarticShift.LocalMany.roots n a c p
```

- `QuarticShift.LocalMany.manyAvoid` · line 5911 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.manyAvoid {D U r c : ℕ} (hd : 2 ≤ D) (hD : D ≤ 2 ^ 2 ^ r) (hu : D ^ 800 ≤ U) (hc : 0 < c)
  (hc' : c ≤ 4) (n : ℤ) (a : ℕ) :
  ∃ s,
    U ≤ QuarticShift.LocalMany.loss r * s.card ∧
      ∀ x ∈ s, (∃ i < U, x = a + 105 * i) ∧ ∀ (p : ℕ), Nat.Prime p → 11 ≤ p → p ≤ D → 8 * ↑x ^ c ≠ ↑n
```

- `QuarticShift.LocalMany.baseRegular` · line 5951 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.baseRegular (n : ℕ) :
  ∃ a < 105, ∀ (i p : ℕ), Nat.Prime p → p < 11 → QuarticShift.Progressions.Regular p n (a + 105 * i)
```

- `QuarticShift.LocalMany.lengthBig` · line 5995 · verified · axioms `propext`

```lean
QuarticShift.LocalMany.lengthBig {D : ℕ} (_hd : 0 < D) : D ^ 800 ≤ QuarticShift.LocalMany.length D
```

- `QuarticShift.LocalMany.modulusPos` · line 5998 · verified · axioms `propext`

```lean
QuarticShift.LocalMany.modulusPos {D : ℕ} (hd : 0 < D) : 0 < QuarticShift.LocalMany.modulus D
```

- `QuarticShift.LocalMany.covers` · line 6001 · verified · axioms `propext`

```lean
QuarticShift.LocalMany.covers {D q : ℕ} (hq : 0 < q) (h : q ≤ D) : q ∣ QuarticShift.LocalMany.modulus D
```

- `QuarticShift.LocalMany.boundedPrime` · line 6004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.boundedPrime {p D : ℕ} (hp : Nat.Prime p) (hl : 11 ≤ p)
  (h : p ∣ QuarticShift.LocalMany.modulus D) (hD : 0 < D) : p ≤ D
```

- `QuarticShift.LocalMany.solLower` · line 6014 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.solLower {D r : ℕ} (hd : 2 ≤ D) (hD : D ≤ 2 ^ 2 ^ r) (n : ℕ) :
  QuarticShift.LocalMany.modulus D ^ 2 ≤
    (210 * QuarticShift.LocalMany.loss r) ^ 2 *
      (QuarticShift.LocalMany.solutions (QuarticShift.LocalMany.modulus D) n).card
```

- `QuarticShift.LocalMany.blockLt` · line 6066 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.blockLt {a m i X : ℕ} (ha : a < m) (hi : i < X) : a + m * i < m * X
```

- `QuarticShift.LocalMany.blockEq` · line 6071 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.blockEq {a b m i j : ℕ} (ha : a < m) (hb : b < m) (h : a + m * i = b + m * j) : a = b ∧ i = j
```

- `QuarticShift.LocalMany.scaled` · line 6077 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.scaled {H x k : ℕ} (hx : 4 * x ≤ H) (hk : 4 * k ≤ H ^ 2) : 256 * (x ^ 4 + k ^ 2) ≤ 17 * H ^ 4
```

- `QuarticShift.LocalMany.room` · line 6083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.room {H n x k m L : ℕ} (hn : H ^ 4 ≤ 8 * n) (hn' : n < 2 * H ^ 4) (hx : 4 * x ≤ H)
  (hk : 4 * k ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) :
  ∃ v, m * L ≤ v ∧ v < H ^ 2 ∧ QuarticShift.Progressions.R x k v ≤ n ∧ n < QuarticShift.Progressions.R x k (v + 1)
```

- `QuarticShift.LocalMany.inWindow` · line 6109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.inWindow {H n x k m L v w : ℕ} (h1 : v < H ^ 2) (h2 : QuarticShift.Progressions.R x k v ≤ n)
  (h3 : n < QuarticShift.Progressions.R x k (v + 1)) (hw : w ≤ v) (hw' : v + 1 ≤ w + m * L)
  (hc : QuarticShift.Progressions.R x k w ≡ n [MOD m]) :
  ∃ j < 8 * H ^ 2 * L, QuarticShift.Progressions.R x k w + j * m = n
```

- `QuarticShift.LocalMany.lastWindow` · line 6133 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.lastWindow {M v i : ℕ} (hM : M ≤ v) (hi : i < M) : ∃ w ≤ v, v + 1 ≤ w + M ∧ w % M = i
```

- `QuarticShift.LocalMany.getHit` · line 6145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.getHit {H m L n X K : ℕ} (hn : H ^ 4 ≤ 8 * n) (hn' : n < 2 * H ^ 4) (hx : 4 * (m * X) ≤ H)
  (hk : 4 * (m * K) ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) (p : ℕ × ℕ × ℕ) (hp : p ∈ QuarticShift.LocalMany.solutions m n)
  (i j l : ℕ) (hi : i < X) (hj : j < K) (hl' : l < L) :
  ∃ w, (p.1 + m * i, p.2.1 + m * j, w) ∈ QuarticShift.LocalMany.hits H m L n ∧ w % (m * L) = p.2.2 + m * l
```

- `QuarticShift.LocalMany.hitsLower` · line 6167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.hitsLower {H m L n X K : ℕ} (hn : H ^ 4 ≤ 8 * n) (hn' : n < 2 * H ^ 4) (hx : 4 * (m * X) ≤ H)
  (hk : 4 * (m * K) ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) :
  (QuarticShift.LocalMany.solutions m n).card * (X * (K * L)) ≤ (QuarticShift.LocalMany.hits H m L n).card
```

- `QuarticShift.LocalMany.compareHits` · line 6188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.compareHits (H m L : ℕ) (E : Finset ℕ) :
  ∑ n ∈ E, (QuarticShift.LocalMany.hits H m L n).card ≤
    ∑ j ∈ Finset.range (8 * H ^ 2 * L), QuarticShift.Waves.visits H (j * m) E
```

- `QuarticShift.LocalMany.zeroValues` · line 6203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.zeroValues {H : ℕ} (E : Finset ℕ) :
  QuarticShift.Waves.visits H 0 E ≤ H ^ 3 + ∑ n ∈ E, QuarticShift.Counts.lower n
```

- `QuarticShift.LocalMany.visitsUpper` · line 6254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.visitsUpper {u H t : ℕ} {E : Finset ℕ} (hH : QuarticShift.Waves.rad (2 * u) < H) (hu : 2 ^ u ≤ H)
  (ht : QuarticShift.Waves.ShiftOK H (2 * u) t) (hs : E ⊆ Finset.range (8 * H ^ 4))
  (he : ∀ n ∈ E, 2 ^ u * QuarticShift.Counts.lower n ≤ H) : 2 ^ u * QuarticShift.Waves.visits H t E ≤ 2 ^ 34 * H ^ 5
```

- `QuarticShift.LocalMany.hitWeight` · line 6278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.hitWeight {m H X K L C n : ℕ} (hx : 4 * (m * X) ≤ H) (hk : 4 * (m * K) ≤ H ^ 2)
  (hl : 64 * (m * L) ≤ H ^ 2) (hx' : H ≤ 8 * (m * X)) (hk' : H ^ 2 ≤ 8 * (m * K)) (hn : H ^ 4 ≤ 8 * n)
  (hn' : n < 2 * H ^ 4) (h : m ^ 2 ≤ C ^ 2 * (QuarticShift.LocalMany.solutions m n).card) :
  H ^ 3 * L ≤ 64 * C ^ 2 * (QuarticShift.LocalMany.hits H m L n).card
```

- `QuarticShift.LocalMany.exceptionalBound` · line 6291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.exceptionalBound {H u m L X K C : ℕ} {E : Finset ℕ} (hH : QuarticShift.Waves.rad (2 * u) < H)
  (hu : 2 ^ u ≤ H) (hC : ∀ (n : ℕ), m ^ 2 ≤ C ^ 2 * (QuarticShift.LocalMany.solutions m n).card) (hx : 4 * (m * X) ≤ H)
  (hk : 4 * (m * K) ≤ H ^ 2) (hl : 64 * (m * L) ≤ H ^ 2) (hx' : H ≤ 8 * (m * X)) (hk' : H ^ 2 ≤ 8 * (m * K))
  (hL : 0 < L) (ht : ∀ j < 8 * H ^ 2 * L, QuarticShift.Waves.ShiftOK H (2 * u) (j * m))
  (hE : ∀ n ∈ E, H ^ 4 ≤ 8 * n ∧ n < 2 * H ^ 4 ∧ 2 ^ u * QuarticShift.Counts.lower n ≤ H) :
  2 ^ u * E.card ≤ 2 ^ 43 * C ^ 2 * H ^ 4
```

- `QuarticShift.LocalMany.blocks` · line 6319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.blocks {m H : ℕ} (hm : 0 < m) (h : 4 * m ≤ H) : ∃ X, 4 * (m * X) ≤ H ∧ H ≤ 8 * (m * X)
```

- `QuarticShift.LocalMany.windowSize` · line 6327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.windowSize {H m j : ℕ} (hm : 0 < m) (h : 64 * m * QuarticShift.Waves.rad j * 2 ^ j ≤ H ^ 2)
  (hd : ∀ (q : ℕ), 0 < q → q ≤ QuarticShift.Waves.rad j → q ∣ m) :
  ∃ L, 0 < L ∧ 64 * (m * L) ≤ H ^ 2 ∧ ∀ i < 8 * H ^ 2 * L, QuarticShift.Waves.ShiftOK H j (i * m)
```

- `QuarticShift.LocalMany.chooseScale` · line 6346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.chooseScale (B : ℕ) :
  ∃ u r, QuarticShift.Waves.rad (2 * u) ≤ 2 ^ 2 ^ r ∧ B * (2 ^ 43 * (210 * QuarticShift.LocalMany.loss r) ^ 2) ≤ 2 ^ u
```

- `QuarticShift.LocalMany.thinBand` · line 6370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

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

- `QuarticShift.LocalMany.excMono` · line 6405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.excMono {D N M : ℕ} (hn : N ≤ M) :
  QuarticShift.LocalMany.exceptional D N ⊆ QuarticShift.LocalMany.exceptional D M
```

- `QuarticShift.LocalMany.excSmall` · line 6408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.excSmall (D N : ℕ) : (QuarticShift.LocalMany.exceptional D N).card ≤ N
```

- `QuarticShift.LocalMany.prefixBounded` · line 6413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.prefixBounded (B : ℕ) :
  ∃ D C,
    0 < D ∧
      ∀ (k : ℕ),
        B * (QuarticShift.LocalMany.exceptional D (QuarticShift.LocalMany.limitBox k)).card ≤
          QuarticShift.LocalMany.limitBox k + C
```

- `QuarticShift.LocalMany.limitCover` · line 6441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.limitCover {N : ℕ} (hN : 2 ≤ N) :
  ∃ k, N ≤ QuarticShift.LocalMany.limitBox k ∧ QuarticShift.LocalMany.limitBox k ≤ 16 * N
```

- `QuarticShift.LocalMany.lowerGrowth` · line 6456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.lowerGrowth (B : ℕ) :
  ∃ D N, 0 < D ∧ ∀ (X : ℕ), N ≤ X → B * (QuarticShift.LocalMany.exceptional D X).card ≤ X
```

- `QuarticShift.LocalMany.growth` · line 6467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.growth (B : ℕ) :
  ∃ D N,
    0 < D ∧
      ∀ (X : ℕ),
        N ≤ X → B * {n ∈ Finset.range X | OMA.S_oeis_a262944.a n ≤ 1 ∨ D * OMA.S_oeis_a262944.a n ^ 4 ≤ n}.card ≤ X
```

- `QuarticShift.LocalMany.densityZero` · line 6477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.LocalMany.densityZero (B : ℕ) :
  ∃ N, ∀ (X : ℕ), N ≤ X → B * {n ∈ Finset.range X | OMA.S_oeis_a262944.a n ≤ 1}.card ≤ X
```

- `QuarticShift.candidateOfSmall` · line 6496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.candidateOfSmall {n : ℕ} (hn : 1048576 ≤ n) (ha : a n ≤ 1) : QuarticShift.Candidate n
```

- `QuarticShift.rare` · line 6500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.rare (B : ℕ) : ∃ N, ∀ (X : ℕ), N ≤ X → B * (Finset.filter QuarticShift.Candidate (Finset.range X)).card ≤ X
```

- `QuarticShift.exactReduction` · line 6512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.exactReduction :
  (∀ (n : ℕ),
      0 < n →
        (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (OMA.S_oeis_a262944.a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})) ↔
    QuarticShift.Remaining
```

- `QuarticShift.of_cover` · line 6537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticShift.of_cover (ht : QuarticShift.TailCover) (n : ℕ) :
  0 < n → (0 < n → 0 < OMA.S_oeis_a262944.a n) ∧ (OMA.S_oeis_a262944.a n = 1 → n ∈ {1, 9, 63, 69, 489, 714, 1089})
```

### [`sprobe.lean`](lean/unverified/sprobe.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`st.lean`](lean/unverified/st.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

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

### [`st2.lean`](lean/unverified/st2.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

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

> unknown module prefix 'Plausible'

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

> unknown module prefix 'Plausible'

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

### [`test.lean`](lean/unverified/test.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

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
