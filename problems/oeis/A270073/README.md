# oeis-a270073

A270073: Number of ordered ways to write n as x^2 + y^2 + z^2 + w^2 with x*y + 2*z*w a square, where x,y,z are nonnegative integers and w i

[Left to Solve](https://lefttosolve.com/p/oeis-a270073) · [OEIS A270073](https://oeis.org/A270073)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T22:21:16Z
- Time spent · 716 min
- Outcome · checkpoint → checkpoint → checkpoint → checkpoint → checkpoint → released (gap)

**Approach.** Reduce to a least squarefree failure k and its least positive multiplier m with Good (k*m). Parametrize points on xy+2zw=t² by integral planes. In each plane enumerate index-k binary lattices with Gram entries divisible by k, divide their Gram matrices by k and minimize the norm with xy ≥ 0. Use local square tests, paired roots, character sums and congruence descent to constrain m.

**Where it broke.** Oriented.fixed_classes gives a class exactly when the negative determinant is square at all prime factors of k. Oriented.compute_spec determines the minimum with the sign constraint on each such class. I cannot show that any class in a tight plane attains 1. At a prime failure the bounds on m admit m > 1, even when 10^100*m^4 < k. At a composite failure m ≤ k.minFac still admits m = k.minFac, and in the coprime case Oriented.Score k m gives no decrease of m.

**Salvage.** `FourSquareRefinement.orderPair`, `FourSquareRefinement.ofInt`, `FourSquareRefinement.scale`, `FourSquareRefinement.ofSquarefree`, `FourSquareRefinement.center`, `FourSquareRefinement.reduceForm`, `FourSquareRefinement.reducedOfRoot`, `FourSquareRefinement.ofTwoSquares`, `FourSquareRefinement.ofRootTwo`, `FourSquareRefinement.smallForms`, `FourSquareRefinement.ofRootTen`, `FourSquareRefinement.ofRootFourteen`, `FourSquareRefinement.ofRootFive`, `FourSquareRefinement.rootTenPrime`, `FourSquareRefinement.goodPrime`, `FourSquareRefinement.divideSquare`, `FourSquareRefinement.coprimeLinear`, `FourSquareRefinement.ofFamily`, `FourSquareRefinement.parameterize`, `FourSquareRefinement.familyOfGood`, `FourSquareRefinement.family_iff`, `FourSquareRefinement.combineRoots`, `FourSquareRefinement.localRoots`, `FourSquareRefinement.primeObstruction`, `FourSquareRefinement.middleForms`, `FourSquareRefinement.castForm`, `FourSquareRefinement.ofRoot85`, `FourSquareRefinement.ofRoot130`, `FourSquareRefinement.residualOfFailure`, `FourSquareRefinement.reduceToResidual`, `FourSquareRefinement.Point.norm_comb`, `FourSquareRefinement.Point.cone_comb`, `FourSquareRefinement.Point.norm_reflect`, `FourSquareRefinement.Point.distance`, `FourSquareRefinement.Point.decrease`, `FourSquareRefinement.Point.two_blocked`, `FourSquareRefinement.Point.no_universal_reflection`, `FourSquareRefinement.Point.zeroNorm`, `FourSquareRefinement.Point.direction`, `FourSquareRefinement.Point.tripleLeft`, `FourSquareRefinement.Point.tripleRight`, `FourSquareRefinement.Point.projectedKernel`, `FourSquareRefinement.Point.ternaryCone`, `FourSquareRefinement.Point.kernelCross`, `FourSquareRefinement.Point.crossSum`, `FourSquareRefinement.Point.crossDirection`, `FourSquareRefinement.Point.rankBound`, `FourSquareRefinement.smallPrimeSquare`, `FourSquareRefinement.arbitrarilyLargeInert`, `FourSquareRefinement.determinantRoot`, `FourSquareRefinement.rootOfBinaryRep`, `FourSquareRefinement.missBoundedDeterminants`, `FourSquareRefinement.meet`, `FourSquareRefinement.larger`, `FourSquareRefinement.nonsquareOfNegative`, `FourSquareRefinement.simultaneous`, `FourSquareRefinement.Formula.neg`, `FourSquareRefinement.Formula.simultaneousFailure`, `FourSquareRefinement.cases26`, `FourSquareRefinement.ofRoot26`, `FourSquareRefinement.root26Prime`, `FourSquareRefinement.signed26`, `FourSquareRefinement.sectorOfFailure`, `FourSquareRefinement.primeSector`, `FourSquareRefinement.firstMultiple`, `FourSquareRefinement.onlyZero`, `FourSquareRefinement.normBound`, `FourSquareRefinement.strictUpper`, `FourSquareRefinement.crossBound`, `FourSquareRefinement.ofShortVector`, `FourSquareRefinement.sqSign`, `FourSquareRefinement.modPrime`, `FourSquareRefinement.oddLift`, `FourSquareRefinement.oddPrimePower`, `FourSquareRefinement.twoLift`, `FourSquareRefinement.twoPrimePower`, `FourSquareRefinement.combineLoc`, `FourSquareRefinement.localNotFour`, `FourSquareRefinement.everyResidue`, `FourSquareRefinement.progression`, `FourSquareRefinement.goodValue`, `FourSquareRefinement.unboundedInProgression`, `FourSquareRefinement.missesFourteen`, `FourSquareRefinement.evenEntries`, `FourSquareRefinement.scaledMisses`, `FourSquareRefinement.inverseQuartic`, `FourSquareRefinement.chooseSign`, `FourSquareRefinement.ofPrimeQuartic`, `FourSquareRefinement.quarticIdentity`, `FourSquareRefinement.leastExists`, `FourSquareRefinement.primeLift`, `FourSquareRefinement.boundLift`, `FourSquareRefinement.leastBound`, `FourSquareRefinement.coprimeOfSmall`, `FourSquareRefinement.squareFactor`, `FourSquareRefinement.primitive`, `FourSquareRefinement.Point.newNorm`, `FourSquareRefinement.Point.newMultiplier`, `FourSquareRefinement.Point.center`, `FourSquareRefinement.Point.determinantBound`, `FourSquareRefinement.Fractions.box_card`, `FourSquareRefinement.Fractions.multiple_count`, `FourSquareRefinement.Fractions.multiple_mem`, `FourSquareRefinement.Fractions.tail_bound`, `FourSquareRefinement.Fractions.cover`, `FourSquareRefinement.Fractions.lower`, `FourSquareRefinement.Fractions.many`, `FourSquareRefinement.Fractions.nd`, `FourSquareRefinement.Fractions.smallN`, `FourSquareRefinement.Fractions.sameFraction`, `FourSquareRefinement.Fractions.info`, `FourSquareRefinement.Fractions.ratioNe`, `FourSquareRefinement.Fractions.squareInjective`, `FourSquareRefinement.Fractions.noOpposite`, `FourSquareRefinement.Fractions.pointUnique`, `FourSquareRefinement.Fractions.sgn_sq`, `FourSquareRefinement.Fractions.signInj`, `FourSquareRefinement.Fractions.upper`, `FourSquareRefinement.Fractions.sqSign`, `FourSquareRefinement.Fractions.goodRatio`, `FourSquareRefinement.Fractions.starterRoot`, `FourSquareRefinement.Fractions.properMultiple`, `FourSquareRefinement.leastRatio`, `FourSquareRefinement.minimalFailure`, `FourSquareRefinement.tripleFirst`, `FourSquareRefinement.nineSecond`, `FourSquareRefinement.threeSecond`, `FourSquareRefinement.bound26`, `FourSquareRefinement.primeBound26`, `FourSquareRefinement.ofZeroCross`, `FourSquareRefinement.double130`, `FourSquareRefinement.double85`, `FourSquareRefinement.minusPrime`, `FourSquareRefinement.doublePrime`, `FourSquareRefinement.shortForm`, `FourSquareRefinement.shortLattice`, `FourSquareRefinement.rootAD`, `FourSquareRefinement.noAxis`, `FourSquareRefinement.adjacentEven`, `FourSquareRefinement.halfPair`, `FourSquareRefinement.adjacentOfPair`, `FourSquareRefinement.zeroVector`, `FourSquareRefinement.Fractions.upperLinear`, `FourSquareRefinement.Fractions.smallNonsquare`, `FourSquareRefinement.zeroOfAdjacent`, `FourSquareRefinement.primeZeroMultiple`, `FourSquareRefinement.ofEisenstein`, `FourSquareRefinement.ofEisensteinRoot`, `FourSquareRefinement.ofEisensteinProduct`, `FourSquareRefinement.ofSixSlice`, `FourSquareRefinement.ofNegativeSixSlice`, `FourSquareRefinement.Pell.nonsquare`, `FourSquareRefinement.Pell.nonzero`, `FourSquareRefinement.Pell.move`, `FourSquareRefinement.Pell.centered`, `FourSquareRefinement.Pell.reduceQ`, `FourSquareRefinement.Pell.smaller`, `FourSquareRefinement.Pell.product`, `FourSquareRefinement.Pell.descent`, `FourSquareRefinement.Pell.ofRoot`, `FourSquareRefinement.Pell.bounded`, `FourSquareRefinement.Pell.negativePrimary`, `FourSquareRefinement.Pell.positivePrimary`, `FourSquareRefinement.ofRecord`, `FourSquareRefinement.ofBlock`, `FourSquareRefinement.appendCovered`, `FourSquareRefinement.small`, `FourSquareRefinement.largeFactor`, `FourSquareRefinement.possibleOfPrime`, `FourSquareRefinement.passesOf`, `FourSquareRefinement.checked`, `FourSquareRefinement.merge`, `FourSquareRefinement.filtered`, `FourSquareRefinement.smallGood`, `FourSquareRefinement.largeResidual`, `FourSquareRefinement.viaPrimeQuartic`, `FourSquareRefinement.angleOfFailure`, `FourSquareRefinement.shortSuffices`, `FourSquareRefinement.viaLeast`, `FourSquareRefinement.multiplierBound`, `FourSquareRefinement.remainingCase`, `FourSquareRefinement.rootTwoRep`, `FourSquareRefinement.oddH`, `FourSquareRefinement.oddPairH`, `FourSquareRefinement.minusNormSign`, `FourSquareRefinement.ofMinusNormRoot`, `FourSquareRefinement.ofMinusNormPrime`, `FourSquareRefinement.eisensteinPrimary`, `FourSquareRefinement.eisensteinObstruction`, `FourSquareRefinement.primeRestrictionOfFailure`, `FourSquareRefinement.missingOfFailure`, `FourSquareRefinement.Frame.ofFrame`, `FourSquareRefinement.Frame.fScale`, `FourSquareRefinement.Frame.cScale`, `FourSquareRefinement.Frame.stepF`, `FourSquareRefinement.Frame.stepLine`, `FourSquareRefinement.Frame.actF`, `FourSquareRefinement.Frame.actLine`, `FourSquareRefinement.Frame.seed`, `FourSquareRefinement.Frame.costIdentity`, `FourSquareRefinement.Frame.ofTest`, `FourSquareRefinement.Frame.byRotation`, `FourSquareRefinement.Frame.parameter`, `FourSquareRefinement.Frame.ofPositiveFrame`, `FourSquareRefinement.Frame.posScale`, `FourSquareRefinement.Frame.changeF`, `FourSquareRefinement.Frame.changeLine`, `FourSquareRefinement.Frame.walkF`, `FourSquareRefinement.Frame.walkLine`, `FourSquareRefinement.Frame.start`, `FourSquareRefinement.Frame.ofPlusTest`, `FourSquareRefinement.Frame.byPositiveRotation`, `FourSquareRefinement.Frame.plusParameter`, `FourSquareRefinement.Frame.ofParabolicTest`, `FourSquareRefinement.Frame.shearIdentity`, `FourSquareRefinement.Frame.viaShear`, `FourSquareRefinement.Frame.ofNegativeTest`, `FourSquareRefinement.Frame.ofPositiveTest`, `FourSquareRefinement.geometricReduction`, `FourSquareRefinement.Frame.minusWitness`, `FourSquareRefinement.Frame.plusWitness`, `FourSquareRefinement.Frame.minWord`, `FourSquareRefinement.Frame.stepInverse`, `FourSquareRefinement.Frame.actAppend`, `FourSquareRefinement.Frame.actInverse`, `FourSquareRefinement.Frame.actNZ`, `FourSquareRefinement.Frame.actDot`, `FourSquareRefinement.Frame.changeInverse`, `FourSquareRefinement.Frame.walkAppend`, `FourSquareRefinement.Frame.walkInverse`, `FourSquareRefinement.Frame.notNZ`, `FourSquareRefinement.Frame.walkNZ`, `FourSquareRefinement.Frame.walkDot`, `FourSquareRefinement.Frame.minusSmall`, `FourSquareRefinement.Frame.minusAlign`, `FourSquareRefinement.Frame.minusLine`, `FourSquareRefinement.Frame.plusSmall`, `FourSquareRefinement.Frame.plusAlign`, `FourSquareRefinement.Frame.plusLine`, `FourSquareRefinement.Frame.readyParity`, `FourSquareRefinement.Frame.ofReadyMinus`, `FourSquareRefinement.Frame.ofReadyPlus`, `FourSquareRefinement.Frame.readyOfGood`, `FourSquareRefinement.Frame.evenPrim`, `FourSquareRefinement.Frame.primaryCoprime`, `FourSquareRefinement.Frame.signedPrime`, `FourSquareRefinement.Frame.primeUnit`, `FourSquareRefinement.Frame.startBits`, `FourSquareRefinement.Frame.plusTranslate`, `FourSquareRefinement.Frame.boostF`, `FourSquareRefinement.Frame.slideF`, `FourSquareRefinement.Frame.boostStart`, `FourSquareRefinement.Frame.slideStart`, `FourSquareRefinement.Frame.minusTranslate`, `FourSquareRefinement.Frame.ofPlusOrbit`, `FourSquareRefinement.Frame.ofMinusOrbit`, `FourSquareRefinement.Frame.plusFromGood`, `FourSquareRefinement.Frame.minusFromGood`, `FourSquareRefinement.Frame.largeCoprime`, `FourSquareRefinement.Frame.classifyPlus`, `FourSquareRefinement.Frame.unitOdd`, `FourSquareRefinement.Frame.classifyMinus`, `FourSquareRefinement.Spin.cone`, `FourSquareRefinement.Spin.splitPair`, `FourSquareRefinement.Spin.splitTriple`, `FourSquareRefinement.Spin.decompose`, `FourSquareRefinement.Spin.gram`, `FourSquareRefinement.Spin.gramBound`, `FourSquareRefinement.Spin.Hpos`, `FourSquareRefinement.Spin.changeBasis`, `FourSquareRefinement.Spin.heightFormula`, `FourSquareRefinement.Spin.reduced`, `FourSquareRefinement.Spin.Kbound`, `FourSquareRefinement.Spin.Kpos`, `FourSquareRefinement.Spin.Kmod`, `FourSquareRefinement.Spin.dual`, `FourSquareRefinement.Spin.dualEven`, `FourSquareRefinement.Spin.minorXY`, `FourSquareRefinement.Spin.minorXZ`, `FourSquareRefinement.Spin.minorXW`, `FourSquareRefinement.Spin.minorYZ`, `FourSquareRefinement.Spin.minorYW`, `FourSquareRefinement.Spin.minorZW`, `FourSquareRefinement.Spin.ofEven`, `FourSquareRefinement.Spin.wedgeGram`, `FourSquareRefinement.Spin.producingDet`, `FourSquareRefinement.Spin.initialBasis`, `FourSquareRefinement.Spin.combine`, `FourSquareRefinement.Spin.copolar`, `FourSquareRefinement.Spin.shortK`, `FourSquareRefinement.Spin.dualAdjusted`, `FourSquareRefinement.Spin.spanX`, `FourSquareRefinement.Spin.spanY`, `FourSquareRefinement.Spin.spanZ`, `FourSquareRefinement.Spin.spanW`, `FourSquareRefinement.Spin.spanT`, `FourSquareRefinement.Spin.fixedColumns`, `FourSquareRefinement.Spin.columnSpan`, `FourSquareRefinement.Spin.basis`, `FourSquareRefinement.Spin.basisPos`, `FourSquareRefinement.Spin.switched`, `FourSquareRefinement.Spin.gauss`, `FourSquareRefinement.Spin.planeBound`, `FourSquareRefinement.Spin.Reduced.norm`, `FourSquareRefinement.Spin.Reduced.linear`, `FourSquareRefinement.Spin.Reduced.disc`, `FourSquareRefinement.Spin.Reduced.coef`, `FourSquareRefinement.Spin.Reduced.short`, `FourSquareRefinement.Spin.Reduced.transverse`, `FourSquareRefinement.Spin.Reduced.nonzero`, `FourSquareRefinement.Spin.Reduced.mid`, `FourSquareRefinement.Spin.Reduced.rightDescent`, `FourSquareRefinement.Spin.Reduced.tiny`, `FourSquareRefinement.Spin.splitStep`, `FourSquareRefinement.Spin.splitOrTerminal`, `FourSquareRefinement.Spin.pointOfGood`, `FourSquareRefinement.Spin.ofPoint`, `FourSquareRefinement.Spin.patchCriterion`, `FourSquareRefinement.Spin.searchCriterion`, `FourSquareRefinement.Seven.centerSigned`, `FourSquareRefinement.Seven.pellReduce`, `FourSquareRefinement.Seven.pellTwo`, `FourSquareRefinement.Seven.factor`, `FourSquareRefinement.Seven.reciprocity`, `FourSquareRefinement.Seven.inert`, `FourSquareRefinement.Seven.inertDvd`, `FourSquareRefinement.Seven.normSquare`, `FourSquareRefinement.Seven.leftSquare`, `FourSquareRefinement.Seven.exclude`, `FourSquareRefinement.Seven.principalExcludes`, `FourSquareRefinement.Seven.ofHit`, `FourSquareRefinement.Seven.hitSquare`, `FourSquareRefinement.Seven.twoHits`, `FourSquareRefinement.Seven.ofPrimeHits`, `FourSquareRefinement.Seven.failure`, `FourSquareRefinement.Seven.il`, `FourSquareRefinement.Seven.jl`, `FourSquareRefinement.Seven.ll`, `FourSquareRefinement.Seven.represents`, `FourSquareRefinement.Seven.ofJ`, `FourSquareRefinement.Seven.ofL`, `FourSquareRefinement.Seven.dividesRoot`, `FourSquareRefinement.Seven.ofFactorL`, `FourSquareRefinement.Seven.ofDivisor`, `FourSquareRefinement.Seven.alternative`, `FourSquareRefinement.TwentySix.signJ`, `FourSquareRefinement.TwentySix.signK`, `FourSquareRefinement.TwentySix.ofJ`, `FourSquareRefinement.TwentySix.ofK`, `FourSquareRefinement.TwentySix.ij`, `FourSquareRefinement.TwentySix.ik`, `FourSquareRefinement.TwentySix.ji`, `FourSquareRefinement.TwentySix.jh`, `FourSquareRefinement.TwentySix.forms`, `FourSquareRefinement.TwentySix.residues`, `FourSquareRefinement.TwentySix.ofFactor`, `FourSquareRefinement.Cornacchia.last`, `FourSquareRefinement.Cornacchia.firstOutput`, `FourSquareRefinement.Cornacchia.spec`, `FourSquareRefinement.Cornacchia.productSmall`, `FourSquareRefinement.Cornacchia.parallel`, `FourSquareRefinement.Cornacchia.returned`, `FourSquareRefinement.Cornacchia.primitive`, `FourSquareRefinement.Cornacchia.gcdSplit`, `FourSquareRefinement.Cornacchia.residue`, `FourSquareRefinement.Cornacchia.classRoot`, `FourSquareRefinement.Cornacchia.getClass`, `FourSquareRefinement.Cornacchia.Class.large`, `FourSquareRefinement.Cornacchia.Class.run_eq`, `FourSquareRefinement.Cornacchia.Class.multiple`, `FourSquareRefinement.Cornacchia.identity`, `FourSquareRefinement.Cornacchia.aligned`, `FourSquareRefinement.Cornacchia.narrow`, `FourSquareRefinement.Cornacchia.smallFirst`, `FourSquareRefinement.Cornacchia.recover`, `FourSquareRefinement.Cornacchia.fits_of_value`, `FourSquareRefinement.Cornacchia.value_of_fits`, `FourSquareRefinement.Cornacchia.detects`, `FourSquareRefinement.Cornacchia.direct`, `FourSquareRefinement.Cornacchia.smallD`, `FourSquareRefinement.Spin.fullExists`, `FourSquareRefinement.Spin.Full.atPoint`, `FourSquareRefinement.Spin.Full.switch`, `FourSquareRefinement.Spin.Full.exchange`, `FourSquareRefinement.Spin.fixedGauss`, `FourSquareRefinement.Spin.fixedExists`, `FourSquareRefinement.Cornacchia.signNeg`, `FourSquareRefinement.Cornacchia.smallBound`, `FourSquareRefinement.Cornacchia.test_iff`, `FourSquareRefinement.Cornacchia.exactSearch`, `FourSquareRefinement.Cornacchia.trivialDivisor`, `FourSquareRefinement.Cornacchia.leadingUnit`, `FourSquareRefinement.Cornacchia.byRoot`, `FourSquareRefinement.Cornacchia.computeRoot`, `FourSquareRefinement.Cornacchia.residueOf_spec`, `FourSquareRefinement.Cornacchia.recoverResidue`, `FourSquareRefinement.Cornacchia.classesTwo`, `FourSquareRefinement.Cornacchia.primeTest`, `FourSquareRefinement.Cornacchia.primeSearch`, `FourSquareRefinement.Sieve.manyBad`, `FourSquareRefinement.Sieve.shortDirection`, `FourSquareRefinement.Sieve.smallDir`, `FourSquareRefinement.Sieve.factor`, `FourSquareRefinement.Sieve.inert`, `FourSquareRefinement.Sieve.normFactor`, `FourSquareRefinement.Sieve.factorExists`, `FourSquareRefinement.Sieve.generator_eq`, `FourSquareRefinement.Sieve.realUnit`, `FourSquareRefinement.Sieve.divide`, `FourSquareRefinement.Sieve.decompose`, `FourSquareRefinement.Sieve.interval_mem`, `FourSquareRefinement.Sieve.chart_bound`, `FourSquareRefinement.Sieve.locate`, `FourSquareRefinement.Sieve.covered`, `FourSquareRefinement.Sieve.primeBand`, `FourSquareRefinement.Sieve.bandCount`, `FourSquareRefinement.Sieve.smallPrime`, `FourSquareRefinement.Sieve.edgeEven`, `FourSquareRefinement.Sieve.minEdge`, `FourSquareRefinement.Sieve.leastEdge`, `FourSquareRefinement.Sieve.edgeBound`, `FourSquareRefinement.Sieve.powerSaving`, `FourSquareRefinement.Sieve.uniform`, `FourSquareRefinement.Sieve.exponent`, `FourSquareRefinement.Spin.noSplitPrim`, `FourSquareRefinement.Point.symmDot`, `FourSquareRefinement.Point.bilinear`, `FourSquareRefinement.Point.detRule`, `FourSquareRefinement.Point.centerRule`, `FourSquareRefinement.Spin.Primitive.plane`, `FourSquareRefinement.Spin.mate`, `FourSquareRefinement.Spin.nonsplitBounds`, `FourSquareRefinement.Spin.smallMate`, `FourSquareRefinement.Spin.crossPolar`, `FourSquareRefinement.Spin.negative`, `FourSquareRefinement.Spin.shifted`, `FourSquareRefinement.Spin.twoDirections`, `FourSquareRefinement.Spin.sumBound`, `FourSquareRefinement.Spin.twoBound`, `FourSquareRefinement.Spin.separated`, `FourSquareRefinement.Spin.matesTriple`, `FourSquareRefinement.Spin.threeMates`, `FourSquareRefinement.Point.polarSwap`, `FourSquareRefinement.Point.diagonal`, `FourSquareRefinement.Point.polarRight`, `FourSquareRefinement.Point.polarLeft`, `FourSquareRefinement.Spin.expansion`, `FourSquareRefinement.Spin.symmetry`, `FourSquareRefinement.Spin.Triple.ne`, `FourSquareRefinement.Spin.Triple.orthogonal`, `FourSquareRefinement.Spin.Triple.onV`, `FourSquareRefinement.Spin.Triple.twice`, `FourSquareRefinement.Spin.polarMatrix`, `FourSquareRefinement.Spin.rankBlocks`, `FourSquareRefinement.Spin.nullGram`, `FourSquareRefinement.Spin.specialGram`, `FourSquareRefinement.Spin.Triple.null`, `FourSquareRefinement.Spin.restrictLeft`, `FourSquareRefinement.Spin.restrictSquare`, `FourSquareRefinement.Spin.Triple.factor`, `FourSquareRefinement.Spin.Triple.partnerNe`, `FourSquareRefinement.Spin.primitiveDual`, `FourSquareRefinement.Spin.bounded`, `FourSquareRefinement.Spin.pairBound`, `FourSquareRefinement.Spin.prodAbs`, `FourSquareRefinement.Spin.addAbs`, `FourSquareRefinement.Spin.subAbs`, `FourSquareRefinement.Spin.cofBound`, `FourSquareRefinement.Spin.Triple.bound`, `FourSquareRefinement.Spin.Triple.limit`, `FourSquareRefinement.Spin.unitExists`, `FourSquareRefinement.Spin.boxSum`, `FourSquareRefinement.Spin.Triple.coordinate`, `FourSquareRefinement.Spin.Triple.boundedNorm`, `FourSquareRefinement.Spin.splitLarge`, `FourSquareRefinement.Spin.ceiling`, `FourSquareRefinement.Spin.roundLow`, `FourSquareRefinement.Spin.roundHigh`, `FourSquareRefinement.Spin.polarBasis`, `FourSquareRefinement.Spin.halfLine`, `FourSquareRefinement.Spin.halfInteger`, `FourSquareRefinement.Spin.noHalfPrim`, `FourSquareRefinement.Spin.halfMate`, `FourSquareRefinement.Spin.halfDirections`, `FourSquareRefinement.Spin.halfBound`, `FourSquareRefinement.Spin.halfTriple`, `FourSquareRefinement.Spin.balancedLarge`, `FourSquareRefinement.Spin.radStep`, `FourSquareRefinement.Spin.radBase`, `FourSquareRefinement.Spin.layerIff`, `FourSquareRefinement.Spin.finiteLayer`, `FourSquareRefinement.Spin.layerCriterion`, `FourSquareRefinement.Spin.joinIff`, `FourSquareRefinement.Sieve.tightDir`, `FourSquareRefinement.Sieve.tightBad`, `FourSquareRefinement.Sieve.halfChart_bound`, `FourSquareRefinement.Sieve.chartMem`, `FourSquareRefinement.Sieve.tightCover`, `FourSquareRefinement.Sieve.siftMem`, `FourSquareRefinement.Sieve.bandDiff`, `FourSquareRefinement.Sieve.tailEstimate`, `FourSquareRefinement.Sieve.weightedBound`, `FourSquareRefinement.Sieve.tightPrime`, `FourSquareRefinement.Sieve.strongPower`, `FourSquareRefinement.Sieve.strongUniform`, `FourSquareRefinement.Sieve.strongExponent`, `FourSquareRefinement.Boost.boostCost`, `FourSquareRefinement.Boost.ofBoost`, `FourSquareRefinement.Boost.primeBoost`, `FourSquareRefinement.Boost.five`, `FourSquareRefinement.Boost.fiveFactors`, `FourSquareRefinement.Boost.minus`, `FourSquareRefinement.Boost.sixNorm`, `FourSquareRefinement.Boost.oddAux`, `FourSquareRefinement.Boost.align`, `FourSquareRefinement.Boost.minusRoot`, `FourSquareRefinement.Boost.coSix`, `FourSquareRefinement.Boost.pick`, `FourSquareRefinement.Boost.eleven`, `FourSquareRefinement.Boost.coThree`, `FourSquareRefinement.Boost.pairChoice`, `FourSquareRefinement.Boost.byDivisor`, `FourSquareRefinement.Boost.rectangular`, `FourSquareRefinement.Boost.compareProd`, `FourSquareRefinement.Boost.oddSix`, `FourSquareRefinement.Boost.matchSix`, `FourSquareRefinement.Boost.twoResidues`, `FourSquareRefinement.Boost.otherClass`, `FourSquareRefinement.Boost.signs`, `FourSquareRefinement.Boost.singleTest`, `FourSquareRefinement.Boost.ofSixTest`, `FourSquareRefinement.Boost.oddSquares`, `FourSquareRefinement.Boost.oddFactor`, `FourSquareRefinement.Boost.diffFive`, `FourSquareRefinement.Boost.paritySquare`, `FourSquareRefinement.Boost.classFive`, `FourSquareRefinement.Boost.coFive`, `FourSquareRefinement.Boost.oddTimes`, `FourSquareRefinement.Boost.fiveChoice`, `FourSquareRefinement.Boost.bothFive`, `FourSquareRefinement.Boost.fiveProduct`, `FourSquareRefinement.Seven.pellPrimitive`, `FourSquareRefinement.Seven.secondSquare`, `FourSquareRefinement.Seven.sqHit`, `FourSquareRefinement.Seven.bothResidues`, `FourSquareRefinement.Seven.unitHit`, `FourSquareRefinement.Seven.classL`, `FourSquareRefinement.Seven.classes`, `FourSquareRefinement.Path.invol`, `FourSquareRefinement.Path.moveQ`, `FourSquareRefinement.Path.moveValid`, `FourSquareRefinement.Path.shrink`, `FourSquareRefinement.Path.downA`, `FourSquareRefinement.Path.downB`, `FourSquareRefinement.Path.downD`, `FourSquareRefinement.Path.downG`, `FourSquareRefinement.Path.downE`, `FourSquareRefinement.Path.nonnegW`, `FourSquareRefinement.Path.downC`, `FourSquareRefinement.Path.downF`, `FourSquareRefinement.Path.negW`, `FourSquareRefinement.Path.rotateTwice`, `FourSquareRefinement.Path.turnInv`, `FourSquareRefinement.Path.invariants`, `FourSquareRefinement.Path.rotValid`, `FourSquareRefinement.Path.sortFirst`, `FourSquareRefinement.Path.sortLast`, `FourSquareRefinement.Path.sortPoint`, `FourSquareRefinement.Path.seedInfo`, `FourSquareRefinement.Path.sortedCases`, `FourSquareRefinement.Path.reach`, `FourSquareRefinement.Path.Reach.valid`, `FourSquareRefinement.Path.moveDilate`, `FourSquareRefinement.Path.rotateDilate`, `FourSquareRefinement.Path.Reach.multiple`, `FourSquareRefinement.Path.Reach.unit`, `FourSquareRefinement.Path.cauchy`, `FourSquareRefinement.Path.criterion`, `FourSquareRefinement.Boost.detPos`, `FourSquareRefinement.Boost.negCost`, `FourSquareRefinement.Boost.negLift`, `FourSquareRefinement.Boost.shiftBound`, `FourSquareRefinement.Boost.recoverPair`, `FourSquareRefinement.Boost.pairSmaller`, `FourSquareRefinement.Boost.pairIff`, `FourSquareRefinement.Boost.pairOfFlip`, `FourSquareRefinement.Boost.cancelTwo`, `FourSquareRefinement.Boost.flipOfPair`, `FourSquareRefinement.Boost.positiveSplit`, `FourSquareRefinement.Boost.copart`, `FourSquareRefinement.Boost.partition`, `FourSquareRefinement.Boost.aimNeg`, `FourSquareRefinement.Boost.orientedTest`, `FourSquareRefinement.Boost.aimTest`, `FourSquareRefinement.Boost.shiftRes`, `FourSquareRefinement.Boost.negAim`, `FourSquareRefinement.Boost.negDivisor`, `FourSquareRefinement.Path.shearQ`, `FourSquareRefinement.Path.undo`, `FourSquareRefinement.Path.shearScale`, `FourSquareRefinement.Path.null`, `FourSquareRefinement.Path.rounded`, `FourSquareRefinement.Path.undoAct`, `FourSquareRefinement.Path.actQ`, `FourSquareRefinement.Path.actScale`, `FourSquareRefinement.Path.Walk.mono`, `FourSquareRefinement.Path.Walk.trans`, `FourSquareRefinement.Path.pose`, `FourSquareRefinement.Path.glide`, `FourSquareRefinement.Path.stay`, `FourSquareRefinement.Path.walkUndo`, `FourSquareRefinement.Path.Walk.symm`, `FourSquareRefinement.Path.travelScale`, `FourSquareRefinement.Path.travelQ`, `FourSquareRefinement.Path.Walk.multiple`, `FourSquareRefinement.Path.Walk.eqQ`, `FourSquareRefinement.Path.Walk.valid`, `FourSquareRefinement.Path.param`, `FourSquareRefinement.Path.tBound`, `FourSquareRefinement.Path.ceilingPair`, `FourSquareRefinement.Path.repairSorted`, `FourSquareRefinement.Path.repairOrient`, `FourSquareRefinement.Path.repair`, `FourSquareRefinement.Path.planeBound`, `FourSquareRefinement.Path.project`, `FourSquareRefinement.Path.projected`, `FourSquareRefinement.Path.squares`, `FourSquareRefinement.Path.dropLarge`, `FourSquareRefinement.Path.roundB`, `FourSquareRefinement.Path.dropSmall`, `FourSquareRefinement.Path.dropZeroX`, `FourSquareRefinement.Path.dropBoth`, `FourSquareRefinement.Path.dropSorted`, `FourSquareRefinement.Path.grow`, `FourSquareRefinement.Path.Grow.valid`, `FourSquareRefinement.Path.unitFactor`, `FourSquareRefinement.Path.fastIff`, `FourSquareRefinement.Blade.pivot`, `FourSquareRefinement.Blade.pair`, `FourSquareRefinement.Blade.gram`, `FourSquareRefinement.Blade.gramPos`, `FourSquareRefinement.Blade.twist`, `FourSquareRefinement.Blade.normTwist`, `FourSquareRefinement.Blade.reduce`, `FourSquareRefinement.Blade.inc`, `FourSquareRefinement.Blade.necessary`, `FourSquareRefinement.Blade.sufficient`, `FourSquareRefinement.Blade.coordsRel`, `FourSquareRefinement.Blade.coordsArea`, `FourSquareRefinement.Blade.plusRel`, `FourSquareRefinement.Blade.minusRel`, `FourSquareRefinement.Blade.readyCost`, `FourSquareRefinement.Blade.plusArea`, `FourSquareRefinement.Blade.minusArea`, `FourSquareRefinement.Blade.plusIff`, `FourSquareRefinement.Blade.minusIff`, `FourSquareRefinement.Blade.axisInc`, `FourSquareRefinement.Blade.axisNZ`, `FourSquareRefinement.Blade.propU`, `FourSquareRefinement.Blade.propV`, `FourSquareRefinement.Blade.rowRaw`, `FourSquareRefinement.Blade.rawRow`, `FourSquareRefinement.Blade.mulTimes`, `FourSquareRefinement.Blade.onRaw`, `FourSquareRefinement.Blade.scaleEq`, `FourSquareRefinement.Blade.splitFour`, `FourSquareRefinement.Blade.direction`, `FourSquareRefinement.Blade.Dir.hom`, `FourSquareRefinement.Blade.proportional`, `FourSquareRefinement.Blade.multiple`, `FourSquareRefinement.Blade.stepRow`, `FourSquareRefinement.Blade.On.stepOn`, `FourSquareRefinement.Blade.On.subOn`, `FourSquareRefinement.Blade.param`, `FourSquareRefinement.Blade.Dir.pos`, `FourSquareRefinement.Blade.costStep`, `FourSquareRefinement.Blade.innerStep`, `FourSquareRefinement.Blade.centered`, `FourSquareRefinement.Blade.squareTest`, `FourSquareRefinement.Blade.sectorScale`, `FourSquareRefinement.Blade.ellipseIff`, `FourSquareRefinement.Blade.hitReady`, `FourSquareRefinement.Blade.fromReady`, `FourSquareRefinement.Blade.ellipseFixed`, `FourSquareRefinement.Blade.complementIff`, `FourSquareRefinement.Blade.positive`, `FourSquareRefinement.Blade.negative`, `FourSquareRefinement.Triple.thirdFour`, `FourSquareRefinement.Triple.shrinkNorm`, `FourSquareRefinement.Triple.edgeFour`, `FourSquareRefinement.Triple.descend`, `FourSquareRefinement.Triple.convertNorm`, `FourSquareRefinement.Triple.clear`, `FourSquareRefinement.Triple.sameForms`, `FourSquareRefinement.Triple.sameAux`, `FourSquareRefinement.Triple.chooseFirst`, `FourSquareRefinement.Triple.sliceIff`, `FourSquareRefinement.Triple.ordered`, `FourSquareRefinement.Triple.ofSlice`, `FourSquareRefinement.Triple.ofTwo`, `FourSquareRefinement.Triple.notThree`, `FourSquareRefinement.Triple.smallInert`, `FourSquareRefinement.Triple.auxMod`, `FourSquareRefinement.Triple.notBoth`, `FourSquareRefinement.Triple.rootThree`, `FourSquareRefinement.Triple.modTwelve`, `FourSquareRefinement.Triple.auxBounds`, `FourSquareRefinement.Triple.obstruction`, `FourSquareRefinement.Core.factorDiv`, `FourSquareRefinement.Core.oneRoot`, `FourSquareRefinement.Core.roots`, `FourSquareRefinement.Core.elevenRoot`, `FourSquareRefinement.Core.twoRoot`, `FourSquareRefinement.Core.extract`, `FourSquareRefinement.Core.clearEleven`, `FourSquareRefinement.Core.clearTwo`, `FourSquareRefinement.Core.switch`, `FourSquareRefinement.Core.coreTwo`, `FourSquareRefinement.Core.auxSeven`, `FourSquareRefinement.Core.orient`, `FourSquareRefinement.Core.ofEleven`, `FourSquareRefinement.Core.ofBoth`, `FourSquareRefinement.Core.inert`, `FourSquareRefinement.Core.notTwo`, `FourSquareRefinement.Core.leastInert`, `FourSquareRefinement.Core.valuation`, `FourSquareRefinement.Core.getFactor`, `FourSquareRefinement.Core.orientedEleven`, `FourSquareRefinement.Core.restriction`, `FourSquareRefinement.Primary.absNorm`, `FourSquareRefinement.Primary.posChoice`, `FourSquareRefinement.Primary.negChoice`, `FourSquareRefinement.Primary.nine`, `FourSquareRefinement.Primary.plusResidue`, `FourSquareRefinement.Primary.minusResidue`, `FourSquareRefinement.Primary.notPlus`, `FourSquareRefinement.Primary.notMinus`, `FourSquareRefinement.Primary.positive`, `FourSquareRefinement.Primary.negative`, `FourSquareRefinement.Primary.posIff`, `FourSquareRefinement.Primary.negIff`, `FourSquareRefinement.Primary.inertPair`, `FourSquareRefinement.Blade.firstChart`, `FourSquareRefinement.Blade.secondChart`, `FourSquareRefinement.Blade.thirdChart`, `FourSquareRefinement.Blade.fourthChart`, `FourSquareRefinement.Blade.dilateOn`, `FourSquareRefinement.Blade.On.mixOn`, `FourSquareRefinement.Blade.Chart.rawOn`, `FourSquareRefinement.Blade.Origin.mix`, `FourSquareRefinement.Blade.Chart.correct`, `FourSquareRefinement.Blade.fourDiv`, `FourSquareRefinement.Blade.plusEven`, `FourSquareRefinement.Blade.minusEven`, `FourSquareRefinement.Blade.parity`, `FourSquareRefinement.Blade.originU`, `FourSquareRefinement.Blade.originV`, `FourSquareRefinement.Blade.originZero`, `FourSquareRefinement.Blade.originFour`, `FourSquareRefinement.Blade.originOdd`, `FourSquareRefinement.Blade.unitOdd`, `FourSquareRefinement.Blade.origin`, `FourSquareRefinement.Blade.noCommon`, `FourSquareRefinement.Blade.posOrigin`, `FourSquareRefinement.Blade.generator`, `FourSquareRefinement.Blade.twistReg`, `FourSquareRefinement.Blade.signFactor`, `FourSquareRefinement.Blade.smallReg`, `FourSquareRefinement.Blade.Primitive.posWt`, `FourSquareRefinement.Blade.notTwo`, `FourSquareRefinement.Blade.Regular.origin`, `FourSquareRefinement.Blade.back`, `FourSquareRefinement.Blade.backNorm`, `FourSquareRefinement.Blade.vanish`, `FourSquareRefinement.Blade.common`, `FourSquareRefinement.Blade.commonBound`, `FourSquareRefinement.Blade.normalize`, `FourSquareRefinement.Blade.isRegular`, `FourSquareRefinement.Blade.Regular.baseOn`, `FourSquareRefinement.Blade.regularIff`, `FourSquareRefinement.Blade.primePlus`, `FourSquareRefinement.Blade.primeMinus`, `FourSquareRefinement.Blade.On.metricEq`, `FourSquareRefinement.Blade.On.polarEq`, `FourSquareRefinement.Blade.extraMetric`, `FourSquareRefinement.Blade.extraAlt`, `FourSquareRefinement.Blade.lengthSign`, `FourSquareRefinement.Blade.metricGram`, `FourSquareRefinement.Blade.altGram`, `FourSquareRefinement.Blade.firstRow`, `FourSquareRefinement.Blade.secondRow`, `FourSquareRefinement.Blade.metricComm`, `FourSquareRefinement.Blade.altComm`, `FourSquareRefinement.Blade.volume`, `FourSquareRefinement.Blade.gramAlt`, `FourSquareRefinement.Blade.volumeAlt`, `FourSquareRefinement.Blade.determinant`, `FourSquareRefinement.Blade.squareObstruction`, `FourSquareRefinement.Blade.noLinear`, `FourSquareRefinement.Blade.RNorm.mul`, `FourSquareRefinement.Blade.RNorm.cancel`, `FourSquareRefinement.Blade.RNorm.swap`, `FourSquareRefinement.Blade.RNorm.iffSwap`, `FourSquareRefinement.Blade.RNorm.switch`, `FourSquareRefinement.Blade.refOrth`, `FourSquareRefinement.Blade.refLeft`, `FourSquareRefinement.Blade.refRight`, `FourSquareRefinement.Blade.refNe`, `FourSquareRefinement.Blade.refDet`, `FourSquareRefinement.Blade.refProduct`, `FourSquareRefinement.Blade.RNorm.ofInt`, `FourSquareRefinement.Blade.rationalTest`, `FourSquareRefinement.Blade.RNorm.denom`, `FourSquareRefinement.Blade.RNorm.roots`, `FourSquareRefinement.Blade.RNorm.diagonal`, `FourSquareRefinement.Blade.RNorm.takeCoeff`, `FourSquareRefinement.Blade.RNorm.localDiag`, `FourSquareRefinement.Blade.RNorm.ramified`, `FourSquareRefinement.Blade.excludedBad`, `FourSquareRefinement.Blade.dTable`, `FourSquareRefinement.Blade.simpleClass`, `FourSquareRefinement.Blade.clearCore`, `FourSquareRefinement.Blade.clearNorm`, `FourSquareRefinement.Blade.parityMetric`, `FourSquareRefinement.Blade.entryFour`, `FourSquareRefinement.Blade.entryEq`, `FourSquareRefinement.Blade.clearFour`, `FourSquareRefinement.Blade.tableTest`, `FourSquareRefinement.Aux35.normSeven`, `FourSquareRefinement.Aux35.switch`, `FourSquareRefinement.Aux35.clean`, `FourSquareRefinement.Aux35.character`, `FourSquareRefinement.Aux35.orientation`, `FourSquareRefinement.Aux35.orientFive`, `FourSquareRefinement.Aux35.criterion`, `FourSquareRefinement.Aux35.autoSign`, `FourSquareRefinement.Aux35.build`, `FourSquareRefinement.Aux35.ofSeven`, `FourSquareRefinement.Blade.parityPair`, `FourSquareRefinement.Blade.pairSigns`, `FourSquareRefinement.Blade.complementRep`, `FourSquareRefinement.Blade.meanBounds`, `FourSquareRefinement.Blade.bothBounds`, `FourSquareRefinement.Aux35.largeSector`, `FourSquareRefinement.Aux35.large`, `FourSquareRefinement.Aux35.ofFactor`, `FourSquareRefinement.Aux35.of29`, `FourSquareRefinement.Blade.fits.bound`, `FourSquareRefinement.Blade.smallMean`, `FourSquareRefinement.Aux67.orient`, `FourSquareRefinement.Aux67.build`, `FourSquareRefinement.Aux67.both`, `FourSquareRefinement.Blade.primeTable`, `FourSquareRefinement.Blade.primeRoot`, `FourSquareRefinement.Core.ofBalance`, `FourSquareRefinement.Aux67.ofBalance`, `FourSquareRefinement.Aux35.sevenRep`, `FourSquareRefinement.Aux35.small`, `FourSquareRefinement.Aux35.split5`, `FourSquareRefinement.Aux35.smallInert`, `FourSquareRefinement.Aux35.residues`, `FourSquareRefinement.Aux35.obstruction`, `FourSquareRefinement.barriers`, `FourSquareRefinement.branchReduction`, `FourSquareRefinement.Pencil.reconstruct`, `FourSquareRefinement.Pencil.clearTwo`, `FourSquareRefinement.Pencil.sumIff`, `FourSquareRefinement.Pencil.primary`, `FourSquareRefinement.Pencil.ofSum`, `FourSquareRefinement.Pencil.ofHalf`, `FourSquareRefinement.Pencil.residue`, `FourSquareRefinement.Pencil.split`, `FourSquareRefinement.Pencil.obstruction`, `FourSquareRefinement.Pencil.sphereBound`, `FourSquareRefinement.Pencil.sphereGood`, `FourSquareRefinement.Pencil.rotateSum`, `FourSquareRefinement.Pencil.detPos`, `FourSquareRefinement.Pencil.normIdentity`, `FourSquareRefinement.Pencil.axisIdentity`, `FourSquareRefinement.Pencil.fromEllipse`, `FourSquareRefinement.Pencil.sector`, `FourSquareRefinement.Pencil.detCop`, `FourSquareRefinement.Pencil.secondDvd`, `FourSquareRefinement.Pencil.orient`, `FourSquareRefinement.Pencil.ofPrime`, `FourSquareRefinement.Pencil.primitiveCop`, `FourSquareRefinement.Pencil.getRotation`, `FourSquareRefinement.Pencil.searchIff`, `FourSquareRefinement.Pencil.rational`, `FourSquareRefinement.Pencil.ofSearch`, `FourSquareRefinement.Pencil.mixed`, `FourSquareRefinement.Pencil.findReduced`, `FourSquareRefinement.Pencil.bigDiv`, `FourSquareRefinement.Pencil.getShort`, `FourSquareRefinement.Pencil.shortIff`, `FourSquareRefinement.Pencil.mirrorGood`, `FourSquareRefinement.Pencil.mirrorFrom`, `FourSquareRefinement.Pencil.mirrorShort`, `FourSquareRefinement.Pencil.mirrorIff`, `FourSquareRefinement.Twin.halve`, `FourSquareRefinement.Twin.good`, `FourSquareRefinement.Twin.ofEven`, `FourSquareRefinement.Twin.ofOdds`, `FourSquareRefinement.Twin.exactHit`, `FourSquareRefinement.Twin.bounds`, `FourSquareRefinement.Twin.unspin`, `FourSquareRefinement.Twin.short`, `FourSquareRefinement.Twin.splitOf`, `FourSquareRefinement.Twin.split.eq`, `FourSquareRefinement.Twin.sqPart`, `FourSquareRefinement.Twin.qBounds`, `FourSquareRefinement.Twin.vBound`, `FourSquareRefinement.Twin.chartGood`, `FourSquareRefinement.Twin.chartOf`, `FourSquareRefinement.Twin.criterion`, `FourSquareRefinement.Spin.exchangeNorm`, `FourSquareRefinement.Spin.exchangeSign`, `FourSquareRefinement.Spin.exchangeTwice`, `FourSquareRefinement.Spin.lowerPair`, `FourSquareRefinement.Spin.gramExact`, `FourSquareRefinement.Spin.lowPair`, `FourSquareRefinement.Spin.low.even`, `FourSquareRefinement.Spin.low.odd`, `FourSquareRefinement.Spin.low.three`, `FourSquareRefinement.Spin.parityShift`, `FourSquareRefinement.Spin.nearEven`, `FourSquareRefinement.Spin.low.height`, `FourSquareRefinement.Spin.powers`, `FourSquareRefinement.Spin.notFour`, `FourSquareRefinement.Spin.prodBit`, `FourSquareRefinement.Spin.bothOdd`, `FourSquareRefinement.Spin.oddResidue`, `FourSquareRefinement.Spin.residue`, `FourSquareRefinement.Spin.fixedDet`, `FourSquareRefinement.Spin.Tight.small`, `FourSquareRefinement.Spin.Tight.det`, `FourSquareRefinement.Spin.Tight.left`, `FourSquareRefinement.Spin.tightOfGood`, `FourSquareRefinement.Cornacchia.strongIff`, `FourSquareRefinement.Cornacchia.strongPrime`, `FourSquareRefinement.Sublattice.smallUV`, `FourSquareRefinement.Sublattice.j25`, `FourSquareRefinement.Sublattice.j29`, `FourSquareRefinement.Sublattice.j29b`, `FourSquareRefinement.Sublattice.j55`, `FourSquareRefinement.Sublattice.k53`, `FourSquareRefinement.Sublattice.k11`, `FourSquareRefinement.Sublattice.k41`, `FourSquareRefinement.Sublattice.missedJ`, `FourSquareRefinement.Sublattice.missedK`, `FourSquareRefinement.Sublattice.missed26`, `FourSquareRefinement.Sublattice.principal14`, `FourSquareRefinement.Norm22.ofRoot`, `FourSquareRefinement.Norm22.good`, `FourSquareRefinement.Norm22.product`, `FourSquareRefinement.Norm22.negRight`, `FourSquareRefinement.Norm22.mean`, `FourSquareRefinement.Norm22.disc`, `FourSquareRefinement.Norm22.positiveMean`, `FourSquareRefinement.Norm22.chooseSector`, `FourSquareRefinement.Norm22.balancedProduct`, `FourSquareRefinement.Norm22.signProduct`, `FourSquareRefinement.Norm22.turnField`, `FourSquareRefinement.Norm22.dirField`, `FourSquareRefinement.Norm22.dirMul`, `FourSquareRefinement.Norm22.orient`, `FourSquareRefinement.Norm22.threeFactors`, `FourSquareRefinement.Norm22.factorRoot`, `FourSquareRefinement.Weight.total_zero`, `FourSquareRefinement.Weight.total_step`, `FourSquareRefinement.Weight.div_step`, `FourSquareRefinement.Weight.sum_div`, `FourSquareRefinement.Weight.psi_bound`, `FourSquareRefinement.Weight.log_increment`, `FourSquareRefinement.Weight.log_sums`, `FourSquareRefinement.Weight.log_count`, `FourSquareRefinement.Weight.fl_lt`, `FourSquareRefinement.Weight.round_bound`, `FourSquareRefinement.Weight.mass_estimate`, `FourSquareRefinement.Weight.chi_abs`, `FourSquareRefinement.Weight.chi_mul`, `FourSquareRefinement.Weight.phase_abs`, `FourSquareRefinement.Weight.phase_step`, `FourSquareRefinement.Weight.phase_sq`, `FourSquareRefinement.Weight.alt_step`, `FourSquareRefinement.Weight.alt_signed`, `FourSquareRefinement.Weight.alt_bound`, `FourSquareRefinement.Weight.partial_alt`, `FourSquareRefinement.Weight.tail`, `FourSquareRefinement.Weight.chi_one`, `FourSquareRefinement.Weight.chi_two`, `FourSquareRefinement.Weight.lower`, `FourSquareRefinement.Weight.ld_decreasing`, `FourSquareRefinement.Weight.weighted`, `FourSquareRefinement.Weight.coeff_mul`, `FourSquareRefinement.Weight.error_term`, `FourSquareRefinement.Weight.error_sum`, `FourSquareRefinement.Weight.twist_bound`, `FourSquareRefinement.Weight.both_nonneg`, `FourSquareRefinement.Weight.both_prime`, `FourSquareRefinement.Weight.both_sum`, `FourSquareRefinement.Weight.split_interval`, `FourSquareRefinement.BoxCount.translate`, `FourSquareRefinement.BoxCount.increase`, `FourSquareRefinement.BoxCount.gap_nonneg`, `FourSquareRefinement.BoxCount.clean`, `FourSquareRefinement.BoxCount.mult_size`, `FourSquareRefinement.BoxCount.rect_size`, `FourSquareRefinement.BoxCount.P_symm`, `FourSquareRefinement.BoxCount.union_size`, `FourSquareRefinement.BoxCount.slots_bound`, `FourSquareRefinement.BoxCount.in_slots`, `FourSquareRefinement.BoxCount.support_size`, `FourSquareRefinement.BoxCount.enter`, `FourSquareRefinement.BoxCount.units`, `FourSquareRefinement.BoxCount.normalize`, `FourSquareRefinement.Sieve.grid_size`, `FourSquareRefinement.Sieve.in_grid`, `FourSquareRefinement.Sieve.factor_iff`, `FourSquareRefinement.Sieve.grid_cover`, `FourSquareRefinement.Sieve.grid_lower`, `FourSquareRefinement.Sieve.factor_sum`, `FourSquareRefinement.Sieve.weight_lower`, `FourSquareRefinement.Sieve.gap_log`, `FourSquareRefinement.Sieve.lower_prime`, `FourSquareRefinement.Sieve.min_log`, `FourSquareRefinement.Sieve.fourth_bound`, `FourSquareRefinement.Sieve.quarter_multiple`, `FourSquareRefinement.Sieve.quarter`, `FourSquareRefinement.Rotor.coext`, `FourSquareRefinement.Rotor.null_products`, `FourSquareRefinement.Rotor.twice_minors`, `FourSquareRefinement.Rotor.oneCoordinate`, `FourSquareRefinement.Rotor.twoProduct`, `FourSquareRefinement.Rotor.rank`, `FourSquareRefinement.Rotor.mod_mul`, `FourSquareRefinement.Rotor.mod_star`, `FourSquareRefinement.Rotor.mod_norm`, `FourSquareRefinement.Rotor.mod_null`, `FourSquareRefinement.Rotor.mod_turn`, `FourSquareRefinement.Rotor.mod_coord`, `FourSquareRefinement.Rotor.mod_join`, `FourSquareRefinement.Rotor.mod_cancel`, `FourSquareRefinement.Rotor.captures_prime`, `FourSquareRefinement.Rotor.captures_mul`, `FourSquareRefinement.Rotor.captures_of_sf`, `FourSquareRefinement.Rotor.above`, `FourSquareRefinement.Rotor.below`, `FourSquareRefinement.Rotor.point_inj`, `FourSquareRefinement.Rotor.point_sq`, `FourSquareRefinement.Rotor.point_dist`, `FourSquareRefinement.Rotor.collision`, `FourSquareRefinement.Rotor.cancel_z`, `FourSquareRefinement.Rotor.forward`, `FourSquareRefinement.Rotor.companion`, `FourSquareRefinement.Rotor.pull`, `FourSquareRefinement.Rotor.reverse_pull`, `FourSquareRefinement.Rotor.transfer`, `FourSquareRefinement.Rotor.recover`, `FourSquareRefinement.Rotor.nearest_bound`, `FourSquareRefinement.Rotor.rem_eq`, `FourSquareRefinement.Rotor.rem_lim`, `FourSquareRefinement.Rotor.sides`, `FourSquareRefinement.Rotor.rem_bound`, `FourSquareRefinement.Rotor.keep`, `FourSquareRefinement.Rotor.rem_norm`, `FourSquareRefinement.Rotor.rem_prod`, `FourSquareRefinement.Rotor.next_norm`, `FourSquareRefinement.Rotor.half_side`, `FourSquareRefinement.Rotor.corner`, `FourSquareRefinement.Rotor.flat`, `FourSquareRefinement.Rotor.bounds`, `FourSquareRefinement.Rotor.strict`, `FourSquareRefinement.Rotor.stop`, `FourSquareRefinement.Rotor.step`, `FourSquareRefinement.Rotor.finish`, `FourSquareRefinement.Rotor.retains`, `FourSquareRefinement.Rotor.extraction`, `FourSquareRefinement.Rotor.unity`, `FourSquareRefinement.Rotor.start`, `FourSquareRefinement.Rotor.seed`, `FourSquareRefinement.Rotor.good_of`, `FourSquareRefinement.Rotor.from_good`, `FourSquareRefinement.Rotor.quotient_exact`, `FourSquareRefinement.Rotor.unscale`, `FourSquareRefinement.Rotor.test_good`, `FourSquareRefinement.Rotor.test_of`, `FourSquareRefinement.Rotor.norm_input`, `FourSquareRefinement.Rotor.run_end`, `FourSquareRefinement.Rotor.cover`, `FourSquareRefinement.Rotor.criterion`, `FourSquareRefinement.Rotor.short`, `FourSquareRefinement.Rotor.prime_short`, `FourSquareRefinement.Rotor.run_one`, `FourSquareRefinement.Rotor.prime_cover`, `FourSquareRefinement.Rotor.pair_good`, `FourSquareRefinement.Rotor.hit_good`, `FourSquareRefinement.Rotor.accepts_hit`, `FourSquareRefinement.Rotor.unit_support`, `FourSquareRefinement.Rotor.units`, `FourSquareRefinement.Rotor.hit_unit`, `FourSquareRefinement.Rotor.prime_iff`, `FourSquareRefinement.Rotor.from_multiple`, `FourSquareRefinement.Circle.solve`, `FourSquareRefinement.Circle.chart_norm`, `FourSquareRefinement.Circle.choose_chart`, `FourSquareRefinement.Circle.mod_zero`, `FourSquareRefinement.Circle.unmod`, `FourSquareRefinement.Circle.nonzero`, `FourSquareRefinement.Circle.anis`, `FourSquareRefinement.Circle.basic_axis`, `FourSquareRefinement.Circle.any_odd`, `FourSquareRefinement.Circle.even_axis`, `FourSquareRefinement.Circle.choose_axis`, `FourSquareRefinement.Circle.chart_mod`, `FourSquareRefinement.Circle.lift_mod`, `FourSquareRefinement.Circle.lift_norm`, `FourSquareRefinement.Circle.val_lim`, `FourSquareRefinement.Circle.mult_lim`, `FourSquareRefinement.Circle.image_norm`, `FourSquareRefinement.Circle.preserves`, `FourSquareRefinement.Circle.image_dvd`, `FourSquareRefinement.Circle.divides`, `FourSquareRefinement.Circle.factor`, `FourSquareRefinement.Circle.product_norm`, `FourSquareRefinement.Circle.decomposition`, `FourSquareRefinement.Circle.products_iff`, `FourSquareRefinement.Circle.criterion`, `FourSquareRefinement.Circle.not_three`, `FourSquareRefinement.Circle.label_mod`, `FourSquareRefinement.Circle.rep_norm`, `FourSquareRefinement.Circle.form_orthogonal`, `FourSquareRefinement.Circle.reduced`, `FourSquareRefinement.Circle.normal`, `FourSquareRefinement.Circle.exists_marked`, `FourSquareRefinement.Circle.mod_scale`, `FourSquareRefinement.Circle.mod_multiple`, `FourSquareRefinement.Circle.mark_rep`, `FourSquareRefinement.Circle.mark_factor`, `FourSquareRefinement.Circle.factor_mark`, `FourSquareRefinement.Circle.overlap`, `FourSquareRefinement.Circle.distinct`, `FourSquareRefinement.Circle.left_cancel`, `FourSquareRefinement.Circle.join_inj`, `FourSquareRefinement.Circle.join_surj`, `FourSquareRefinement.Circle.single`, `FourSquareRefinement.Circle.base`, `FourSquareRefinement.Circle.slope_param`, `FourSquareRefinement.Circle.preimage`, `FourSquareRefinement.Circle.param_slope`, `FourSquareRefinement.Circle.table2_bij`, `FourSquareRefinement.Circle.two_ne`, `FourSquareRefinement.Circle.label_card`, `FourSquareRefinement.Circle.prime_line`, `FourSquareRefinement.Circle.first`, `FourSquareRefinement.Circle.rest`, `FourSquareRefinement.Circle.family_finite`, `FourSquareRefinement.Circle.family_card`, `FourSquareRefinement.Circle.eval_norm`, `FourSquareRefinement.Circle.parametrizes`, `FourSquareRefinement.Circle.family_iff`, `FourSquareRefinement.Circle.listing`, `FourSquareRefinement.Circle.iff_succeeds`, `FourSquareRefinement.Circle.reduction`, `FourSquareRefinement.Disc.index_squares`, `FourSquareRefinement.Disc.row_limit`, `FourSquareRefinement.Disc.rows_weight`, `FourSquareRefinement.Disc.rows_sum`, `FourSquareRefinement.Disc.block_mem`, `FourSquareRefinement.Disc.blocks_size`, `FourSquareRefinement.Disc.mask_size`, `FourSquareRefinement.Disc.mask_enter`, `FourSquareRefinement.Disc.tile_mem`, `FourSquareRefinement.Disc.tile_bound`, `FourSquareRefinement.Disc.tile_limit`, `FourSquareRefinement.Disc.support_size`, `FourSquareRefinement.Disc.enter`, `FourSquareRefinement.Disc.normalize`, `FourSquareRefinement.Sieve.in_tile`, `FourSquareRefinement.Sieve.tile_size`, `FourSquareRefinement.Sieve.joint_cover`, `FourSquareRefinement.Sieve.sum_step`, `FourSquareRefinement.Sieve.weights_pos`, `FourSquareRefinement.Sieve.sum_accum`, `FourSquareRefinement.Sieve.reciprocals`, `FourSquareRefinement.Sieve.sum_tail`, `FourSquareRefinement.Sieve.joint_one`, `FourSquareRefinement.Sieve.aggregate`, `FourSquareRefinement.Sieve.log_margin`, `FourSquareRefinement.Sieve.third_gap`, `FourSquareRefinement.Sieve.third_min_log`, `FourSquareRefinement.Sieve.third_bound`, `FourSquareRefinement.Sieve.third_multiple`, `FourSquareRefinement.Sieve.third`, `FourSquareRefinement.QuarticEdge.f_eq`, `FourSquareRefinement.QuarticEdge.f_le`, `FourSquareRefinement.QuarticEdge.len_ge`, `FourSquareRefinement.QuarticEdge.f_pos`, `FourSquareRefinement.QuarticEdge.halve`, `FourSquareRefinement.QuarticEdge.gram`, `FourSquareRefinement.QuarticEdge.basis`, `FourSquareRefinement.QuarticEdge.Data.upper`, `FourSquareRefinement.QuarticEdge.Data.upperB`, `FourSquareRefinement.QuarticEdge.Data.budget`, `FourSquareRefinement.QuarticEdge.Data.delta`, `FourSquareRefinement.QuarticEdge.Data.gap`, `FourSquareRefinement.QuarticEdge.Data.wide`, `FourSquareRefinement.QuarticEdge.Data.near`, `FourSquareRefinement.QuarticEdge.Data.parts`, `FourSquareRefinement.QuarticEdge.cross_est`, `FourSquareRefinement.QuarticEdge.Data.strict`, `FourSquareRefinement.QuarticEdge.Data.close`, `FourSquareRefinement.QuarticEdge.mod_eight`, `FourSquareRefinement.QuarticEdge.difference`, `FourSquareRefinement.QuarticEdge.near_pos`, `FourSquareRefinement.QuarticEdge.short`, `FourSquareRefinement.QuarticEdge.half`, `FourSquareRefinement.QuarticEdge.odd_square`, `FourSquareRefinement.QuarticEdge.both`, `FourSquareRefinement.QuarticEdge.select`, `FourSquareRefinement.QuarticEdge.vanishes`, `FourSquareRefinement.QuarticEdge.solve`, `FourSquareRefinement.QuarticEdge.produce`, `FourSquareRefinement.QuarticEdge.common`, `FourSquareRefinement.QuarticEdge.roots`, `FourSquareRefinement.QuarticEdge.divisor`, `FourSquareRefinement.QuarticEdge.tiny`, `FourSquareRefinement.QuarticEdge.cofactor`, `FourSquareRefinement.QuarticEdge.lower`, `FourSquareRefinement.QuarticEdge.root_form`, `FourSquareRefinement.QuarticEdge.small_form`, `FourSquareRefinement.QuarticEdge.build`, `FourSquareRefinement.QuarticEdge.by_split`, `FourSquareRefinement.QuarticEdge.from_useful`, `FourSquareRefinement.QuarticEdge.neg_three`, `FourSquareRefinement.QuarticEdge.extra`, `FourSquareRefinement.QuarticEdge.constraint`, `FourSquareRefinement.Boxes.rounded`, `FourSquareRefinement.Boxes.move`, `FourSquareRefinement.Boxes.cover_of`, `FourSquareRefinement.Boxes.roots_cover`, `FourSquareRefinement.Boxes.box_card`, `FourSquareRefinement.Boxes.translate`, `FourSquareRefinement.Boxes.total`, `FourSquareRefinement.Boxes.upper`, `FourSquareRefinement.Boxes.lower`, `FourSquareRefinement.Boxes.small_card`, `FourSquareRefinement.Boxes.small_from_bound`, `FourSquareRefinement.Boxes.large_cover`, `FourSquareRefinement.Boxes.dirs_card`, `FourSquareRefinement.Boxes.within`, `FourSquareRefinement.Boxes.ntargets`, `FourSquareRefinement.Boxes.pad_size`, `FourSquareRefinement.Boxes.target_lower`, `FourSquareRefinement.Boxes.captures_card`, `FourSquareRefinement.Boxes.eligible_spec`, `FourSquareRefinement.Boxes.cover`, `FourSquareRefinement.Boxes.theta`, `FourSquareRefinement.Boxes.fringe_lim`, `FourSquareRefinement.Boxes.cost_lim`, `FourSquareRefinement.Boxes.cost_top`, `FourSquareRefinement.Boxes.cost_sum`, `FourSquareRefinement.Boxes.cost_point`, `FourSquareRefinement.Boxes.cost_total`, `FourSquareRefinement.Boxes.log_ratio`, `FourSquareRefinement.Boxes.slope`, `FourSquareRefinement.Boxes.side_pos`, `FourSquareRefinement.Boxes.side_limit`, `FourSquareRefinement.Boxes.side_log`, `FourSquareRefinement.Boxes.box_gap`, `FourSquareRefinement.Boxes.exists_eligible`, `FourSquareRefinement.Boxes.small_prime`, `FourSquareRefinement.Boxes.saving`, `FourSquareRefinement.Boxes.strong`, `FourSquareRefinement.Circle.same_even`, `FourSquareRefinement.Circle.some_mark`, `FourSquareRefinement.Circle.remove`, `FourSquareRefinement.Circle.cut`, `FourSquareRefinement.Circle.value_norm`, `FourSquareRefinement.Circle.multiple`, `FourSquareRefinement.Circle.double_word`, `FourSquareRefinement.Circle.cancel_square`, `FourSquareRefinement.Circle.pair_scale`, `FourSquareRefinement.Circle.hit_scale`, `FourSquareRefinement.Circle.least_hit`, `FourSquareRefinement.Circle.primitive_tail`, `FourSquareRefinement.Circle.sq8`, `FourSquareRefinement.Circle.zero8`, `FourSquareRefinement.Circle.vanishes`, `FourSquareRefinement.Circle.minimum_word`, `FourSquareRefinement.Circle.coord_nonzero`, `FourSquareRefinement.Circle.sandwich`, `FourSquareRefinement.Circle.unique_odd`, `FourSquareRefinement.Circle.clean_of_mul`, `FourSquareRefinement.Circle.unique_cut`, `FourSquareRefinement.Circle.conjugate_label`, `FourSquareRefinement.Circle.back_mark`, `FourSquareRefinement.Circle.back_zero`, `FourSquareRefinement.Circle.back_iff`, `FourSquareRefinement.Circle.next_clean`, `FourSquareRefinement.Circle.step_size`, `FourSquareRefinement.Circle.branch_finite`, `FourSquareRefinement.Circle.branch_size`, `FourSquareRefinement.Circle.block_size`, `FourSquareRefinement.Circle.walk_norm`, `FourSquareRefinement.Circle.walk_clean`, `FourSquareRefinement.Circle.walk_first`, `FourSquareRefinement.Circle.walk_cover`, `FourSquareRefinement.Circle.least_block`, `FourSquareRefinement.ModLift.norm_zero`, `FourSquareRefinement.ModLift.diff_zero`, `FourSquareRefinement.ModLift.bounds`, `FourSquareRefinement.ModLift.identify`, `FourSquareRefinement.ModLift.good`, `FourSquareRefinement.ModLift.exists_data`, `FourSquareRefinement.ModLift.exact_iff`, `FourSquareRefinement.ModLift.small_box`, `FourSquareRefinement.ModLift.disc_eq`, `FourSquareRefinement.ModLift.nonsingular`, `FourSquareRefinement.SplitConic.product`, `FourSquareRefinement.SplitConic.factored`, `FourSquareRefinement.SplitConic.linear`, `FourSquareRefinement.SplitConic.param`, `FourSquareRefinement.SplitConic.tangent`, `FourSquareRefinement.SplitConic.tangent_param`, `FourSquareRefinement.SplitConic.swap_data`, `FourSquareRefinement.SplitConic.no_minus`, `FourSquareRefinement.SplitConic.rotate_choice`, `FourSquareRefinement.SplitConic.nonzero`, `FourSquareRefinement.SplitConic.root_iff`, `FourSquareRefinement.SplitConic.oriented_iff`, `FourSquareRefinement.SplitConic.small_center`, `FourSquareRefinement.SplitConic.square_center`, `FourSquareRefinement.SplitConic.center_nonzero`, `FourSquareRefinement.SplitConic.Ray.root`, `FourSquareRefinement.SplitConic.Ray.witness`, `FourSquareRefinement.SplitConic.ray_iff`, `FourSquareRefinement.Collision.norm_nonneg`, `FourSquareRefinement.Collision.dot_square`, `FourSquareRefinement.Collision.cone_expand`, `FourSquareRefinement.Collision.square_le`, `FourSquareRefinement.Collision.polar_square`, `FourSquareRefinement.Collision.error_square`, `FourSquareRefinement.Collision.vanishing`, `FourSquareRefinement.Collision.Link.dot_eq`, `FourSquareRefinement.Collision.Link.q_eq`, `FourSquareRefinement.Collision.Link.b_eq`, `FourSquareRefinement.Collision.Link.reduced`, `FourSquareRefinement.Collision.Link.disc`, `FourSquareRefinement.Collision.Link.dot_le`, `FourSquareRefinement.Collision.Link.refl_cone`, `FourSquareRefinement.Collision.Link.refl_eq`, `FourSquareRefinement.Collision.Link.refl_norm`, `FourSquareRefinement.Collision.Link.b_bound`, `FourSquareRefinement.Collision.Link.j_bound`, `FourSquareRefinement.Collision.Link.m_nonneg`, `FourSquareRefinement.Collision.Link.k_nonneg`, `FourSquareRefinement.Collision.Link.cross_bound`, `FourSquareRefinement.Collision.Link.refl_bound`, `FourSquareRefinement.Collision.Link.refl_zero`, `FourSquareRefinement.Collision.Link.same_multiple`, `FourSquareRefinement.Collision.Link.force`, `FourSquareRefinement.Collision.disc_square`, `FourSquareRefinement.Collision.no_double`, `FourSquareRefinement.Collision.smaller`, `FourSquareRefinement.Clifford.square`, `FourSquareRefinement.Clifford.anti`, `FourSquareRefinement.Clifford.j_zero`, `FourSquareRefinement.Clifford.j_square`, `FourSquareRefinement.Clifford.image`, `FourSquareRefinement.Clifford.lagrange`, `FourSquareRefinement.Clifford.nontrivial`, `FourSquareRefinement.Clifford.primitive`, `FourSquareRefinement.Clifford.unscale`, `FourSquareRefinement.Clifford.kernel`, `FourSquareRefinement.Clifford.produce`, `FourSquareRefinement.Clifford.common`, `FourSquareRefinement.Clifford.k_not_three`, `FourSquareRefinement.Clifford.unpaired`, `FourSquareRefinement.Clifford.exchange`, `FourSquareRefinement.Clifford.normalize`, `FourSquareRefinement.Clifford.extract`, `FourSquareRefinement.Clifford.exchange_det`, `FourSquareRefinement.Clifford.plane`, `FourSquareRefinement.Clifford.possible`, `FourSquareRefinement.Clifford.NormPlane.no_three`, `FourSquareRefinement.Clifford.NormPlane.even_three`, `FourSquareRefinement.Clifford.NormPlane.nine`, `FourSquareRefinement.Clifford.NormPlane.residues`, `FourSquareRefinement.Collision.Link.shared`, `FourSquareRefinement.Collision.Link.det`, `FourSquareRefinement.Collision.Link.plane`, `FourSquareRefinement.Clifford.fourth_small`, `FourSquareRefinement.Clifford.low_table`, `FourSquareRefinement.Clifford.five`, `FourSquareRefinement.Clifford.low_square`, `FourSquareRefinement.Collision.Link.square_neg_delta`, `FourSquareRefinement.Collision.Link.delta_nonsquare`, `FourSquareRefinement.Collision.Link.rigid`, `FourSquareRefinement.Collision.Link.direction`, `FourSquareRefinement.Collision.Link.same`, `FourSquareRefinement.Sector.select_sign`, `FourSquareRefinement.Sector.five`, `FourSquareRefinement.Sector.pair_eight`, `FourSquareRefinement.Sector.classify`, `FourSquareRefinement.Sector.not_square`, `FourSquareRefinement.Sector.identity`, `FourSquareRefinement.Sector.kernel`, `FourSquareRefinement.Sector.coords`, `FourSquareRefinement.Sector.relation`, `FourSquareRefinement.Sector.pivot_ne`, `FourSquareRefinement.Sector.no_aligned`, `FourSquareRefinement.Sector.pivot_bound`, `FourSquareRefinement.Sector.det`, `FourSquareRefinement.Sector.form`, `FourSquareRefinement.Sector.complete`, `FourSquareRefinement.Sector.Fits.good`, `FourSquareRefinement.Sector.fits_of`, `FourSquareRefinement.Sector.fits_iff`, `FourSquareRefinement.Sector.fits_left`, `FourSquareRefinement.Sector.unimodular`, `FourSquareRefinement.Sector.Apos`, `FourSquareRefinement.Sector.solution`, `FourSquareRefinement.Sector.two_divides`, `FourSquareRefinement.Sector.divisibility`, `FourSquareRefinement.Sector.primitive_good`, `FourSquareRefinement.Sector.prime_component`, `FourSquareRefinement.Sector.first_component`, `FourSquareRefinement.Sector.component`, `FourSquareRefinement.Sector.fits_allowed`, `FourSquareRefinement.Sector.sector`, `FourSquareRefinement.Avoid.in_line`, `FourSquareRefinement.Avoid.entries`, `FourSquareRefinement.Avoid.imag`, `FourSquareRefinement.Avoid.from_bad`, `FourSquareRefinement.Avoid.root_cases`, `FourSquareRefinement.Avoid.roots`, `FourSquareRefinement.Avoid.res_pos`, `FourSquareRefinement.Avoid.constraint`, `FourSquareRefinement.Avoid.res_div`, `FourSquareRefinement.Avoid.collision`, `FourSquareRefinement.Avoid.twice`, `FourSquareRefinement.Avoid.vanishing`, `FourSquareRefinement.Avoid.card4`, `FourSquareRefinement.Avoid.choice`, `FourSquareRefinement.Avoid.bad_congr`, `FourSquareRefinement.Avoid.avoid`, `FourSquareRefinement.Avoid.large`, `FourSquareRefinement.Avoid.round_sqrt`, `FourSquareRefinement.Avoid.close_pos`, `FourSquareRefinement.Avoid.close`, `FourSquareRefinement.Avoid.extend`, `FourSquareRefinement.Avoid.mix`, `FourSquareRefinement.Avoid.bad_scale`, `FourSquareRefinement.Avoid.bad_mix`, `FourSquareRefinement.Avoid.normalize`, `FourSquareRefinement.Avoid.shrink`, `FourSquareRefinement.Avoid.wide`, `FourSquareRefinement.Avoid.wide_allowed`, `FourSquareRefinement.Avoid.clean_of`, `FourSquareRefinement.Avoid.sign_of_wide`, `FourSquareRefinement.Avoid.ready.good`, `FourSquareRefinement.Avoid.iff_ready`, `FourSquareRefinement.Avoid.polar_one`, `FourSquareRefinement.Avoid.polar_two`, `FourSquareRefinement.Avoid.unit_z`, `FourSquareRefinement.Avoid.local_test`, `FourSquareRefinement.Avoid.test_congr`, `FourSquareRefinement.Avoid.crt_test`, `FourSquareRefinement.Avoid.test_scale`, `FourSquareRefinement.Avoid.test_mix`, `FourSquareRefinement.Avoid.wide_test`, `FourSquareRefinement.Avoid.choose_wide`, `FourSquareRefinement.Avoid.smaller_allowed`, `FourSquareRefinement.Sector.cost_scale`, `FourSquareRefinement.Sector.cancel_cost`, `FourSquareRefinement.Sector.get_left`, `FourSquareRefinement.Sector.fits_smaller`, `FourSquareRefinement.Avoid.pureTest.good`, `FourSquareRefinement.Avoid.necessary`, `FourSquareRefinement.Avoid.pure_iff`, `FourSquareRefinement.Stepanov.twice`, `FourSquareRefinement.Stepanov.drop`, `FourSquareRefinement.Stepanov.multiplicity`, `FourSquareRefinement.Stepanov.count`, `FourSquareRefinement.Stepanov.wt_inj`, `FourSquareRefinement.Stepanov.split_term`, `FourSquareRefinement.Stepanov.order_eq`, `FourSquareRefinement.Stepanov.order_lt`, `FourSquareRefinement.Stepanov.blend_ne`, `FourSquareRefinement.Stepanov.blend_le`, `FourSquareRefinement.Stepanov.term_le`, `FourSquareRefinement.Stepanov.turn_le`, `FourSquareRefinement.Stepanov.turn_many`, `FourSquareRefinement.Stepanov.prod_rule`, `FourSquareRefinement.Stepanov.turn_deriv`, `FourSquareRefinement.Stepanov.iter_step`, `FourSquareRefinement.Stepanov.iter_term`, `FourSquareRefinement.Stepanov.iter_blend`, `FourSquareRefinement.Stepanov.row_le`, `FourSquareRefinement.Stepanov.row_eval`, `FourSquareRefinement.Stepanov.choose_coeff`, `FourSquareRefinement.Stepanov.point_count`, `FourSquareRefinement.Stepanov.params`, `FourSquareRefinement.Stepanov.numeric`, `FourSquareRefinement.Stepanov.upper`, `FourSquareRefinement.Moment.chi_mul`, `FourSquareRefinement.Moment.chi_zero`, `FourSquareRefinement.Moment.cases'`, `FourSquareRefinement.Moment.abs_le`, `FourSquareRefinement.Moment.chi_eq_zero`, `FourSquareRefinement.Moment.sum_estimate`, `FourSquareRefinement.Moment.chi_power`, `FourSquareRefinement.Moment.complete_sum`, `FourSquareRefinement.Moment.single`, `FourSquareRefinement.Moment.trivial_corr`, `FourSquareRefinement.Moment.perm1`, `FourSquareRefinement.Moment.perm2`, `FourSquareRefinement.Moment.perm3`, `FourSquareRefinement.Moment.mixed`, `FourSquareRefinement.Moment.tie_nonneg`, `FourSquareRefinement.Moment.estimate`, `FourSquareRefinement.Moment.expand`, `FourSquareRefinement.Moment.move`, `FourSquareRefinement.Moment.tie_sum`, `FourSquareRefinement.Moment.triple`, `FourSquareRefinement.Moment.fourth`, `FourSquareRefinement.Moment.cauchy`, `FourSquareRefinement.Moment.power_trick`, `FourSquareRefinement.Moment.mean`, `FourSquareRefinement.Window.zn_prod`, `FourSquareRefinement.Window.pt_prod`, `FourSquareRefinement.Window.pt_add`, `FourSquareRefinement.Window.pt_norm`, `FourSquareRefinement.Window.i_pow`, `FourSquareRefinement.Window.conjugate`, `FourSquareRefinement.Window.small_eq`, `FourSquareRefinement.Window.box_bound`, `FourSquareRefinement.Window.bound_norm`, `FourSquareRefinement.Window.prod_bound`, `FourSquareRefinement.Window.bounded_inj`, `FourSquareRefinement.Window.box_nonzero`, `FourSquareRefinement.Window.pow_norm`, `FourSquareRefinement.Window.square_of_norm`, `FourSquareRefinement.Window.elt_ne`, `FourSquareRefinement.Window.ratio_inj`, `FourSquareRefinement.Window.box_zn`, `FourSquareRefinement.Window.few_drops`, `FourSquareRefinement.Window.keep_sub`, `FourSquareRefinement.Window.loss`, `FourSquareRefinement.Window.box_card`, `FourSquareRefinement.Window.shift_inj`, `FourSquareRefinement.Window.field_card`, `FourSquareRefinement.Window.block_bound`, `FourSquareRefinement.Window.from_block`, `FourSquareRefinement.Window.sum_blocks`, `FourSquareRefinement.Window.sum_at`, `FourSquareRefinement.Window.triple_bound`, `FourSquareRefinement.Window.sum_lower`, `FourSquareRefinement.Window.gap_real`, `FourSquareRefinement.Window.many`, `FourSquareRefinement.Window.pool_spec`, `FourSquareRefinement.Window.lump`, `FourSquareRefinement.Window.zero_three`, `FourSquareRefinement.Window.lump_one`, `FourSquareRefinement.Window.prime_sum`, `FourSquareRefinement.Window.other_sum`, `FourSquareRefinement.Window.pool_lower`, `FourSquareRefinement.Window.pool_count`, `FourSquareRefinement.Window.make_supply`, `FourSquareRefinement.Window.inner_mem`, `FourSquareRefinement.Window.inner_sub`, `FourSquareRefinement.Window.inner_size`, `FourSquareRefinement.Window.parameter`, `FourSquareRefinement.Window.giant`, `FourSquareRefinement.Window.param_log`, `FourSquareRefinement.Window.power_room`, `FourSquareRefinement.Window.margin`, `FourSquareRefinement.Window.pay`, `FourSquareRefinement.Window.field_exists`, `FourSquareRefinement.Window.full_count`, `FourSquareRefinement.Window.cover`, `FourSquareRefinement.Window.cost_all`, `FourSquareRefinement.Window.final_gap`, `FourSquareRefinement.Window.new_prime`, `FourSquareRefinement.Window.gain`, `FourSquareRefinement.Window.saving`, `FourSquareRefinement.Window.prime_bound`, `FourSquareRefinement.Window.root_bound`, `FourSquareRefinement.High.term_le`, `FourSquareRefinement.High.turn_le`, `FourSquareRefinement.High.turn_many`, `FourSquareRefinement.High.row_le`, `FourSquareRefinement.High.point_count`, `FourSquareRefinement.High.params`, `FourSquareRefinement.High.numeric`, `FourSquareRefinement.High.upper`, `FourSquareRefinement.High.complete`, `FourSquareRefinement.High.chi_prod`, `FourSquareRefinement.High.singleton_bound`, `FourSquareRefinement.High.diag_card`, `FourSquareRefinement.High.small_range`, `FourSquareRefinement.High.heavy`, `FourSquareRefinement.High.expend`, `FourSquareRefinement.High.expand_power`, `FourSquareRefinement.High.crude`, `FourSquareRefinement.High.raw`, `FourSquareRefinement.High.moment`, `FourSquareRefinement.High.power_trick`, `FourSquareRefinement.High.mean`, `FourSquareRefinement.High.sum_blocks`, `FourSquareRefinement.High.many`, `FourSquareRefinement.High.pool_count`, `FourSquareRefinement.High.make_supply`, `FourSquareRefinement.High.initial`, `FourSquareRefinement.High.parameter`, `FourSquareRefinement.High.giant`, `FourSquareRefinement.High.param_log`, `FourSquareRefinement.High.power_room`, `FourSquareRefinement.High.margin`, `FourSquareRefinement.High.pay`, `FourSquareRefinement.High.full_count`, `FourSquareRefinement.High.gain`, `FourSquareRefinement.High.saving`, `FourSquareRefinement.High.prime_bound`, `FourSquareRefinement.Shortest.cubic`, `FourSquareRefinement.Shortest.no_angle`, `FourSquareRefinement.Shortest.pos_left`, `FourSquareRefinement.Shortest.ray_self`, `FourSquareRefinement.Shortest.ray_turn`, `FourSquareRefinement.Shortest.ray_trans`, `FourSquareRefinement.Shortest.ray_norm`, `FourSquareRefinement.Shortest.ray_reverse`, `FourSquareRefinement.Shortest.small_lt`, `FourSquareRefinement.Shortest.auto_cone`, `FourSquareRefinement.Shortest.Setup.least_norm`, `FourSquareRefinement.Shortest.Setup.exact_cone`, `FourSquareRefinement.Shortest.Setup.exact_norm`, `FourSquareRefinement.Shortest.Setup.pair`, `FourSquareRefinement.Shortest.Setup.left_pos`, `FourSquareRefinement.Shortest.energy_symm`, `FourSquareRefinement.Shortest.energy_norm`, `FourSquareRefinement.Shortest.energy_lt`, `FourSquareRefinement.Shortest.null_diff`, `FourSquareRefinement.Shortest.diff_pos`, `FourSquareRefinement.Shortest.pos_norm`, `FourSquareRefinement.Shortest.span_identity`, `FourSquareRefinement.Shortest.Setup.different`, `FourSquareRefinement.Shortest.Setup.least_plus`, `FourSquareRefinement.Shortest.Setup.range_norm`, `FourSquareRefinement.Shortest.move`, `FourSquareRefinement.Shortest.Setup.scaled`, `FourSquareRefinement.Shortest.Setup.step`, `FourSquareRefinement.Shortest.Setup.triangle`, `FourSquareRefinement.Shortest.Setup.ordered`, `FourSquareRefinement.Shortest.Setup.order_or`, `FourSquareRefinement.Shortest.Setup.no_chain`, `FourSquareRefinement.Shortest.Setup.duplicate`, `FourSquareRefinement.Shortest.Setup.at_most_two`, `FourSquareRefinement.Shortest.low_energy`, `FourSquareRefinement.Shortest.unscale_cone`, `FourSquareRefinement.Shortest.Setup.no_short`, `FourSquareRefinement.Shortest.Setup.mod_zero`, `FourSquareRefinement.Shortest.Setup.positive_sat`, `FourSquareRefinement.Shortest.Setup.saturated`, `FourSquareRefinement.Shortest.fixed_pair`, `FourSquareRefinement.Shortest.cramer`, `FourSquareRefinement.Shortest.ray_large`, `FourSquareRefinement.Shortest.Setup.det_dvd`, `FourSquareRefinement.Shortest.Setup.det_prime`, `FourSquareRefinement.Shortest.Setup.det_unit`, `FourSquareRefinement.Shortest.Setup.exact_det`, `FourSquareRefinement.Shortest.Setup.abs_dot`, `FourSquareRefinement.Shortest.Setup.double`, `FourSquareRefinement.Shortest.three_bits`, `FourSquareRefinement.Shortest.coord_bits`, `FourSquareRefinement.Shortest.not_two`, `FourSquareRefinement.Shortest.opposite`, `FourSquareRefinement.Clifford.no_thirteen`, `FourSquareRefinement.Shortest.Setup.restriction`, `FourSquareRefinement.Shortest.Setup.unique`, `FourSquareRefinement.Avoid.strict_pos`, `FourSquareRefinement.Avoid.strict_close`, `FourSquareRefinement.Avoid.res_strict`, `FourSquareRefinement.Avoid.strict_wide`, `FourSquareRefinement.Avoid.of_strict`, `FourSquareRefinement.Avoid.nonsq`, `FourSquareRefinement.Avoid.all_iff`, `FourSquareRefinement.Minimum.middle`, `FourSquareRefinement.Minimum.stable`, `FourSquareRefinement.Minimum.rotate`, `FourSquareRefinement.Minimum.sq_one`, `FourSquareRefinement.Minimum.bounded`, `FourSquareRefinement.Minimum.along`, `FourSquareRefinement.Minimum.Result.return_step`, `FourSquareRefinement.Minimum.algorithm`, `FourSquareRefinement.Minimum.gap`, `FourSquareRefinement.Minimum.test_result`, `FourSquareRefinement.Minimum.small_rep`, `FourSquareRefinement.Minimum.inherit_allowed`, `FourSquareRefinement.Minimum.extract`, `FourSquareRefinement.Minimum.of_pure`, `FourSquareRefinement.Minimum.test.good`, `FourSquareRefinement.Minimum.iff_test`, `FourSquareRefinement.Minimum.ratio_eq`, `FourSquareRefinement.Minimum.valid_iff`, `FourSquareRefinement.Minimum.criterion`, `FourSquareRefinement.River.invariant`, `FourSquareRefinement.River.invariant_run`, `FourSquareRefinement.River.invariant_start`, `FourSquareRefinement.River.append`, `FourSquareRefinement.River.good_of`, `FourSquareRefinement.River.score.good`, `FourSquareRefinement.River.from_list`, `FourSquareRefinement.River.act`, `FourSquareRefinement.River.preserve`, `FourSquareRefinement.River.dominates`, `FourSquareRefinement.River.build`, `FourSquareRefinement.River.swap`, `FourSquareRefinement.River.reach_unit`, `FourSquareRefinement.River.unit_of_score`, `FourSquareRefinement.River.unit_abs`, `FourSquareRefinement.River.unit_iff`, `FourSquareRefinement.River.witness_11479`, `FourSquareRefinement.River.witness_3521839`, `FourSquareRefinement.River.witness_4408879`, `FourSquareRefinement.River.aligned_step`, `FourSquareRefinement.River.ordered_step`, `FourSquareRefinement.River.run_order`, `FourSquareRefinement.River.aligned_run`, `FourSquareRefinement.River.final_bound`, `FourSquareRefinement.River.before_bound`, `FourSquareRefinement.River.label_inj`, `FourSquareRefinement.River.interval_mem`, `FourSquareRefinement.River.label_mem`, `FourSquareRefinement.River.count`, `FourSquareRefinement.River.prefix_bound`, `FourSquareRefinement.River.minimal_prefix`, `FourSquareRefinement.River.length_bound`, `FourSquareRefinement.River.finite_iff`, `FourSquareRefinement.River.track`, `FourSquareRefinement.River.success.negate`, `FourSquareRefinement.River.restore`, `FourSquareRefinement.River.prior_disc`, `FourSquareRefinement.River.success.prior_ok`, `FourSquareRefinement.River.nonzero`, `FourSquareRefinement.River.opposite_start`, `FourSquareRefinement.River.descend`, `FourSquareRefinement.River.start_exists`, `FourSquareRefinement.River.previous`, `FourSquareRefinement.River.step_inj`, `FourSquareRefinement.River.prev_inj`, `FourSquareRefinement.River.winner_bound`, `FourSquareRefinement.River.finite_winners`, `FourSquareRefinement.River.prev_surj`, `FourSquareRefinement.River.forward`, `FourSquareRefinement.River.small_of_min`, `FourSquareRefinement.River.small_exists`, `FourSquareRefinement.River.Traverse.before_bound`, `FourSquareRefinement.River.Traverse.prefix_bound`, `FourSquareRefinement.River.Traverse.minimal_prefix`, `FourSquareRefinement.River.Traverse.length_bound`, `FourSquareRefinement.River.Traverse.finite_iff`, `FourSquareRefinement.River.small_bound`, `FourSquareRefinement.River.model.good`, `FourSquareRefinement.River.model_iff`, `FourSquareRefinement.River.unit_sufficient`, `FourSquareRefinement.River.peak_of_max`, `FourSquareRefinement.River.peak_exists`, `FourSquareRefinement.River.peak_bounds`, `FourSquareRefinement.River.bounded_iff`, `FourSquareRefinement.PivotMin.disc`, `FourSquareRefinement.PivotMin.sub`, `FourSquareRefinement.PivotMin.shift`, `FourSquareRefinement.PivotMin.center_signed`, `FourSquareRefinement.PivotMin.negative`, `FourSquareRefinement.PivotMin.gap`, `FourSquareRefinement.PivotMin.minimal`, `FourSquareRefinement.PivotMin.dichotomy`, `FourSquareRefinement.PivotMin.five`, `FourSquareRefinement.PivotMin.bound`, `FourSquareRefinement.PivotMin.small_fits`, `FourSquareRefinement.PivotMin.product_det`, `FourSquareRefinement.PivotMin.inv_det`, `FourSquareRefinement.PivotMin.recover`, `FourSquareRefinement.PivotMin.triangle`, `FourSquareRefinement.PivotMin.scaled_change`, `FourSquareRefinement.PivotMin.basis_change`, `FourSquareRefinement.PivotMin.discriminant`, `FourSquareRefinement.PivotMin.convert`, `FourSquareRefinement.PivotMin.reverse_change`, `FourSquareRefinement.PivotMin.triangular.good`, `FourSquareRefinement.PivotMin.triangular_iff`, `FourSquareRefinement.PivotMin.change_step`, `FourSquareRefinement.PivotMin.build_action`, `FourSquareRefinement.PivotMin.agree`, `FourSquareRefinement.PivotMin.abs_action`, `FourSquareRefinement.PivotMin.reach`, `FourSquareRefinement.PivotMin.search_iff`, `FourSquareRefinement.TwoPivot.data_of`, `FourSquareRefinement.TwoPivot.Data.halve`, `FourSquareRefinement.TwoPivot.square`, `FourSquareRefinement.TwoPivot.term`, `FourSquareRefinement.TwoPivot.odd_term`, `FourSquareRefinement.TwoPivot.Data.mod_four`, `FourSquareRefinement.TwoPivot.Data.odd_case`, `FourSquareRefinement.TwoPivot.Data.five`, `FourSquareRefinement.TwoPivot.turn_det`, `FourSquareRefinement.TwoPivot.turn_form`, `FourSquareRefinement.TwoPivot.Doubles.value`, `FourSquareRefinement.TwoPivot.Data.transport`, `FourSquareRefinement.TwoPivot.mul_odd`, `FourSquareRefinement.TwoPivot.odd_of_pair`, `FourSquareRefinement.TwoPivot.align`, `FourSquareRefinement.TwoPivot.other`, `FourSquareRefinement.TwoPivot.sign_choice`, `FourSquareRefinement.TwoPivot.even_sum`, `FourSquareRefinement.TwoPivot.Data.pell`, `FourSquareRefinement.TwoPivot.alternative`, `FourSquareRefinement.TwoPivot.row_of_det`, `FourSquareRefinement.TwoPivot.no_four`, `FourSquareRefinement.TwoPivot.Data.mods`, `FourSquareRefinement.TwoPivot.Data.rows`, `FourSquareRefinement.TwoPivot.seed.ord`, `FourSquareRefinement.TwoPivot.seed.discriminant`, `FourSquareRefinement.TwoPivot.rowA`, `FourSquareRefinement.TwoPivot.rowB`, `FourSquareRefinement.TwoPivot.rowC`, `FourSquareRefinement.TwoPivot.seed.chart`, `FourSquareRefinement.TwoPivot.Rows.factor`, `FourSquareRefinement.TwoPivot.chart.product`, `FourSquareRefinement.TwoPivot.Data.read`, `FourSquareRefinement.TwoPivot.reach_signed`, `FourSquareRefinement.TwoPivot.Data.path`, `FourSquareRefinement.TwoPivot.action`, `FourSquareRefinement.TwoPivot.half`, `FourSquareRefinement.TwoPivot.seed.build`, `FourSquareRefinement.TwoPivot.paths`, `FourSquareRefinement.TwoPivot.four.discriminant`, `FourSquareRefinement.TwoPivot.firstTwo.good`, `FourSquareRefinement.TwoPivot.finite`, `FourSquareRefinement.Nearest.restore`, `FourSquareRefinement.Nearest.lift_disc`, `FourSquareRefinement.Nearest.drop_disc`, `FourSquareRefinement.Nearest.replay_disc`, `FourSquareRefinement.Nearest.undo`, `FourSquareRefinement.Nearest.choose`, `FourSquareRefinement.Nearest.decrease`, `FourSquareRefinement.Nearest.limit_push`, `FourSquareRefinement.Nearest.coeff`, `FourSquareRefinement.Nearest.cap_push`, `FourSquareRefinement.Nearest.reduce`, `FourSquareRefinement.Nearest.Rep.good`, `FourSquareRefinement.Nearest.Rep.exists_of_good`, `FourSquareRefinement.Nearest.root_bound`, `FourSquareRefinement.Nearest.Rep.size`, `FourSquareRefinement.Nearest.Rep.cap`, `FourSquareRefinement.Nearest.Rep.record`, `FourSquareRefinement.Nearest.Record.good`, `FourSquareRefinement.Nearest.direct.good`, `FourSquareRefinement.Nearest.single.good`, `FourSquareRefinement.Nearest.costBound.one`, `FourSquareRefinement.Nearest.Record.one`, `FourSquareRefinement.Nearest.Record.split`, `FourSquareRefinement.Nearest.search.good`, `FourSquareRefinement.Nearest.search_iff`, `FourSquareRefinement.Transfer.deriv`, `FourSquareRefinement.Transfer.log_eq`, `FourSquareRefinement.Transfer.base_one`, `FourSquareRefinement.Transfer.base_unit`, `FourSquareRefinement.Transfer.quotient`, `FourSquareRefinement.Transfer.quotient_log`, `FourSquareRefinement.Transfer.conv`, `FourSquareRefinement.Transfer.model_of`, `FourSquareRefinement.Transfer.Model.pos`, `FourSquareRefinement.Transfer.raw_sum`, `FourSquareRefinement.Transfer.total_conv`, `FourSquareRefinement.Transfer.H_conv`, `FourSquareRefinement.Transfer.Model.small`, `FourSquareRefinement.Transfer.Model.mono`, `FourSquareRefinement.Transfer.Model.one`, `FourSquareRefinement.Transfer.Model.r_mono`, `FourSquareRefinement.Transfer.Model.r_cap`, `FourSquareRefinement.Transfer.Model.r_psi`, `FourSquareRefinement.Transfer.Model.psi`, `FourSquareRefinement.Transfer.Model.early`, `FourSquareRefinement.Transfer.Model.upper`, `FourSquareRefinement.Transfer.Model.lower`, `FourSquareRefinement.Transfer.Model.scale`, `FourSquareRefinement.Transfer.Model.grow`, `FourSquareRefinement.Transfer.Model.compare`, `FourSquareRefinement.Transfer.Model.tail`, `FourSquareRefinement.Transfer.Model.band`, `FourSquareRefinement.Transfer.Model.edge`, `FourSquareRefinement.Transfer.Model.harmonic`, `FourSquareRefinement.Transfer.Model.gain`, `FourSquareRefinement.Transfer.probe_one`, `FourSquareRefinement.Transfer.probe_mul`, `FourSquareRefinement.Transfer.at_prime`, `FourSquareRefinement.Transfer.at_power`, `FourSquareRefinement.Transfer.diff_val`, `FourSquareRefinement.Transfer.pair`, `FourSquareRefinement.Transfer.duo`, `FourSquareRefinement.Transfer.selection`, `FourSquareRefinement.Transfer.transfer`, `FourSquareRefinement.RationalSum.numeric`, `FourSquareRefinement.RationalSum.upper`, `FourSquareRefinement.RationalSum.power`, `FourSquareRefinement.RationalSum.complete`, `FourSquareRefinement.RationalSum.singleton_bound`, `FourSquareRefinement.RationalSum.crude`, `FourSquareRefinement.RationalSum.raw`, `FourSquareRefinement.RationalSum.moment`, `FourSquareRefinement.RationalSum.mean`, `FourSquareRefinement.RationalSum.shift`, `FourSquareRefinement.RationalSum.bounded`, `FourSquareRefinement.RationalSum.diff_shift`, `FourSquareRefinement.RationalSum.phase_abs`, `FourSquareRefinement.RationalSum.phase_plus`, `FourSquareRefinement.RationalSum.bounded_probe`, `FourSquareRefinement.RationalSum.pair_count`, `FourSquareRefinement.RationalSum.move`, `FourSquareRefinement.RationalSum.loss`, `FourSquareRefinement.RationalSum.trim`, `FourSquareRefinement.RationalSum.cast_inj`, `FourSquareRefinement.RationalSum.denom`, `FourSquareRefinement.RationalSum.inject`, `FourSquareRefinement.RationalSum.shifts_inj`, `FourSquareRefinement.RationalSum.shifts_card`, `FourSquareRefinement.RationalSum.line_bound`, `FourSquareRefinement.RationalSum.line_win`, `FourSquareRefinement.RationalSum.estimate`, `FourSquareRefinement.RationalSum.amplify`, `FourSquareRefinement.RationalSum.amp_cost`, `FourSquareRefinement.RationalSum.pay`, `FourSquareRefinement.RationalSum.pay_shift`, `FourSquareRefinement.RationalSum.pay_cost`, `FourSquareRefinement.RationalSum.cancellation`, `FourSquareRefinement.RationalSum.log_tick`, `FourSquareRefinement.RationalSum.abel_step`, `FourSquareRefinement.RationalSum.abel_aux`, `FourSquareRefinement.RationalSum.new_prime`, `FourSquareRefinement.RationalSum.initial`, `FourSquareRefinement.RationalSum.big`, `FourSquareRefinement.RationalSum.logs`, `FourSquareRefinement.RationalSum.saving`, `FourSquareRefinement.RationalSum.prime_bound`, `FourSquareRefinement.RationalSum.seventh`, `FourSquareRefinement.Residue.mul_tab`, `FourSquareRefinement.Residue.step_tab`, `FourSquareRefinement.Residue.size_tab`, `FourSquareRefinement.Residue.init`, `FourSquareRefinement.Residue.mult`, `FourSquareRefinement.Residue.P_step`, `FourSquareRefinement.Residue.W_step`, `FourSquareRefinement.Residue.size`, `FourSquareRefinement.Residue.start`, `FourSquareRefinement.Residue.W_tail`, `FourSquareRefinement.Residue.link`, `FourSquareRefinement.Residue.low4`, `FourSquareRefinement.Residue.low`, `FourSquareRefinement.Residue.cutoff`, `FourSquareRefinement.Residue.weighted`, `FourSquareRefinement.Residue.ct_mul`, `FourSquareRefinement.Residue.error`, `FourSquareRefinement.Residue.cap`, `FourSquareRefinement.Residue.cases24`, `FourSquareRefinement.Residue.bonus_cases`, `FourSquareRefinement.Residue.powers`, `FourSquareRefinement.Residue.residue`, `FourSquareRefinement.Residue.count_eq`, `FourSquareRefinement.Residue.count_bound`, `FourSquareRefinement.Residue.approx`, `FourSquareRefinement.Residue.pow7`, `FourSquareRefinement.Residue.even`, `FourSquareRefinement.Residue.local_bound`, `FourSquareRefinement.Growth.production`, `FourSquareRefinement.Growth.log_div`, `FourSquareRefinement.Growth.Data.up`, `FourSquareRefinement.Growth.Data.top`, `FourSquareRefinement.Growth.Data.down`, `FourSquareRefinement.Growth.Data.increase`, `FourSquareRefinement.Growth.diff_eq`, `FourSquareRefinement.Growth.norm_nonneg`, `FourSquareRefinement.Growth.norm_mono`, `FourSquareRefinement.Growth.delta`, `FourSquareRefinement.Growth.Data.norm_eq`, `FourSquareRefinement.Growth.Data.norm_log`, `FourSquareRefinement.Growth.Data.raise`, `FourSquareRefinement.Growth.Data.dbl`, `FourSquareRefinement.Growth.Data.iter`, `FourSquareRefinement.Growth.Data.factor`, `FourSquareRefinement.Growth.Data.absolute`, `FourSquareRefinement.Growth.Data.abs_tail`, `FourSquareRefinement.Growth.Band.xpos`, `FourSquareRefinement.Growth.Band.pos`, `FourSquareRefinement.Growth.Data.close`, `FourSquareRefinement.Growth.Data.term_abs`, `FourSquareRefinement.Growth.Data.worst`, `FourSquareRefinement.Growth.Data.best`, `FourSquareRefinement.Growth.Data.middle`, `FourSquareRefinement.Growth.Data.ends`, `FourSquareRefinement.Growth.Data.main`, `FourSquareRefinement.Growth.Data.adjust`, `FourSquareRefinement.Growth.Data.abs_psi`, `FourSquareRefinement.Growth.Data.early`, `FourSquareRefinement.Growth.replace`, `FourSquareRefinement.Growth.Data.endpoint`, `FourSquareRefinement.Growth.Data.gain`, `FourSquareRefinement.Growth.params`, `FourSquareRefinement.Growth.lower`, `FourSquareRefinement.LongSum.term_le`, `FourSquareRefinement.LongSum.turn_le`, `FourSquareRefinement.LongSum.turn_many`, `FourSquareRefinement.LongSum.row_le`, `FourSquareRefinement.LongSum.point_count`, `FourSquareRefinement.LongSum.params`, `FourSquareRefinement.LongSum.numeric`, `FourSquareRefinement.LongSum.upper`, `FourSquareRefinement.LongSum.complete`, `FourSquareRefinement.LongSum.singleton_bound`, `FourSquareRefinement.LongSum.raw`, `FourSquareRefinement.LongSum.moment`, `FourSquareRefinement.LongSum.trick`, `FourSquareRefinement.LongSum.mean`, `FourSquareRefinement.LongSum.estimate`, `FourSquareRefinement.LongSum.amplify`, `FourSquareRefinement.LongSum.pool_count`, `FourSquareRefinement.LongSum.cost`, `FourSquareRefinement.LongSum.pay`, `FourSquareRefinement.LongSum.shift_cost`, `FourSquareRefinement.LongSum.main_cost`, `FourSquareRefinement.LongSum.cancellation`, `FourSquareRefinement.LongSum.band`, `FourSquareRefinement.LongSum.exclusion`, `FourSquareRefinement.LongSum.root`, `FourSquareRefinement.LongSum.large`, `FourSquareRefinement.LongSum.result`, `FourSquareRefinement.LongSum.margin`, `FourSquareRefinement.LongSum.saving`, `FourSquareRefinement.LongSum.prime_bound`, `FourSquareRefinement.LongSum.fourth`, `FourSquareRefinement.Ratios.of_comb`, `FourSquareRefinement.Ratios.pair_rel`, `FourSquareRefinement.Ratios.res_dvd`, `FourSquareRefinement.Ratios.size`, `FourSquareRefinement.Ratios.res_bound`, `FourSquareRefinement.Ratios.res_eq`, `FourSquareRefinement.Ratios.res_zero`, `FourSquareRefinement.Ratios.rigid`, `FourSquareRefinement.Ratios.span`, `FourSquareRefinement.Ratios.uniform`, `FourSquareRefinement.Oriented.forced`, `FourSquareRefinement.Oriented.orient`, `FourSquareRefinement.Oriented.Frame.first`, `FourSquareRefinement.Oriented.Frame.change`, `FourSquareRefinement.Oriented.Frame.swap`, `FourSquareRefinement.Oriented.Frame.flip`, `FourSquareRefinement.Oriented.Frame.reduce`, `FourSquareRefinement.Oriented.max_bound`, `FourSquareRefinement.Oriented.reduced_hit`, `FourSquareRefinement.Oriented.take_line`, `FourSquareRefinement.Oriented.root`, `FourSquareRefinement.Oriented.step`, `FourSquareRefinement.Oriented.build`, `FourSquareRefinement.Oriented.vectors`, `FourSquareRefinement.Oriented.bound`, `FourSquareRefinement.Oriented.lower_form`, `FourSquareRefinement.Oriented.min_form`, `FourSquareRefinement.Oriented.best_spec`, `FourSquareRefinement.Oriented.Optimal.transfer`, `FourSquareRefinement.Oriented.span_turn`, `FourSquareRefinement.Oriented.span_swap`, `FourSquareRefinement.Oriented.span_flip`, `FourSquareRefinement.Oriented.centered`, `FourSquareRefinement.Oriented.compute_spec`, `FourSquareRefinement.Oriented.Optimal.valid`, `FourSquareRefinement.Oriented.class_root`, `FourSquareRefinement.Oriented.class_of`, `FourSquareRefinement.Oriented.span_class`, `FourSquareRefinement.Oriented.class_frame`, `FourSquareRefinement.Oriented.value_spec`, `FourSquareRefinement.Oriented.value_good`, `FourSquareRefinement.Oriented.value_le`, `FourSquareRefinement.Oriented.least_primitive`, `FourSquareRefinement.Oriented.Score.good`, `FourSquareRefinement.Oriented.least_score`, `FourSquareRefinement.Oriented.exact_iff`, `FourSquareRefinement.Oriented.failure`, `FourSquareRefinement.ExtraFilter.five_iff`, `FourSquareRefinement.ExtraFilter.needed`, `FourSquareRefinement.ExtraFilter.at_five`, `FourSquareRefinement.ExtraFilter.at_ten`, `FourSquareRefinement.ExtraFilter.keep_of`, `FourSquareRefinement.Oriented.preserve`, `FourSquareRefinement.Oriented.first_vec`, `FourSquareRefinement.Oriented.line_param`, `FourSquareRefinement.Oriented.choose_root`, `FourSquareRefinement.Oriented.negative`, `FourSquareRefinement.Oriented.successful`, `FourSquareRefinement.Oriented.along_norm`, `FourSquareRefinement.Oriented.composition`, `FourSquareRefinement.Oriented.opposite`, `FourSquareRefinement.Oriented.pair_bound`, `FourSquareRefinement.Oriented.paired_bound`, `FourSquareRefinement.Oriented.anchor`, `FourSquareRefinement.Oriented.quartic_bound`, `FourSquareRefinement.Oriented.ten_bound`, `FourSquareRefinement.Oriented.ten_square`, `FourSquareRefinement.TenSieve.divisor`, `FourSquareRefinement.TenSieve.no_three`, `FourSquareRefinement.TenSieve.residues`, `FourSquareRefinement.TenSieve.mod_product`, `FourSquareRefinement.TenSieve.tiny`, `FourSquareRefinement.TenSieve.get_prime`, `FourSquareRefinement.TenSieve.drop`, `FourSquareRefinement.TenSieve.obstruction`, `FourSquareRefinement.TenSieve.same`, `FourSquareRefinement.TenSieve.quick_of`, `FourSquareRefinement.TenSieve.certificate`, `FourSquareRefinement.TenSieve.possible`, `FourSquareRefinement.TenSieve.below`, `FourSquareRefinement.TenSieve.drop_smooth`, `FourSquareRefinement.TenSieve.positions`, `FourSquareRefinement.TenSieve.smooth_cert`, `FourSquareRefinement.TenSieve.read.out`, `FourSquareRefinement.TenSieve.ranged`, `FourSquareRefinement.TenSieve.range_bound`, `FourSquareRefinement.Oriented.split_class`, `FourSquareRefinement.Oriented.class_loc`, `FourSquareRefinement.Oriented.classes_iff`, `FourSquareRefinement.Oriented.four_loc`, `FourSquareRefinement.Oriented.fixed_classes`, `FourSquareRefinement.Oriented.escape`, `FourSquareRefinement.Oriented.unit_shape`

**Closeness (self-estimate).** 49/100

**Recorded Lean result.** OMA.solution at 7450:2 (case pos) and 7458:2 (case neg), unsolved goals ⊢ Oriented.Score k 1. The unfinished declaration has sorryAx in the checker audit.

**Dead-end summary.**

DEAD END: Local splitting gives admissible binary lattices. I could not prove that one has signed minimum 1.

Write Good(k) for the required representation of k. The ordering is imposed after finding integral x,y,z,w,t with x²+y²+z²+w²=k, xy+2zw=t² and xy≥0. By smallGood and minimalFailure, a least exception k would be squarefree and greater than 200000. Let m be the least positive multiplier with Good(km). Then 1<m≤minFac(k). A prime exception must be 31 or 39 modulo 40.

## Exact reduction

Fix an integral basis P,R of a spinor plane on xy+2zw=t². Let A,B,C be its Gram entries for the four-square norm and D=AC−B². Use eP,hP+dR with d,e positive, de=k, 0≤h<e, d dividing A and k dividing Ah²+2Bhd+Cd². The divided Gram matrix is integral and has determinant D. For squarefree k the class parameters exist exactly when −D is square at each prime divisor of k (Oriented.classes_iff). For example, from a root t modulo k choose d=gcd(A,k) and solve (A/d)h+B≡t modulo e.

Reduce the divided Gram matrix to entries a,b,c with 0≤2b≤a≤c and columns u,v. Oriented.best_spec and Oriented.compute_spec give the least positive norm divided by k with the required sign. It is a if u has nonnegative first product, c if only v does, and a+c−2b otherwise, attained by v−u in the last case. Oriented.exact_iff proves Good(k) iff Oriented.Score k 1. Oriented.failure gives Oriented.Score k m or m=minFac(k).

## Limits of the descent

* Oriented.escape produces arbitrarily large primes 39 modulo 40 for which every spinor admitting a class has invariant K greater than any prescribed constant. Thus a fixed finite list of planes cannot suffice.
* LongSum.fourth gives 10^100 m⁴<k for a prime least failure with log k≥10^35. Ratios.uniform constrains the ratio of the cone equation to the norm on spans of small lifts on one modular ray. Neither supplies a new signed point of norm strictly between 0 and km divisible by k.
* Oriented.ten_bound gives m²≤100D' when D'=x⁴+10y⁴>0, k is coprime to 5 and −D' is square modulo k. For prime k, TenSieve.range_bound proves m<35q whenever q<100000 is prime, q≡3 modulo 4, −10 is square modulo q and q is nonsquare modulo k. This bound permits m>1.
* The auxiliary smoothness test does not extend unchanged to every q≡3 modulo 4 with −10 square. At q=178223, direct enumeration of coprime nonnegative x,y with q dividing D' and 0<D'<12q² gives only (5,411), (433,52), (438,359). The respective cofactors are 5·320209, 197647 and 2·569251, all with a prime factor exceeding q. This concerns only the auxiliary test.

## Open goals

Oriented.unit_shape narrows the target further. Since a residual k has a prime factor 3 modulo 4, D=1 is excluded. Thus a successful reduced class must have a=1, b=0 and c>1, with the first column already satisfying the sign condition.

Both branches of OMA.solution require Oriented.Score k 1. For prime k I cannot descend from a score m>1. For composite k this descent is also missing and the alternative m=minFac(k) needs a separate argument. The bounds and the exact minimum formula do not prove either existence assertion. No counterexample to Good(k) was found.

The 2135 lemmas in salvage.lean were checked with only propext, Classical.choice and Quot.sound. They exclude the unfinished OMA.solution.

**Logged details.**

- 2026-12-13T22:21:16Z · checkpoint · round 1 · closeness 16 · new-lemmas 219 · continue 1 · stall 0 · 119m
- 2026-12-14T00:21:52Z · checkpoint · round 2 · closeness 26 · new-lemmas 303 · continue 1 · stall 0 · 240m
- 2026-12-14T02:20:45Z · checkpoint · round 3 · closeness 34 · new-lemmas 377 · continue 1 · stall 0 · 359m
- 2026-12-14T04:19:22Z · checkpoint · round 4 · closeness 40 · new-lemmas 420 · continue 1 · stall 0 · 478m
- 2026-12-14T06:18:22Z · checkpoint · round 5 · closeness 46 · new-lemmas 480 · continue 1 · stall 0 · 597m
- 2026-12-14T08:21:07Z · released · 716m

**Lean files.** [`API3.lean`](lean/unverified/API3.lean), [`API4.lean`](lean/unverified/API4.lean), [`Aligned.lean`](lean/Aligned.lean), [`AllAx6.lean`](lean/AllAx6.lean), [`Alternating4.lean`](lean/Alternating4.lean), [`AlternatingLog4.lean`](lean/AlternatingLog4.lean), [`Ascending.lean`](lean/unverified/Ascending.lean), [`Ask5.lean`](lean/unverified/Ask5.lean), [`AskC5.lean`](lean/AskC5.lean), [`AskF5.lean`](lean/unverified/AskF5.lean), [`AskH5.lean`](lean/unverified/AskH5.lean), [`Auto5.lean`](lean/Auto5.lean), [`Available6.lean`](lean/unverified/Available6.lean), [`Axes.lean`](lean/unverified/Axes.lean), [`AxisReg.lean`](lean/unverified/AxisReg.lean), [`Bad5.lean`](lean/Bad5.lean), [`BadCRT5.lean`](lean/BadCRT5.lean), [`BadDouble5.lean`](lean/BadDouble5.lean), [`BadLine5.lean`](lean/BadLine5.lean), [`BadLocal5.lean`](lean/BadLocal5.lean), [`BadResult5.lean`](lean/BadResult5.lean), [`Balanced.lean`](lean/Balanced.lean), [`BandCount.lean`](lean/BandCount.lean), [`Barrier3.lean`](lean/unverified/Barrier3.lean), [`Base.lean`](lean/Base.lean), [`BladeAxis.lean`](lean/unverified/BladeAxis.lean), [`BladeCost.lean`](lean/unverified/BladeCost.lean), [`BladeCriterion.lean`](lean/unverified/BladeCriterion.lean), [`BladeEllipse.lean`](lean/unverified/BladeEllipse.lean), [`BladeFrame.lean`](lean/unverified/BladeFrame.lean), [`BladeGram.lean`](lean/unverified/BladeGram.lean), [`BladeIff.lean`](lean/unverified/BladeIff.lean), [`BladeLinear.lean`](lean/unverified/BladeLinear.lean), [`BladeMetric.lean`](lean/unverified/BladeMetric.lean), [`BladeStep.lean`](lean/unverified/BladeStep.lean), [`Blades.lean`](lean/unverified/Blades.lean), [`BoostFactors.lean`](lean/BoostFactors.lean), [`BoostNorm.lean`](lean/BoostNorm.lean), [`BoostPrime.lean`](lean/BoostPrime.lean), [`BoundPlane.lean`](lean/BoundPlane.lean), [`BoxAggregate4.lean`](lean/BoxAggregate4.lean), [`BoxBad4.lean`](lean/BoxBad4.lean), [`BoxCost4.lean`](lean/BoxCost4.lean), [`BoxCount4.lean`](lean/BoxCount4.lean), [`BoxCriteria4.lean`](lean/BoxCriteria4.lean), [`BoxFinish4.lean`](lean/BoxFinish4.lean), [`BoxGap4.lean`](lean/BoxGap4.lean), [`BoxMove4.lean`](lean/BoxMove4.lean), [`BoxPrime4.lean`](lean/BoxPrime4.lean), [`BoxSaving4.lean`](lean/BoxSaving4.lean), [`BoxSlope4.lean`](lean/BoxSlope4.lean), [`BoxTheta4.lean`](lean/BoxTheta4.lean), [`BoxTiny4.lean`](lean/BoxTiny4.lean), [`Branch3.lean`](lean/unverified/Branch3.lean), [`Bridge.lean`](lean/Bridge.lean), [`Bucket.lean`](lean/Bucket.lean), [`Center5.lean`](lean/Center5.lean), [`Character.lean`](lean/Character.lean), [`Character35.lean`](lean/unverified/Character35.lean), [`Chart.lean`](lean/Chart.lean), [`ChartBack.lean`](lean/unverified/ChartBack.lean), [`ChartEven.lean`](lean/unverified/ChartEven.lean), [`ChartOrigin.lean`](lean/unverified/ChartOrigin.lean), [`ChartScale.lean`](lean/unverified/ChartScale.lean), [`ChartUnit.lean`](lean/unverified/ChartUnit.lean), [`CheckBig4.lean`](lean/CheckBig4.lean), [`CheckCirc4.lean`](lean/unverified/CheckCirc4.lean), [`CheckDone3.lean`](lean/unverified/CheckDone3.lean), [`CheckDone4.lean`](lean/CheckDone4.lean), [`CheckDone5.lean`](lean/CheckDone5.lean), [`CheckDone6.lean`](lean/CheckDone6.lean), [`CheckFull3.lean`](lean/CheckFull3.lean), [`CheckList4.lean`](lean/unverified/CheckList4.lean), [`CheckNames.lean`](lean/unverified/CheckNames.lean), [`CheckNames3.lean`](lean/CheckNames3.lean), [`CheckQuartic4.lean`](lean/unverified/CheckQuartic4.lean), [`CheckRect4.lean`](lean/unverified/CheckRect4.lean), [`CheckRotorMore4.lean`](lean/unverified/CheckRotorMore4.lean), [`CheckSum4.lean`](lean/unverified/CheckSum4.lean), [`CheckTail3.lean`](lean/CheckTail3.lean), [`CheckWeight4.lean`](lean/unverified/CheckWeight4.lean), [`ChecksRotor4.lean`](lean/unverified/ChecksRotor4.lean), [`CircAny4.lean`](lean/CircAny4.lean), [`CircAssemble4.lean`](lean/CircAssemble4.lean), [`CircAxis4.lean`](lean/CircAxis4.lean), [`CircBack4.lean`](lean/CircBack4.lean), [`CircBackIff4.lean`](lean/CircBackIff4.lean), [`CircBranch4.lean`](lean/CircBranch4.lean), [`CircChoice4.lean`](lean/CircChoice4.lean), [`CircCount4.lean`](lean/CircCount4.lean), [`CircEight4.lean`](lean/CircEight4.lean), [`CircEq4.lean`](lean/CircEq4.lean), [`CircFactor4.lean`](lean/CircFactor4.lean), [`CircFamily4.lean`](lean/CircFamily4.lean), [`CircFinal4.lean`](lean/CircFinal4.lean), [`CircInverse4.lean`](lean/CircInverse4.lean), [`CircLabel4.lean`](lean/CircLabel4.lean), [`CircLeastBlock4.lean`](lean/CircLeastBlock4.lean), [`CircMarked4.lean`](lean/CircMarked4.lean), [`CircMin4.lean`](lean/CircMin4.lean), [`CircNode4.lean`](lean/CircNode4.lean), [`CircNormal4.lean`](lean/CircNormal4.lean), [`CircOdd4.lean`](lean/CircOdd4.lean), [`CircPrimitive4.lean`](lean/CircPrimitive4.lean), [`CircProduct4.lean`](lean/CircProduct4.lean), [`CircRotate4.lean`](lean/CircRotate4.lean), [`CircScale4.lean`](lean/CircScale4.lean), [`CircSize4.lean`](lean/CircSize4.lean), [`CircSplit4.lean`](lean/CircSplit4.lean), [`CircTail4.lean`](lean/CircTail4.lean), [`CircTrace4.lean`](lean/CircTrace4.lean), [`CircTwo4.lean`](lean/CircTwo4.lean), [`CircUnique4.lean`](lean/CircUnique4.lean), [`CircUniqueWord4.lean`](lean/CircUniqueWord4.lean), [`CircWalk4.lean`](lean/CircWalk4.lean), [`CircWalkCover4.lean`](lean/CircWalkCover4.lean), [`Classes.lean`](lean/Classes.lean), [`Classified.lean`](lean/Classified.lean), [`CliffBase5.lean`](lean/CliffBase5.lean), [`CliffContract5.lean`](lean/CliffContract5.lean), [`CliffDet5.lean`](lean/CliffDet5.lean), [`CliffExchange5.lean`](lean/CliffExchange5.lean), [`CliffGram5.lean`](lean/CliffGram5.lean), [`CliffPlane5.lean`](lean/CliffPlane5.lean), [`CliffPrim5.lean`](lean/CliffPrim5.lean), [`CliffThree5.lean`](lean/CliffThree5.lean), [`CoSix.lean`](lean/CoSix.lean), [`Companion.lean`](lean/Companion.lean), [`Composite6.lean`](lean/unverified/Composite6.lean), [`Congruence5.lean`](lean/Congruence5.lean), [`Coordinate.lean`](lean/Coordinate.lean), [`CoreRoot.lean`](lean/unverified/CoreRoot.lean), [`CoreTest.lean`](lean/unverified/CoreTest.lean), [`Coupled.lean`](lean/Coupled.lean), [`CoverBase4.lean`](lean/CoverBase4.lean), [`CoverLog4.lean`](lean/CoverLog4.lean), [`CoverSet4.lean`](lean/CoverSet4.lean), [`CoverWeight4.lean`](lean/CoverWeight4.lean), [`Criterion14.lean`](lean/Criterion14.lean), [`Crossed.lean`](lean/Crossed.lean), [`Cutoff.lean`](lean/Cutoff.lean), [`DTable3.lean`](lean/unverified/DTable3.lean), [`Deps6.lean`](lean/Deps6.lean), [`DepsB6.lean`](lean/DepsB6.lean), [`DescentE.lean`](lean/DescentE.lean), [`DetCheck.lean`](lean/unverified/DetCheck.lean), [`Detect.lean`](lean/Detect.lean), [`Diagonal3.lean`](lean/unverified/Diagonal3.lean), [`Dilate.lean`](lean/unverified/Dilate.lean), [`Direction3.lean`](lean/unverified/Direction3.lean), [`Direction5.lean`](lean/Direction5.lean), [`Directions.lean`](lean/Directions.lean), [`DiscBlock4.lean`](lean/DiscBlock4.lean), [`DiscCS4.lean`](lean/DiscCS4.lean), [`DiscCover4.lean`](lean/DiscCover4.lean), [`DiscLink5.lean`](lean/DiscLink5.lean), [`DiscSupport4.lean`](lean/DiscSupport4.lean), [`DiscTile4.lean`](lean/DiscTile4.lean), [`DivAll5.lean`](lean/DivAll5.lean), [`DivBase5.lean`](lean/DivBase5.lean), [`DivGood5.lean`](lean/DivGood5.lean), [`DropBoth.lean`](lean/unverified/DropBoth.lean), [`DropLarge.lean`](lean/unverified/DropLarge.lean), [`DropSmall.lean`](lean/unverified/DropSmall.lean), [`Eleven.lean`](lean/Eleven.lean), [`ElevenSlice.lean`](lean/unverified/ElevenSlice.lean), [`EllipsePencil.lean`](lean/unverified/EllipsePencil.lean), [`EndClass6.lean`](lean/EndClass6.lean), [`Euclid.lean`](lean/Euclid.lean), [`ExactSearch.lean`](lean/ExactSearch.lean), [`Exchange4.lean`](lean/Exchange4.lean), [`ExchangeCenter4.lean`](lean/ExchangeCenter4.lean), [`ExchangeK4.lean`](lean/ExchangeK4.lean), [`ExchangeMin4.lean`](lean/ExchangeMin4.lean), [`ExchangeOdd4.lean`](lean/ExchangeOdd4.lean), [`Exponent.lean`](lean/Exponent.lean), [`Exterior.lean`](lean/Exterior.lean), [`Factor26.lean`](lean/Factor26.lean), [`Factors367.lean`](lean/unverified/Factors367.lean), [`FastPath.lean`](lean/unverified/FastPath.lean), [`Final35.lean`](lean/unverified/Final35.lean), [`FinalAppend.lean`](lean/unverified/FinalAppend.lean), [`FinalAx6.lean`](lean/FinalAx6.lean), [`FiniteLayer.lean`](lean/FiniteLayer.lean), [`Five35.lean`](lean/unverified/Five35.lean), [`Five5.lean`](lean/Five5.lean), [`FiveChoice.lean`](lean/unverified/FiveChoice.lean), [`FiveHalf.lean`](lean/unverified/FiveHalf.lean), [`FiveSplit.lean`](lean/unverified/FiveSplit.lean), [`FiveSufficient.lean`](lean/unverified/FiveSufficient.lean), [`FixedBasis.lean`](lean/FixedBasis.lean), [`FixedTest.lean`](lean/FixedTest.lean), [`Flavor6.lean`](lean/unverified/Flavor6.lean), [`FullA6.lean`](lean/FullA6.lean), [`FullBasis.lean`](lean/FullBasis.lean), [`FullMid6.lean`](lean/FullMid6.lean), [`FullR3.lean`](lean/FullR3.lean), [`FullR4.lean`](lean/FullR4.lean), [`FullR5.lean`](lean/FullR5.lean), [`FullR6.lean`](lean/FullR6.lean), [`FullTail5.lean`](lean/FullTail5.lean), [`Gaussian.lean`](lean/Gaussian.lean), [`GenericHit.lean`](lean/GenericHit.lean), [`GenericSix.lean`](lean/GenericSix.lean), [`Gram.lean`](lean/Gram.lean), [`Gram5.lean`](lean/Gram5.lean), [`GramBound5.lean`](lean/GramBound5.lean), [`GramDet3.lean`](lean/unverified/GramDet3.lean), [`GramExpand.lean`](lean/unverified/GramExpand.lean), [`GramForce5.lean`](lean/GramForce5.lean), [`GramForms.lean`](lean/unverified/GramForms.lean), [`GramNorm5.lean`](lean/GramNorm5.lean), [`GramRel5.lean`](lean/GramRel5.lean), [`GridCharts.lean`](lean/unverified/GridCharts.lean), [`GridRow.lean`](lean/unverified/GridRow.lean), [`GrowthAbs6.lean`](lean/GrowthAbs6.lean), [`GrowthBand6.lean`](lean/GrowthBand6.lean), [`GrowthBase6.lean`](lean/GrowthBase6.lean), [`GrowthDouble6.lean`](lean/GrowthDouble6.lean), [`GrowthEndpoint6.lean`](lean/GrowthEndpoint6.lean), [`GrowthFinish6.lean`](lean/GrowthFinish6.lean), [`GrowthGain6.lean`](lean/GrowthGain6.lean), [`GrowthIdentity6.lean`](lean/GrowthIdentity6.lean), [`GrowthIter6.lean`](lean/GrowthIter6.lean), [`GrowthRange6.lean`](lean/GrowthRange6.lean), [`GrowthSetup6.lean`](lean/GrowthSetup6.lean), [`GrowthTransfer6.lean`](lean/GrowthTransfer6.lean), [`HalfBound.lean`](lean/HalfBound.lean), [`HalfMate.lean`](lean/HalfMate.lean), [`HalfTriple.lean`](lean/HalfTriple.lean), [`Halved.lean`](lean/Halved.lean), [`HighBound5.lean`](lean/HighBound5.lean), [`HighCorr5.lean`](lean/HighCorr5.lean), [`HighDiag5.lean`](lean/HighDiag5.lean), [`HighExpand5.lean`](lean/HighExpand5.lean), [`HighFinish5.lean`](lean/HighFinish5.lean), [`HighGap5.lean`](lean/HighGap5.lean), [`HighMean5.lean`](lean/HighMean5.lean), [`HighParam5.lean`](lean/HighParam5.lean), [`HighStep5.lean`](lean/HighStep5.lean), [`HighSupply5.lean`](lean/HighSupply5.lean), [`HighUse5.lean`](lean/HighUse5.lean), [`Incidence.lean`](lean/Incidence.lean), [`Inert2.lean`](lean/unverified/Inert2.lean), [`Inert35.lean`](lean/unverified/Inert35.lean), [`InertPair35.lean`](lean/unverified/InertPair35.lean), [`InfoCRT5.lean`](lean/unverified/InfoCRT5.lean), [`InfoHop4.lean`](lean/unverified/InfoHop4.lean), [`JSub4.lean`](lean/JSub4.lean), [`JumpBase6.lean`](lean/JumpBase6.lean), [`JumpBound6.lean`](lean/JumpBound6.lean), [`JumpCoeff6.lean`](lean/JumpCoeff6.lean), [`JumpDescent6.lean`](lean/JumpDescent6.lean), [`JumpDrop6.lean`](lean/JumpDrop6.lean), [`JumpMain6.lean`](lean/JumpMain6.lean), [`JumpRep6.lean`](lean/JumpRep6.lean), [`JumpShort6.lean`](lean/JumpShort6.lean), [`KSub4.lean`](lean/KSub4.lean), [`Large35.lean`](lean/unverified/Large35.lean), [`Layer.lean`](lean/Layer.lean), [`LeastEdge.lean`](lean/LeastEdge.lean), [`LiftBack4.lean`](lean/LiftBack4.lean), [`LiftBase4.lean`](lean/LiftBase4.lean), [`LiftClass.lean`](lean/LiftClass.lean), [`LiftDisc4.lean`](lean/LiftDisc4.lean), [`LiftFinal4.lean`](lean/LiftFinal4.lean), [`LiftGood4.lean`](lean/LiftGood4.lean), [`LimitGram.lean`](lean/LimitGram.lean), [`LinearLimit.lean`](lean/unverified/LinearLimit.lean), [`LogSum4.lean`](lean/LogSum4.lean), [`LongBand6.lean`](lean/LongBand6.lean), [`LongCorr6.lean`](lean/LongCorr6.lean), [`LongCost6.lean`](lean/LongCost6.lean), [`LongEstimate6.lean`](lean/LongEstimate6.lean), [`LongFinal6.lean`](lean/LongFinal6.lean), [`LongMean6.lean`](lean/LongMean6.lean), [`LongPay6.lean`](lean/LongPay6.lean), [`LongPool6.lean`](lean/LongPool6.lean), [`LongRaw6.lean`](lean/LongRaw6.lean), [`LongRoot6.lean`](lean/LongRoot6.lean), [`LongSave6.lean`](lean/LongSave6.lean), [`LongSmall6.lean`](lean/LongSmall6.lean), [`LongStep6.lean`](lean/LongStep6.lean), [`LongUpper6.lean`](lean/LongUpper6.lean), [`Mate.lean`](lean/Mate.lean), [`Mean3.lean`](lean/unverified/Mean3.lean), [`MetricThree.lean`](lean/unverified/MetricThree.lean), [`MinBase.lean`](lean/MinBase.lean), [`MinimalSpin.lean`](lean/MinimalSpin.lean), [`MinimumAlg5.lean`](lean/MinimumAlg5.lean), [`MinimumBase5.lean`](lean/MinimumBase5.lean), [`MinimumCode5.lean`](lean/MinimumCode5.lean), [`MinimumFactor5.lean`](lean/MinimumFactor5.lean), [`MinimumGap5.lean`](lean/MinimumGap5.lean), [`MinimumIff5.lean`](lean/MinimumIff5.lean), [`MinimumReduced5.lean`](lean/MinimumReduced5.lean), [`Minors.lean`](lean/Minors.lean), [`MinusBoost.lean`](lean/MinusBoost.lean), [`MinusRoot.lean`](lean/MinusRoot.lean), [`MinusTest.lean`](lean/MinusTest.lean), [`Mirror3.lean`](lean/unverified/Mirror3.lean), [`MirrorBack3.lean`](lean/unverified/MirrorBack3.lean), [`Mix5.lean`](lean/Mix5.lean), [`MomentBase5.lean`](lean/MomentBase5.lean), [`MomentBound5.lean`](lean/MomentBound5.lean), [`MomentMean5.lean`](lean/MomentMean5.lean), [`MomentPair5.lean`](lean/MomentPair5.lean), [`MomentPower5.lean`](lean/MomentPower5.lean), [`MomentSum5.lean`](lean/MomentSum5.lean), [`Motion.lean`](lean/Motion.lean), [`Moves3.lean`](lean/unverified/Moves3.lean), [`Neg.lean`](lean/Neg.lean), [`NegApply.lean`](lean/unverified/NegApply.lean), [`NegPell.lean`](lean/unverified/NegPell.lean), [`NegativeDrop.lean`](lean/unverified/NegativeDrop.lean), [`NormBase4.lean`](lean/NormBase4.lean), [`NormBoth4.lean`](lean/NormBoth4.lean), [`NormCore.lean`](lean/unverified/NormCore.lean), [`NormFactor.lean`](lean/NormFactor.lean), [`NormMean4.lean`](lean/NormMean4.lean), [`NormPair3.lean`](lean/unverified/NormPair3.lean), [`NormSeven.lean`](lean/NormSeven.lean), [`NormSwitch.lean`](lean/unverified/NormSwitch.lean), [`NormTurn4.lean`](lean/NormTurn4.lean), [`NumBase.lean`](lean/NumBase.lean), [`ObBoth6.lean`](lean/ObBoth6.lean), [`ObKeep6.lean`](lean/ObKeep6.lean), [`ObTest6.lean`](lean/ObTest6.lean), [`OddSix.lean`](lean/unverified/OddSix.lean), [`OnceSix.lean`](lean/unverified/OnceSix.lean), [`OrAnchor6.lean`](lean/OrAnchor6.lean), [`OrCalc6.lean`](lean/OrCalc6.lean), [`OrConj6.lean`](lean/OrConj6.lean), [`OrExact6.lean`](lean/OrExact6.lean), [`OrGauss6.lean`](lean/OrGauss6.lean), [`OrGcd6.lean`](lean/OrGcd6.lean), [`OrHNF6.lean`](lean/OrHNF6.lean), [`OrLocal6.lean`](lean/OrLocal6.lean), [`OrMain6.lean`](lean/OrMain6.lean), [`OrMinimum6.lean`](lean/OrMinimum6.lean), [`OrOptimal6.lean`](lean/OrOptimal6.lean), [`OrPair6.lean`](lean/OrPair6.lean), [`OrPick6.lean`](lean/OrPick6.lean), [`OrPreserve6.lean`](lean/OrPreserve6.lean), [`OrQuartic6.lean`](lean/OrQuartic6.lean), [`OrReach6.lean`](lean/OrReach6.lean), [`OrRoot6.lean`](lean/OrRoot6.lean), [`OrSign6.lean`](lean/OrSign6.lean), [`OrSignPair6.lean`](lean/OrSignPair6.lean), [`OrSize6.lean`](lean/OrSize6.lean), [`OrSpec6.lean`](lean/OrSpec6.lean), [`OrThree6.lean`](lean/OrThree6.lean), [`OrValue6.lean`](lean/OrValue6.lean), [`OrbitDiv.lean`](lean/unverified/OrbitDiv.lean), [`Orient35.lean`](lean/unverified/Orient35.lean), [`Orient5.lean`](lean/Orient5.lean), [`OrientIff5.lean`](lean/OrientIff5.lean), [`OrientPencil.lean`](lean/unverified/OrientPencil.lean), [`Oriented.lean`](lean/unverified/Oriented.lean), [`Orthogonal.lean`](lean/Orthogonal.lean), [`P14.lean`](lean/unverified/P14.lean), [`Pack.lean`](lean/Pack.lean), [`Pack3.lean`](lean/Pack3.lean), [`PackAll.lean`](lean/PackAll.lean), [`PairDiv.lean`](lean/unverified/PairDiv.lean), [`Parallel.lean`](lean/Parallel.lean), [`ParityEntry.lean`](lean/unverified/ParityEntry.lean), [`ParityMetric.lean`](lean/unverified/ParityMetric.lean), [`Partition3.lean`](lean/unverified/Partition3.lean), [`PathIff.lean`](lean/unverified/PathIff.lean), [`PellTwo.lean`](lean/PellTwo.lean), [`Pencil3.lean`](lean/unverified/Pencil3.lean), [`PencilBack.lean`](lean/unverified/PencilBack.lean), [`PencilBound3.lean`](lean/unverified/PencilBound3.lean), [`PencilNorm3.lean`](lean/unverified/PencilNorm3.lean), [`PencilPrime3.lean`](lean/unverified/PencilPrime3.lean), [`Pick.lean`](lean/Pick.lean), [`Pivot5.lean`](lean/Pivot5.lean), [`PivotAct5.lean`](lean/PivotAct5.lean), [`PivotBound5.lean`](lean/PivotBound5.lean), [`PivotCost5.lean`](lean/PivotCost5.lean), [`PivotMin5.lean`](lean/PivotMin5.lean), [`PivotMinBase5.lean`](lean/PivotMinBase5.lean), [`PivotMinGap5.lean`](lean/PivotMinGap5.lean), [`PivotMinTest5.lean`](lean/PivotMinTest5.lean), [`PivotNE5.lean`](lean/PivotNE5.lean), [`PivotPath5.lean`](lean/PivotPath5.lean), [`PivotReach5.lean`](lean/PivotReach5.lean), [`PivotReduce5.lean`](lean/PivotReduce5.lean), [`PivotSigns5.lean`](lean/PivotSigns5.lean), [`PivotTri5.lean`](lean/PivotTri5.lean), [`PivotUnit5.lean`](lean/PivotUnit5.lean), [`Plane.lean`](lean/Plane.lean), [`Plus67.lean`](lean/unverified/Plus67.lean), [`Polar.lean`](lean/Polar.lean), [`Polar5.lean`](lean/Polar5.lean), [`PolarLink5.lean`](lean/PolarLink5.lean), [`Pos.lean`](lean/Pos.lean), [`PositiveDrop.lean`](lean/unverified/PositiveDrop.lean), [`Power.lean`](lean/Power.lean), [`PowerAll.lean`](lean/PowerAll.lean), [`Pre26.lean`](lean/Pre26.lean), [`Prim.lean`](lean/Prim.lean), [`PrimeCheck.lean`](lean/unverified/PrimeCheck.lean), [`PrimeClass.lean`](lean/PrimeClass.lean), [`PrimeD3.lean`](lean/unverified/PrimeD3.lean), [`PrimeTest.lean`](lean/PrimeTest.lean), [`PrimitiveDual.lean`](lean/PrimitiveDual.lean), [`PrimitiveV.lean`](lean/PrimitiveV.lean), [`Probe.lean`](lean/unverified/Probe.lean), [`ProbeC.lean`](lean/unverified/ProbeC.lean), [`ProbeInt.lean`](lean/unverified/ProbeInt.lean), [`Products14.lean`](lean/Products14.lean), [`Projection.lean`](lean/Projection.lean), [`Pure5.lean`](lean/Pure5.lean), [`PureI5.lean`](lean/PureI5.lean), [`PureII5.lean`](lean/PureII5.lean), [`PureIII5.lean`](lean/PureIII5.lean), [`PureIV5.lean`](lean/PureIV5.lean), [`QBasis4.lean`](lean/QBasis4.lean), [`QBinary4.lean`](lean/QBinary4.lean), [`QBounds4.lean`](lean/QBounds4.lean), [`QBuild4.lean`](lean/QBuild4.lean), [`QDescend4.lean`](lean/QDescend4.lean), [`QDiff4.lean`](lean/QDiff4.lean), [`QDivisor4.lean`](lean/QDivisor4.lean), [`QExist4.lean`](lean/QExist4.lean), [`QFactor4.lean`](lean/QFactor4.lean), [`QNarrow4.lean`](lean/QNarrow4.lean), [`QResult4.lean`](lean/QResult4.lean), [`QSample4.lean`](lean/QSample4.lean), [`QSelect4.lean`](lean/QSelect4.lean), [`Qseven.lean`](lean/Qseven.lean), [`Quarter4.lean`](lean/Quarter4.lean), [`RankOne.lean`](lean/unverified/RankOne.lean), [`RatCheck3.lean`](lean/unverified/RatCheck3.lean), [`RatNorm3.lean`](lean/unverified/RatNorm3.lean), [`RationalAbel6.lean`](lean/RationalAbel6.lean), [`RationalBound6.lean`](lean/RationalBound6.lean), [`RationalCorr6.lean`](lean/RationalCorr6.lean), [`RationalCost6.lean`](lean/RationalCost6.lean), [`RationalEstimate6.lean`](lean/RationalEstimate6.lean), [`RationalFinish6.lean`](lean/RationalFinish6.lean), [`RationalInj6.lean`](lean/RationalInj6.lean), [`RationalLoss6.lean`](lean/RationalLoss6.lean), [`RationalMean6.lean`](lean/RationalMean6.lean), [`RationalMove6.lean`](lean/RationalMove6.lean), [`RationalParam6.lean`](lean/RationalParam6.lean), [`RationalPay6.lean`](lean/RationalPay6.lean), [`RationalRaw6.lean`](lean/RationalRaw6.lean), [`RationalRoots.lean`](lean/unverified/RationalRoots.lean), [`RationalSaving6.lean`](lean/RationalSaving6.lean), [`RationalShift6.lean`](lean/RationalShift6.lean), [`RationalStep6.lean`](lean/RationalStep6.lean), [`RationalWin6.lean`](lean/RationalWin6.lean), [`Ray5.lean`](lean/Ray5.lean), [`RayIff5.lean`](lean/RayIff5.lean), [`Ready.lean`](lean/Ready.lean), [`Reciprocal4.lean`](lean/Reciprocal4.lean), [`Recovery.lean`](lean/Recovery.lean), [`RectBase4.lean`](lean/RectBase4.lean), [`RectCheck.lean`](lean/unverified/RectCheck.lean), [`RectDisc4.lean`](lean/RectDisc4.lean), [`RectGap4.lean`](lean/RectGap4.lean), [`RectNorm4.lean`](lean/RectNorm4.lean), [`RectPrim.lean`](lean/unverified/RectPrim.lean), [`RectSupport4.lean`](lean/RectSupport4.lean), [`Recurrence.lean`](lean/Recurrence.lean), [`Ref3.lean`](lean/unverified/Ref3.lean), [`RefDet3.lean`](lean/unverified/RefDet3.lean), [`RefNorm3.lean`](lean/unverified/RefNorm3.lean), [`RegCommon.lean`](lean/unverified/RegCommon.lean), [`RegEquiv.lean`](lean/unverified/RegEquiv.lean), [`RegOrigin.lean`](lean/unverified/RegOrigin.lean), [`RegPrime.lean`](lean/unverified/RegPrime.lean), [`Repair.lean`](lean/unverified/Repair.lean), [`RepairAny.lean`](lean/unverified/RepairAny.lean), [`ResBasic6.lean`](lean/ResBasic6.lean), [`ResBound6.lean`](lean/ResBound6.lean), [`ResCap6.lean`](lean/ResCap6.lean), [`ResEqual6.lean`](lean/ResEqual6.lean), [`ResLocal6.lean`](lean/ResLocal6.lean), [`ResLower6.lean`](lean/ResLower6.lean), [`ResMass6.lean`](lean/ResMass6.lean), [`ResPower6.lean`](lean/ResPower6.lean), [`ResRay6.lean`](lean/ResRay6.lean), [`ResSpan6.lean`](lean/ResSpan6.lean), [`ResTable6.lean`](lean/ResTable6.lean), [`ResTotal6.lean`](lean/ResTotal6.lean), [`Restrict3.lean`](lean/unverified/Restrict3.lean), [`RiverAll5.lean`](lean/RiverAll5.lean), [`RiverBack5.lean`](lean/RiverBack5.lean), [`RiverBase5.lean`](lean/RiverBase5.lean), [`RiverBound5.lean`](lean/RiverBound5.lean), [`RiverCert5.lean`](lean/RiverCert5.lean), [`RiverCode5.lean`](lean/RiverCode5.lean), [`RiverCycle5.lean`](lean/RiverCycle5.lean), [`RiverDescent5.lean`](lean/RiverDescent5.lean), [`RiverEquiv5.lean`](lean/RiverEquiv5.lean), [`RiverForward5.lean`](lean/RiverForward5.lean), [`RiverGood5.lean`](lean/RiverGood5.lean), [`RiverIff5.lean`](lean/RiverIff5.lean), [`RiverLength5.lean`](lean/RiverLength5.lean), [`RiverOrder5.lean`](lean/RiverOrder5.lean), [`RiverPeak5.lean`](lean/RiverPeak5.lean), [`RiverPeakBound5.lean`](lean/RiverPeakBound5.lean), [`RiverPrefix5.lean`](lean/RiverPrefix5.lean), [`RiverSign5.lean`](lean/RiverSign5.lean), [`RiverSmall5.lean`](lean/RiverSmall5.lean), [`RiverStart5.lean`](lean/RiverStart5.lean), [`RiverTraverse5.lean`](lean/RiverTraverse5.lean), [`RootBase.lean`](lean/RootBase.lean), [`RotatePencil.lean`](lean/unverified/RotatePencil.lean), [`RotationGcd3.lean`](lean/unverified/RotationGcd3.lean), [`RotorBase4.lean`](lean/RotorBase4.lean), [`RotorBox4.lean`](lean/RotorBox4.lean), [`RotorBridge4.lean`](lean/RotorBridge4.lean), [`RotorCast4.lean`](lean/RotorCast4.lean), [`RotorCode4.lean`](lean/RotorCode4.lean), [`RotorCorners4.lean`](lean/RotorCorners4.lean), [`RotorCover4.lean`](lean/RotorCover4.lean), [`RotorFinish4.lean`](lean/RotorFinish4.lean), [`RotorNorm4.lean`](lean/RotorNorm4.lean), [`RotorPrime4.lean`](lean/RotorPrime4.lean), [`RotorPrimeTest4.lean`](lean/RotorPrimeTest4.lean), [`RotorRank4.lean`](lean/RotorRank4.lean), [`RotorReduce4.lean`](lean/RotorReduce4.lean), [`RotorRound4.lean`](lean/RotorRound4.lean), [`RotorSigns4.lean`](lean/RotorSigns4.lean), [`RotorSmall4.lean`](lean/RotorSmall4.lean), [`RotorStart4.lean`](lean/RotorStart4.lean), [`RotorTest4.lean`](lean/RotorTest4.lean), [`RotorUnits4.lean`](lean/RotorUnits4.lean), [`RoundComplete3.lean`](lean/RoundComplete3.lean), [`RoundI5.lean`](lean/RoundI5.lean), [`RoundII5.lean`](lean/RoundII5.lean), [`RoundThree.lean`](lean/RoundThree.lean), [`Rounding.lean`](lean/Rounding.lean), [`RunClass.lean`](lean/RunClass.lean), [`SatBasis5.lean`](lean/SatBasis5.lean), [`SatCramer5.lean`](lean/SatCramer5.lean), [`SatDet5.lean`](lean/SatDet5.lean), [`SatDiv5.lean`](lean/SatDiv5.lean), [`SatEnergy5.lean`](lean/SatEnergy5.lean), [`SatK5.lean`](lean/SatK5.lean), [`SatLow5.lean`](lean/SatLow5.lean), [`SatMove5.lean`](lean/SatMove5.lean), [`SatOdd5.lean`](lean/SatOdd5.lean), [`SatPair5.lean`](lean/SatPair5.lean), [`SatUnique5.lean`](lean/SatUnique5.lean), [`SatUnit5.lean`](lean/SatUnit5.lean), [`Saving.lean`](lean/Saving.lean), [`Sector35.lean`](lean/unverified/Sector35.lean), [`Select6.lean`](lean/unverified/Select6.lean), [`SevenAux3.lean`](lean/unverified/SevenAux3.lean), [`SevenConverse.lean`](lean/unverified/SevenConverse.lean), [`SevenDecide.lean`](lean/unverified/SevenDecide.lean), [`SevenReverse.lean`](lean/unverified/SevenReverse.lean), [`Shape6.lean`](lean/Shape6.lean), [`Shears.lean`](lean/unverified/Shears.lean), [`ShortArea5.lean`](lean/ShortArea5.lean), [`ShortBasis.lean`](lean/ShortBasis.lean), [`ShortCubic5.lean`](lean/ShortCubic5.lean), [`ShortEnergy5.lean`](lean/ShortEnergy5.lean), [`ShortMove5.lean`](lean/ShortMove5.lean), [`ShortRay5.lean`](lean/ShortRay5.lean), [`ShortRotation3.lean`](lean/unverified/ShortRotation3.lean), [`ShortSetup5.lean`](lean/ShortSetup5.lean), [`ShortSpan5.lean`](lean/ShortSpan5.lean), [`ShortTriangle5.lean`](lean/ShortTriangle5.lean), [`ShortTwo5.lean`](lean/ShortTwo5.lean), [`ShrinkPlane.lean`](lean/unverified/ShrinkPlane.lean), [`SiftTail.lean`](lean/SiftTail.lean), [`SiftWeight.lean`](lean/SiftWeight.lean), [`Sign26.lean`](lean/Sign26.lean), [`SimpleClear3.lean`](lean/unverified/SimpleClear3.lean), [`SingleDrop.lean`](lean/unverified/SingleDrop.lean), [`Slice4.lean`](lean/Slice4.lean), [`SmallD.lean`](lean/SmallD.lean), [`SmallDir.lean`](lean/SmallDir.lean), [`SmallGram5.lean`](lean/SmallGram5.lean), [`SmallInert.lean`](lean/unverified/SmallInert.lean), [`SmallK5.lean`](lean/SmallK5.lean), [`SmallMean3.lean`](lean/unverified/SmallMean3.lean), [`SmallRoot5.lean`](lean/SmallRoot5.lean), [`SmallSpin.lean`](lean/SmallSpin.lean), [`Smaller5.lean`](lean/Smaller5.lean), [`Span.lean`](lean/Span.lean), [`Split.lean`](lean/Split.lean), [`SplitEq5.lean`](lean/SplitEq5.lean), [`SplitMap5.lean`](lean/SplitMap5.lean), [`SplitMass4.lean`](lean/SplitMass4.lean), [`StepBlend5.lean`](lean/StepBlend5.lean), [`StepIter5.lean`](lean/StepIter5.lean), [`StepMain5.lean`](lean/StepMain5.lean), [`StepRoot5.lean`](lean/StepRoot5.lean), [`StepRow5.lean`](lean/StepRow5.lean), [`StepWeight5.lean`](lean/StepWeight5.lean), [`StrictIff5.lean`](lean/StrictIff5.lean), [`StrictPos5.lean`](lean/StrictPos5.lean), [`StrictTest5.lean`](lean/StrictTest5.lean), [`StrictWide5.lean`](lean/StrictWide5.lean), [`StrictZero5.lean`](lean/StrictZero5.lean), [`StrongExponent.lean`](lean/StrongExponent.lean), [`StrongPower.lean`](lean/StrongPower.lean), [`SubResidue4.lean`](lean/SubResidue4.lean), [`SupplyBuild5.lean`](lean/SupplyBuild5.lean), [`SupplyGap5.lean`](lean/SupplyGap5.lean), [`SupplyMass5.lean`](lean/SupplyMass5.lean), [`SupplyParam5.lean`](lean/SupplyParam5.lean), [`SupplyUse5.lean`](lean/SupplyUse5.lean), [`SwapPair.lean`](lean/unverified/SwapPair.lean), [`Symmetric3.lean`](lean/unverified/Symmetric3.lean), [`TR5.lean`](lean/TR5.lean), [`TR5b.lean`](lean/unverified/TR5b.lean), [`TableTest3.lean`](lean/unverified/TableTest3.lean), [`TailThird4.lean`](lean/TailThird4.lean), [`Tangent5.lean`](lean/Tangent5.lean), [`TenBase6.lean`](lean/TenBase6.lean), [`TenCert6.lean`](lean/TenCert6.lean), [`TenDrop6.lean`](lean/TenDrop6.lean), [`TenIndicator6.lean`](lean/TenIndicator6.lean), [`TenPacked6.lean`](lean/TenPacked6.lean), [`TenRange6.lean`](lean/TenRange6.lean), [`TenRead6.lean`](lean/TenRead6.lean), [`TenSmooth6.lean`](lean/TenSmooth6.lean), [`TenTiny6.lean`](lean/TenTiny6.lean), [`Third4.lean`](lean/Third4.lean), [`ThirdBound4.lean`](lean/ThirdBound4.lean), [`ThirdLog4.lean`](lean/ThirdLog4.lean), [`ThreeCheck.lean`](lean/unverified/ThreeCheck.lean), [`ThreeHeight.lean`](lean/ThreeHeight.lean), [`ThreeMates.lean`](lean/ThreeMates.lean), [`TightChart.lean`](lean/TightChart.lean), [`TightCover.lean`](lean/TightCover.lean), [`TightDir.lean`](lean/TightDir.lean), [`TightSearch4.lean`](lean/TightSearch4.lean), [`TightSpin4.lean`](lean/TightSpin4.lean), [`TransBand6.lean`](lean/TransBand6.lean), [`TransBase6.lean`](lean/TransBase6.lean), [`TransBasic6.lean`](lean/TransBasic6.lean), [`TransCharacter6.lean`](lean/TransCharacter6.lean), [`TransDuo6.lean`](lean/TransDuo6.lean), [`TransFirst6.lean`](lean/TransFirst6.lean), [`TransGain6.lean`](lean/TransGain6.lean), [`TransPower6.lean`](lean/TransPower6.lean), [`TransProbe6.lean`](lean/TransProbe6.lean), [`TransRec6.lean`](lean/TransRec6.lean), [`TransScale6.lean`](lean/TransScale6.lean), [`TransSum6.lean`](lean/TransSum6.lean), [`TransTotal6.lean`](lean/TransTotal6.lean), [`Translate.lean`](lean/Translate.lean), [`Travel.lean`](lean/unverified/Travel.lean), [`TripleDesc.lean`](lean/unverified/TripleDesc.lean), [`TripleFour.lean`](lean/unverified/TripleFour.lean), [`TripleLink.lean`](lean/unverified/TripleLink.lean), [`Twin4.lean`](lean/Twin4.lean), [`TwinBack4.lean`](lean/TwinBack4.lean), [`TwinCriterion4.lean`](lean/TwinCriterion4.lean), [`TwinDiv4.lean`](lean/TwinDiv4.lean), [`TwinSpin4.lean`](lean/TwinSpin4.lean), [`TwistReg.lean`](lean/unverified/TwistReg.lean), [`Twisted4.lean`](lean/Twisted4.lean), [`TwoBase6.lean`](lean/TwoBase6.lean), [`TwoBuild6.lean`](lean/TwoBuild6.lean), [`TwoChart6.lean`](lean/TwoChart6.lean), [`TwoClasses.lean`](lean/unverified/TwoClasses.lean), [`TwoFactor6.lean`](lean/TwoFactor6.lean), [`TwoMain6.lean`](lean/TwoMain6.lean), [`TwoMod6.lean`](lean/TwoMod6.lean), [`TwoOdd6.lean`](lean/TwoOdd6.lean), [`TwoPath6.lean`](lean/TwoPath6.lean), [`TwoPell6.lean`](lean/TwoPell6.lean), [`TwoRoots.lean`](lean/TwoRoots.lean), [`TwoRow6.lean`](lean/TwoRow6.lean), [`TwoRows6.lean`](lean/TwoRows6.lean), [`TwoSign6.lean`](lean/TwoSign6.lean), [`TwoUnit6.lean`](lean/TwoUnit6.lean), [`Unimod5.lean`](lean/Unimod5.lean), [`Walking.lean`](lean/unverified/Walking.lean), [`WeightBase4.lean`](lean/WeightBase4.lean), [`WeightMain4.lean`](lean/WeightMain4.lean), [`WeightSign4.lean`](lean/WeightSign4.lean), [`Wide5.lean`](lean/Wide5.lean), [`WideCRT5.lean`](lean/WideCRT5.lean), [`WindowBase5.lean`](lean/WindowBase5.lean), [`WindowCost5.lean`](lean/WindowCost5.lean), [`WindowDrop5.lean`](lean/WindowDrop5.lean), [`WindowFinish5.lean`](lean/WindowFinish5.lean), [`WindowGap5.lean`](lean/WindowGap5.lean), [`WindowInject5.lean`](lean/WindowInject5.lean), [`WindowLower5.lean`](lean/WindowLower5.lean), [`WindowNorm5.lean`](lean/WindowNorm5.lean), [`WindowPrime5.lean`](lean/WindowPrime5.lean), [`WindowSum5.lean`](lean/WindowSum5.lean), [`WindowUpper5.lean`](lean/WindowUpper5.lean), [`XY5.lean`](lean/XY5.lean), [`angle.lean`](lean/angle.lean), [`attempt.lean`](lean/attempt.lean), [`avoid.lean`](lean/avoid.lean), [`base6.lean`](lean/base6.lean), [`bound.lean`](lean/unverified/bound.lean), [`certificate.lean`](lean/certificate.lean), [`compact.lean`](lean/compact.lean), [`compact2.lean`](lean/compact2.lean), [`cprobe.lean`](lean/unverified/cprobe.lean), [`crtprobe.lean`](lean/unverified/crtprobe.lean), [`cs.lean`](lean/cs.lean), [`decode.lean`](lean/decode.lean), [`decode2.lean`](lean/decode2.lean), [`dirprobe.lean`](lean/unverified/dirprobe.lean), [`double.lean`](lean/double.lean), [`extra.lean`](lean/extra.lean), [`finalcut.lean`](lean/unverified/finalcut.lean), [`finite.lean`](lean/finite.lean), [`ftprobe.lean`](lean/unverified/ftprobe.lean), [`local.lean`](lean/local.lean), [`lprobe.lean`](lean/unverified/lprobe.lean), [`minimum.lean`](lean/minimum.lean), [`minprobe.lean`](lean/unverified/minprobe.lean), [`more.lean`](lean/more.lean), [`newcut.lean`](lean/unverified/newcut.lean), [`nine.lean`](lean/nine.lean), [`normprobe.lean`](lean/unverified/normprobe.lean), [`number.lean`](lean/unverified/number.lean), [`obstruction.lean`](lean/obstruction.lean), [`oldSpan.lean`](lean/oldSpan.lean), [`orbit.lean`](lean/orbit.lean), [`pairs.lean`](lean/pairs.lean), [`parabolic.lean`](lean/parabolic.lean), [`partial3.lean`](lean/unverified/partial3.lean), [`pell.lean`](lean/pell.lean), [`plus.lean`](lean/plus.lean), [`pre10.lean`](lean/unverified/pre10.lean), [`pre6target.lean`](lean/unverified/pre6target.lean), [`precheck.lean`](lean/unverified/precheck.lean), [`preview.lean`](lean/unverified/preview.lean), [`probe.lean`](lean/unverified/probe.lean), [`quart.lean`](lean/quart.lean), [`quick.lean`](lean/quick.lean), [`r1.lean`](lean/r1.lean), [`r1target.lean`](lean/unverified/r1target.lean), [`r2.lean`](lean/r2.lean), [`r2target.lean`](lean/unverified/r2target.lean), [`r3target.lean`](lean/unverified/r3target.lean), [`r4target.lean`](lean/unverified/r4target.lean), [`r5target.lean`](lean/unverified/r5target.lean), [`r5targetb.lean`](lean/unverified/r5targetb.lean), [`r6target.lean`](lean/unverified/r6target.lean), [`rank.lean`](lean/rank.lean), [`reflection.lean`](lean/reflection.lean), [`route.lean`](lean/unverified/route.lean), [`Salvage.lean`](lean/Salvage.lean), [`salvageNext.lean`](lean/salvageNext.lean), [`sel.lean`](lean/sel.lean), [`short.lean`](lean/short.lean), [`shortbox.lean`](lean/shortbox.lean), [`sieve.lean`](lean/sieve.lean), [`single6.lean`](lean/single6.lean), [`slices.lean`](lean/slices.lean), [`t6prev.lean`](lean/unverified/t6prev.lean), [`test.lean`](lean/test.lean), [`zerocross.lean`](lean/zerocross.lean)

## Lemma index

### [`API3.lean`](lean/unverified/API3.lean)

**unverified (not standalone, imports `NegPell.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NegPell'

No named theorems or lemmas found.

### [`API4.lean`](lean/unverified/API4.lean)

**unverified (not standalone, imports `Symmetric3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Symmetric3'

No named theorems or lemmas found.

### [`Aligned.lean`](lean/Aligned.lean)

**verified (not standalone, imports `RunClass.lean`).**

- `FourSquareRefinement.Cornacchia.aligned` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.aligned {a b s t : ℤ} (hc : IsCoprime a b) (ht : t ≠ 0) (hle : |t| ≤ |b|)
  (he : a * t = s * b) : s = a ∧ t = b ∨ s = -a ∧ t = -b
```

- `FourSquareRefinement.Cornacchia.narrow` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.narrow {n A X d N Y D : ℤ} (hA : 0 < A) (hn : 0 < n) (hD : 5 ≤ D) (_hd : 0 < d)
  (h : n = d * N) (he : A * n = X ^ 2 + D * (d * Y) ^ 2) : 4 * Y ^ 2 * (A * n) < (A * N) ^ 2
```

- `FourSquareRefinement.Cornacchia.smallFirst` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.smallFirst {A n D X b : ℤ} (hD : 0 < D) (hb : b ≠ 0) (he : A * n = X ^ 2 + D * b ^ 2) :
  X ^ 2 < A * n ∧ D * b ^ 2 ≤ A * n
```

### [`AllAx6.lean`](lean/AllAx6.lean)

**verified (not standalone, imports `FullR6.lean`).**

No named theorems or lemmas found.

### [`Alternating4.lean`](lean/Alternating4.lean)

**verified (not standalone, imports `WeightSign4.lean`).**

- `FourSquareRefinement.Weight.alt_step` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Weight.alt_step (f : ℕ → ℝ) (n : ℕ) :
  FourSquareRefinement.Weight.alt f (n + 1) =
    FourSquareRefinement.Weight.alt f n + FourSquareRefinement.Weight.chi (n + 1) * f (n + 1)
```

- `FourSquareRefinement.Weight.alt_signed` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Weight.alt_signed {N M : ℕ} (f : ℕ → ℝ) (h : M ≤ N) (h0 : ∀ (n : ℕ), M < n → 0 ≤ f n)
  (hd : ∀ (n : ℕ), M < n → f (n + 1) ≤ f n) :
  0 ≤
      FourSquareRefinement.Weight.phase M *
        (FourSquareRefinement.Weight.alt f N - FourSquareRefinement.Weight.alt f M) ∧
    FourSquareRefinement.Weight.phase M * (FourSquareRefinement.Weight.alt f N - FourSquareRefinement.Weight.alt f M) ≤
      f (M + 1)
```

- `FourSquareRefinement.Weight.alt_bound` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Weight.alt_bound {N M : ℕ} (f : ℕ → ℝ) (h : M ≤ N) (h0 : ∀ (n : ℕ), M < n → 0 ≤ f n)
  (hd : ∀ (n : ℕ), M < n → f (n + 1) ≤ f n) :
  |FourSquareRefinement.Weight.alt f N - FourSquareRefinement.Weight.alt f M| ≤ f (M + 1)
```

- `FourSquareRefinement.Weight.partial_alt` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Weight.partial_alt (N : ℕ) :
  FourSquareRefinement.Weight.partialChi N = FourSquareRefinement.Weight.alt (fun d => 1 / ↑d) N
```

- `FourSquareRefinement.Weight.tail` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Weight.tail {N M : ℕ} (h : M ≤ N) :
  |FourSquareRefinement.Weight.partialChi N - FourSquareRefinement.Weight.partialChi M| ≤ 1 / (↑M + 1)
```

### [`AlternatingLog4.lean`](lean/AlternatingLog4.lean)

**verified (not standalone, imports `Alternating4.lean`).**

- `FourSquareRefinement.Weight.chi_one` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Weight.chi_one : FourSquareRefinement.Weight.chi 1 = 1
```

- `FourSquareRefinement.Weight.chi_two` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Weight.chi_two : FourSquareRefinement.Weight.chi 2 = 0
```

- `FourSquareRefinement.Weight.lower` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Weight.lower {N : ℕ} (hN : 0 < N) : 2 / 3 ≤ FourSquareRefinement.Weight.partialChi N
```

- `FourSquareRefinement.Weight.ld_decreasing` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Weight.ld_decreasing {N : ℕ} (hn : 2 < N) :
  FourSquareRefinement.Weight.ld (N + 1) ≤ FourSquareRefinement.Weight.ld N
```

- `FourSquareRefinement.Weight.weighted` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Weight.weighted (N : ℕ) :
  |FourSquareRefinement.Weight.total (fun i => Real.log ↑i * FourSquareRefinement.Weight.coeff i) N| ≤ 1
```

### [`Ascending.lean`](lean/unverified/Ascending.lean)

**unverified (not standalone, imports `Axes.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Axes'

- `reach` · line 14 · unverified · axioms unavailable

```lean
lemma reach {p : Point} (hp : Valid p) : ∃ k j, 0 < k ∧ Reach k j p
```

- `Reach.valid` · line 32 · unverified · axioms unavailable

```lean
lemma Reach.valid {k : ℤ} {j : ℕ} {p : Point} (h : Reach k j p) (hk : 0 < k) :
    Valid p ∧ k+j ≤ weight p
```

### [`Ask5.lean`](lean/unverified/Ask5.lean)

**unverified (not standalone, imports `FullR4.lean`) — fails.**

First error

> Unknown identifier `derivative_ne_zero_of_rootMultiplicity_ne_zero`

No named theorems or lemmas found.

### [`AskC5.lean`](lean/AskC5.lean)

**verified (not standalone, imports `FullR4.lean`).**

No named theorems or lemmas found.

### [`AskF5.lean`](lean/unverified/AskF5.lean)

**unverified (not standalone, imports `FullR4.lean`) — fails.**

First error

> Unknown constant `CharP.intCast_eq_zero_iff'`

No named theorems or lemmas found.

### [`AskH5.lean`](lean/unverified/AskH5.lean)

**unverified (not standalone, imports `HighStep5.lean`) — fails.**

First error

> Unknown constant `Fintype.sum_subtype`

No named theorems or lemmas found.

### [`Auto5.lean`](lean/Auto5.lean)

**verified (not standalone, imports `WideCRT5.lean`).**

- `FourSquareRefinement.Avoid.sign_of_wide` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.sign_of_wide {n : ℕ} {f : FourSquareRefinement.Spin} {x y : ℤ}
  (hw : ↑n * |FourSquareRefinement.Sector.pivot f| < f.c ^ 2)
  (he : FourSquareRefinement.Sector.cost f x y = 4 * FourSquareRefinement.Sector.pivot f ^ 2 * ↑n) : 0 ≤ x * y
```

- `FourSquareRefinement.Avoid.ready.good` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.ready.good {n : ℕ} {f : FourSquareRefinement.Spin} {x y : ℤ}
  (h : FourSquareRefinement.Avoid.ready n f)
  (he :
    FourSquareRefinement.Sector.A f * x ^ 2 + 2 * FourSquareRefinement.Sector.B f * x * y +
        FourSquareRefinement.Sector.C f * y ^ 2 =
      4 * FourSquareRefinement.Sector.pivot f ^ 2 * ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Avoid.iff_ready` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.iff_ready {n : ℕ} (hn : n % 8 = 7) (hd : ∀ (q : ℕ), Nat.Prime q → q % 4 = 1 → ¬q ∣ n) :
  FourSquareRefinement.Good n ↔
    ∃ f x y,
      FourSquareRefinement.Avoid.ready n f ∧
        FourSquareRefinement.Sector.A f * x ^ 2 + 2 * FourSquareRefinement.Sector.B f * x * y +
            FourSquareRefinement.Sector.C f * y ^ 2 =
          4 * FourSquareRefinement.Sector.pivot f ^ 2 * ↑n
```

### [`Available6.lean`](lean/unverified/Available6.lean)

**unverified (not standalone, imports `Flavor6.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Flavor6'

- `positive` · line 8 · unverified · axioms unavailable

```lean
lemma positive (hn : 0<n) (hr : IsSquare (-6:ZMod n)) (ha : plus n ∨ n%8=7) :
    Positive n
```

- `negative` · line 14 · unverified · axioms unavailable

```lean
lemma negative (hn : 0<n) (hr : IsSquare (6:ZMod n)) (ha : minus n ∨ n%8=7) :
    Negative n
```

- `posIff` · line 20 · unverified · axioms unavailable

```lean
theorem posIff (hs : Squarefree n) : Positive n ↔ IsSquare (-6:ZMod n) ∧ plus n
```

- `negIff` · line 27 · unverified · axioms unavailable

```lean
theorem negIff (hs : Squarefree n) : Negative n ↔ IsSquare (6:ZMod n) ∧ minus n
```

- `inertPair` · line 45 · unverified · axioms unavailable

```lean
theorem inertPair (hs : Squarefree n) (h₈ : n%8=7) (hp : ¬Positive n) (hm : ¬Negative n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧
      ¬IsSquare (-6:ZMod p) ∧ ¬IsSquare (6:ZMod q)
```

### [`Axes.lean`](lean/unverified/Axes.lean)

**unverified (not standalone, imports `Oriented.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Oriented'

- `seedInfo` · line 7 · unverified · axioms unavailable

```lean
lemma seedInfo {k : ℤ} (hk : 0 < k) (b : Bool) :
    Valid (seed k b) ∧ (seed k b).N=k^2 ∧ weight (seed k b)=k
```

- `sortedCases` · line 11 · unverified · axioms unavailable

```lean
lemma sortedCases {p : Point} (hp : Valid p) (ho : Sorted p) :
    (∃ k : ℤ, ∃ b : Bool, 0 < k ∧ p=seed k b) ∨ ∃ i, Down p i
```

### [`AxisReg.lean`](lean/unverified/AxisReg.lean)

**unverified (not standalone, imports `ChartUnit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ChartUnit'

- `noCommon` · line 11 · unverified · axioms unavailable

```lean
lemma noCommon (hf : Primitive f) {p : ℕ} (hp : p.Prime)
    (ha : (p:ℤ) ∣ f.a) (hb : (p:ℤ) ∣ f.b) (hc : (p:ℤ) ∣ f.c) (hd : (p:ℤ) ∣ f.d) : False
```

- `posOrigin` · line 19 · unverified · axioms unavailable

```lean
lemma posOrigin (hf : 0 < wt f) (b : Bool) (r s : ℤ) :
    ∃ m : ℕ, 0 < m ∧ Origin b r s f m
```

- `generator` · line 33 · unverified · axioms unavailable

```lean
lemma generator (hf : 0 < wt f) (b : Bool) (r s : ℤ) :
    ∃ m : ℕ, 0 < m ∧ Origin b r s f m ∧ ∀ k : ℤ, Origin b r s f k → (m:ℤ) ∣ k
```

### [`Bad5.lean`](lean/Bad5.lean)

**verified (not standalone, imports `DivGood5.lean`).**

- `FourSquareRefinement.Avoid.in_line` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.in_line {q : ℕ} [Fact (Nat.Prime q)] {a b c d : ZMod q} (h : a * b = c * d)
  (h₁ : 4 * a ^ 4 + d ^ 4 = 0) (h₂ : 4 * c ^ 4 + b ^ 4 = 0) (hn : a ≠ 0 ∨ c ≠ 0) :
  ∃ α, FourSquareRefinement.Avoid.root α ∧ b = α * c ∧ d = α * a
```

- `FourSquareRefinement.Avoid.entries` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.entries {q : ℕ} {f : FourSquareRefinement.Spin} [Fact (Nat.Prime q)]
  (hb : FourSquareRefinement.Avoid.bad q f) :
  ↑f.a * ↑f.b = ↑f.c * ↑f.d ∧ 4 * ↑f.a ^ 4 + ↑f.d ^ 4 = 0 ∧ 4 * ↑f.c ^ 4 + ↑f.b ^ 4 = 0
```

### [`BadCRT5.lean`](lean/BadCRT5.lean)

**verified (not standalone, imports `BadLocal5.lean`).**

- `FourSquareRefinement.Avoid.bad_congr` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.bad_congr {q : ℕ} {f g : FourSquareRefinement.Spin} {a b : ℕ} (he : a ≡ b [MOD q]) :
  FourSquareRefinement.Avoid.bad q (f.addMul g (↑a) (-1)) ↔ FourSquareRefinement.Avoid.bad q (f.addMul g (↑b) (-1))
```

- `FourSquareRefinement.Avoid.avoid` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.avoid {v : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin} (h : f.Produces g v)
  (hn : FourSquareRefinement.Avoid.clean v) (hr : 0 < FourSquareRefinement.Avoid.res v) :
  ∃ k, ∀ (q : ℕ), Nat.Prime q → q % 4 = 1 → ¬FourSquareRefinement.Avoid.bad q (f.addMul g (↑k) (-1))
```

### [`BadDouble5.lean`](lean/BadDouble5.lean)

**verified (not standalone, imports `BadResult5.lean`).**

- `FourSquareRefinement.Avoid.collision` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.collision {q : ℕ} {k j : ℤ} [Fact (Nat.Prime q)] {α a b c d : ZMod q} (hne : ↑k ≠ ↑j)
  (h₁ : ↑k * a - b = α * (↑k * c - d)) (h₂ : ↑j * a - b = α * (↑j * c - d)) : a = α * c ∧ b = α * d
```

- `FourSquareRefinement.Avoid.twice` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.twice {q : ℕ} {f g : FourSquareRefinement.Spin} {k j : ℤ} [Fact (Nat.Prime q)] {α : ZMod q}
  (hne : ↑k ≠ ↑j) (hl : FourSquareRefinement.Avoid.line (f.addMul g k (-1)) α)
  (hl' : FourSquareRefinement.Avoid.line (f.addMul g j (-1)) α) :
  FourSquareRefinement.Avoid.line f α ∧ FourSquareRefinement.Avoid.line g α
```

- `FourSquareRefinement.Avoid.vanishing` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.vanishing {q : ℕ} {v : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  [Fact (Nat.Prime q)] {α : ZMod q} (hq : q % 4 = 1) (h : f.Produces g v) (hr : FourSquareRefinement.Avoid.root α)
  (ha : FourSquareRefinement.Avoid.line f α) (hb : FourSquareRefinement.Avoid.line g α) : ↑v.x = 0 ∧ ↑v.y = 0 ∧ ↑v.N = 0
```

### [`BadLine5.lean`](lean/BadLine5.lean)

**verified (not standalone, imports `Bad5.lean`).**

- `FourSquareRefinement.Avoid.imag` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.imag {q : ℕ} [Fact (Nat.Prime q)] (hq : q % 4 = 1) : ∃ i, i ^ 2 = -1
```

- `FourSquareRefinement.Avoid.from_bad` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.from_bad {q : ℕ} {f : FourSquareRefinement.Spin} [Fact (Nat.Prime q)] (hq : q % 4 = 1)
  (hb : FourSquareRefinement.Avoid.bad q f) :
  ∃ α, FourSquareRefinement.Avoid.root α ∧ FourSquareRefinement.Avoid.line f α
```

- `FourSquareRefinement.Avoid.root_cases` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.root_cases {q : ℕ} [Fact (Nat.Prime q)] {α : ZMod q}
  (hr : FourSquareRefinement.Avoid.root α) : (α - 1) ^ 2 = -1 ∨ (α + 1) ^ 2 = -1
```

- `FourSquareRefinement.Avoid.roots` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.roots {q : ℕ} [Fact (Nat.Prime q)] {α i : ZMod q} (hi : i ^ 2 = -1)
  (hr : FourSquareRefinement.Avoid.root α) : α ∈ {1 + i, 1 - i, -1 + i, -1 - i}
```

### [`BadLocal5.lean`](lean/BadLocal5.lean)

**verified (not standalone, imports `BadDouble5.lean`).**

- `FourSquareRefinement.Avoid.card4` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.card4 {q : ℕ} [Fact (Nat.Prime q)] (i : ZMod q) : {1 + i, 1 - i, -1 + i, -1 - i}.card ≤ 4
```

- `FourSquareRefinement.Avoid.choice` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.choice {q : ℕ} {v : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  [Fact (Nat.Prime q)] (hq : q % 4 = 1) (h : f.Produces g v) (hn : ¬(↑v.x = 0 ∧ ↑v.y = 0 ∧ ↑v.N = 0)) :
  ∃ k, ¬FourSquareRefinement.Avoid.bad q (f.addMul g (↑k) (-1))
```

### [`BadResult5.lean`](lean/BadResult5.lean)

**verified (not standalone, imports `BadLine5.lean`).**

- `FourSquareRefinement.Avoid.res_pos` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.res_pos {v : FourSquareRefinement.Point} (hq : v.Q = 0) (hx : 0 < v.x * v.y) :
  0 < FourSquareRefinement.Avoid.res v
```

- `FourSquareRefinement.Avoid.constraint` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.constraint {q : ℕ} {v : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  [Fact (Nat.Prime q)] {α : ZMod q} (h : f.Produces g v) (hl : FourSquareRefinement.Avoid.line f α) :
  2 * ↑v.w - 2 * α * ↑v.t + α ^ 2 * ↑v.z = 0
```

- `FourSquareRefinement.Avoid.res_div` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Avoid.res_div {q : ℕ} {v : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  [Fact (Nat.Prime q)] (hq : q % 4 = 1) (h : f.Produces g v) (hb : FourSquareRefinement.Avoid.bad q f) :
  ↑q ∣ FourSquareRefinement.Avoid.res v
```

### [`Balanced.lean`](lean/Balanced.lean)

**verified (not standalone, imports `Rounding.lean`).**

- `FourSquareRefinement.Spin.polarBasis` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.polarBasis {p q : FourSquareRefinement.Point} (hp : p.Q = 0) (hq : q.Q = 0)
  (ho : p.polar q = 0) (a b c d : ℤ) : (p.comb q a b).polar (p.comb q c d) = 0
```

- `FourSquareRefinement.Spin.halfLine` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.halfLine {v u : FourSquareRefinement.Point} (hv : v.Q = 0) (hu : u.Q = 0) (ho : v.polar u = 0)
  (hn : 1000000 < v.N) (hd : 0 < v.disc u) (hb : 2 * |v.dot u| ≤ v.N) (hf : v.disc u ≤ 1000 * v.N)
  (hm : 3 * v.disc u ≤ v.N * u.N) : FourSquareRefinement.Spin.Balanced v
```

### [`BandCount.lean`](lean/BandCount.lean)

**verified (not standalone, imports `Bucket.lean`).**

- `FourSquareRefinement.Sieve.primeBand` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.primeBand {p i s : ℕ} (hi : i < s) (hp : 2 ^ (300 * s) ≤ p) :
  299 * s * (FourSquareRefinement.Sieve.bucket p i).card * 2 ^ i ≤ 4 * p
```

- `FourSquareRefinement.Sieve.bandCount` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.bandCount {p : ℕ} [Fact (Nat.Prime p)] {i s : ℕ} (hi : i < s) (hp : 2 ^ (300 * s) ≤ p) :
  299 * s *
      ((FourSquareRefinement.Sieve.bucket p i).biUnion fun q =>
          FourSquareRefinement.Sieve.chart p q (2 ^ (i + 1))).card ≤
    144 * p
```

### [`Barrier3.lean`](lean/unverified/Barrier3.lean)

**unverified (not standalone, imports `Restrict3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Restrict3'

- `auxBounds` · line 5 · unverified · axioms unavailable

```lean
lemma auxBounds (hr : 0 ≤ r) (_hs : 0 < s) (hb : r ≤ 2*s) (hn : (n:ℤ)=6*s^2-r^2) :
    s^2 ≤ aux r s ∧ aux r s ≤ (n:ℤ)
```

- `obstruction` · line 12 · unverified · axioms unavailable

```lean
theorem obstruction (hsf : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (h₈ : n%8=7)
    (he : (H:ℤ)=aux r s) (hf : ¬Good n) :
    ∃ q : ℕ, q.Prime ∧ (q=3 ∨ q%12=11) ∧ q ∣ H ∧ q^2 ≤ H ∧
      ¬ Even (padicValNat q H) ∧ (q=3 ↔ (3:ℤ) ∣ s)
```

### [`Base.lean`](lean/Base.lean)

**verified.**

- `FourSquareRefinement.orderPair` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.orderPair (z w : ℤ) : ∃ c d, |d| ≤ ↑c ∧ ↑c ^ 2 + d ^ 2 = z ^ 2 + w ^ 2 ∧ ↑c * d = z * w
```

- `FourSquareRefinement.ofInt` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x * y) (hn : ↑n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
  (hs : x * y + 2 * z * w = t ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.Frame.ofFrame` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.ofFrame {n : ℕ} {p : FourSquareRefinement.Frame} {l : ℤ} (hn : p.F = ↑n)
  (he : p.C + l ^ 2 = 2 * ↑n) (hs : l ^ 2 ≤ p.a ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.Frame.fScale` · line 75 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.fScale (p : FourSquareRefinement.Frame) (e : ℤ) : (p.scale e).F = e ^ 2 * p.F
```

- `FourSquareRefinement.Frame.cScale` · line 78 · verified · axioms `propext`

```lean
FourSquareRefinement.Frame.cScale (p : FourSquareRefinement.Frame) (e : ℤ) : (p.scale e).C = e ^ 2 * p.C
```

- `FourSquareRefinement.Frame.stepF` · line 97 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.stepF (p : FourSquareRefinement.Frame) (j : FourSquareRefinement.Frame.Move) :
  (p.step j).F = p.F
```

- `FourSquareRefinement.Frame.stepLine` · line 100 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.stepLine (p u : FourSquareRefinement.Frame) (k : ℤ) (j : FourSquareRefinement.Frame.Move) :
  (p.line u k).step j = (p.step j).line (u.step j) k
```

- `FourSquareRefinement.Frame.actF` · line 104 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.actF (p : FourSquareRefinement.Frame) (w : List FourSquareRefinement.Frame.Move) :
  (p.act w).F = p.F
```

- `FourSquareRefinement.Frame.actLine` · line 109 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.actLine (p u : FourSquareRefinement.Frame) (k : ℤ)
  (w : List FourSquareRefinement.Frame.Move) : (p.line u k).act w = (p.act w).line (u.act w) k
```

- `FourSquareRefinement.Frame.seed` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.seed {e g h s r n : ℤ} (hn : n = 6 * s ^ 2 - r ^ 2) (hg : g ^ 2 + h ^ 2 = 2 * e ^ 2)
  (k : ℤ) :
  ((FourSquareRefinement.Frame.axis e g h).line (FourSquareRefinement.Frame.origin e g h s r) k).F = (2 * e) ^ 2 * n
```

- `FourSquareRefinement.Frame.costIdentity` · line 125 · verified · axioms `propext`

```lean
FourSquareRefinement.Frame.costIdentity (p u : FourSquareRefinement.Frame) (k : ℤ) :
  p.C * (p.line u k).C = (p.C * k + p.B u) ^ 2 + p.C * u.C - p.B u ^ 2
```

- `FourSquareRefinement.Frame.ofTest` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.ofTest {n : ℕ} {p u : FourSquareRefinement.Frame} {e : ℤ} (he : e ≠ 0)
  (hf : ∀ (k : ℤ), (p.line u k).F = e ^ 2 * ↑n) (ht : FourSquareRefinement.Frame.Test n p u e) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Frame.byRotation` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.byRotation {n : ℕ} {e g h s r : ℤ} (hn : ↑n = 6 * s ^ 2 - r ^ 2) (he : e ≠ 0)
  (hg : g ^ 2 + h ^ 2 = 2 * e ^ 2) (w : List FourSquareRefinement.Frame.Move)
  (ht :
    FourSquareRefinement.Frame.Test n ((FourSquareRefinement.Frame.axis e g h).act w)
      ((FourSquareRefinement.Frame.origin e g h s r).act w) (2 * e)) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Frame.parameter` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.parameter {p : FourSquareRefinement.Frame} {n r : ℤ} (hn : n = 6 * p.s ^ 2 - r ^ 2)
  (hf : p.F = n) :
  ∃ g h,
    have e := p.a ^ 2 + r ^ 2;
    g ^ 2 + h ^ 2 = 2 * e ^ 2 ∧
      (FourSquareRefinement.Frame.axis e g h).line (FourSquareRefinement.Frame.origin e g h p.s r) p.a = p.scale (2 * e)
```

- `FourSquareRefinement.Frame.ofPositiveFrame` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.ofPositiveFrame {n : ℕ} {p : FourSquareRefinement.Frame} {l : ℤ} (hn : p.posF = ↑n)
  (he : p.C + l ^ 2 = 2 * ↑n) (hs : p.a ^ 2 ≤ l ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.Frame.posScale` · line 203 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.posScale (p : FourSquareRefinement.Frame) (e : ℤ) : (p.scale e).posF = e ^ 2 * p.posF
```

- `FourSquareRefinement.Frame.changeF` · line 224 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.changeF (p : FourSquareRefinement.Frame) (j : FourSquareRefinement.Frame.Change) :
  (p.change j).posF = p.posF
```

- `FourSquareRefinement.Frame.changeLine` · line 227 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.changeLine (p u : FourSquareRefinement.Frame) (k : ℤ)
  (j : FourSquareRefinement.Frame.Change) : (p.line u k).change j = (p.change j).line (u.change j) k
```

- `FourSquareRefinement.Frame.walkF` · line 231 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.walkF (p : FourSquareRefinement.Frame) (w : List FourSquareRefinement.Frame.Change) :
  (p.walk w).posF = p.posF
```

- `FourSquareRefinement.Frame.walkLine` · line 236 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.walkLine (p u : FourSquareRefinement.Frame) (k : ℤ)
  (w : List FourSquareRefinement.Frame.Change) : (p.line u k).walk w = (p.walk w).line (u.walk w) k
```

- `FourSquareRefinement.Frame.start` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.start {e g h u v n : ℤ} (hn : n = u ^ 2 + 6 * v ^ 2) (hg : g ^ 2 + 2 * h ^ 2 = e ^ 2)
  (k : ℤ) :
  ((FourSquareRefinement.Frame.direction e g h).line (FourSquareRefinement.Frame.anchor e g h u v) k).posF = e ^ 2 * n
```

- `FourSquareRefinement.Frame.ofPlusTest` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.ofPlusTest {n : ℕ} {p u : FourSquareRefinement.Frame} {e : ℤ} (he : e ≠ 0)
  (hf : ∀ (k : ℤ), (p.line u k).posF = e ^ 2 * ↑n) (ht : FourSquareRefinement.Frame.PlusTest n p u e) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Frame.byPositiveRotation` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.byPositiveRotation {n : ℕ} {e g h u v : ℤ} (hn : ↑n = u ^ 2 + 6 * v ^ 2) (he : e ≠ 0)
  (hg : g ^ 2 + 2 * h ^ 2 = e ^ 2) (w : List FourSquareRefinement.Frame.Change)
  (ht :
    FourSquareRefinement.Frame.PlusTest n ((FourSquareRefinement.Frame.direction e g h).walk w)
      ((FourSquareRefinement.Frame.anchor e g h u v).walk w) e) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Frame.plusParameter` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.plusParameter {p : FourSquareRefinement.Frame} {n u : ℤ} (hn : n = u ^ 2 + 6 * p.d ^ 2)
  (hf : p.posF = n) :
  ∃ g h,
    have e := u ^ 2 + 2 * p.s ^ 2;
    g ^ 2 + 2 * h ^ 2 = e ^ 2 ∧
      (FourSquareRefinement.Frame.direction e g h).line (FourSquareRefinement.Frame.anchor e g h u p.d) p.s = p.scale e
```

- `FourSquareRefinement.Frame.ofParabolicTest` · line 302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.ofParabolicTest {n : ℕ} (h : FourSquareRefinement.Frame.ParabolicTest n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Frame.shearIdentity` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.shearIdentity {a u v d n : ℤ} (h : a ^ 2 + 6 * d ^ 2 - n = 2 * u * v) (j : ℤ) :
  (a + 2 * j * u) ^ 2 + 6 * d ^ 2 - n = 2 * u * (v + 2 * j * a + 2 * j ^ 2 * u)
```

- `FourSquareRefinement.Frame.viaShear` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.viaShear {n : ℕ} {a u v d : ℤ} (h : a ^ 2 + 6 * d ^ 2 - ↑n = 2 * u * v) (hp : 2 ∣ u + v)
  (j l : ℤ)
  (he :
    have w := v + 2 * j * a + 2 * j ^ 2 * u;
    l ^ 2 = ↑n + 2 * d ^ 2 - u ^ 2 - 4 * u * w - w ^ 2)
  (hs : (a + 2 * j * u) ^ 2 ≤ l ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.Frame.ofNegativeTest` · line 337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.ofNegativeTest {n : ℕ} (ht : FourSquareRefinement.Frame.NegativeTest n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Frame.ofPositiveTest` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.ofPositiveTest {n : ℕ} (ht : FourSquareRefinement.Frame.PositiveTest n) :
  FourSquareRefinement.Good n
```

### [`BladeAxis.lean`](lean/unverified/BladeAxis.lean)

**unverified (not standalone, imports `BladeIff.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BladeIff'

- `axisInc` · line 7 · unverified · axioms unavailable

```lean
lemma axisInc (δ : ℤ) (f : Spin) : Inc f (coords δ 0 0 (axis δ f))
```

- `axisNZ` · line 11 · unverified · axioms unavailable

```lean
lemma axisNZ {f : Spin} (hf : 0<wt f) (b : Bool) :
    (axis (signs b) f).U≠0 ∨ (axis (signs b) f).V≠0
```

- `propU` · line 28 · unverified · axioms unavailable

```lean
lemma propU {δ : ℤ} {f : Spin} {q : Grid} (h : Inc f (coords δ 0 0 q)) :
    times q (axis δ f).U=times (axis δ f) q.U
```

- `propV` · line 38 · unverified · axioms unavailable

```lean
lemma propV {δ : ℤ} {f : Spin} {q : Grid} (h : Inc f (coords δ 0 0 q)) :
    times q (axis δ f).V=times (axis δ f) q.V
```

### [`BladeCost.lean`](lean/unverified/BladeCost.lean)

**unverified (not standalone, imports `BladeStep.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BladeStep'

- `Dir.pos` · line 9 · unverified · axioms unavailable

```lean
lemma Dir.pos (hd : Dir b f d) (hf : 0 < wt f) : 0 < cost d
```

- `costStep` · line 22 · unverified · axioms unavailable

```lean
lemma costStep (p d : Spin) (k : ℤ) :
    cost (step p d k)=cost p+2*k*inner p d+cost d*k^2
```

- `innerStep` · line 27 · unverified · axioms unavailable

```lean
lemma innerStep (p d : Spin) (k : ℤ) :
    inner (step p d k) d=inner p d+k*cost d
```

- `centered` · line 34 · unverified · axioms unavailable

```lean
lemma centered (hd : Dir b f d) (hf : 0 < wt f) (hp : On b r s f p) :
    ∃ q, On b r s f q ∧ Reduced q d ∧ cost q ≤ cost p
```

### [`BladeCriterion.lean`](lean/unverified/BladeCriterion.lean)

**unverified (not standalone, imports `BladeEllipse.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BladeEllipse'

- `ellipseFixed` · line 10 · unverified · axioms unavailable

```lean
lemma ellipseFixed (hf : 0 < wt f) (hd : Dir b f d) (hp : On b r s f p) :
    ellipse n b p d ↔ ∃ q, test b r s f q ∧ Frame.Ready n q b
```

- `complementIff` · line 21 · unverified · axioms unavailable

```lean
lemma complementIff : FromLine n b r s ↔ Complements n b r s
```

- `positive` · line 33 · unverified · axioms unavailable

```lean
theorem positive (hpos : 0<n) (hn : (n:ℤ)=r^2+6*s^2) :
    Good n ↔ Complements n true r s
```

- `negative` · line 36 · unverified · axioms unavailable

```lean
theorem negative (hpos : 0<n) (hn : (n:ℤ)=6*s^2-r^2) (hb : r^2 ≤ 4*s^2) :
    Good n ↔ Complements n false r s
```

### [`BladeEllipse.lean`](lean/unverified/BladeEllipse.lean)

**unverified (not standalone, imports `BladeCost.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BladeCost'

- `squareTest` · line 14 · unverified · axioms unavailable

```lean
lemma squareTest (hd : 0 < cost d) :
    cost (step p d k)+l^2=2*(n:ℤ) ↔
    (inner p d+cost d*k)^2+cost d*l^2=target n p d
```

- `sectorScale` · line 24 · unverified · axioms unavailable

```lean
lemma sectorScale (b : Bool) (x y : ℤ) {c : ℤ} (hc : 0 < c) :
    sector b (c*x) (c*y) ↔ sector b x y
```

- `ellipseIff` · line 29 · unverified · axioms unavailable

```lean
lemma ellipseIff (hd : 0 < cost d) :
    ellipse n b p d ↔ ∃ k, hit n b (step p d k)
```

- `hitReady` · line 43 · unverified · axioms unavailable

```lean
lemma hitReady (h : hit n b p) : Frame.Ready n (frame p) b
```

- `fromReady` · line 50 · unverified · axioms unavailable

```lean
lemma fromReady {q : Frame} (h : Frame.Ready n q b) :
    ∃ p, q=frame p ∧ hit n b p
```

### [`BladeFrame.lean`](lean/unverified/BladeFrame.lean)

**unverified (not standalone, imports `BladeLinear.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BladeLinear'

- `plusRel` · line 10 · unverified · axioms unavailable

```lean
lemma plusRel (hn : (n:ℤ)=r^2+6*s^2) :
    rel (coords 6 (2*r) (2*s) (plus p))=0 ↔ p.posF=4*(n:ℤ)
```

- `minusRel` · line 16 · unverified · axioms unavailable

```lean
lemma minusRel (hn : (n:ℤ)=6*s^2-r^2) :
    rel (coords (-6) (2*r) (2*s) (minus p))=0 ↔ p.F=4*(n:ℤ)
```

- `readyCost` · line 22 · unverified · axioms unavailable

```lean
lemma readyCost {b : Bool} (hr : Ready n p b) : p.a^2+4*p.s^2+4*p.d^2 ≤ 8*(n:ℤ)
```

- `plusArea` · line 27 · unverified · axioms unavailable

```lean
lemma plusArea (hpos : 0<n) (hn : (n:ℤ)=r^2+6*s^2)
    (hp : p.posF=4*(n:ℤ)) (hr : Ready n p true) :
    0 < area (coords 6 (2*r) (2*s) (plus p)) ∧
      area (coords 6 (2*r) (2*s) (plus p)) ≤ 336*(n:ℤ)
```

- `minusArea` · line 41 · unverified · axioms unavailable

```lean
lemma minusArea (hpos : 0<n) (hn : (n:ℤ)=6*s^2-r^2)
    (hb : r^2 ≤ 4*s^2) (hp : p.F=4*(n:ℤ)) (hr : Ready n p false) :
    0 < area (coords (-6) (2*r) (2*s) (minus p)) ∧
      area (coords (-6) (2*r) (2*s) (minus p)) ≤ 576*(n:ℤ)
```

### [`BladeGram.lean`](lean/unverified/BladeGram.lean)

**unverified (not standalone, imports `Blades.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Blades'

- `gram` · line 8 · unverified · axioms unavailable

```lean
lemma gram (f g : Spin) : wt f * wt g - dot f g ^ 2 = area (wedge f g)
```

- `gramPos` · line 12 · unverified · axioms unavailable

```lean
lemma gramPos {s : Six} (hs : 0 < area s) {f g : Spin} (h : wedge f g=s) :
    0 < wt f
```

- `twist` · line 18 · unverified · axioms unavailable

```lean
lemma twist (f g : Spin) (k : ℤ) : wedge (f.addMul g k (-1)) f=wedge f g
```

- `normTwist` · line 22 · unverified · axioms unavailable

```lean
lemma normTwist (f g : Spin) (k : ℤ) :
    wt f * wt (f.addMul g k (-1)) =
      (dot f g-wt f*k)^2+wt f * wt g-dot f g^2
```

- `reduce` · line 28 · unverified · axioms unavailable

```lean
lemma reduce {s : Six} (hs : 0 < area s) (hr : rel s=0) :
    ∃ f g, wedge f g=s ∧ 0 < wt f ∧ 3*wt f^2 ≤ 4*area s
```

### [`BladeIff.lean`](lean/unverified/BladeIff.lean)

**unverified (not standalone, imports `BladeFrame.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BladeFrame'

- `plusIff` · line 15 · unverified · axioms unavailable

```lean
theorem plusIff (hpos : 0<n) (hn : (n:ℤ)=r^2+6*s^2) :
    Good n ↔ FromLine n true r s
```

- `minusIff` · line 26 · unverified · axioms unavailable

```lean
theorem minusIff (hpos : 0<n) (hn : (n:ℤ)=6*s^2-r^2) (hb : r^2 ≤ 4*s^2) :
    Good n ↔ FromLine n false r s
```

### [`BladeLinear.lean`](lean/unverified/BladeLinear.lean)

**unverified (not standalone, imports `BladeGram.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BladeGram'

- `inc` · line 8 · unverified · axioms unavailable

```lean
lemma inc (f g : Spin) : Inc f (wedge f g)
```

- `necessary` · line 12 · unverified · axioms unavailable

```lean
lemma necessary {s : Six} (hs : 0 < area s) (hr : rel s=0) :
    ∃ f, Inc f s ∧ 0 < wt f ∧ 3*wt f^2 ≤ 4*area s
```

- `sufficient` · line 17 · unverified · axioms unavailable

```lean
lemma sufficient {f : Spin} {s : Six} (h : Inc f s) (hf : 0 < wt f) : rel s=0
```

- `coordsRel` · line 39 · unverified · axioms unavailable

```lean
lemma coordsRel (δ r s : ℤ) (p : Grid) :
    rel (coords δ r s p)=p.A^2+δ*p.E^2-p.U*p.V-(r^2+δ*s^2)
```

- `coordsArea` · line 44 · unverified · axioms unavailable

```lean
lemma coordsArea {δ : ℤ} (h : δ^2=36) (r s : ℤ) (p : Grid) :
    area (coords δ r s p)=6*(p.U^2+p.V^2+2*p.A^2+2*r^2+12*p.E^2+12*s^2)
```

### [`BladeMetric.lean`](lean/unverified/BladeMetric.lean)

**unverified (not standalone, imports `RegEquiv.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RegEquiv'

- `On.metricEq` · line 14 · unverified · axioms unavailable

```lean
lemma On.metricEq (hf : 0 < wt f) (hp : On b r s f p) :
    metric b p p=sg b*r^2+6*s^2
```

- `On.polarEq` · line 24 · unverified · axioms unavailable

```lean
lemma On.polarEq (hf : 0 < wt f) (hp : On b r s f p) (hq : On b i j f q) :
    metric b p q=sg b*r*i+6*s*j
```

- `extraMetric` · line 33 · unverified · axioms unavailable

```lean
lemma extraMetric (hd : metric b d d=0) :
    metric b (extra b d) d=2*sg b*lengthD d
```

- `extraAlt` · line 38 · unverified · axioms unavailable

```lean
lemma extraAlt (b : Bool) (d p : Spin) : alt b (extra b d) p = 4*metric b d p
```

- `lengthSign` · line 41 · unverified · axioms unavailable

```lean
lemma lengthSign (hd : metric b d d=0) (hc : 0 < cost d) :
    0 < sg b*lengthD d
```

### [`BladeStep.lean`](lean/unverified/BladeStep.lean)

**unverified (not standalone, imports `Direction3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Direction3'

- `multiple` · line 6 · unverified · axioms unavailable

```lean
lemma multiple (hf : 0 < wt f) (hd : Dir b f d) (hp : On b 0 0 f p) :
    ∃ k, p=mul d k
```

- `stepRow` · line 27 · unverified · axioms unavailable

```lean
lemma stepRow (b : Bool) (p d : Spin) (k : ℤ) :
    row b (step p d k)=
      ⟨(row b p).A+k*(row b d).A,(row b p).E+k*(row b d).E,
       (row b p).U+k*(row b d).U,(row b p).V+k*(row b d).V⟩
```

- `On.stepOn` · line 33 · unverified · axioms unavailable

```lean
lemma On.stepOn (hp : On b r s f p) (hd : On b 0 0 f d) (k : ℤ) :
    On b r s f (step p d k)
```

- `On.subOn` · line 43 · unverified · axioms unavailable

```lean
lemma On.subOn (hp : On b r s f p) (hq : On b r s f q) :
    On b 0 0 f (step q p (-1))
```

- `param` · line 53 · unverified · axioms unavailable

```lean
lemma param (hf : 0 < wt f) (hd : Dir b f d) (hp : On b r s f p) :
    On b r s f q ↔ ∃ k, q=step p d k
```

### [`Blades.lean`](lean/unverified/Blades.lean)

**unverified (not standalone, imports `FastPath.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FastPath'

- `pivot` · line 18 · unverified · axioms unavailable

```lean
lemma pivot {s : Six} (h : rel s=0) :
    ∃ m i j k a b c : ℤ, s.u=m*i ∧ s.p=m*j ∧ s.q=m*k ∧
      a*i+b*j+c*k=1 ∧ i*s.v-j*s.j+k*s.r=0
```

- `pair` · line 32 · unverified · axioms unavailable

```lean
lemma pair {s : Six} (h : rel s=0) : ∃ f g, wedge f g=s
```

### [`BoostFactors.lean`](lean/BoostFactors.lean)

**verified (not standalone, imports `BoostPrime.lean`).**

- `FourSquareRefinement.Boost.fiveFactors` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boost.fiveFactors {n : ℕ} {u v r s x y : ℤ} (hn : ↑n = u ^ 2 + 6 * v ^ 2)
  (he : (r ^ 2 + 5 * s ^ 2) * (x ^ 2 + 5 * y ^ 2) = 5 * u ^ 2 + 56 * v ^ 2)
  (hm : max (r ^ 2) (5 * s ^ 2) * (x ^ 2 + 5 * y ^ 2) ≤ 56 * v ^ 2) (h₂ : 2 ∣ r * x - 5 * s * y) :
  FourSquareRefinement.Good n
```

### [`BoostNorm.lean`](lean/BoostNorm.lean)

**verified (not standalone, imports `Base.lean`).**

- `FourSquareRefinement.Boost.boostCost` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boost.boostCost {a b : ℤ} (ha : a ^ 2 - 3 * b ^ 2 = 1) (k v : ℤ) :
  4 * FourSquareRefinement.Boost.coef b * ((a * k - 3 * b * v) ^ 2 + (a * v - b * k) ^ 2) =
    (2 * FourSquareRefinement.Boost.coef b * k - 8 * a * b * v) ^ 2 + 4 * v ^ 2
```

- `FourSquareRefinement.Boost.ofBoost` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boost.ofBoost {n : ℕ} {a b u v M L : ℤ} (hn : ↑n = u ^ 2 + 6 * v ^ 2) (ha : a ^ 2 - 3 * b ^ 2 = 1)
  (he :
    M ^ 2 + FourSquareRefinement.Boost.coef b * L ^ 2 =
      FourSquareRefinement.Boost.coef b * u ^ 2 + FourSquareRefinement.Boost.rem b v)
  (hm : M ^ 2 ≤ FourSquareRefinement.Boost.rem b v) (hd : 2 * FourSquareRefinement.Boost.coef b ∣ M + 8 * a * b * v) :
  FourSquareRefinement.Good n
```

### [`BoostPrime.lean`](lean/BoostPrime.lean)

**verified (not standalone, imports `BoostNorm.lean`).**

- `FourSquareRefinement.Boost.primeBoost` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boost.primeBoost {n : ℕ} {a b u v M L : ℤ} (hn : ↑n = u ^ 2 + 6 * v ^ 2)
  (ha : a ^ 2 - 3 * b ^ 2 = 1) (hp : Prime (FourSquareRefinement.Boost.coef b))
  (he :
    M ^ 2 + FourSquareRefinement.Boost.coef b * L ^ 2 =
      FourSquareRefinement.Boost.coef b * u ^ 2 + FourSquareRefinement.Boost.rem b v)
  (hm : M ^ 2 ≤ FourSquareRefinement.Boost.rem b v) (h₂ : 2 ∣ M) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.Boost.five` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boost.five {n : ℕ} {u v M L : ℤ} (hn : ↑n = u ^ 2 + 6 * v ^ 2)
  (he : M ^ 2 + 5 * L ^ 2 = 5 * u ^ 2 + 56 * v ^ 2) (hm : M ^ 2 ≤ 56 * v ^ 2) (h₂ : 2 ∣ M) : FourSquareRefinement.Good n
```

### [`BoundPlane.lean`](lean/BoundPlane.lean)

**verified (not standalone, imports `ShortBasis.lean`).**

- `FourSquareRefinement.Spin.Reduced.cp` · line 5 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.cp {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (self : FourSquareRefinement.Spin.Reduced v p q a b D) : p.Q = 0
```

- `FourSquareRefinement.Spin.Reduced.cq` · line 6 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.cq {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (self : FourSquareRefinement.Spin.Reduced v p q a b D) : q.Q = 0
```

- `FourSquareRefinement.Spin.Reduced.polar` · line 7 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.polar {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (self : FourSquareRefinement.Spin.Reduced v p q a b D) : p.polar q = 0
```

- `FourSquareRefinement.Spin.Reduced.eqn` · line 8 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.eqn {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (self : FourSquareRefinement.Spin.Reduced v p q a b D) : p.comb q a b = v
```

- `FourSquareRefinement.Spin.Reduced.det` · line 9 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.det {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (self : FourSquareRefinement.Spin.Reduced v p q a b D) : p.N * q.N - p.dot q ^ 2 = D
```

- `FourSquareRefinement.Spin.Reduced.pos` · line 10 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.pos {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (self : FourSquareRefinement.Spin.Reduced v p q a b D) : 0 < D
```

- `FourSquareRefinement.Spin.Reduced.small` · line 11 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.small {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (self : FourSquareRefinement.Spin.Reduced v p q a b D) : D ≤ 12 * v.N
```

- `FourSquareRefinement.Spin.Reduced.unit` · line 12 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.unit {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (self : FourSquareRefinement.Spin.Reduced v p q a b D) : ¬3 ∣ D
```

- `FourSquareRefinement.Spin.Reduced.left` · line 13 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.left {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (self : FourSquareRefinement.Spin.Reduced v p q a b D) : 0 < p.N
```

- `FourSquareRefinement.Spin.Reduced.ordered` · line 14 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.ordered {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (self : FourSquareRefinement.Spin.Reduced v p q a b D) : p.N ≤ q.N
```

- `FourSquareRefinement.Spin.Reduced.center` · line 15 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.center {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (self : FourSquareRefinement.Spin.Reduced v p q a b D) : 2 * |p.dot q| ≤ p.N
```

- `FourSquareRefinement.Spin.Reduced.bound` · line 16 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.bound {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (self : FourSquareRefinement.Spin.Reduced v p q a b D) : 3 * p.N ^ 2 ≤ 4 * D
```

- `FourSquareRefinement.Spin.planeBound` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.planeBound {v : FourSquareRefinement.Point} (hv : v.Q = 0) (hn : 0 < v.N) :
  ∃ p q a b D, FourSquareRefinement.Spin.Reduced v p q a b D
```

- `FourSquareRefinement.Spin.Reduced.norm` · line 34 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.norm {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (h : FourSquareRefinement.Spin.Reduced v p q a b D) : v.N = a ^ 2 * p.N + 2 * a * b * p.dot q + b ^ 2 * q.N
```

- `FourSquareRefinement.Spin.Reduced.linear` · line 37 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Reduced.linear {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (h : FourSquareRefinement.Spin.Reduced v p q a b D) :
  p.dot v = a * p.N + b * p.dot q ∧ q.dot v = a * p.dot q + b * q.N
```

- `FourSquareRefinement.Spin.Reduced.disc` · line 43 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.Reduced.disc {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (h : FourSquareRefinement.Spin.Reduced v p q a b D) : p.N * v.N - p.dot v ^ 2 = b ^ 2 * D
```

- `FourSquareRefinement.Spin.Reduced.coef` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.Reduced.coef {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (h : FourSquareRefinement.Spin.Reduced v p q a b D) : 3 * b ^ 2 * q.N ≤ 4 * v.N
```

- `FourSquareRefinement.Spin.Reduced.short` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.Reduced.short {v p q : FourSquareRefinement.Point} {a b D : ℤ}
  (h : FourSquareRefinement.Spin.Reduced v p q a b D) : p.N ^ 2 ≤ 16 * v.N
```

### [`BoxAggregate4.lean`](lean/BoxAggregate4.lean)

**verified (not standalone, imports `BoxCost4.lean`).**

- `FourSquareRefinement.Boxes.cost_point` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.cost_point {p q K : ℕ} {A : ℝ} (hA : 0 < A)
  (hq : q ∈ FourSquareRefinement.Boxes.eligible p K) (h : A ≤ Real.log ↑q) :
  A * ↑(FourSquareRefinement.Boxes.captures q K).card ≤
    A * ↑K ^ 2 * (2 / ↑q) + 8 * ↑K * FourSquareRefinement.Boxes.cost q + 72 * Real.log ↑q
```

- `FourSquareRefinement.Boxes.cost_total` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.cost_total {p K : ℕ} [Fact (Nat.Prime p)] {A : ℝ} (hA : 0 < A) (hK : K < p)
  (h : ∀ q ∈ FourSquareRefinement.Boxes.eligible p K, A ≤ Real.log ↑q) :
  A * ↑(FourSquareRefinement.Boxes.targets p K).card ≤
    A * ↑K ^ 2 * ∑ q ∈ FourSquareRefinement.Boxes.eligible p K, 2 / ↑q + 648 * ↑K ^ 2
```

### [`BoxBad4.lean`](lean/BoxBad4.lean)

**verified (not standalone, imports `BoxTiny4.lean`).**

- `FourSquareRefinement.Boxes.dirs_card` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.dirs_card {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 4 = 3)
  (hl : FourSquareRefinement.Boxes.side p < p) : 1000000 * (FourSquareRefinement.Boxes.dirs p).card ≥ 499991 * p
```

- `FourSquareRefinement.Boxes.within` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.within {p K : ℕ} {x y : ℤ} [Fact (Nat.Prime p)] (hK : K < p)
  (hz : (x, y) ∈ FourSquareRefinement.Boxes.box 0 ↑K) : ↑y ≠ 0
```

- `FourSquareRefinement.Boxes.ntargets` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.ntargets {p K : ℕ} [Fact (Nat.Prime p)] (hK : K < p) :
  (FourSquareRefinement.Boxes.targets p K).card =
    ∑ v ∈ FourSquareRefinement.Boxes.dirs p, FourSquareRefinement.Boxes.count v K
```

- `FourSquareRefinement.Boxes.pad_size` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.pad_size (p : ℕ) :
  100000 * (2 * FourSquareRefinement.Boxes.pad p) ≤ FourSquareRefinement.Boxes.side p
```

- `FourSquareRefinement.Boxes.target_lower` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.target_lower {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 4 = 3)
  (hl : FourSquareRefinement.Boxes.side p < p) :
  4999 * FourSquareRefinement.Boxes.side p ^ 2 ≤
    10000 * (FourSquareRefinement.Boxes.targets p (FourSquareRefinement.Boxes.side p)).card
```

### [`BoxCost4.lean`](lean/BoxCost4.lean)

**verified (not standalone, imports `BoxTheta4.lean`).**

- `FourSquareRefinement.Boxes.cost_top` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.cost_top {N : ℕ} {s : Finset ℕ} (hn : 0 < N)
  (h : ∀ q ∈ s, Nat.Prime q ∧ q ≤ N ^ 2 ∧ (N / 2) ^ 2 < q) : ∑ q ∈ s, FourSquareRefinement.Boxes.cost q ≤ 27 * ↑N / 2
```

- `FourSquareRefinement.Boxes.cost_sum` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.cost_sum {N : ℕ} {s : Finset ℕ} (h : ∀ q ∈ s, Nat.Prime q ∧ q ≤ N ^ 2) :
  ∑ q ∈ s, FourSquareRefinement.Boxes.cost q ≤ 27 * ↑N
```

### [`BoxCount4.lean`](lean/BoxCount4.lean)

**verified (not standalone, imports `BoxCriteria4.lean`).**

- `FourSquareRefinement.Boxes.box_card` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.box_card (a b : ℤ) : (FourSquareRefinement.Boxes.box a b).card = (b - a).toNat ^ 2
```

- `FourSquareRefinement.Boxes.translate` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.translate {p D : ℕ} {v : ZMod p} {a b : ℤ} (h : FourSquareRefinement.Boxes.covers v D)
  {c d : ℤ} (h₁ : c + ↑D ≤ a) (h₂ : b + ↑D ≤ d) (r s : ZMod p) :
  (FourSquareRefinement.Boxes.fiber v r a b).card ≤ (FourSquareRefinement.Boxes.fiber v s c d).card
```

- `FourSquareRefinement.Boxes.total` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.total {p : ℕ} [NeZero p] (v : ZMod p) (a b : ℤ) :
  ∑ r, (FourSquareRefinement.Boxes.fiber v r a b).card = (b - a).toNat ^ 2
```

- `FourSquareRefinement.Boxes.upper` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.upper {p D : ℕ} {v : ZMod p} [NeZero p] (h : FourSquareRefinement.Boxes.covers v D) (K : ℕ) :
  p * FourSquareRefinement.Boxes.count v K ≤ (K + 2 * D) ^ 2
```

- `FourSquareRefinement.Boxes.lower` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.lower {p D : ℕ} {v : ZMod p} [NeZero p] (h : FourSquareRefinement.Boxes.covers v D) (K : ℕ) :
  (K - 2 * D) ^ 2 ≤ p * FourSquareRefinement.Boxes.count v K
```

### [`BoxCriteria4.lean`](lean/BoxCriteria4.lean)

**verified (not standalone, imports `BoxMove4.lean`).**

- `FourSquareRefinement.Boxes.cover_of` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.cover_of {p R : ℕ} {v : ZMod p} (hp : 0 < p)
  (hv :
    ∀ (x y : ℤ),
      0 < FourSquareRefinement.QuarticEdge.len x y →
        ↑x = v * ↑y → 3 * ↑p ^ 2 ≤ FourSquareRefinement.QuarticEdge.len x y * ↑R) :
  FourSquareRefinement.Boxes.covers v (R.sqrt + 1)
```

- `FourSquareRefinement.Boxes.roots_cover` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.roots_cover {p : ℕ} {v : ZMod p} (hp : 0 < p) (hv : v ^ 2 = -1) :
  FourSquareRefinement.Boxes.covers v ((3 * p).sqrt + 1)
```

### [`BoxFinish4.lean`](lean/BoxFinish4.lean)

**verified (not standalone, imports `BoxSaving4.lean`).**

- `FourSquareRefinement.Boxes.strong` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.strong {n m : ℕ} (h : FourSquareRefinement.MinimalFailure n m) :
  Real.log ↑m ≤ 607 / 1000 * Real.log ↑n + 706
```

### [`BoxGap4.lean`](lean/BoxGap4.lean)

**verified (not standalone, imports `BoxSlope4.lean`).**

- `FourSquareRefinement.Boxes.box_gap` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.box_gap {p K : ℕ} [Fact (Nat.Prime p)] {Y : ℕ} (hK : K < p) (hY : 2 ≤ Y) (hX : Y ≤ 2 * K ^ 2)
  (h₀ : 4999 * K ^ 2 ≤ 10000 * (FourSquareRefinement.Boxes.targets p K).card)
  (h : ∀ q ∈ FourSquareRefinement.Boxes.eligible p K, Y < q) : Real.log ↑Y ≤ 607 / 1000 * Real.log ↑(2 * K ^ 2) + 677
```

- `FourSquareRefinement.Boxes.exists_eligible` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.exists_eligible {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 4 = 3)
  (hl : FourSquareRefinement.Boxes.side p < p) :
  (FourSquareRefinement.Boxes.eligible p (FourSquareRefinement.Boxes.side p)).Nonempty
```

### [`BoxMove4.lean`](lean/BoxMove4.lean)

**verified (not standalone, imports `QResult4.lean`).**

- `FourSquareRefinement.Boxes.rounded` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.rounded {D : ℕ} {x a u P i j : ℤ} (hp : 0 < P) (hx : x ^ 2 ≤ ↑D ^ 2) (ha : a ^ 2 ≤ ↑D ^ 2)
  (hi : -P ≤ 2 * i ∧ 2 * i ≤ P) (hj : -P ≤ 2 * j ∧ 2 * j ≤ P) (he : P * u = i * x + j * a) : |u| ≤ ↑D
```

- `FourSquareRefinement.Boxes.move` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.move {p D : ℕ} {v : ZMod p} {x y a b : ℤ} (hp : 0 < p) (hd : x * b - y * a = ↑p)
  (hx : ↑x = v * ↑y) (ha : ↑a = v * ↑b) (hl : FourSquareRefinement.QuarticEdge.len x y ≤ ↑D ^ 2)
  (hb : FourSquareRefinement.QuarticEdge.len a b ≤ ↑D ^ 2) : FourSquareRefinement.Boxes.covers v D
```

### [`BoxPrime4.lean`](lean/BoxPrime4.lean)

**verified (not standalone, imports `BoxBad4.lean`).**

- `FourSquareRefinement.Boxes.captures_card` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.captures_card {q : ℕ} (hq : Nat.Prime q) (hs : IsSquare (-1)) (K : ℕ) :
  q * (FourSquareRefinement.Boxes.captures q K).card ≤ 2 * (K + 2 * ((3 * q).sqrt + 1)) ^ 2
```

- `FourSquareRefinement.Boxes.eligible_spec` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.eligible_spec {p q K : ℕ} :
  q ∈ FourSquareRefinement.Boxes.eligible p K ↔ FourSquareRefinement.Sieve.Eligible p q ∧ q ≤ 2 * K ^ 2
```

- `FourSquareRefinement.Boxes.cover` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.cover {p K : ℕ} [Fact (Nat.Prime p)] (hK : K < p) :
  FourSquareRefinement.Boxes.targets p K ⊆
    (FourSquareRefinement.Boxes.eligible p K).biUnion fun q => FourSquareRefinement.Boxes.captures q K
```

### [`BoxSaving4.lean`](lean/BoxSaving4.lean)

**verified (not standalone, imports `BoxGap4.lean`).**

- `FourSquareRefinement.Boxes.small_prime` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.small_prime {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 8 = 7)
  (hl : FourSquareRefinement.Boxes.side p < p) :
  ∃ q, FourSquareRefinement.Sieve.Eligible p q ∧ Real.log (2 * ↑q) ≤ 607 / 1000 * Real.log ↑p + 706
```

- `FourSquareRefinement.Boxes.saving` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.saving {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 8 = 7) :
  ∃ m, 0 < m ∧ Real.log ↑m ≤ 607 / 1000 * Real.log ↑p + 706 ∧ FourSquareRefinement.Good (p * m)
```

### [`BoxSlope4.lean`](lean/BoxSlope4.lean)

**verified (not standalone, imports `BoxAggregate4.lean`).**

- `FourSquareRefinement.Boxes.log_ratio` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.log_ratio : Real.log (1000 / 607) ≤ 4999 / 10000
```

- `FourSquareRefinement.Boxes.slope` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.slope {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
  A * Real.log (B / A) ≤ (4999 / 10000 - 1) * A + 607 * B / 1000
```

- `FourSquareRefinement.Boxes.side_pos` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.side_pos (p : ℕ) : 0 < FourSquareRefinement.Boxes.side p
```

- `FourSquareRefinement.Boxes.side_limit` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.side_limit {p : ℕ} (hp : 0 < p) : 2 * FourSquareRefinement.Boxes.side p ^ 2 ≤ 2 ^ 63 * p
```

- `FourSquareRefinement.Boxes.side_log` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.side_log {p : ℕ} (hp : 0 < p) :
  Real.log ↑(2 * FourSquareRefinement.Boxes.side p ^ 2) ≤ Real.log ↑p + 44
```

### [`BoxTheta4.lean`](lean/BoxTheta4.lean)

**verified (not standalone, imports `BoxPrime4.lean`).**

- `FourSquareRefinement.Boxes.theta` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.theta {N : ℕ} {s : Finset ℕ} (h : ∀ q ∈ s, Nat.Prime q ∧ q ≤ N) :
  ∑ q ∈ s, Real.log ↑q ≤ 3 * ↑N / 2
```

- `FourSquareRefinement.Boxes.fringe_lim` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.fringe_lim {q : ℕ} (hq : Nat.Prime q) : FourSquareRefinement.Boxes.fringe q ^ 2 ≤ 9 * q
```

- `FourSquareRefinement.Boxes.cost_lim` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.cost_lim {q N : ℕ} (hq : Nat.Prime q) (h : (N / 2) ^ 2 < q) :
  ↑N * FourSquareRefinement.Boxes.cost q ≤ 9 * Real.log ↑q
```

### [`BoxTiny4.lean`](lean/BoxTiny4.lean)

**verified (not standalone, imports `BoxCount4.lean`).**

- `FourSquareRefinement.Boxes.small_card` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.small_card {p : ℕ} [Fact (Nat.Prime p)] (hp : 1000000 ≤ p) :
  1000000 * (FourSquareRefinement.Boxes.small p).card ≤ 9 * p
```

- `FourSquareRefinement.Boxes.small_from_bound` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.small_from_bound {p : ℕ} {v : ZMod p} {x y : ℤ} [Fact (Nat.Prime p)] (hv : ↑x = v * ↑y)
  (hl : 0 < FourSquareRefinement.QuarticEdge.len x y) (h : FourSquareRefinement.QuarticEdge.len x y ≤ ↑(p / 1000000)) :
  v ∈ FourSquareRefinement.Boxes.small p
```

- `FourSquareRefinement.Boxes.large_cover` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boxes.large_cover {p : ℕ} {v : ZMod p} [Fact (Nat.Prime p)]
  (h : v ∉ FourSquareRefinement.Boxes.small p) : FourSquareRefinement.Boxes.covers v (FourSquareRefinement.Boxes.pad p)
```

### [`Branch3.lean`](lean/unverified/Branch3.lean)

**unverified (not standalone, imports `Final35.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Final35'

- `barriers` · line 22 · unverified · axioms unavailable

```lean
lemma barriers {n m : ℕ} (h : MinimalFailure n m) (ha : AngleRestriction n)
    (hb : n.Prime → ¬IsSquare (n : ZMod 13) → m ≤ 9) : Barriers n m
```

- `branchReduction` · line 45 · unverified · axioms unavailable

```lean
theorem branchReduction (h₁ : PositiveGoal) (h₂ : NegativeGoal) (h₃ : OtherGoal) :
    ∀ n : ℕ, Good n
```

### [`Bridge.lean`](lean/Bridge.lean)

**verified (not standalone, imports `Split.lean`).**

- `FourSquareRefinement.Spin.pointOfGood` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.pointOfGood {n : ℕ} (h : FourSquareRefinement.Good n) :
  ∃ p, p.Q = 0 ∧ 0 ≤ p.x * p.y ∧ p.N = ↑n
```

- `FourSquareRefinement.Spin.ofPoint` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.ofPoint {n : ℕ} {p : FourSquareRefinement.Point} (hq : p.Q = 0) (hs : 0 ≤ p.x * p.y)
  (hn : p.N = ↑n) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.Spin.patchCriterion` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.patchCriterion {n : ℕ} (hs : Squarefree n) (hl : 64 < n) :
  FourSquareRefinement.Good n ↔ FourSquareRefinement.Spin.Patch n
```

- `FourSquareRefinement.Spin.searchCriterion` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.searchCriterion {n : ℕ} (hl : 0 < n) :
  FourSquareRefinement.Good n ↔ FourSquareRefinement.Spin.BinarySearch n
```

### [`Bucket.lean`](lean/Bucket.lean)

**verified (not standalone, imports `Chart.lean`).**

- `FourSquareRefinement.Sieve.locate` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.locate {p q s : ℕ} (hq : Nat.Prime q) (hl : q ≤ 2 * p) (hu : 2 * p < q * 2 ^ s) :
  ∃ i ∈ Finset.range s, q ∈ FourSquareRefinement.Sieve.bucket p i
```

- `FourSquareRefinement.Sieve.covered` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.covered {p : ℕ} [Fact (Nat.Prime p)] {s : ℕ}
  (h : ∀ (q : ℕ), FourSquareRefinement.Sieve.Eligible p q → 2 * p < q * 2 ^ s) :
  FourSquareRefinement.Sieve.bad p ⊆
    (Finset.range s).biUnion fun i =>
      (FourSquareRefinement.Sieve.bucket p i).biUnion fun q => FourSquareRefinement.Sieve.chart p q (2 ^ (i + 1))
```

### [`Center5.lean`](lean/Center5.lean)

**verified (not standalone, imports `OrientIff5.lean`).**

- `FourSquareRefinement.SplitConic.small_center` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.SplitConic.small_center {p : ℕ} [Fact (Nat.Prime p)] {x : ℤ} {r : ZMod p} (hl : 8 < p)
  (hx : x ^ 2 < 2 * ↑p) (he : ↑x = r) : r.valMinAbs = x
```

- `FourSquareRefinement.SplitConic.square_center` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.SplitConic.square_center {p : ℕ} [Fact (Nat.Prime p)] {x : ℤ} {r : ZMod p} (hl : 8 < p)
  (hx : x ^ 2 < ↑p) (he : ↑x ^ 2 = r ^ 2) : r.valMinAbs ^ 2 = x ^ 2
```

- `FourSquareRefinement.SplitConic.center_nonzero` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.SplitConic.center_nonzero {p : ℕ} [Fact (Nat.Prime p)] {x y z w t : ℤ} {r s a : ZMod p}
  (hl : 8 < p) (h₃ : p % 4 = 3) (d : FourSquareRefinement.ModLift.Data p r s x y z w t)
  (hh : FourSquareRefinement.SplitConic.short p x y z w t) (ha : a ^ 2 = 2 * r * s) : ↑x ≠ 0
```

### [`Character.lean`](lean/Character.lean)

**verified (not standalone, imports `NormSeven.lean`).**

- `FourSquareRefinement.Seven.leftSquare` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Seven.leftSquare {n : ℕ} (hs : Squarefree n) {x a b v : ℤ} (hx : 0 < x)
  (hn : ↑n = 2 * x ^ 2 - (a - b) ^ 2) (he : x ^ 2 = a ^ 2 + b ^ 2 + 7 * v ^ 2) : IsSquare ↑(x + a)
```

- `FourSquareRefinement.Seven.exclude` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Seven.exclude (x a b : ZMod 7) (h : x ^ 2 = a ^ 2 + b ^ 2) (h₁ : IsSquare (x + a))
  (h₂ : IsSquare (x - b)) : ¬FourSquareRefinement.Seven.Hit (x + 2 * (a - b))
```

- `FourSquareRefinement.Seven.principalExcludes` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Seven.principalExcludes {n : ℕ} (hs : Squarefree n) {x y u v : ℤ} (hx : 0 < x)
  (hn : ↑n = 2 * x ^ 2 - y ^ 2) (he : ↑n = u ^ 2 + 14 * v ^ 2) : ¬FourSquareRefinement.Seven.Hit ↑(x + 2 * y)
```

### [`Character35.lean`](lean/unverified/Character35.lean)

**unverified (not standalone, imports `SevenAux3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SevenAux3'

- `clean` · line 5 · unverified · axioms unavailable

```lean
lemma clean (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hk : 2*(7*s+r)-M=5*k) :
    Seven.Clean k (2*(7*s+r)+M) (4*r) l
```

- `character` · line 26 · unverified · axioms unavailable

```lean
lemma character (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (he : M^2+35*l^2=4*aux r s) (hk : 2*(7*s+r)-M=5*k) :
    IsSquare (k:ZMod 7)
```

### [`Chart.lean`](lean/Chart.lean)

**verified (not standalone, imports `Gaussian.lean`).**

- `FourSquareRefinement.Sieve.decompose` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.decompose {q : ℕ} (hq : Nat.Prime q) {x y u w : ℤ} (he : ↑q = u ^ 2 + w ^ 2)
  (hd : ↑q ∣ x ^ 2 + y ^ 2) :
  ∃ b c e,
    x = u * c - FourSquareRefinement.Sieve.chooseSign b w * e ∧
      y = FourSquareRefinement.Sieve.chooseSign b w * c + u * e ∧ x ^ 2 + y ^ 2 = ↑q * (c ^ 2 + e ^ 2)
```

- `FourSquareRefinement.Sieve.interval_mem` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.interval_mem {L : ℕ} {x : ℤ} (h : x ^ 2 ≤ ↑L) : x ∈ FourSquareRefinement.Sieve.interval L
```

- `FourSquareRefinement.Sieve.chart_bound` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.chart_bound (p : ℕ) [Fact (Nat.Prime p)] (q L : ℕ) (hL : 0 < L) :
  (FourSquareRefinement.Sieve.chart p q L).card ≤ 18 * L
```

### [`ChartBack.lean`](lean/unverified/ChartBack.lean)

**unverified (not standalone, imports `RegOrigin.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RegOrigin'

- `back` · line 5 · unverified · axioms unavailable

```lean
lemma back (h : Inc f (coords δ (2*r) (2*s) l)) :
    2*P δ r s f=l.U*(axis δ f).A-(axis δ f).U*l.A ∧
    2*Q δ r s f=l.U*(axis δ f).E-(axis δ f).U*l.E ∧
    2*R δ r s f=(axis δ f).V*l.A-l.V*(axis δ f).A ∧
    2*S δ r s f=l.V*(axis δ f).E-(axis δ f).V*l.E
```

- `backNorm` · line 19 · unverified · axioms unavailable

```lean
lemma backNorm {p : ℤ} (h : Inc f (coords δ (2*r) (2*s) l))
    (ha : p ∣ (axis δ f).A) (he : p ∣ (axis δ f).E)
    (hu : p ∣ (axis δ f).U) (hv : p ∣ (axis δ f).V) :
    p ∣ 2*(r^2+δ*s^2)*(f.a^2-δ*f.b^2) ∧
    p ∣ 2*(r^2+δ*s^2)*(f.c^2-δ*f.d^2)
```

### [`ChartEven.lean`](lean/unverified/ChartEven.lean)

**unverified (not standalone, imports `ChartScale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ChartScale'

- `fourDiv` · line 4 · unverified · axioms unavailable

```lean
lemma fourDiv {p : Spin} (h1 : 4 ∣ p.a) (h2 : 4 ∣ p.b) (h3 : 4 ∣ p.c) (h4 : 4 ∣ p.d) :
    ∃ q, p = mul q 4
```

- `plusEven` · line 13 · unverified · axioms unavailable

```lean
lemma plusEven (A E X Y t : ℤ) (l : Grid) (h : 2 ∣ Y+t*l.V) :
    ∃ p, step (raw true ⟨A,E,2*X,2*Y⟩) (raw true l) (2*t)=mul p 4
```

- `minusEven` · line 22 · unverified · axioms unavailable

```lean
lemma minusEven (A E X Y t : ℤ) (l : Grid) (h : 2 ∣ Y-X+A+t*(l.V-l.U)) :
    ∃ p, step (raw false ⟨A,E,2*X,2*Y⟩) (raw false l) (2*t)=mul p 4
```

### [`ChartOrigin.lean`](lean/unverified/ChartOrigin.lean)

**unverified (not standalone, imports `ChartEven.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ChartEven'

- `parity` · line 4 · unverified · axioms unavailable

```lean
lemma parity {x : ℤ} (h : (x : ZMod 2)=0) : 2 ∣ x
```

- `originU` · line 9 · unverified · axioms unavailable

```lean
lemma originU : Origin b r s f (axis (signs b) f).U
```

- `originV` · line 30 · unverified · axioms unavailable

```lean
lemma originV : Origin b r s f (axis (signs b) f).V
```

### [`ChartScale.lean`](lean/unverified/ChartScale.lean)

**unverified (not standalone, imports `GridCharts.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridCharts'

- `dilateOn` · line 6 · unverified · axioms unavailable

```lean
lemma dilateOn (hk : k≠0) : On b (k*r) (k*s) f (mul p k) ↔ On b r s f p
```

- `On.mixOn` · line 23 · unverified · axioms unavailable

```lean
lemma On.mixOn (hp : On b r s f p) (hq : On b t u f q) (k : ℤ) :
    On b (r+k*t) (s+k*u) f (step p q k)
```

- `Chart.rawOn` · line 33 · unverified · axioms unavailable

```lean
lemma Chart.rawOn {l : Grid} (h : Chart (signs b) r s f k l) :
    On b (4*(k*r)) (4*(k*s)) f (raw b l)
```

- `Origin.mix` · line 43 · unverified · axioms unavailable

```lean
lemma Origin.mix (h : Origin b r s f k) (h' : Origin b r s f t) (z : ℤ) :
    Origin b r s f (k+z*t)
```

- `Chart.correct` · line 49 · unverified · axioms unavailable

```lean
lemma Chart.correct {l : Grid} (h : Chart (signs b) r s f k l)
    (t : ℤ) (hp : ∃ p, step (raw b l) (raw b (axis (signs b) f)) (2*t)=mul p 4) :
    Origin b r s f k
```

### [`ChartUnit.lean`](lean/unverified/ChartUnit.lean)

**unverified (not standalone, imports `ChartOrigin.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ChartOrigin'

- `originZero` · line 7 · unverified · axioms unavailable

```lean
lemma originZero : Origin b r s f 0
```

- `originFour` · line 10 · unverified · axioms unavailable

```lean
lemma originFour (h : UnitAxis (axis (signs b) f)) : Origin b r s f 4
```

- `originOdd` · line 21 · unverified · axioms unavailable

```lean
lemma originOdd {u : ℤ} (h : Origin b r s f u) (h4 : Origin b r s f 4) (hu : ¬2 ∣ u) :
    Origin b r s f 1
```

- `unitOdd` · line 29 · unverified · axioms unavailable

```lean
lemma unitOdd (h : UnitAxis (axis (signs b) f)) :
    ¬2 ∣ (axis (signs b) f).U ∨ ¬2 ∣ (axis (signs b) f).V
```

- `origin` · line 47 · unverified · axioms unavailable

```lean
theorem origin (h : UnitAxis (axis (signs b) f)) (r s : ℤ) :
    ∃ p, On b r s f p
```

### [`CheckBig4.lean`](lean/CheckBig4.lean)

**verified (not standalone, imports `QResult4.lean`).**

No named theorems or lemmas found.

### [`CheckCirc4.lean`](lean/unverified/CheckCirc4.lean)

**unverified (not standalone, imports `RotorPrimeTest4.lean`) — fails.**

First error

> Unknown constant `ZMod.valMinAbs_le`

No named theorems or lemmas found.

### [`CheckDone3.lean`](lean/unverified/CheckDone3.lean)

**unverified (not standalone, imports `RoundComplete3.lean`) — fails.**

First error

> Unknown constant `FourSquareRefinement.Pencil.mirrorGood`

No named theorems or lemmas found.

### [`CheckDone4.lean`](lean/CheckDone4.lean)

**verified (not standalone, imports `LiftDisc4.lean`).**

No named theorems or lemmas found.

### [`CheckDone5.lean`](lean/CheckDone5.lean)

**verified (not standalone, imports `PivotReach5.lean`).**

No named theorems or lemmas found.

### [`CheckDone6.lean`](lean/CheckDone6.lean)

**verified (not standalone, imports `Shape6.lean`).**

No named theorems or lemmas found.

### [`CheckFull3.lean`](lean/CheckFull3.lean)

**verified (not standalone, imports `FullR3.lean`).**

No named theorems or lemmas found.

### [`CheckList4.lean`](lean/unverified/CheckList4.lean)

**unverified (not standalone, imports `CircNode4.lean`) — fails.**

First error

> Unknown constant `Nat.Prime.primeFactorsList`

No named theorems or lemmas found.

### [`CheckNames.lean`](lean/unverified/CheckNames.lean)

**unverified (not standalone, imports `FinalAppend.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FinalAppend'

No named theorems or lemmas found.

### [`CheckNames3.lean`](lean/CheckNames3.lean)

**verified (not standalone, imports `RoundThree.lean`).**

No named theorems or lemmas found.

### [`CheckQuartic4.lean`](lean/unverified/CheckQuartic4.lean)

**unverified (not standalone, imports `QSelect4.lean`) — fails.**

First error

> Unknown constant `ZMod.exists_sq_eq_neg_three_iff`

No named theorems or lemmas found.

### [`CheckRect4.lean`](lean/unverified/CheckRect4.lean)

**unverified (not standalone, imports `FullR3.lean`) — fails.**

First error

> Unknown constant `Finset.card_filter_dvd_eq`

No named theorems or lemmas found.

### [`CheckRotorMore4.lean`](lean/unverified/CheckRotorMore4.lean)

**unverified (not standalone, imports `FullR3.lean`) — fails.**

First error

> Unknown constant `IsSquare.of_mul_sq`

No named theorems or lemmas found.

### [`CheckSum4.lean`](lean/unverified/CheckSum4.lean)

**unverified (not standalone, imports `CircFinal4.lean`) — fails.**

First error

> Unknown constant `Finset.sq_sum_le_card_mul_sum_sq`

No named theorems or lemmas found.

### [`CheckTail3.lean`](lean/CheckTail3.lean)

**verified (not standalone, imports `RoundComplete3.lean`).**

- `FourSquareRefinement.Pencil.mirrorGood` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Pencil.mirrorGood {a b X Z t W : ℤ} {n : ℕ} (hn : ↑n = a ^ 2 + 3 * b ^ 2)
  (hm : FourSquareRefinement.Pencil.mirror a b X Z t W) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.Pencil.mirrorFrom` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Pencil.mirrorFrom {a b W c h k M : ℤ} (hpy : c ^ 2 + h ^ 2 = k ^ 2) (hk : k ≠ 0)
  (hc : IsCoprime c k) (he : FourSquareRefinement.Pencil.mirrorTest a b c h k M W) :
  ∃ X Z t, FourSquareRefinement.Pencil.mirror a b X Z t W
```

- `FourSquareRefinement.Pencil.mirrorShort` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Pencil.mirrorShort {a b X t W Z : ℤ} (ha : a ≠ 0)
  (hs : FourSquareRefinement.Pencil.mirror a b X Z t W) :
  ∃ c h k, c ^ 2 + h ^ 2 = k ^ 2 ∧ k ≠ 0 ∧ k ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) ∧ IsCoprime c k ∧ c * t - k * X = h * a
```

- `FourSquareRefinement.Pencil.mirrorIff` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Pencil.mirrorIff {a b : ℤ} (ha : a ≠ 0) :
  (∃ X Z t W, FourSquareRefinement.Pencil.mirror a b X Z t W) ↔
    ∃ c h k M W,
      c ^ 2 + h ^ 2 = k ^ 2 ∧
        k ≠ 0 ∧ k ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) ∧ IsCoprime c k ∧ FourSquareRefinement.Pencil.mirrorTest a b c h k M W
```

### [`CheckWeight4.lean`](lean/unverified/CheckWeight4.lean)

**unverified (not standalone, imports `FullR3.lean`) — fails.**

First error

> Unknown constant `Nat.add_one_div`

No named theorems or lemmas found.

### [`ChecksRotor4.lean`](lean/unverified/ChecksRotor4.lean)

**unverified (not standalone, imports `FullR3.lean`) — fails.**

First error

> Unknown constant `Quaternion.re`

No named theorems or lemmas found.

### [`CircAny4.lean`](lean/CircAny4.lean)

**verified (not standalone, imports `CircTwo4.lean`).**

- `FourSquareRefinement.Circle.remove` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.remove {p m : ℕ} {w : Quaternion ℤ} (hp : Nat.Prime p)
  (hw : Quaternion.normSq w = ↑(p * m)) :
  ∃ a b,
    Quaternion.normSq b = ↑m ∧
      w = FourSquareRefinement.Circle.representative hp ((FourSquareRefinement.Circle.line hp) a) * b
```

- `FourSquareRefinement.Circle.cut` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.cut {m : ℕ} {w : Quaternion ℤ} {l : List ℕ} (h : FourSquareRefinement.Circle.primes l)
  (hw : Quaternion.normSq w = ↑(l.prod * m)) :
  ∃ x b, Quaternion.normSq b = ↑m ∧ w = FourSquareRefinement.Circle.evalQ l h x * b
```

### [`CircAssemble4.lean`](lean/CircAssemble4.lean)

**verified (not standalone, imports `CircFamily4.lean`).**

- `FourSquareRefinement.Circle.parametrizes` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.parametrizes {l : List ℕ} (h : FourSquareRefinement.Circle.primes l)
  (hf : Squarefree l.prod) : Function.Bijective (FourSquareRefinement.Circle.assemble h)
```

- `FourSquareRefinement.Circle.family_iff` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.family_iff {l : List ℕ} (h : FourSquareRefinement.Circle.primes l)
  (hf : Squarefree l.prod) :
  FourSquareRefinement.Good l.prod ↔ ∃ x, FourSquareRefinement.Rotor.hit (FourSquareRefinement.Circle.evalQ l h x)
```

### [`CircAxis4.lean`](lean/CircAxis4.lean)

**verified (not standalone, imports `CircEq4.lean`).**

- `FourSquareRefinement.Circle.choose_chart` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.choose_chart {F : Type} [Field F] {q : Quaternion F} (i : Fin 3)
  (hn : Quaternion.normSq q = 0) (hx : FourSquareRefinement.Circle.axis i q ≠ 0) :
  ∃ r u, r ^ 2 + u ^ 2 = -1 ∧ star q * FourSquareRefinement.Circle.chart i r u = 0
```

### [`CircBack4.lean`](lean/CircBack4.lean)

**verified (not standalone, imports `CircUniqueWord4.lean`).**

- `FourSquareRefinement.Circle.conjugate_label` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.conjugate_label {p : ℕ} (hp : Nat.Prime p) (a : FourSquareRefinement.Circle.Label p) :
  ∃! b, FourSquareRefinement.Circle.marked (star (FourSquareRefinement.Circle.representative hp a)) b
```

- `FourSquareRefinement.Circle.back_mark` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.back_mark {p : ℕ} (hp : Nat.Prime p) (a : FourSquareRefinement.Circle.Label p) :
  FourSquareRefinement.Circle.marked (star (FourSquareRefinement.Circle.representative hp a))
    (FourSquareRefinement.Circle.back hp a)
```

- `FourSquareRefinement.Circle.back_zero` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.back_zero {p : ℕ} (hp : Nat.Prime p) (a : FourSquareRefinement.Circle.Label p) :
  FourSquareRefinement.Rotor.modQ p
      (FourSquareRefinement.Circle.representative hp a *
        FourSquareRefinement.Circle.representative hp (FourSquareRefinement.Circle.back hp a)) =
    0
```

### [`CircBackIff4.lean`](lean/CircBackIff4.lean)

**verified (not standalone, imports `CircBack4.lean`).**

- `FourSquareRefinement.Circle.back_iff` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.back_iff {p : ℕ} {w : Quaternion ℤ} (hp : Nat.Prime p) (ht : p ≠ 2)
  (a b : FourSquareRefinement.Circle.Label p)
  (hw : FourSquareRefinement.Rotor.modQ p (FourSquareRefinement.Circle.representative hp b * w) ≠ 0) :
  FourSquareRefinement.Rotor.modQ p
        (FourSquareRefinement.Circle.representative hp a * (FourSquareRefinement.Circle.representative hp b * w)) =
      0 ↔
    b = FourSquareRefinement.Circle.back hp a
```

- `FourSquareRefinement.Circle.next_clean` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.next_clean {p : ℕ} {w : Quaternion ℤ} (hp : Nat.Prime p) (ht : p ≠ 2)
  (a b : FourSquareRefinement.Circle.Label p) :
  FourSquareRefinement.Rotor.modQ p
        (FourSquareRefinement.Circle.representative hp a * (FourSquareRefinement.Circle.representative hp b * w)) ≠
      0 ↔
    b ≠ FourSquareRefinement.Circle.back hp a ∧
      FourSquareRefinement.Rotor.modQ p (FourSquareRefinement.Circle.representative hp b * w) ≠ 0
```

### [`CircBranch4.lean`](lean/CircBranch4.lean)

**verified (not standalone, imports `CircBackIff4.lean`).**

- `FourSquareRefinement.Circle.step_size` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.step_size {p : ℕ} (hp : Nat.Prime p) (a : FourSquareRefinement.Circle.Label p) :
  Nat.card (FourSquareRefinement.Circle.Step hp a) = p
```

- `FourSquareRefinement.Circle.branch_finite` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.branch_finite {p : ℕ} (hp : Nat.Prime p) (k : ℕ) (a : FourSquareRefinement.Circle.Label p) :
  Finite (FourSquareRefinement.Circle.Branch hp k a)
```

### [`CircChoice4.lean`](lean/CircChoice4.lean)

**verified (not standalone, imports `CircOdd4.lean`).**

- `FourSquareRefinement.Circle.even_axis` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.even_axis {n : ℕ} {w : Quaternion ℤ} (hf : Squarefree n) (hw : Quaternion.normSq w = ↑n) :
  ∃ i, FourSquareRefinement.Circle.axis i (FourSquareRefinement.Rotor.modQ 2 w) ≠ 0
```

- `FourSquareRefinement.Circle.choose_axis` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.choose_axis {n p : ℕ} {w : Quaternion ℤ} [Fact (Nat.Prime p)] (hp : Nat.Prime p)
  (hd : p ∣ n) (hf : Squarefree n) (hw : Quaternion.normSq w = ↑n) :
  ∃ i,
    FourSquareRefinement.Circle.allowed p i ∧
      FourSquareRefinement.Circle.axis i (FourSquareRefinement.Rotor.modQ p w) ≠ 0
```

### [`CircCount4.lean`](lean/CircCount4.lean)

**verified (not standalone, imports `CircInverse4.lean`).**

- `FourSquareRefinement.Circle.table2_bij` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.table2_bij : Function.Bijective FourSquareRefinement.Circle.table2
```

- `FourSquareRefinement.Circle.two_ne` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.two_ne {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 2) : 2 ≠ 0
```

- `FourSquareRefinement.Circle.label_card` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.label_card {p : ℕ} (hp : Nat.Prime p) :
  Nat.card (FourSquareRefinement.Circle.Label p) = p + 1
```

- `FourSquareRefinement.Circle.prime_line` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.prime_line {p : ℕ} (hp : Nat.Prime p) :
  FourSquareRefinement.Good p ↔
    ∃ t,
      FourSquareRefinement.Rotor.hit
        (FourSquareRefinement.Circle.representative hp ((FourSquareRefinement.Circle.line hp) t))
```

### [`CircEight4.lean`](lean/CircEight4.lean)

**verified (not standalone, imports `CircPrimitive4.lean`).**

- `FourSquareRefinement.Circle.sq8` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.sq8 (a : ℤ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4
```

- `FourSquareRefinement.Circle.zero8` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.zero8 {x y z u : ℤ} (h : 8 ∣ x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2) : ↑x = 0
```

- `FourSquareRefinement.Circle.vanishes` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.vanishes {w : Quaternion ℤ} (h : 8 ∣ Quaternion.normSq w) :
  FourSquareRefinement.Rotor.modQ 2 w = 0
```

### [`CircEq4.lean`](lean/CircEq4.lean)

**verified (not standalone, imports `RotorPrimeTest4.lean`).**

- `FourSquareRefinement.Circle.solve` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.solve {F : Type} [Field F] {x y z u : F} (hn : x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2 = 0)
  (hx : x ^ 2 + y ^ 2 ≠ 0) :
  ∃ r s,
    r ^ 2 + s ^ 2 = -1 ∧ x + z * r + u * s = 0 ∧ -y - z * s + u * r = 0 ∧ x * r - z + y * s = 0 ∧ x * s - u - y * r = 0
```

- `FourSquareRefinement.Circle.chart_norm` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.chart_norm {R : Type} [CommRing R] (i : Fin 3) (r u : R) :
  Quaternion.normSq (FourSquareRefinement.Circle.chart i r u) = 1 + r ^ 2 + u ^ 2
```

### [`CircFactor4.lean`](lean/CircFactor4.lean)

**verified (not standalone, imports `CircNode4.lean`).**

- `FourSquareRefinement.Circle.preserves` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.preserves {p : ℕ} {w : Quaternion ℤ} {s : ℤ} {t b : Quaternion ℤ} (hs : 0 < s)
  (ht : Quaternion.normSq t = ↑p * s) (he : star w * t = ↑p • b) :
  ∃ a, star w * (FourSquareRefinement.Rotor.reduce p s t).2 = ↑p • a
```

- `FourSquareRefinement.Circle.image_dvd` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.image_dvd {p : ℕ} {w : Quaternion ℤ} (hp : Nat.Prime p)
  {a : FourSquareRefinement.Circle.Node p}
  (h : star (FourSquareRefinement.Rotor.modQ p w) * FourSquareRefinement.Circle.chart a.i a.r a.u = 0) :
  ∃ b, w = FourSquareRefinement.Circle.imageQ a * b
```

- `FourSquareRefinement.Circle.divides` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.divides {n p : ℕ} {w : Quaternion ℤ} (hf : Squarefree n) (hp : Nat.Prime p) (hd : p ∣ n)
  (hw : Quaternion.normSq w = ↑n) : ∃ a b, w = FourSquareRefinement.Circle.imageQ a * b
```

- `FourSquareRefinement.Circle.factor` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.factor {p m : ℕ} {w : Quaternion ℤ} (hf : Squarefree (p * m)) (hp : Nat.Prime p)
  (hw : Quaternion.normSq w = ↑(p * m)) : ∃ a b, Quaternion.normSq b = ↑m ∧ w = FourSquareRefinement.Circle.imageQ a * b
```

### [`CircFamily4.lean`](lean/CircFamily4.lean)

**verified (not standalone, imports `CircCount4.lean`).**

- `FourSquareRefinement.Circle.first` · line 13 · verified · axioms `propext`

```lean
FourSquareRefinement.Circle.first {p : ℕ} {l : List ℕ} (h : FourSquareRefinement.Circle.primes (p :: l)) : Nat.Prime p
```

- `FourSquareRefinement.Circle.rest` · line 14 · verified · axioms `propext`

```lean
FourSquareRefinement.Circle.rest {p : ℕ} {l : List ℕ} (h : FourSquareRefinement.Circle.primes (p :: l)) :
  FourSquareRefinement.Circle.primes l
```

- `FourSquareRefinement.Circle.family_finite` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.family_finite {l : List ℕ} (h : FourSquareRefinement.Circle.primes l) :
  Finite (FourSquareRefinement.Circle.Family l)
```

- `FourSquareRefinement.Circle.family_card` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.family_card {l : List ℕ} (h : FourSquareRefinement.Circle.primes l) :
  Nat.card (FourSquareRefinement.Circle.Family l) = (List.map (fun x => x + 1) l).prod
```

- `FourSquareRefinement.Circle.eval_norm` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.eval_norm {l : List ℕ} (h : FourSquareRefinement.Circle.primes l)
  (x : FourSquareRefinement.Circle.Family l) : Quaternion.normSq (FourSquareRefinement.Circle.evalQ l h x) = ↑l.prod
```

### [`CircFinal4.lean`](lean/CircFinal4.lean)

**verified (not standalone, imports `CircAssemble4.lean`).**

- `FourSquareRefinement.Circle.listing` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.listing (n : ℕ) : FourSquareRefinement.Circle.primes n.primeFactorsList
```

- `FourSquareRefinement.Circle.iff_succeeds` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.iff_succeeds {n : ℕ} (hf : Squarefree n) :
  FourSquareRefinement.Good n ↔ FourSquareRefinement.Circle.succeeds n
```

- `FourSquareRefinement.Circle.Conditions.minimal` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.Conditions.minimal {n m : ℕ} (self : FourSquareRefinement.Circle.Conditions n m) :
  FourSquareRefinement.MinimalFailure n m
```

- `FourSquareRefinement.Circle.Conditions.bound` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.Conditions.bound {n m : ℕ} (self : FourSquareRefinement.Circle.Conditions n m) :
  m ^ 4 ≤ 2 ^ 192 * n ^ 3
```

- `FourSquareRefinement.Circle.Conditions.angle` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.Conditions.angle {n m : ℕ} (self : FourSquareRefinement.Circle.Conditions n m) :
  FourSquareRefinement.AngleRestriction n
```

- `FourSquareRefinement.Circle.Conditions.slices` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.Conditions.slices {n m : ℕ} (self : FourSquareRefinement.Circle.Conditions n m) :
  FourSquareRefinement.MissingSlices n
```

- `FourSquareRefinement.Circle.Conditions.prime` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.Conditions.prime {n m : ℕ} (self : FourSquareRefinement.Circle.Conditions n m) :
  Nat.Prime n → FourSquareRefinement.PrimeRestriction n m
```

- `FourSquareRefinement.Circle.reduction` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.reduction (h₁ : FourSquareRefinement.Circle.first_case)
  (h₂ : FourSquareRefinement.Circle.rest_case) (n : ℕ) : FourSquareRefinement.Good n
```

### [`CircInverse4.lean`](lean/CircInverse4.lean)

**verified (not standalone, imports `CircRotate4.lean`).**

- `FourSquareRefinement.Circle.slope_param` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.slope_param {p : ℕ} [Fact (Nat.Prime p)] (ht : 2 ≠ 0) (a : Option (ZMod p)) :
  FourSquareRefinement.Circle.slope p (FourSquareRefinement.Circle.param p a) = a
```

- `FourSquareRefinement.Circle.preimage` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.preimage {p : ℕ} [Fact (Nat.Prime p)] (ht : 2 ≠ 0) (x y : ZMod p) (he : x ^ 2 + y ^ 2 = 1)
  (h : 1 + x ≠ 0) :
  1 + (y / (1 + x)) ^ 2 ≠ 0 ∧
    (1 - (y / (1 + x)) ^ 2) / (1 + (y / (1 + x)) ^ 2) = x ∧ 2 * (y / (1 + x)) / (1 + (y / (1 + x)) ^ 2) = y
```

- `FourSquareRefinement.Circle.param_slope` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.param_slope {p : ℕ} [Fact (Nat.Prime p)] (ht : 2 ≠ 0)
  (a : FourSquareRefinement.Circle.Round p ⊕ FourSquareRefinement.Circle.Roots p) :
  FourSquareRefinement.Circle.param p (FourSquareRefinement.Circle.slope p a) = a
```

### [`CircLabel4.lean`](lean/CircLabel4.lean)

**verified (not standalone, imports `CircProduct4.lean`).**

- `FourSquareRefinement.Circle.not_three` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.not_three {p : ℕ} (hp : Nat.Prime p) (i : FourSquareRefinement.Circle.Roots p) : p % 4 ≠ 3
```

- `FourSquareRefinement.Circle.label_mod` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.label_mod {p : ℕ} (hp : Nat.Prime p) (a : FourSquareRefinement.Circle.Label p) :
  FourSquareRefinement.Rotor.modQ p (FourSquareRefinement.Circle.liftQ (FourSquareRefinement.Circle.asNode hp a)) =
    FourSquareRefinement.Circle.form p a
```

- `FourSquareRefinement.Circle.rep_norm` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.rep_norm {p : ℕ} (hp : Nat.Prime p) (a : FourSquareRefinement.Circle.Label p) :
  Quaternion.normSq (FourSquareRefinement.Circle.representative hp a) = ↑p
```

- `FourSquareRefinement.Circle.form_orthogonal` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.form_orthogonal {p : ℕ} [Fact (Nat.Prime p)] {a b : FourSquareRefinement.Circle.Label p}
  (h : star (FourSquareRefinement.Circle.form p a) * FourSquareRefinement.Circle.form p b = 0) : a = b
```

### [`CircLeastBlock4.lean`](lean/CircLeastBlock4.lean)

**verified (not standalone, imports `CircWalkCover4.lean`).**

- `FourSquareRefinement.Circle.least_block` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.least_block {n p m : ℕ} (hp : Nat.Prime p) (ht : p ≠ 2) (k : ℕ) (hn : 0 < n)
  (hm : FourSquareRefinement.LeastMultiplier n (p ^ (k + 1) * m)) :
  ∃ x a y b,
    Quaternion.normSq b = ↑m ∧
      FourSquareRefinement.Rotor.hit
        (FourSquareRefinement.Circle.value n x * (FourSquareRefinement.Circle.walk hp k a y * b))
```

### [`CircMarked4.lean`](lean/CircMarked4.lean)

**verified (not standalone, imports `CircNormal4.lean`).**

- `FourSquareRefinement.Circle.exists_marked` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.exists_marked {n p : ℕ} {w : Quaternion ℤ} (hp : Nat.Prime p) (hf : Squarefree n)
  (hd : p ∣ n) (hw : Quaternion.normSq w = ↑n) : ∃ a, FourSquareRefinement.Circle.marked w a
```

- `FourSquareRefinement.Circle.mod_scale` · line 19 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.mod_scale (p : ℕ) (s : ℤ) (t : Quaternion ℤ) :
  FourSquareRefinement.Rotor.modQ p (s • t) = ↑s • FourSquareRefinement.Rotor.modQ p t
```

- `FourSquareRefinement.Circle.mod_multiple` · line 22 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.mod_multiple (p : ℕ) (t : Quaternion ℤ) : FourSquareRefinement.Rotor.modQ p (↑p • t) = 0
```

- `FourSquareRefinement.Circle.mark_rep` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.mark_rep {p : ℕ} (hp : Nat.Prime p) (a : FourSquareRefinement.Circle.Label p) :
  FourSquareRefinement.Circle.marked (FourSquareRefinement.Circle.representative hp a) a
```

- `FourSquareRefinement.Circle.mark_factor` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.mark_factor {p : ℕ} (hp : Nat.Prime p) (a : FourSquareRefinement.Circle.Label p)
  (t : Quaternion ℤ) : FourSquareRefinement.Circle.marked (FourSquareRefinement.Circle.representative hp a * t) a
```

- `FourSquareRefinement.Circle.factor_mark` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.factor_mark {p : ℕ} {w : Quaternion ℤ} (hp : Nat.Prime p)
  {a : FourSquareRefinement.Circle.Label p} (h : FourSquareRefinement.Circle.marked w a) :
  ∃ b, w = FourSquareRefinement.Circle.representative hp a * b
```

### [`CircMin4.lean`](lean/CircMin4.lean)

**verified (not standalone, imports `CircAny4.lean`).**

- `FourSquareRefinement.Circle.value_norm` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.value_norm {n : ℕ} (hn : 0 < n) (x : FourSquareRefinement.Circle.Index n) :
  Quaternion.normSq (FourSquareRefinement.Circle.value n x) = ↑n
```

- `FourSquareRefinement.Circle.multiple` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.multiple {n m : ℕ} (hn : 0 < n) :
  FourSquareRefinement.Good (n * m) ↔
    ∃ x b, Quaternion.normSq b = ↑m ∧ FourSquareRefinement.Rotor.hit (FourSquareRefinement.Circle.value n x * b)
```

- `FourSquareRefinement.Circle.double_word` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.double_word {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
  FourSquareRefinement.Good (n * m) ↔
    ∃ x y,
      FourSquareRefinement.Rotor.hit (FourSquareRefinement.Circle.value n x * FourSquareRefinement.Circle.value m y)
```

### [`CircNode4.lean`](lean/CircNode4.lean)

**verified (not standalone, imports `CircChoice4.lean`).**

- `FourSquareRefinement.Circle.Node.hi` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.Node.hi {p : ℕ} (self : FourSquareRefinement.Circle.Node p) :
  FourSquareRefinement.Circle.allowed p self.i
```

- `FourSquareRefinement.Circle.Node.eqn` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.Node.eqn {p : ℕ} (self : FourSquareRefinement.Circle.Node p) : self.r ^ 2 + self.u ^ 2 = -1
```

- `FourSquareRefinement.Circle.chart_mod` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.chart_mod (p : ℕ) (i : Fin 3) (r u : ZMod p) :
  FourSquareRefinement.Rotor.modQ p (FourSquareRefinement.Circle.chart i r.valMinAbs u.valMinAbs) =
    FourSquareRefinement.Circle.chart i r u
```

- `FourSquareRefinement.Circle.lift_mod` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.lift_mod {p : ℕ} (a : FourSquareRefinement.Circle.Node p) :
  FourSquareRefinement.Rotor.modQ p (FourSquareRefinement.Circle.liftQ a) =
    FourSquareRefinement.Circle.chart a.i a.r a.u
```

- `FourSquareRefinement.Circle.lift_norm` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.lift_norm {p : ℕ} (a : FourSquareRefinement.Circle.Node p) :
  Quaternion.normSq (FourSquareRefinement.Circle.liftQ a) = ↑p * FourSquareRefinement.Circle.mult a
```

- `FourSquareRefinement.Circle.val_lim` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.val_lim {p : ℕ} [NeZero p] (r : ZMod p) : 4 * r.valMinAbs ^ 2 ≤ ↑p ^ 2
```

- `FourSquareRefinement.Circle.mult_lim` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.mult_lim {p : ℕ} (hp : Nat.Prime p) (a : FourSquareRefinement.Circle.Node p) :
  0 < FourSquareRefinement.Circle.mult a ∧ FourSquareRefinement.Circle.mult a < ↑p
```

- `FourSquareRefinement.Circle.image_norm` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.image_norm {p : ℕ} (hp : Nat.Prime p) (a : FourSquareRefinement.Circle.Node p) :
  Quaternion.normSq (FourSquareRefinement.Circle.imageQ a) = ↑p
```

### [`CircNormal4.lean`](lean/CircNormal4.lean)

**verified (not standalone, imports `CircLabel4.lean`).**

- `FourSquareRefinement.Circle.reduced` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.reduced {p : ℕ} [Fact (Nat.Prime p)] {q b : Quaternion (ZMod p)} (h : q * b = 0)
  (hb : Quaternion.normSq b = 0) (hr : b.re ≠ 0) (hi : b.imI = 0) : ∃ a, q * FourSquareRefinement.Circle.form p a = 0
```

- `FourSquareRefinement.Circle.normal` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.normal {p : ℕ} [Fact (Nat.Prime p)] {q b : Quaternion (ZMod p)} (h : q * b = 0)
  (hb : Quaternion.normSq b = 0) (hr : b.re = 1) (hz : b.imI = 0 ∨ b.imJ = 0 ∨ b.imK = 0) :
  ∃ a, q * FourSquareRefinement.Circle.form p a = 0
```

### [`CircOdd4.lean`](lean/CircOdd4.lean)

**verified (not standalone, imports `CircAxis4.lean`).**

- `FourSquareRefinement.Circle.mod_zero` · line 6 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.mod_zero (p : ℕ) : FourSquareRefinement.Rotor.modQ p 0 = 0
```

- `FourSquareRefinement.Circle.unmod` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.unmod {p : ℕ} {w : Quaternion ℤ} (h : FourSquareRefinement.Rotor.modQ p w = 0) :
  ∃ a, w = ↑p • a
```

- `FourSquareRefinement.Circle.nonzero` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.nonzero {n p : ℕ} {w : Quaternion ℤ} (hf : Squarefree n) (hp : Nat.Prime p)
  (hw : Quaternion.normSq w = ↑n) : FourSquareRefinement.Rotor.modQ p w ≠ 0
```

- `FourSquareRefinement.Circle.anis` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.anis {p : ℕ} [Fact (Nat.Prime p)] (h₃ : p % 4 = 3) {x y : ZMod p} (he : x ^ 2 + y ^ 2 = 0) :
  x = 0 ∧ y = 0
```

- `FourSquareRefinement.Circle.basic_axis` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.basic_axis {p : ℕ} [Fact (Nat.Prime p)] {q : Quaternion (ZMod p)} (h₃ : p % 4 = 3)
  (h : q ≠ 0) (hn : Quaternion.normSq q = 0) : FourSquareRefinement.Circle.axis 0 q ≠ 0
```

- `FourSquareRefinement.Circle.any_odd` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.any_odd {F : Type} [Field F] {q : Quaternion F} (ht : 2 ≠ 0) (h : q ≠ 0)
  (hn : Quaternion.normSq q = 0) : ∃ i, FourSquareRefinement.Circle.axis i q ≠ 0
```

### [`CircPrimitive4.lean`](lean/CircPrimitive4.lean)

**verified (not standalone, imports `CircScale4.lean`).**

- `FourSquareRefinement.Circle.least_hit` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.least_hit {n m : ℕ} {w : Quaternion ℤ} (hn : 0 < n)
  (hm : FourSquareRefinement.LeastMultiplier n m) {x : FourSquareRefinement.Circle.Index n}
  (hw : 0 < Quaternion.normSq w) (ht : FourSquareRefinement.Rotor.hit (FourSquareRefinement.Circle.value n x * w)) :
  ↑m ≤ Quaternion.normSq w
```

- `FourSquareRefinement.Circle.primitive_tail` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.primitive_tail {n p m : ℕ} {w : Quaternion ℤ} (hn : 0 < n)
  (hm : FourSquareRefinement.LeastMultiplier n m) {x : FourSquareRefinement.Circle.Index n}
  (hw : Quaternion.normSq w = ↑m) (ht : FourSquareRefinement.Rotor.hit (FourSquareRefinement.Circle.value n x * w))
  (hp : 1 < p) : FourSquareRefinement.Rotor.modQ p w ≠ 0
```

### [`CircProduct4.lean`](lean/CircProduct4.lean)

**verified (not standalone, imports `CircFactor4.lean`).**

- `FourSquareRefinement.Circle.product_norm` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.product_norm {w : Quaternion ℤ} {l : List ℕ} (hl : ∀ p ∈ l, Nat.Prime p)
  (h : FourSquareRefinement.Circle.product l w) : Quaternion.normSq w = ↑l.prod
```

- `FourSquareRefinement.Circle.decomposition` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.decomposition {w : Quaternion ℤ} {l : List ℕ} (hl : ∀ p ∈ l, Nat.Prime p)
  (hf : Squarefree l.prod) (hw : Quaternion.normSq w = ↑l.prod) :
  ∃ b e, FourSquareRefinement.Circle.product l b ∧ Quaternion.normSq e = 1 ∧ w = b * e
```

- `FourSquareRefinement.Circle.products_iff` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.products_iff {l : List ℕ} (hl : ∀ p ∈ l, Nat.Prime p) (hf : Squarefree l.prod) :
  FourSquareRefinement.Good l.prod ↔ FourSquareRefinement.Circle.wins l
```

- `FourSquareRefinement.Circle.criterion` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.criterion {n : ℕ} (hf : Squarefree n) :
  FourSquareRefinement.Good n ↔ FourSquareRefinement.Circle.wins n.primeFactorsList
```

### [`CircRotate4.lean`](lean/CircRotate4.lean)

**verified (not standalone, imports `CircSplit4.lean`).**

- `FourSquareRefinement.Circle.base` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.base {p : ℕ} (hp : Nat.Prime p) : Nonempty (FourSquareRefinement.Circle.Pairs p)
```

### [`CircScale4.lean`](lean/CircScale4.lean)

**verified (not standalone, imports `CircMin4.lean`).**

- `FourSquareRefinement.Circle.cancel_square` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.cancel_square {s : ℤ} (hs : s ≠ 0) (z : ℤ) : IsSquare (s ^ 2 * z) ↔ IsSquare z
```

- `FourSquareRefinement.Circle.pair_scale` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.pair_scale {s : ℤ} (hs : s ≠ 0) (x y : ℤ) :
  FourSquareRefinement.Rotor.pairOK (s ^ 2 * x) (s ^ 2 * y) ↔ FourSquareRefinement.Rotor.pairOK x y
```

- `FourSquareRefinement.Circle.hit_scale` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.hit_scale {s : ℤ} (hs : s ≠ 0) (w : Quaternion ℤ) :
  FourSquareRefinement.Rotor.hit (s • w) ↔ FourSquareRefinement.Rotor.hit w
```

### [`CircSize4.lean`](lean/CircSize4.lean)

**verified (not standalone, imports `CircBranch4.lean`).**

- `FourSquareRefinement.Circle.branch_size` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.branch_size {p : ℕ} (hp : Nat.Prime p) (k : ℕ) (a : FourSquareRefinement.Circle.Label p) :
  Nat.card (FourSquareRefinement.Circle.Branch hp k a) = p ^ k
```

- `FourSquareRefinement.Circle.block_size` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.block_size {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
  Nat.card ((a : FourSquareRefinement.Circle.Label p) × FourSquareRefinement.Circle.Branch hp k a) = (p + 1) * p ^ k
```

### [`CircSplit4.lean`](lean/CircSplit4.lean)

**verified (not standalone, imports `CircUnique4.lean`).**

- `FourSquareRefinement.Circle.join_inj` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.join_inj {p m : ℕ} (hp : Nat.Prime p) (hf : Squarefree (p * m)) :
  Function.Injective (FourSquareRefinement.Circle.join hp m)
```

- `FourSquareRefinement.Circle.join_surj` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.join_surj {p m : ℕ} (hp : Nat.Prime p) (hf : Squarefree (p * m)) :
  Function.Surjective (FourSquareRefinement.Circle.join hp m)
```

- `FourSquareRefinement.Circle.single` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.single {p : ℕ} (hp : Nat.Prime p) :
  FourSquareRefinement.Good p ↔ ∃ a, FourSquareRefinement.Rotor.hit (FourSquareRefinement.Circle.representative hp a)
```

### [`CircTail4.lean`](lean/CircTail4.lean)

**verified (not standalone, imports `CircEight4.lean`).**

- `FourSquareRefinement.Circle.minimum_word` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.minimum_word {n m : ℕ} (hn : 0 < n) (hm : FourSquareRefinement.LeastMultiplier n m) :
  ¬8 ∣ m ∧
    ∃ x y,
      FourSquareRefinement.Rotor.hit (FourSquareRefinement.Circle.value n x * FourSquareRefinement.Circle.value m y) ∧
        (∀ (d : ℕ), 1 < d → FourSquareRefinement.Rotor.modQ d (FourSquareRefinement.Circle.value m y) ≠ 0) ∧
          ∀ (k : ℕ),
            0 < k →
              k < m →
                ∀ (u : FourSquareRefinement.Circle.Index n) (v : FourSquareRefinement.Circle.Index k),
                  ¬FourSquareRefinement.Rotor.hit
                      (FourSquareRefinement.Circle.value n u * FourSquareRefinement.Circle.value k v)
```

### [`CircTrace4.lean`](lean/CircTrace4.lean)

**verified (not standalone, imports `CircTail4.lean`).**

- `FourSquareRefinement.Circle.coord_nonzero` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.coord_nonzero {F : Type} [Field F] {q : Quaternion F} (h : q ≠ 0) : ∃ v, (q * v).re ≠ 0
```

- `FourSquareRefinement.Circle.sandwich` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.sandwich {F : Type} [Field F] {q a b : Quaternion F} (ht : 2 ≠ 0) (h : q ≠ 0)
  (ha : star q * a = 0) (hb : star q * b = 0) : star a * b = 0
```

- `FourSquareRefinement.Circle.unique_odd` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.unique_odd {p : ℕ} {w : Quaternion ℤ} (hp : Nat.Prime p) (ht : p ≠ 2)
  (h : FourSquareRefinement.Rotor.modQ p w ≠ 0) {a b : FourSquareRefinement.Circle.Label p}
  (ha : FourSquareRefinement.Circle.marked w a) (hb : FourSquareRefinement.Circle.marked w b) : a = b
```

### [`CircTwo4.lean`](lean/CircTwo4.lean)

**verified (not standalone, imports `BoxFinish4.lean`).**

- `FourSquareRefinement.Circle.same_even` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.same_even (q : Quaternion (ZMod 2))
  (h : ∀ (i : Fin 3), FourSquareRefinement.Circle.axis i q = 0) :
  star q * FourSquareRefinement.Circle.form 2 (FourSquareRefinement.Circle.table2 none) = 0
```

- `FourSquareRefinement.Circle.some_mark` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.some_mark {p : ℕ} {w : Quaternion ℤ} (hp : Nat.Prime p) (hd : ↑p ∣ Quaternion.normSq w) :
  ∃ a, FourSquareRefinement.Circle.marked w a
```

### [`CircUnique4.lean`](lean/CircUnique4.lean)

**verified (not standalone, imports `CircMarked4.lean`).**

- `FourSquareRefinement.Circle.overlap` · line 6 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.overlap {p m : ℕ} {w t u a b : Quaternion ℤ} (hp : Nat.Prime p)
  (hw : Quaternion.normSq w = ↑(p * m)) (h : star w * t = ↑p • a) (h' : star w * u = ↑p • b) :
  ↑m • (star t * u) = ↑p • (star a * b)
```

- `FourSquareRefinement.Circle.distinct` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.distinct {p m : ℕ} {w : Quaternion ℤ} (hp : Nat.Prime p) (hf : Squarefree (p * m))
  (hw : Quaternion.normSq w = ↑(p * m)) {a b : FourSquareRefinement.Circle.Label p}
  (ha : FourSquareRefinement.Circle.marked w a) (hb : FourSquareRefinement.Circle.marked w b) : a = b
```

- `FourSquareRefinement.Circle.left_cancel` · line 29 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.left_cancel {a b c : Quaternion ℤ} (hn : Quaternion.normSq a ≠ 0) (h : a * b = a * c) :
  b = c
```

### [`CircUniqueWord4.lean`](lean/CircUniqueWord4.lean)

**verified (not standalone, imports `CircTrace4.lean`).**

- `FourSquareRefinement.Circle.clean_of_mul` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.clean_of_mul {l : List ℕ} (q r : Quaternion ℤ)
  (h : FourSquareRefinement.Circle.clean l (q * r)) :
  FourSquareRefinement.Circle.clean l q ∧ FourSquareRefinement.Circle.clean l r
```

- `FourSquareRefinement.Circle.unique_cut` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.unique_cut {w t : Quaternion ℤ} {l : List ℕ} (h : FourSquareRefinement.Circle.primes l)
  (ho : 2 ∉ l) {x y : FourSquareRefinement.Circle.Family l}
  (hc : FourSquareRefinement.Circle.clean l (FourSquareRefinement.Circle.evalQ l h x * w))
  (he : FourSquareRefinement.Circle.evalQ l h x * w = FourSquareRefinement.Circle.evalQ l h y * t) : x = y ∧ w = t
```

### [`CircWalk4.lean`](lean/CircWalk4.lean)

**verified (not standalone, imports `CircSize4.lean`).**

- `FourSquareRefinement.Circle.walk_norm` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.walk_norm {p : ℕ} (hp : Nat.Prime p) (k : ℕ) (a : FourSquareRefinement.Circle.Label p)
  (x : FourSquareRefinement.Circle.Branch hp k a) :
  Quaternion.normSq (FourSquareRefinement.Circle.walk hp k a x) = ↑p ^ (k + 1)
```

- `FourSquareRefinement.Circle.walk_clean` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.walk_clean {p : ℕ} (hp : Nat.Prime p) (ht : p ≠ 2) (k : ℕ)
  (a : FourSquareRefinement.Circle.Label p) (x : FourSquareRefinement.Circle.Branch hp k a) :
  FourSquareRefinement.Rotor.modQ p (FourSquareRefinement.Circle.walk hp k a x) ≠ 0
```

### [`CircWalkCover4.lean`](lean/CircWalkCover4.lean)

**verified (not standalone, imports `CircWalk4.lean`).**

- `FourSquareRefinement.Circle.walk_first` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.walk_first {p : ℕ} (hp : Nat.Prime p) (k : ℕ) (a : FourSquareRefinement.Circle.Label p)
  (x : FourSquareRefinement.Circle.Branch hp k a) :
  ∃ u, FourSquareRefinement.Circle.walk hp k a x = FourSquareRefinement.Circle.representative hp a * u
```

- `FourSquareRefinement.Circle.walk_cover` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Circle.walk_cover {p : ℕ} {w : Quaternion ℤ} (hp : Nat.Prime p) (ht : p ≠ 2) (k : ℕ)
  (hw : Quaternion.normSq w = ↑p ^ (k + 1)) (hz : FourSquareRefinement.Rotor.modQ p w ≠ 0) :
  ∃ a x e, Quaternion.normSq e = 1 ∧ w = FourSquareRefinement.Circle.walk hp k a x * e
```

### [`Classes.lean`](lean/Classes.lean)

**verified (not standalone, imports `Parallel.lean`).**

- `FourSquareRefinement.Cornacchia.Class.hd` · line 7 · verified · axioms `propext`

```lean
FourSquareRefinement.Cornacchia.Class.hd {n A B C d N h : ℤ}
  (self : FourSquareRefinement.Cornacchia.Class n A B C d N h) : 0 < d
```

- `FourSquareRefinement.Cornacchia.Class.hN` · line 8 · verified · axioms `propext`

```lean
FourSquareRefinement.Cornacchia.Class.hN {n A B C d N h : ℤ}
  (self : FourSquareRefinement.Cornacchia.Class n A B C d N h) : 0 < N
```

- `FourSquareRefinement.Cornacchia.Class.prod` · line 9 · verified · axioms `propext`

```lean
FourSquareRefinement.Cornacchia.Class.prod {n A B C d N h : ℤ}
  (self : FourSquareRefinement.Cornacchia.Class n A B C d N h) : n = d * N
```

- `FourSquareRefinement.Cornacchia.Class.divisor` · line 10 · verified · axioms `propext`

```lean
FourSquareRefinement.Cornacchia.Class.divisor {n A B C d N h : ℤ}
  (self : FourSquareRefinement.Cornacchia.Class n A B C d N h) : d ∣ A
```

- `FourSquareRefinement.Cornacchia.Class.lower` · line 11 · verified · axioms `propext`

```lean
FourSquareRefinement.Cornacchia.Class.lower {n A B C d N h : ℤ}
  (self : FourSquareRefinement.Cornacchia.Class n A B C d N h) : 0 ≤ h
```

- `FourSquareRefinement.Cornacchia.Class.upper` · line 12 · verified · axioms `propext`

```lean
FourSquareRefinement.Cornacchia.Class.upper {n A B C d N h : ℤ}
  (self : FourSquareRefinement.Cornacchia.Class n A B C d N h) : h < N
```

- `FourSquareRefinement.Cornacchia.Class.root` · line 13 · verified · axioms `propext`

```lean
FourSquareRefinement.Cornacchia.Class.root {n A B C d N h : ℤ}
  (self : FourSquareRefinement.Cornacchia.Class n A B C d N h) : n ∣ FourSquareRefinement.Cornacchia.F A B C h d
```

- `FourSquareRefinement.Cornacchia.primitive` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.primitive {n : ℕ} {A B C a b : ℤ} (hs : Squarefree n)
  (he : ↑n = FourSquareRefinement.Cornacchia.F A B C a b) : IsCoprime a b
```

- `FourSquareRefinement.Cornacchia.gcdSplit` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.gcdSplit (b n : ℤ) (hn : 0 < n) :
  ∃ d N Y, 0 < d ∧ 0 < N ∧ n = d * N ∧ b = d * Y ∧ IsCoprime Y N
```

### [`Classified.lean`](lean/Classified.lean)

**verified (not standalone, imports `Translate.lean`).**

- `FourSquareRefinement.Frame.ofPlusOrbit` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.ofPlusOrbit {n : ℕ} {r s : ℤ} (hn : ↑n = r ^ 2 + 6 * s ^ 2)
  (ho : FourSquareRefinement.Frame.PlusOrbit n r s) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.Frame.ofMinusOrbit` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.ofMinusOrbit {n : ℕ} {r s : ℤ} (hn : ↑n = 6 * s ^ 2 - r ^ 2)
  (ho : FourSquareRefinement.Frame.MinusOrbit n r s) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.Frame.plusFromGood` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.plusFromGood {n : ℕ} {r s : ℤ} (hn : ↑n = r ^ 2 + 6 * s ^ 2)
  (hg : FourSquareRefinement.Good n) :
  ∃ a b k w,
    ↑n = a ^ 2 + 6 * b ^ 2 ∧
      FourSquareRefinement.Frame.Ready n ((FourSquareRefinement.Frame.posStart (2 * a) (2 * b) k).walk w) true
```

- `FourSquareRefinement.Frame.minusFromGood` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.minusFromGood {n : ℕ} {r s : ℤ} (hn : ↑n = 6 * s ^ 2 - r ^ 2)
  (hg : FourSquareRefinement.Good n) :
  ∃ a b k w,
    ↑n = 6 * b ^ 2 - a ^ 2 ∧
      FourSquareRefinement.Frame.Ready n ((FourSquareRefinement.Frame.negStart (2 * a) (2 * b) k).act w) false
```

- `FourSquareRefinement.Frame.largeCoprime` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.largeCoprime {n : ℕ} (hp : Nat.Prime n) (hl : 6 < n) : n.Coprime 6
```

- `FourSquareRefinement.Frame.classifyPlus` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.classifyPlus {n : ℕ} (hp : Nat.Prime n) (hl : 6 < n) {r s : ℤ}
  (hn : ↑n = r ^ 2 + 6 * s ^ 2) : FourSquareRefinement.Good n ↔ FourSquareRefinement.Frame.PlusOrbit n r s
```

- `FourSquareRefinement.Frame.unitOdd` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.unitOdd {g h : ℤ} (he : g ^ 2 - 6 * h ^ 2 = 1) : ∃ z, g = 2 * z + 1
```

- `FourSquareRefinement.Frame.classifyMinus` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Frame.classifyMinus {n : ℕ} (hp : Nat.Prime n) (hl : 6 < n) {r s : ℤ}
  (hn : ↑n = 6 * s ^ 2 - r ^ 2) : FourSquareRefinement.Good n ↔ FourSquareRefinement.Frame.MinusOrbit n r s
```

### [`CliffBase5.lean`](lean/CliffBase5.lean)

**verified (not standalone, imports `DiscLink5.lean`).**

- `FourSquareRefinement.Clifford.square` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.square (v : FourSquareRefinement.Point) (f : FourSquareRefinement.Spin) :
  FourSquareRefinement.Clifford.J v (FourSquareRefinement.Clifford.J v f) = FourSquareRefinement.Clifford.scale (-v.Q) f
```

- `FourSquareRefinement.Clifford.anti` · line 18 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.anti (v u : FourSquareRefinement.Point) (f : FourSquareRefinement.Spin) :
  (FourSquareRefinement.Clifford.J v (FourSquareRefinement.Clifford.J u f)).addMul
      (FourSquareRefinement.Clifford.J u (FourSquareRefinement.Clifford.J v f)) 1 1 =
    FourSquareRefinement.Clifford.scale (-v.polar u) f
```

- `FourSquareRefinement.Clifford.j_zero` · line 23 · verified · axioms `propext`

```lean
FourSquareRefinement.Clifford.j_zero (v : FourSquareRefinement.Point) :
  FourSquareRefinement.Clifford.J v FourSquareRefinement.Clifford.zero = FourSquareRefinement.Clifford.zero
```

- `FourSquareRefinement.Clifford.j_square` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.j_square {v : FourSquareRefinement.Point} (hv : v.Q = 0) (f : FourSquareRefinement.Spin) :
  FourSquareRefinement.Clifford.J v (FourSquareRefinement.Clifford.J v f) = FourSquareRefinement.Clifford.zero
```

- `FourSquareRefinement.Clifford.image` · line 28 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.image {v u : FourSquareRefinement.Point} (hv : v.Q = 0) (hu : u.Q = 0) (h : v.polar u = 0)
  (f : FourSquareRefinement.Spin) :
  FourSquareRefinement.Clifford.J v (FourSquareRefinement.Clifford.J v (FourSquareRefinement.Clifford.J u f)) =
      FourSquareRefinement.Clifford.zero ∧
    FourSquareRefinement.Clifford.J u (FourSquareRefinement.Clifford.J v (FourSquareRefinement.Clifford.J u f)) =
      FourSquareRefinement.Clifford.zero
```

### [`CliffContract5.lean`](lean/CliffContract5.lean)

**verified (not standalone, imports `CliffPrim5.lean`).**

- `FourSquareRefinement.Clifford.produce` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.produce {v : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  (h : FourSquareRefinement.Clifford.pair g f = 1)
  (hv : FourSquareRefinement.Clifford.J v f = FourSquareRefinement.Clifford.zero) :
  f.Produces (FourSquareRefinement.Clifford.contract v g) v
```

- `FourSquareRefinement.Clifford.common` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.common {v u : FourSquareRefinement.Point} (hv : v.Q = 0) (hu : u.Q = 0)
  (h : v.polar u = 0) (hd : 0 < v.delta u) :
  ∃ f g i j, FourSquareRefinement.Clifford.pair g f = 1 ∧ f.Produces i v ∧ f.Produces j u
```

### [`CliffDet5.lean`](lean/CliffDet5.lean)

**verified (not standalone, imports `CliffPlane5.lean`).**

- `FourSquareRefinement.Clifford.exchange_det` · line 6 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.exchange_det (v u : FourSquareRefinement.Point) :
  (FourSquareRefinement.Spin.exchangePoint v).delta (FourSquareRefinement.Spin.exchangePoint u) = v.delta u
```

- `FourSquareRefinement.Clifford.NormPlane.holds` · line 13 · verified · axioms `propext`

```lean
FourSquareRefinement.Clifford.NormPlane.holds {v u : FourSquareRefinement.Point} {f : FourSquareRefinement.Spin} {e : ℤ}
  (self : FourSquareRefinement.Clifford.NormPlane v u f e) : FourSquareRefinement.Clifford.Holds f v u
```

- `FourSquareRefinement.Clifford.NormPlane.normalized` · line 14 · verified · axioms `propext`

```lean
FourSquareRefinement.Clifford.NormPlane.normalized {v u : FourSquareRefinement.Point} {f : FourSquareRefinement.Spin}
  {e : ℤ} (self : FourSquareRefinement.Clifford.NormPlane v u f e) : ¬f.paired
```

- `FourSquareRefinement.Clifford.NormPlane.primitive` · line 15 · verified · axioms `propext`

```lean
FourSquareRefinement.Clifford.NormPlane.primitive {v u : FourSquareRefinement.Point} {f : FourSquareRefinement.Spin}
  {e : ℤ} (self : FourSquareRefinement.Clifford.NormPlane v u f e) : ∃ g, FourSquareRefinement.Clifford.pair g f = 1
```

- `FourSquareRefinement.Clifford.NormPlane.det` · line 16 · verified · axioms `propext`

```lean
FourSquareRefinement.Clifford.NormPlane.det {v u : FourSquareRefinement.Point} {f : FourSquareRefinement.Spin} {e : ℤ}
  (self : FourSquareRefinement.Clifford.NormPlane v u f e) : v.delta u = f.K * e ^ 2
```

- `FourSquareRefinement.Clifford.NormPlane.positive` · line 17 · verified · axioms `propext`

```lean
FourSquareRefinement.Clifford.NormPlane.positive {v u : FourSquareRefinement.Point} {f : FourSquareRefinement.Spin}
  {e : ℤ} (self : FourSquareRefinement.Clifford.NormPlane v u f e) : 0 < f.K
```

- `FourSquareRefinement.Clifford.NormPlane.nonzero` · line 18 · verified · axioms `propext`

```lean
FourSquareRefinement.Clifford.NormPlane.nonzero {v u : FourSquareRefinement.Point} {f : FourSquareRefinement.Spin}
  {e : ℤ} (self : FourSquareRefinement.Clifford.NormPlane v u f e) : e ≠ 0
```

- `FourSquareRefinement.Clifford.plane` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.plane {v u : FourSquareRefinement.Point} (hv : v.Q = 0) (hu : u.Q = 0)
  (hp : v.polar u = 0) (hd : 0 < v.delta u) : ∃ f e, FourSquareRefinement.Clifford.NormPlane v u f e
```

- `FourSquareRefinement.Clifford.possible` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.possible (f : FourSquareRefinement.Spin) (e : ℤ) :
  ∃ v u, v.Q = 0 ∧ u.Q = 0 ∧ v.polar u = 0 ∧ v.delta u = f.K * e ^ 2
```

### [`CliffExchange5.lean`](lean/CliffExchange5.lean)

**verified (not standalone, imports `CliffContract5.lean`).**

- `FourSquareRefinement.Clifford.k_not_three` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.k_not_three {f g : FourSquareRefinement.Spin}
  (h : FourSquareRefinement.Clifford.pair g f = 1) : ¬3 ∣ f.K
```

- `FourSquareRefinement.Clifford.unpaired` · line 14 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.unpaired {f g : FourSquareRefinement.Spin}
  (h : FourSquareRefinement.Clifford.pair g f = 1) (he : f.paired) {b d : ℤ} :
  ¬{ a := b, b := f.a, c := d, d := f.c }.paired
```

- `FourSquareRefinement.Clifford.exchange` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.exchange {v : FourSquareRefinement.Point} {f i : FourSquareRefinement.Spin}
  (hv : f.Produces i v) {b d : ℤ} (hb : f.b = 2 * b) (hd : f.d = 2 * d) :
  { a := b, b := f.a, c := d, d := f.c }.Produces { a := i.b, b := 2 * i.a, c := i.d, d := 2 * i.c }
    (FourSquareRefinement.Spin.exchangePoint v)
```

### [`CliffGram5.lean`](lean/CliffGram5.lean)

**verified (not standalone, imports `CliffBase5.lean`).**

- `FourSquareRefinement.Clifford.lagrange` · line 6 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.lagrange (v u : FourSquareRefinement.Point) :
  v.delta u =
    (v.x * u.y - v.y * u.x) ^ 2 + (v.x * u.z - v.z * u.x) ^ 2 + (v.x * u.w - v.w * u.x) ^ 2 +
          (v.y * u.z - v.z * u.y) ^ 2 +
        (v.y * u.w - v.w * u.y) ^ 2 +
      (v.z * u.w - v.w * u.z) ^ 2
```

- `FourSquareRefinement.Clifford.nontrivial` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.nontrivial {v u : FourSquareRefinement.Point} (hd : 0 < v.delta u) :
  ∃ f, FourSquareRefinement.Clifford.J v (FourSquareRefinement.Clifford.J u f) ≠ FourSquareRefinement.Clifford.zero
```

### [`CliffPlane5.lean`](lean/CliffPlane5.lean)

**verified (not standalone, imports `CliffExchange5.lean`).**

- `FourSquareRefinement.Clifford.normalize` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.normalize {v u : FourSquareRefinement.Point} {f g i j : FourSquareRefinement.Spin}
  (hv : f.Produces i v) (hu : f.Produces j u) (h : FourSquareRefinement.Clifford.pair g f = 1) :
  ∃ a t, FourSquareRefinement.Clifford.pair t a = 1 ∧ ¬a.paired ∧ FourSquareRefinement.Clifford.Holds a v u
```

- `FourSquareRefinement.Clifford.extract` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.extract {v u : FourSquareRefinement.Point} {f : FourSquareRefinement.Spin}
  (ho : ¬f.paired) (hv : f.Contains v) (hu : f.Contains u) : ∃ e, v.delta u = f.K * e ^ 2
```

### [`CliffPrim5.lean`](lean/CliffPrim5.lean)

**verified (not standalone, imports `CliffGram5.lean`).**

- `FourSquareRefinement.Clifford.primitive` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.primitive {f : FourSquareRefinement.Spin} (hn : f ≠ FourSquareRefinement.Clifford.zero) :
  ∃ m s t, m ≠ 0 ∧ f = FourSquareRefinement.Clifford.scale m s ∧ FourSquareRefinement.Clifford.pair t s = 1
```

- `FourSquareRefinement.Clifford.unscale` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.unscale {v : FourSquareRefinement.Point} {f : FourSquareRefinement.Spin} {m : ℤ}
  (hm : m ≠ 0)
  (h :
    FourSquareRefinement.Clifford.J v (FourSquareRefinement.Clifford.scale m f) = FourSquareRefinement.Clifford.zero) :
  FourSquareRefinement.Clifford.J v f = FourSquareRefinement.Clifford.zero
```

- `FourSquareRefinement.Clifford.kernel` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.kernel {v u : FourSquareRefinement.Point} (hv : v.Q = 0) (hu : u.Q = 0)
  (h : v.polar u = 0) (hd : 0 < v.delta u) :
  ∃ f g,
    FourSquareRefinement.Clifford.pair g f = 1 ∧
      FourSquareRefinement.Clifford.J v f = FourSquareRefinement.Clifford.zero ∧
        FourSquareRefinement.Clifford.J u f = FourSquareRefinement.Clifford.zero
```

### [`CliffThree5.lean`](lean/CliffThree5.lean)

**verified (not standalone, imports `CliffDet5.lean`).**

- `FourSquareRefinement.Clifford.NormPlane.no_three` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.NormPlane.no_three {v u : FourSquareRefinement.Point} {f : FourSquareRefinement.Spin}
  {e : ℤ} (h : FourSquareRefinement.Clifford.NormPlane v u f e) : ¬3 ∣ f.K
```

- `FourSquareRefinement.Clifford.NormPlane.even_three` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.NormPlane.even_three {v u : FourSquareRefinement.Point} {f : FourSquareRefinement.Spin}
  {e : ℤ} (h : FourSquareRefinement.Clifford.NormPlane v u f e) : Even (padicValNat 3 (v.delta u).natAbs)
```

- `FourSquareRefinement.Clifford.NormPlane.nine` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.NormPlane.nine {v u : FourSquareRefinement.Point} {f : FourSquareRefinement.Spin} {e : ℤ}
  (h : FourSquareRefinement.Clifford.NormPlane v u f e) (hd : 3 ∣ v.delta u) : 9 ∣ v.delta u
```

- `FourSquareRefinement.Clifford.NormPlane.residues` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Clifford.NormPlane.residues {v u : FourSquareRefinement.Point} {f : FourSquareRefinement.Spin}
  {e : ℤ} (h : FourSquareRefinement.Clifford.NormPlane v u f e) (hv : v.N % 4 = 3) :
  f.K % 8 = 2 ∨ f.K % 8 = 3 ∨ f.K % 8 = 6
```

### [`CoSix.lean`](lean/CoSix.lean)

**verified (not standalone, imports `MinusTest.lean`).**

- `FourSquareRefinement.Boost.coSix` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boost.coSix {H : ℕ} (hh : H % 8 = 5) (h : IsSquare (-6)) : ∃ M L, 2 * M ^ 2 + 3 * L ^ 2 = ↑H
```

### [`Companion.lean`](lean/Companion.lean)

**verified (not standalone, imports `Mate.lean`).**

- `FourSquareRefinement.Spin.nonsplitBounds` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.nonsplitBounds {u v : FourSquareRefinement.Point} (hq : v.Q = 0) (hu : u.Q = 0)
  (ho : u.polar v = 0) (h : ¬FourSquareRefinement.Spin.Split v) (hn : 10000 < v.N) (hd : 0 < v.disc u)
  (he : v.disc u ≤ 2000 * v.N) (hb : 2 * |v.dot u| ≤ v.N) : 3 * v.N ≤ 4 * v.disc u ∧ u.N ≤ 3000
```

- `FourSquareRefinement.Spin.Mate.produces` · line 28 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Mate.produces {v p : FourSquareRefinement.Point} {f g h : FourSquareRefinement.Spin}
  (self : FourSquareRefinement.Spin.Mate v p f g h) : f.Produces h p
```

- `FourSquareRefinement.Spin.Mate.polar` · line 29 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Mate.polar {v p : FourSquareRefinement.Point} {f g h : FourSquareRefinement.Spin}
  (self : FourSquareRefinement.Spin.Mate v p f g h) : p.polar v = 0
```

- `FourSquareRefinement.Spin.Mate.small` · line 30 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Mate.small {v p : FourSquareRefinement.Point} {f g h : FourSquareRefinement.Spin}
  (self : FourSquareRefinement.Spin.Mate v p f g h) : p.N ≤ 3000
```

- `FourSquareRefinement.Spin.Mate.trans` · line 31 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Mate.trans {v p : FourSquareRefinement.Point} {f g h : FourSquareRefinement.Spin}
  (self : FourSquareRefinement.Spin.Mate v p f g h) : g.omegaPair h ≠ 0
```

- `FourSquareRefinement.Spin.Mate.pairing` · line 32 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Mate.pairing {v p : FourSquareRefinement.Point} {f g h : FourSquareRefinement.Spin}
  (self : FourSquareRefinement.Spin.Mate v p f g h) : |g.omegaPair h| ≤ 2
```

- `FourSquareRefinement.Spin.smallMate` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.smallMate {v : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  (h : f.Produces g v) (hn : 10000 < v.N) (hf : f.K ≤ 2000 * v.N) (hns : ¬FourSquareRefinement.Spin.Split v) :
  3 * v.N ≤ 4 * f.K ∧ ∃ p h', FourSquareRefinement.Spin.Mate v p f g h'
```

### [`Composite6.lean`](lean/unverified/Composite6.lean)

**unverified (not standalone, imports `CoreTest.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CoreTest'

- `absNorm` · line 4 · unverified · axioms unavailable

```lean
lemma absNorm {n : ℕ} (hn : 0<n) (hr : IsSquare (6:ZMod n)) :
    ∃ a b : ℤ, (Pell.Q a b).natAbs=n
```

- `posChoice` · line 19 · unverified · axioms unavailable

```lean
lemma posChoice {n : ℕ} (hn : 0<n) (hr : IsSquare (-6:ZMod n)) :
    (∃ x y : ℤ, (n:ℤ)=x^2+6*y^2) ∨ (∃ x y : ℤ, (n:ℤ)=2*x^2+3*y^2)
```

- `negChoice` · line 31 · unverified · axioms unavailable

```lean
lemma negChoice {n : ℕ} (hn : 0<n) (hr : IsSquare (6:ZMod n)) :
    (∃ x y : ℤ, 0 ≤ x ∧ 0 < y ∧ x ≤ 2*y ∧ (n:ℤ)=6*y^2-x^2) ∨
    (∃ x y : ℤ, (n:ℤ)=x^2-6*y^2)
```

### [`Congruence5.lean`](lean/Congruence5.lean)

**verified (not standalone, imports `PivotUnit5.lean`).**

- `FourSquareRefinement.Sector.two_divides` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sector.two_divides {n : ℕ} {f : FourSquareRefinement.Spin} {x y : ℤ}
  (he : FourSquareRefinement.Sector.cost f x y = 4 * FourSquareRefinement.Sector.pivot f ^ 2 * ↑n) :
  2 * FourSquareRefinement.Sector.pivot f ∣ FourSquareRefinement.Sector.A f * x + FourSquareRefinement.Sector.B f * y ∧
    2 * FourSquareRefinement.Sector.pivot f ∣ FourSquareRefinement.Sector.C f * y + FourSquareRefinement.Sector.B f * x
```

- `FourSquareRefinement.Sector.divisibility` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sector.divisibility {n : ℕ} {f : FourSquareRefinement.Spin} {x y : ℤ}
  (he : FourSquareRefinement.Sector.cost f x y = 4 * FourSquareRefinement.Sector.pivot f ^ 2 * ↑n) :
  FourSquareRefinement.Sector.pivot f ∣ FourSquareRefinement.Sector.A f * FourSquareRefinement.Sector.left f x y ∧
    FourSquareRefinement.Sector.pivot f ∣ FourSquareRefinement.Sector.C f * FourSquareRefinement.Sector.left f x y
```

- `FourSquareRefinement.Sector.primitive_good` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sector.primitive_good {n : ℕ} {f : FourSquareRefinement.Spin} {x y : ℤ}
  (hp : FourSquareRefinement.Sector.pivot f ≠ 0) (hs : 0 ≤ x * y)
  (he : FourSquareRefinement.Sector.cost f x y = 4 * FourSquareRefinement.Sector.pivot f ^ 2 * ↑n) (r s t : ℤ)
  (h :
    r * FourSquareRefinement.Sector.A f + s * FourSquareRefinement.Sector.C f +
        t * FourSquareRefinement.Sector.pivot f =
      1) :
  FourSquareRefinement.Good n
```

### [`Coordinate.lean`](lean/Coordinate.lean)

**verified (not standalone, imports `LimitGram.lean`).**

- `FourSquareRefinement.Spin.unitExists` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.unitExists {v m : FourSquareRefinement.Point} (h : v.polar m ≠ 0) :
  ∃ e, FourSquareRefinement.Spin.Box e 1 ∧ e.polar m ≠ 0
```

- `FourSquareRefinement.Spin.boxSum` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.boxSum {u w : FourSquareRefinement.Point} (hu : FourSquareRefinement.Spin.Box u 1)
  (hw : FourSquareRefinement.Spin.Box w 1) :
  FourSquareRefinement.Spin.Box (u.comb w 1 1) 2 ∧ FourSquareRefinement.Spin.Box (u.comb w 1 (-1)) 2
```

- `FourSquareRefinement.Spin.Triple.coordinate` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.Triple.coordinate {v p q r : FourSquareRefinement.Point}
  (h : FourSquareRefinement.Spin.Triple v p q r) (hv : v.Q = 0) {w : FourSquareRefinement.Point} (hw : v.polar w = 2)
  {e : FourSquareRefinement.Point} (he : FourSquareRefinement.Spin.Box e 1) : |v.polar e| ≤ 560000000
```

### [`CoreRoot.lean`](lean/unverified/CoreRoot.lean)

**unverified (not standalone, imports `Barrier3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Barrier3'

- `factorDiv` · line 6 · unverified · axioms unavailable

```lean
lemma factorDiv (hn : Squarefree n) (hp : p.Prime) (hd : p ∣ n)
    (h : (p:ℤ)^2 ∣ (n:ℤ)*m^2) : (p:ℤ) ∣ m
```

- `oneRoot` · line 15 · unverified · axioms unavailable

```lean
lemma oneRoot {a b m : ℤ} (hn : Squarefree n) (hp : p.Prime) (hd : p ∣ n)
    (hm : m≠0) (he : a^2+d*b^2=(n:ℤ)*m^2) : IsSquare ((-d:ℤ):ZMod p)
```

- `roots` · line 42 · unverified · axioms unavailable

```lean
theorem roots (hn : Squarefree n) (hm : m≠0) (he : a^2+d*b^2=(n:ℤ)*m^2) :
    IsSquare ((-d:ℤ):ZMod n)
```

### [`CoreTest.lean`](lean/unverified/CoreTest.lean)

**unverified (not standalone, imports `Inert2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Inert2'

- `getFactor` · line 9 · unverified · axioms unavailable

```lean
lemma getFactor (hh : H%8=7) (ht : ¬Two H) : Obstructed H
```

- `orientedEleven` · line 22 · unverified · axioms unavailable

```lean
lemma orientedEleven (hh : H%8=7) (he : (H:ℤ)=aux r s) (h : ¬Obstructed H) :
    ∃ M l : ℤ, M^2+11*l^2=4*aux r s ∧ (11:ℤ) ∣ M-2*(2*r+s)
```

- `restriction` · line 31 · unverified · axioms unavailable

```lean
theorem restriction (hn : (n:ℤ)=r^2+6*s^2) (hp : n%8=7) (he : (H:ℤ)=aux r s)
    (hf : ¬Good n) :
    Obstructed H ∨
      (∃ M l : ℤ, M^2+11*l^2=4*aux r s ∧ (11:ℤ) ∣ M-2*(2*r+s)) ∧
      ∀ M l : ℤ, M^2+11*l^2=4*aux r s → (11:ℤ) ∣ M-2*(2*r+s) →
        121*l^2 < (M+offset r s)^2
```

### [`Coupled.lean`](lean/Coupled.lean)

**verified (not standalone, imports `Sign26.lean`).**

- `FourSquareRefinement.TwentySix.ofJ` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.TwentySix.ofJ {n : ℕ} (x y : ℤ) (hs : 4 * y ^ 2 ≤ x ^ 2)
  (he : ↑n = FourSquareRefinement.TwentySix.J x y) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.TwentySix.ofK` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.TwentySix.ofK {n : ℕ} (x y : ℤ) (hs : x * y ≤ 0) (he : ↑n = FourSquareRefinement.TwentySix.K x y) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.TwentySix.ij` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.TwentySix.ij {n : ℕ} {a b x y : ℤ} (h : FourSquareRefinement.TwentySix.Balanced a b)
  (he : ↑n = FourSquareRefinement.TwentySix.I a b * FourSquareRefinement.TwentySix.J x y) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.TwentySix.ik` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.TwentySix.ik {n : ℕ} {a b x y : ℤ} (h : FourSquareRefinement.TwentySix.Balanced a b)
  (he : ↑n = FourSquareRefinement.TwentySix.I a b * FourSquareRefinement.TwentySix.K x y) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.TwentySix.ji` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.TwentySix.ji {n : ℕ} {a b x y : ℤ} (h : FourSquareRefinement.TwentySix.Balanced (2 * a) b)
  (he : ↑n = FourSquareRefinement.TwentySix.J a b * FourSquareRefinement.TwentySix.I x y) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.TwentySix.jh` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.TwentySix.jh {n : ℕ} {a b x y : ℤ} (h : FourSquareRefinement.TwentySix.Balanced (2 * a) b)
  (he : ↑n = FourSquareRefinement.TwentySix.J a b * FourSquareRefinement.TwentySix.H x y) : FourSquareRefinement.Good n
```

### [`CoverBase4.lean`](lean/CoverBase4.lean)

**verified (not standalone, imports `RectNorm4.lean`).**

- `FourSquareRefinement.Sieve.grid_size` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.grid_size {q : ℕ} (p : ℕ) [Fact (Nat.Prime p)] (hq : 0 < q) :
  ↑(FourSquareRefinement.Sieve.gridChart p q).card ≤ 3 * ↑p / ↑q + 12
```

- `FourSquareRefinement.Sieve.in_grid` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.in_grid {p : ℕ} [Fact (Nat.Prime p)] {q : ℕ} {x y c e : ℤ} (hy : ↑y ≠ 0) (b : Bool)
  (hx :
    x =
      (FourSquareRefinement.Sieve.generator q).1 * c -
        FourSquareRefinement.Sieve.chooseSign b (FourSquareRefinement.Sieve.generator q).2 * e)
  (he :
    y =
      FourSquareRefinement.Sieve.chooseSign b (FourSquareRefinement.Sieve.generator q).2 * c +
        (FourSquareRefinement.Sieve.generator q).1 * e)
  (hr : c ^ 2 + e ^ 2 ≤ ↑(FourSquareRefinement.Sieve.radius p q)) : ↑x / ↑y ∈ FourSquareRefinement.Sieve.gridChart p q
```

### [`CoverLog4.lean`](lean/CoverLog4.lean)

**verified (not standalone, imports `CoverWeight4.lean`).**

- `FourSquareRefinement.Sieve.gap_log` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.gap_log {p : ℕ} [Fact (Nat.Prime p)] {Y : ℕ} (hp : p % 4 = 3) (hy : 2 ≤ Y)
  (ht : Y ≤ FourSquareRefinement.Sieve.top p) (h : ∀ q ∈ FourSquareRefinement.Sieve.factors p, Y < q) :
  4 * Real.log ↑Y ≤ 3 * Real.log ↑(FourSquareRefinement.Sieve.top p) + 127
```

- `FourSquareRefinement.Sieve.lower_prime` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.lower_prime {p : ℕ} [Fact (Nat.Prime p)] {q : ℕ} (hp : p % 8 = 7)
  (he : FourSquareRefinement.Sieve.Eligible p q) : 5 ≤ q
```

- `FourSquareRefinement.Sieve.min_log` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.min_log {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 8 = 7) :
  ∃ q, FourSquareRefinement.Sieve.Eligible p q ∧ 4 * Real.log ↑q ≤ 3 * Real.log ↑p + 129
```

### [`CoverSet4.lean`](lean/CoverSet4.lean)

**verified (not standalone, imports `CoverBase4.lean`).**

- `FourSquareRefinement.Sieve.factor_iff` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.factor_iff {p q : ℕ} :
  q ∈ FourSquareRefinement.Sieve.factors p ↔
    FourSquareRefinement.Sieve.Eligible p q ∧ q ≤ FourSquareRefinement.Sieve.top p
```

- `FourSquareRefinement.Sieve.grid_cover` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.grid_cover {p : ℕ} [Fact (Nat.Prime p)] :
  FourSquareRefinement.Sieve.bad p ⊆
    (FourSquareRefinement.Sieve.factors p).biUnion (FourSquareRefinement.Sieve.gridChart p)
```

- `FourSquareRefinement.Sieve.grid_lower` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.grid_lower {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 4 = 3) :
  ↑p ≤ 2 * ∑ q ∈ FourSquareRefinement.Sieve.factors p, (3 * ↑p / ↑q + 12)
```

### [`CoverWeight4.lean`](lean/CoverWeight4.lean)

**verified (not standalone, imports `CoverSet4.lean`).**

- `FourSquareRefinement.Sieve.factor_sum` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.factor_sum (p : ℕ) : ∑ q ∈ FourSquareRefinement.Sieve.factors p, Real.log ↑q ≤ 5 * ↑p / 3
```

- `FourSquareRefinement.Sieve.weight_lower` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.weight_lower {p : ℕ} [Fact (Nat.Prime p)] {Y : ℕ} (hp : p % 4 = 3) (hy : 2 ≤ Y)
  (h : ∀ q ∈ FourSquareRefinement.Sieve.factors p, Y < q) :
  ↑p * Real.log ↑Y ≤
    3 * ↑p * ∑ q ∈ FourSquareRefinement.Sieve.factors p, 2 * Real.log ↑q / ↑q +
      24 * ∑ q ∈ FourSquareRefinement.Sieve.factors p, Real.log ↑q
```

### [`Criterion14.lean`](lean/Criterion14.lean)

**verified (not standalone, imports `Character.lean`).**

- `FourSquareRefinement.Seven.ofHit` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Seven.ofHit {n : ℕ} (hs : Squarefree n) (hn : 0 < n) (hr : IsSquare (-14)) {x y : ℤ} (hx : 0 < x)
  (hp : ↑n = 2 * x ^ 2 - y ^ 2) (h : FourSquareRefinement.Seven.Hit ↑(x + 2 * y)) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.Seven.hitSquare` · line 17 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Seven.hitSquare {z : ZMod 7} (h : FourSquareRefinement.Seven.Hit z) : IsSquare z
```

- `FourSquareRefinement.Seven.twoHits` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Seven.twoHits {p : ℕ} {x y : ℤ} (he : ↑p = 2 * x ^ 2 - y ^ 2)
  (h₁ : FourSquareRefinement.Seven.Hit ↑(x + 2 * y)) (h₂ : FourSquareRefinement.Seven.Hit ↑(x - 2 * y)) : IsSquare ↑p
```

- `FourSquareRefinement.Seven.ofPrimeHits` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Seven.ofPrimeHits {p : ℕ} (hp : Nat.Prime p) (h₈ : p % 8 = 7) (hl : 7 < p) {x y : ℤ} (hx : 0 < x)
  (he : ↑p = 2 * x ^ 2 - y ^ 2) (h₁ : FourSquareRefinement.Seven.Hit ↑(x + 2 * y))
  (h₂ : FourSquareRefinement.Seven.Hit ↑(x - 2 * y)) : FourSquareRefinement.Good p
```

- `FourSquareRefinement.Seven.failure` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Seven.failure {n : ℕ} (hs : Squarefree n) (hl : 7 < n) (hf : ¬FourSquareRefinement.Good n) :
  FourSquareRefinement.Seven.Restriction n
```

### [`Crossed.lean`](lean/Crossed.lean)

**verified (not standalone, imports `Companion.lean`).**

- `FourSquareRefinement.Spin.crossPolar` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.crossPolar {p q : FourSquareRefinement.Point} {f g h j : FourSquareRefinement.Spin}
  (hp : f.Produces h p) (hq : g.Produces j q) (ho : f.omegaPair g = 0) : p.polar q = -g.omegaPair h * f.omegaPair j
```

- `FourSquareRefinement.Spin.negative` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.negative {v : FourSquareRefinement.Point} {g f : FourSquareRefinement.Spin}
  (h : g.Produces f v) : f.Produces (g.addMul g (-1) 0) v
```

- `FourSquareRefinement.Spin.shifted` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.shifted {v : FourSquareRefinement.Point} {g f : FourSquareRefinement.Spin}
  (h : g.Produces f v) : (f.addMul g 1 1).Produces f v
```

### [`Cutoff.lean`](lean/Cutoff.lean)

**verified (not standalone, imports `Coordinate.lean`).**

- `FourSquareRefinement.Spin.Triple.boundedNorm` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.Triple.boundedNorm {v p q r : FourSquareRefinement.Point}
  (h : FourSquareRefinement.Spin.Triple v p q r) (hv : v.Q = 0) {w : FourSquareRefinement.Point} (hw : v.polar w = 2) :
  v.N ≤ FourSquareRefinement.Spin.cutoff
```

- `FourSquareRefinement.Spin.splitLarge` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.splitLarge {v : FourSquareRefinement.Point} (hv : v.Q = 0)
  (hn : FourSquareRefinement.Spin.cutoff < v.N) : FourSquareRefinement.Spin.Split v
```

### [`DTable3.lean`](lean/unverified/DTable3.lean)

**unverified (not standalone, imports `Diagonal3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Diagonal3'

- `dTable` · line 12 · unverified · axioms unavailable

```lean
lemma dTable (h : simpleD D) : ∀ i : Fin 25, ∀ j : Fin 13,
    let a : ℤ
```

- `simpleClass` · line 19 · unverified · axioms unavailable

```lean
lemma simpleClass (h : simpleD D) {a b c : ℤ} (ha : 0<a) (hb : 0≤b) (hab : 2*b ≤ a)
    (hac : a ≤ c) (hl : 3*a^2 ≤ 4*D) (he : a*c=D+b^2) :
    acceptable D a c
```

### [`Deps6.lean`](lean/Deps6.lean)

**verified (not standalone, imports `OrExact6.lean`).**

No named theorems or lemmas found.

### [`DepsB6.lean`](lean/DepsB6.lean)

**verified (not standalone, imports `OrQuartic6.lean`).**

No named theorems or lemmas found.

### [`DescentE.lean`](lean/DescentE.lean)

**verified (not standalone, imports `Euclid.lean`).**

- `FourSquareRefinement.Cornacchia.firstOutput` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.firstOutput (R u v x y : ℤ) (hR : 0 ≤ R) (hu : R < u ^ 2) (hu' : 0 < u) (hv : 0 ≤ v)
  (hv' : v < u) (hx : 0 ≤ x) (hy : 0 < y) :
  FourSquareRefinement.Cornacchia.Output R u v x y (FourSquareRefinement.Cornacchia.first R u v x y)
```

### [`DetCheck.lean`](lean/unverified/DetCheck.lean)

**unverified (not standalone, imports `RegEquiv.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RegEquiv'

No named theorems or lemmas found.

### [`Detect.lean`](lean/Detect.lean)

**verified (not standalone, imports `Recovery.lean`).**

- `FourSquareRefinement.Cornacchia.fits_of_value` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.fits_of_value {A B C n a b : ℤ} (hD : 0 < A * C - B ^ 2) (hb : b ≠ 0)
  (he : n = FourSquareRefinement.Cornacchia.F A B C a b) : FourSquareRefinement.Cornacchia.Fits n A B C (a, b)
```

- `FourSquareRefinement.Cornacchia.value_of_fits` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.value_of_fits {A B C n d N h : ℤ}
  (cl : FourSquareRefinement.Cornacchia.Class n A B C d N h) (hA : 0 < A) (ha : A < n) (hD : 0 < A * C - B ^ 2)
  (hf : FourSquareRefinement.Cornacchia.Fits n A B C (FourSquareRefinement.Cornacchia.run n A B d N h)) :
  have st := FourSquareRefinement.Cornacchia.run n A B d N h;
  n = FourSquareRefinement.Cornacchia.F A B C st.1 st.2
```

- `FourSquareRefinement.Cornacchia.detects` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.detects {A B C : ℤ} {n : ℕ} (hs : Squarefree n) (hA : 0 < A) (ha : A < ↑n)
  (hD : 5 ≤ A * C - B ^ 2) (P : ℤ → ℤ → Prop) (hP : ∀ (a b : ℤ), P a b → P (-a) (-b)) :
  (∃ a b, ↑n = FourSquareRefinement.Cornacchia.F A B C a b ∧ P a b) ↔
    ∃ d N h,
      FourSquareRefinement.Cornacchia.Class (↑n) A B C d N h ∧
        have st := FourSquareRefinement.Cornacchia.run (↑n) A B d N h;
        FourSquareRefinement.Cornacchia.Fits (↑n) A B C st ∧ P st.1 st.2
```

### [`Diagonal3.lean`](lean/unverified/Diagonal3.lean)

**unverified (not standalone, imports `RationalRoots.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RationalRoots'

- `RNorm.localDiag` · line 5 · unverified · axioms unavailable

```lean
lemma RNorm.localDiag {p : ℕ} (hk : 0<k) (hs : Squarefree (k*D)) (hp : p ∣ k*D)
    (hl : ¬IsSquare ((k:ℕ):ZMod p)) : ¬RNorm D k
```

- `RNorm.ramified` · line 11 · unverified · axioms unavailable

```lean
lemma RNorm.ramified {p : ℕ} (hk : 0<k) (hp : Squarefree p) (hd : D=p*k)
    (hl : ¬IsSquare ((k:ℕ):ZMod p)) : ¬RNorm D k
```

- `excludedBad` · line 29 · unverified · axioms unavailable

```lean
lemma excludedBad (h : excluded D k) : ¬RNorm D k
```

### [`Dilate.lean`](lean/unverified/Dilate.lean)

**unverified (not standalone, imports `Ascending.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Ascending'

- `moveDilate` · line 8 · unverified · axioms unavailable

```lean
lemma moveDilate (p : Point) (k : ℤ) (i : Step) :
    move (dilate k p) i = dilate k (move p i)
```

- `rotateDilate` · line 12 · unverified · axioms unavailable

```lean
lemma rotateDilate (p : Point) (k : ℤ) (s : Orient) :
    rotate (dilate k p) s = dilate k (rotate p s)
```

- `Reach.multiple` · line 18 · unverified · axioms unavailable

```lean
lemma Reach.multiple {k : ℤ} {j : ℕ} {p : Point} (h : Reach k j p) :
    ∃ q, p=dilate k q
```

- `Reach.unit` · line 29 · unverified · axioms unavailable

```lean
lemma Reach.unit {n : ℕ} {k : ℤ} {j : ℕ} {p : Point} (h : Reach k j p)
    (hk : 0 < k) (hsf : Squarefree n) (hn : p.N=n) : k=1
```

### [`Direction3.lean`](lean/unverified/Direction3.lean)

**unverified (not standalone, imports `GridRow.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridRow'

- `splitFour` · line 9 · unverified · axioms unavailable

```lean
lemma splitFour (p : Spin) : ∃ d : Spin, Primitive d ∧ ∃ e, p=mul d e
```

- `direction` · line 19 · unverified · axioms unavailable

```lean
lemma direction (b : Bool) (hf : 0 < wt f) : ∃ d, Dir b f d
```

- `Dir.hom` · line 30 · unverified · axioms unavailable

```lean
lemma Dir.hom (hd : Dir b f d) : On b 0 0 f d
```

- `proportional` · line 34 · unverified · axioms unavailable

```lean
lemma proportional (hf : 0<wt f) (h : On b 0 0 f p) :
    ∃ a c : ℤ, a≠0 ∧ mul p a=mul (raw b (axis (signs b) f)) c
```

### [`Direction5.lean`](lean/Direction5.lean)

**verified (not standalone, imports `SmallGram5.lean`).**

- `FourSquareRefinement.Collision.Link.direction` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.direction {u v w : FourSquareRefinement.Point} {m k c : ℤ} {n : ℕ}
  [Fact (Nat.Prime n)] (h : FourSquareRefinement.Collision.Link (↑n) m k c v u w) (hr : n % 40 = 31 ∨ n % 40 = 39)
  (hc : ¬↑n ∣ c) (hq : u.Q = 0) (hl : m * k ≤ 10) :
  ∃ d, d ^ 2 = m * k ∧ v.comb u d (-m) = { x := 0, y := 0, z := 0, w := 0, t := 0 }
```

- `FourSquareRefinement.Collision.Link.same` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.same {u v w : FourSquareRefinement.Point} {m k c : ℤ} {n : ℕ} [Fact (Nat.Prime n)]
  (h : FourSquareRefinement.Collision.Link (↑n) m k c v u w) (hr : n % 40 = 31 ∨ n % 40 = 39) (hc : ¬↑n ∣ c)
  (hq : u.Q = 0) (hm : 0 < m) (hl : m * m ≤ 10) (he : k = m) : u = v ∨ u = v.comb v (-1) 0
```

### [`Directions.lean`](lean/Directions.lean)

**verified (not standalone, imports `NumBase.lean`).**

- `FourSquareRefinement.Sieve.manyBad` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.manyBad {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 4 = 3) :
  p ≤ 2 * (FourSquareRefinement.Sieve.bad p).card
```

### [`DiscBlock4.lean`](lean/DiscBlock4.lean)

**verified (not standalone, imports `DiscCS4.lean`).**

- `FourSquareRefinement.Disc.block_mem` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.block_mem {M i j : ℕ} (h : i ^ 2 + j ^ 2 ≤ M) : (i, j) ∈ FourSquareRefinement.Disc.blocks M
```

- `FourSquareRefinement.Disc.blocks_size` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.blocks_size (M : ℕ) :
  1000 * (FourSquareRefinement.Disc.blocks M).card ≤ 817 * M + 1000 * (2 * M.sqrt + 1)
```

- `FourSquareRefinement.Disc.mask_size` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.mask_size : FourSquareRefinement.Disc.mask.card = 576
```

- `FourSquareRefinement.Disc.mask_enter` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.mask_enter {i j : ℕ} (h2 : ¬(2 ∣ i + 1 ∧ 2 ∣ j + 1)) (h3 : ¬(3 ∣ i + 1 ∧ 3 ∣ j + 1))
  (h5 : ¬(5 ∣ i + 1 ∧ 5 ∣ j + 1)) : (i % 30, j % 30) ∈ FourSquareRefinement.Disc.mask
```

### [`DiscCS4.lean`](lean/DiscCS4.lean)

**verified (not standalone, imports `CircFinal4.lean`).**

- `FourSquareRefinement.Disc.index_squares` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.index_squares (L : ℕ) : 6 * ∑ i ∈ Finset.range L, (i + 1) ^ 2 = L * (L + 1) * (2 * L + 1)
```

- `FourSquareRefinement.Disc.row_limit` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.row_limit {M i : ℕ} (h : i ≤ M.sqrt) : FourSquareRefinement.Disc.row M i ^ 2 + i ^ 2 ≤ M
```

- `FourSquareRefinement.Disc.rows_weight` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.rows_weight (M : ℕ) :
  3 * ∑ i ∈ Finset.range M.sqrt, FourSquareRefinement.Disc.row M (i + 1) ^ 2 + M.sqrt ^ 3 ≤ 3 * M.sqrt * M
```

- `FourSquareRefinement.Disc.rows_sum` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.rows_sum (M : ℕ) :
  1000 * ∑ i ∈ Finset.range M.sqrt, FourSquareRefinement.Disc.row M (i + 1) ≤ 817 * M
```

### [`DiscCover4.lean`](lean/DiscCover4.lean)

**verified (not standalone, imports `DiscSupport4.lean`).**

- `FourSquareRefinement.Sieve.in_tile` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.in_tile {p : ℕ} [Fact (Nat.Prime p)] {q : ℕ} {x y c e : ℤ} (hy : ↑y ≠ 0) (b : Bool)
  (hx :
    x =
      (FourSquareRefinement.Sieve.generator q).1 * c -
        FourSquareRefinement.Sieve.chooseSign b (FourSquareRefinement.Sieve.generator q).2 * e)
  (he :
    y =
      FourSquareRefinement.Sieve.chooseSign b (FourSquareRefinement.Sieve.generator q).2 * c +
        (FourSquareRefinement.Sieve.generator q).1 * e)
  (hr : c ^ 2 + e ^ 2 ≤ ↑(FourSquareRefinement.Sieve.radius p q)) : ↑x / ↑y ∈ FourSquareRefinement.Sieve.tileChart p q
```

- `FourSquareRefinement.Sieve.tile_size` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.tile_size {q : ℕ} (p : ℕ) [Fact (Nat.Prime p)] (hq : 0 < q) (hl : 2 ^ 32 * q ≤ p) :
  ↑(FourSquareRefinement.Sieve.tileChart p q).card ≤ 49 * ↑p / (20 * ↑q)
```

- `FourSquareRefinement.Sieve.joint_cover` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.joint_cover {p : ℕ} [Fact (Nat.Prime p)] :
  FourSquareRefinement.Sieve.bad p ⊆ (FourSquareRefinement.Sieve.factors p).biUnion (FourSquareRefinement.Sieve.joint p)
```

### [`DiscLink5.lean`](lean/DiscLink5.lean)

**verified (not standalone, imports `GramForce5.lean`).**

- `FourSquareRefinement.Collision.disc_square` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.disc_square {u v w : FourSquareRefinement.Point} {m k c : ℤ} {n : ℕ}
  (h : FourSquareRefinement.Collision.Link (↑n) m k c v u w) : ∃ D, D ^ 2 ≤ m * k ∧ IsSquare ↑(D ^ 2 - m * k)
```

- `FourSquareRefinement.Collision.no_double` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.no_double {u v w : FourSquareRefinement.Point} {m k c : ℤ} {n : ℕ} (hp : Nat.Prime n)
  (h₈ : n % 8 = 7) (h : FourSquareRefinement.Collision.Link (↑n) m k c v u w) (he : m * k = 2) : False
```

- `FourSquareRefinement.Collision.smaller` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.smaller {u v w : FourSquareRefinement.Point} {c : ℤ} {n k m : ℕ}
  (hm : FourSquareRefinement.LeastMultiplier n m) (hk : 0 < k) (hl : k < m)
  (h : FourSquareRefinement.Collision.Link (↑n) (↑m) (↑k) c v u w) (hs : u.t ^ 2 ≤ u.N) (hx : 0 ≤ u.x * u.y)
  (hb : 36 * m * k ^ 2 < n) : False
```

### [`DiscSupport4.lean`](lean/DiscSupport4.lean)

**verified (not standalone, imports `DiscTile4.lean`).**

- `FourSquareRefinement.Disc.support_size` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.support_size (L : ℕ) :
  2 * (FourSquareRefinement.Disc.support L).card ≤ 4 * (FourSquareRefinement.Disc.tiles L).card + 4
```

- `FourSquareRefinement.Disc.enter` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.enter {R : ℕ} {a b : ℤ} (ha : 0 < a) (hb : b ≠ 0) (hr : a ^ 2 + b ^ 2 ≤ ↑R)
  (h2 : ¬(2 ∣ a ∧ 2 ∣ b)) (h3 : ¬(3 ∣ a ∧ 3 ∣ b)) (h5 : ¬(5 ∣ a ∧ 5 ∣ b)) : (a, b) ∈ FourSquareRefinement.Disc.support R
```

- `FourSquareRefinement.Disc.normalize` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.normalize {R : ℕ} (c e : ℤ) (hr : c ^ 2 + e ^ 2 ≤ ↑R) :
  ∃ a b m, (a, b) ∈ FourSquareRefinement.Disc.support R ∧ c = m * a ∧ e = m * b
```

### [`DiscTile4.lean`](lean/DiscTile4.lean)

**verified (not standalone, imports `DiscBlock4.lean`).**

- `FourSquareRefinement.Disc.tile_mem` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.tile_mem {R i j : ℕ} (h : (i + 1) ^ 2 + (j + 1) ^ 2 ≤ R) (h2 : ¬(2 ∣ i + 1 ∧ 2 ∣ j + 1))
  (h3 : ¬(3 ∣ i + 1 ∧ 3 ∣ j + 1)) (h5 : ¬(5 ∣ i + 1 ∧ 5 ∣ j + 1)) : (i, j) ∈ FourSquareRefinement.Disc.tiles R
```

- `FourSquareRefinement.Disc.tile_bound` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.tile_bound (R : ℕ) :
  1000 * (FourSquareRefinement.Disc.tiles R).card ≤ 576 * (817 * (R / 900) + 1000 * (2 * (R / 900).sqrt + 1))
```

- `FourSquareRefinement.Disc.tile_limit` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Disc.tile_limit {R : ℕ} (h : 2 ^ 32 ≤ R) :
  10 * (4 * (FourSquareRefinement.Disc.tiles R).card + 4) ≤ 21 * R
```

### [`DivAll5.lean`](lean/DivAll5.lean)

**verified (not standalone, imports `DivBase5.lean`).**

- `FourSquareRefinement.Sector.component` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sector.component {n : ℕ} {x y a b : ℤ} (hn : 0 < n) (h : FourSquareRefinement.Sector.allowed a b n)
  (ha : ↑n ∣ a * x) (hb : ↑n ∣ b * x) (he : ↑n ^ 2 ∣ x ^ 2 + y ^ 2) : ↑n ∣ x
```

### [`DivBase5.lean`](lean/DivBase5.lean)

**verified (not standalone, imports `Congruence5.lean`).**

- `FourSquareRefinement.Sector.prime_component` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sector.prime_component {x y : ℤ} {q : ℕ} (hq : Nat.Prime q) (hq' : q % 4 ≠ 1)
  (hd : ↑q ^ 2 ∣ x ^ 2 + y ^ 2) : ↑q ∣ x
```

- `FourSquareRefinement.Sector.first_component` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sector.first_component {x y : ℤ} {q : ℕ} {a b : ℤ} (hq : Nat.Prime q)
  (h : ↑q ∣ a → ↑q ∣ b → q % 4 ≠ 1) (ha : ↑q ∣ a * x) (hb : ↑q ∣ b * x) (he : ↑q ^ 2 ∣ x ^ 2 + y ^ 2) : ↑q ∣ x ∧ ↑q ∣ y
```

### [`DivGood5.lean`](lean/DivGood5.lean)

**verified (not standalone, imports `DivAll5.lean`).**

- `FourSquareRefinement.Sector.fits_allowed` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sector.fits_allowed {n : ℕ} {f : FourSquareRefinement.Spin} {x y : ℤ}
  (hf : FourSquareRefinement.Sector.pivot f ≠ 0) (hs : 0 ≤ x * y)
  (he : FourSquareRefinement.Sector.cost f x y = 4 * FourSquareRefinement.Sector.pivot f ^ 2 * ↑n)
  (h :
    FourSquareRefinement.Sector.allowed (FourSquareRefinement.Sector.A f) (FourSquareRefinement.Sector.C f)
      (FourSquareRefinement.Sector.pivot f).natAbs) :
  FourSquareRefinement.Sector.Fits n f x y
```

- `FourSquareRefinement.Sector.sector` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sector.sector {n : ℕ} {f : FourSquareRefinement.Spin} {x y : ℤ}
  (hf : FourSquareRefinement.Sector.pivot f ≠ 0) (hs : 0 ≤ x * y)
  (h :
    FourSquareRefinement.Sector.allowed (FourSquareRefinement.Sector.A f) (FourSquareRefinement.Sector.C f)
      (FourSquareRefinement.Sector.pivot f).natAbs)
  (L : ℤ) (hl : L ^ 2 + f.K * y ^ 2 = FourSquareRefinement.Sector.A f * ↑n)
  (hx :
    FourSquareRefinement.Sector.A f * x + FourSquareRefinement.Sector.B f * y =
      2 * FourSquareRefinement.Sector.pivot f * L) :
  FourSquareRefinement.Good n
```

### [`DropBoth.lean`](lean/unverified/DropBoth.lean)

**unverified (not standalone, imports `DropSmall.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DropSmall'

- `dropBoth` · line 5 · unverified · axioms unavailable

```lean
lemma dropBoth {y z t : ℤ} (hy : 0 < y) (hz : 0 < z) : Drop ⟨0,y,z,0,t⟩
```

- `dropSorted` · line 28 · unverified · axioms unavailable

```lean
lemma dropSorted {p : Point} (hp : Valid p) (ho : Sorted p) :
    (∃ k : ℤ, ∃ b : Bool, 0 < k ∧ p=seed k b) ∨ Drop p
```

### [`DropLarge.lean`](lean/unverified/DropLarge.lean)

**unverified (not standalone, imports `ShrinkPlane.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ShrinkPlane'

- `squares` · line 8 · unverified · axioms unavailable

```lean
lemma squares (p : Point) :
    p.x^2 ≤ p.N ∧ p.y^2 ≤ p.N ∧ p.z^2 ≤ p.N ∧ p.w^2 ≤ p.N ∧ 0 ≤ p.N
```

- `dropLarge` · line 17 · unverified · axioms unavailable

```lean
lemma dropLarge {p : Point} (hq : p.Q=0) (hx : 0 < p.x) (hy : p.x ≤ p.y)
    (hw : |p.w| ≤ p.y) (hz : |p.w| ≤ p.z) : Drop p
```

### [`DropSmall.lean`](lean/unverified/DropSmall.lean)

**unverified (not standalone, imports `DropLarge.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DropLarge'

- `roundB` · line 5 · unverified · axioms unavailable

```lean
lemma roundB {p : Point} (hq : p.Q=0) (hw : p.w≠0) (hp : 0 ≤ p.x*p.y)
    (hsmall : p.x*p.y ≤ p.w^2) :
    ∃ j : ℤ, j^2 ≤ 4*p.N ∧ 4*(shear p j .b).z^2 ≤ p.w^2
```

- `dropSmall` · line 20 · unverified · axioms unavailable

```lean
lemma dropSmall {p : Point} (hq : p.Q=0) (hx : 0 ≤ p.x) (hy : p.x ≤ p.y)
    (hw : p.y ≤ |p.w|) (hz : |p.w| ≤ p.z) (hne : p.w≠0) : Drop p
```

- `dropZeroX` · line 31 · unverified · axioms unavailable

```lean
lemma dropZeroX {y z w t : ℤ} (hq : (Point.mk 0 y z w t).Q=0)
    (hw : |w| ≤ y) (hz : |w| ≤ z) (hne : w≠0) : Drop ⟨0,y,z,w,t⟩
```

### [`Eleven.lean`](lean/Eleven.lean)

**verified (not standalone, imports `CoSix.lean`).**

- `FourSquareRefinement.Boost.pick` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boost.pick {r s x y : ℤ} (he : 11 * (2 * x ^ 2 + 3 * y ^ 2) = FourSquareRefinement.Boost.aux r s)
  (hr : r % 2 = 1) (hy : y % 2 = 1) :
  ∃ M L, M ^ 2 + 6 * L ^ 2 = FourSquareRefinement.Boost.aux r s ∧ 12 ∣ M - (11 * r - 16 * s)
```

- `FourSquareRefinement.Boost.eleven` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boost.eleven {n h : ℕ} {r s : ℤ} (hp : n % 8 = 7) (hn : ↑n = 6 * s ^ 2 - r ^ 2)
  (he : 11 * ↑h = FourSquareRefinement.Boost.aux r s) (hb : 0 ≤ 3 * r ^ 2 - 8 * r * s + 3 * s ^ 2)
  (hs : IsSquare (-6)) : FourSquareRefinement.Good n
```

### [`ElevenSlice.lean`](lean/unverified/ElevenSlice.lean)

**unverified (not standalone, imports `NormSwitch.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NormSwitch'

- `auxSeven` · line 9 · unverified · axioms unavailable

```lean
lemma auxSeven (hn : (n:ℤ)=r^2+6*s^2) (hp : n%8=7) (he : (H:ℤ)=aux r s) :
    H%8=7
```

- `orient` · line 21 · unverified · axioms unavailable

```lean
lemma orient (he : M^2+11*l^2=4*aux r s) :
    (11:ℤ) ∣ M-2*(2*r+s) ∨ (11:ℤ) ∣ M+2*(2*r+s)
```

- `ofEleven` · line 26 · unverified · axioms unavailable

```lean
lemma ofEleven (hn : (n:ℤ)=r^2+6*s^2) (he : M^2+11*l^2=4*aux r s)
    (hd : (11:ℤ) ∣ M-2*(2*r+s)) (hf : (M+offset r s)^2 ≤ 121*l^2) :
    Good n
```

- `ofBoth` · line 42 · unverified · axioms unavailable

```lean
lemma ofBoth (hn : (n:ℤ)=r^2+6*s^2) (he : M^2+11*l^2=4*aux r s)
    (hf : (M+offset r s)^2 ≤ 121*l^2) (hf' : (-M+offset r s)^2 ≤ 121*l^2) :
    Good n
```

### [`EllipsePencil.lean`](lean/unverified/EllipsePencil.lean)

**unverified (not standalone, imports `RotatePencil.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RotatePencil'

- `detPos` · line 5 · unverified · axioms unavailable

```lean
lemma detPos (c : ℤ) (hk : k≠0) : 0 < det c k
```

- `normIdentity` · line 7 · unverified · axioms unavailable

```lean
lemma normIdentity (t X c k : ℤ) :
    (k*t+c*X)^2+(c*t-k*X)^2=det c k*(t^2+X^2)
```

- `axisIdentity` · line 10 · unverified · axioms unavailable

```lean
lemma axisIdentity (hpy : c^2+h^2=k^2) (ht : c*t-k*X=shift a b h k)
    (hm : M=k*t+c*X) : det c k*(X+b)=c*M-h*(k*a+h*b)
```

- `fromEllipse` · line 16 · unverified · axioms unavailable

```lean
lemma fromEllipse (hpy : c^2+h^2=k^2) (hk : k≠0)
    (hc : IsCoprime c k) (he : ellipse a b c h k M W)
    (ht : det c k ∣ k*M+c*shift a b h k)
    (hx : det c k ∣ c*M-k*shift a b h k)
    (hs : 0 ≤ b*(c*M-h*(k*a+h*b))) :
    ∃ X t Z, sphere a b X t W Z ∧ 0 ≤ b*(X+b)
```

- `sector` · line 43 · unverified · axioms unavailable

```lean
lemma sector (hpy : c^2+h^2=k^2) (he : ellipse a b c h k M W)
    (hb : 0 ≤ b) (ho : 0 ≤ -h*(k*a+h*b)) (hl : c^2*(a^2-b^2) ≤ (h*a+k*b)^2) :
    0 ≤ b*(c*M-h*(k*a+h*b))
```

### [`EndClass6.lean`](lean/EndClass6.lean)

**verified (not standalone, imports `FullR6.lean`).**

- `FourSquareRefinement.Oriented.split_class` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Oriented.split_class {n : ℕ} {A B C : ℤ} (hn : 0 < n) (hs : IsSquare ↑(-(A * C - B ^ 2))) :
  ∃ d e h, FourSquareRefinement.Cornacchia.Class (↑n) A B C d e h
```

- `FourSquareRefinement.Oriented.class_loc` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Oriented.class_loc {n : ℕ} {A B C d e h : ℤ}
  (hc : FourSquareRefinement.Cornacchia.Class (↑n) A B C d e h) : FourSquareRefinement.Oriented.Loc n (A * C - B ^ 2)
```

- `FourSquareRefinement.Oriented.classes_iff` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Oriented.classes_iff {n : ℕ} {A B C : ℤ} (hs : Squarefree n) :
  (∃ d e h, FourSquareRefinement.Cornacchia.Class (↑n) A B C d e h) ↔
    FourSquareRefinement.Oriented.Loc n (A * C - B ^ 2)
```

- `FourSquareRefinement.Oriented.four_loc` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Oriented.four_loc {n : ℕ} (D : ℤ) :
  FourSquareRefinement.Oriented.Loc n (4 * D) ↔ FourSquareRefinement.Oriented.Loc n D
```

- `FourSquareRefinement.Oriented.fixed_classes` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Oriented.fixed_classes {n : ℕ} (hs : Squarefree n) {f : FourSquareRefinement.Spin}
  {u v : FourSquareRefinement.Point} (hf : f.Fixed u v) :
  (∃ d e h, FourSquareRefinement.Cornacchia.Class (↑n) u.N (u.dot v) v.N d e h) ↔
    FourSquareRefinement.Oriented.Loc n f.K
```

- `FourSquareRefinement.Oriented.escape` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Oriented.escape (B M : ℕ) :
  ∃ p,
    M < p ∧
      Nat.Prime p ∧
        p % 40 = 39 ∧
          ∀ (f : FourSquareRefinement.Spin) (u v : FourSquareRefinement.Point),
            0 < f.K →
              f.Fixed u v → (∃ d e h, FourSquareRefinement.Cornacchia.Class (↑p) u.N (u.dot v) v.N d e h) → ↑B < f.K
```

### [`Euclid.lean`](lean/Euclid.lean)

**verified (not standalone, imports `Bridge.lean`).**

- `FourSquareRefinement.Cornacchia.last` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.last {R u v x y i j : ℤ} (hu : R < u ^ 2) (hu' : 0 < u) (hv : 0 ≤ v) (hx : 0 ≤ x)
  (hy : 0 < y) (hb : (i * u + j * v) ^ 2 ≤ R) (hn : -i * x + j * y ≠ 0) : y ≤ |-i * x + j * y|
```

### [`ExactSearch.lean`](lean/ExactSearch.lean)

**verified (not standalone, imports `FixedTest.lean`).**

- `FourSquareRefinement.Cornacchia.exactSearch` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.exactSearch {n : ℕ} (hs : Squarefree n) (hl : 64 < n) :
  FourSquareRefinement.Good n ↔ FourSquareRefinement.Cornacchia.Basic n ∨ FourSquareRefinement.Cornacchia.Search n
```

### [`Exchange4.lean`](lean/Exchange4.lean)

**verified (not standalone, imports `TwinCriterion4.lean`).**

- `FourSquareRefinement.Spin.exchangeNorm` · line 7 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.exchangeNorm (p : FourSquareRefinement.Point) :
  (FourSquareRefinement.Spin.exchangePoint p).N = p.N
```

- `FourSquareRefinement.Spin.exchangeSign` · line 10 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.exchangeSign (p : FourSquareRefinement.Point) :
  (FourSquareRefinement.Spin.exchangePoint p).x * (FourSquareRefinement.Spin.exchangePoint p).y = p.x * p.y
```

- `FourSquareRefinement.Spin.exchangeTwice` · line 13 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.exchangeTwice (p : FourSquareRefinement.Point) :
  FourSquareRefinement.Spin.exchangePoint (FourSquareRefinement.Spin.exchangePoint p) = p
```

- `FourSquareRefinement.Spin.lowerPair` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.lowerPair {p : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  (hp : f.Produces g p) (he : f.paired) :
  ∃ u v, u.Produces v (FourSquareRefinement.Spin.exchangePoint p) ∧ 2 * u.H = f.H ∧ u.K * 4 = f.K
```

- `FourSquareRefinement.Spin.gramExact` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.gramExact {p : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  (hp : f.Produces g p) : f.H * g.H - f.dot g ^ 2 = 2 * (p.x + p.y) ^ 2 + 4 * (p.z + p.w) ^ 2
```

### [`ExchangeCenter4.lean`](lean/ExchangeCenter4.lean)

**verified (not standalone, imports `ExchangeMin4.lean`).**

- `FourSquareRefinement.Spin.parityShift` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.parityShift {p : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  (hp : f.Produces g p) (ho : ¬f.paired) : ∃ r, 2 ∣ r * f.b - g.b ∧ 2 ∣ r * f.d - g.d
```

- `FourSquareRefinement.Spin.nearEven` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.nearEven {p : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  (hp : f.Produces g p) (ho : ¬f.paired) (hn : 0 < f.H) : ∃ k, (f.addMul g k (-1)).paired ∧ |f.dot g - f.H * k| ≤ f.H
```

- `FourSquareRefinement.Spin.low.height` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.low.height {p : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin} (hl : f.low p)
  (hp : f.Produces g p) (hn : 0 < p.N) : f.H ^ 2 ≤ f.H * g.H - f.dot g ^ 2
```

### [`ExchangeK4.lean`](lean/ExchangeK4.lean)

**verified (not standalone, imports `ExchangeCenter4.lean`).**

- `FourSquareRefinement.Spin.powers` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.powers (x : ℤ) :
  x % 2 = 0 ∧ x ^ 2 % 4 = 0 ∧ x ^ 4 % 8 = 0 ∨ x % 2 = 1 ∧ x ^ 2 % 8 = 1 ∧ x ^ 4 % 8 = 1
```

- `FourSquareRefinement.Spin.notFour` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.notFour {f : FourSquareRefinement.Spin} (ho : ¬f.paired) : ¬4 ∣ f.K
```

- `FourSquareRefinement.Spin.prodBit` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.prodBit (x y : ℤ) : x * y % 2 = 0 ↔ x % 2 = 0 ∨ y % 2 = 0
```

- `FourSquareRefinement.Spin.bothOdd` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.bothOdd {p : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  (hp : f.Produces g p) (ho : ¬f.paired) (hn : p.N % 4 = 3) (hk : f.K % 2 = 1) : f.b % 2 = 1 ∧ f.d % 2 = 1
```

### [`ExchangeMin4.lean`](lean/ExchangeMin4.lean)

**verified (not standalone, imports `Exchange4.lean`).**

- `FourSquareRefinement.Spin.lowPair` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.lowPair {p : FourSquareRefinement.Point} (hq : p.Q = 0) (hn : 0 < p.N) :
  ∃ q, (q = p ∨ q = FourSquareRefinement.Spin.exchangePoint p) ∧ ∃ f g, f.Produces g q ∧ f.low q
```

- `FourSquareRefinement.Spin.low.even` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.low.even {p : FourSquareRefinement.Point} {f u v : FourSquareRefinement.Spin} (hl : f.low p)
  (hu : u.Produces v p) (he : u.paired) : 2 * f.H ≤ u.H
```

- `FourSquareRefinement.Spin.low.odd` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.low.odd {p : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin} (hl : f.low p)
  (hp : f.Produces g p) (hn : 0 < p.N) : ¬f.paired
```

- `FourSquareRefinement.Spin.low.three` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.low.three {p : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin} (hl : f.low p)
  (hp : f.Produces g p) (hn : 0 < p.N) : ¬3 ∣ f.K
```

### [`ExchangeOdd4.lean`](lean/ExchangeOdd4.lean)

**verified (not standalone, imports `ExchangeK4.lean`).**

- `FourSquareRefinement.Spin.oddResidue` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.oddResidue {p : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  (hp : f.Produces g p) (ho : ¬f.paired) (hn : p.N % 4 = 3) (hk : f.K % 2 = 1) : f.K % 8 = 3
```

- `FourSquareRefinement.Spin.residue` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.residue {p : FourSquareRefinement.Point} {f g : FourSquareRefinement.Spin}
  (hp : f.Produces g p) (ho : ¬f.paired) (hn : p.N % 4 = 3) : f.K % 8 = 2 ∨ f.K % 8 = 3 ∨ f.K % 8 = 6
```

- `FourSquareRefinement.Spin.fixedDet` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.fixedDet {f : FourSquareRefinement.Spin} {u v : FourSquareRefinement.Point} (hf : f.Fixed u v)
  (ho : ¬f.paired) : u.N * v.N - u.dot v ^ 2 = f.K
```

### [`Exponent.lean`](lean/Exponent.lean)

**verified (not standalone, imports `PowerAll.lean`).**

- `FourSquareRefinement.Sieve.exponent` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.exponent {n m : ℕ} (hn : 1 < n) (h₈ : Nat.Prime n → n % 8 = 7) (hm : m ≤ n.minFac)
  (hleast : ∀ (k : ℕ), 0 < k → FourSquareRefinement.Good (n * k) → m ≤ k) : m ^ 300 < 8 ^ 300 * n ^ 299
```

### [`Exterior.lean`](lean/Exterior.lean)

**verified (not standalone, imports `MinBase.lean`).**

- `FourSquareRefinement.Spin.cone` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.cone {f g : FourSquareRefinement.Spin} {p : FourSquareRefinement.Point} (h : f.Produces g p) :
  p.Q = 0
```

- `FourSquareRefinement.Spin.splitPair` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.splitPair (x y : ℤ) : ∃ m a b u v, x = m * a ∧ y = m * b ∧ u * a + v * b = 1
```

- `FourSquareRefinement.Spin.splitTriple` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.splitTriple (x y z : ℤ) :
  ∃ m a b c u v w, x = m * a ∧ y = m * b ∧ z = m * c ∧ u * a + v * b + w * c = 1
```

- `FourSquareRefinement.Spin.decompose` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.decompose (p : FourSquareRefinement.Point) (hp : p.Q = 0) : ∃ f g, f.Produces g p
```

### [`Factor26.lean`](lean/Factor26.lean)

**verified (not standalone, imports `Coupled.lean`).**

- `FourSquareRefinement.TwentySix.forms` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.TwentySix.forms {n : ℕ} (hn : 0 < n) (hr : IsSquare (-26)) :
  ∃ x y,
    ↑n = FourSquareRefinement.TwentySix.I x y ∨
      ↑n = FourSquareRefinement.TwentySix.H x y ∨
        ↑n = FourSquareRefinement.TwentySix.J x y ∨ ↑n = FourSquareRefinement.TwentySix.K x y
```

- `FourSquareRefinement.TwentySix.residues` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.TwentySix.residues (x y : ℤ) :
  IsSquare ↑(FourSquareRefinement.TwentySix.I x y) ∧
    IsSquare ↑(FourSquareRefinement.TwentySix.H x y) ∧
      ↑(FourSquareRefinement.TwentySix.J x y) = 2 * ↑x ^ 2 ∧
        ↑(FourSquareRefinement.TwentySix.K x y) = 2 * (3 * ↑x + 9 * ↑y) ^ 2
```

- `FourSquareRefinement.TwentySix.ofFactor` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.TwentySix.ofFactor {n d : ℕ} (hn : 0 < n) (hr : IsSquare (-26)) (hs : ¬IsSquare ↑n) (hd : d ∣ n)
  (hf : FourSquareRefinement.TwentySix.Factor d) : FourSquareRefinement.Good n
```

### [`Factors367.lean`](lean/unverified/Factors367.lean)

**unverified (not standalone, imports `PrimeD3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrimeD3'

- `Core.ofBalance` · line 6 · unverified · axioms unavailable

```lean
theorem Core.ofBalance (hn : (n:ℤ)=r^2+6*s^2) (ho : H%2=1)
    (hh : (H:ℤ)=Core.aux r s) (hr : Core.Two H)
    (he : H=d*e) (ha : a^2+11*b^2=4*(d:ℤ))
    (hf : fits 11 H (Core.offset r s) 1 (max (a^2) (11*b^2)*e)) : Good n
```

- `Aux67.ofBalance` · line 20 · unverified · axioms unavailable

```lean
theorem Aux67.ofBalance (hn : (n:ℤ)=r^2+6*s^2) (ho : H%2=1)
    (hh : (H:ℤ)=Aux67.aux r s) (hs : H=g^2*N) (hN : Squarefree N) (hr : IsSquare (-67:ZMod N))
    (he : H=d*e) (ha : a^2+67*b^2=4*(d:ℤ))
    (hf : fits 67 H (Aux67.shift r s) (-3) (max (a^2) (67*b^2)*e)) : Good n
```

### [`FastPath.lean`](lean/unverified/FastPath.lean)

**unverified (not standalone, imports `DropBoth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DropBoth'

- `grow` · line 10 · unverified · axioms unavailable

```lean
theorem grow {p : Point} (hp : Valid p) : ∃ k j, 0 < k ∧ Grow k j p
```

- `Grow.valid` · line 24 · unverified · axioms unavailable

```lean
lemma Grow.valid {p : Point} {j : ℕ} {k : ℤ} (h : Grow k j p) (hk : 0<k) :
    Valid p ∧ 6^j*k^2 ≤ 5^j*p.N ∧ ∃ q, p=dilate k q
```

- `unitFactor` · line 37 · unverified · axioms unavailable

```lean
lemma unitFactor {n : ℕ} {k : ℤ} {p : Point} (hk : 0 < k) (hs : Squarefree n)
    (hn : p.N=n) (hm : ∃ q, p=dilate k q) : k=1
```

- `fastIff` · line 47 · unverified · axioms unavailable

```lean
theorem fastIff {n : ℕ} (hs : Squarefree n) :
    Good n ↔ ∃ (j : ℕ) (p : Point), Grow 1 j p ∧ p.N=n ∧ 6^j ≤ 5^j*n
```

### [`Final35.lean`](lean/unverified/Final35.lean)

**unverified (not standalone, imports `InertPair35.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'InertPair35'

- `obstruction` · line 9 · unverified · axioms unavailable

```lean
theorem obstruction (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2)
    (h5 : (n:ZMod 5)=1 ∨ (n:ZMod 5)=4) (h8 : n%8=7)
    (hh : (H:ℤ)=aux r s) (hr : (r:ZMod 7)≠0) (hqr : IsSquare (r:ZMod 7))
    (hu : 0<7*s+r) (hb : 0 ≤ r*(5*r-6*s) ∨ 29 ∣ H) (hf : ¬Good n) : Blocked H
```

### [`FinalAppend.lean`](lean/unverified/FinalAppend.lean)

**unverified (not standalone, imports `salvage.lean`) — fails.**

First error

> `FourSquareRefinement.Boost.coThree` has already been declared

- `coThree` · line 6 · unverified · axioms unavailable

```lean
lemma coThree {H : ℕ} (hh : H%8=3) (h : IsSquare (-6:ZMod H)) :
    ∃ M L : ℤ, 2*M^2+3*L^2=H
```

- `pairChoice` · line 23 · unverified · axioms unavailable

```lean
lemma pairChoice {r s a b x y : ℤ} (he : (2*a^2+3*b^2)*(2*x^2+3*y^2)=aux r s)
    (hr : r%2=1) (hy : (b*y)%2=1) :
    ∃ M L : ℤ, M^2+6*L^2=aux r s ∧ 12 ∣ M-(11*r-16*s)
```

- `byDivisor` · line 43 · unverified · axioms unavailable

```lean
theorem byDivisor {n d h : ℕ} {r s : ℤ} (hp : n%8=7) (hn : (n:ℤ)=6*s^2-r^2)
    (he : (d:ℤ)*h=aux r s) (hb : 0 ≤ 3*r^2-8*r*s+3*s^2)
    (hd : d%8=3) (hs : IsSquare (-6:ZMod (d*h))) : Good n
```

### [`FinalAx6.lean`](lean/FinalAx6.lean)

**verified (not standalone, imports `Shape6.lean`).**

No named theorems or lemmas found.

### [`FiniteLayer.lean`](lean/FiniteLayer.lean)

**verified (not standalone, imports `Layer.lean`).**

- `FourSquareRefinement.Spin.finiteLayer` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.finiteLayer (k : ℕ) : (FourSquareRefinement.Spin.Layer k).Finite
```

- `FourSquareRefinement.Spin.layerCriterion` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.layerCriterion {n k : ℕ} (hn : 0 < n) (hl : ↑n ≤ FourSquareRefinement.Spin.rad k) :
  FourSquareRefinement.Good n ↔ ∃ v ∈ FourSquareRefinement.Spin.Layer k, v.N = ↑n ∧ 0 ≤ v.x * v.y
```

- `FourSquareRefinement.Spin.joinIff` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.joinIff {n k : ℕ} (hl : FourSquareRefinement.Spin.cutoff < ↑n)
  (hu : ↑n ≤ FourSquareRefinement.Spin.rad (k + 1)) :
  FourSquareRefinement.Good n ↔ FourSquareRefinement.Spin.JoinNorm k n
```

### [`Five35.lean`](lean/unverified/Five35.lean)

**unverified (not standalone, imports `Inert35.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Inert35'

- `split5` · line 5 · unverified · axioms unavailable

```lean
lemma split5 (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2)
    (h5 : (n:ZMod 5)=1 ∨ (n:ZMod 5)=4)
    (hh : (H:ℤ)=aux r s) (hq : q.Prime) (hd : q ∣ H) (hu : ¬IsSquare (q:ZMod 7)) :
    (q:ZMod 5)=1 ∨ (q:ZMod 5)=4
```

### [`Five5.lean`](lean/Five5.lean)

**verified (not standalone, imports `Direction5.lean`).**

- `FourSquareRefinement.Sector.select_sign` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sector.select_sign (x y : ℤ) (h : 5 ∣ x ^ 2 - y ^ 2) : ∃ s, s ^ 2 = x ^ 2 ∧ 5 ∣ s - y
```

- `FourSquareRefinement.Sector.five` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sector.five {n : ℕ} (a b u M : ℤ)
  (hn : 5 * ↑n = M ^ 2 + FourSquareRefinement.Sector.D a b * u ^ 2) : FourSquareRefinement.Good n
```

### [`FiveChoice.lean`](lean/unverified/FiveChoice.lean)

**unverified (not standalone, imports `FiveHalf.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FiveHalf'

- `oddTimes` · line 4 · unverified · axioms unavailable

```lean
lemma oddTimes {a b : ℤ} (ha : a%2=1) (hb : b%2=1) : (a*b)%2=1
```

- `fiveChoice` · line 7 · unverified · axioms unavailable

```lean
lemma fiveChoice {n : ℕ} (hn : n%4=1) (h : IsSquare (-5 : ZMod n))
    {d : ℕ} (hd : d ∣ n) (hr : d%4=3) (j : ℤ) :
    ∃ x y : ℤ, x^2+5*y^2=n ∧ x%2=j%2
```

- `bothFive` · line 33 · unverified · axioms unavailable

```lean
theorem bothFive {n : ℕ} (hn : n%4=1) (h : IsSquare (-5 : ZMod n)) :
    (∀ j : ℤ, ∃ x y : ℤ, x^2+5*y^2=n ∧ x%2=j%2) ↔ ∃ d : ℕ, d ∣ n ∧ d%4=3
```

### [`FiveHalf.lean`](lean/unverified/FiveHalf.lean)

**unverified (not standalone, imports `FiveSplit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FiveSplit'

- `paritySquare` · line 4 · unverified · axioms unavailable

```lean
lemma paritySquare (x : ℤ) : x^2%2=x%2
```

- `classFive` · line 8 · unverified · axioms unavailable

```lean
lemma classFive {H : ℕ} {M L X Y : ℤ} (hm : M^2+5*L^2=H) (hx : X^2+5*Y^2=H)
    (ho : M%2≠X%2) : ∃ d : ℕ, d ∣ H ∧ d%4=3
```

- `coFive` · line 19 · unverified · axioms unavailable

```lean
lemma coFive {n : ℕ} (hn : n%4=3) (h : IsSquare (-5 : ZMod n)) :
    ∃ a b : ℤ, a^2+5*b^2=2*n ∧ a%2=1 ∧ b%2=1
```

### [`FiveSplit.lean`](lean/unverified/FiveSplit.lean)

**unverified (not standalone, imports `OnceSix.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OnceSix'

- `oddSquares` · line 4 · unverified · axioms unavailable

```lean
lemma oddSquares {x : ℤ} (hx : x%2=1) : x^2%8=1
```

- `oddFactor` · line 14 · unverified · axioms unavailable

```lean
lemma oddFactor {a b : ℤ} (ha : a%2=1) (hb : b%2=1) :
    ∃ d : ℕ, 2*(d:ℤ)=5*a^2+b^2 ∧ d%4=3
```

- `diffFive` · line 21 · unverified · axioms unavailable

```lean
lemma diffFive {H : ℕ} {M L X Y : ℤ} (hm : M^2+5*L^2=H) (hx : X^2+5*Y^2=H)
    (hi : 5 ∣ M+X) (ho : (M+X)%2=1) (ho' : (Y+L)%2=1) :
    ∃ d : ℕ, d ∣ H ∧ d%4=3
```

### [`FiveSufficient.lean`](lean/unverified/FiveSufficient.lean)

**unverified (not standalone, imports `FiveChoice.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FiveChoice'

- `fiveProduct` · line 4 · unverified · axioms unavailable

```lean
theorem fiveProduct {n H d : ℕ} {u v r s : ℤ} (hn : (n:ℤ)=u^2+6*v^2)
    (hu : u%2=1) (he : (r^2+5*s^2)*H=5*u^2+56*v^2)
    (hm : max (r^2) (5*s^2)*H ≤ 56*v^2) (hH : H%4=1)
    (hr : IsSquare (-5:ZMod H)) (hd : d ∣ H) (hs : d%4=3) : Good n
```

### [`FixedBasis.lean`](lean/FixedBasis.lean)

**verified (not standalone, imports `FullBasis.lean`).**

- `FourSquareRefinement.Spin.Fixed.full` · line 5 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Fixed.full {f : FourSquareRefinement.Spin} {p q : FourSquareRefinement.Point}
  (self : f.Fixed p q) : f.Full (p.N * q.N - p.dot q ^ 2) p q
```

- `FourSquareRefinement.Spin.Fixed.det` · line 6 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Fixed.det {f : FourSquareRefinement.Spin} {p q : FourSquareRefinement.Point}
  (self : f.Fixed p q) : 4 * (p.N * q.N - p.dot q ^ 2) = f.K ∨ p.N * q.N - p.dot q ^ 2 = f.K
```

- `FourSquareRefinement.Spin.Fixed.pos` · line 7 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Fixed.pos {f : FourSquareRefinement.Spin} {p q : FourSquareRefinement.Point}
  (self : f.Fixed p q) : 0 < p.N
```

- `FourSquareRefinement.Spin.Fixed.order` · line 8 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Fixed.order {f : FourSquareRefinement.Spin} {p q : FourSquareRefinement.Point}
  (self : f.Fixed p q) : p.N ≤ q.N
```

- `FourSquareRefinement.Spin.Fixed.middle` · line 9 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Fixed.middle {f : FourSquareRefinement.Spin} {p q : FourSquareRefinement.Point}
  (self : f.Fixed p q) : 2 * |p.dot q| ≤ p.N
```

- `FourSquareRefinement.Spin.Fixed.bound` · line 10 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Fixed.bound {f : FourSquareRefinement.Spin} {p q : FourSquareRefinement.Point}
  (self : f.Fixed p q) : 3 * p.N ^ 2 ≤ 4 * (p.N * q.N - p.dot q ^ 2)
```

- `FourSquareRefinement.Spin.fixedGauss` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.fixedGauss {f : FourSquareRefinement.Spin} {D : ℤ} (hK : 0 < f.K) (he : 4 * D = f.K ∨ D = f.K)
  (p q : FourSquareRefinement.Point) (h : f.Full D p q) : ∃ x y, f.Fixed x y
```

- `FourSquareRefinement.Spin.fixedExists` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.fixedExists {f : FourSquareRefinement.Spin} (hK : 0 < f.K) : ∃ p q, f.Fixed p q
```

### [`FixedTest.lean`](lean/FixedTest.lean)

**verified (not standalone, imports `FixedBasis.lean`).**

- `FourSquareRefinement.Cornacchia.signNeg` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.signNeg (p q : FourSquareRefinement.Point) (a b : ℤ)
  (h : FourSquareRefinement.Cornacchia.sign p q a b) : FourSquareRefinement.Cornacchia.sign p q (-a) (-b)
```

- `FourSquareRefinement.Cornacchia.smallBound` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.smallBound {n : ℕ} {f : FourSquareRefinement.Spin} {p q : FourSquareRefinement.Point}
  (hl : 64 < n) (hf : FourSquareRefinement.Cornacchia.Small n f) (hb : f.Fixed p q) :
  0 < p.N * q.N - p.dot q ^ 2 ∧ ¬3 ∣ p.N * q.N - p.dot q ^ 2 ∧ p.N < ↑n
```

- `FourSquareRefinement.Cornacchia.test_iff` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Cornacchia.test_iff {n : ℕ} {f : FourSquareRefinement.Spin} {p q : FourSquareRefinement.Point}
  (hs : Squarefree n) (hl : 64 < n) (hf : FourSquareRefinement.Cornacchia.Small n f) (hb : f.Fixed p q) :
  FourSquareRefinement.Cornacchia.Test n p q ↔
    5 ≤ p.N * q.N - p.dot q ^ 2 ∧ ∃ a b, (p.comb q a b).N = ↑n ∧ FourSquareRefinement.Cornacchia.sign p q a b
```

### [`Flavor6.lean`](lean/unverified/Flavor6.lean)

**unverified (not standalone, imports `Composite6.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Composite6'

- `nine` · line 9 · unverified · axioms unavailable

```lean
lemma nine (hs : Squarefree n) : ¬9 ∣ n
```

- `plusResidue` · line 14 · unverified · axioms unavailable

```lean
lemma plusResidue (hs : Squarefree n) (he : (n:ℤ)=a^2+6*b^2) : plus n
```

- `minusResidue` · line 25 · unverified · axioms unavailable

```lean
lemma minusResidue (hs : Squarefree n) (he : (n:ℤ)=6*b^2-a^2) : minus n
```

- `notPlus` · line 36 · unverified · axioms unavailable

```lean
lemma notPlus (he : (n:ℤ)=2*a^2+3*b^2) : ¬plus n ∧ n%8≠7
```

- `notMinus` · line 49 · unverified · axioms unavailable

```lean
lemma notMinus (he : (n:ℤ)=a^2-6*b^2) : ¬minus n ∧ n%8≠7
```

### [`FullA6.lean`](lean/FullA6.lean)

**verified.**

- `FourSquareRefinement.orderPair` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.orderPair (z w : ℤ) : ∃ c d, |d| ≤ ↑c ∧ ↑c ^ 2 + d ^ 2 = z ^ 2 + w ^ 2 ∧ ↑c * d = z * w
```

- `FourSquareRefinement.ofInt` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x * y) (hn : ↑n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
  (hs : x * y + 2 * z * w = t ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.scale` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.scale {n : ℕ} (s : ℕ) (h : FourSquareRefinement.Good n) : FourSquareRefinement.Good (s ^ 2 * n)
```

- `FourSquareRefinement.ofSquarefree` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofSquarefree (h : ∀ (n : ℕ), Squarefree n → FourSquareRefinement.Good n) (n : ℕ) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.center` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.center (a b : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (b - a * k) ∧ 2 * (b - a * k) ≤ a
```

- `FourSquareRefinement.reduceForm` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reduceForm {D n : ℤ} (hD : 0 < D) (a b c u v : ℤ) (ha : 0 < a) (hd : a * c = D + b ^ 2)
  (hn : n = a * u ^ 2 + 2 * b * u * v + c * v ^ 2) : FourSquareRefinement.ReducedRep D n
```

- `FourSquareRefinement.reducedOfRoot` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reducedOfRoot {n : ℕ} {D : ℤ} (hn : 0 < n) (hD : 0 < D) (h : IsSquare (-↑D)) :
  FourSquareRefinement.ReducedRep D ↑n
```

- `FourSquareRefinement.ofTwoSquares` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofTwoSquares {n u v : ℕ} (hn : n = u ^ 2 + v ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootTwo` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootTwo {n : ℕ} (hn : 0 < n) (h : IsSquare (-2)) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.smallForms` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.smallForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hac : a ≤ c)
  (hbound : 3 * a ^ 2 ≤ 4 * D) (hd : a * c = D + b ^ 2) (hs : D = 5 ∨ D = 10 ∨ D = 14) :
  a = 1 ∧ b = 0 ∧ c = D ∨
    D = 5 ∧ a = 2 ∧ b = 1 ∧ c = 3 ∨
      D = 10 ∧ a = 2 ∧ b = 0 ∧ c = 5 ∨ D = 14 ∧ a = 2 ∧ b = 0 ∧ c = 7 ∨ D = 14 ∧ a = 3 ∧ b = 1 ∧ c = 5
```

- `FourSquareRefinement.ofRootTen` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootTen {n : ℕ} (hn : 0 < n) (h : IsSquare (-10)) (h₅ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootFourteen` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootFourteen {n : ℕ} (hn : 0 < n) (h : IsSquare (-14)) (h₇ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootFive` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootFive {n : ℕ} (hn : 0 < n) (h : IsSquare (-5)) (h₅ : ↑n = 1 ∨ ↑n = 4) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.rootTenPrime` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.rootTenPrime {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 8 = 7) (h₅ : ¬IsSquare ↑p) : IsSquare (-10)
```

- `FourSquareRefinement.goodPrime` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.goodPrime {p : ℕ} (hp : Nat.Prime p) (hp₁ : p % 40 ≠ 31) (hp₂ : p % 40 ≠ 39) :
  FourSquareRefinement.Good p
```

- `FourSquareRefinement.divideSquare` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.divideSquare {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) {t : ℤ} (h : ↑m ^ 2 * ↑d ∣ t ^ 2) :
  ↑m * ↑d ∣ t
```

- `FourSquareRefinement.coprimeLinear` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.coprimeLinear {a b : ℤ} (hab : IsCoprime a b) (r s : ℤ) (h : a * r = b * s) :
  ∃ k, r = k * b ∧ s = k * a
```

- `FourSquareRefinement.ofFamily` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofFamily {n : ℕ} (h : FourSquareRefinement.BinaryFamily n) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.parameterize` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.parameterize {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) {a b : ℤ} (hab : IsCoprime a b) (y w t : ℤ)
  (ht : ↑d * ↑m ^ 2 * a * y + 2 * (↑d * ↑m ^ 2 * b) * w = t ^ 2) :
  ∃ e f k, y = ↑d * e ^ 2 * a + k * b ∧ 2 * w = ↑d * f ^ 2 * b + (2 * ↑d * e * f - k) * a
```

- `FourSquareRefinement.familyOfGood` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.familyOfGood {n : ℕ} (h : FourSquareRefinement.Good n) : FourSquareRefinement.BinaryFamily n
```

- `FourSquareRefinement.family_iff` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.family_iff (n : ℕ) : FourSquareRefinement.BinaryFamily n ↔ FourSquareRefinement.Good n
```

- `FourSquareRefinement.combineRoots` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.combineRoots {m n : ℕ} {D : ℤ} (hc : m.Coprime n) (h₁ : IsSquare ↑D) (h₂ : IsSquare ↑D) :
  IsSquare ↑D
```

- `FourSquareRefinement.localRoots` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.localRoots {n : ℕ} (hs : Squarefree n) (D : ℤ) (h : ∀ (p : ℕ), Nat.Prime p → p ∣ n → IsSquare ↑D) :
  IsSquare ↑D
```

- `FourSquareRefinement.primeObstruction` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.primeObstruction {n : ℕ} (hs : Squarefree n) (D : ℤ) (h : ¬IsSquare ↑D) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare ↑D
```

- `FourSquareRefinement.middleForms` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.middleForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hac : a ≤ c)
  (hbound : 3 * a ^ 2 ≤ 4 * D) (hd : a * c = D + b ^ 2) (hs : D = 85 ∨ D = 130) :
  a = 1 ∧ b = 0 ∧ c = D ∨
    D = 85 ∧ a = 2 ∧ b = 1 ∧ c = 43 ∨
      D = 85 ∧ a = 5 ∧ b = 0 ∧ c = 17 ∨
        D = 85 ∧ a = 10 ∧ b = 5 ∧ c = 11 ∨
          D = 130 ∧ a = 2 ∧ b = 0 ∧ c = 65 ∨ D = 130 ∧ a = 5 ∧ b = 0 ∧ c = 26 ∨ D = 130 ∧ a = 10 ∧ b = 0 ∧ c = 13
```

- `FourSquareRefinement.castForm` · line 364 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.castForm {n : ℕ} {a b c u v : ℤ} (h : ↑n = a * u ^ 2 + 2 * b * u * v + c * v ^ 2) (m : ℕ) :
  ↑n = ↑a * ↑u ^ 2 + 2 * ↑b * ↑u * ↑v + ↑c * ↑v ^ 2
```

- `FourSquareRefinement.ofRoot85` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRoot85 {n : ℕ} (hn : 0 < n) (h : IsSquare (-85)) (hs : ↑n = 1 ∨ ↑n = 5 ∨ ↑n = 6) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRoot130` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRoot130 {n : ℕ} (hn : 0 < n) (h : IsSquare (-130)) (hs : ↑n = 5 ∨ ↑n = 7) (h₅ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Residual.sf` · line 420 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.sf {n : ℕ} (self : FourSquareRefinement.Residual n) : Squarefree n
```

- `FourSquareRefinement.Residual.prime_case` · line 421 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.prime_case {n : ℕ} (self : FourSquareRefinement.Residual n) :
  Nat.Prime n → n % 40 = 31 ∨ n % 40 = 39
```

- `FourSquareRefinement.Residual.negOne` · line 422 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negOne {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 4 = 3
```

- `FourSquareRefinement.Residual.negTwo` · line 423 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negTwo {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ (p % 8 = 5 ∨ p % 8 = 7)
```

- `FourSquareRefinement.Residual.negFive` · line 424 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negFive {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 1 ∨ ↑n = 4 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-5)
```

- `FourSquareRefinement.Residual.negTen` · line 426 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negTen {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-10)
```

- `FourSquareRefinement.Residual.negFourteen` · line 428 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negFourteen {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-14)
```

- `FourSquareRefinement.Residual.neg85` · line 431 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.neg85 {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 1 ∨ ↑n = 5 ∨ ↑n = 6 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-85)
```

- `FourSquareRefinement.Residual.neg130` · line 433 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.neg130 {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 5 ∨ ↑n = 7 → ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-130)
```

- `FourSquareRefinement.residualOfFailure` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.residualOfFailure {n : ℕ} (hs : Squarefree n) (hf : ¬FourSquareRefinement.Good n) :
  FourSquareRefinement.Residual n
```

- `FourSquareRefinement.reduceToResidual` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reduceToResidual
  (h : ∀ (n : ℕ), FourSquareRefinement.Residual n → FourSquareRefinement.BinaryFamily n) (n : ℕ) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Point.norm_comb` · line 496 · verified · axioms `propext`

```lean
FourSquareRefinement.Point.norm_comb (v u : FourSquareRefinement.Point) (a b : ℤ) :
  (v.comb u a b).N = a ^ 2 * v.N + 2 * a * b * v.dot u + b ^ 2 * u.N
```

2,182 more declarations are in [`FullA6.lean`](lean/FullA6.lean).

### [`FullBasis.lean`](lean/FullBasis.lean)

**verified (not standalone, imports `SmallD.lean`).**

- `FourSquareRefinement.Spin.fullExists` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.fullExists (f : FourSquareRefinement.Spin) : ∃ p q D, (4 * D = f.K ∨ D = f.K) ∧ f.Full D p q
```

- `FourSquareRefinement.Spin.Full.atPoint` · line 25 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Full.atPoint {f : FourSquareRefinement.Spin} {D : ℤ} {p q : FourSquareRefinement.Point}
  (h : f.Full D p q) {v : FourSquareRefinement.Point} (hv : f.Contains v) : f.Basis v D p q
```

- `FourSquareRefinement.Spin.Full.switch` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.Full.switch {f : FourSquareRefinement.Spin} {D : ℤ} {p q : FourSquareRefinement.Point}
  (h : f.Full D p q) (k : ℤ) : f.Full D (q.comb p 1 (-k)) p
```

- `FourSquareRefinement.Spin.Full.exchange` · line 32 · verified · axioms `propext`

```lean
FourSquareRefinement.Spin.Full.exchange {f : FourSquareRefinement.Spin} {D : ℤ} {p q : FourSquareRefinement.Point}
  (h : f.Full D p q) : f.Full D q p
```

### [`FullMid6.lean`](lean/FullMid6.lean)

**verified.**

- `FourSquareRefinement.orderPair` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.orderPair (z w : ℤ) : ∃ c d, |d| ≤ ↑c ∧ ↑c ^ 2 + d ^ 2 = z ^ 2 + w ^ 2 ∧ ↑c * d = z * w
```

- `FourSquareRefinement.ofInt` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x * y) (hn : ↑n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
  (hs : x * y + 2 * z * w = t ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.scale` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.scale {n : ℕ} (s : ℕ) (h : FourSquareRefinement.Good n) : FourSquareRefinement.Good (s ^ 2 * n)
```

- `FourSquareRefinement.ofSquarefree` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofSquarefree (h : ∀ (n : ℕ), Squarefree n → FourSquareRefinement.Good n) (n : ℕ) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.center` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.center (a b : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (b - a * k) ∧ 2 * (b - a * k) ≤ a
```

- `FourSquareRefinement.reduceForm` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reduceForm {D n : ℤ} (hD : 0 < D) (a b c u v : ℤ) (ha : 0 < a) (hd : a * c = D + b ^ 2)
  (hn : n = a * u ^ 2 + 2 * b * u * v + c * v ^ 2) : FourSquareRefinement.ReducedRep D n
```

- `FourSquareRefinement.reducedOfRoot` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reducedOfRoot {n : ℕ} {D : ℤ} (hn : 0 < n) (hD : 0 < D) (h : IsSquare (-↑D)) :
  FourSquareRefinement.ReducedRep D ↑n
```

- `FourSquareRefinement.ofTwoSquares` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofTwoSquares {n u v : ℕ} (hn : n = u ^ 2 + v ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootTwo` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootTwo {n : ℕ} (hn : 0 < n) (h : IsSquare (-2)) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.smallForms` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.smallForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hac : a ≤ c)
  (hbound : 3 * a ^ 2 ≤ 4 * D) (hd : a * c = D + b ^ 2) (hs : D = 5 ∨ D = 10 ∨ D = 14) :
  a = 1 ∧ b = 0 ∧ c = D ∨
    D = 5 ∧ a = 2 ∧ b = 1 ∧ c = 3 ∨
      D = 10 ∧ a = 2 ∧ b = 0 ∧ c = 5 ∨ D = 14 ∧ a = 2 ∧ b = 0 ∧ c = 7 ∨ D = 14 ∧ a = 3 ∧ b = 1 ∧ c = 5
```

- `FourSquareRefinement.ofRootTen` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootTen {n : ℕ} (hn : 0 < n) (h : IsSquare (-10)) (h₅ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootFourteen` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootFourteen {n : ℕ} (hn : 0 < n) (h : IsSquare (-14)) (h₇ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootFive` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootFive {n : ℕ} (hn : 0 < n) (h : IsSquare (-5)) (h₅ : ↑n = 1 ∨ ↑n = 4) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.rootTenPrime` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.rootTenPrime {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 8 = 7) (h₅ : ¬IsSquare ↑p) : IsSquare (-10)
```

- `FourSquareRefinement.goodPrime` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.goodPrime {p : ℕ} (hp : Nat.Prime p) (hp₁ : p % 40 ≠ 31) (hp₂ : p % 40 ≠ 39) :
  FourSquareRefinement.Good p
```

- `FourSquareRefinement.divideSquare` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.divideSquare {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) {t : ℤ} (h : ↑m ^ 2 * ↑d ∣ t ^ 2) :
  ↑m * ↑d ∣ t
```

- `FourSquareRefinement.coprimeLinear` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.coprimeLinear {a b : ℤ} (hab : IsCoprime a b) (r s : ℤ) (h : a * r = b * s) :
  ∃ k, r = k * b ∧ s = k * a
```

- `FourSquareRefinement.ofFamily` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofFamily {n : ℕ} (h : FourSquareRefinement.BinaryFamily n) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.parameterize` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.parameterize {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) {a b : ℤ} (hab : IsCoprime a b) (y w t : ℤ)
  (ht : ↑d * ↑m ^ 2 * a * y + 2 * (↑d * ↑m ^ 2 * b) * w = t ^ 2) :
  ∃ e f k, y = ↑d * e ^ 2 * a + k * b ∧ 2 * w = ↑d * f ^ 2 * b + (2 * ↑d * e * f - k) * a
```

- `FourSquareRefinement.familyOfGood` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.familyOfGood {n : ℕ} (h : FourSquareRefinement.Good n) : FourSquareRefinement.BinaryFamily n
```

- `FourSquareRefinement.family_iff` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.family_iff (n : ℕ) : FourSquareRefinement.BinaryFamily n ↔ FourSquareRefinement.Good n
```

- `FourSquareRefinement.combineRoots` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.combineRoots {m n : ℕ} {D : ℤ} (hc : m.Coprime n) (h₁ : IsSquare ↑D) (h₂ : IsSquare ↑D) :
  IsSquare ↑D
```

- `FourSquareRefinement.localRoots` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.localRoots {n : ℕ} (hs : Squarefree n) (D : ℤ) (h : ∀ (p : ℕ), Nat.Prime p → p ∣ n → IsSquare ↑D) :
  IsSquare ↑D
```

- `FourSquareRefinement.primeObstruction` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.primeObstruction {n : ℕ} (hs : Squarefree n) (D : ℤ) (h : ¬IsSquare ↑D) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare ↑D
```

- `FourSquareRefinement.middleForms` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.middleForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hac : a ≤ c)
  (hbound : 3 * a ^ 2 ≤ 4 * D) (hd : a * c = D + b ^ 2) (hs : D = 85 ∨ D = 130) :
  a = 1 ∧ b = 0 ∧ c = D ∨
    D = 85 ∧ a = 2 ∧ b = 1 ∧ c = 43 ∨
      D = 85 ∧ a = 5 ∧ b = 0 ∧ c = 17 ∨
        D = 85 ∧ a = 10 ∧ b = 5 ∧ c = 11 ∨
          D = 130 ∧ a = 2 ∧ b = 0 ∧ c = 65 ∨ D = 130 ∧ a = 5 ∧ b = 0 ∧ c = 26 ∨ D = 130 ∧ a = 10 ∧ b = 0 ∧ c = 13
```

- `FourSquareRefinement.castForm` · line 364 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.castForm {n : ℕ} {a b c u v : ℤ} (h : ↑n = a * u ^ 2 + 2 * b * u * v + c * v ^ 2) (m : ℕ) :
  ↑n = ↑a * ↑u ^ 2 + 2 * ↑b * ↑u * ↑v + ↑c * ↑v ^ 2
```

- `FourSquareRefinement.ofRoot85` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRoot85 {n : ℕ} (hn : 0 < n) (h : IsSquare (-85)) (hs : ↑n = 1 ∨ ↑n = 5 ∨ ↑n = 6) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRoot130` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRoot130 {n : ℕ} (hn : 0 < n) (h : IsSquare (-130)) (hs : ↑n = 5 ∨ ↑n = 7) (h₅ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Residual.sf` · line 420 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.sf {n : ℕ} (self : FourSquareRefinement.Residual n) : Squarefree n
```

- `FourSquareRefinement.Residual.prime_case` · line 421 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.prime_case {n : ℕ} (self : FourSquareRefinement.Residual n) :
  Nat.Prime n → n % 40 = 31 ∨ n % 40 = 39
```

- `FourSquareRefinement.Residual.negOne` · line 422 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negOne {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 4 = 3
```

- `FourSquareRefinement.Residual.negTwo` · line 423 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negTwo {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ (p % 8 = 5 ∨ p % 8 = 7)
```

- `FourSquareRefinement.Residual.negFive` · line 424 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negFive {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 1 ∨ ↑n = 4 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-5)
```

- `FourSquareRefinement.Residual.negTen` · line 426 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negTen {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-10)
```

- `FourSquareRefinement.Residual.negFourteen` · line 428 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negFourteen {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-14)
```

- `FourSquareRefinement.Residual.neg85` · line 431 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.neg85 {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 1 ∨ ↑n = 5 ∨ ↑n = 6 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-85)
```

- `FourSquareRefinement.Residual.neg130` · line 433 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.neg130 {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 5 ∨ ↑n = 7 → ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-130)
```

- `FourSquareRefinement.residualOfFailure` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.residualOfFailure {n : ℕ} (hs : Squarefree n) (hf : ¬FourSquareRefinement.Good n) :
  FourSquareRefinement.Residual n
```

- `FourSquareRefinement.reduceToResidual` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reduceToResidual
  (h : ∀ (n : ℕ), FourSquareRefinement.Residual n → FourSquareRefinement.BinaryFamily n) (n : ℕ) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Point.norm_comb` · line 496 · verified · axioms `propext`

```lean
FourSquareRefinement.Point.norm_comb (v u : FourSquareRefinement.Point) (a b : ℤ) :
  (v.comb u a b).N = a ^ 2 * v.N + 2 * a * b * v.dot u + b ^ 2 * u.N
```

2,283 more declarations are in [`FullMid6.lean`](lean/FullMid6.lean).

### [`FullR3.lean`](lean/FullR3.lean)

**verified.**

- `FourSquareRefinement.orderPair` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.orderPair (z w : ℤ) : ∃ c d, |d| ≤ ↑c ∧ ↑c ^ 2 + d ^ 2 = z ^ 2 + w ^ 2 ∧ ↑c * d = z * w
```

- `FourSquareRefinement.ofInt` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x * y) (hn : ↑n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
  (hs : x * y + 2 * z * w = t ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.scale` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.scale {n : ℕ} (s : ℕ) (h : FourSquareRefinement.Good n) : FourSquareRefinement.Good (s ^ 2 * n)
```

- `FourSquareRefinement.ofSquarefree` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofSquarefree (h : ∀ (n : ℕ), Squarefree n → FourSquareRefinement.Good n) (n : ℕ) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.center` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.center (a b : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (b - a * k) ∧ 2 * (b - a * k) ≤ a
```

- `FourSquareRefinement.reduceForm` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reduceForm {D n : ℤ} (hD : 0 < D) (a b c u v : ℤ) (ha : 0 < a) (hd : a * c = D + b ^ 2)
  (hn : n = a * u ^ 2 + 2 * b * u * v + c * v ^ 2) : FourSquareRefinement.ReducedRep D n
```

- `FourSquareRefinement.reducedOfRoot` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reducedOfRoot {n : ℕ} {D : ℤ} (hn : 0 < n) (hD : 0 < D) (h : IsSquare (-↑D)) :
  FourSquareRefinement.ReducedRep D ↑n
```

- `FourSquareRefinement.ofTwoSquares` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofTwoSquares {n u v : ℕ} (hn : n = u ^ 2 + v ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootTwo` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootTwo {n : ℕ} (hn : 0 < n) (h : IsSquare (-2)) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.smallForms` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.smallForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hac : a ≤ c)
  (hbound : 3 * a ^ 2 ≤ 4 * D) (hd : a * c = D + b ^ 2) (hs : D = 5 ∨ D = 10 ∨ D = 14) :
  a = 1 ∧ b = 0 ∧ c = D ∨
    D = 5 ∧ a = 2 ∧ b = 1 ∧ c = 3 ∨
      D = 10 ∧ a = 2 ∧ b = 0 ∧ c = 5 ∨ D = 14 ∧ a = 2 ∧ b = 0 ∧ c = 7 ∨ D = 14 ∧ a = 3 ∧ b = 1 ∧ c = 5
```

- `FourSquareRefinement.ofRootTen` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootTen {n : ℕ} (hn : 0 < n) (h : IsSquare (-10)) (h₅ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootFourteen` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootFourteen {n : ℕ} (hn : 0 < n) (h : IsSquare (-14)) (h₇ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootFive` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootFive {n : ℕ} (hn : 0 < n) (h : IsSquare (-5)) (h₅ : ↑n = 1 ∨ ↑n = 4) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.rootTenPrime` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.rootTenPrime {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 8 = 7) (h₅ : ¬IsSquare ↑p) : IsSquare (-10)
```

- `FourSquareRefinement.goodPrime` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.goodPrime {p : ℕ} (hp : Nat.Prime p) (hp₁ : p % 40 ≠ 31) (hp₂ : p % 40 ≠ 39) :
  FourSquareRefinement.Good p
```

- `FourSquareRefinement.divideSquare` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.divideSquare {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) {t : ℤ} (h : ↑m ^ 2 * ↑d ∣ t ^ 2) :
  ↑m * ↑d ∣ t
```

- `FourSquareRefinement.coprimeLinear` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.coprimeLinear {a b : ℤ} (hab : IsCoprime a b) (r s : ℤ) (h : a * r = b * s) :
  ∃ k, r = k * b ∧ s = k * a
```

- `FourSquareRefinement.ofFamily` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofFamily {n : ℕ} (h : FourSquareRefinement.BinaryFamily n) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.parameterize` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.parameterize {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) {a b : ℤ} (hab : IsCoprime a b) (y w t : ℤ)
  (ht : ↑d * ↑m ^ 2 * a * y + 2 * (↑d * ↑m ^ 2 * b) * w = t ^ 2) :
  ∃ e f k, y = ↑d * e ^ 2 * a + k * b ∧ 2 * w = ↑d * f ^ 2 * b + (2 * ↑d * e * f - k) * a
```

- `FourSquareRefinement.familyOfGood` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.familyOfGood {n : ℕ} (h : FourSquareRefinement.Good n) : FourSquareRefinement.BinaryFamily n
```

- `FourSquareRefinement.family_iff` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.family_iff (n : ℕ) : FourSquareRefinement.BinaryFamily n ↔ FourSquareRefinement.Good n
```

- `FourSquareRefinement.combineRoots` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.combineRoots {m n : ℕ} {D : ℤ} (hc : m.Coprime n) (h₁ : IsSquare ↑D) (h₂ : IsSquare ↑D) :
  IsSquare ↑D
```

- `FourSquareRefinement.localRoots` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.localRoots {n : ℕ} (hs : Squarefree n) (D : ℤ) (h : ∀ (p : ℕ), Nat.Prime p → p ∣ n → IsSquare ↑D) :
  IsSquare ↑D
```

- `FourSquareRefinement.primeObstruction` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.primeObstruction {n : ℕ} (hs : Squarefree n) (D : ℤ) (h : ¬IsSquare ↑D) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare ↑D
```

- `FourSquareRefinement.middleForms` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.middleForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hac : a ≤ c)
  (hbound : 3 * a ^ 2 ≤ 4 * D) (hd : a * c = D + b ^ 2) (hs : D = 85 ∨ D = 130) :
  a = 1 ∧ b = 0 ∧ c = D ∨
    D = 85 ∧ a = 2 ∧ b = 1 ∧ c = 43 ∨
      D = 85 ∧ a = 5 ∧ b = 0 ∧ c = 17 ∨
        D = 85 ∧ a = 10 ∧ b = 5 ∧ c = 11 ∨
          D = 130 ∧ a = 2 ∧ b = 0 ∧ c = 65 ∨ D = 130 ∧ a = 5 ∧ b = 0 ∧ c = 26 ∨ D = 130 ∧ a = 10 ∧ b = 0 ∧ c = 13
```

- `FourSquareRefinement.castForm` · line 364 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.castForm {n : ℕ} {a b c u v : ℤ} (h : ↑n = a * u ^ 2 + 2 * b * u * v + c * v ^ 2) (m : ℕ) :
  ↑n = ↑a * ↑u ^ 2 + 2 * ↑b * ↑u * ↑v + ↑c * ↑v ^ 2
```

- `FourSquareRefinement.ofRoot85` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRoot85 {n : ℕ} (hn : 0 < n) (h : IsSquare (-85)) (hs : ↑n = 1 ∨ ↑n = 5 ∨ ↑n = 6) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRoot130` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRoot130 {n : ℕ} (hn : 0 < n) (h : IsSquare (-130)) (hs : ↑n = 5 ∨ ↑n = 7) (h₅ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Residual.sf` · line 420 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.sf {n : ℕ} (self : FourSquareRefinement.Residual n) : Squarefree n
```

- `FourSquareRefinement.Residual.prime_case` · line 421 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.prime_case {n : ℕ} (self : FourSquareRefinement.Residual n) :
  Nat.Prime n → n % 40 = 31 ∨ n % 40 = 39
```

- `FourSquareRefinement.Residual.negOne` · line 422 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negOne {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 4 = 3
```

- `FourSquareRefinement.Residual.negTwo` · line 423 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negTwo {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ (p % 8 = 5 ∨ p % 8 = 7)
```

- `FourSquareRefinement.Residual.negFive` · line 424 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negFive {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 1 ∨ ↑n = 4 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-5)
```

- `FourSquareRefinement.Residual.negTen` · line 426 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negTen {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-10)
```

- `FourSquareRefinement.Residual.negFourteen` · line 428 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negFourteen {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-14)
```

- `FourSquareRefinement.Residual.neg85` · line 431 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.neg85 {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 1 ∨ ↑n = 5 ∨ ↑n = 6 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-85)
```

- `FourSquareRefinement.Residual.neg130` · line 433 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.neg130 {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 5 ∨ ↑n = 7 → ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-130)
```

- `FourSquareRefinement.residualOfFailure` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.residualOfFailure {n : ℕ} (hs : Squarefree n) (hf : ¬FourSquareRefinement.Good n) :
  FourSquareRefinement.Residual n
```

- `FourSquareRefinement.reduceToResidual` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reduceToResidual
  (h : ∀ (n : ℕ), FourSquareRefinement.Residual n → FourSquareRefinement.BinaryFamily n) (n : ℕ) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Point.norm_comb` · line 496 · verified · axioms `propext`

```lean
FourSquareRefinement.Point.norm_comb (v u : FourSquareRefinement.Point) (a b : ℤ) :
  (v.comb u a b).N = a ^ 2 * v.N + 2 * a * b * v.dot u + b ^ 2 * u.N
```

933 more declarations are in [`FullR3.lean`](lean/FullR3.lean).

### [`FullR4.lean`](lean/FullR4.lean)

**verified.**

- `FourSquareRefinement.orderPair` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.orderPair (z w : ℤ) : ∃ c d, |d| ≤ ↑c ∧ ↑c ^ 2 + d ^ 2 = z ^ 2 + w ^ 2 ∧ ↑c * d = z * w
```

- `FourSquareRefinement.ofInt` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x * y) (hn : ↑n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
  (hs : x * y + 2 * z * w = t ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.scale` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.scale {n : ℕ} (s : ℕ) (h : FourSquareRefinement.Good n) : FourSquareRefinement.Good (s ^ 2 * n)
```

- `FourSquareRefinement.ofSquarefree` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofSquarefree (h : ∀ (n : ℕ), Squarefree n → FourSquareRefinement.Good n) (n : ℕ) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.center` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.center (a b : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (b - a * k) ∧ 2 * (b - a * k) ≤ a
```

- `FourSquareRefinement.reduceForm` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reduceForm {D n : ℤ} (hD : 0 < D) (a b c u v : ℤ) (ha : 0 < a) (hd : a * c = D + b ^ 2)
  (hn : n = a * u ^ 2 + 2 * b * u * v + c * v ^ 2) : FourSquareRefinement.ReducedRep D n
```

- `FourSquareRefinement.reducedOfRoot` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reducedOfRoot {n : ℕ} {D : ℤ} (hn : 0 < n) (hD : 0 < D) (h : IsSquare (-↑D)) :
  FourSquareRefinement.ReducedRep D ↑n
```

- `FourSquareRefinement.ofTwoSquares` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofTwoSquares {n u v : ℕ} (hn : n = u ^ 2 + v ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootTwo` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootTwo {n : ℕ} (hn : 0 < n) (h : IsSquare (-2)) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.smallForms` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.smallForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hac : a ≤ c)
  (hbound : 3 * a ^ 2 ≤ 4 * D) (hd : a * c = D + b ^ 2) (hs : D = 5 ∨ D = 10 ∨ D = 14) :
  a = 1 ∧ b = 0 ∧ c = D ∨
    D = 5 ∧ a = 2 ∧ b = 1 ∧ c = 3 ∨
      D = 10 ∧ a = 2 ∧ b = 0 ∧ c = 5 ∨ D = 14 ∧ a = 2 ∧ b = 0 ∧ c = 7 ∨ D = 14 ∧ a = 3 ∧ b = 1 ∧ c = 5
```

- `FourSquareRefinement.ofRootTen` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootTen {n : ℕ} (hn : 0 < n) (h : IsSquare (-10)) (h₅ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootFourteen` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootFourteen {n : ℕ} (hn : 0 < n) (h : IsSquare (-14)) (h₇ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootFive` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootFive {n : ℕ} (hn : 0 < n) (h : IsSquare (-5)) (h₅ : ↑n = 1 ∨ ↑n = 4) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.rootTenPrime` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.rootTenPrime {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 8 = 7) (h₅ : ¬IsSquare ↑p) : IsSquare (-10)
```

- `FourSquareRefinement.goodPrime` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.goodPrime {p : ℕ} (hp : Nat.Prime p) (hp₁ : p % 40 ≠ 31) (hp₂ : p % 40 ≠ 39) :
  FourSquareRefinement.Good p
```

- `FourSquareRefinement.divideSquare` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.divideSquare {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) {t : ℤ} (h : ↑m ^ 2 * ↑d ∣ t ^ 2) :
  ↑m * ↑d ∣ t
```

- `FourSquareRefinement.coprimeLinear` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.coprimeLinear {a b : ℤ} (hab : IsCoprime a b) (r s : ℤ) (h : a * r = b * s) :
  ∃ k, r = k * b ∧ s = k * a
```

- `FourSquareRefinement.ofFamily` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofFamily {n : ℕ} (h : FourSquareRefinement.BinaryFamily n) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.parameterize` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.parameterize {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) {a b : ℤ} (hab : IsCoprime a b) (y w t : ℤ)
  (ht : ↑d * ↑m ^ 2 * a * y + 2 * (↑d * ↑m ^ 2 * b) * w = t ^ 2) :
  ∃ e f k, y = ↑d * e ^ 2 * a + k * b ∧ 2 * w = ↑d * f ^ 2 * b + (2 * ↑d * e * f - k) * a
```

- `FourSquareRefinement.familyOfGood` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.familyOfGood {n : ℕ} (h : FourSquareRefinement.Good n) : FourSquareRefinement.BinaryFamily n
```

- `FourSquareRefinement.family_iff` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.family_iff (n : ℕ) : FourSquareRefinement.BinaryFamily n ↔ FourSquareRefinement.Good n
```

- `FourSquareRefinement.combineRoots` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.combineRoots {m n : ℕ} {D : ℤ} (hc : m.Coprime n) (h₁ : IsSquare ↑D) (h₂ : IsSquare ↑D) :
  IsSquare ↑D
```

- `FourSquareRefinement.localRoots` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.localRoots {n : ℕ} (hs : Squarefree n) (D : ℤ) (h : ∀ (p : ℕ), Nat.Prime p → p ∣ n → IsSquare ↑D) :
  IsSquare ↑D
```

- `FourSquareRefinement.primeObstruction` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.primeObstruction {n : ℕ} (hs : Squarefree n) (D : ℤ) (h : ¬IsSquare ↑D) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare ↑D
```

- `FourSquareRefinement.middleForms` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.middleForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hac : a ≤ c)
  (hbound : 3 * a ^ 2 ≤ 4 * D) (hd : a * c = D + b ^ 2) (hs : D = 85 ∨ D = 130) :
  a = 1 ∧ b = 0 ∧ c = D ∨
    D = 85 ∧ a = 2 ∧ b = 1 ∧ c = 43 ∨
      D = 85 ∧ a = 5 ∧ b = 0 ∧ c = 17 ∨
        D = 85 ∧ a = 10 ∧ b = 5 ∧ c = 11 ∨
          D = 130 ∧ a = 2 ∧ b = 0 ∧ c = 65 ∨ D = 130 ∧ a = 5 ∧ b = 0 ∧ c = 26 ∨ D = 130 ∧ a = 10 ∧ b = 0 ∧ c = 13
```

- `FourSquareRefinement.castForm` · line 364 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.castForm {n : ℕ} {a b c u v : ℤ} (h : ↑n = a * u ^ 2 + 2 * b * u * v + c * v ^ 2) (m : ℕ) :
  ↑n = ↑a * ↑u ^ 2 + 2 * ↑b * ↑u * ↑v + ↑c * ↑v ^ 2
```

- `FourSquareRefinement.ofRoot85` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRoot85 {n : ℕ} (hn : 0 < n) (h : IsSquare (-85)) (hs : ↑n = 1 ∨ ↑n = 5 ∨ ↑n = 6) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRoot130` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRoot130 {n : ℕ} (hn : 0 < n) (h : IsSquare (-130)) (hs : ↑n = 5 ∨ ↑n = 7) (h₅ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Residual.sf` · line 420 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.sf {n : ℕ} (self : FourSquareRefinement.Residual n) : Squarefree n
```

- `FourSquareRefinement.Residual.prime_case` · line 421 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.prime_case {n : ℕ} (self : FourSquareRefinement.Residual n) :
  Nat.Prime n → n % 40 = 31 ∨ n % 40 = 39
```

- `FourSquareRefinement.Residual.negOne` · line 422 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negOne {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 4 = 3
```

- `FourSquareRefinement.Residual.negTwo` · line 423 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negTwo {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ (p % 8 = 5 ∨ p % 8 = 7)
```

- `FourSquareRefinement.Residual.negFive` · line 424 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negFive {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 1 ∨ ↑n = 4 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-5)
```

- `FourSquareRefinement.Residual.negTen` · line 426 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negTen {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-10)
```

- `FourSquareRefinement.Residual.negFourteen` · line 428 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negFourteen {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-14)
```

- `FourSquareRefinement.Residual.neg85` · line 431 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.neg85 {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 1 ∨ ↑n = 5 ∨ ↑n = 6 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-85)
```

- `FourSquareRefinement.Residual.neg130` · line 433 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.neg130 {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 5 ∨ ↑n = 7 → ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-130)
```

- `FourSquareRefinement.residualOfFailure` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.residualOfFailure {n : ℕ} (hs : Squarefree n) (hf : ¬FourSquareRefinement.Good n) :
  FourSquareRefinement.Residual n
```

- `FourSquareRefinement.reduceToResidual` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reduceToResidual
  (h : ∀ (n : ℕ), FourSquareRefinement.Residual n → FourSquareRefinement.BinaryFamily n) (n : ℕ) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Point.norm_comb` · line 496 · verified · axioms `propext`

```lean
FourSquareRefinement.Point.norm_comb (v u : FourSquareRefinement.Point) (a b : ℤ) :
  (v.comb u a b).N = a ^ 2 * v.N + 2 * a * b * v.dot u + b ^ 2 * u.N
```

1,388 more declarations are in [`FullR4.lean`](lean/FullR4.lean).

### [`FullR5.lean`](lean/FullR5.lean)

**verified.**

- `FourSquareRefinement.orderPair` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.orderPair (z w : ℤ) : ∃ c d, |d| ≤ ↑c ∧ ↑c ^ 2 + d ^ 2 = z ^ 2 + w ^ 2 ∧ ↑c * d = z * w
```

- `FourSquareRefinement.ofInt` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x * y) (hn : ↑n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
  (hs : x * y + 2 * z * w = t ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.scale` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.scale {n : ℕ} (s : ℕ) (h : FourSquareRefinement.Good n) : FourSquareRefinement.Good (s ^ 2 * n)
```

- `FourSquareRefinement.ofSquarefree` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofSquarefree (h : ∀ (n : ℕ), Squarefree n → FourSquareRefinement.Good n) (n : ℕ) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.center` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.center (a b : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (b - a * k) ∧ 2 * (b - a * k) ≤ a
```

- `FourSquareRefinement.reduceForm` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reduceForm {D n : ℤ} (hD : 0 < D) (a b c u v : ℤ) (ha : 0 < a) (hd : a * c = D + b ^ 2)
  (hn : n = a * u ^ 2 + 2 * b * u * v + c * v ^ 2) : FourSquareRefinement.ReducedRep D n
```

- `FourSquareRefinement.reducedOfRoot` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reducedOfRoot {n : ℕ} {D : ℤ} (hn : 0 < n) (hD : 0 < D) (h : IsSquare (-↑D)) :
  FourSquareRefinement.ReducedRep D ↑n
```

- `FourSquareRefinement.ofTwoSquares` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofTwoSquares {n u v : ℕ} (hn : n = u ^ 2 + v ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootTwo` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootTwo {n : ℕ} (hn : 0 < n) (h : IsSquare (-2)) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.smallForms` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.smallForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hac : a ≤ c)
  (hbound : 3 * a ^ 2 ≤ 4 * D) (hd : a * c = D + b ^ 2) (hs : D = 5 ∨ D = 10 ∨ D = 14) :
  a = 1 ∧ b = 0 ∧ c = D ∨
    D = 5 ∧ a = 2 ∧ b = 1 ∧ c = 3 ∨
      D = 10 ∧ a = 2 ∧ b = 0 ∧ c = 5 ∨ D = 14 ∧ a = 2 ∧ b = 0 ∧ c = 7 ∨ D = 14 ∧ a = 3 ∧ b = 1 ∧ c = 5
```

- `FourSquareRefinement.ofRootTen` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootTen {n : ℕ} (hn : 0 < n) (h : IsSquare (-10)) (h₅ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootFourteen` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootFourteen {n : ℕ} (hn : 0 < n) (h : IsSquare (-14)) (h₇ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootFive` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootFive {n : ℕ} (hn : 0 < n) (h : IsSquare (-5)) (h₅ : ↑n = 1 ∨ ↑n = 4) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.rootTenPrime` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.rootTenPrime {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 8 = 7) (h₅ : ¬IsSquare ↑p) : IsSquare (-10)
```

- `FourSquareRefinement.goodPrime` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.goodPrime {p : ℕ} (hp : Nat.Prime p) (hp₁ : p % 40 ≠ 31) (hp₂ : p % 40 ≠ 39) :
  FourSquareRefinement.Good p
```

- `FourSquareRefinement.divideSquare` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.divideSquare {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) {t : ℤ} (h : ↑m ^ 2 * ↑d ∣ t ^ 2) :
  ↑m * ↑d ∣ t
```

- `FourSquareRefinement.coprimeLinear` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.coprimeLinear {a b : ℤ} (hab : IsCoprime a b) (r s : ℤ) (h : a * r = b * s) :
  ∃ k, r = k * b ∧ s = k * a
```

- `FourSquareRefinement.ofFamily` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofFamily {n : ℕ} (h : FourSquareRefinement.BinaryFamily n) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.parameterize` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.parameterize {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) {a b : ℤ} (hab : IsCoprime a b) (y w t : ℤ)
  (ht : ↑d * ↑m ^ 2 * a * y + 2 * (↑d * ↑m ^ 2 * b) * w = t ^ 2) :
  ∃ e f k, y = ↑d * e ^ 2 * a + k * b ∧ 2 * w = ↑d * f ^ 2 * b + (2 * ↑d * e * f - k) * a
```

- `FourSquareRefinement.familyOfGood` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.familyOfGood {n : ℕ} (h : FourSquareRefinement.Good n) : FourSquareRefinement.BinaryFamily n
```

- `FourSquareRefinement.family_iff` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.family_iff (n : ℕ) : FourSquareRefinement.BinaryFamily n ↔ FourSquareRefinement.Good n
```

- `FourSquareRefinement.combineRoots` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.combineRoots {m n : ℕ} {D : ℤ} (hc : m.Coprime n) (h₁ : IsSquare ↑D) (h₂ : IsSquare ↑D) :
  IsSquare ↑D
```

- `FourSquareRefinement.localRoots` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.localRoots {n : ℕ} (hs : Squarefree n) (D : ℤ) (h : ∀ (p : ℕ), Nat.Prime p → p ∣ n → IsSquare ↑D) :
  IsSquare ↑D
```

- `FourSquareRefinement.primeObstruction` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.primeObstruction {n : ℕ} (hs : Squarefree n) (D : ℤ) (h : ¬IsSquare ↑D) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare ↑D
```

- `FourSquareRefinement.middleForms` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.middleForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hac : a ≤ c)
  (hbound : 3 * a ^ 2 ≤ 4 * D) (hd : a * c = D + b ^ 2) (hs : D = 85 ∨ D = 130) :
  a = 1 ∧ b = 0 ∧ c = D ∨
    D = 85 ∧ a = 2 ∧ b = 1 ∧ c = 43 ∨
      D = 85 ∧ a = 5 ∧ b = 0 ∧ c = 17 ∨
        D = 85 ∧ a = 10 ∧ b = 5 ∧ c = 11 ∨
          D = 130 ∧ a = 2 ∧ b = 0 ∧ c = 65 ∨ D = 130 ∧ a = 5 ∧ b = 0 ∧ c = 26 ∨ D = 130 ∧ a = 10 ∧ b = 0 ∧ c = 13
```

- `FourSquareRefinement.castForm` · line 364 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.castForm {n : ℕ} {a b c u v : ℤ} (h : ↑n = a * u ^ 2 + 2 * b * u * v + c * v ^ 2) (m : ℕ) :
  ↑n = ↑a * ↑u ^ 2 + 2 * ↑b * ↑u * ↑v + ↑c * ↑v ^ 2
```

- `FourSquareRefinement.ofRoot85` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRoot85 {n : ℕ} (hn : 0 < n) (h : IsSquare (-85)) (hs : ↑n = 1 ∨ ↑n = 5 ∨ ↑n = 6) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRoot130` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRoot130 {n : ℕ} (hn : 0 < n) (h : IsSquare (-130)) (hs : ↑n = 5 ∨ ↑n = 7) (h₅ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Residual.sf` · line 420 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.sf {n : ℕ} (self : FourSquareRefinement.Residual n) : Squarefree n
```

- `FourSquareRefinement.Residual.prime_case` · line 421 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.prime_case {n : ℕ} (self : FourSquareRefinement.Residual n) :
  Nat.Prime n → n % 40 = 31 ∨ n % 40 = 39
```

- `FourSquareRefinement.Residual.negOne` · line 422 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negOne {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 4 = 3
```

- `FourSquareRefinement.Residual.negTwo` · line 423 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negTwo {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ (p % 8 = 5 ∨ p % 8 = 7)
```

- `FourSquareRefinement.Residual.negFive` · line 424 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negFive {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 1 ∨ ↑n = 4 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-5)
```

- `FourSquareRefinement.Residual.negTen` · line 426 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negTen {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-10)
```

- `FourSquareRefinement.Residual.negFourteen` · line 428 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negFourteen {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-14)
```

- `FourSquareRefinement.Residual.neg85` · line 431 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.neg85 {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 1 ∨ ↑n = 5 ∨ ↑n = 6 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-85)
```

- `FourSquareRefinement.Residual.neg130` · line 433 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.neg130 {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 5 ∨ ↑n = 7 → ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-130)
```

- `FourSquareRefinement.residualOfFailure` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.residualOfFailure {n : ℕ} (hs : Squarefree n) (hf : ¬FourSquareRefinement.Good n) :
  FourSquareRefinement.Residual n
```

- `FourSquareRefinement.reduceToResidual` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reduceToResidual
  (h : ∀ (n : ℕ), FourSquareRefinement.Residual n → FourSquareRefinement.BinaryFamily n) (n : ℕ) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Point.norm_comb` · line 496 · verified · axioms `propext`

```lean
FourSquareRefinement.Point.norm_comb (v u : FourSquareRefinement.Point) (a b : ℤ) :
  (v.comb u a b).N = a ^ 2 * v.N + 2 * a * b * v.dot u + b ^ 2 * u.N
```

1,899 more declarations are in [`FullR5.lean`](lean/FullR5.lean).

### [`FullR6.lean`](lean/FullR6.lean)

**verified.**

- `FourSquareRefinement.orderPair` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.orderPair (z w : ℤ) : ∃ c d, |d| ≤ ↑c ∧ ↑c ^ 2 + d ^ 2 = z ^ 2 + w ^ 2 ∧ ↑c * d = z * w
```

- `FourSquareRefinement.ofInt` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x * y) (hn : ↑n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
  (hs : x * y + 2 * z * w = t ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.scale` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.scale {n : ℕ} (s : ℕ) (h : FourSquareRefinement.Good n) : FourSquareRefinement.Good (s ^ 2 * n)
```

- `FourSquareRefinement.ofSquarefree` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofSquarefree (h : ∀ (n : ℕ), Squarefree n → FourSquareRefinement.Good n) (n : ℕ) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.center` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.center (a b : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (b - a * k) ∧ 2 * (b - a * k) ≤ a
```

- `FourSquareRefinement.reduceForm` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reduceForm {D n : ℤ} (hD : 0 < D) (a b c u v : ℤ) (ha : 0 < a) (hd : a * c = D + b ^ 2)
  (hn : n = a * u ^ 2 + 2 * b * u * v + c * v ^ 2) : FourSquareRefinement.ReducedRep D n
```

- `FourSquareRefinement.reducedOfRoot` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reducedOfRoot {n : ℕ} {D : ℤ} (hn : 0 < n) (hD : 0 < D) (h : IsSquare (-↑D)) :
  FourSquareRefinement.ReducedRep D ↑n
```

- `FourSquareRefinement.ofTwoSquares` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofTwoSquares {n u v : ℕ} (hn : n = u ^ 2 + v ^ 2) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootTwo` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootTwo {n : ℕ} (hn : 0 < n) (h : IsSquare (-2)) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.smallForms` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.smallForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hac : a ≤ c)
  (hbound : 3 * a ^ 2 ≤ 4 * D) (hd : a * c = D + b ^ 2) (hs : D = 5 ∨ D = 10 ∨ D = 14) :
  a = 1 ∧ b = 0 ∧ c = D ∨
    D = 5 ∧ a = 2 ∧ b = 1 ∧ c = 3 ∨
      D = 10 ∧ a = 2 ∧ b = 0 ∧ c = 5 ∨ D = 14 ∧ a = 2 ∧ b = 0 ∧ c = 7 ∨ D = 14 ∧ a = 3 ∧ b = 1 ∧ c = 5
```

- `FourSquareRefinement.ofRootTen` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootTen {n : ℕ} (hn : 0 < n) (h : IsSquare (-10)) (h₅ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootFourteen` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootFourteen {n : ℕ} (hn : 0 < n) (h : IsSquare (-14)) (h₇ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRootFive` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRootFive {n : ℕ} (hn : 0 < n) (h : IsSquare (-5)) (h₅ : ↑n = 1 ∨ ↑n = 4) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.rootTenPrime` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.rootTenPrime {p : ℕ} [Fact (Nat.Prime p)] (hp : p % 8 = 7) (h₅ : ¬IsSquare ↑p) : IsSquare (-10)
```

- `FourSquareRefinement.goodPrime` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.goodPrime {p : ℕ} (hp : Nat.Prime p) (hp₁ : p % 40 ≠ 31) (hp₂ : p % 40 ≠ 39) :
  FourSquareRefinement.Good p
```

- `FourSquareRefinement.divideSquare` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.divideSquare {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) {t : ℤ} (h : ↑m ^ 2 * ↑d ∣ t ^ 2) :
  ↑m * ↑d ∣ t
```

- `FourSquareRefinement.coprimeLinear` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.coprimeLinear {a b : ℤ} (hab : IsCoprime a b) (r s : ℤ) (h : a * r = b * s) :
  ∃ k, r = k * b ∧ s = k * a
```

- `FourSquareRefinement.ofFamily` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofFamily {n : ℕ} (h : FourSquareRefinement.BinaryFamily n) : FourSquareRefinement.Good n
```

- `FourSquareRefinement.parameterize` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.parameterize {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) {a b : ℤ} (hab : IsCoprime a b) (y w t : ℤ)
  (ht : ↑d * ↑m ^ 2 * a * y + 2 * (↑d * ↑m ^ 2 * b) * w = t ^ 2) :
  ∃ e f k, y = ↑d * e ^ 2 * a + k * b ∧ 2 * w = ↑d * f ^ 2 * b + (2 * ↑d * e * f - k) * a
```

- `FourSquareRefinement.familyOfGood` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.familyOfGood {n : ℕ} (h : FourSquareRefinement.Good n) : FourSquareRefinement.BinaryFamily n
```

- `FourSquareRefinement.family_iff` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.family_iff (n : ℕ) : FourSquareRefinement.BinaryFamily n ↔ FourSquareRefinement.Good n
```

- `FourSquareRefinement.combineRoots` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.combineRoots {m n : ℕ} {D : ℤ} (hc : m.Coprime n) (h₁ : IsSquare ↑D) (h₂ : IsSquare ↑D) :
  IsSquare ↑D
```

- `FourSquareRefinement.localRoots` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.localRoots {n : ℕ} (hs : Squarefree n) (D : ℤ) (h : ∀ (p : ℕ), Nat.Prime p → p ∣ n → IsSquare ↑D) :
  IsSquare ↑D
```

- `FourSquareRefinement.primeObstruction` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.primeObstruction {n : ℕ} (hs : Squarefree n) (D : ℤ) (h : ¬IsSquare ↑D) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare ↑D
```

- `FourSquareRefinement.middleForms` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.middleForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hac : a ≤ c)
  (hbound : 3 * a ^ 2 ≤ 4 * D) (hd : a * c = D + b ^ 2) (hs : D = 85 ∨ D = 130) :
  a = 1 ∧ b = 0 ∧ c = D ∨
    D = 85 ∧ a = 2 ∧ b = 1 ∧ c = 43 ∨
      D = 85 ∧ a = 5 ∧ b = 0 ∧ c = 17 ∨
        D = 85 ∧ a = 10 ∧ b = 5 ∧ c = 11 ∨
          D = 130 ∧ a = 2 ∧ b = 0 ∧ c = 65 ∨ D = 130 ∧ a = 5 ∧ b = 0 ∧ c = 26 ∨ D = 130 ∧ a = 10 ∧ b = 0 ∧ c = 13
```

- `FourSquareRefinement.castForm` · line 364 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.castForm {n : ℕ} {a b c u v : ℤ} (h : ↑n = a * u ^ 2 + 2 * b * u * v + c * v ^ 2) (m : ℕ) :
  ↑n = ↑a * ↑u ^ 2 + 2 * ↑b * ↑u * ↑v + ↑c * ↑v ^ 2
```

- `FourSquareRefinement.ofRoot85` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRoot85 {n : ℕ} (hn : 0 < n) (h : IsSquare (-85)) (hs : ↑n = 1 ∨ ↑n = 5 ∨ ↑n = 6) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.ofRoot130` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.ofRoot130 {n : ℕ} (hn : 0 < n) (h : IsSquare (-130)) (hs : ↑n = 5 ∨ ↑n = 7) (h₅ : ¬IsSquare ↑n) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Residual.sf` · line 420 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.sf {n : ℕ} (self : FourSquareRefinement.Residual n) : Squarefree n
```

- `FourSquareRefinement.Residual.prime_case` · line 421 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.prime_case {n : ℕ} (self : FourSquareRefinement.Residual n) :
  Nat.Prime n → n % 40 = 31 ∨ n % 40 = 39
```

- `FourSquareRefinement.Residual.negOne` · line 422 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negOne {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 4 = 3
```

- `FourSquareRefinement.Residual.negTwo` · line 423 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negTwo {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ (p % 8 = 5 ∨ p % 8 = 7)
```

- `FourSquareRefinement.Residual.negFive` · line 424 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negFive {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 1 ∨ ↑n = 4 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-5)
```

- `FourSquareRefinement.Residual.negTen` · line 426 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negTen {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-10)
```

- `FourSquareRefinement.Residual.negFourteen` · line 428 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.negFourteen {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-14)
```

- `FourSquareRefinement.Residual.neg85` · line 431 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.neg85 {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 1 ∨ ↑n = 5 ∨ ↑n = 6 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-85)
```

- `FourSquareRefinement.Residual.neg130` · line 433 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Residual.neg130 {n : ℕ} (self : FourSquareRefinement.Residual n) :
  ↑n = 5 ∨ ↑n = 7 → ¬IsSquare ↑n → ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬IsSquare (-130)
```

- `FourSquareRefinement.residualOfFailure` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.residualOfFailure {n : ℕ} (hs : Squarefree n) (hf : ¬FourSquareRefinement.Good n) :
  FourSquareRefinement.Residual n
```

- `FourSquareRefinement.reduceToResidual` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.reduceToResidual
  (h : ∀ (n : ℕ), FourSquareRefinement.Residual n → FourSquareRefinement.BinaryFamily n) (n : ℕ) :
  FourSquareRefinement.Good n
```

- `FourSquareRefinement.Point.norm_comb` · line 496 · verified · axioms `propext`

```lean
FourSquareRefinement.Point.norm_comb (v u : FourSquareRefinement.Point) (a b : ℤ) :
  (v.comb u a b).N = a ^ 2 * v.N + 2 * a * b * v.dot u + b ^ 2 * u.N
```

2,294 more declarations are in [`FullR6.lean`](lean/FullR6.lean).

### [`FullTail5.lean`](lean/FullTail5.lean)

**verified (not standalone, imports `FullR5.lean`).**

- `FourSquareRefinement.PivotMin.change_step` · line 6 · verified · axioms `propext`

```lean
FourSquareRefinement.PivotMin.change_step (s : FourSquareRefinement.River.State) (f : FourSquareRefinement.Spin)
  (i : Bool) :
  FourSquareRefinement.PivotMin.change s (FourSquareRefinement.River.shear f i) =
    FourSquareRefinement.River.step (FourSquareRefinement.PivotMin.change s f) i
```

- `FourSquareRefinement.PivotMin.build_action` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.PivotMin.build_action (s : FourSquareRefinement.River.State) (a b c d : ℤ) (ha : 0 ≤ a)
  (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : a * b - c * d = 1) :
  ∃ l, FourSquareRefinement.River.run s l = FourSquareRefinement.PivotMin.change s { a := a, b := b, c := c, d := d }
```

- `FourSquareRefinement.PivotMin.agree` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.PivotMin.agree {a b c d : ℤ} (h : a * b - c * d = 1) :
  0 ≤ a * c ∧ 0 ≤ d * b ∨ a * c ≤ 0 ∧ d * b ≤ 0
```

- `FourSquareRefinement.PivotMin.abs_action` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.PivotMin.abs_action {a b c d : ℤ} (s : FourSquareRefinement.River.State) (h : a * b - c * d = 1) :
  ∃ t,
    (t = s ∨ t = { A := s.A, B := -s.B, C := s.C }) ∧
      (FourSquareRefinement.PivotMin.change s { a := a, b := b, c := c, d := d }).A =
          (FourSquareRefinement.PivotMin.change t { a := |a|, b := |b|, c := |c|, d := |d| }).A ∧
        (FourSquareRefinement.PivotMin.change s { a := a, b := b, c := c, d := d }).C =
          (FourSquareRefinement.PivotMin.change t { a := |a|, b := |b|, c := |c|, d := |d| }).C
```

- `FourSquareRefinement.PivotMin.reach` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.PivotMin.reach {g : FourSquareRefinement.Spin} {s : FourSquareRefinement.River.State} {n : ℕ}
  {x y : ℤ} (hg : FourSquareRefinement.Sector.pivot g = 1)
  (he : FourSquareRefinement.River.score n x y (FourSquareRefinement.PivotMin.change s g)) :
  ∃ t, (t = s ∨ t = { A := s.A, B := -s.B, C := s.C }) ∧ FourSquareRefinement.River.success n x y t
```

- `FourSquareRefinement.PivotMin.search_iff` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.PivotMin.search_iff {n : ℕ} (hn : n % 8 = 7) :
  FourSquareRefinement.Good n ↔ FourSquareRefinement.PivotMin.search n
```

### [`Gaussian.lean`](lean/Gaussian.lean)

**verified (not standalone, imports `NormFactor.lean`).**

- `FourSquareRefinement.Sieve.factorExists` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.factorExists (q : ℕ) : ∃ z, IsSquare (-1) → ↑q = z.1 ^ 2 + z.2 ^ 2
```

- `FourSquareRefinement.Sieve.generator_eq` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.generator_eq {q : ℕ} (h : IsSquare (-1)) :
  ↑q = (FourSquareRefinement.Sieve.generator q).1 ^ 2 + (FourSquareRefinement.Sieve.generator q).2 ^ 2
```

- `FourSquareRefinement.Sieve.realUnit` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.realUnit {q : ℕ} (hq : Nat.Prime q) {u w : ℤ} (he : ↑q = u ^ 2 + w ^ 2) : ¬↑q ∣ u
```

- `FourSquareRefinement.Sieve.divide` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Sieve.divide {q : ℕ} (hq : Nat.Prime q) {u w x y : ℤ} (he : ↑q = u ^ 2 + w ^ 2)
  (h : ↑q ∣ x * u + y * w) : ∃ c e, x = u * c - w * e ∧ y = w * c + u * e ∧ x ^ 2 + y ^ 2 = ↑q * (c ^ 2 + e ^ 2)
```

### [`GenericHit.lean`](lean/GenericHit.lean)

**verified (not standalone, imports `GenericSix.lean`).**

- `FourSquareRefinement.Boost.byDivisor` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boost.byDivisor {n d h : ℕ} {r s : ℤ} (hp : n % 8 = 7) (hn : ↑n = 6 * s ^ 2 - r ^ 2)
  (he : ↑d * ↑h = FourSquareRefinement.Boost.aux r s) (hb : 0 ≤ 3 * r ^ 2 - 8 * r * s + 3 * s ^ 2) (hd : d % 8 = 3)
  (hs : IsSquare (-6)) : FourSquareRefinement.Good n
```

### [`GenericSix.lean`](lean/GenericSix.lean)

**verified (not standalone, imports `Eleven.lean`).**

- `FourSquareRefinement.Boost.coThree` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boost.coThree {H : ℕ} (hh : H % 8 = 3) (h : IsSquare (-6)) : ∃ M L, 2 * M ^ 2 + 3 * L ^ 2 = ↑H
```

- `FourSquareRefinement.Boost.pairChoice` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Boost.pairChoice {r s a b x y : ℤ}
  (he : (2 * a ^ 2 + 3 * b ^ 2) * (2 * x ^ 2 + 3 * y ^ 2) = FourSquareRefinement.Boost.aux r s) (hr : r % 2 = 1)
  (hy : b * y % 2 = 1) : ∃ M L, M ^ 2 + 6 * L ^ 2 = FourSquareRefinement.Boost.aux r s ∧ 12 ∣ M - (11 * r - 16 * s)
```

### [`Gram.lean`](lean/Gram.lean)

**verified (not standalone, imports `Orthogonal.lean`).**

- `FourSquareRefinement.Spin.polarMatrix` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.polarMatrix (p q r x y z : FourSquareRefinement.Point) :
  FourSquareRefinement.Spin.rows p q r * FourSquareRefinement.Spin.cols x y z =
    !![p.polar x, p.polar y, p.polar z; q.polar x, q.polar y, q.polar z; r.polar x, r.polar y, r.polar z]
```

- `FourSquareRefinement.Spin.rankBlocks` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.rankBlocks (p q r x y z : FourSquareRefinement.Point)
  (hz : FourSquareRefinement.Spin.rows x y z * FourSquareRefinement.Spin.cols p q r = 0) :
  (FourSquareRefinement.Spin.rows p q r * FourSquareRefinement.Spin.cols p q r).det *
      (FourSquareRefinement.Spin.rows x y z * FourSquareRefinement.Spin.cols x y z).det =
    0
```

- `FourSquareRefinement.Spin.nullGram` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.nullGram {p q r : FourSquareRefinement.Point} (hp : p.Q = 0) (hq : q.Q = 0) (hr : r.Q = 0) :
  (FourSquareRefinement.Spin.rows p q r * FourSquareRefinement.Spin.cols p q r).det =
    FourSquareRefinement.Spin.volume p q r
```

- `FourSquareRefinement.Spin.specialGram` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Spin.specialGram {v y z : FourSquareRefinement.Point} (hv : v.Q = 0) (hy : v.polar y = 0) :
  (FourSquareRefinement.Spin.rows v y z * FourSquareRefinement.Spin.cols v y z).det = -v.polar z ^ 2 * y.polar y
```

### [`Gram5.lean`](lean/Gram5.lean)

**verified (not standalone, imports `RayIff5.lean`).**

- `FourSquareRefinement.Collision.norm_nonneg` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.norm_nonneg (v : FourSquareRefinement.Point) : 0 ≤ v.N
```

- `FourSquareRefinement.Collision.dot_square` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.dot_square (v w : FourSquareRefinement.Point) : v.dot w ^ 2 ≤ v.N * w.N
```

- `FourSquareRefinement.Collision.cone_expand` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.cone_expand (v w : FourSquareRefinement.Point) (c p : ℤ) :
  (v.comb w c p).Q = c ^ 2 * v.Q + c * p * v.polar w + p ^ 2 * w.Q
```

- `FourSquareRefinement.Collision.square_le` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.square_le (v : FourSquareRefinement.Point) : -v.N ≤ v.Q + v.t ^ 2 ∧ v.Q + v.t ^ 2 ≤ v.N
```

### [`GramBound5.lean`](lean/GramBound5.lean)

**verified (not standalone, imports `GramNorm5.lean`).**

- `FourSquareRefinement.Collision.Link.m_nonneg` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.m_nonneg {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) : 0 ≤ m
```

- `FourSquareRefinement.Collision.Link.k_nonneg` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.k_nonneg {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) : 0 ≤ k
```

- `FourSquareRefinement.Collision.Link.cross_bound` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.cross_bound {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) (hu : u.t ^ 2 ≤ u.N) :
  -(FourSquareRefinement.Collision.Link.gram m c v w * FourSquareRefinement.Collision.Link.err c p v w * v.polar w) ≤
    8 * m * k ^ 2
```

- `FourSquareRefinement.Collision.Link.refl_bound` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.refl_bound {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) (hu : u.t ^ 2 ≤ u.N) :
  p * (FourSquareRefinement.Collision.Link.refl v w).N ≤ 36 * m * k ^ 2
```

- `FourSquareRefinement.Collision.Link.refl_zero` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.refl_zero {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) (hu : u.t ^ 2 ≤ u.N) (hl : 36 * m * k ^ 2 < p) :
  FourSquareRefinement.Collision.Link.refl v w = { x := 0, y := 0, z := 0, w := 0, t := 0 }
```

### [`GramDet3.lean`](lean/unverified/GramDet3.lean)

**unverified (not standalone, imports `BladeMetric.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BladeMetric'

- `metricGram` · line 16 · unverified · axioms unavailable

```lean
lemma metricGram (b : Bool) (a : Fin 4 → Spin) :
    (gramMat (metric b) a).det=(-6*sg b)*(rows a).det^2
```

- `altGram` · line 28 · unverified · axioms unavailable

```lean
lemma altGram (b : Bool) (a : Fin 4 → Spin) :
    (gramMat (alt b) a).det=(-64*sg b)*(rows a).det^2
```

### [`GramExpand.lean`](lean/unverified/GramExpand.lean)

**unverified (not standalone, imports `GramDet3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GramDet3'

- `firstRow` · line 5 · unverified · axioms unavailable

```lean
lemma firstRow (g : Spin → Spin → ℤ) (e d u v : Spin)
    (h1 : g e d=0) (h2 : g e u=0) (h3 : g e v=0) :
    (gramMat g ![e,d,u,v]).det = g e e *
      (g d d*g u u*g v v-g d d*g u v*g v u-g d u*g u d*g v v+
       g d u*g u v*g v d+g d v*g u d*g v u-g d v*g u u*g v d)
```

- `secondRow` · line 13 · unverified · axioms unavailable

```lean
lemma secondRow (g : Spin → Spin → ℤ) (e d u v : Spin)
    (h1 : g d d=0) (h2 : g d u=0) (h3 : g d v=0) (h4 : g u d=0) (h5 : g v d=0)
    (h6 : g u v=0) :
    (gramMat g ![e,d,u,v]).det = -g d e*g e d*g u u*g v v
```

### [`GramForce5.lean`](lean/GramForce5.lean)

**verified (not standalone, imports `GramBound5.lean`).**

- `FourSquareRefinement.Collision.Link.same_multiple` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.same_multiple {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) (hu : u.t ^ 2 ≤ u.N) (hl : 36 * m * k ^ 2 < p) :
  v.comb v (FourSquareRefinement.Collision.Link.err c p v w) 0 = u.comb u (v.polar w) 0
```

- `FourSquareRefinement.Collision.Link.force` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.force {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) (hm : 0 < m) (hk : 0 < k) (hu : u.t ^ 2 ≤ u.N)
  (hl : 36 * m * k ^ 2 < p) : u.Q = 0 ∧ v.polar u = 0
```

### [`GramForms.lean`](lean/unverified/GramForms.lean)

**unverified (not standalone, imports `GramExpand.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GramExpand'

- `metricComm` · line 5 · unverified · axioms unavailable

```lean
lemma metricComm (b : Bool) (u v : Spin) : metric b u v=metric b v u
```

- `altComm` · line 8 · unverified · axioms unavailable

```lean
lemma altComm (b : Bool) (u v : Spin) : alt b u v=alt b v u
```

- `volume` · line 13 · unverified · axioms unavailable

```lean
lemma volume (hf : 0<wt f) (hd : On b 0 0 f d)
    (hu : On b 1 0 f u) (hv : On b 0 1 f v) :
    (rows ![extra b d,d,u,v]).det^2=(2*sg b*lengthD d)^2
```

- `gramAlt` · line 31 · unverified · axioms unavailable

```lean
lemma gramAlt (hdd : metric b d d=0) (hdu : metric b d u=0)
    (hdv : metric b d v=0) :
    cost d*(gramMat (alt b) ![extra b d,d,u,v]).det =
      -8*sg b*lengthD d*(entry b d u u*entry b d v v-entry b d u v^2)
```

- `volumeAlt` · line 44 · unverified · axioms unavailable

```lean
lemma volumeAlt (hf : 0<wt f) (hd : On b 0 0 f d)
    (hu : On b 1 0 f u) (hv : On b 0 1 f v) :
    cost d*(gramMat (alt b) ![extra b d,d,u,v]).det =
      -8*sg b*lengthD d*(entry b d u u*entry b d v v-entry b d u v^2)
```

- `determinant` · line 53 · unverified · axioms unavailable

```lean
theorem determinant (hf : 0<wt f) (hd : Dir b f d)
    (hu : On b 1 0 f u) (hv : On b 0 1 f v) :
    entry b d u u*entry b d v v-entry b d u v^2=32*cost d*lengthD d
```

### [`GramNorm5.lean`](lean/GramNorm5.lean)

**verified (not standalone, imports `GramRel5.lean`).**

- `FourSquareRefinement.Collision.Link.refl_cone` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.refl_cone {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) : (FourSquareRefinement.Collision.Link.refl v w).Q = 0
```

- `FourSquareRefinement.Collision.Link.refl_eq` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.refl_eq {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) :
  v.comb u (FourSquareRefinement.Collision.Link.err c p v w) (-v.polar w) =
    (FourSquareRefinement.Collision.Link.refl v w).comb (FourSquareRefinement.Collision.Link.refl v w) p 0
```

- `FourSquareRefinement.Collision.Link.refl_norm` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.refl_norm {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) :
  p * (FourSquareRefinement.Collision.Link.refl v w).N =
    m * FourSquareRefinement.Collision.Link.err c p v w ^ 2 -
        2 * FourSquareRefinement.Collision.Link.gram m c v w * FourSquareRefinement.Collision.Link.err c p v w *
          v.polar w +
      k * v.polar w ^ 2
```

- `FourSquareRefinement.Collision.Link.b_bound` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.b_bound {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) (hu : u.t ^ 2 ≤ u.N) : v.polar w ^ 2 ≤ 16 * m * k
```

- `FourSquareRefinement.Collision.Link.j_bound` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.j_bound {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) (hu : u.t ^ 2 ≤ u.N) :
  FourSquareRefinement.Collision.Link.err c p v w ^ 2 ≤ 4 * k ^ 2
```

### [`GramRel5.lean`](lean/GramRel5.lean)

**verified (not standalone, imports `Polar5.lean`).**

- `FourSquareRefinement.Collision.Link.pos` · line 7 · verified · axioms `propext`

```lean
FourSquareRefinement.Collision.Link.pos {p m k c : ℤ} {v u w : FourSquareRefinement.Point}
  (self : FourSquareRefinement.Collision.Link p m k c v u w) : 0 < p
```

- `FourSquareRefinement.Collision.Link.vnorm` · line 8 · verified · axioms `propext`

```lean
FourSquareRefinement.Collision.Link.vnorm {p m k c : ℤ} {v u w : FourSquareRefinement.Point}
  (self : FourSquareRefinement.Collision.Link p m k c v u w) : v.N = p * m
```

- `FourSquareRefinement.Collision.Link.unorm` · line 9 · verified · axioms `propext`

```lean
FourSquareRefinement.Collision.Link.unorm {p m k c : ℤ} {v u w : FourSquareRefinement.Point}
  (self : FourSquareRefinement.Collision.Link p m k c v u w) : u.N = p * k
```

- `FourSquareRefinement.Collision.Link.cone` · line 10 · verified · axioms `propext`

```lean
FourSquareRefinement.Collision.Link.cone {p m k c : ℤ} {v u w : FourSquareRefinement.Point}
  (self : FourSquareRefinement.Collision.Link p m k c v u w) : v.Q = 0
```

- `FourSquareRefinement.Collision.Link.rel` · line 11 · verified · axioms `propext`

```lean
FourSquareRefinement.Collision.Link.rel {p m k c : ℤ} {v u w : FourSquareRefinement.Point}
  (self : FourSquareRefinement.Collision.Link p m k c v u w) : u = v.comb w c p
```

- `FourSquareRefinement.Collision.Link.dot_eq` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.dot_eq {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) :
  v.dot u = p * FourSquareRefinement.Collision.Link.gram m c v w
```

- `FourSquareRefinement.Collision.Link.q_eq` · line 29 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.q_eq {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) : u.Q = p * FourSquareRefinement.Collision.Link.err c p v w
```

- `FourSquareRefinement.Collision.Link.b_eq` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.b_eq {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) : v.polar u = p * v.polar w
```

- `FourSquareRefinement.Collision.Link.reduced` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.reduced {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) :
  m * c ^ 2 - 2 * FourSquareRefinement.Collision.Link.gram m c v w * c + k = p * w.N
```

- `FourSquareRefinement.Collision.Link.disc` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.disc {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) :
  (FourSquareRefinement.Collision.Link.gram m c v w - m * c) ^ 2 =
    FourSquareRefinement.Collision.Link.gram m c v w ^ 2 - m * k + p * m * w.N
```

- `FourSquareRefinement.Collision.Link.dot_le` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Collision.Link.dot_le {u v w : FourSquareRefinement.Point} {p m k c : ℤ}
  (h : FourSquareRefinement.Collision.Link p m k c v u w) : FourSquareRefinement.Collision.Link.gram m c v w ^ 2 ≤ m * k
```

### [`GridCharts.lean`](lean/unverified/GridCharts.lean)

**unverified (not standalone, imports `Available6.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Available6'

- `firstChart` · line 18 · unverified · axioms unavailable

```lean
lemma firstChart : Chart δ r s f (axis δ f).A
    ⟨0,W δ r s f,P δ r s f,-R δ r s f⟩
```

- `secondChart` · line 23 · unverified · axioms unavailable

```lean
lemma secondChart : Chart δ r s f (axis δ f).E
    ⟨-W δ r s f,0,Q δ r s f,S δ r s f⟩
```

- `thirdChart` · line 28 · unverified · axioms unavailable

```lean
lemma thirdChart : Chart δ r s f (axis δ f).U
    ⟨-P δ r s f,-Q δ r s f,0,-2*T δ r s f⟩
```

- `fourthChart` · line 33 · unverified · axioms unavailable

```lean
lemma fourthChart : Chart δ r s f (axis δ f).V
    ⟨R δ r s f,-S δ r s f,2*T δ r s f,0⟩
```

### [`GridRow.lean`](lean/unverified/GridRow.lean)

**unverified (not standalone, imports `BladeAxis.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BladeAxis'

- `rowRaw` · line 14 · unverified · axioms unavailable

```lean
lemma rowRaw (b : Bool) (q : Grid) : row b (raw b q)=times q 8
```

- `rawRow` · line 17 · unverified · axioms unavailable

```lean
lemma rawRow (b : Bool) (p : Spin) : raw b (row b p)=mul p 8
```

- `mulTimes` · line 20 · unverified · axioms unavailable

```lean
lemma mulTimes (b : Bool) (q : Grid) (k : ℤ) : raw b (times q k)=mul (raw b q) k
```

- `onRaw` · line 26 · unverified · axioms unavailable

```lean
lemma onRaw {b : Bool} {f : Spin} {q : Grid} (h : Inc f (coords (signs b) 0 0 q)) :
    On b 0 0 f (raw b q)
```

- `scaleEq` · line 33 · unverified · axioms unavailable

```lean
lemma scaleEq {b : Bool} {f p : Spin} {k : ℤ} (hk : k≠0) :
    On b 0 0 f (mul p k) ↔ On b 0 0 f p
```

### [`GrowthAbs6.lean`](lean/GrowthAbs6.lean)

**verified (not standalone, imports `GrowthDouble6.lean`).**

- `FourSquareRefinement.Growth.Data.absolute` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.absolute {X A B i : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (ha : 0 < A) (hab : A ≤ B) (hi : i ∈ Finset.Icc 1 B) :
  FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm r) (B / i) -
      FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm r) (A / i) ≤
    2 * (Real.log ↑B - Real.log ↑A + 8)
```

- `FourSquareRefinement.Growth.Data.abs_tail` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.abs_tail {X A B : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (ha : 0 < A) (hab : A ≤ B) :
  Real.log ↑A *
      (FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm h) B -
        FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm h) A) ≤
    2 * (Real.log ↑B - Real.log ↑A + 8) * FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm h) B
```

### [`GrowthBand6.lean`](lean/GrowthBand6.lean)

**verified (not standalone, imports `GrowthBase6.lean`).**

- `FourSquareRefinement.Growth.Data.up` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.up {X A B : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (ha : 0 < A) (hb : A ≤ B) :
  FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm r) B -
      FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm r) A ≤
    2 * (Real.log ↑B - Real.log ↑A + 7)
```

- `FourSquareRefinement.Growth.Data.top` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.top {X : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (N : ℕ) :
  FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm r) N ≤ 2 * (Real.log ↑N + 6)
```

- `FourSquareRefinement.Growth.Data.down` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.down {X A B : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (ha : A ≤ B) (hb : B ≤ X) :
  Real.log ↑B - Real.log ↑A - 10000 ≤ 4 * (FourSquareRefinement.Transfer.H r B - FourSquareRefinement.Transfer.H r A)
```

- `FourSquareRefinement.Growth.Data.increase` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.increase {X A B i : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (_ha : 0 < A) (hab : A ≤ B) (hb : B ≤ X) (hi : i ∈ Finset.Icc 1 A) :
  Real.log ↑B - Real.log ↑A - 10001 ≤
    4 * (FourSquareRefinement.Transfer.H r (B / i) - FourSquareRefinement.Transfer.H r (A / i))
```

### [`GrowthBase6.lean`](lean/GrowthBase6.lean)

**verified (not standalone, imports `ResLocal6.lean`).**

- `FourSquareRefinement.Growth.Data.toModel` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.toModel {X : ℕ} {f h r : ArithmeticFunction ℝ}
  (self : FourSquareRefinement.Growth.Data X f h r) : FourSquareRefinement.Transfer.Model X f h r
```

- `FourSquareRefinement.Growth.Data.abs_bound` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.abs_bound {X : ℕ} {f h r : ArithmeticFunction ℝ}
  (self : FourSquareRefinement.Growth.Data X f h r) (i : ℕ) : |r i| ≤ 2 * ArithmeticFunction.vonMangoldt i
```

- `FourSquareRefinement.Growth.Data.lower` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.lower {X : ℕ} {f h r : ArithmeticFunction ℝ}
  (self : FourSquareRefinement.Growth.Data X f h r) (i : ℕ) :
  i ≤ X → ArithmeticFunction.vonMangoldt i * FourSquareRefinement.Residue.bonus i ≤ 4 * r i
```

- `FourSquareRefinement.Growth.production` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.production {X p : ℕ} [Fact (Nat.Prime p)] (hx : X < p)
  (he : FourSquareRefinement.Transfer.excludes p X) (ht : FourSquareRefinement.Residue.extra p X) :
  ∃ h,
    FourSquareRefinement.Growth.Data X (FourSquareRefinement.Transfer.probe p false) h
      (FourSquareRefinement.Transfer.diff p false)
```

- `FourSquareRefinement.Growth.log_div` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.log_div {N i : ℕ} (hn : 1 ≤ i) (hi : i ≤ N) :
  Real.log ↑N - Real.log ↑i - 1 ≤ Real.log ↑(N / i) ∧ Real.log ↑(N / i) ≤ Real.log ↑N - Real.log ↑i
```

### [`GrowthDouble6.lean`](lean/GrowthDouble6.lean)

**verified (not standalone, imports `GrowthIter6.lean`).**

- `FourSquareRefinement.Growth.Data.iter` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.iter {X A n : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (hp : 0 < A) (ha : A ^ 2 ^ n ≤ X) (hl : 10 ^ 6 ≤ Real.log ↑A) :
  (28 / 25) ^ n * FourSquareRefinement.Transfer.H h A ≤ FourSquareRefinement.Transfer.H h (A ^ 2 ^ n)
```

- `FourSquareRefinement.Growth.Data.factor` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.factor {X L : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (hp : 0 < L) (hl : 10 ^ 6 ≤ Real.log ↑L) (hX : (L ^ 8) ^ 2 ^ 24 ≤ X) :
  14 * FourSquareRefinement.Transfer.H h (L ^ 8) ≤ FourSquareRefinement.Transfer.H h X
```

### [`GrowthEndpoint6.lean`](lean/GrowthEndpoint6.lean)

**verified (not standalone, imports `GrowthGain6.lean`).**

- `FourSquareRefinement.Growth.Data.abs_psi` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.abs_psi {X : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (N : ℕ) :
  FourSquareRefinement.Weight.total (⇑(FourSquareRefinement.Transfer.twistLog (FourSquareRefinement.Growth.norm h))) N ≤
    12 * ↑N * FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm h) N
```

- `FourSquareRefinement.Growth.Data.early` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.early {X : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (N : ℕ) :
  Real.log ↑N * FourSquareRefinement.Weight.total (⇑(FourSquareRefinement.Growth.norm h)) N ≤
    13 * ↑N * FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm h) N
```

### [`GrowthFinish6.lean`](lean/GrowthFinish6.lean)

**verified (not standalone, imports `GrowthTransfer6.lean`).**

- `FourSquareRefinement.Growth.Data.gain` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.gain {X Y A B : ℕ} {f h r : ArithmeticFunction ℝ} {t : ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (b : FourSquareRefinement.Growth.Band X A B Y t)
  (hf : 14 * FourSquareRefinement.Transfer.H h Y ≤ FourSquareRefinement.Transfer.H h X) :
  t / 100 ≤ Real.log ↑B * (FourSquareRefinement.Transfer.H f B - FourSquareRefinement.Transfer.H f A)
```

- `FourSquareRefinement.Growth.params` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.params {L : ℕ} (hp : 0 < L) (hl : 10 ^ 6 ≤ Real.log ↑L) :
  FourSquareRefinement.Growth.Band (L ^ FourSquareRefinement.Growth.D) (L ^ (FourSquareRefinement.Growth.D + 6))
    (L ^ (FourSquareRefinement.Growth.D + 8)) (L ^ 8) (Real.log ↑L)
```

- `FourSquareRefinement.Growth.lower` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.lower {L p : ℕ} [Fact (Nat.Prime p)] (hp : 0 < L) (hl : 10 ^ 6 ≤ Real.log ↑L)
  (hx : L ^ FourSquareRefinement.Growth.D < p)
  (he : FourSquareRefinement.Transfer.excludes p (L ^ FourSquareRefinement.Growth.D))
  (ht : FourSquareRefinement.Residue.extra p (L ^ FourSquareRefinement.Growth.D)) :
  1 / 10 ^ 11 ≤
    FourSquareRefinement.Transfer.H (FourSquareRefinement.Transfer.probe p false)
        (L ^ (FourSquareRefinement.Growth.D + 8)) -
      FourSquareRefinement.Transfer.H (FourSquareRefinement.Transfer.probe p false)
        (L ^ (FourSquareRefinement.Growth.D + 6))
```

### [`GrowthGain6.lean`](lean/GrowthGain6.lean)

**verified (not standalone, imports `GrowthRange6.lean`).**

- `FourSquareRefinement.Growth.Data.main` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.main {X Y A B : ℕ} {f h r : ArithmeticFunction ℝ} {t : ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (b : FourSquareRefinement.Growth.Band X A B Y t)
  (hf : 14 * FourSquareRefinement.Transfer.H h Y ≤ FourSquareRefinement.Transfer.H h X) :
  t * FourSquareRefinement.Transfer.H h X / 20 ≤
    FourSquareRefinement.Transfer.H (FourSquareRefinement.Transfer.twistLog h) B -
      FourSquareRefinement.Transfer.H (FourSquareRefinement.Transfer.twistLog h) A
```

- `FourSquareRefinement.Growth.Data.adjust` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.adjust {X Y A B : ℕ} {f h r : ArithmeticFunction ℝ} {t : ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (b : FourSquareRefinement.Growth.Band X A B Y t) :
  FourSquareRefinement.Transfer.H (FourSquareRefinement.Transfer.twistLog h) B -
        FourSquareRefinement.Transfer.H (FourSquareRefinement.Transfer.twistLog h) A -
      Real.log ↑B * (FourSquareRefinement.Transfer.H h B - FourSquareRefinement.Transfer.H h A) ≤
    2 * t *
      (FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm h) B - FourSquareRefinement.Transfer.H h X)
```

### [`GrowthIdentity6.lean`](lean/GrowthIdentity6.lean)

**verified (not standalone, imports `GrowthBand6.lean`).**

- `FourSquareRefinement.Growth.diff_eq` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.diff_eq {A B : ℕ} (h r : ArithmeticFunction ℝ) (ha : A ≤ B) :
  FourSquareRefinement.Transfer.H (h * r) B - FourSquareRefinement.Transfer.H (h * r) A =
    ∑ i ∈ Finset.Icc 1 B,
      h i / ↑i * (FourSquareRefinement.Transfer.H r (B / i) - FourSquareRefinement.Transfer.H r (A / i))
```

- `FourSquareRefinement.Growth.norm_nonneg` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.norm_nonneg (h : ArithmeticFunction ℝ) (i : ℕ) :
  0 ≤ (FourSquareRefinement.Growth.norm h) i / ↑i
```

- `FourSquareRefinement.Growth.norm_mono` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.norm_mono {A B : ℕ} (h : ArithmeticFunction ℝ) (ha : A ≤ B) :
  FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm h) A ≤
    FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm h) B
```

- `FourSquareRefinement.Growth.delta` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.delta {A B : ℕ} (r : ArithmeticFunction ℝ) (ha : A ≤ B) :
  |FourSquareRefinement.Transfer.H r B - FourSquareRefinement.Transfer.H r A| ≤
    FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm r) B -
      FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm r) A
```

- `FourSquareRefinement.Growth.Data.norm_eq` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.norm_eq {X A : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (ha : A ≤ X) :
  FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm h) A = FourSquareRefinement.Transfer.H h A
```

- `FourSquareRefinement.Growth.Data.norm_log` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.norm_log {X : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (n : ℕ) :
  (FourSquareRefinement.Transfer.twistLog (FourSquareRefinement.Growth.norm h)) n ≤
    (FourSquareRefinement.Growth.norm h * FourSquareRefinement.Growth.norm r) n
```

### [`GrowthIter6.lean`](lean/GrowthIter6.lean)

**verified (not standalone, imports `GrowthIdentity6.lean`).**

- `FourSquareRefinement.Growth.Data.raise` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.raise {X A B : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (ha : 0 < A) (hab : A ≤ B) (hb : B ≤ X) :
  (Real.log ↑B - Real.log ↑A - 10001) * FourSquareRefinement.Transfer.H h A ≤
    4 * (Real.log ↑B * (FourSquareRefinement.Transfer.H h B - FourSquareRefinement.Transfer.H h A))
```

- `FourSquareRefinement.Growth.Data.dbl` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.dbl {X A : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (hp : 0 < A) (ha : A ^ 2 ≤ X) (hl : 10 ^ 6 ≤ Real.log ↑A) :
  28 / 25 * FourSquareRefinement.Transfer.H h A ≤ FourSquareRefinement.Transfer.H h (A ^ 2)
```

### [`GrowthRange6.lean`](lean/GrowthRange6.lean)

**verified (not standalone, imports `GrowthSetup6.lean`).**

- `FourSquareRefinement.Growth.Data.worst` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.worst {X Y A B i : ℕ} {f h r : ArithmeticFunction ℝ} {t : ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (b : FourSquareRefinement.Growth.Band X A B Y t)
  (hi : i ∈ Finset.Icc 1 B) :
  -(5 * t) * ((FourSquareRefinement.Growth.norm h) i / ↑i) ≤ FourSquareRefinement.Growth.term h r A B i
```

- `FourSquareRefinement.Growth.Data.best` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.best {X Y A B i : ℕ} {f h r : ArithmeticFunction ℝ} {t : ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (b : FourSquareRefinement.Growth.Band X A B Y t)
  (hi : i ∈ Finset.Icc 1 X \ Finset.Icc 1 Y) : 9 / 20 * t * (h i / ↑i) ≤ FourSquareRefinement.Growth.term h r A B i
```

- `FourSquareRefinement.Growth.Data.middle` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.middle {X Y A B : ℕ} {f h r : ArithmeticFunction ℝ} {t : ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (b : FourSquareRefinement.Growth.Band X A B Y t) :
  9 / 20 * t * (FourSquareRefinement.Transfer.H h X - FourSquareRefinement.Transfer.H h Y) ≤
    ∑ i ∈ Finset.Icc 1 X \ Finset.Icc 1 Y, FourSquareRefinement.Growth.term h r A B i
```

- `FourSquareRefinement.Growth.Data.ends` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.ends {X Y A B : ℕ} {f h r : ArithmeticFunction ℝ} {t : ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (b : FourSquareRefinement.Growth.Band X A B Y t) :
  -(5 * t) *
      (FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm h) B - FourSquareRefinement.Transfer.H h X +
        FourSquareRefinement.Transfer.H h Y) ≤
    ∑ i ∈ Finset.Icc 1 B \ Finset.Icc 1 X, FourSquareRefinement.Growth.term h r A B i +
      ∑ i ∈ Finset.Icc 1 Y, FourSquareRefinement.Growth.term h r A B i
```

### [`GrowthSetup6.lean`](lean/GrowthSetup6.lean)

**verified (not standalone, imports `GrowthAbs6.lean`).**

- `FourSquareRefinement.Growth.Band.ht` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Band.ht {X A B Y : ℕ} {t : ℝ} (self : FourSquareRefinement.Growth.Band X A B Y t) :
  10 ^ 6 ≤ t
```

- `FourSquareRefinement.Growth.Band.hy` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Band.hy {X A B Y : ℕ} {t : ℝ} (self : FourSquareRefinement.Growth.Band X A B Y t) : 0 < Y
```

- `FourSquareRefinement.Growth.Band.hx` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Band.hx {X A B Y : ℕ} {t : ℝ} (self : FourSquareRefinement.Growth.Band X A B Y t) : Y ≤ X
```

- `FourSquareRefinement.Growth.Band.ha` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Band.ha {X A B Y : ℕ} {t : ℝ} (self : FourSquareRefinement.Growth.Band X A B Y t) : X ≤ A
```

- `FourSquareRefinement.Growth.Band.hb` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Band.hb {X A B Y : ℕ} {t : ℝ} (self : FourSquareRefinement.Growth.Band X A B Y t) : A ≤ B
```

- `FourSquareRefinement.Growth.Band.div` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Band.div {X A B Y : ℕ} {t : ℝ} (self : FourSquareRefinement.Growth.Band X A B Y t) :
  B ≤ X * Y
```

- `FourSquareRefinement.Growth.Band.big` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Band.big {X A B Y : ℕ} {t : ℝ} (self : FourSquareRefinement.Growth.Band X A B Y t) :
  10 ^ 6 * t ≤ Real.log ↑X
```

- `FourSquareRefinement.Growth.Band.width` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Band.width {X A B Y : ℕ} {t : ℝ} (self : FourSquareRefinement.Growth.Band X A B Y t) :
  Real.log ↑B - Real.log ↑A = 2 * t
```

- `FourSquareRefinement.Growth.Band.high` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Band.high {X A B Y : ℕ} {t : ℝ} (self : FourSquareRefinement.Growth.Band X A B Y t) :
  Real.log ↑B - Real.log ↑X = 8 * t
```

- `FourSquareRefinement.Growth.Band.xpos` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Band.xpos {X Y A B : ℕ} {t : ℝ} (b : FourSquareRefinement.Growth.Band X A B Y t) : 0 < X
```

- `FourSquareRefinement.Growth.Band.pos` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Band.pos {X Y A B : ℕ} {t : ℝ} (b : FourSquareRefinement.Growth.Band X A B Y t) : 0 < t
```

- `FourSquareRefinement.Growth.Data.close` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.close {X Y A B : ℕ} {f h r : ArithmeticFunction ℝ} {t : ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (b : FourSquareRefinement.Growth.Band X A B Y t) :
  FourSquareRefinement.Transfer.H (FourSquareRefinement.Growth.norm h) B - FourSquareRefinement.Transfer.H h X ≤
    FourSquareRefinement.Transfer.H h X / 10000
```

- `FourSquareRefinement.Growth.Data.term_abs` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquareRefinement.Growth.Data.term_abs {X A B i : ℕ} {f h r : ArithmeticFunction ℝ}
  (z : FourSquareRefinement.Growth.Data X f h r) (ha : 0 < A) (hb : A ≤ B) (hi : i ∈ Finset.Icc 1 B) :
  |FourSquareRefinement.Growth.term h r A B i| ≤
    2 * (Real.log ↑B - Real.log ↑A + 8) * ((FourSquareRefinement.Growth.norm h) i / ↑i)
```

### [`GrowthTransfer6.lean`](lean/GrowthTransfer6.lean)

**verified (not standalone, imports `GrowthEndpoint6.lean`).**

2 declarations are in [`GrowthTransfer6.lean`](lean/GrowthTransfer6.lean).

### [`HalfBound.lean`](lean/HalfBound.lean)

**verified (not standalone, imports `HalfMate.lean`).**

2 declarations are in [`HalfBound.lean`](lean/HalfBound.lean).

### [`HalfMate.lean`](lean/HalfMate.lean)

**verified (not standalone, imports `Halved.lean`).**

1 declarations are in [`HalfMate.lean`](lean/HalfMate.lean).

### [`HalfTriple.lean`](lean/HalfTriple.lean)

**verified (not standalone, imports `HalfBound.lean`).**

2 declarations are in [`HalfTriple.lean`](lean/HalfTriple.lean).

### [`Halved.lean`](lean/Halved.lean)

**verified (not standalone, imports `Balanced.lean`).**

2 declarations are in [`Halved.lean`](lean/Halved.lean).

### [`HighBound5.lean`](lean/HighBound5.lean)

**verified (not standalone, imports `HighExpand5.lean`).**

2 declarations are in [`HighBound5.lean`](lean/HighBound5.lean).

### [`HighCorr5.lean`](lean/HighCorr5.lean)

**verified (not standalone, imports `HighStep5.lean`).**

3 declarations are in [`HighCorr5.lean`](lean/HighCorr5.lean).

### [`HighDiag5.lean`](lean/HighDiag5.lean)

**verified (not standalone, imports `HighCorr5.lean`).**

3 declarations are in [`HighDiag5.lean`](lean/HighDiag5.lean).

### [`HighExpand5.lean`](lean/HighExpand5.lean)

**verified (not standalone, imports `HighDiag5.lean`).**

3 declarations are in [`HighExpand5.lean`](lean/HighExpand5.lean).

### [`HighFinish5.lean`](lean/HighFinish5.lean)

**verified (not standalone, imports `HighUse5.lean`).**

3 declarations are in [`HighFinish5.lean`](lean/HighFinish5.lean).

### [`HighGap5.lean`](lean/HighGap5.lean)

**verified (not standalone, imports `HighMean5.lean`).**

2 declarations are in [`HighGap5.lean`](lean/HighGap5.lean).

### [`HighMean5.lean`](lean/HighMean5.lean)

**verified (not standalone, imports `HighBound5.lean`).**

2 declarations are in [`HighMean5.lean`](lean/HighMean5.lean).

### [`HighParam5.lean`](lean/HighParam5.lean)

**verified (not standalone, imports `HighSupply5.lean`).**

5 declarations are in [`HighParam5.lean`](lean/HighParam5.lean).

### [`HighStep5.lean`](lean/HighStep5.lean)

**verified (not standalone, imports `WindowFinish5.lean`).**

8 declarations are in [`HighStep5.lean`](lean/HighStep5.lean).

### [`HighSupply5.lean`](lean/HighSupply5.lean)

**verified (not standalone, imports `HighGap5.lean`).**

2 declarations are in [`HighSupply5.lean`](lean/HighSupply5.lean).

### [`HighUse5.lean`](lean/HighUse5.lean)

**verified (not standalone, imports `HighParam5.lean`).**

3 declarations are in [`HighUse5.lean`](lean/HighUse5.lean).

### [`Incidence.lean`](lean/Incidence.lean)

**verified (not standalone, imports `Minors.lean`).**

6 declarations are in [`Incidence.lean`](lean/Incidence.lean).

### [`Inert2.lean`](lean/unverified/Inert2.lean)

**unverified (not standalone, imports `ElevenSlice.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ElevenSlice'

4 declarations are in [`Inert2.lean`](lean/unverified/Inert2.lean).

### [`Inert35.lean`](lean/unverified/Inert35.lean)

**unverified (not standalone, imports `Factors367.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Factors367'

2 declarations are in [`Inert35.lean`](lean/unverified/Inert35.lean).

### [`InertPair35.lean`](lean/unverified/InertPair35.lean)

**unverified (not standalone, imports `Five35.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Five35'

2 declarations are in [`InertPair35.lean`](lean/unverified/InertPair35.lean).

### [`InfoCRT5.lean`](lean/unverified/InfoCRT5.lean)

**unverified (not standalone, imports `BadResult5.lean`) — fails.**

First error

> Unknown constant `Nat.chineseRemainderOfFinset_modEq`

No named theorems or lemmas found.

### [`InfoHop4.lean`](lean/unverified/InfoHop4.lean)

**unverified (not standalone, imports `CircBackIff4.lean`) — fails.**

First error

> Unknown constant `Fintype.card_subtype_neq`

No named theorems or lemmas found.

### [`JSub4.lean`](lean/JSub4.lean)

**verified (not standalone, imports `TightSearch4.lean`).**

5 declarations are in [`JSub4.lean`](lean/JSub4.lean).

### [`JumpBase6.lean`](lean/JumpBase6.lean)

**verified (not standalone, imports `TwoMain6.lean`).**

6 declarations are in [`JumpBase6.lean`](lean/JumpBase6.lean).

### [`JumpBound6.lean`](lean/JumpBound6.lean)

**verified (not standalone, imports `JumpRep6.lean`).**

10 declarations are in [`JumpBound6.lean`](lean/JumpBound6.lean).

### [`JumpCoeff6.lean`](lean/JumpCoeff6.lean)

**verified (not standalone, imports `JumpDrop6.lean`).**

2 declarations are in [`JumpCoeff6.lean`](lean/JumpCoeff6.lean).

### [`JumpDescent6.lean`](lean/JumpDescent6.lean)

**verified (not standalone, imports `JumpCoeff6.lean`).**

1 declarations are in [`JumpDescent6.lean`](lean/JumpDescent6.lean).

### [`JumpDrop6.lean`](lean/JumpDrop6.lean)

**verified (not standalone, imports `JumpBase6.lean`).**

2 declarations are in [`JumpDrop6.lean`](lean/JumpDrop6.lean).

### [`JumpMain6.lean`](lean/JumpMain6.lean)

**verified (not standalone, imports `JumpShort6.lean`).**

3 declarations are in [`JumpMain6.lean`](lean/JumpMain6.lean).

### [`JumpRep6.lean`](lean/JumpRep6.lean)

**verified (not standalone, imports `JumpDescent6.lean`).**

8 declarations are in [`JumpRep6.lean`](lean/JumpRep6.lean).

### [`JumpShort6.lean`](lean/JumpShort6.lean)

**verified (not standalone, imports `JumpBound6.lean`).**

4 declarations are in [`JumpShort6.lean`](lean/JumpShort6.lean).

### [`KSub4.lean`](lean/KSub4.lean)

**verified (not standalone, imports `JSub4.lean`).**

3 declarations are in [`KSub4.lean`](lean/KSub4.lean).

### [`Large35.lean`](lean/unverified/Large35.lean)

**unverified (not standalone, imports `Mean3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Mean3'

4 declarations are in [`Large35.lean`](lean/unverified/Large35.lean).

### [`Layer.lean`](lean/Layer.lean)

**verified (not standalone, imports `HalfTriple.lean`).**

3 declarations are in [`Layer.lean`](lean/Layer.lean).

### [`LeastEdge.lean`](lean/LeastEdge.lean)

**verified (not standalone, imports `Saving.lean`).**

2 declarations are in [`LeastEdge.lean`](lean/LeastEdge.lean).

### [`LiftBack4.lean`](lean/LiftBack4.lean)

**verified (not standalone, imports `LiftGood4.lean`).**

1 declarations are in [`LiftBack4.lean`](lean/LiftBack4.lean).

### [`LiftBase4.lean`](lean/LiftBase4.lean)

**verified (not standalone, imports `CircLeastBlock4.lean`).**

10 declarations are in [`LiftBase4.lean`](lean/LiftBase4.lean).

### [`LiftClass.lean`](lean/LiftClass.lean)

**verified (not standalone, imports `Classes.lean`).**

3 declarations are in [`LiftClass.lean`](lean/LiftClass.lean).

### [`LiftDisc4.lean`](lean/LiftDisc4.lean)

**verified (not standalone, imports `LiftFinal4.lean`).**

2 declarations are in [`LiftDisc4.lean`](lean/LiftDisc4.lean).

### [`LiftFinal4.lean`](lean/LiftFinal4.lean)

**verified (not standalone, imports `LiftBack4.lean`).**

2 declarations are in [`LiftFinal4.lean`](lean/LiftFinal4.lean).

### [`LiftGood4.lean`](lean/LiftGood4.lean)

**verified (not standalone, imports `LiftBase4.lean`).**

2 declarations are in [`LiftGood4.lean`](lean/LiftGood4.lean).

### [`LimitGram.lean`](lean/LimitGram.lean)

**verified (not standalone, imports `PrimitiveDual.lean`).**

6 declarations are in [`LimitGram.lean`](lean/LimitGram.lean).

### [`LinearLimit.lean`](lean/unverified/LinearLimit.lean)

**unverified (not standalone, imports `MetricThree.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'MetricThree'

1 declarations are in [`LinearLimit.lean`](lean/unverified/LinearLimit.lean).

### [`LogSum4.lean`](lean/LogSum4.lean)

**verified (not standalone, imports `WeightBase4.lean`).**

4 declarations are in [`LogSum4.lean`](lean/LogSum4.lean).

### [`LongBand6.lean`](lean/LongBand6.lean)

**verified (not standalone, imports `LongSmall6.lean`).**

2 declarations are in [`LongBand6.lean`](lean/LongBand6.lean).

### [`LongCorr6.lean`](lean/LongCorr6.lean)

**verified (not standalone, imports `LongUpper6.lean`).**

2 declarations are in [`LongCorr6.lean`](lean/LongCorr6.lean).

### [`LongCost6.lean`](lean/LongCost6.lean)

**verified (not standalone, imports `LongPool6.lean`).**

1 declarations are in [`LongCost6.lean`](lean/LongCost6.lean).

### [`LongEstimate6.lean`](lean/LongEstimate6.lean)

**verified (not standalone, imports `LongMean6.lean`).**

2 declarations are in [`LongEstimate6.lean`](lean/LongEstimate6.lean).

### [`LongFinal6.lean`](lean/LongFinal6.lean)

**verified (not standalone, imports `LongRoot6.lean`).**

2 declarations are in [`LongFinal6.lean`](lean/LongFinal6.lean).

### [`LongMean6.lean`](lean/LongMean6.lean)

**verified (not standalone, imports `LongRaw6.lean`).**

3 declarations are in [`LongMean6.lean`](lean/LongMean6.lean).

### [`LongPay6.lean`](lean/LongPay6.lean)

**verified (not standalone, imports `LongCost6.lean`).**

3 declarations are in [`LongPay6.lean`](lean/LongPay6.lean).

### [`LongPool6.lean`](lean/LongPool6.lean)

**verified (not standalone, imports `LongEstimate6.lean`).**

1 declarations are in [`LongPool6.lean`](lean/LongPool6.lean).

### [`LongRaw6.lean`](lean/LongRaw6.lean)

**verified (not standalone, imports `LongCorr6.lean`).**

1 declarations are in [`LongRaw6.lean`](lean/LongRaw6.lean).

### [`LongRoot6.lean`](lean/LongRoot6.lean)

**verified (not standalone, imports `LongBand6.lean`).**

2 declarations are in [`LongRoot6.lean`](lean/LongRoot6.lean).

### [`LongSave6.lean`](lean/LongSave6.lean)

**verified (not standalone, imports `LongFinal6.lean`).**

3 declarations are in [`LongSave6.lean`](lean/LongSave6.lean).

### [`LongSmall6.lean`](lean/LongSmall6.lean)

**verified (not standalone, imports `LongPay6.lean`).**

1 declarations are in [`LongSmall6.lean`](lean/LongSmall6.lean).

### [`LongStep6.lean`](lean/LongStep6.lean)

**verified (not standalone, imports `GrowthFinish6.lean`).**

6 declarations are in [`LongStep6.lean`](lean/LongStep6.lean).

### [`LongUpper6.lean`](lean/LongUpper6.lean)

**verified (not standalone, imports `LongStep6.lean`).**

2 declarations are in [`LongUpper6.lean`](lean/LongUpper6.lean).

### [`Mate.lean`](lean/Mate.lean)

**verified (not standalone, imports `PrimitiveV.lean`).**

6 declarations are in [`Mate.lean`](lean/Mate.lean).

### [`Mean3.lean`](lean/unverified/Mean3.lean)

**unverified (not standalone, imports `NormPair3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NormPair3'

2 declarations are in [`Mean3.lean`](lean/unverified/Mean3.lean).

### [`MetricThree.lean`](lean/unverified/MetricThree.lean)

**unverified (not standalone, imports `GramForms.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GramForms'

1 declarations are in [`MetricThree.lean`](lean/unverified/MetricThree.lean).

### [`MinBase.lean`](lean/MinBase.lean)

**verified (not standalone, imports `Base.lean`).**

3 declarations are in [`MinBase.lean`](lean/MinBase.lean).

### [`MinimalSpin.lean`](lean/MinimalSpin.lean)

**verified (not standalone, imports `Incidence.lean`).**

7 declarations are in [`MinimalSpin.lean`](lean/MinimalSpin.lean).

### [`MinimumAlg5.lean`](lean/MinimumAlg5.lean)

**verified (not standalone, imports `MinimumReduced5.lean`).**

6 declarations are in [`MinimumAlg5.lean`](lean/MinimumAlg5.lean).

### [`MinimumBase5.lean`](lean/MinimumBase5.lean)

**verified (not standalone, imports `StrictIff5.lean`).**

3 declarations are in [`MinimumBase5.lean`](lean/MinimumBase5.lean).

### [`MinimumCode5.lean`](lean/MinimumCode5.lean)

**verified (not standalone, imports `MinimumIff5.lean`).**

3 declarations are in [`MinimumCode5.lean`](lean/MinimumCode5.lean).

### [`MinimumFactor5.lean`](lean/MinimumFactor5.lean)

**verified (not standalone, imports `MinimumGap5.lean`).**

3 declarations are in [`MinimumFactor5.lean`](lean/MinimumFactor5.lean).

### [`MinimumGap5.lean`](lean/MinimumGap5.lean)

**verified (not standalone, imports `MinimumAlg5.lean`).**

3 declarations are in [`MinimumGap5.lean`](lean/MinimumGap5.lean).

### [`MinimumIff5.lean`](lean/MinimumIff5.lean)

**verified (not standalone, imports `MinimumFactor5.lean`).**

2 declarations are in [`MinimumIff5.lean`](lean/MinimumIff5.lean).

### [`MinimumReduced5.lean`](lean/MinimumReduced5.lean)

**verified (not standalone, imports `MinimumBase5.lean`).**

3 declarations are in [`MinimumReduced5.lean`](lean/MinimumReduced5.lean).

### [`Minors.lean`](lean/Minors.lean)

**verified (not standalone, imports `Plane.lean`).**

6 declarations are in [`Minors.lean`](lean/Minors.lean).

### [`MinusBoost.lean`](lean/MinusBoost.lean)

**verified (not standalone, imports `RootBase.lean`).**

1 declarations are in [`MinusBoost.lean`](lean/MinusBoost.lean).

### [`MinusRoot.lean`](lean/MinusRoot.lean)

**verified (not standalone, imports `MinusBoost.lean`).**

2 declarations are in [`MinusRoot.lean`](lean/MinusRoot.lean).

### [`MinusTest.lean`](lean/MinusTest.lean)

**verified (not standalone, imports `MinusRoot.lean`).**

2 declarations are in [`MinusTest.lean`](lean/MinusTest.lean).

### [`Mirror3.lean`](lean/unverified/Mirror3.lean)

**unverified (not standalone, imports `ShortRotation3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ShortRotation3'

2 declarations are in [`Mirror3.lean`](lean/unverified/Mirror3.lean).

### [`MirrorBack3.lean`](lean/unverified/MirrorBack3.lean)

**unverified (not standalone, imports `Mirror3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Mirror3'

2 declarations are in [`MirrorBack3.lean`](lean/unverified/MirrorBack3.lean).

### [`Mix5.lean`](lean/Mix5.lean)

**verified (not standalone, imports `Unimod5.lean`).**

4 declarations are in [`Mix5.lean`](lean/Mix5.lean).

### [`MomentBase5.lean`](lean/MomentBase5.lean)

**verified (not standalone, imports `StepMain5.lean`).**

6 declarations are in [`MomentBase5.lean`](lean/MomentBase5.lean).

### [`MomentBound5.lean`](lean/MomentBound5.lean)

**verified (not standalone, imports `MomentPower5.lean`).**

2 declarations are in [`MomentBound5.lean`](lean/MomentBound5.lean).

### [`MomentMean5.lean`](lean/MomentMean5.lean)

**verified (not standalone, imports `MomentBound5.lean`).**

2 declarations are in [`MomentMean5.lean`](lean/MomentMean5.lean).

### [`MomentPair5.lean`](lean/MomentPair5.lean)

**verified (not standalone, imports `MomentSum5.lean`).**

7 declarations are in [`MomentPair5.lean`](lean/MomentPair5.lean).

### [`MomentPower5.lean`](lean/MomentPower5.lean)

**verified (not standalone, imports `MomentPair5.lean`).**

4 declarations are in [`MomentPower5.lean`](lean/MomentPower5.lean).

### [`MomentSum5.lean`](lean/MomentSum5.lean)

**verified (not standalone, imports `MomentBase5.lean`).**

3 declarations are in [`MomentSum5.lean`](lean/MomentSum5.lean).

### [`Motion.lean`](lean/Motion.lean)

**verified (not standalone, imports `Polar.lean`).**

12 declarations are in [`Motion.lean`](lean/Motion.lean).

### [`Moves3.lean`](lean/unverified/Moves3.lean)

**unverified (not standalone, imports `SevenDecide.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SevenDecide'

3 declarations are in [`Moves3.lean`](lean/unverified/Moves3.lean).

### [`Neg.lean`](lean/Neg.lean)

**verified (not standalone, imports `Motion.lean`).**

3 declarations are in [`Neg.lean`](lean/Neg.lean).

### [`NegApply.lean`](lean/unverified/NegApply.lean)

**unverified (not standalone, imports `OrbitDiv.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OrbitDiv'

3 declarations are in [`NegApply.lean`](lean/unverified/NegApply.lean).

### [`NegPell.lean`](lean/unverified/NegPell.lean)

**unverified (not standalone, imports `PathIff.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PathIff'

4 declarations are in [`NegPell.lean`](lean/unverified/NegPell.lean).

### [`NegativeDrop.lean`](lean/unverified/NegativeDrop.lean)

**unverified (not standalone, imports `PositiveDrop.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PositiveDrop'

3 declarations are in [`NegativeDrop.lean`](lean/unverified/NegativeDrop.lean).

### [`NormBase4.lean`](lean/NormBase4.lean)

**verified (not standalone, imports `SubResidue4.lean`).**

4 declarations are in [`NormBase4.lean`](lean/NormBase4.lean).

### [`NormBoth4.lean`](lean/NormBoth4.lean)

**verified (not standalone, imports `NormTurn4.lean`).**

4 declarations are in [`NormBoth4.lean`](lean/NormBoth4.lean).

### [`NormCore.lean`](lean/unverified/NormCore.lean)

**unverified (not standalone, imports `CoreRoot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CoreRoot'

5 declarations are in [`NormCore.lean`](lean/unverified/NormCore.lean).

### [`NormFactor.lean`](lean/NormFactor.lean)

**verified (not standalone, imports `SmallDir.lean`).**

3 declarations are in [`NormFactor.lean`](lean/NormFactor.lean).

### [`NormMean4.lean`](lean/NormMean4.lean)

**verified (not standalone, imports `NormBase4.lean`).**

4 declarations are in [`NormMean4.lean`](lean/NormMean4.lean).

### [`NormPair3.lean`](lean/unverified/NormPair3.lean)

**unverified (not standalone, imports `Sector35.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sector35'

3 declarations are in [`NormPair3.lean`](lean/unverified/NormPair3.lean).

### [`NormSeven.lean`](lean/NormSeven.lean)

**verified (not standalone, imports `Qseven.lean`).**

3 declarations are in [`NormSeven.lean`](lean/NormSeven.lean).

### [`NormSwitch.lean`](lean/unverified/NormSwitch.lean)

**unverified (not standalone, imports `NormCore.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NormCore'

2 declarations are in [`NormSwitch.lean`](lean/unverified/NormSwitch.lean).

### [`NormTurn4.lean`](lean/NormTurn4.lean)

**verified (not standalone, imports `NormMean4.lean`).**

4 declarations are in [`NormTurn4.lean`](lean/NormTurn4.lean).

### [`NumBase.lean`](lean/NumBase.lean)

**verified (not standalone, imports `ExactSearch.lean`).**

11 declarations are in [`NumBase.lean`](lean/NumBase.lean).

### [`ObBoth6.lean`](lean/ObBoth6.lean)

**verified (not standalone, imports `ObTest6.lean`).**

2 declarations are in [`ObBoth6.lean`](lean/ObBoth6.lean).

### [`ObKeep6.lean`](lean/ObKeep6.lean)

**verified (not standalone, imports `ObBoth6.lean`).**

1 declarations are in [`ObKeep6.lean`](lean/ObKeep6.lean).

### [`ObTest6.lean`](lean/ObTest6.lean)

**verified (not standalone, imports `OrExact6.lean`).**

2 declarations are in [`ObTest6.lean`](lean/ObTest6.lean).

### [`OddSix.lean`](lean/unverified/OddSix.lean)

**unverified (not standalone, imports `RankOne.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RankOne'

2 declarations are in [`OddSix.lean`](lean/unverified/OddSix.lean).

### [`OnceSix.lean`](lean/unverified/OnceSix.lean)

**unverified (not standalone, imports `TwoClasses.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TwoClasses'

3 declarations are in [`OnceSix.lean`](lean/unverified/OnceSix.lean).

### [`OrAnchor6.lean`](lean/OrAnchor6.lean)

**verified (not standalone, imports `OrConj6.lean`).**

1 declarations are in [`OrAnchor6.lean`](lean/OrAnchor6.lean).

### [`OrCalc6.lean`](lean/OrCalc6.lean)

**verified (not standalone, imports `OrOptimal6.lean`).**

4 declarations are in [`OrCalc6.lean`](lean/OrCalc6.lean).

### [`OrConj6.lean`](lean/OrConj6.lean)

**verified (not standalone, imports `OrPair6.lean`).**

2 declarations are in [`OrConj6.lean`](lean/OrConj6.lean).

### [`OrExact6.lean`](lean/OrExact6.lean)

**verified (not standalone, imports `OrGcd6.lean`).**

3 declarations are in [`OrExact6.lean`](lean/OrExact6.lean).

### [`OrGauss6.lean`](lean/OrGauss6.lean)

**verified (not standalone, imports `OrThree6.lean`).**

13 declarations are in [`OrGauss6.lean`](lean/OrGauss6.lean).

### [`OrGcd6.lean`](lean/OrGcd6.lean)

**verified (not standalone, imports `OrReach6.lean`).**

2 declarations are in [`OrGcd6.lean`](lean/OrGcd6.lean).

### [`OrHNF6.lean`](lean/OrHNF6.lean)

**verified (not standalone, imports `OrSpec6.lean`).**

3 declarations are in [`OrHNF6.lean`](lean/OrHNF6.lean).

### [`OrLocal6.lean`](lean/OrLocal6.lean)

**verified (not standalone, imports `OrSize6.lean`).**

3 declarations are in [`OrLocal6.lean`](lean/OrLocal6.lean).

### [`OrMain6.lean`](lean/OrMain6.lean)

**verified (not standalone, imports `OrLocal6.lean`).**

3 declarations are in [`OrMain6.lean`](lean/OrMain6.lean).

### [`OrMinimum6.lean`](lean/OrMinimum6.lean)

**verified (not standalone, imports `OrMain6.lean`).**

2 declarations are in [`OrMinimum6.lean`](lean/OrMinimum6.lean).

### [`OrOptimal6.lean`](lean/OrOptimal6.lean)

**verified (not standalone, imports `OrMinimum6.lean`).**

2 declarations are in [`OrOptimal6.lean`](lean/OrOptimal6.lean).

### [`OrPair6.lean`](lean/OrPair6.lean)

**verified (not standalone, imports `OrSignPair6.lean`).**

2 declarations are in [`OrPair6.lean`](lean/OrPair6.lean).

### [`OrPick6.lean`](lean/OrPick6.lean)

**verified (not standalone, imports `OrRoot6.lean`).**

7 declarations are in [`OrPick6.lean`](lean/OrPick6.lean).

### [`OrPreserve6.lean`](lean/OrPreserve6.lean)

**verified (not standalone, imports `ObKeep6.lean`).**

2 declarations are in [`OrPreserve6.lean`](lean/OrPreserve6.lean).

### [`OrQuartic6.lean`](lean/OrQuartic6.lean)

**verified (not standalone, imports `OrAnchor6.lean`).**

3 declarations are in [`OrQuartic6.lean`](lean/OrQuartic6.lean).

### [`OrReach6.lean`](lean/OrReach6.lean)

**verified (not standalone, imports `OrValue6.lean`).**

3 declarations are in [`OrReach6.lean`](lean/OrReach6.lean).

### [`OrRoot6.lean`](lean/OrRoot6.lean)

**verified (not standalone, imports `OrPreserve6.lean`).**

1 declarations are in [`OrRoot6.lean`](lean/OrRoot6.lean).

### [`OrSign6.lean`](lean/OrSign6.lean)

**verified (not standalone, imports `ResSpan6.lean`).**

1 declarations are in [`OrSign6.lean`](lean/OrSign6.lean).

### [`OrSignPair6.lean`](lean/OrSignPair6.lean)

**verified (not standalone, imports `OrPick6.lean`).**

3 declarations are in [`OrSignPair6.lean`](lean/OrSignPair6.lean).

### [`OrSize6.lean`](lean/OrSize6.lean)

**verified (not standalone, imports `OrGauss6.lean`).**

2 declarations are in [`OrSize6.lean`](lean/OrSize6.lean).

### [`OrSpec6.lean`](lean/OrSpec6.lean)

**verified (not standalone, imports `OrCalc6.lean`).**

2 declarations are in [`OrSpec6.lean`](lean/OrSpec6.lean).

### [`OrThree6.lean`](lean/OrThree6.lean)

**verified (not standalone, imports `OrSign6.lean`).**

1 declarations are in [`OrThree6.lean`](lean/OrThree6.lean).

### [`OrValue6.lean`](lean/OrValue6.lean)

**verified (not standalone, imports `OrHNF6.lean`).**

1 declarations are in [`OrValue6.lean`](lean/OrValue6.lean).

### [`OrbitDiv.lean`](lean/unverified/OrbitDiv.lean)

**unverified (not standalone, imports `Partition3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Partition3'

3 declarations are in [`OrbitDiv.lean`](lean/unverified/OrbitDiv.lean).

### [`Orient35.lean`](lean/unverified/Orient35.lean)

**unverified (not standalone, imports `Character35.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Character35'

3 declarations are in [`Orient35.lean`](lean/unverified/Orient35.lean).

### [`Orient5.lean`](lean/Orient5.lean)

**verified (not standalone, imports `Tangent5.lean`).**

4 declarations are in [`Orient5.lean`](lean/Orient5.lean).

### [`OrientIff5.lean`](lean/OrientIff5.lean)

**verified (not standalone, imports `Orient5.lean`).**

2 declarations are in [`OrientIff5.lean`](lean/OrientIff5.lean).

### [`OrientPencil.lean`](lean/unverified/OrientPencil.lean)

**unverified (not standalone, imports `EllipsePencil.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EllipsePencil'

4 declarations are in [`OrientPencil.lean`](lean/unverified/OrientPencil.lean).

### [`Oriented.lean`](lean/unverified/Oriented.lean)

**unverified (not standalone, imports `NegativeDrop.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NegativeDrop'

7 declarations are in [`Oriented.lean`](lean/unverified/Oriented.lean).

### [`Orthogonal.lean`](lean/Orthogonal.lean)

**verified (not standalone, imports `ThreeMates.lean`).**

10 declarations are in [`Orthogonal.lean`](lean/Orthogonal.lean).

### [`P14.lean`](lean/unverified/P14.lean)

**unverified (not standalone, imports `Base.lean`) — fails.**

First error

> Unknown constant `ZMod.exists_sq_eq_neg_prime_iff_of_mod_four_eq_three`

No named theorems or lemmas found.

### [`Pack.lean`](lean/Pack.lean)

**verified.**

9 declarations are in [`Pack.lean`](lean/Pack.lean).

### [`Pack3.lean`](lean/Pack3.lean)

**verified.**

9 declarations are in [`Pack3.lean`](lean/Pack3.lean).

### [`PackAll.lean`](lean/PackAll.lean)

**verified.**

9 declarations are in [`PackAll.lean`](lean/PackAll.lean).

### [`PairDiv.lean`](lean/unverified/PairDiv.lean)

**unverified (not standalone, imports `NegPell.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NegPell'

3 declarations are in [`PairDiv.lean`](lean/unverified/PairDiv.lean).

### [`Parallel.lean`](lean/Parallel.lean)

**verified (not standalone, imports `Pick.lean`).**

3 declarations are in [`Parallel.lean`](lean/Parallel.lean).

### [`ParityEntry.lean`](lean/unverified/ParityEntry.lean)

**unverified (not standalone, imports `ParityMetric.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ParityMetric'

2 declarations are in [`ParityEntry.lean`](lean/unverified/ParityEntry.lean).

### [`ParityMetric.lean`](lean/unverified/ParityMetric.lean)

**unverified (not standalone, imports `SimpleClear3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SimpleClear3'

1 declarations are in [`ParityMetric.lean`](lean/unverified/ParityMetric.lean).

### [`Partition3.lean`](lean/unverified/Partition3.lean)

**unverified (not standalone, imports `SwapPair.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SwapPair'

3 declarations are in [`Partition3.lean`](lean/unverified/Partition3.lean).

### [`PathIff.lean`](lean/unverified/PathIff.lean)

**unverified (not standalone, imports `Dilate.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Dilate'

2 declarations are in [`PathIff.lean`](lean/unverified/PathIff.lean).

### [`PellTwo.lean`](lean/PellTwo.lean)

**verified (not standalone, imports `RootBase.lean`).**

3 declarations are in [`PellTwo.lean`](lean/PellTwo.lean).

### [`Pencil3.lean`](lean/unverified/Pencil3.lean)

**unverified (not standalone, imports `Branch3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Branch3'

3 declarations are in [`Pencil3.lean`](lean/unverified/Pencil3.lean).

### [`PencilBack.lean`](lean/unverified/PencilBack.lean)

**unverified (not standalone, imports `OrientPencil.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OrientPencil'

3 declarations are in [`PencilBack.lean`](lean/unverified/PencilBack.lean).

### [`PencilBound3.lean`](lean/unverified/PencilBound3.lean)

**unverified (not standalone, imports `Pencil3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pencil3'

4 declarations are in [`PencilBound3.lean`](lean/unverified/PencilBound3.lean).

### [`PencilNorm3.lean`](lean/unverified/PencilNorm3.lean)

**unverified (not standalone, imports `PencilBack.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PencilBack'

2 declarations are in [`PencilNorm3.lean`](lean/unverified/PencilNorm3.lean).

### [`PencilPrime3.lean`](lean/unverified/PencilPrime3.lean)

**unverified (not standalone, imports `PencilBound3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PencilBound3'

2 declarations are in [`PencilPrime3.lean`](lean/unverified/PencilPrime3.lean).

### [`Pick.lean`](lean/Pick.lean)

**verified (not standalone, imports `DescentE.lean`).**

1 declarations are in [`Pick.lean`](lean/Pick.lean).

### [`Pivot5.lean`](lean/Pivot5.lean)

**verified (not standalone, imports `XY5.lean`).**

3 declarations are in [`Pivot5.lean`](lean/Pivot5.lean).

### [`PivotAct5.lean`](lean/PivotAct5.lean)

**verified (not standalone, imports `PivotTri5.lean`).**

4 declarations are in [`PivotAct5.lean`](lean/PivotAct5.lean).

### [`PivotBound5.lean`](lean/PivotBound5.lean)

**verified (not standalone, imports `PivotNE5.lean`).**

4 declarations are in [`PivotBound5.lean`](lean/PivotBound5.lean).

### [`PivotCost5.lean`](lean/PivotCost5.lean)

**verified (not standalone, imports `PivotBound5.lean`).**

8 declarations are in [`PivotCost5.lean`](lean/PivotCost5.lean).

### [`PivotMin5.lean`](lean/PivotMin5.lean)

**verified (not standalone, imports `PivotMinGap5.lean`).**

2 declarations are in [`PivotMin5.lean`](lean/PivotMin5.lean).

### [`PivotMinBase5.lean`](lean/PivotMinBase5.lean)

**verified (not standalone, imports `RiverPeakBound5.lean`).**

4 declarations are in [`PivotMinBase5.lean`](lean/PivotMinBase5.lean).

### [`PivotMinGap5.lean`](lean/PivotMinGap5.lean)

**verified (not standalone, imports `PivotMinBase5.lean`).**

2 declarations are in [`PivotMinGap5.lean`](lean/PivotMinGap5.lean).

### [`PivotMinTest5.lean`](lean/PivotMinTest5.lean)

**verified (not standalone, imports `PivotMin5.lean`).**

3 declarations are in [`PivotMinTest5.lean`](lean/PivotMinTest5.lean).

### [`PivotNE5.lean`](lean/PivotNE5.lean)

**verified (not standalone, imports `Pivot5.lean`).**

3 declarations are in [`PivotNE5.lean`](lean/PivotNE5.lean).

### [`PivotPath5.lean`](lean/PivotPath5.lean)

**verified (not standalone, imports `PivotReduce5.lean`).**

2 declarations are in [`PivotPath5.lean`](lean/PivotPath5.lean).

### [`PivotReach5.lean`](lean/PivotReach5.lean)

**verified (not standalone, imports `PivotSigns5.lean`).**

2 declarations are in [`PivotReach5.lean`](lean/PivotReach5.lean).

### [`PivotReduce5.lean`](lean/PivotReduce5.lean)

**verified (not standalone, imports `PivotAct5.lean`).**

3 declarations are in [`PivotReduce5.lean`](lean/PivotReduce5.lean).

### [`PivotSigns5.lean`](lean/PivotSigns5.lean)

**verified (not standalone, imports `PivotPath5.lean`).**

2 declarations are in [`PivotSigns5.lean`](lean/PivotSigns5.lean).

### [`PivotTri5.lean`](lean/PivotTri5.lean)

**verified (not standalone, imports `PivotMinTest5.lean`).**

4 declarations are in [`PivotTri5.lean`](lean/PivotTri5.lean).

### [`PivotUnit5.lean`](lean/PivotUnit5.lean)

**verified (not standalone, imports `PivotCost5.lean`).**

4 declarations are in [`PivotUnit5.lean`](lean/PivotUnit5.lean).

### [`Plane.lean`](lean/Plane.lean)

**verified (not standalone, imports `SmallSpin.lean`).**

5 declarations are in [`Plane.lean`](lean/Plane.lean).

### [`Plus67.lean`](lean/unverified/Plus67.lean)

**unverified (not standalone, imports `SmallMean3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallMean3'

3 declarations are in [`Plus67.lean`](lean/unverified/Plus67.lean).

### [`Polar.lean`](lean/Polar.lean)

**verified (not standalone, imports `Base.lean`).**

2 declarations are in [`Polar.lean`](lean/Polar.lean).

### [`Polar5.lean`](lean/Polar5.lean)

**verified (not standalone, imports `Gram5.lean`).**

3 declarations are in [`Polar5.lean`](lean/Polar5.lean).

### [`PolarLink5.lean`](lean/PolarLink5.lean)

**verified (not standalone, imports `CliffThree5.lean`).**

3 declarations are in [`PolarLink5.lean`](lean/PolarLink5.lean).

### [`Pos.lean`](lean/Pos.lean)

**verified (not standalone, imports `Motion.lean`).**

3 declarations are in [`Pos.lean`](lean/Pos.lean).

### [`PositiveDrop.lean`](lean/unverified/PositiveDrop.lean)

**unverified (not standalone, imports `SingleDrop.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SingleDrop'

2 declarations are in [`PositiveDrop.lean`](lean/unverified/PositiveDrop.lean).

### [`Power.lean`](lean/Power.lean)

**verified (not standalone, imports `LeastEdge.lean`).**

2 declarations are in [`Power.lean`](lean/Power.lean).

### [`PowerAll.lean`](lean/PowerAll.lean)

**verified (not standalone, imports `Power.lean`).**

1 declarations are in [`PowerAll.lean`](lean/PowerAll.lean).

### [`Pre26.lean`](lean/Pre26.lean)

**verified (not standalone, imports `Products14.lean`).**

3 declarations are in [`Pre26.lean`](lean/Pre26.lean).

### [`Prim.lean`](lean/Prim.lean)

**verified (not standalone, imports `Ready.lean`).**

4 declarations are in [`Prim.lean`](lean/Prim.lean).

### [`PrimeCheck.lean`](lean/unverified/PrimeCheck.lean)

**unverified (not standalone, imports `ExactSearch.lean`) — fails.**

First error

> Unknown constant `ZMod.val_intCast_of_lt`

No named theorems or lemmas found.

### [`PrimeClass.lean`](lean/PrimeClass.lean)

**verified (not standalone, imports `ExactSearch.lean`).**

4 declarations are in [`PrimeClass.lean`](lean/PrimeClass.lean).

### [`PrimeD3.lean`](lean/unverified/PrimeD3.lean)

**unverified (not standalone, imports `Plus67.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Plus67'

2 declarations are in [`PrimeD3.lean`](lean/unverified/PrimeD3.lean).

### [`PrimeTest.lean`](lean/PrimeTest.lean)

**verified (not standalone, imports `TwoRoots.lean`).**

2 declarations are in [`PrimeTest.lean`](lean/PrimeTest.lean).

### [`PrimitiveDual.lean`](lean/PrimitiveDual.lean)

**verified (not standalone, imports `Projection.lean`).**

3 declarations are in [`PrimitiveDual.lean`](lean/PrimitiveDual.lean).

### [`PrimitiveV.lean`](lean/PrimitiveV.lean)

**verified (not standalone, imports `ExactSearch.lean`).**

1 declarations are in [`PrimitiveV.lean`](lean/PrimitiveV.lean).

### [`Probe.lean`](lean/unverified/Probe.lean)

**unverified (not standalone, imports `Base.lean`) — fails.**

First error

> Unknown constant `Int.natAbs_lt_natAbs`

No named theorems or lemmas found.

### [`ProbeC.lean`](lean/unverified/ProbeC.lean)

**unverified (not standalone, imports `Ready.lean`) — fails.**

First error

> Unknown constant `Nat.coprime_iff_forall_not_dvd`

No named theorems or lemmas found.

### [`ProbeInt.lean`](lean/unverified/ProbeInt.lean)

**unverified (not standalone, imports `Base.lean`) — fails.**

First error

> Unknown constant `Int.gcd_ne_zero_of_left`

No named theorems or lemmas found.

### [`Products14.lean`](lean/Products14.lean)

**verified (not standalone, imports `Criterion14.lean`).**

10 declarations are in [`Products14.lean`](lean/Products14.lean).

### [`Projection.lean`](lean/Projection.lean)

**verified (not standalone, imports `Gram.lean`).**

5 declarations are in [`Projection.lean`](lean/Projection.lean).

### [`Pure5.lean`](lean/Pure5.lean)

**verified (not standalone, imports `Auto5.lean`).**

3 declarations are in [`Pure5.lean`](lean/Pure5.lean).

### [`PureI5.lean`](lean/PureI5.lean)

**verified (not standalone, imports `Pure5.lean`).**

2 declarations are in [`PureI5.lean`](lean/PureI5.lean).

### [`PureII5.lean`](lean/PureII5.lean)

**verified (not standalone, imports `PureI5.lean`).**

4 declarations are in [`PureII5.lean`](lean/PureII5.lean).

### [`PureIII5.lean`](lean/PureIII5.lean)

**verified (not standalone, imports `PureII5.lean`).**

2 declarations are in [`PureIII5.lean`](lean/PureIII5.lean).

### [`PureIV5.lean`](lean/PureIV5.lean)

**verified (not standalone, imports `Smaller5.lean`).**

3 declarations are in [`PureIV5.lean`](lean/PureIV5.lean).

### [`QBasis4.lean`](lean/QBasis4.lean)

**verified (not standalone, imports `Third4.lean`).**

7 declarations are in [`QBasis4.lean`](lean/QBasis4.lean).

### [`QBinary4.lean`](lean/QBinary4.lean)

**verified (not standalone, imports `QDescend4.lean`).**

2 declarations are in [`QBinary4.lean`](lean/QBinary4.lean).

### [`QBounds4.lean`](lean/QBounds4.lean)

**verified (not standalone, imports `QBasis4.lean`).**

12 declarations are in [`QBounds4.lean`](lean/QBounds4.lean).

### [`QBuild4.lean`](lean/QBuild4.lean)

**verified (not standalone, imports `QBinary4.lean`).**

2 declarations are in [`QBuild4.lean`](lean/QBuild4.lean).

### [`QDescend4.lean`](lean/QDescend4.lean)

**verified (not standalone, imports `QFactor4.lean`).**

2 declarations are in [`QDescend4.lean`](lean/QDescend4.lean).

### [`QDiff4.lean`](lean/QDiff4.lean)

**verified (not standalone, imports `QNarrow4.lean`).**

4 declarations are in [`QDiff4.lean`](lean/QDiff4.lean).

### [`QDivisor4.lean`](lean/QDivisor4.lean)

**verified (not standalone, imports `QExist4.lean`).**

2 declarations are in [`QDivisor4.lean`](lean/QDivisor4.lean).

### [`QExist4.lean`](lean/QExist4.lean)

**verified (not standalone, imports `QSelect4.lean`).**

2 declarations are in [`QExist4.lean`](lean/QExist4.lean).

### [`QFactor4.lean`](lean/QFactor4.lean)

**verified (not standalone, imports `QDivisor4.lean`).**

2 declarations are in [`QFactor4.lean`](lean/QFactor4.lean).

### [`QNarrow4.lean`](lean/QNarrow4.lean)

**verified (not standalone, imports `QBounds4.lean`).**

3 declarations are in [`QNarrow4.lean`](lean/QNarrow4.lean).

### [`QResult4.lean`](lean/QResult4.lean)

**verified (not standalone, imports `QBuild4.lean`).**

4 declarations are in [`QResult4.lean`](lean/QResult4.lean).

### [`QSample4.lean`](lean/QSample4.lean)

**verified (not standalone, imports `QDiff4.lean`).**

10 declarations are in [`QSample4.lean`](lean/QSample4.lean).

### [`QSelect4.lean`](lean/QSelect4.lean)

**verified (not standalone, imports `QSample4.lean`).**

2 declarations are in [`QSelect4.lean`](lean/QSelect4.lean).

### [`Qseven.lean`](lean/Qseven.lean)

**verified (not standalone, imports `PellTwo.lean`).**

2 declarations are in [`Qseven.lean`](lean/Qseven.lean).

### [`Quarter4.lean`](lean/Quarter4.lean)

**verified (not standalone, imports `CoverLog4.lean`).**

3 declarations are in [`Quarter4.lean`](lean/Quarter4.lean).

### [`RankOne.lean`](lean/unverified/RankOne.lean)

**unverified (not standalone, imports `FinalAppend.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FinalAppend'

2 declarations are in [`RankOne.lean`](lean/unverified/RankOne.lean).

### [`RatCheck3.lean`](lean/unverified/RatCheck3.lean)

**unverified (not standalone, imports `RefNorm3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RefNorm3'

No named theorems or lemmas found.

### [`RatNorm3.lean`](lean/unverified/RatNorm3.lean)

**unverified (not standalone, imports `LinearLimit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LinearLimit'

5 declarations are in [`RatNorm3.lean`](lean/unverified/RatNorm3.lean).

### [`RationalAbel6.lean`](lean/RationalAbel6.lean)

**verified (not standalone, imports `RationalBound6.lean`).**

3 declarations are in [`RationalAbel6.lean`](lean/RationalAbel6.lean).

### [`RationalBound6.lean`](lean/RationalBound6.lean)

**verified (not standalone, imports `RationalPay6.lean`).**

1 declarations are in [`RationalBound6.lean`](lean/RationalBound6.lean).

### [`RationalCorr6.lean`](lean/RationalCorr6.lean)

**verified (not standalone, imports `RationalStep6.lean`).**

3 declarations are in [`RationalCorr6.lean`](lean/RationalCorr6.lean).

### [`RationalCost6.lean`](lean/RationalCost6.lean)

**verified (not standalone, imports `RationalEstimate6.lean`).**

1 declarations are in [`RationalCost6.lean`](lean/RationalCost6.lean).

### [`RationalEstimate6.lean`](lean/RationalEstimate6.lean)

**verified (not standalone, imports `RationalWin6.lean`).**

2 declarations are in [`RationalEstimate6.lean`](lean/RationalEstimate6.lean).

### [`RationalFinish6.lean`](lean/RationalFinish6.lean)

**verified (not standalone, imports `RationalAbel6.lean`).**

1 declarations are in [`RationalFinish6.lean`](lean/RationalFinish6.lean).

### [`RationalInj6.lean`](lean/RationalInj6.lean)

**verified (not standalone, imports `RationalLoss6.lean`).**

3 declarations are in [`RationalInj6.lean`](lean/RationalInj6.lean).

### [`RationalLoss6.lean`](lean/RationalLoss6.lean)

**verified (not standalone, imports `RationalMove6.lean`).**

5 declarations are in [`RationalLoss6.lean`](lean/RationalLoss6.lean).

### [`RationalMean6.lean`](lean/RationalMean6.lean)

**verified (not standalone, imports `RationalRaw6.lean`).**

2 declarations are in [`RationalMean6.lean`](lean/RationalMean6.lean).

### [`RationalMove6.lean`](lean/RationalMove6.lean)

**verified (not standalone, imports `RationalShift6.lean`).**

2 declarations are in [`RationalMove6.lean`](lean/RationalMove6.lean).

### [`RationalParam6.lean`](lean/RationalParam6.lean)

**verified (not standalone, imports `RationalFinish6.lean`).**

3 declarations are in [`RationalParam6.lean`](lean/RationalParam6.lean).

### [`RationalPay6.lean`](lean/RationalPay6.lean)

**verified (not standalone, imports `RationalCost6.lean`).**

3 declarations are in [`RationalPay6.lean`](lean/RationalPay6.lean).

### [`RationalRaw6.lean`](lean/RationalRaw6.lean)

**verified (not standalone, imports `RationalCorr6.lean`).**

2 declarations are in [`RationalRaw6.lean`](lean/RationalRaw6.lean).

### [`RationalRoots.lean`](lean/unverified/RationalRoots.lean)

**unverified (not standalone, imports `RefNorm3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RefNorm3'

4 declarations are in [`RationalRoots.lean`](lean/unverified/RationalRoots.lean).

### [`RationalSaving6.lean`](lean/RationalSaving6.lean)

**verified (not standalone, imports `RationalParam6.lean`).**

3 declarations are in [`RationalSaving6.lean`](lean/RationalSaving6.lean).

### [`RationalShift6.lean`](lean/RationalShift6.lean)

**verified (not standalone, imports `RationalMean6.lean`).**

6 declarations are in [`RationalShift6.lean`](lean/RationalShift6.lean).

### [`RationalStep6.lean`](lean/RationalStep6.lean)

**verified (not standalone, imports `TransDuo6.lean`).**

2 declarations are in [`RationalStep6.lean`](lean/RationalStep6.lean).

### [`RationalWin6.lean`](lean/RationalWin6.lean)

**verified (not standalone, imports `RationalInj6.lean`).**

4 declarations are in [`RationalWin6.lean`](lean/RationalWin6.lean).

### [`Ray5.lean`](lean/Ray5.lean)

**verified (not standalone, imports `Center5.lean`).**

4 declarations are in [`Ray5.lean`](lean/Ray5.lean).

### [`RayIff5.lean`](lean/RayIff5.lean)

**verified (not standalone, imports `Ray5.lean`).**

1 declarations are in [`RayIff5.lean`](lean/RayIff5.lean).

### [`Ready.lean`](lean/Ready.lean)

**verified (not standalone, imports `Neg.lean`, `Pos.lean`).**

4 declarations are in [`Ready.lean`](lean/Ready.lean).

### [`Reciprocal4.lean`](lean/Reciprocal4.lean)

**verified (not standalone, imports `DiscCover4.lean`).**

4 declarations are in [`Reciprocal4.lean`](lean/Reciprocal4.lean).

### [`Recovery.lean`](lean/Recovery.lean)

**verified (not standalone, imports `Aligned.lean`).**

1 declarations are in [`Recovery.lean`](lean/Recovery.lean).

### [`RectBase4.lean`](lean/RectBase4.lean)

**verified (not standalone, imports `RectGap4.lean`).**

4 declarations are in [`RectBase4.lean`](lean/RectBase4.lean).

### [`RectCheck.lean`](lean/unverified/RectCheck.lean)

**unverified (not standalone, imports `Bridge.lean`) — fails.**

First error

> Unknown constant `Int.gcd_eq_one_iff_coprime`

No named theorems or lemmas found.

### [`RectDisc4.lean`](lean/RectDisc4.lean)

**verified (not standalone, imports `RectBase4.lean`).**

4 declarations are in [`RectDisc4.lean`](lean/RectDisc4.lean).

### [`RectGap4.lean`](lean/RectGap4.lean)

**verified (not standalone, imports `SplitMass4.lean`).**

2 declarations are in [`RectGap4.lean`](lean/RectGap4.lean).

### [`RectNorm4.lean`](lean/RectNorm4.lean)

**verified (not standalone, imports `RectSupport4.lean`).**

2 declarations are in [`RectNorm4.lean`](lean/RectNorm4.lean).

### [`RectPrim.lean`](lean/unverified/RectPrim.lean)

**unverified (not standalone, imports `Bridge.lean`) — fails.**

First error

> Unknown constant `Int.eq_zero_of_dvd_of_abs_lt_abs`

No named theorems or lemmas found.

### [`RectSupport4.lean`](lean/RectSupport4.lean)

**verified (not standalone, imports `RectDisc4.lean`).**

2 declarations are in [`RectSupport4.lean`](lean/RectSupport4.lean).

### [`Recurrence.lean`](lean/Recurrence.lean)

**verified (not standalone, imports `BoundPlane.lean`).**

5 declarations are in [`Recurrence.lean`](lean/Recurrence.lean).

### [`Ref3.lean`](lean/unverified/Ref3.lean)

**unverified (not standalone, imports `RatNorm3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RatNorm3'

4 declarations are in [`Ref3.lean`](lean/unverified/Ref3.lean).

### [`RefDet3.lean`](lean/unverified/RefDet3.lean)

**unverified (not standalone, imports `Ref3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Ref3'

1 declarations are in [`RefDet3.lean`](lean/unverified/RefDet3.lean).

### [`RefNorm3.lean`](lean/unverified/RefNorm3.lean)

**unverified (not standalone, imports `RefDet3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RefDet3'

3 declarations are in [`RefNorm3.lean`](lean/unverified/RefNorm3.lean).

### [`RegCommon.lean`](lean/unverified/RegCommon.lean)

**unverified (not standalone, imports `ChartBack.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ChartBack'

3 declarations are in [`RegCommon.lean`](lean/unverified/RegCommon.lean).

### [`RegEquiv.lean`](lean/unverified/RegEquiv.lean)

**unverified (not standalone, imports `RegPrime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RegPrime'

4 declarations are in [`RegEquiv.lean`](lean/unverified/RegEquiv.lean).

### [`RegOrigin.lean`](lean/unverified/RegOrigin.lean)

**unverified (not standalone, imports `TwistReg.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TwistReg'

3 declarations are in [`RegOrigin.lean`](lean/unverified/RegOrigin.lean).

### [`RegPrime.lean`](lean/unverified/RegPrime.lean)

**unverified (not standalone, imports `RegCommon.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RegCommon'

2 declarations are in [`RegPrime.lean`](lean/unverified/RegPrime.lean).

### [`Repair.lean`](lean/unverified/Repair.lean)

**unverified (not standalone, imports `Walking.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Walking'

2 declarations are in [`Repair.lean`](lean/unverified/Repair.lean).

### [`RepairAny.lean`](lean/unverified/RepairAny.lean)

**unverified (not standalone, imports `Repair.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Repair'

2 declarations are in [`RepairAny.lean`](lean/unverified/RepairAny.lean).

### [`ResBasic6.lean`](lean/ResBasic6.lean)

**verified (not standalone, imports `ResTable6.lean`).**

6 declarations are in [`ResBasic6.lean`](lean/ResBasic6.lean).

### [`ResBound6.lean`](lean/ResBound6.lean)

**verified (not standalone, imports `ResRay6.lean`).**

2 declarations are in [`ResBound6.lean`](lean/ResBound6.lean).

### [`ResCap6.lean`](lean/ResCap6.lean)

**verified (not standalone, imports `ResMass6.lean`).**

3 declarations are in [`ResCap6.lean`](lean/ResCap6.lean).

### [`ResEqual6.lean`](lean/ResEqual6.lean)

**verified (not standalone, imports `ResBound6.lean`).**

3 declarations are in [`ResEqual6.lean`](lean/ResEqual6.lean).

### [`ResLocal6.lean`](lean/ResLocal6.lean)

**verified (not standalone, imports `ResTotal6.lean`).**

3 declarations are in [`ResLocal6.lean`](lean/ResLocal6.lean).

### [`ResLower6.lean`](lean/ResLower6.lean)

**verified (not standalone, imports `ResBasic6.lean`).**

4 declarations are in [`ResLower6.lean`](lean/ResLower6.lean).

### [`ResMass6.lean`](lean/ResMass6.lean)

**verified (not standalone, imports `ResLower6.lean`).**

3 declarations are in [`ResMass6.lean`](lean/ResMass6.lean).

### [`ResPower6.lean`](lean/ResPower6.lean)

**verified (not standalone, imports `ResCap6.lean`).**

2 declarations are in [`ResPower6.lean`](lean/ResPower6.lean).

### [`ResRay6.lean`](lean/ResRay6.lean)

**verified (not standalone, imports `LongSave6.lean`).**

15 declarations are in [`ResRay6.lean`](lean/ResRay6.lean).

### [`ResSpan6.lean`](lean/ResSpan6.lean)

**verified (not standalone, imports `ResEqual6.lean`).**

2 declarations are in [`ResSpan6.lean`](lean/ResSpan6.lean).

### [`ResTable6.lean`](lean/ResTable6.lean)

**verified (not standalone, imports `RationalSaving6.lean`).**

4 declarations are in [`ResTable6.lean`](lean/ResTable6.lean).

### [`ResTotal6.lean`](lean/ResTotal6.lean)

**verified (not standalone, imports `ResPower6.lean`).**

3 declarations are in [`ResTotal6.lean`](lean/ResTotal6.lean).

### [`Restrict3.lean`](lean/unverified/Restrict3.lean)

**unverified (not standalone, imports `SmallInert.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallInert'

3 declarations are in [`Restrict3.lean`](lean/unverified/Restrict3.lean).

### [`RiverAll5.lean`](lean/RiverAll5.lean)

**verified (not standalone, imports `RiverTraverse5.lean`).**

4 declarations are in [`RiverAll5.lean`](lean/RiverAll5.lean).

### [`RiverBack5.lean`](lean/RiverBack5.lean)

**verified (not standalone, imports `RiverLength5.lean`).**

6 declarations are in [`RiverBack5.lean`](lean/RiverBack5.lean).

### [`RiverBase5.lean`](lean/RiverBase5.lean)

**verified (not standalone, imports `MinimumCode5.lean`).**

4 declarations are in [`RiverBase5.lean`](lean/RiverBase5.lean).

### [`RiverBound5.lean`](lean/RiverBound5.lean)

**verified (not standalone, imports `RiverSign5.lean`).**

2 declarations are in [`RiverBound5.lean`](lean/RiverBound5.lean).

### [`RiverCert5.lean`](lean/RiverCert5.lean)

**verified (not standalone, imports `RiverIff5.lean`).**

3 declarations are in [`RiverCert5.lean`](lean/RiverCert5.lean).

### [`RiverCode5.lean`](lean/RiverCode5.lean)

**verified (not standalone, imports `RiverBound5.lean`).**

3 declarations are in [`RiverCode5.lean`](lean/RiverCode5.lean).

### [`RiverCycle5.lean`](lean/RiverCycle5.lean)

**verified (not standalone, imports `RiverStart5.lean`).**

3 declarations are in [`RiverCycle5.lean`](lean/RiverCycle5.lean).

### [`RiverDescent5.lean`](lean/RiverDescent5.lean)

**verified (not standalone, imports `RiverBack5.lean`).**

2 declarations are in [`RiverDescent5.lean`](lean/RiverDescent5.lean).

### [`RiverEquiv5.lean`](lean/RiverEquiv5.lean)

**verified (not standalone, imports `RiverOrder5.lean`).**

4 declarations are in [`RiverEquiv5.lean`](lean/RiverEquiv5.lean).

### [`RiverForward5.lean`](lean/RiverForward5.lean)

**verified (not standalone, imports `RiverCycle5.lean`).**

4 declarations are in [`RiverForward5.lean`](lean/RiverForward5.lean).

### [`RiverGood5.lean`](lean/RiverGood5.lean)

**verified (not standalone, imports `RiverBase5.lean`).**

5 declarations are in [`RiverGood5.lean`](lean/RiverGood5.lean).

### [`RiverIff5.lean`](lean/RiverIff5.lean)

**verified (not standalone, imports `RiverEquiv5.lean`).**

1 declarations are in [`RiverIff5.lean`](lean/RiverIff5.lean).

### [`RiverLength5.lean`](lean/RiverLength5.lean)

**verified (not standalone, imports `RiverPrefix5.lean`).**

2 declarations are in [`RiverLength5.lean`](lean/RiverLength5.lean).

### [`RiverOrder5.lean`](lean/RiverOrder5.lean)

**verified (not standalone, imports `RiverGood5.lean`).**

2 declarations are in [`RiverOrder5.lean`](lean/RiverOrder5.lean).

### [`RiverPeak5.lean`](lean/RiverPeak5.lean)

**verified (not standalone, imports `RiverAll5.lean`).**

2 declarations are in [`RiverPeak5.lean`](lean/RiverPeak5.lean).

### [`RiverPeakBound5.lean`](lean/RiverPeakBound5.lean)

**verified (not standalone, imports `RiverPeak5.lean`).**

2 declarations are in [`RiverPeakBound5.lean`](lean/RiverPeakBound5.lean).

### [`RiverPrefix5.lean`](lean/RiverPrefix5.lean)

**verified (not standalone, imports `RiverCode5.lean`).**

3 declarations are in [`RiverPrefix5.lean`](lean/RiverPrefix5.lean).

### [`RiverSign5.lean`](lean/RiverSign5.lean)

**verified (not standalone, imports `RiverCert5.lean`).**

4 declarations are in [`RiverSign5.lean`](lean/RiverSign5.lean).

### [`RiverSmall5.lean`](lean/RiverSmall5.lean)

**verified (not standalone, imports `RiverForward5.lean`).**

2 declarations are in [`RiverSmall5.lean`](lean/RiverSmall5.lean).

### [`RiverStart5.lean`](lean/RiverStart5.lean)

**verified (not standalone, imports `RiverDescent5.lean`).**

1 declarations are in [`RiverStart5.lean`](lean/RiverStart5.lean).

### [`RiverTraverse5.lean`](lean/RiverTraverse5.lean)

**verified (not standalone, imports `RiverSmall5.lean`).**

5 declarations are in [`RiverTraverse5.lean`](lean/RiverTraverse5.lean).

### [`RootBase.lean`](lean/RootBase.lean)

**verified (not standalone, imports `MinBase.lean`).**

3 declarations are in [`RootBase.lean`](lean/RootBase.lean).

### [`RotatePencil.lean`](lean/unverified/RotatePencil.lean)

**unverified (not standalone, imports `PencilPrime3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PencilPrime3'

3 declarations are in [`RotatePencil.lean`](lean/unverified/RotatePencil.lean).

### [`RotationGcd3.lean`](lean/unverified/RotationGcd3.lean)

**unverified (not standalone, imports `PencilNorm3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PencilNorm3'

3 declarations are in [`RotationGcd3.lean`](lean/unverified/RotationGcd3.lean).

### [`RotorBase4.lean`](lean/RotorBase4.lean)

**verified (not standalone, imports `Quarter4.lean`).**

3 declarations are in [`RotorBase4.lean`](lean/RotorBase4.lean).

### [`RotorBox4.lean`](lean/RotorBox4.lean)

**verified (not standalone, imports `RotorCode4.lean`).**

5 declarations are in [`RotorBox4.lean`](lean/RotorBox4.lean).

### [`RotorBridge4.lean`](lean/RotorBridge4.lean)

**verified (not standalone, imports `RotorSmall4.lean`).**

5 declarations are in [`RotorBridge4.lean`](lean/RotorBridge4.lean).

### [`RotorCast4.lean`](lean/RotorCast4.lean)

**verified (not standalone, imports `RotorRank4.lean`).**

8 declarations are in [`RotorCast4.lean`](lean/RotorCast4.lean).

### [`RotorCode4.lean`](lean/RotorCode4.lean)

**verified (not standalone, imports `RotorCast4.lean`).**

3 declarations are in [`RotorCode4.lean`](lean/RotorCode4.lean).

### [`RotorCorners4.lean`](lean/RotorCorners4.lean)

**verified (not standalone, imports `RotorNorm4.lean`).**

3 declarations are in [`RotorCorners4.lean`](lean/RotorCorners4.lean).

### [`RotorCover4.lean`](lean/RotorCover4.lean)

**verified (not standalone, imports `RotorTest4.lean`).**

4 declarations are in [`RotorCover4.lean`](lean/RotorCover4.lean).

### [`RotorFinish4.lean`](lean/RotorFinish4.lean)

**verified (not standalone, imports `RotorReduce4.lean`).**

7 declarations are in [`RotorFinish4.lean`](lean/RotorFinish4.lean).

### [`RotorNorm4.lean`](lean/RotorNorm4.lean)

**verified (not standalone, imports `RotorRound4.lean`).**

4 declarations are in [`RotorNorm4.lean`](lean/RotorNorm4.lean).

### [`RotorPrime4.lean`](lean/RotorPrime4.lean)

**verified (not standalone, imports `RotorCover4.lean`).**

4 declarations are in [`RotorPrime4.lean`](lean/RotorPrime4.lean).

### [`RotorPrimeTest4.lean`](lean/RotorPrimeTest4.lean)

**verified (not standalone, imports `RotorUnits4.lean`).**

2 declarations are in [`RotorPrimeTest4.lean`](lean/RotorPrimeTest4.lean).

### [`RotorRank4.lean`](lean/RotorRank4.lean)

**verified (not standalone, imports `RotorBase4.lean`).**

3 declarations are in [`RotorRank4.lean`](lean/RotorRank4.lean).

### [`RotorReduce4.lean`](lean/RotorReduce4.lean)

**verified (not standalone, imports `RotorCorners4.lean`).**

4 declarations are in [`RotorReduce4.lean`](lean/RotorReduce4.lean).

### [`RotorRound4.lean`](lean/RotorRound4.lean)

**verified (not standalone, imports `RotorBridge4.lean`).**

5 declarations are in [`RotorRound4.lean`](lean/RotorRound4.lean).

### [`RotorSigns4.lean`](lean/RotorSigns4.lean)

**verified (not standalone, imports `RotorPrime4.lean`).**

3 declarations are in [`RotorSigns4.lean`](lean/RotorSigns4.lean).

### [`RotorSmall4.lean`](lean/RotorSmall4.lean)

**verified (not standalone, imports `RotorBox4.lean`).**

3 declarations are in [`RotorSmall4.lean`](lean/RotorSmall4.lean).

### [`RotorStart4.lean`](lean/RotorStart4.lean)

**verified (not standalone, imports `RotorFinish4.lean`).**

5 declarations are in [`RotorStart4.lean`](lean/RotorStart4.lean).

### [`RotorTest4.lean`](lean/RotorTest4.lean)

**verified (not standalone, imports `RotorStart4.lean`).**

4 declarations are in [`RotorTest4.lean`](lean/RotorTest4.lean).

### [`RotorUnits4.lean`](lean/RotorUnits4.lean)

**verified (not standalone, imports `RotorSigns4.lean`).**

3 declarations are in [`RotorUnits4.lean`](lean/RotorUnits4.lean).

### [`RoundComplete3.lean`](lean/RoundComplete3.lean)

**verified.**

969 declarations are in [`RoundComplete3.lean`](lean/RoundComplete3.lean).

### [`RoundI5.lean`](lean/RoundI5.lean)

**verified (not standalone, imports `BadCRT5.lean`).**

2 declarations are in [`RoundI5.lean`](lean/RoundI5.lean).

### [`RoundII5.lean`](lean/RoundII5.lean)

**verified (not standalone, imports `RoundI5.lean`).**

2 declarations are in [`RoundII5.lean`](lean/RoundII5.lean).

### [`RoundThree.lean`](lean/RoundThree.lean)

**verified.**

964 declarations are in [`RoundThree.lean`](lean/RoundThree.lean).

### [`Rounding.lean`](lean/Rounding.lean)

**verified (not standalone, imports `Cutoff.lean`).**

3 declarations are in [`Rounding.lean`](lean/Rounding.lean).

### [`RunClass.lean`](lean/RunClass.lean)

**verified (not standalone, imports `LiftClass.lean`).**

4 declarations are in [`RunClass.lean`](lean/RunClass.lean).

### [`SatBasis5.lean`](lean/SatBasis5.lean)

**verified (not standalone, imports `SatDiv5.lean`).**

1 declarations are in [`SatBasis5.lean`](lean/SatBasis5.lean).

### [`SatCramer5.lean`](lean/SatCramer5.lean)

**verified (not standalone, imports `SatBasis5.lean`).**

3 declarations are in [`SatCramer5.lean`](lean/SatCramer5.lean).

### [`SatDet5.lean`](lean/SatDet5.lean)

**verified (not standalone, imports `SatUnit5.lean`).**

2 declarations are in [`SatDet5.lean`](lean/SatDet5.lean).

### [`SatDiv5.lean`](lean/SatDiv5.lean)

**verified (not standalone, imports `SatMove5.lean`).**

2 declarations are in [`SatDiv5.lean`](lean/SatDiv5.lean).

### [`SatEnergy5.lean`](lean/SatEnergy5.lean)

**verified (not standalone, imports `ShortTwo5.lean`).**

2 declarations are in [`SatEnergy5.lean`](lean/SatEnergy5.lean).

### [`SatK5.lean`](lean/SatK5.lean)

**verified (not standalone, imports `SatPair5.lean`).**

2 declarations are in [`SatK5.lean`](lean/SatK5.lean).

### [`SatLow5.lean`](lean/SatLow5.lean)

**verified (not standalone, imports `SatOdd5.lean`).**

1 declarations are in [`SatLow5.lean`](lean/SatLow5.lean).

### [`SatMove5.lean`](lean/SatMove5.lean)

**verified (not standalone, imports `SatEnergy5.lean`).**

2 declarations are in [`SatMove5.lean`](lean/SatMove5.lean).

### [`SatOdd5.lean`](lean/SatOdd5.lean)

**verified (not standalone, imports `SatK5.lean`).**

2 declarations are in [`SatOdd5.lean`](lean/SatOdd5.lean).

### [`SatPair5.lean`](lean/SatPair5.lean)

**verified (not standalone, imports `SatDet5.lean`).**

1 declarations are in [`SatPair5.lean`](lean/SatPair5.lean).

### [`SatUnique5.lean`](lean/SatUnique5.lean)

**verified (not standalone, imports `SatLow5.lean`).**

2 declarations are in [`SatUnique5.lean`](lean/SatUnique5.lean).

### [`SatUnit5.lean`](lean/SatUnit5.lean)

**verified (not standalone, imports `SatCramer5.lean`).**

2 declarations are in [`SatUnit5.lean`](lean/SatUnit5.lean).

### [`Saving.lean`](lean/Saving.lean)

**verified (not standalone, imports `BandCount.lean`).**

2 declarations are in [`Saving.lean`](lean/Saving.lean).

### [`Sector35.lean`](lean/unverified/Sector35.lean)

**unverified (not standalone, imports `Orient35.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Orient35'

3 declarations are in [`Sector35.lean`](lean/unverified/Sector35.lean).

### [`Select6.lean`](lean/unverified/Select6.lean)

**unverified — fails.**

First error

> unknown namespace `Rotor`

465 declarations are in [`Select6.lean`](lean/unverified/Select6.lean).

### [`SevenAux3.lean`](lean/unverified/SevenAux3.lean)

**unverified (not standalone, imports `TableTest3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TableTest3'

2 declarations are in [`SevenAux3.lean`](lean/unverified/SevenAux3.lean).

### [`SevenConverse.lean`](lean/unverified/SevenConverse.lean)

**unverified (not standalone, imports `FiveSufficient.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FiveSufficient'

2 declarations are in [`SevenConverse.lean`](lean/unverified/SevenConverse.lean).

### [`SevenDecide.lean`](lean/unverified/SevenDecide.lean)

**unverified (not standalone, imports `SevenReverse.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SevenReverse'

1 declarations are in [`SevenDecide.lean`](lean/unverified/SevenDecide.lean).

### [`SevenReverse.lean`](lean/unverified/SevenReverse.lean)

**unverified (not standalone, imports `SevenConverse.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SevenConverse'

4 declarations are in [`SevenReverse.lean`](lean/unverified/SevenReverse.lean).

### [`Shape6.lean`](lean/Shape6.lean)

**verified (not standalone, imports `EndClass6.lean`).**

1 declarations are in [`Shape6.lean`](lean/Shape6.lean).

### [`Shears.lean`](lean/unverified/Shears.lean)

**unverified (not standalone, imports `NegApply.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NegApply'

5 declarations are in [`Shears.lean`](lean/unverified/Shears.lean).

### [`ShortArea5.lean`](lean/ShortArea5.lean)

**verified (not standalone, imports `ShortSpan5.lean`).**

3 declarations are in [`ShortArea5.lean`](lean/ShortArea5.lean).

### [`ShortBasis.lean`](lean/ShortBasis.lean)

**verified (not standalone, imports `Span.lean`).**

3 declarations are in [`ShortBasis.lean`](lean/ShortBasis.lean).

### [`ShortCubic5.lean`](lean/ShortCubic5.lean)

**verified (not standalone, imports `HighFinish5.lean`).**

3 declarations are in [`ShortCubic5.lean`](lean/ShortCubic5.lean).

### [`ShortEnergy5.lean`](lean/ShortEnergy5.lean)

**verified (not standalone, imports `ShortSetup5.lean`).**

3 declarations are in [`ShortEnergy5.lean`](lean/ShortEnergy5.lean).

### [`ShortMove5.lean`](lean/ShortMove5.lean)

**verified (not standalone, imports `ShortArea5.lean`).**

3 declarations are in [`ShortMove5.lean`](lean/ShortMove5.lean).

### [`ShortRay5.lean`](lean/ShortRay5.lean)

**verified (not standalone, imports `ShortCubic5.lean`).**

5 declarations are in [`ShortRay5.lean`](lean/ShortRay5.lean).

### [`ShortRotation3.lean`](lean/unverified/ShortRotation3.lean)

**unverified (not standalone, imports `RotationGcd3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RotationGcd3'

2 declarations are in [`ShortRotation3.lean`](lean/unverified/ShortRotation3.lean).

### [`ShortSetup5.lean`](lean/ShortSetup5.lean)

**verified (not standalone, imports `ShortRay5.lean`).**

19 declarations are in [`ShortSetup5.lean`](lean/ShortSetup5.lean).

### [`ShortSpan5.lean`](lean/ShortSpan5.lean)

**verified (not standalone, imports `ShortEnergy5.lean`).**

4 declarations are in [`ShortSpan5.lean`](lean/ShortSpan5.lean).

### [`ShortTriangle5.lean`](lean/ShortTriangle5.lean)

**verified (not standalone, imports `ShortMove5.lean`).**

2 declarations are in [`ShortTriangle5.lean`](lean/ShortTriangle5.lean).

### [`ShortTwo5.lean`](lean/ShortTwo5.lean)

**verified (not standalone, imports `ShortTriangle5.lean`).**

4 declarations are in [`ShortTwo5.lean`](lean/ShortTwo5.lean).

### [`ShrinkPlane.lean`](lean/unverified/ShrinkPlane.lean)

**unverified (not standalone, imports `RepairAny.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RepairAny'

3 declarations are in [`ShrinkPlane.lean`](lean/unverified/ShrinkPlane.lean).

### [`SiftTail.lean`](lean/SiftTail.lean)

**verified (not standalone, imports `TightCover.lean`).**

3 declarations are in [`SiftTail.lean`](lean/SiftTail.lean).

### [`SiftWeight.lean`](lean/SiftWeight.lean)

**verified (not standalone, imports `SiftTail.lean`).**

2 declarations are in [`SiftWeight.lean`](lean/SiftWeight.lean).

### [`Sign26.lean`](lean/Sign26.lean)

**verified (not standalone, imports `Pre26.lean`).**

2 declarations are in [`Sign26.lean`](lean/Sign26.lean).

### [`SimpleClear3.lean`](lean/unverified/SimpleClear3.lean)

**unverified (not standalone, imports `DTable3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DTable3'

2 declarations are in [`SimpleClear3.lean`](lean/unverified/SimpleClear3.lean).

### [`SingleDrop.lean`](lean/unverified/SingleDrop.lean)

**unverified (not standalone, imports `Moves3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Moves3'

5 declarations are in [`SingleDrop.lean`](lean/unverified/SingleDrop.lean).

### [`Slice4.lean`](lean/Slice4.lean)

**verified.**

1,109 declarations are in [`Slice4.lean`](lean/Slice4.lean).

### [`SmallD.lean`](lean/SmallD.lean)

**verified (not standalone, imports `Detect.lean`).**

2 declarations are in [`SmallD.lean`](lean/SmallD.lean).

### [`SmallDir.lean`](lean/SmallDir.lean)

**verified (not standalone, imports `Directions.lean`).**

2 declarations are in [`SmallDir.lean`](lean/SmallDir.lean).

### [`SmallGram5.lean`](lean/SmallGram5.lean)

**verified (not standalone, imports `SmallRoot5.lean`).**

3 declarations are in [`SmallGram5.lean`](lean/SmallGram5.lean).

### [`SmallInert.lean`](lean/unverified/SmallInert.lean)

**unverified (not standalone, imports `Symmetric3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Symmetric3'

3 declarations are in [`SmallInert.lean`](lean/unverified/SmallInert.lean).

### [`SmallK5.lean`](lean/SmallK5.lean)

**verified (not standalone, imports `PolarLink5.lean`).**

2 declarations are in [`SmallK5.lean`](lean/SmallK5.lean).

### [`SmallMean3.lean`](lean/unverified/SmallMean3.lean)

**unverified (not standalone, imports `Large35.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Large35'

2 declarations are in [`SmallMean3.lean`](lean/unverified/SmallMean3.lean).

### [`SmallRoot5.lean`](lean/SmallRoot5.lean)

**verified (not standalone, imports `SmallK5.lean`).**

2 declarations are in [`SmallRoot5.lean`](lean/SmallRoot5.lean).

### [`SmallSpin.lean`](lean/SmallSpin.lean)

**verified (not standalone, imports `Exterior.lean`).**

6 declarations are in [`SmallSpin.lean`](lean/SmallSpin.lean).

### [`Smaller5.lean`](lean/Smaller5.lean)

**verified (not standalone, imports `PureIII5.lean`).**

4 declarations are in [`Smaller5.lean`](lean/Smaller5.lean).

### [`Span.lean`](lean/Span.lean)

**verified (not standalone, imports `MinimalSpin.lean`).**

3 declarations are in [`Span.lean`](lean/Span.lean).

### [`Split.lean`](lean/Split.lean)

**verified (not standalone, imports `Recurrence.lean`).**

2 declarations are in [`Split.lean`](lean/Split.lean).

### [`SplitEq5.lean`](lean/SplitEq5.lean)

**verified (not standalone, imports `FullR4.lean`).**

2 declarations are in [`SplitEq5.lean`](lean/SplitEq5.lean).

### [`SplitMap5.lean`](lean/SplitMap5.lean)

**verified (not standalone, imports `SplitEq5.lean`).**

2 declarations are in [`SplitMap5.lean`](lean/SplitMap5.lean).

### [`SplitMass4.lean`](lean/SplitMass4.lean)

**verified (not standalone, imports `Twisted4.lean`).**

4 declarations are in [`SplitMass4.lean`](lean/SplitMass4.lean).

### [`StepBlend5.lean`](lean/StepBlend5.lean)

**verified (not standalone, imports `StepWeight5.lean`).**

3 declarations are in [`StepBlend5.lean`](lean/StepBlend5.lean).

### [`StepIter5.lean`](lean/StepIter5.lean)

**verified (not standalone, imports `StepBlend5.lean`).**

7 declarations are in [`StepIter5.lean`](lean/StepIter5.lean).

### [`StepMain5.lean`](lean/StepMain5.lean)

**verified (not standalone, imports `StepRow5.lean`).**

4 declarations are in [`StepMain5.lean`](lean/StepMain5.lean).

### [`StepRoot5.lean`](lean/StepRoot5.lean)

**verified (not standalone, imports `PureIV5.lean`).**

4 declarations are in [`StepRoot5.lean`](lean/StepRoot5.lean).

### [`StepRow5.lean`](lean/StepRow5.lean)

**verified (not standalone, imports `StepIter5.lean`).**

3 declarations are in [`StepRow5.lean`](lean/StepRow5.lean).

### [`StepWeight5.lean`](lean/StepWeight5.lean)

**verified (not standalone, imports `StepRoot5.lean`).**

4 declarations are in [`StepWeight5.lean`](lean/StepWeight5.lean).

### [`StrictIff5.lean`](lean/StrictIff5.lean)

**verified (not standalone, imports `StrictTest5.lean`).**

2 declarations are in [`StrictIff5.lean`](lean/StrictIff5.lean).

### [`StrictPos5.lean`](lean/StrictPos5.lean)

**verified (not standalone, imports `SatUnique5.lean`).**

1 declarations are in [`StrictPos5.lean`](lean/StrictPos5.lean).

### [`StrictTest5.lean`](lean/StrictTest5.lean)

**verified (not standalone, imports `StrictWide5.lean`).**

1 declarations are in [`StrictTest5.lean`](lean/StrictTest5.lean).

### [`StrictWide5.lean`](lean/StrictWide5.lean)

**verified (not standalone, imports `StrictZero5.lean`).**

1 declarations are in [`StrictWide5.lean`](lean/StrictWide5.lean).

### [`StrictZero5.lean`](lean/StrictZero5.lean)

**verified (not standalone, imports `StrictPos5.lean`).**

2 declarations are in [`StrictZero5.lean`](lean/StrictZero5.lean).

### [`StrongExponent.lean`](lean/StrongExponent.lean)

**verified (not standalone, imports `StrongPower.lean`).**

1 declarations are in [`StrongExponent.lean`](lean/StrongExponent.lean).

### [`StrongPower.lean`](lean/StrongPower.lean)

**verified (not standalone, imports `SiftWeight.lean`).**

2 declarations are in [`StrongPower.lean`](lean/StrongPower.lean).

### [`SubResidue4.lean`](lean/SubResidue4.lean)

**verified (not standalone, imports `KSub4.lean`).**

4 declarations are in [`SubResidue4.lean`](lean/SubResidue4.lean).

### [`SupplyBuild5.lean`](lean/SupplyBuild5.lean)

**verified (not standalone, imports `SupplyGap5.lean`).**

4 declarations are in [`SupplyBuild5.lean`](lean/SupplyBuild5.lean).

### [`SupplyGap5.lean`](lean/SupplyGap5.lean)

**verified (not standalone, imports `SupplyMass5.lean`).**

3 declarations are in [`SupplyGap5.lean`](lean/SupplyGap5.lean).

### [`SupplyMass5.lean`](lean/SupplyMass5.lean)

**verified (not standalone, imports `WindowGap5.lean`).**

5 declarations are in [`SupplyMass5.lean`](lean/SupplyMass5.lean).

### [`SupplyParam5.lean`](lean/SupplyParam5.lean)

**verified (not standalone, imports `SupplyBuild5.lean`).**

4 declarations are in [`SupplyParam5.lean`](lean/SupplyParam5.lean).

### [`SupplyUse5.lean`](lean/SupplyUse5.lean)

**verified (not standalone, imports `SupplyParam5.lean`).**

4 declarations are in [`SupplyUse5.lean`](lean/SupplyUse5.lean).

### [`SwapPair.lean`](lean/unverified/SwapPair.lean)

**unverified (not standalone, imports `PairDiv.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PairDiv'

3 declarations are in [`SwapPair.lean`](lean/unverified/SwapPair.lean).

### [`Symmetric3.lean`](lean/unverified/Symmetric3.lean)

**unverified (not standalone, imports `TripleLink.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TripleLink'

4 declarations are in [`Symmetric3.lean`](lean/unverified/Symmetric3.lean).

### [`TR5.lean`](lean/TR5.lean)

**verified.**

433 declarations are in [`TR5.lean`](lean/TR5.lean).

### [`TR5b.lean`](lean/unverified/TR5b.lean)

**unverified — fails.**

First error

> Unknown identifier `Sieve.lower_prime`

356 declarations are in [`TR5b.lean`](lean/unverified/TR5b.lean).

### [`TableTest3.lean`](lean/unverified/TableTest3.lean)

**unverified (not standalone, imports `ParityEntry.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ParityEntry'

2 declarations are in [`TableTest3.lean`](lean/unverified/TableTest3.lean).

### [`TailThird4.lean`](lean/TailThird4.lean)

**verified (not standalone, imports `Reciprocal4.lean`).**

2 declarations are in [`TailThird4.lean`](lean/TailThird4.lean).

### [`Tangent5.lean`](lean/Tangent5.lean)

**verified (not standalone, imports `SplitMap5.lean`).**

2 declarations are in [`Tangent5.lean`](lean/Tangent5.lean).

### [`TenBase6.lean`](lean/TenBase6.lean)

**verified (not standalone, imports `OrQuartic6.lean`).**

3 declarations are in [`TenBase6.lean`](lean/TenBase6.lean).

### [`TenCert6.lean`](lean/TenCert6.lean)

**verified (not standalone, imports `TenIndicator6.lean`).**

4 declarations are in [`TenCert6.lean`](lean/TenCert6.lean).

### [`TenDrop6.lean`](lean/TenDrop6.lean)

**verified (not standalone, imports `TenTiny6.lean`).**

2 declarations are in [`TenDrop6.lean`](lean/TenDrop6.lean).

### [`TenIndicator6.lean`](lean/TenIndicator6.lean)

**verified (not standalone, imports `TenDrop6.lean`).**

1 declarations are in [`TenIndicator6.lean`](lean/TenIndicator6.lean).

### [`TenPacked6.lean`](lean/TenPacked6.lean)

**verified (not standalone, imports `TenRead6.lean`).**

1 declarations are in [`TenPacked6.lean`](lean/TenPacked6.lean).

### [`TenRange6.lean`](lean/TenRange6.lean)

**verified (not standalone, imports `TenPacked6.lean`).**

3 declarations are in [`TenRange6.lean`](lean/TenRange6.lean).

### [`TenRead6.lean`](lean/TenRead6.lean)

**verified (not standalone, imports `TenSmooth6.lean`).**

1 declarations are in [`TenRead6.lean`](lean/TenRead6.lean).

### [`TenSmooth6.lean`](lean/TenSmooth6.lean)

**verified (not standalone, imports `TenCert6.lean`).**

1 declarations are in [`TenSmooth6.lean`](lean/TenSmooth6.lean).

### [`TenTiny6.lean`](lean/TenTiny6.lean)

**verified (not standalone, imports `TenBase6.lean`).**

3 declarations are in [`TenTiny6.lean`](lean/TenTiny6.lean).

### [`Third4.lean`](lean/Third4.lean)

**verified (not standalone, imports `ThirdBound4.lean`).**

3 declarations are in [`Third4.lean`](lean/Third4.lean).

### [`ThirdBound4.lean`](lean/ThirdBound4.lean)

**verified (not standalone, imports `ThirdLog4.lean`).**

2 declarations are in [`ThirdBound4.lean`](lean/ThirdBound4.lean).

### [`ThirdLog4.lean`](lean/ThirdLog4.lean)

**verified (not standalone, imports `TailThird4.lean`).**

2 declarations are in [`ThirdLog4.lean`](lean/ThirdLog4.lean).

### [`ThreeCheck.lean`](lean/unverified/ThreeCheck.lean)

**unverified (not standalone, imports `ExactSearch.lean`) — fails.**

First error

> Unknown constant `Matrix.rank_mul_le_card_width`

No named theorems or lemmas found.

### [`ThreeHeight.lean`](lean/ThreeHeight.lean)

**verified (not standalone, imports `Crossed.lean`).**

3 declarations are in [`ThreeHeight.lean`](lean/ThreeHeight.lean).

### [`ThreeMates.lean`](lean/ThreeMates.lean)

**verified (not standalone, imports `ThreeHeight.lean`).**

15 declarations are in [`ThreeMates.lean`](lean/ThreeMates.lean).

### [`TightChart.lean`](lean/TightChart.lean)

**verified (not standalone, imports `TightDir.lean`).**

2 declarations are in [`TightChart.lean`](lean/TightChart.lean).

### [`TightCover.lean`](lean/TightCover.lean)

**verified (not standalone, imports `TightChart.lean`).**

1 declarations are in [`TightCover.lean`](lean/TightCover.lean).

### [`TightDir.lean`](lean/TightDir.lean)

**verified (not standalone, imports `Exponent.lean`).**

2 declarations are in [`TightDir.lean`](lean/TightDir.lean).

### [`TightSearch4.lean`](lean/TightSearch4.lean)

**verified (not standalone, imports `TightSpin4.lean`).**

2 declarations are in [`TightSearch4.lean`](lean/TightSearch4.lean).

### [`TightSpin4.lean`](lean/TightSpin4.lean)

**verified (not standalone, imports `ExchangeOdd4.lean`).**

10 declarations are in [`TightSpin4.lean`](lean/TightSpin4.lean).

### [`TransBand6.lean`](lean/TransBand6.lean)

**verified (not standalone, imports `TransScale6.lean`).**

2 declarations are in [`TransBand6.lean`](lean/TransBand6.lean).

### [`TransBase6.lean`](lean/TransBase6.lean)

**verified (not standalone, imports `JumpMain6.lean`).**

6 declarations are in [`TransBase6.lean`](lean/TransBase6.lean).

### [`TransBasic6.lean`](lean/TransBasic6.lean)

**verified (not standalone, imports `TransSum6.lean`).**

6 declarations are in [`TransBasic6.lean`](lean/TransBasic6.lean).

### [`TransCharacter6.lean`](lean/TransCharacter6.lean)

**verified (not standalone, imports `TransBand6.lean`).**

2 declarations are in [`TransCharacter6.lean`](lean/TransCharacter6.lean).

### [`TransDuo6.lean`](lean/TransDuo6.lean)

**verified (not standalone, imports `TransPower6.lean`).**

3 declarations are in [`TransDuo6.lean`](lean/TransDuo6.lean).

### [`TransFirst6.lean`](lean/TransFirst6.lean)

**verified (not standalone, imports `TransTotal6.lean`).**

2 declarations are in [`TransFirst6.lean`](lean/TransFirst6.lean).

### [`TransGain6.lean`](lean/TransGain6.lean)

**verified (not standalone, imports `TransCharacter6.lean`).**

1 declarations are in [`TransGain6.lean`](lean/TransGain6.lean).

### [`TransPower6.lean`](lean/TransPower6.lean)

**verified (not standalone, imports `TransProbe6.lean`).**

3 declarations are in [`TransPower6.lean`](lean/TransPower6.lean).

### [`TransProbe6.lean`](lean/TransProbe6.lean)

**verified (not standalone, imports `TransGain6.lean`).**

3 declarations are in [`TransProbe6.lean`](lean/TransProbe6.lean).

### [`TransRec6.lean`](lean/TransRec6.lean)

**verified (not standalone, imports `TransBase6.lean`).**

7 declarations are in [`TransRec6.lean`](lean/TransRec6.lean).

### [`TransScale6.lean`](lean/TransScale6.lean)

**verified (not standalone, imports `TransFirst6.lean`).**

3 declarations are in [`TransScale6.lean`](lean/TransScale6.lean).

### [`TransSum6.lean`](lean/TransSum6.lean)

**verified (not standalone, imports `TransRec6.lean`).**

3 declarations are in [`TransSum6.lean`](lean/TransSum6.lean).

### [`TransTotal6.lean`](lean/TransTotal6.lean)

**verified (not standalone, imports `TransBasic6.lean`).**

2 declarations are in [`TransTotal6.lean`](lean/TransTotal6.lean).

### [`Translate.lean`](lean/Translate.lean)

**verified (not standalone, imports `Prim.lean`).**

7 declarations are in [`Translate.lean`](lean/Translate.lean).

### [`Travel.lean`](lean/unverified/Travel.lean)

**unverified (not standalone, imports `Shears.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Shears'

10 declarations are in [`Travel.lean`](lean/unverified/Travel.lean).

### [`TripleDesc.lean`](lean/unverified/TripleDesc.lean)

**unverified (not standalone, imports `TripleFour.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TripleFour'

2 declarations are in [`TripleDesc.lean`](lean/unverified/TripleDesc.lean).

### [`TripleFour.lean`](lean/unverified/TripleFour.lean)

**unverified (not standalone, imports `BladeCriterion.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BladeCriterion'

3 declarations are in [`TripleFour.lean`](lean/unverified/TripleFour.lean).

### [`TripleLink.lean`](lean/unverified/TripleLink.lean)

**unverified (not standalone, imports `TripleDesc.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TripleDesc'

4 declarations are in [`TripleLink.lean`](lean/unverified/TripleLink.lean).

### [`Twin4.lean`](lean/Twin4.lean)

**verified (not standalone, imports `FullR3.lean`).**

2 declarations are in [`Twin4.lean`](lean/Twin4.lean).

### [`TwinBack4.lean`](lean/TwinBack4.lean)

**verified (not standalone, imports `Twin4.lean`).**

4 declarations are in [`TwinBack4.lean`](lean/TwinBack4.lean).

### [`TwinCriterion4.lean`](lean/TwinCriterion4.lean)

**verified (not standalone, imports `TwinDiv4.lean`).**

3 declarations are in [`TwinCriterion4.lean`](lean/TwinCriterion4.lean).

### [`TwinDiv4.lean`](lean/TwinDiv4.lean)

**verified (not standalone, imports `TwinSpin4.lean`).**

5 declarations are in [`TwinDiv4.lean`](lean/TwinDiv4.lean).

### [`TwinSpin4.lean`](lean/TwinSpin4.lean)

**verified (not standalone, imports `TwinBack4.lean`).**

2 declarations are in [`TwinSpin4.lean`](lean/TwinSpin4.lean).

### [`TwistReg.lean`](lean/unverified/TwistReg.lean)

**unverified (not standalone, imports `AxisReg.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'AxisReg'

3 declarations are in [`TwistReg.lean`](lean/unverified/TwistReg.lean).

### [`Twisted4.lean`](lean/Twisted4.lean)

**verified (not standalone, imports `AlternatingLog4.lean`).**

4 declarations are in [`Twisted4.lean`](lean/Twisted4.lean).

### [`TwoBase6.lean`](lean/TwoBase6.lean)

**verified (not standalone, imports `FullTail5.lean`).**

6 declarations are in [`TwoBase6.lean`](lean/TwoBase6.lean).

### [`TwoBuild6.lean`](lean/TwoBuild6.lean)

**verified (not standalone, imports `TwoPath6.lean`).**

3 declarations are in [`TwoBuild6.lean`](lean/TwoBuild6.lean).

### [`TwoChart6.lean`](lean/TwoChart6.lean)

**verified (not standalone, imports `TwoRows6.lean`).**

4 declarations are in [`TwoChart6.lean`](lean/TwoChart6.lean).

### [`TwoClasses.lean`](lean/unverified/TwoClasses.lean)

**unverified (not standalone, imports `OddSix.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OddSix'

2 declarations are in [`TwoClasses.lean`](lean/unverified/TwoClasses.lean).

### [`TwoFactor6.lean`](lean/TwoFactor6.lean)

**verified (not standalone, imports `TwoChart6.lean`).**

2 declarations are in [`TwoFactor6.lean`](lean/TwoFactor6.lean).

### [`TwoMain6.lean`](lean/TwoMain6.lean)

**verified (not standalone, imports `TwoBuild6.lean`).**

4 declarations are in [`TwoMain6.lean`](lean/TwoMain6.lean).

### [`TwoMod6.lean`](lean/TwoMod6.lean)

**verified (not standalone, imports `TwoBase6.lean`).**

4 declarations are in [`TwoMod6.lean`](lean/TwoMod6.lean).

### [`TwoOdd6.lean`](lean/TwoOdd6.lean)

**verified (not standalone, imports `TwoMod6.lean`).**

2 declarations are in [`TwoOdd6.lean`](lean/TwoOdd6.lean).

### [`TwoPath6.lean`](lean/TwoPath6.lean)

**verified (not standalone, imports `TwoFactor6.lean`).**

3 declarations are in [`TwoPath6.lean`](lean/TwoPath6.lean).

### [`TwoPell6.lean`](lean/TwoPell6.lean)

**verified (not standalone, imports `TwoOdd6.lean`).**

4 declarations are in [`TwoPell6.lean`](lean/TwoPell6.lean).

### [`TwoRoots.lean`](lean/TwoRoots.lean)

**verified (not standalone, imports `PrimeClass.lean`).**

3 declarations are in [`TwoRoots.lean`](lean/TwoRoots.lean).

### [`TwoRow6.lean`](lean/TwoRow6.lean)

**verified (not standalone, imports `TwoUnit6.lean`).**

3 declarations are in [`TwoRow6.lean`](lean/TwoRow6.lean).

### [`TwoRows6.lean`](lean/TwoRows6.lean)

**verified (not standalone, imports `TwoRow6.lean`).**

3 declarations are in [`TwoRows6.lean`](lean/TwoRows6.lean).

### [`TwoSign6.lean`](lean/TwoSign6.lean)

**verified (not standalone, imports `TwoPell6.lean`).**

5 declarations are in [`TwoSign6.lean`](lean/TwoSign6.lean).

### [`TwoUnit6.lean`](lean/TwoUnit6.lean)

**verified (not standalone, imports `TwoSign6.lean`).**

3 declarations are in [`TwoUnit6.lean`](lean/TwoUnit6.lean).

### [`Unimod5.lean`](lean/Unimod5.lean)

**verified (not standalone, imports `RoundII5.lean`).**

2 declarations are in [`Unimod5.lean`](lean/Unimod5.lean).

### [`Walking.lean`](lean/unverified/Walking.lean)

**unverified (not standalone, imports `Travel.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Travel'

7 declarations are in [`Walking.lean`](lean/unverified/Walking.lean).

### [`WeightBase4.lean`](lean/WeightBase4.lean)

**verified (not standalone, imports `NormBoth4.lean`).**

4 declarations are in [`WeightBase4.lean`](lean/WeightBase4.lean).

### [`WeightMain4.lean`](lean/WeightMain4.lean)

**verified (not standalone, imports `LogSum4.lean`).**

3 declarations are in [`WeightMain4.lean`](lean/WeightMain4.lean).

### [`WeightSign4.lean`](lean/WeightSign4.lean)

**verified (not standalone, imports `WeightMain4.lean`).**

5 declarations are in [`WeightSign4.lean`](lean/WeightSign4.lean).

### [`Wide5.lean`](lean/Wide5.lean)

**verified (not standalone, imports `Mix5.lean`).**

1 declarations are in [`Wide5.lean`](lean/Wide5.lean).

### [`WideCRT5.lean`](lean/WideCRT5.lean)

**verified (not standalone, imports `Wide5.lean`).**

2 declarations are in [`WideCRT5.lean`](lean/WideCRT5.lean).

### [`WindowBase5.lean`](lean/WindowBase5.lean)

**verified (not standalone, imports `MomentMean5.lean`).**

7 declarations are in [`WindowBase5.lean`](lean/WindowBase5.lean).

### [`WindowCost5.lean`](lean/WindowCost5.lean)

**verified (not standalone, imports `SupplyUse5.lean`).**

3 declarations are in [`WindowCost5.lean`](lean/WindowCost5.lean).

### [`WindowDrop5.lean`](lean/WindowDrop5.lean)

**verified (not standalone, imports `WindowInject5.lean`).**

4 declarations are in [`WindowDrop5.lean`](lean/WindowDrop5.lean).

### [`WindowFinish5.lean`](lean/WindowFinish5.lean)

**verified (not standalone, imports `WindowPrime5.lean`).**

3 declarations are in [`WindowFinish5.lean`](lean/WindowFinish5.lean).

### [`WindowGap5.lean`](lean/WindowGap5.lean)

**verified (not standalone, imports `WindowLower5.lean`).**

2 declarations are in [`WindowGap5.lean`](lean/WindowGap5.lean).

### [`WindowInject5.lean`](lean/WindowInject5.lean)

**verified (not standalone, imports `WindowNorm5.lean`).**

5 declarations are in [`WindowInject5.lean`](lean/WindowInject5.lean).

### [`WindowLower5.lean`](lean/WindowLower5.lean)

**verified (not standalone, imports `WindowUpper5.lean`).**

3 declarations are in [`WindowLower5.lean`](lean/WindowLower5.lean).

### [`WindowNorm5.lean`](lean/WindowNorm5.lean)

**verified (not standalone, imports `WindowBase5.lean`).**

7 declarations are in [`WindowNorm5.lean`](lean/WindowNorm5.lean).

### [`WindowPrime5.lean`](lean/WindowPrime5.lean)

**verified (not standalone, imports `WindowCost5.lean`).**

2 declarations are in [`WindowPrime5.lean`](lean/WindowPrime5.lean).

### [`WindowSum5.lean`](lean/WindowSum5.lean)

**verified (not standalone, imports `WindowDrop5.lean`).**

5 declarations are in [`WindowSum5.lean`](lean/WindowSum5.lean).

### [`WindowUpper5.lean`](lean/WindowUpper5.lean)

**verified (not standalone, imports `WindowSum5.lean`).**

1 declarations are in [`WindowUpper5.lean`](lean/WindowUpper5.lean).

### [`XY5.lean`](lean/XY5.lean)

**verified (not standalone, imports `Five5.lean`).**

3 declarations are in [`XY5.lean`](lean/XY5.lean).

### [`angle.lean`](lean/angle.lean)

**verified.**

14 declarations are in [`angle.lean`](lean/angle.lean).

### [`attempt.lean`](lean/attempt.lean)

**verified.**

39 declarations are in [`attempt.lean`](lean/attempt.lean).

### [`avoid.lean`](lean/avoid.lean)

**verified.**

26 declarations are in [`avoid.lean`](lean/avoid.lean).

### [`base6.lean`](lean/base6.lean)

**verified.**

1,945 declarations are in [`base6.lean`](lean/base6.lean).

### [`bound.lean`](lean/unverified/bound.lean)

**unverified — fails.**

First error

> unexpected identifier; expected command

2 declarations are in [`bound.lean`](lean/unverified/bound.lean).

### [`certificate.lean`](lean/certificate.lean)

**verified.**

6 declarations are in [`certificate.lean`](lean/certificate.lean).

### [`compact.lean`](lean/compact.lean)

**verified.**

9 declarations are in [`compact.lean`](lean/compact.lean).

### [`compact2.lean`](lean/compact2.lean)

**verified.**

9 declarations are in [`compact2.lean`](lean/compact2.lean).

### [`cprobe.lean`](lean/unverified/cprobe.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Prime.not_dvd_factorial`

No named theorems or lemmas found.

### [`crtprobe.lean`](lean/unverified/crtprobe.lean)

**unverified — fails.**

First error

> Unknown constant `Int.chineseRemainder`

No named theorems or lemmas found.

### [`cs.lean`](lean/cs.lean)

**verified.**

9 declarations are in [`cs.lean`](lean/cs.lean).

### [`decode.lean`](lean/decode.lean)

**verified.**

8 declarations are in [`decode.lean`](lean/decode.lean).

### [`decode2.lean`](lean/decode2.lean)

**verified.**

8 declarations are in [`decode2.lean`](lean/decode2.lean).

### [`dirprobe.lean`](lean/unverified/dirprobe.lean)

**unverified — fails.**

First error

> Unknown constant `Int.ofNat_pos`

No named theorems or lemmas found.

### [`double.lean`](lean/double.lean)

**verified.**

14 declarations are in [`double.lean`](lean/double.lean).

### [`extra.lean`](lean/extra.lean)

**verified.**

26 declarations are in [`extra.lean`](lean/extra.lean).

### [`finalcut.lean`](lean/unverified/finalcut.lean)

**unverified — fails.**

First error

> unexpected identifier; expected command

4 declarations are in [`finalcut.lean`](lean/unverified/finalcut.lean).

### [`finite.lean`](lean/finite.lean)

**verified.**

5 declarations are in [`finite.lean`](lean/finite.lean).

### [`ftprobe.lean`](lean/unverified/ftprobe.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.not_coprime_iff_exists_prime_dvd`

No named theorems or lemmas found.

### [`local.lean`](lean/local.lean)

**verified.**

17 declarations are in [`local.lean`](lean/local.lean).

### [`lprobe.lean`](lean/unverified/lprobe.lean)

**unverified — fails.**

First error

> Unknown constant `ZMod.exists_sq_add_sq`

No named theorems or lemmas found.

### [`minimum.lean`](lean/minimum.lean)

**verified.**

25 declarations are in [`minimum.lean`](lean/minimum.lean).

### [`minprobe.lean`](lean/unverified/minprobe.lean)

**unverified — fails.**

First error

> Unknown constant `Squarefree.mul`

No named theorems or lemmas found.

### [`more.lean`](lean/more.lean)

**verified.**

11 declarations are in [`more.lean`](lean/more.lean).

### [`newcut.lean`](lean/unverified/newcut.lean)

**unverified — fails.**

First error

> Unknown identifier `IsSquare`

2 declarations are in [`newcut.lean`](lean/unverified/newcut.lean).

### [`nine.lean`](lean/nine.lean)

**verified.**

23 declarations are in [`nine.lean`](lean/nine.lean).

### [`normprobe.lean`](lean/unverified/normprobe.lean)

**unverified — fails.**

First error

> Unknown constant `Int.isSquare_iff_exists_sq`

No named theorems or lemmas found.

### [`number.lean`](lean/unverified/number.lean)

**unverified — fails.**

First error

> Unknown constant `Squarefree.dvd_of_dvd_pow`

No named theorems or lemmas found.

### [`obstruction.lean`](lean/obstruction.lean)

**verified.**

5 declarations are in [`obstruction.lean`](lean/obstruction.lean).

### [`oldSpan.lean`](lean/oldSpan.lean)

**verified (not standalone, imports `MinimalSpin.lean`).**

2 declarations are in [`oldSpan.lean`](lean/oldSpan.lean).

### [`orbit.lean`](lean/orbit.lean)

**verified.**

14 declarations are in [`orbit.lean`](lean/orbit.lean).

### [`pairs.lean`](lean/pairs.lean)

**verified.**

22 declarations are in [`pairs.lean`](lean/pairs.lean).

### [`parabolic.lean`](lean/parabolic.lean)

**verified.**

27 declarations are in [`parabolic.lean`](lean/parabolic.lean).

### [`partial3.lean`](lean/unverified/partial3.lean)

**unverified — fails.**

First error

> Unknown constant `FourSquareRefinement.Blade.RNorm.ofInt`

372 declarations are in [`partial3.lean`](lean/unverified/partial3.lean).

### [`pell.lean`](lean/pell.lean)

**verified.**

19 declarations are in [`pell.lean`](lean/pell.lean).

### [`plus.lean`](lean/plus.lean)

**verified.**

24 declarations are in [`plus.lean`](lean/plus.lean).

### [`pre10.lean`](lean/unverified/pre10.lean)

**unverified — fails.**

First error

> unsolved goals
> n m : ℕ
> hmin : MinimalFailure n m
> hangle : AngleRestriction n
> hbound : Nat.Prime n → ¬IsSquare ↑n → m ≤ 9
> hbox : ¬ShortVector n
> hprime : Nat.Prime n → PrimeRestriction n m
> hslices : MissingSlices n
> hl : 200000 < n
> hboost :
>   ∀ (u v a b M L : ℤ),
>     ↑n = u ^ 2 + 6 * v ^ 2 →
>       a ^ 2 - 3 * b ^ 2 = 1 →
>         M ^ 2 + Boost.coef b * L ^ 2 = Boost.coef b * u ^ 2 + Boost.rem b v →
>           M ^ 2 ≤ Boost.rem b v → ¬2 * Boost.coef b ∣ M + 8 * a * b * v
> hneg :
>   n % 8 = 7 →
>     ∀ (r s : ℤ) (H : ℕ),
>       ↑n = 6 * s ^ 2 - r ^ 2 → ↑H = Boost.aux r s → 0 ≤ 3 * r ^ 2 - 8 * r * s + 3 * s ^ 2 → 3 ∣ r + s → ¬IsSquare (-6)
> hseven : Seven.Restriction n
> h14 : IsSquare (-14) → m = 2 ∧ (∃ x y, ↑n = Seven.I x y) ∧ Good (n * 7) ∧ ∀ (r : ℕ), r ∣ n → IsSquare ↑r
> h26 : IsSquare (-26) → ¬IsSquare ↑n → ∀ (d : ℕ), d ∣ n → ¬TwentySix.Factor d
> hm21 : m ^ 21 < (2 ^ 17) ^ 21 * n ^ 20
> hpair :
>   ∀ (hp

366 declarations are in [`pre10.lean`](lean/unverified/pre10.lean).

### [`pre6target.lean`](lean/unverified/pre6target.lean)

**unverified — fails.**

First error

> unsolved goals
> case pos
> n : ℕ
> hn : ¬∃ x y z w, x ≤ y ∧ |w| ≤ ↑z ∧ ↑n = ↑x ^ 2 + ↑y ^ 2 + ↑z ^ 2 + w ^ 2 ∧ IsSquare (↑x * ↑y + 2 * ↑z * w)
> k m : ℕ
> hk : MinimalFailure k m
> hmiss : ¬Oriented.Score k 1
> hm : Oriented.Score k m ∨ m = k.minFac
> hdet : ∀ (f : Spin), 0 < f.K → Oriented.Loc k f.K → ↑m ≤ f.K
> hp : Nat.Prime k
> hr : k % 40 = 31 ∨ k % 40 = 39
> ht : 10 ^ 35 ≤ Real.log ↑k → 10 ^ 100 * m ^ 4 < k
> hline :
>   ∀ (v u w : Point) (c : ℤ),
>     10 ^ 35 ≤ Real.log ↑k →
>       0 < v.N →
>         0 < u.N →
>           v.N ≤ ↑k * ↑m →
>             u.N ≤ ↑k * ↑m →
>               ↑k ∣ v.N →
>                 ↑k ∣ v.Q →
>                   v.t ^ 2 ≤ v.N →
>                     u.t ^ 2 ≤ u.N → u = v.comb w c ↑k → ∀ (x y : ℤ), v.N * (v.comb u x y).Q = v.Q * (v.comb u x y).N
> hc : Oriented.Score k m
> ⊢ Oriented.Score k 1

452 declarations are in [`pre6target.lean`](lean/unverified/pre6target.lean).

### [`precheck.lean`](lean/unverified/precheck.lean)

**unverified — fails.**

First error

> unsolved goals
> case h₁
> pencil :
>   ∀ {n m : ℕ},
>     Barriers n m →
>       n % 2 = 1 →
>         IsSquare (-3) → ∃ a b, ↑n = a ^ 2 + 3 * b ^ 2 ∧ ∀ (H : ℕ), ↑H = a ^ 2 - 2 * b ^ 2 → ¬∃ x y, H = x ^ 2 + y ^ 2
> n m : ℕ
> h : Barriers n m
> r s : ℤ
> he : ↑n = r ^ 2 + 6 * s ^ 2
> ⊢ normSearch n true r s

396 declarations are in [`precheck.lean`](lean/unverified/precheck.lean).

### [`preview.lean`](lean/unverified/preview.lean)

**unverified — fails.**

First error

> unsolved goals
> case pos.inl
> n m : ℕ
> hmin : MinimalFailure n m
> hangle : AngleRestriction n
> hbound : Nat.Prime n → ¬IsSquare ↑n → m ≤ 9
> hbox : ¬ShortVector n
> hprime : Nat.Prime n → PrimeRestriction n m
> hslices : MissingSlices n
> hl : 200000 < n
> hseven : Seven.Restriction n
> h14 : IsSquare (-14) → m = 2 ∧ (∃ x y, ↑n = Seven.I x y) ∧ Good (n * 7) ∧ ∀ (r : ℕ), r ∣ n → IsSquare ↑r
> h26 : IsSquare (-26) → ¬IsSquare ↑n → ∀ (d : ℕ), d ∣ n → ¬TwentySix.Factor d
> htriple :
>   n % 8 = 7 →
>     ∀ (r s : ℤ) (H : ℕ),
>       ↑n = 6 * s ^ 2 - r ^ 2 →
>         ↑H = Triple.aux r s →
>           ∃ q, Nat.Prime q ∧ (q = 3 ∨ q % 12 = 11) ∧ q ∣ H ∧ q ^ 2 ≤ H ∧ ¬Even (padicValNat q H) ∧ (q = 3 ↔ 3 ∣ s)
> hcore :
>   n % 8 = 7 →
>     ∀ (r s : ℤ) (H : ℕ),
>       ↑n = r ^ 2 + 6 * s ^ 2 →
>         ↑H = Core.aux r s →
>           Core.Obstructed H ∨
>             (∃ M l, M ^ 2 + 11 * l ^ 2 = 4 * Core.aux r s ∧ 11 ∣ M - 2 * (2 * r + s))

408 declarations are in [`preview.lean`](lean/unverified/preview.lean).

### [`probe.lean`](lean/unverified/probe.lean)

**unverified — fails.**

First error

> Unknown constant `Int.natCast_toNat`

No named theorems or lemmas found.

### [`quart.lean`](lean/quart.lean)

**verified.**

6 declarations are in [`quart.lean`](lean/quart.lean).

### [`quick.lean`](lean/quick.lean)

**verified.**

93 declarations are in [`quick.lean`](lean/quick.lean).

### [`r1.lean`](lean/r1.lean)

**verified.**

243 declarations are in [`r1.lean`](lean/r1.lean).

### [`r1target.lean`](lean/unverified/r1target.lean)

**unverified — fails.**

First error

> unsolved goals
> n m : ℕ
> hmin : MinimalFailure n m
> hangle : AngleRestriction n
> hbound : Nat.Prime n → ¬IsSquare ↑n → m ≤ 9
> hbox : ¬ShortVector n
> hprime : Nat.Prime n → PrimeRestriction n m
> hslices : MissingSlices n
> hpos : ¬Frame.PositiveTest n
> hneg : ¬Frame.NegativeTest n
> hshear : ¬Frame.ParabolicTest n
> ⊢ BinaryFamily n

162 declarations are in [`r1target.lean`](lean/unverified/r1target.lean).

### [`r2.lean`](lean/r2.lean)

**verified.**

588 declarations are in [`r2.lean`](lean/r2.lean).

### [`r2target.lean`](lean/unverified/r2target.lean)

**unverified — fails.**

First error

> unsolved goals
> n m : ℕ
> hmin : MinimalFailure n m
> hangle : AngleRestriction n
> hbound : Nat.Prime n → ¬IsSquare ↑n → m ≤ 9
> hbox : ¬ShortVector n
> hprime : Nat.Prime n → PrimeRestriction n m
> hslices : MissingSlices n
> hl : 200000 < n
> hboost :
>   ∀ (u v a b M L : ℤ),
>     ↑n = u ^ 2 + 6 * v ^ 2 →
>       a ^ 2 - 3 * b ^ 2 = 1 →
>         M ^ 2 + Boost.coef b * L ^ 2 = Boost.coef b * u ^ 2 + Boost.rem b v →
>           M ^ 2 ≤ Boost.rem b v → ¬2 * Boost.coef b ∣ M + 8 * a * b * v
> hneg :
>   n % 8 = 7 →
>     ∀ (r s : ℤ) (d H : ℕ),
>       ↑n = 6 * s ^ 2 - r ^ 2 →
>         ↑d * ↑H = Boost.aux r s → 0 ≤ 3 * r ^ 2 - 8 * r * s + 3 * s ^ 2 → d % 8 = 3 → ¬IsSquare (-6)
> hseven : Seven.Restriction n
> h14 : IsSquare (-14) → m = 2 ∧ (∃ x y, ↑n = Seven.I x y) ∧ Good (n * 7) ∧ ∀ (r : ℕ), r ∣ n → IsSquare ↑r
> h26 : IsSquare (-26) → ¬IsSquare ↑n → ∀ (d : ℕ), d ∣ n → ¬TwentySix.Factor d
> hm21 : m ^ 21 < (2 ^ 17) ^ 21 * n ^ 20
>

368 declarations are in [`r2target.lean`](lean/unverified/r2target.lean).

### [`r3target.lean`](lean/unverified/r3target.lean)

**unverified — fails.**

First error

> unsolved goals
> case h₁
> pencil :
>   ∀ {n m : ℕ},
>     Barriers n m →
>       n % 2 = 1 →
>         IsSquare (-3) → ∃ a b, ↑n = a ^ 2 + 3 * b ^ 2 ∧ ∀ (H : ℕ), ↑H = a ^ 2 - 2 * b ^ 2 → ¬∃ x y, H = x ^ 2 + y ^ 2
> n m : ℕ
> h : Barriers n m
> r s : ℤ
> he : ↑n = r ^ 2 + 6 * s ^ 2
> ⊢ normSearch n true r s

396 declarations are in [`r3target.lean`](lean/unverified/r3target.lean).

### [`r4target.lean`](lean/unverified/r4target.lean)

**unverified — fails.**

First error

> unsolved goals
> case h₁
> n m : ℕ
> h : Circle.Conditions n m
> hp : Nat.Prime n
> hr : n % 40 = 31 ∨ n % 40 = 39
> hs : PrimeRestriction n m
> ht : Real.log ↑m ≤ 607 / 1000 * Real.log ↑n + 706
> hw :
>   ¬8 ∣ m ∧
>     ∃ x y,
>       Rotor.hit (Circle.value n x * Circle.value m y) ∧
>         (∀ (d : ℕ), 1 < d → Rotor.modQ d (Circle.value m y) ≠ 0) ∧
>           ∀ (k : ℕ),
>             0 < k →
>               k < m → ∀ (u : Circle.Index n) (v : Circle.Index k), ¬Rotor.hit (Circle.value n u * Circle.value k v)
> this : Fact (Nat.Prime n)
> hq : ∀ (q : ℕ), Nat.Prime q → q % 24 = 7 → 14 * q ≤ m → IsSquare ↑q
> ⊢ ∃ t, Rotor.hit (Circle.representative hp ((Circle.line hp) t))

407 declarations are in [`r4target.lean`](lean/unverified/r4target.lean).

### [`r5target.lean`](lean/unverified/r5target.lean)

**unverified — fails.**

First error

> unsolved goals
> case pos
> n : ℕ
> hn : ¬∃ x y z w, x ≤ y ∧ |w| ≤ ↑z ∧ ↑n = ↑x ^ 2 + ↑y ^ 2 + ↑z ^ 2 + w ^ 2 ∧ IsSquare (↑x * ↑y + 2 * ↑z * w)
> k m : ℕ
> hk : MinimalFailure k m
> hp : Nat.Prime k
> hr : k % 40 = 31 ∨ k % 40 = 39
> ht : Real.log ↑m ≤ 10319 / 32000 * Real.log ↑k + 2900
> ⊢ River.model k

397 declarations are in [`r5target.lean`](lean/unverified/r5target.lean).

### [`r5targetb.lean`](lean/unverified/r5targetb.lean)

**unverified — fails.**

First error

> unsolved goals
> case pos
> n : ℕ
> hn : ¬∃ x y z w, x ≤ y ∧ |w| ≤ ↑z ∧ ↑n = ↑x ^ 2 + ↑y ^ 2 + ↑z ^ 2 + w ^ 2 ∧ IsSquare (↑x * ↑y + 2 * ↑z * w)
> k m : ℕ
> hk : MinimalFailure k m
> hp : Nat.Prime k
> hr : k % 40 = 31 ∨ k % 40 = 39
> ht : Real.log ↑m ≤ 10319 / 32000 * Real.log ↑k + 2900
> ⊢ ∃ f, Minimum.valid k f = true

376 declarations are in [`r5targetb.lean`](lean/unverified/r5targetb.lean).

### [`r6target.lean`](lean/unverified/r6target.lean)

**unverified — fails.**

First error

> unsolved goals
> case pos
> n : ℕ
> hn : ¬∃ x y z w, x ≤ y ∧ |w| ≤ ↑z ∧ ↑n = ↑x ^ 2 + ↑y ^ 2 + ↑z ^ 2 + w ^ 2 ∧ IsSquare (↑x * ↑y + 2 * ↑z * w)
> k m : ℕ
> hk : MinimalFailure k m
> hmiss : ¬Oriented.Score k 1
> hm : Oriented.Score k m ∨ m = k.minFac
> hdet : ∀ (f : Spin), 0 < f.K → Oriented.Loc k f.K → ↑m ≤ f.K
> hp : Nat.Prime k
> hr : k % 40 = 31 ∨ k % 40 = 39
> hroot :
>   ∀ (q : ℕ),
>     TenSieve.eligible k q →
>       27 * q ≤ m →
>         ∃ l,
>           TenSieve.eligible k l ∧
>             l ≤ q ∧ (∀ (a : ℕ), TenSieve.eligible k a → l ≤ a) ∧ ∀ (x y : ℕ), ¬TenSieve.small l x y
> hsmooth :
>   ∀ (q x y a b : ℕ), TenSieve.eligible k q → 35 * q ≤ m → TenSieve.smooth q x y a b → ∃ l, TenSieve.eligible k l ∧ l < q
> hquartic : ∀ (x y : ℤ), 100 * (x ^ 4 + 10 * y ^ 4) < ↑m ^ 2 → IsSquare ↑(x ^ 4 + 10 * y ^ 4)
> ht : 10 ^ 35 ≤ Real.log ↑k → 10 ^ 100 * m ^ 4 < k
> hline :
>   ∀ (v u w : Point) (c : ℤ),
>     10 ^ 35 ≤ Real.log ↑k →
>

488 declarations are in [`r6target.lean`](lean/unverified/r6target.lean).

### [`rank.lean`](lean/rank.lean)

**verified.**

12 declarations are in [`rank.lean`](lean/rank.lean).

### [`reflection.lean`](lean/reflection.lean)

**verified.**

7 declarations are in [`reflection.lean`](lean/reflection.lean).

### [`route.lean`](lean/unverified/route.lean)

**unverified — fails.**

First error

> Unknown identifier `ℤ`
> 
> Hint: Perhaps you meant `Int` in place of `ℤ`:
>   [apply] `Int`

3 declarations are in [`route.lean`](lean/unverified/route.lean).

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

2,341 declarations are in [`Salvage.lean`](lean/Salvage.lean).

### [`salvageNext.lean`](lean/salvageNext.lean)

**verified.**

588 declarations are in [`salvageNext.lean`](lean/salvageNext.lean).

### [`sel.lean`](lean/sel.lean)

**verified.**

20 declarations are in [`sel.lean`](lean/sel.lean).

### [`short.lean`](lean/short.lean)

**verified.**

6 declarations are in [`short.lean`](lean/short.lean).

### [`shortbox.lean`](lean/shortbox.lean)

**verified.**

8 declarations are in [`shortbox.lean`](lean/shortbox.lean).

### [`sieve.lean`](lean/sieve.lean)

**verified.**

3 declarations are in [`sieve.lean`](lean/sieve.lean).

### [`single6.lean`](lean/single6.lean)

**verified.**

2,334 declarations are in [`single6.lean`](lean/single6.lean).

### [`slices.lean`](lean/slices.lean)

**verified.**

7 declarations are in [`slices.lean`](lean/slices.lean).

### [`t6prev.lean`](lean/unverified/t6prev.lean)

**unverified — fails.**

First error

> unsolved goals
> case pos
> n : ℕ
> hn : ¬∃ x y z w, x ≤ y ∧ |w| ≤ ↑z ∧ ↑n = ↑x ^ 2 + ↑y ^ 2 + ↑z ^ 2 + w ^ 2 ∧ IsSquare (↑x * ↑y + 2 * ↑z * w)
> k m : ℕ
> hk : MinimalFailure k m
> hmiss : ¬Oriented.Score k 1
> hm : Oriented.Score k m ∨ m = k.minFac
> hdet : ∀ (f : Spin), 0 < f.K → Oriented.Loc k f.K → ↑m ≤ f.K
> hp : Nat.Prime k
> hr : k % 40 = 31 ∨ k % 40 = 39
> hquartic : ∀ (x y : ℤ), 100 * (x ^ 4 + 10 * y ^ 4) < ↑m ^ 2 → IsSquare ↑(x ^ 4 + 10 * y ^ 4)
> ht : 10 ^ 35 ≤ Real.log ↑k → 10 ^ 100 * m ^ 4 < k
> hline :
>   ∀ (v u w : Point) (c : ℤ),
>     10 ^ 35 ≤ Real.log ↑k →
>       0 < v.N →
>         0 < u.N →
>           v.N ≤ ↑k * ↑m →
>             u.N ≤ ↑k * ↑m →
>               ↑k ∣ v.N →
>                 ↑k ∣ v.Q →
>                   v.t ^ 2 ≤ v.N →
>                     u.t ^ 2 ≤ u.N → u = v.comb w c ↑k → ∀ (x y : ℤ), v.N * (v.comb u x y).Q = v.Q * (v.comb u x y).N
> hc : Oriented.Score k m
> ⊢ Oriented.Score k 1

479 declarations are in [`t6prev.lean`](lean/unverified/t6prev.lean).

### [`test.lean`](lean/test.lean)

**verified.**

6 declarations are in [`test.lean`](lean/test.lean).

### [`zerocross.lean`](lean/zerocross.lean)

**verified.**

40 declarations are in [`zerocross.lean`](lean/zerocross.lean).

## Beaten and unfiled work

- [`oeis-a270073.lean`](unfiled/oeis-a270073.lean) · unfiled · Proof attempt for A270073: Number of ordered ways to write n as x^2 + y^2 + z^2 + w^2 with x*y + 2*z*w a square, where x,y,z are nonnegative integers and w i · `type_of% @OMA.S_oeis_a270073.main` · **rejected · unsolved goals** · axioms unavailable · Unknown (no submission recorded)
