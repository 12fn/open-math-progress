import RoundComplete3
namespace FourSquareRefinement.Pencil
variable {a b X Z t W c h k M : ℤ} {n : ℕ}
def mirror (a b X Z t W : ℤ) :=
  X^2+Z^2=t^2+a^2 ∧ 3*X^2+W^2+t^2=a^2+2*b^2 ∧ X^2≤b^2

lemma mirrorGood (hn : (n:ℤ)=a^2+3*b^2) (hm : mirror a b X Z t W) : Good n := by
  obtain ⟨h1,h2,h3⟩ := hm
  have hZ := Boost.paritySquare Z
  have hW := Boost.paritySquare W
  have he : Z^2-W^2=2*(t^2+X^2-b^2) := by linear_combination h1-h2
  obtain ⟨z,hz⟩ : 2 ∣ Z+W := by omega
  obtain ⟨w,hw⟩ : 2 ∣ Z-W := by omega
  simp only [show Z=z+w by omega,show W=z-w by omega] at h1 h2 he
  exact ofInt (b+X) (b-X) z w t (by linarith) (by linarith) (by linarith)

def md (c k : ℤ) := k^2+3*c^2

def mirrorTest (a b c h k M W : ℤ) :=
  M^2+md c k*W^2=md c k*(a^2+2*b^2)-3*h^2*a^2 ∧
  md c k ∣ k*M+3*c*h*a ∧ md c k ∣ c*M-k*h*a ∧
  (c*M-k*h*a)^2 ≤ md c k^2*b^2

lemma mirrorFrom (hpy : c^2+h^2=k^2) (hk : k≠0)
    (hc : IsCoprime c k) (he : mirrorTest a b c h k M W) :
    ∃ X Z t, mirror a b X Z t W := by
  obtain ⟨he,⟨t,ht⟩,⟨X,hx⟩,hb⟩ := he
  have hd : 0 < md c k := by unfold md; positivity
  have hu : c*t-k*X=h*a := by
    apply mul_left_cancel₀ hd.ne'
    unfold md at *
    linear_combination -c*ht+k*hx
  have hm : M=k*t+3*c*X := by
    apply mul_left_cancel₀ hd.ne'
    unfold md at *
    linear_combination k*ht+3*c*hx
  obtain ⟨Z,hz⟩ := rotateSum (a:=a) (b:=0) (X:=X) (t:=t) hpy hk hc (by simpa [shift] using hu)
  refine ⟨X,Z,t,by simpa using hz,?_,?_⟩
  · rw [hm,show 3*h^2*a^2=3*(h*a)^2 by ring,← hu] at he
    apply mul_left_cancel₀ hd.ne'
    unfold md at *
    linear_combination he
  rw [hx,mul_pow] at hb
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hd)).mp hb

end FourSquareRefinement.Pencil

namespace FourSquareRefinement.Pencil

variable {a b X t W Z c h k M : ℤ}

lemma mirrorShort (ha : a≠0) (hs : mirror a b X Z t W) :
    ∃ c h k : ℤ, c^2+h^2=k^2 ∧ k≠0 ∧ k^2 ≤ 2*(a^2+b^2) ∧ IsCoprime c k ∧
      c*t-k*X=h*a := by
  obtain ⟨h2,h1,_⟩ := hs
  have hp0 : 0 < t^2+a^2 := by positivity
  obtain ⟨m,hm⟩ := findReduced a t X Z
  obtain ⟨j,hj⟩ := findReduced a t X (-Z)
  have nz {Z m : ℤ} (he : reduced a t X Z m) : m≠0 := by
    obtain ⟨_,_,_,_,_,_,_,_,hk,_⟩ := he
    rw [hk] at hp0
    exact left_ne_zero_of_mul hp0.ne'
  obtain ⟨Z,m,hm,h2,hl⟩ : ∃ Z m, reduced a t X Z m ∧
      X^2+Z^2=t^2+a^2 ∧ t^2+a^2 ≤ m^2 := by
    rcases bigDiv hp0 (nz hm) (nz hj) (mixed h2 hm hj) with h|h
    · exact ⟨Z,m,hm,h2,h⟩
    exact ⟨-Z,j,hj,by rwa [neg_sq],h⟩
  obtain ⟨c,h,k,u,v,w,hc,hh,hk,he⟩ := hm
  have hp : 0 < m*k := by rw [← hk]; positivity
  have hm := left_ne_zero_of_mul hp.ne'
  have hk' := right_ne_zero_of_mul hp.ne'
  have ht : c^2+h^2=k^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    rw [mul_add,← mul_pow,← mul_pow,← mul_pow,← hc,← hh,← hk]
    linear_combination (t^2+a^2)*h2
  refine ⟨c,h,k,ht,hk',?_,primitiveCop he ht,?_⟩
  · have hsq : (t^2+a^2)^2=m^2*k^2 := by rw [hk,mul_pow]
    have hl' : k^2 ≤ t^2+a^2 := by
      apply le_of_mul_le_mul_left _ hp0
      rw [← sq,hsq]
      exact mul_le_mul_of_nonneg_right hl (sq_nonneg k)
    nlinarith
  apply mul_left_cancel₀ hm
  linear_combination -t*hc+a*hh+X*hk

theorem mirrorIff (ha : a≠0) :
    (∃ X Z t W, mirror a b X Z t W) ↔
    ∃ c h k M W : ℤ, c^2+h^2=k^2 ∧ k≠0 ∧ k^2 ≤ 2*(a^2+b^2) ∧ IsCoprime c k ∧
      mirrorTest a b c h k M W := by
  constructor
  · rintro ⟨X,Z,t,W,hm⟩
    obtain ⟨c,h,k,hpy,hk,hl,hc,ht⟩ := mirrorShort ha hm
    refine ⟨c,h,k,k*t+3*c*X,W,hpy,hk,hl,hc,?_,⟨t,?_⟩,⟨X,?_⟩,?_⟩
    · rw [show 3*h^2*a^2=3*(h*a)^2 by ring,← ht]
      unfold md
      linear_combination (k^2+3*c^2)*hm.2.1
    · unfold md
      linear_combination -3*c*ht
    · unfold md
      linear_combination k*ht
    rw [show c*(k*t+3*c*X)-k*h*a=md c k*X by unfold md; linear_combination k*ht,mul_pow]
    exact mul_le_mul_of_nonneg_left hm.2.2 (sq_nonneg _)
  rintro ⟨c,h,k,M,W,hpy,hk,_,hc,he⟩
  obtain ⟨X,Z,t,hm⟩ := mirrorFrom hpy hk hc he
  exact ⟨X,Z,t,W,hm⟩

end FourSquareRefinement.Pencil

#print axioms FourSquareRefinement.Boost.rectangular
#print axioms FourSquareRefinement.Boost.compareProd
#print axioms FourSquareRefinement.Boost.oddSix
#print axioms FourSquareRefinement.Boost.matchSix
#print axioms FourSquareRefinement.Boost.twoResidues
#print axioms FourSquareRefinement.Boost.otherClass
#print axioms FourSquareRefinement.Boost.signs
#print axioms FourSquareRefinement.Boost.singleTest
#print axioms FourSquareRefinement.Boost.ofSixTest
#print axioms FourSquareRefinement.Boost.oddSquares
#print axioms FourSquareRefinement.Boost.oddFactor
#print axioms FourSquareRefinement.Boost.diffFive
#print axioms FourSquareRefinement.Boost.paritySquare
#print axioms FourSquareRefinement.Boost.classFive
#print axioms FourSquareRefinement.Boost.coFive
#print axioms FourSquareRefinement.Boost.oddTimes
#print axioms FourSquareRefinement.Boost.fiveChoice
#print axioms FourSquareRefinement.Boost.bothFive
#print axioms FourSquareRefinement.Boost.fiveProduct
#print axioms FourSquareRefinement.Seven.pellPrimitive
#print axioms FourSquareRefinement.Seven.secondSquare
#print axioms FourSquareRefinement.Seven.sqHit
#print axioms FourSquareRefinement.Seven.bothResidues
#print axioms FourSquareRefinement.Seven.unitHit
#print axioms FourSquareRefinement.Seven.classL
#print axioms FourSquareRefinement.Seven.classes
#print axioms FourSquareRefinement.Path.invol
#print axioms FourSquareRefinement.Path.moveQ
#print axioms FourSquareRefinement.Path.moveValid
#print axioms FourSquareRefinement.Path.shrink
#print axioms FourSquareRefinement.Path.downA
#print axioms FourSquareRefinement.Path.downB
#print axioms FourSquareRefinement.Path.downD
#print axioms FourSquareRefinement.Path.downG
#print axioms FourSquareRefinement.Path.downE
#print axioms FourSquareRefinement.Path.nonnegW
#print axioms FourSquareRefinement.Path.downC
#print axioms FourSquareRefinement.Path.downF
#print axioms FourSquareRefinement.Path.negW
#print axioms FourSquareRefinement.Path.rotateTwice
#print axioms FourSquareRefinement.Path.turnInv
#print axioms FourSquareRefinement.Path.invariants
#print axioms FourSquareRefinement.Path.rotValid
#print axioms FourSquareRefinement.Path.sortFirst
#print axioms FourSquareRefinement.Path.sortLast
#print axioms FourSquareRefinement.Path.sortPoint
#print axioms FourSquareRefinement.Path.seedInfo
#print axioms FourSquareRefinement.Path.sortedCases
#print axioms FourSquareRefinement.Path.reach
#print axioms FourSquareRefinement.Path.Reach.valid
#print axioms FourSquareRefinement.Path.moveDilate
#print axioms FourSquareRefinement.Path.rotateDilate
#print axioms FourSquareRefinement.Path.Reach.multiple
#print axioms FourSquareRefinement.Path.Reach.unit
#print axioms FourSquareRefinement.Path.cauchy
#print axioms FourSquareRefinement.Path.criterion
#print axioms FourSquareRefinement.Boost.detPos
#print axioms FourSquareRefinement.Boost.negCost
#print axioms FourSquareRefinement.Boost.negLift
#print axioms FourSquareRefinement.Boost.shiftBound
#print axioms FourSquareRefinement.Boost.recoverPair
#print axioms FourSquareRefinement.Boost.pairSmaller
#print axioms FourSquareRefinement.Boost.pairIff
#print axioms FourSquareRefinement.Boost.pairOfFlip
#print axioms FourSquareRefinement.Boost.cancelTwo
#print axioms FourSquareRefinement.Boost.flipOfPair
#print axioms FourSquareRefinement.Boost.positiveSplit
#print axioms FourSquareRefinement.Boost.copart
#print axioms FourSquareRefinement.Boost.partition
#print axioms FourSquareRefinement.Boost.aimNeg
#print axioms FourSquareRefinement.Boost.orientedTest
#print axioms FourSquareRefinement.Boost.aimTest
#print axioms FourSquareRefinement.Boost.shiftRes
#print axioms FourSquareRefinement.Boost.negAim
#print axioms FourSquareRefinement.Boost.negDivisor
#print axioms FourSquareRefinement.Path.shearQ
#print axioms FourSquareRefinement.Path.undo
#print axioms FourSquareRefinement.Path.shearScale
#print axioms FourSquareRefinement.Path.null
#print axioms FourSquareRefinement.Path.rounded
#print axioms FourSquareRefinement.Path.undoAct
#print axioms FourSquareRefinement.Path.actQ
#print axioms FourSquareRefinement.Path.actScale
#print axioms FourSquareRefinement.Path.Walk.mono
#print axioms FourSquareRefinement.Path.Walk.trans
#print axioms FourSquareRefinement.Path.pose
#print axioms FourSquareRefinement.Path.glide
#print axioms FourSquareRefinement.Path.stay
#print axioms FourSquareRefinement.Path.walkUndo
#print axioms FourSquareRefinement.Path.Walk.symm
#print axioms FourSquareRefinement.Path.travelScale
#print axioms FourSquareRefinement.Path.travelQ
#print axioms FourSquareRefinement.Path.Walk.multiple
#print axioms FourSquareRefinement.Path.Walk.eqQ
#print axioms FourSquareRefinement.Path.Walk.valid
#print axioms FourSquareRefinement.Path.param
#print axioms FourSquareRefinement.Path.tBound
#print axioms FourSquareRefinement.Path.ceilingPair
#print axioms FourSquareRefinement.Path.repairSorted
#print axioms FourSquareRefinement.Path.repairOrient
#print axioms FourSquareRefinement.Path.repair
#print axioms FourSquareRefinement.Path.planeBound
#print axioms FourSquareRefinement.Path.project
#print axioms FourSquareRefinement.Path.projected
#print axioms FourSquareRefinement.Path.squares
#print axioms FourSquareRefinement.Path.dropLarge
#print axioms FourSquareRefinement.Path.roundB
#print axioms FourSquareRefinement.Path.dropSmall
#print axioms FourSquareRefinement.Path.dropZeroX
#print axioms FourSquareRefinement.Path.dropBoth
#print axioms FourSquareRefinement.Path.dropSorted
#print axioms FourSquareRefinement.Path.grow
#print axioms FourSquareRefinement.Path.Grow.valid
#print axioms FourSquareRefinement.Path.unitFactor
#print axioms FourSquareRefinement.Path.fastIff
#print axioms FourSquareRefinement.Blade.pivot
#print axioms FourSquareRefinement.Blade.pair
#print axioms FourSquareRefinement.Blade.gram
#print axioms FourSquareRefinement.Blade.gramPos
#print axioms FourSquareRefinement.Blade.twist
#print axioms FourSquareRefinement.Blade.normTwist
#print axioms FourSquareRefinement.Blade.reduce
#print axioms FourSquareRefinement.Blade.inc
#print axioms FourSquareRefinement.Blade.necessary
#print axioms FourSquareRefinement.Blade.sufficient
#print axioms FourSquareRefinement.Blade.coordsRel
#print axioms FourSquareRefinement.Blade.coordsArea
#print axioms FourSquareRefinement.Blade.plusRel
#print axioms FourSquareRefinement.Blade.minusRel
#print axioms FourSquareRefinement.Blade.readyCost
#print axioms FourSquareRefinement.Blade.plusArea
#print axioms FourSquareRefinement.Blade.minusArea
#print axioms FourSquareRefinement.Blade.plusIff
#print axioms FourSquareRefinement.Blade.minusIff
#print axioms FourSquareRefinement.Blade.axisInc
#print axioms FourSquareRefinement.Blade.axisNZ
#print axioms FourSquareRefinement.Blade.propU
#print axioms FourSquareRefinement.Blade.propV
#print axioms FourSquareRefinement.Blade.rowRaw
#print axioms FourSquareRefinement.Blade.rawRow
#print axioms FourSquareRefinement.Blade.mulTimes
#print axioms FourSquareRefinement.Blade.onRaw
#print axioms FourSquareRefinement.Blade.scaleEq
#print axioms FourSquareRefinement.Blade.splitFour
#print axioms FourSquareRefinement.Blade.direction
#print axioms FourSquareRefinement.Blade.Dir.hom
#print axioms FourSquareRefinement.Blade.proportional
#print axioms FourSquareRefinement.Blade.multiple
#print axioms FourSquareRefinement.Blade.stepRow
#print axioms FourSquareRefinement.Blade.On.stepOn
#print axioms FourSquareRefinement.Blade.On.subOn
#print axioms FourSquareRefinement.Blade.param
#print axioms FourSquareRefinement.Blade.Dir.pos
#print axioms FourSquareRefinement.Blade.costStep
#print axioms FourSquareRefinement.Blade.innerStep
#print axioms FourSquareRefinement.Blade.centered
#print axioms FourSquareRefinement.Blade.squareTest
#print axioms FourSquareRefinement.Blade.sectorScale
#print axioms FourSquareRefinement.Blade.ellipseIff
#print axioms FourSquareRefinement.Blade.hitReady
#print axioms FourSquareRefinement.Blade.fromReady
#print axioms FourSquareRefinement.Blade.ellipseFixed
#print axioms FourSquareRefinement.Blade.complementIff
#print axioms FourSquareRefinement.Blade.positive
#print axioms FourSquareRefinement.Blade.negative
#print axioms FourSquareRefinement.Triple.thirdFour
#print axioms FourSquareRefinement.Triple.shrinkNorm
#print axioms FourSquareRefinement.Triple.edgeFour
#print axioms FourSquareRefinement.Triple.descend
#print axioms FourSquareRefinement.Triple.convertNorm
#print axioms FourSquareRefinement.Triple.clear
#print axioms FourSquareRefinement.Triple.sameForms
#print axioms FourSquareRefinement.Triple.sameAux
#print axioms FourSquareRefinement.Triple.chooseFirst
#print axioms FourSquareRefinement.Triple.sliceIff
#print axioms FourSquareRefinement.Triple.ordered
#print axioms FourSquareRefinement.Triple.ofSlice
#print axioms FourSquareRefinement.Triple.ofTwo
#print axioms FourSquareRefinement.Triple.notThree
#print axioms FourSquareRefinement.Triple.smallInert
#print axioms FourSquareRefinement.Triple.auxMod
#print axioms FourSquareRefinement.Triple.notBoth
#print axioms FourSquareRefinement.Triple.rootThree
#print axioms FourSquareRefinement.Triple.modTwelve
#print axioms FourSquareRefinement.Triple.auxBounds
#print axioms FourSquareRefinement.Triple.obstruction
#print axioms FourSquareRefinement.Core.factorDiv
#print axioms FourSquareRefinement.Core.oneRoot
#print axioms FourSquareRefinement.Core.roots
#print axioms FourSquareRefinement.Core.elevenRoot
#print axioms FourSquareRefinement.Core.twoRoot
#print axioms FourSquareRefinement.Core.extract
#print axioms FourSquareRefinement.Core.clearEleven
#print axioms FourSquareRefinement.Core.clearTwo
#print axioms FourSquareRefinement.Core.switch
#print axioms FourSquareRefinement.Core.coreTwo
#print axioms FourSquareRefinement.Core.auxSeven
#print axioms FourSquareRefinement.Core.orient
#print axioms FourSquareRefinement.Core.ofEleven
#print axioms FourSquareRefinement.Core.ofBoth
#print axioms FourSquareRefinement.Core.inert
#print axioms FourSquareRefinement.Core.notTwo
#print axioms FourSquareRefinement.Core.leastInert
#print axioms FourSquareRefinement.Core.valuation
#print axioms FourSquareRefinement.Core.getFactor
#print axioms FourSquareRefinement.Core.orientedEleven
#print axioms FourSquareRefinement.Core.restriction
#print axioms FourSquareRefinement.Primary.absNorm
#print axioms FourSquareRefinement.Primary.posChoice
#print axioms FourSquareRefinement.Primary.negChoice
#print axioms FourSquareRefinement.Primary.nine
#print axioms FourSquareRefinement.Primary.plusResidue
#print axioms FourSquareRefinement.Primary.minusResidue
#print axioms FourSquareRefinement.Primary.notPlus
#print axioms FourSquareRefinement.Primary.notMinus
#print axioms FourSquareRefinement.Primary.positive
#print axioms FourSquareRefinement.Primary.negative
#print axioms FourSquareRefinement.Primary.posIff
#print axioms FourSquareRefinement.Primary.negIff
#print axioms FourSquareRefinement.Primary.inertPair
#print axioms FourSquareRefinement.Blade.firstChart
#print axioms FourSquareRefinement.Blade.secondChart
#print axioms FourSquareRefinement.Blade.thirdChart
#print axioms FourSquareRefinement.Blade.fourthChart
#print axioms FourSquareRefinement.Blade.dilateOn
#print axioms FourSquareRefinement.Blade.On.mixOn
#print axioms FourSquareRefinement.Blade.Chart.rawOn
#print axioms FourSquareRefinement.Blade.Origin.mix
#print axioms FourSquareRefinement.Blade.Chart.correct
#print axioms FourSquareRefinement.Blade.fourDiv
#print axioms FourSquareRefinement.Blade.plusEven
#print axioms FourSquareRefinement.Blade.minusEven
#print axioms FourSquareRefinement.Blade.parity
#print axioms FourSquareRefinement.Blade.originU
#print axioms FourSquareRefinement.Blade.originV
#print axioms FourSquareRefinement.Blade.originZero
#print axioms FourSquareRefinement.Blade.originFour
#print axioms FourSquareRefinement.Blade.originOdd
#print axioms FourSquareRefinement.Blade.unitOdd
#print axioms FourSquareRefinement.Blade.origin
#print axioms FourSquareRefinement.Blade.noCommon
#print axioms FourSquareRefinement.Blade.posOrigin
#print axioms FourSquareRefinement.Blade.generator
#print axioms FourSquareRefinement.Blade.twistReg
#print axioms FourSquareRefinement.Blade.signFactor
#print axioms FourSquareRefinement.Blade.smallReg
#print axioms FourSquareRefinement.Blade.Primitive.posWt
#print axioms FourSquareRefinement.Blade.notTwo
#print axioms FourSquareRefinement.Blade.Regular.origin
#print axioms FourSquareRefinement.Blade.back
#print axioms FourSquareRefinement.Blade.backNorm
#print axioms FourSquareRefinement.Blade.vanish
#print axioms FourSquareRefinement.Blade.common
#print axioms FourSquareRefinement.Blade.commonBound
#print axioms FourSquareRefinement.Blade.normalize
#print axioms FourSquareRefinement.Blade.isRegular
#print axioms FourSquareRefinement.Blade.Regular.baseOn
#print axioms FourSquareRefinement.Blade.regularIff
#print axioms FourSquareRefinement.Blade.primePlus
#print axioms FourSquareRefinement.Blade.primeMinus
#print axioms FourSquareRefinement.Blade.On.metricEq
#print axioms FourSquareRefinement.Blade.On.polarEq
#print axioms FourSquareRefinement.Blade.extraMetric
#print axioms FourSquareRefinement.Blade.extraAlt
#print axioms FourSquareRefinement.Blade.lengthSign
#print axioms FourSquareRefinement.Blade.metricGram
#print axioms FourSquareRefinement.Blade.altGram
#print axioms FourSquareRefinement.Blade.firstRow
#print axioms FourSquareRefinement.Blade.secondRow
#print axioms FourSquareRefinement.Blade.metricComm
#print axioms FourSquareRefinement.Blade.altComm
#print axioms FourSquareRefinement.Blade.volume
#print axioms FourSquareRefinement.Blade.gramAlt
#print axioms FourSquareRefinement.Blade.volumeAlt
#print axioms FourSquareRefinement.Blade.determinant
#print axioms FourSquareRefinement.Blade.squareObstruction
#print axioms FourSquareRefinement.Blade.noLinear
#print axioms FourSquareRefinement.Blade.RNorm.mul
#print axioms FourSquareRefinement.Blade.RNorm.cancel
#print axioms FourSquareRefinement.Blade.RNorm.swap
#print axioms FourSquareRefinement.Blade.RNorm.iffSwap
#print axioms FourSquareRefinement.Blade.RNorm.switch
#print axioms FourSquareRefinement.Blade.refOrth
#print axioms FourSquareRefinement.Blade.refLeft
#print axioms FourSquareRefinement.Blade.refRight
#print axioms FourSquareRefinement.Blade.refNe
#print axioms FourSquareRefinement.Blade.refDet
#print axioms FourSquareRefinement.Blade.refProduct
#print axioms FourSquareRefinement.Blade.RNorm.ofInt
#print axioms FourSquareRefinement.Blade.rationalTest
#print axioms FourSquareRefinement.Blade.RNorm.denom
#print axioms FourSquareRefinement.Blade.RNorm.roots
#print axioms FourSquareRefinement.Blade.RNorm.diagonal
#print axioms FourSquareRefinement.Blade.RNorm.takeCoeff
#print axioms FourSquareRefinement.Blade.RNorm.localDiag
#print axioms FourSquareRefinement.Blade.RNorm.ramified
#print axioms FourSquareRefinement.Blade.excludedBad
#print axioms FourSquareRefinement.Blade.dTable
#print axioms FourSquareRefinement.Blade.simpleClass
#print axioms FourSquareRefinement.Blade.clearCore
#print axioms FourSquareRefinement.Blade.clearNorm
#print axioms FourSquareRefinement.Blade.parityMetric
#print axioms FourSquareRefinement.Blade.entryFour
#print axioms FourSquareRefinement.Blade.entryEq
#print axioms FourSquareRefinement.Blade.clearFour
#print axioms FourSquareRefinement.Blade.tableTest
#print axioms FourSquareRefinement.Aux35.normSeven
#print axioms FourSquareRefinement.Aux35.switch
#print axioms FourSquareRefinement.Aux35.clean
#print axioms FourSquareRefinement.Aux35.character
#print axioms FourSquareRefinement.Aux35.orientation
#print axioms FourSquareRefinement.Aux35.orientFive
#print axioms FourSquareRefinement.Aux35.criterion
#print axioms FourSquareRefinement.Aux35.autoSign
#print axioms FourSquareRefinement.Aux35.build
#print axioms FourSquareRefinement.Aux35.ofSeven
#print axioms FourSquareRefinement.Blade.parityPair
#print axioms FourSquareRefinement.Blade.pairSigns
#print axioms FourSquareRefinement.Blade.complementRep
#print axioms FourSquareRefinement.Blade.meanBounds
#print axioms FourSquareRefinement.Blade.bothBounds
#print axioms FourSquareRefinement.Aux35.largeSector
#print axioms FourSquareRefinement.Aux35.large
#print axioms FourSquareRefinement.Aux35.ofFactor
#print axioms FourSquareRefinement.Aux35.of29
#print axioms FourSquareRefinement.Blade.fits.bound
#print axioms FourSquareRefinement.Blade.smallMean
#print axioms FourSquareRefinement.Aux67.orient
#print axioms FourSquareRefinement.Aux67.build
#print axioms FourSquareRefinement.Aux67.both
#print axioms FourSquareRefinement.Blade.primeTable
#print axioms FourSquareRefinement.Blade.primeRoot
#print axioms FourSquareRefinement.Core.ofBalance
#print axioms FourSquareRefinement.Aux67.ofBalance
#print axioms FourSquareRefinement.Aux35.sevenRep
#print axioms FourSquareRefinement.Aux35.small
#print axioms FourSquareRefinement.Aux35.split5
#print axioms FourSquareRefinement.Aux35.smallInert
#print axioms FourSquareRefinement.Aux35.residues
#print axioms FourSquareRefinement.Aux35.obstruction
#print axioms FourSquareRefinement.barriers
#print axioms FourSquareRefinement.branchReduction
#print axioms FourSquareRefinement.Pencil.reconstruct
#print axioms FourSquareRefinement.Pencil.clearTwo
#print axioms FourSquareRefinement.Pencil.sumIff
#print axioms FourSquareRefinement.Pencil.primary
#print axioms FourSquareRefinement.Pencil.ofSum
#print axioms FourSquareRefinement.Pencil.ofHalf
#print axioms FourSquareRefinement.Pencil.residue
#print axioms FourSquareRefinement.Pencil.split
#print axioms FourSquareRefinement.Pencil.obstruction
#print axioms FourSquareRefinement.Pencil.sphereBound
#print axioms FourSquareRefinement.Pencil.sphereGood
#print axioms FourSquareRefinement.Pencil.rotateSum
#print axioms FourSquareRefinement.Pencil.detPos
#print axioms FourSquareRefinement.Pencil.normIdentity
#print axioms FourSquareRefinement.Pencil.axisIdentity
#print axioms FourSquareRefinement.Pencil.fromEllipse
#print axioms FourSquareRefinement.Pencil.sector
#print axioms FourSquareRefinement.Pencil.detCop
#print axioms FourSquareRefinement.Pencil.secondDvd
#print axioms FourSquareRefinement.Pencil.orient
#print axioms FourSquareRefinement.Pencil.ofPrime
#print axioms FourSquareRefinement.Pencil.primitiveCop
#print axioms FourSquareRefinement.Pencil.getRotation
#print axioms FourSquareRefinement.Pencil.searchIff
#print axioms FourSquareRefinement.Pencil.rational
#print axioms FourSquareRefinement.Pencil.ofSearch
#print axioms FourSquareRefinement.Pencil.mixed
#print axioms FourSquareRefinement.Pencil.findReduced
#print axioms FourSquareRefinement.Pencil.bigDiv
#print axioms FourSquareRefinement.Pencil.getShort
#print axioms FourSquareRefinement.Pencil.shortIff
#print axioms FourSquareRefinement.Pencil.mirrorGood
#print axioms FourSquareRefinement.Pencil.mirrorFrom
#print axioms FourSquareRefinement.Pencil.mirrorShort
#print axioms FourSquareRefinement.Pencil.mirrorIff
