import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Filter Set
open scoped Topology
namespace HillTests

/-- The common zero exclusions are locally finite even on compacts
containing 0 in the scaled parameter. Witnesses may vary with the test. -/
theorem finite_bad {ι : Type*} [Finite ι] (f : ι → ℝ → ℝ)
    (an : ∀ i, AnalyticOnNhd ℝ (f i) univ)
    (wit : ∀ i, ∃ t, f i t ≠ 0) (K : Set ℝ) (hc : IsCompact K) :
    {t ∈ K | ∃ i, f i t = 0}.Finite := by
  have one (i : ι) : (K \ {t | f i t ≠ 0}).Finite := by
    apply hc.finite_sdiff_of_mem_codiscreteWithin
    apply codiscreteWithin_mono (subset_univ K)
    apply ((an i).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ).resolve_left
    intro h
    obtain ⟨t,ht⟩ := wit i
    exact ht (h (mem_univ t))
  refine (finite_iUnion one).subset ?_
  rintro t ⟨ht,i,hi⟩
  exact mem_iUnion.mpr ⟨i,ht,fun h => h hi⟩

/-- The polynomial evaluations used for the two endpoint slopes. -/
theorem slope {x y a b t : ℝ} (hb : b ≠ 0) :
    (a+t*b)^2 - (x+y)*(a+t*b) + x*y = 0 ↔
        (x-a)/b = t ∨ (y-a)/b = t := by
  rw [show (a+t*b)^2 - (x+y)*(a+t*b) + x*y =
            (x-a-t*b)*(y-a-t*b) by ring, mul_eq_zero,
          sub_eq_zero, sub_eq_zero, div_eq_iff hb, div_eq_iff hb]

/-- Implicit derivatives for distinct roots with given Vieta data. -/
theorem speed {x y dx dy da db : ℝ}
    (ha : da = dx + dy) (hb : db = dx*y + x*dy) :
    da*x-db = (2*x-(x+y))*dx ∧
    da^2*(x*y)-da*db*(x+y)+db^2 = (da*x-db)*(da*y-db) ∧
    (2*x-(x+y))^2 = (x+y)^2-4*(x*y) := by
  subst da db
  constructor
  · ring
  constructor <;> ring

/-- Symmetric numerators and denominators in (11). -/
theorem symmetric (x y da db : ℝ) :
    let a := x+y
    let b := x*y
    da^2*(a^2-2*b-2*b^2)-2*da*db*(a-a*b)+db^2*(2-a^2+2*b) =
      (da*x-db)^2*(1-y^2) + (da*y-db)^2*(1-x^2) ∧
    (1-a+b)*(1+a+b) = (1-x^2)*(1-y^2) := by
  dsimp
  constructor <;> ring

/-- Use l(x)^2 = D * (1-x^2) * v^2 where D = 4*pi^2*Delta. -/
theorem ratio {D s t v w X Y : ℝ}
    (hd : D ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hx : X^2 = D*s*v^2) (hy : Y^2 = D*t*w^2) :
    (X^2*t + Y^2*s)^2/((X*Y)^2*s*t) = (v/w+w/v)^2 := by
  rw [mul_pow X Y, hx, hy]
  field_simp

/-- A nonzero derivative numerator for (12) rules out zero curvature.
Here v and w are the two rotation velocities, F = B_s^2 and G = C_s. -/
theorem curvature {v w F G : ℝ → ℝ} {t a b c d : ℝ}
    (hv : HasDerivAt v a t) (hw : HasDerivAt w b t)
    (hF : HasDerivAt F c t) (hG : HasDerivAt G d t)
    (nv : v t ≠ 0) (nw : w t ≠ 0) (ng : G t ≠ 0)
    (eq : ∀ᶠ z in 𝓝 t, F z/G z = (v z/w z + w z/v z)^2)
    (test : c*G t-F t*d ≠ 0) : v t*b-w t*a ≠ 0 := by
  intro flat
  have z₁ : a*w t - v t*b = 0 := by linear_combination -flat
  have z₂ : b*v t - w t*a = 0 := by linear_combination flat
  have H := ((hv.div hw nw).add (hw.div hv nv)).pow 2
  have Z := (hF.div hG ng).unique
    (H.congr_of_eventuallyEq (f₁ := fun z => F z/G z) eq)
  simp only [z₁,z₂,zero_div,zero_add,mul_zero] at Z
  exact div_ne_zero test (pow_ne_zero _ ng) Z

end HillTests
#print axioms HillTests.finite_bad
#print axioms HillTests.slope
#print axioms HillTests.speed
#print axioms HillTests.symmetric
#print axioms HillTests.ratio
#print axioms HillTests.curvature
