import FormalConjecturesForMathlib.Geometry.«2d»
import HyperbolaBadB

open EuclideanGeometry Finset
open CircumradiusBarrier (OnCircleOfRadius)
open scoped Classical

namespace SharedEdgeObstruction

lemma general_position : InGeneralPosition (HyperbolaFive.X : Set ℝ²) := by
  constructor
  · exact HyperbolaFive.X_nontrilinear
  · exact HyperbolaFive.X_no_four_concyclic

/-- The separate shared-edge budget needed after the bound 407925 is false. -/
theorem shared_edge_budget_is_false :
    ¬ (∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
      ((X.powersetCard 5).filter (fun Y =>
        ∃ T ∈ Y.powersetCard 3, ∃ U ∈ Y.powersetCard 3,
          T ≠ U ∧ (T ∩ U).card = 2 ∧ ∃ r : ℝ,
            OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card ≤ 27972) := by
  intro h
  have hh := h HyperbolaFive.X HyperbolaFive.X_card general_position
  change HyperbolaBadB.badB.card ≤ 27972 at hh
  have hl := HyperbolaBadB.badB_lower
  omega

/-- The proposed stronger four-point multiplicity bound is also false. -/
theorem four_point_budget_is_false :
    ¬ (∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
      ((X.powersetCard 4).filter (fun D =>
        ∃ T ∈ D.powersetCard 3, ∃ U ∈ D.powersetCard 3,
          T ≠ U ∧ ∃ r : ℝ, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card ≤ 847) := by
  intro h
  have hh := h HyperbolaFive.X HyperbolaFive.X_card general_position
  change HyperbolaFive.bad4.card ≤ 847 at hh
  have hl := HyperbolaFive.bad4_lower
  omega

#print axioms general_position
#print axioms shared_edge_budget_is_false
#print axioms four_point_budget_is_false
end SharedEdgeObstruction
