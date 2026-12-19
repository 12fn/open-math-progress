import Example

noncomputable section
namespace Cube

set_option Elab.async false
set_option maxHeartbeats 4000000

local macro "finishP" : tactic => `(tactic| (simp only [VP, Matrix.cons_val]; norm_num [U, Fin.forall_fin_succ, LP, VP, Matrix.cons_val_two, Matrix.cons_val_three] <;> repeat' first | constructor | linarith))

theorem coversP (p : E) (h : p ∈ region LP) :
    ∃ i, ∀ u, LP u p = 0 → LP u (VP i) = 0 := by
  simp [region, LP, U, Fin.forall_fin_succ] at h
  rcases lt_trichotomy (p 3) (p 2) with lt | eq | gt
  · refine ⟨4,?_⟩; finishP
  · by_cases x : 1 ≤ p 0
    · by_cases y : 1 ≤ p 1
      · by_cases z : 1 ≤ p 2
        · refine ⟨10,?_⟩; finishP
        · refine ⟨9,?_⟩; finishP
      · by_cases z : 1 ≤ p 2
        · refine ⟨8,?_⟩; finishP
        · refine ⟨6,?_⟩; finishP
    · by_cases y : 1 ≤ p 1
      · by_cases z : 1 ≤ p 2
        · refine ⟨5,?_⟩; finishP
        · refine ⟨3,?_⟩; finishP
      · by_cases z : 1 ≤ p 2
        · refine ⟨2,?_⟩; finishP
        · refine ⟨0,?_⟩; finishP
  · by_cases x : 1 ≤ p 0
    · refine ⟨7,?_⟩; finishP
    · refine ⟨1,?_⟩; finishP
local macro "finishQ" : tactic => `(tactic| (simp only [VQ, Matrix.cons_val]; norm_num [U, Fin.forall_fin_succ, LQ, VQ, Matrix.cons_val_two, Matrix.cons_val_three] <;> repeat' first | constructor | linarith))

theorem coversQ (p : E) (h : p ∈ region LQ) :
    ∃ i, ∀ u, LQ u p = 0 → LQ u (VQ i) = 0 := by
  simp [region, LQ, U, Fin.forall_fin_succ] at h
  rcases lt_trichotomy (p 0 + p 2) 1 with lt | eq | gt
  · by_cases up : 2 ≤ p 0 + 2*p 1 + p 2
    · refine ⟨7,?_⟩; finishQ
    · refine ⟨1,?_⟩; finishQ
  · by_cases x : 1 ≤ p 0
    · by_cases y : 1 ≤ 2*p 1
      · by_cases w : 1 ≤ p 3
        · refine ⟨10,?_⟩; finishQ
        · refine ⟨9,?_⟩; finishQ
      · by_cases w : 1 ≤ p 3
        · refine ⟨5,?_⟩; finishQ
        · refine ⟨3,?_⟩; finishQ
    · by_cases y : 1 ≤ 2*p 1
      · by_cases w : 1 ≤ p 3
        · refine ⟨8,?_⟩; finishQ
        · refine ⟨6,?_⟩; finishQ
      · by_cases w : 1 ≤ p 3
        · refine ⟨2,?_⟩; finishQ
        · refine ⟨0,?_⟩; finishQ
  · refine ⟨4,?_⟩; finishQ

theorem certP : Cover LP VP RP :=
  ⟨linP, bddP, fun i u => (checkP i u).1, fun u i => (checkP i u).2, sepP.1, coversP⟩
theorem certQ : Cover LQ VQ RQ :=
  ⟨linQ, bddQ, fun i u => (checkQ i u).1, fun u i => (checkQ i u).2, sepQ.1, coversQ⟩

theorem hullP : region LP = convexHull ℝ (Set.range VP) := certP.hull
theorem hullQ : region LQ = convexHull ℝ (Set.range VQ) := certQ.hull

end Cube
