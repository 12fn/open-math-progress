import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Six
abbrev Vec := Fin 15 → ℝ
def travel (v D : Vec) : ℝ := ∑ e, v e * D e

-- b is the indicator of a library column. Only its algebraic role is needed.
structure Packing (D w : Vec) (L : ℝ) where
  n : ℕ
  d : ℝ
  a : Fin n → ℝ
  b : Fin n → ℝ
  col : Fin n → Vec
  den : 0 < d
  pos : ∀ i, 0 < a i
  valid : ∀ i, b i * L ≤ travel (col i) D
  cap : ∀ e, ∑ i, a i * col i e ≤ d * w e
  ratio : 193 * d ≤ 202 * ∑ i, a i * b i

variable {D w : Vec} {L : ℝ}

theorem packed (p : Packing D w L) (hd : ∀ e, 0 ≤ D e) :
    (∑ i, p.a i * p.b i) * L ≤ ∑ i, p.a i * travel (p.col i) D ∧
    (∑ i, p.a i * travel (p.col i) D) ≤ p.d * travel w D := by
  constructor
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (p.valid i) (p.pos i).le
  · unfold travel
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (p.cap e) (hd e)

theorem guarantee (p : Packing D w L) (hd : ∀ e, 0 ≤ D e) (hl : 0 ≤ L) :
    193 * L ≤ 202 * travel w D := by
  have h := (packed p hd).1.trans (packed p hd).2
  apply le_of_mul_le_mul_left _ p.den
  linarith only [h, mul_le_mul_of_nonneg_right p.ratio hl]

theorem tight (p : Packing D w L) (hd : ∀ e, 0 ≤ D e) (hl : 0 < L)
    (he : 193 * L = 202 * travel w D) :
    193 * p.d = 202 * ∑ i, p.a i * p.b i ∧
    ∀ i, p.b i * L = travel (p.col i) D := by
  obtain ⟨h₁,h₂⟩ := packed p hd
  have h₃ := congrArg (fun x : ℝ => p.d * x) he
  change p.d * (193 * L) = p.d * (202 * travel w D) at h₃
  constructor
  · apply le_antisymm p.ratio
    apply le_of_mul_le_mul_right _ hl
    linarith only [h₁,h₂,h₃]
  · have eq : (∑ i, p.a i * p.b i) * L = ∑ i, p.a i * travel (p.col i) D := by
      linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right p.ratio hl.le]
    rw [Finset.sum_mul] at eq
    intro j
    by_contra h
    have hlt := lt_of_le_of_ne (p.valid j) h
    apply ne_of_lt _ eq
    apply Finset.sum_lt_sum
    · intro i _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (p.valid i) (p.pos i).le
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left hlt (p.pos j)

def Minimum (W : Vec → Prop) (D : Vec) (X : ℝ) : Prop :=
  (∃ w, W w ∧ travel w D = X) ∧ ∀ v, W v → X ≤ travel v D

theorem allSchedules {W : Vec → Prop} {X : ℝ}
    (hx : Minimum W D X) (hd : ∀ e, 0 ≤ D e) (hl : 0 ≤ L)
    (cover : ∀ w, W w → Nonempty (Packing D w L)) :
    193 * (L - X) ≤ 9 * X := by
  obtain ⟨w,hw,rfl⟩ := hx.1
  obtain ⟨p⟩ := cover w hw
  linarith only [guarantee p hd hl]

theorem attained {X : ℝ} (bound : 193 * (L - X) ≤ 9 * X)
    (lineCost : L = 1616) (witnessCost : X ≤ 1544) :
    X = 1544 ∧ 193 * (L - X) = 9 * X := by
  constructor <;> linarith

#print axioms guarantee
#print axioms tight
#print axioms allSchedules
#print axioms attained
end Six
