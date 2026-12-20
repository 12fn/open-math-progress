import Constants
import Bounds
namespace Pent
noncomputable section

structure Square where
  x : ℝ
  y : ℝ
  c : ℝ
  s : ℝ

def spanQ (c s u v : ℝ) := |u*c-v*s| + |u*s+v*c|
def F (a : Square) (u v : ℝ) := u*a.x + v*a.y + spanQ a.c a.s u v
def sideLen (a : Square) := 2*√(a.c^2+a.s^2)

structure Inside (a : Square) : Prop where
  base : F a 0 (-1) ≤ R
  left : F a (-1) (-p) ≤ D
  right : F a 1 (-p) ≤ D
  roofL : F a (-r) 1 ≤ T
  roofR : F a r 1 ≤ T

def Sep (a b : Square) (u v : ℝ) := F a u v + F b (-u) (-v) ≤ 0
def Packed (a b : Square) :=
  Inside a ∧ Inside b ∧ ∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ Sep a b u v

lemma scale (a : Square) (u v k : ℝ) (hk : 0 ≤ k) :
    F a (k*u) (k*v) = k*F a u v := by
  unfold F spanQ
  rw [show k*u*a.c-k*v*a.s = k*(u*a.c-v*a.s) by ring,
      show k*u*a.s+k*v*a.c = k*(u*a.s+v*a.c) by ring,
      abs_mul, abs_mul, abs_of_nonneg hk]
  ring

lemma negSpan (c s u v : ℝ) : spanQ c s (-u) (-v) = spanQ c s u v := by
  unfold spanQ
  rw [show -u*c - -v*s = -(u*c-v*s) by ring,
      show -u*s + -v*c = -(u*s+v*c) by ring, abs_neg, abs_neg]

def Rep (c s : ℝ) := ∃ a z h : ℝ, 0 ≤ a ∧ |z| ≤ 1 ∧ h^2 = 1+z^2 ∧
    1 ≤ h ∧ 2*√(c^2+s^2) = 2*a*h ∧ ∀ u v, spanQ c s u v = a * W z u v

lemma repCore (c s : ℝ) (h : |s| ≤ |c|) : Rep c s := by
  obtain ⟨z,hz,e⟩ : ∃ z, |z| ≤ 1 ∧ s = c*z := by
    by_cases hc : c = 0
    · rw [hc, abs_zero, abs_nonpos_iff] at h
      exact ⟨0, by simp, by simp [h]⟩
    · refine ⟨s/c, ?_, (mul_div_cancel₀ _ hc).symm⟩
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hc), one_mul]
      exact h
  subst s
  have hx : 0 ≤ 1+z^2 := by positivity
  refine ⟨|c|, z, √(1+z^2), abs_nonneg _, hz, Real.sq_sqrt hx,
    (Real.le_sqrt (by norm_num) hx).mpr (by nlinarith [sq_nonneg z]), ?_, ?_⟩
  · rw [show c^2+(c*z)^2 = c^2*(1+z^2) by ring, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq_eq_abs, mul_assoc]
  · intro u v
    unfold spanQ W
    rw [show u*c-v*(c*z) = c*(u-v*z) by ring,
        show u*(c*z)+v*c = c*(u*z+v) by ring, abs_mul, abs_mul, mul_add]

lemma repAll (c s : ℝ) : Rep c s := by
  rcases le_total |s| |c| with h|h
  · exact repCore c s h
  obtain ⟨a,z,w,ha,hz,e,f,g,k⟩ := repCore s (-c) (by rw [abs_neg]; exact h)
  refine ⟨a,z,w,ha,hz,e,f,?_,?_⟩
  · rw [neg_sq, add_comm (s^2)] at g
    exact g
  · intro u v
    rw [← k]
    unfold spanQ
    rw [show u*s-v*(-c) = u*s+v*c by ring, show u*(-c)+v*s = -(u*c-v*s) by ring,
        abs_neg, add_comm]
end
end Pent
