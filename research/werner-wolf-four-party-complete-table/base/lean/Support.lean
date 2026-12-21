import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

namespace Bell
noncomputable section
open Real

def score (a b : ℝ → ℝ) (x : ℝ) := (√(8*a x) + √(8*b x))/8

def Peak (a b : ℝ → ℝ) (r : ℝ) :=
  -1 ≤ r ∧ r ≤ 1 ∧ ∀ x : ℝ, -1 ≤ x → x ≤ 1 → 0 ≤ a x → 0 ≤ b x →
    score a b x ≤ score a b r

lemma support {a b : ℝ → ℝ} {x r p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ar : 0 ≤ a r) (br : 0 ≤ b r) (ax : 0 ≤ a x) (bx : 0 ≤ b x)
    (eq : p^2*b r = q^2*a r) (le : q*a x + p*b x ≤ q*a r + p*b r) :
    score a b x ≤ score a b r := by
  have A := Real.sq_sqrt (show 0 ≤ 8*a r by positivity)
  have B := Real.sq_sqrt (show 0 ≤ 8*b r by positivity)
  have C := Real.sq_sqrt (show 0 ≤ 8*a x by positivity)
  have D := Real.sq_sqrt (show 0 ≤ 8*b x by positivity)
  have match' : q*√(8*a r) = p*√(8*b r) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,A,B]
    linear_combination -8 * eq
  unfold score
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply le_of_mul_le_mul_left _ (mul_pos hp hq)
  have ident (u v : ℝ) : p*q*(u+v)^2 = (p+q)*(q*u^2+p*v^2)-(q*u-p*v)^2 := by ring
  rw [ident,ident,A,B,C,D,match',sub_self]
  linarith only [sq_nonneg (q*√(8*a x)-p*√(8*b x)),
    mul_le_mul_of_nonneg_left le (add_pos hp hq).le]

lemma linePos {l u x s t : ℝ} (hl : l ≤ x) (hu : x ≤ u) (hlt : l < u)
    (low : 0 ≤ s+t*l) (high : 0 ≤ s+t*u) : 0 ≤ s+t*x := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  linarith only [mul_nonneg (sub_nonneg.mpr hl) high, mul_nonneg (sub_nonneg.mpr hu) low]

end
end Bell
