import Across
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

def momentOrder (b j : ℕ) := b/(3*(j+1))+1
def momentSize (b j : ℕ) := max b (2*(j+1)*momentOrder b j)
def driftExp (b : ℕ) := 17*b/25

theorem order_bounds (hb : 18≤b) (hj : j<endB b) :
    b ≤ 3*((j+1)*momentOrder b j) ∧ 3*((j+1)*momentOrder b j) ≤ 2*b := by
  have hh := Nat.lt_mul_div_succ b (show 0<3*(j+1) by omega)
  have he := Nat.mul_div_le b (3*(j+1))
  rw [momentOrder,← mul_assoc]
  refine ⟨hh.le,?_⟩
  by_cases h : 3*(j+1)≤b
  · rw [mul_add,mul_one];omega
  rw [Nat.div_eq_of_lt (by omega : b<3*(j+1)),zero_add,mul_one]
  unfold endB at hj
  omega

theorem size_exponent (hb : 18≤b) (hw : 64≤w) (hl : 65536*w≤j) (hj : j<endB b) :
    momentSize b j + (6+404*w*3)*momentOrder b j ≤ j*momentOrder b j + driftExp b := by
  obtain ⟨h₀,h₁⟩ := order_bounds hb hj
  have hs := Nat.mul_le_mul_right (momentOrder b j)
    (by omega : 50*(7+404*w*3) ≤ j+1)
  rw [← mul_assoc 3, mul_assoc 3] at h₀ h₁
  rw [mul_assoc,show 7+404*w*3=1+(6+404*w*3) by omega,add_mul,one_mul,add_mul j 1,one_mul] at hs
  rw [add_mul,one_mul] at h₀ h₁
  rw [momentSize,mul_assoc,add_mul,one_mul,driftExp]
  omega

theorem order_mesh (hb : b≤2^w) (hw : 64≤w) (j : ℕ) : momentOrder b j ≤ meshSize w := by
  apply le_trans (b:=2^(w+1))
  · unfold momentOrder
    rw [pow_succ]
    have := Nat.div_le_self b (3*(j+1))
    have h : 0<2^w := by positivity
    omega
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem extend_grid (b j : ℕ) :
    RootMoment.Grid (2^(j+1)) (2^momentSize b j) (2*momentOrder b j) := by
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,← mul_assoc,mul_comm (j+1) 2]
  exact Nat.pow_le_pow_right (by decide) (le_max_right ..)

end
end A262954.Window
