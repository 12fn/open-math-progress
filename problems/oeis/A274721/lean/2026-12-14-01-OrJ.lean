import OrI
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation OMA.A274721.Near

def A₀ := (-Complex.I)*α^16
theorem unit_a : ‖A₀‖ = 1 := by simp [A₀,norm_alpha]

theorem return_calc :
    let z := (-I)*J^16 - star J^16
    (0:ℤ) < z.norm ∧ 68^2*z.norm ≤ 17^16 := by
  decide +kernel

theorem return_est : A₀ ≠ 1 ∧ 68*‖A₀-1‖ ≤ 1 := by
  have h := return_calc
  let z := (-I)*J^16 - star J^16
  have h' : (0:ℝ) < z.norm ∧ (68:ℝ)^2*(z.norm:ℝ) ≤ 17^16 := by exact_mod_cast h
  have e : z.norm = ‖A₀-1‖^2 * (17:ℝ)^16 := by
    have e' : ι z = (A₀-1) * ι (star J)^16 := by
      rw [show z = _ from rfl,map_sub,map_mul,map_neg,map_I,map_pow,map_pow,A₀,α,div_pow]
      have := pibar_ne
      field_simp
    rw [← mag_sq]
    change ‖ι z‖^2 = _
    rw [e',norm_mul,mul_pow,norm_pow,length_star,← pow_mul,Nat.mul_comm 16,
      pow_mul,norm_pi]
  rw [e,← mul_assoc] at h'
  constructor
  · intro he
    simp [he] at h'
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow]
    exact (mul_le_iff_le_one_left (by positivity : (0:ℝ)<17^16)).mp h'.2

theorem a_ne : A₀ ≠ 0 := norm_pos_iff.mp (by rw [unit_a]; norm_num)
theorem a_one : A₀ ≠ 1 := return_est.1

theorem a_bounds : ‖(1+A₀)/2‖ ≤ 1 ∧ (1+A₀)/2 ≠ 0 ∧ ‖(1-A₀)/2‖ ≤ 1/136 := by
  rw [norm_div,norm_div,Complex.norm_ofNat,norm_sub_rev]
  refine ⟨?_,?_,?_⟩
  · have := norm_add_le (1:ℂ) A₀
    rw [unit_a,norm_one] at this
    linarith
  · apply div_ne_zero _ (by norm_num)
    intro h
    have g := return_est.2
    rw [show A₀ = -1 by linear_combination h,show (-1:ℂ)-1 = -2 by norm_num,
      norm_neg,Complex.norm_ofNat] at g
    norm_num at g
  · linarith [return_est.2]

theorem tiny {L : ℕ} {c : GaussianInt} (h : (J^(32*L)*c).im = -1)
    (hl : 10 ≤ L) {j : ℕ} (hj : j < 12) :
    ‖twist (32*L) c ^ j - 1‖ ≤ (1/42:ℝ)^(12*L) := by
  have e : (j:ℝ) * 2 ≤ (3/2:ℝ)^L := by
    have : (j:ℝ) < 12 := by exact_mod_cast hj
    exact le_trans (b:=(3/2:ℝ)^10) (by linarith) (pow_le_pow_right₀ (by norm_num) hl)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (103/25)^(32*L) by positivity)
  calc
    _ ≤ ((j:ℝ)*‖twist (32*L) c - 1‖)*(103/25:ℝ)^(32*L) :=
      mul_le_mul_of_nonneg_right (diff_pow _ (norm_w h) _) (by positivity)
    _ ≤ (3/2:ℝ)^L := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (Sharp.diff_w h)
      (by positivity : (0:ℝ) ≤ j)).trans e
    _ ≤ _ := by
      rw [pow_mul,pow_mul,← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end
end OMA.A274721.Rotation
