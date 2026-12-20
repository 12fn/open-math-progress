import Shift
noncomputable section
namespace Gasket
open Real Filter Topology

def leading (n : ℕ) := (n:ℝ) * (log n-1) + 2*√(n:ℝ)
def approxI (n : ℕ) := leading n - 1/2 - log 2 + 7/12*t n - 7/24*(t n)^2
def scalar (A : ℝ) := ∀ n : ℕ, 0 < n →
    |2*log (invCount n) - approxI n| ≤ A*(t n)^3

lemma main_diff {n m : ℕ} (hm : 0 < m) (hn : n = m+1) :
    |(n:ℝ)*(log n-1) - (m:ℝ)*(log m-1) - (log n - (t n)^2/2)| ≤ 2*(t n)^3 := by
  have hn' : 0 < n := by omega
  have hp : 0 < (n:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  have he : (n:ℝ) = m+1 := by exact_mod_cast hn
  have hx : |1/(n:ℝ)| < 1 := by rw [abs_of_pos (by positivity), div_lt_one hp]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 2
  have h' : 1-1/(n:ℝ) = m/n := by field_simp; linarith
  rw [abs_of_pos (by positivity : 0 < 1/(n:ℝ)), h', log_div hm'.ne' hp.ne'] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := mul_le_mul_of_nonneg_left h hm'.le
  rw [← show ∀ a : ℝ, |(m:ℝ) * a| = m * |a| from fun a => by rw [abs_mul, abs_of_pos hm']] at hh
  have e : (m:ℝ) * (((n:ℝ)^3)⁻¹ / (m / (n:ℝ))) = (t n)^4 := by
    rw [show (t n)^4 = ((t n)^2)^2 by ring, t_sq hn']
    field_simp
  have hl := small_t hn'
  have hv : (t n)^4 ≤ (t n)^3 := by
    rw [pow_succ _ 3]
    exact mul_le_of_le_one_right (by unfold t; positivity) hl
  rw [e] at hh
  have hq : (n:ℝ) * (t n)^4 = (t n)^2 := by
    linear_combination (t n)^2 * nt hn'
  have ht := nt hn'
  have he' : (m:ℝ) = n-1 := by linarith
  have ht' : (n:ℝ)⁻¹ = (t n)^2 := by rw [t_sq hn', one_div]
  rw [← inv_pow, ht', he', abs_le] at hh
  rw [he', abs_le]
  constructor <;> linarith [show 0 ≤ (t n)^4 by positivity]

lemma root_diff {n m : ℕ} (hm : 0 < m) (hn : n = m+1) :
    |2*√(n:ℝ)-2*√(m:ℝ)-t n| ≤ (t n)^3 := by
  have hn' : 0 < n := by omega
  have ht := t_pos hn'
  have he : (n:ℝ) = m+1 := by exact_mod_cast hn
  have h : (√(n:ℝ)-√(m:ℝ))*(√(n:ℝ)+√(m:ℝ)) = 1 := by
    nlinarith [sq_sqrt (show 0 ≤ (n:ℝ) by positivity), sq_sqrt (show 0 ≤ (m:ℝ) by positivity)]
  have hp : 0 < √(n:ℝ)+√(m:ℝ) := by positivity
  have hi : t n * √(n:ℝ) = 1 := inv_mul_cancel₀ (by positivity)
  have hb : √(n:ℝ)-√(m:ℝ) ≤ t n := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith [mul_nonneg ht.le (sqrt_nonneg (m:ℝ))]
  have h₁ : 0 ≤ √(n:ℝ)-√(m:ℝ) := sub_nonneg.mpr (sqrt_le_sqrt (by linarith))
  have hx : 2*√(n:ℝ)-2*√(m:ℝ)-t n = t n * (√(n:ℝ)-√(m:ℝ))^2 := by
    linear_combination (t n)*h - 2*(√(n:ℝ)-√(m:ℝ))*hi
  rw [hx, abs_of_nonneg (by positivity), pow_succ' _ 2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ hb 2) ht.le

theorem ratio {A : ℝ} (ha : 0 ≤ A) (hs : scalar A) : RatioEstimate (9*A+6) := by
  intro n hn
  by_cases h : n = 1
  · rw [h]
    norm_num [lr, invCount, t]
    linarith
  let m := n-1
  have hm : 0 < m := by unfold m; omega
  have he : n = m+1 := by unfold m; omega
  have h₁ := abs_le.mp (main_diff hm he)
  have h₂ := abs_le.mp (root_diff hm he)
  obtain ⟨hh,h₃,h₄,_⟩ := changes hm he
  norm_num at hh h₃ h₄
  have hs₁ := abs_le.mp (hs n hn)
  have hs₂ := abs_le.mp ((hs m hm).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (t_pos hm).le hh 3) ha))
  unfold approxI leading at hs₁ hs₂
  rw [abs_le] at h₃ h₄ ⊢
  unfold lr
  rw [show n-1 = m from rfl]
  constructor <;> linarith [show 0 ≤ (t n)^3 by unfold t; positivity]

end Gasket
#print axioms Gasket.ratio
