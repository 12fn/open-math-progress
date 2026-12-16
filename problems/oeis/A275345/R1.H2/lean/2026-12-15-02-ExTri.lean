import ExplicitG
import ThreeG
import Conjugate
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma tri_relation {K : Type*} [Field K] [CharZero K] {w : K} (hw : w ≠ 0) {b : ℕ}
    (he : aeval w (gen ({b+1,1,1} : Multiset ℕ).sum (counts {b+1,1,1})) =
      aeval w (gen ({b,3} : Multiset ℕ).sum (counts {b,3}))) :
    4 + (((b : K)+1)^2-3*b*(b-1)/2)*w - (b : K)*(b-1)*(b-2)/6*w^2 = 0 := by
  rw [first_poly,second_poly,Nat.cast_add,Nat.cast_one] at he
  apply mul_left_cancel₀ hw
  rw [mul_zero]
  linear_combination he

lemma tri_small {u : ℝ} {b : ℕ} (hb : 3 ≤ b) (hb' : b ≤ 5)
    (h : MatchAt ({b+1,1,1} : Multiset ℕ) {b,3} u) : False := by
  have hr := tri_relation h.hu.ne' h.gen_eval
  have h1 := h.hu
  have h2 := h.hv
  interval_cases b <;> norm_num at hr <;> nlinarith

lemma tri_large_ineq (x : ℝ) (hx : 6 ≤ x) :
    4 + |(x+1)^2-3*x*(x-1)/2| < x*(x-1)*(x-2)/6 := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  rw [← lt_sub_iff_add_lt', abs_lt]
  constructor <;> nlinarith [sq_nonneg y,show 0 ≤ y^3 by positivity]

lemma tri_large {u : ℝ} {b : ℕ} (hb : 6 ≤ b)
    (h : MatchAt ({b+1,1,1} : Multiset ℕ) {b,3} u) : False := by
  obtain ⟨w,hw,_,he⟩ := h.outside
  have hw0 : w ≠ 0 := by intro hw0; norm_num [hw0] at hw
  have hr := tri_relation hw0 he
  let L : ℝ := ((b : ℝ)+1)^2-3*b*(b-1)/2
  let M : ℝ := (b : ℝ)*(b-1)*(b-2)/6
  have hM : 4 + |L| < M := tri_large_ineq _ (by exact_mod_cast hb)
  have hm : (M : ℂ) = 4 * (w⁻¹)^2 + (L : ℂ) * w⁻¹ := by
    unfold M L
    push_cast
    apply mul_right_cancel₀ (pow_ne_zero 2 hw0)
    rw [add_mul, mul_assoc (4 : ℂ), inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hw0), mul_one,
      mul_assoc _ w⁻¹, pow_two w, ← mul_assoc w⁻¹ w w, inv_mul_cancel₀ hw0,one_mul]
    linear_combination -hr
  have hi : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw
  have hle := norm_add_le (4 * (w⁻¹)^2) ((L : ℂ) * w⁻¹)
  rw [← hm, norm_mul,norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at hle
  rw [show ‖(4 : ℂ)‖ = 4 by norm_num] at hle
  exact hM.not_ge ((le_abs_self M).trans (hle.trans
    (add_le_add (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg _) hi))
      (mul_le_of_le_one_right (abs_nonneg _) hi))))


end
end Granvik
