import DiskBounds
import Kronecker
import ClosedDisk

namespace PiPrefix
open Polynomial OMA.S_oeis_a175799 Coeffs

theorem disk_certificate {r : ℚ} (hr : 0 < r) (h1 : r < 1) (S t : ℕ) (digit : ℕ → ℕ)
    (hd : ∀ k < t, digit k = d k) (A B U V C : List ℤ)
    (hU : approxList r S digit 1 0 t = U) (hV : approxList r S digit 0 1 t = V)
    (hid : ∀ w : ℂ, value w A * value w U + value w B * value w V = value w C)
    (hm : (mass A : ℚ) * approxBudget r S 1 0 t + (mass B : ℚ) * approxBudget r S 0 1 t <
      (margin C : ℚ)) {n : ℕ} (ht : t ≤ n+1) {z : ℂ} (hz : (complexPrefix n).IsRoot z)
    (hdz : (complexPrefix n).derivative.IsRoot z) : (r : ℝ) < ‖z‖ := by
  by_contra! hsmall
  let w := z / (r : ℂ)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hw : ‖w‖ ≤ 1 := by
    dsimp [w]; rw [norm_div, Complex.norm_ratCast, abs_of_pos hr']
    exact (div_le_one hr').mpr hsmall
  have hwz : (r : ℂ)*w = z := by dsimp [w]; field_simp
  have hu := norm_approx_at_zero hr.le h1 S digit 1 0 t n ht hw hd (by
    rw [hwz, prefixSum_zero_weight]; exact hz)
  have hv := norm_approx_at_zero hr.le h1 S digit 0 1 t n ht hw hd (by
    rw [hwz, prefixSum_linear_weight]; change z*(complexPrefix n).derivative.eval z = 0
    rw [show (complexPrefix n).derivative.eval z = 0 from hdz, mul_zero])
  rw [hU] at hu
  rw [hV] at hv
  have hc := margin_le w hw C
  rw [← hid] at hc
  have hh := hc.trans (norm_add_le ..)
  rw [norm_mul, norm_mul] at hh
  have ha := mul_le_mul (norm_value_le w hw A) hu (norm_nonneg _) (Nat.cast_nonneg _)
  have hb := mul_le_mul (norm_value_le w hw B) hv (norm_nonneg _) (Nat.cast_nonneg _)
  have hc' := hh.trans (add_le_add ha hb)
  exact (not_lt_of_ge hc') (by exact_mod_cast hm)

theorem no_common_zero_of_separable {n : ℕ} (hs : (P n).Separable) {z : ℂ}
    (hz : (complexPrefix n).IsRoot z) : ¬ (complexPrefix n).derivative.IsRoot z := by
  have h : (complexPrefix n).Separable := hs.map
  obtain ⟨A,B,hab⟩ := h
  intro hd
  have he := congrArg (eval z) hab
  simp only [eval_add, eval_mul, eval_one] at he
  change (complexPrefix n).eval z = 0 at hz
  change (complexPrefix n).derivative.eval z = 0 at hd
  simp [hz, hd] at he

end PiPrefix
