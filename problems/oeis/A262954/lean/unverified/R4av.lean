import R4au
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}
open RedLog (pool mem_pool pool_sub)
open Straight (ps w)


open Real

theorem harm_low_one (hx : 0 < t) (hl : t < (n:ℝ)+1) :
    -(1/t) ≤ harm n - log t - eulerMascheroniConstant := by
  have he := (eulerMascheroniConstant_lt_eulerMascheroniSeq' (n+1)).le
  rw [eulerMascheroniSeq',if_neg (Nat.succ_ne_zero _),harmonic_succ] at he
  push_cast at he
  have ht := log_le_log hx hl.le
  have hv := one_div_le_one_div_of_le hx hl.le
  rw [one_div] at hv
  unfold harm
  linarith only [he,ht,hv]

theorem harm_one (hx : 0 < X) (hb : 0 < b) :
    |harm (X/b) - (log X-log b) - eulerMascheroniConstant| ≤ (b:ℝ)/X := by
  have hp : 0 < (X:ℝ)/b := by positivity
  have ht := Nat.lt_floor_add_one ((X:ℝ)/b)
  rw [Nat.floor_div_eq_div] at ht
  rw [← log_div (by positivity) (by positivity),show (b:ℝ)/X = 1/(X/(b:ℝ)) by field_simp,abs_le]
  exact ⟨harm_low_one hp ht,harm_up hp Nat.cast_div_le⟩

def ratio := eulerMascheroniConstant / log 2
def shift (X b : ℕ) := (1-ratio)*harm (X/b) + ratio*harm (X/(2*b))

theorem ratio_bound : 0 ≤ ratio ∧ ratio ≤ 1 := by
  have hp : 0 < log 2 := by linarith [log_two_gt_d9]
  rw [ratio]
  exact ⟨div_nonneg gamma_range.1 hp.le,(div_le_one hp).mpr
    (by linarith [log_two_gt_d9,eulerMascheroniConstant_lt_two_thirds])⟩

theorem shift_bound (hx : 0 < X) (hb : 0 < b) :
    |shift X b - (log X-log b)| ≤ 2*b/(X:ℝ) := by
  obtain ⟨h₀,h₁⟩ := ratio_bound
  have h₂ : ratio*log 2 = eulerMascheroniConstant :=
    div_mul_cancel₀ _ (by linarith [log_two_gt_d9])
  have he : shift X b - (log X-log b) =
      (1-ratio) * (harm (X/b) - (log X-log b) - eulerMascheroniConstant) +
      ratio * (harm (X/(2*b)) - (log X-log (↑(2*b:ℕ))) - eulerMascheroniConstant) := by
    rw [shift,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    linear_combination -h₂
  rw [he]
  apply le_trans (abs_add_le ..)
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-ratio),abs_of_nonneg h₀]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (harm_one hx hb) (by linarith))
    (mul_le_mul_of_nonneg_left (harm_one hx (by positivity : 0 < 2*b)) h₀))
  push_cast
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) b)]


def dual (r : ℕ → ℝ) (M : ℕ) :=
  ∑ d ∈ (pool 3 M).powerset, w (factor r) d * shift M (modulus d)

theorem dual_eq (hr : Suitable 3 M r) :
    dual r M =
      (1-ratio)*avg (coeff r (ps 0 M)) M + ratio*avg (coeff r (ps 0 M)) (M/2) := by
  rw [avg_expand hr le_rfl,avg_expand hr (Nat.div_le_self M 2),mul_sum,mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [shift,Nat.div_div_eq_div_mul]
  ring

theorem dual_lower (hr : Suitable 3 M r) (hm : 8 ≤ M) :
    29/24 ≤ dual r M := by
  rw [dual_eq hr]
  have hh {X : ℕ} (hx : 4 ≤ X) := avg_sharp (by omega) hr hx
  exact le_trans (le_of_eq (by ring)) (add_le_add
    (mul_le_mul_of_nonneg_left (hh (by omega : 4 ≤ M)) (sub_nonneg.mpr ratio_bound.2))
    (mul_le_mul_of_nonneg_left (hh (by omega : 4 ≤ M/2)) ratio_bound.1))

theorem dual_trunc (r : ℕ → ℝ) (M : ℕ) :
    dual r M = ∑ d ∈ short 3 M, w (factor r) d * shift M (modulus d) := by
  symm
  apply sum_subset (filter_subset ..)
  intro d hd he
  have hh : M < modulus d := lt_of_not_ge fun h => he (mem_filter.mpr ⟨hd,h⟩)
  simp [shift,harm,Nat.div_eq_of_lt hh,Nat.div_eq_of_lt (by omega : M < 2 * modulus d)]

theorem dual_error (hm : 0 < M) (hr : Suitable 3 M r) :
    |dual r M - Straight.area (pool 3 M) (factor r) (log M)| ≤
      2*total r 3 M/M := by
  rw [dual_trunc,area_trunc hm,← sum_sub_distrib,total,mul_sum,sum_div]
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun d hd => ?_
  have hs := (short_mem.mp hd).1
  have hv := Straight.mod_val (hs.trans (pool_sub ..))
  rw [← mul_sub,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (shift_bound hm hv) (abs_nonneg _))
  rw [abs_factor hr hs]
  exact le_of_eq (by field_simp)


theorem area_three (hm : 8 ≤ M) (hr : Suitable 3 M r) :
    5/24 ≤ Straight.area (pool 3 M) (factor r) (log M) := by
  have hp : 0 < M := by omega
  have he : 2*total r 3 M/M ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < M)).mpr (by linarith only [mass_half hr hm])
  have hu := (abs_le.mp ((dual_error hp hr).trans he)).2
  linarith only [hu,dual_lower hr hm]

theorem prediction_three (hn : 0 < n) : 5/24 ≤ RedLog.model n 3 := by
  apply le_trans (area_three (by omega : 8 ≤ 8*n+1) (roots_ok n 3 _))
  exact le_of_eq (sum_congr rfl fun d hd => congrArg (· * ramp (RedLog.scale n) d)
    (prod_congr rfl fun p hp => roots_factor n (mem_powerset.mp hd hp)))

end
end Uniform


end A262954
