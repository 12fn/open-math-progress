import OneThird
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Plateau
open ZeroSpacing.Profile (scale price scale_pos scale_next price_drop price_anti
  deposit dues deposit_step deposit_end rank_sum eligible_scaled label_exists substantial)
def cap (t : ℕ) : ℚ := t/744 - 1/23 + 1/(t:ℚ)
def ceiling (t : ℕ) : ℚ :=
  scale t * (((t:ℚ)^2+20*(t+21))/744 - t/23 +
    1 - 40/66 + 20*(t+20)/66^2)

theorem cap_pos {t : ℕ} (ht : 46 ≤ t) : 0 ≤ cap t := by
  have hh : (46:ℚ) ≤ t := by exact_mod_cast ht
  have : (0:ℚ) ≤ 1/(t:ℚ) := by positivity
  unfold cap;linarith


theorem ceiling_at_cut : ceiling 63 + (Profile.price 46-Profile.price 63)/46 < 98/100 := by
  norm_num [Profile.price,ceiling,scale]
set_option maxHeartbeats 500000 in
theorem ceiling_next {t : ℕ} (ht : 46 ≤ t) :
    (Profile.price t - Profile.price (t+1))*cap t + ceiling (t+1) ≤ ceiling t := by
  have hh : 0 < (t:ℚ) := by exact_mod_cast (by omega : 0 < t)
  rw [price_drop ht,ceiling,ceiling,cap,scale_next (by omega),Nat.cast_add,Nat.cast_one]
  apply sub_nonneg.mp
  have hv := scale_pos t
  convert (show 0 ≤ scale t * 20 * ((t:ℚ)-66)^2/(21*66^2*t) by positivity) using 1
  field_simp
  ring

theorem ceiling_end {t : ℕ} (ht : 46 ≤ t) : Profile.price t * cap t ≤ ceiling t := by
  have hh : (46:ℚ) ≤ t := by exact_mod_cast ht
  have hv : 0 < (t:ℚ) := by linarith
  rw [Profile.price,cap,ceiling,mul_comm (t : ℚ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (scale_pos t).le
  rw [mul_add,mul_one_div_cancel hv.ne']
  linarith

variable {S : Finset ℕ} {x : ℕ → ℕ} {H t : ℕ}
theorem deposit_le (hu : ∀ i ∈ S, x i ≤ H)
    (hb : ∀ t, 46 ≤ t → t ≤ H → dues S x t ≤ cap t)
    (hl : 46 ≤ t) (ht : t ≤ H) : deposit S x t ≤ ceiling t := by
  induction ht using Nat.decreasingInduction with
  | self =>
    rw [deposit_end hu]
    exact (mul_le_mul_of_nonneg_left (hb H hl le_rfl)
      (mul_nonneg (by positivity) (scale_pos H).le)).trans (ceiling_end hl)
  | of_succ t ht ih =>
    have hh := mul_le_mul_of_nonneg_left (hb t hl ht.le) (sub_nonneg.mpr (price_anti hl))
    linarith only [hh,deposit_step S x t,ceiling_next hl,ih (by omega)]



theorem below_cut (he : ∀ t, 46 ≤ t → t < 63 → dues S x t ≤ 1/46)
    (hl : 46 ≤ t) (ht : t ≤ 63) :
    deposit S x t ≤ deposit S x 63 + (Profile.price t - Profile.price 63)/46 := by
  induction ht using Nat.decreasingInduction with
  | self => simp
  | of_succ t ht ih =>
    have hh := mul_le_mul_of_nonneg_left (he t hl ht) (sub_nonneg.mpr (price_anti hl))
    linarith only [hh,deposit_step S x t,ih (by omega)]
theorem scaled_sum {P : ℕ} (hp : 0 < P) (ht : 63 ≤ H)
    (hl : ∀ i ∈ S, 46 ≤ x i) (hu : ∀ i ∈ S, x i ≤ H)
    (hg : ∀ i ∈ S, (g i : ℚ) ≤ P * scale (x i))
    (hb : ∀ t, 46 ≤ t → t ≤ H → dues S x t ≤ cap t)
    (he : ∀ t, 46 ≤ t → t < 63 → dues S x t ≤ 1/46) :
    100 * (∑ i ∈ S, g i) < 98 * P := by
  have hx : ∑ i ∈ S, (g i : ℚ) ≤ (P:ℚ)*deposit S x 46 := by
    rw [deposit,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [max_eq_right (hl i hi),Profile.price,mul_comm (x i:ℚ),mul_assoc (scale _)]
    have hv : 0 < (x i:ℚ) := by exact_mod_cast (show 0 < x i by have := hl i hi;omega)
    rw [mul_one_div_cancel hv.ne',mul_one]
    exact hg i hi
  have hh : deposit S x 46 < 98/100 := by
    have hu' := deposit_le hu hb (by decide : 46 ≤ 63) ht
    exact (below_cut he (le_refl 46) (by decide)).trans_lt
      (lt_of_le_of_lt (add_le_add_left hu' _) ceiling_at_cut)
  have hv := hx.trans_lt (mul_lt_mul_of_pos_left hh (by exact_mod_cast hp))
  exact_mod_cast (show (100:ℚ)*(∑ i ∈ S,(g i:ℚ)) < 98*P by linarith)


end ZeroSpacing.Plateau



