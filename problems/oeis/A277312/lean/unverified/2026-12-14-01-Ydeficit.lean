import Ymod
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma deficit_calc {A P H L D r : ℝ} (hd : 1 ≤ D) (hr : 0 < r) (hl : 0 ≤ L)
    (hw : 80*D*r ≤ H) (ht : 4*D*(1+H) ≤ L)
    (ha : A*(H-20*r) ≤ P*H) (hp : P + L/D ≤ 1+L+H) :
    2*D*A + L ≤ 2*D*L := by
  have hd0 : 0 < D := by linarith
  have hh : 0 < H := by linarith [mul_le_mul_of_nonneg_right hd hr.le]
  have he : 0 < H-20*r := by linarith [mul_le_mul_of_nonneg_right hd hr.le]
  have hp' := mul_le_mul_of_nonneg_left hp hd0.le
  rw [mul_add,mul_div_cancel₀ _ hd0.ne'] at hp'
  apply le_of_mul_le_mul_right _ he
  linarith only [mul_le_mul_of_nonneg_left ha hd0.le,
    mul_le_mul_of_nonneg_right hp' hh.le,mul_le_mul_of_nonneg_right ht hh.le,
    mul_le_mul_of_nonneg_right hw hl,mul_nonneg hr.le hl]

lemma cap_budget {R : ℕ} (hr : 200 ≤ R) (hr' : 2*boostMod^2 ≤ R)
    (hx : (R:ℝ)^16 ≤ Real.log (sizeR R)) :
    80*reserve R*R ≤ Real.log (smoothCap R) ∧
    4*reserve R*(1+Real.log (smoothCap R)) ≤ Real.log (sizeR R) := by
  have hR : (200:ℝ) ≤ R := by exact_mod_cast hr
  have h1 : (1:ℝ) ≤ R := by linarith
  have hh : Real.log (smoothCap R) = (R:ℝ)^5 * Real.log 2 := by
    rw [smoothCap,Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
  have hb := reserve_upper hr'
  constructor
  · rw [hh]
    have he : 80 ≤ (R:ℝ)*Real.log 2 := by nlinarith [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (R:ℝ)^4 by positivity),
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) R)]
  · have ha : 1+Real.log (smoothCap R) ≤ 2*(R:ℝ)^5 := by
      have h0 := one_le_pow₀ h1 (n:=5)
      nlinarith [Real.log_two_lt_d9]
    have hl := log_nat_nonneg (smoothCap R)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤4)) ha
      (by positivity) (by positivity)).trans ?_
    refine le_trans ?_ ((pow_le_pow_right₀ h1 (by decide : 9 ≤ 16)).trans hx)
    linarith only [mul_le_mul_of_nonneg_right (by linarith : (8:ℝ) ≤ R)
      (show 0 ≤ (R:ℝ)^8 by positivity)]

theorem model_deficit :
    ∀ᶠ R : ℕ in atTop,
      2*reserve R*modelTotal (sizeR R) + Real.log (sizeR R) ≤
        2*reserve R*Real.log (sizeR R) := by
  filter_upwards [packed_reserve,sound_level,log_size_upper,eventually_ge_atTop 200,
    eventually_ge_atTop (2*boostMod^2)] with R hp hh hx hr hr'
  have hr1 : 1 ≤ R := by omega
  obtain ⟨hw,ht⟩ := cap_budget hr hr' hh
  exact deficit_calc (reserve_ge hr1) (by positivity) (log_nat_nonneg _) hw ht
    (pack_le hr1 (smoothCap_pos R) hx) hp
#print axioms model_deficit
end OMA.A277312
