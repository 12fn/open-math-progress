import R3ao
open OMA.S_oeis_a262954
namespace A262954

namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

theorem extend (hz : 0 < Z) (hl : 0 < Real.log Z) (hx : 0 < X)
    (hu : 1 ≤ U) (ha : Valid Z X a)
    {c : ℝ} (hc : 0 < c) (he : loss Z X a ≤ Real.log Z*c/4)
    (h₁ : Real.log Z ≤ u) (h₂ : ∀ v, 0 ≤ v → v ≤ u → v ≤ t → c ≤ part (ps Z X) a v)
    (ht : 0 ≤ t) (htx : t ≤ Real.log X) (htu : t ≤ U * Real.log Z)
    (ht' : t ≤ u + Real.log Z/2) :
    c/(4*U) ≤ part (ps Z X) a t := by
  obtain ⟨v,hv,hvt,hb⟩ := part_min (ps Z X) a ht
  have hp : 0 < 4*U := by linarith
  apply le_trans _ (hb t ht le_rfl)
  by_cases h : v ≤ u
  · exact le_trans (div_le_self hc.le (by linarith)) (h₂ v hv h hvt)
  have h₃ : Real.log Z ≤ v := h₁.trans (le_of_not_ge h)
  have hd := delay hz hx ha (hvt.trans htx) (fun w hw h' =>
    hc.le.trans (h₂ w hw (by linarith) (by linarith)))
  have hf := area_lower (ps Z X) a (u:=v-Real.log Z) (v:=v-Real.log Z/2)
    (by linarith) (fun w hw h' => h₂ w (by linarith) (by linarith) (by linarith))
  have hg := area_lower (ps Z X) a (u:=v-Real.log Z/2) (v:=v)
    (by linarith) (fun w hw h' => hb w (by linarith) (h'.trans hvt))
  have hi : Real.log Z*c/4 ≤ (v-Real.log Z/2)*part (ps Z X) a v := by
    linarith only [hd,hf,hg,he]
  have hj : 0 ≤ part (ps Z X) a v := by
    by_contra! hn
    have hm := mul_neg_of_pos_of_neg (by linarith : 0 < v-Real.log Z/2) hn
    exact ((show 0 < Real.log Z*c/4 by positivity).trans_le hi).not_ge hm.le
  have hk := mul_le_mul_of_nonneg_right
    (by linarith : v-Real.log Z/2 ≤ U*Real.log Z) hj
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ hl
  linarith only [hi,hk]


theorem part_steps (hz : 0 < Z) (hl : 0 < Real.log Z) (hx : 0 < X)
    (hu : 1 ≤ U) (ha : Valid Z X a) (k : ℕ)
    (he : loss Z X a ≤ Real.log Z*(1/(4*U))^k/4)
    (ht : 0 ≤ t) (htx : t ≤ Real.log X) (htu : t ≤ U * Real.log Z)
    (ht' : t ≤ Real.log Z + k*(Real.log Z/2)) :
    (1/(4*U))^k ≤ part (ps Z X) a t := by
  have hp : 0 < 4*U := by linarith
  induction k generalizing t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at ht'
    rw [part_start hz a ht ht',pow_zero]
  | succ k ih =>
    have hs : (1/(4*U))^(k+1) ≤ (1/(4*U))^k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (div_le_self (by norm_num) (by linarith))
    have he' := he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hl.le) (by norm_num))
    rw [pow_succ,← mul_div_assoc,mul_one]
    refine extend hz hl hx hu ha (by positivity) he'
      (u:=Real.log Z + k*(Real.log Z/2)) (by simp; positivity) ?_ ht htx htu ?_
    · exact fun v hv hv' hv'' => ih he' hv (hv''.trans htx) (hv''.trans htu) hv'
    · push_cast at ht'
      linarith only [ht']


def budget (U : ℝ) := (2*C+16*(U+7))*Real.exp (4*(U+7))

theorem loss_le (hz : 0 < Z) (hl : 1 ≤ Real.log Z) (hx : 0 < X)
    (hu : 1 ≤ U) (ha : Valid Z X a) (ht : Real.log X ≤ U * Real.log Z) :
    loss Z X a ≤ budget U := by
  have hp : 0 < Real.log Z := by linarith
  have hq : 4*(Real.log X+7)/Real.log Z ≤ 4*(U+7) := by
    rw [div_le_iff₀ hp]
    linarith only [hl,ht]
  have hn : 16*(Real.log X+7)/Z ≤ 16*(U+7) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < Z)]
    have he := mul_le_mul_of_nonneg_left
      (Real.log_le_self (Nat.cast_nonneg Z)) (by linarith : 0 ≤ U+7)
    linarith only [hl,ht,he]
  exact mul_le_mul (add_le_add_right hn _) ((V_le hz hp hx ha).trans
    (Real.exp_le_exp.mpr hq)) (V_nn _ _) (by linarith [C_ge])

theorem positive (hz : 0 < Z) (hl : 1 ≤ Real.log Z) (hx : 0 < X)
    (hu : 1 ≤ U) (ha : Valid Z X a) (ht : Real.log X ≤ U * Real.log Z)
    (k : ℕ) (hk : 2*U ≤ k+2)
    (he : 4*budget U*(4*U)^k ≤ Real.log Z) :
    (1/(4*U))^k ≤ part (ps Z X) a (Real.log X) := by
  refine part_steps hz (by linarith) hx hu ha k ((loss_le hz hl hx hu ha ht).trans ?_)
    (Real.log_nonneg (by exact_mod_cast hx)) le_rfl ht ?_
  · have hq : 0 < 4*U := by linarith
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num : (0:ℝ) < 4),
      le_div_iff₀ (by positivity)]
    linarith only [he]
  · have hm := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ Real.log Z)
    linarith only [hm,ht]

end
end Straight

end A262954
