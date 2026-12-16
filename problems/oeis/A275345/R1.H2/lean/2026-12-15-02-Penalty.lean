import RatioG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def loss (s : Multiset ℕ) := (s.map fun e => e-1).sum
def cost (s : Multiset ℕ) := (s.map fun e => e.choose 2).sum
def unitRatio (j : ℕ) : ℝ := 1+1/(j : ℝ)
def penalty (j : ℕ) : ℝ := 1+1/((j : ℝ)*(j+2))

variable {j e : ℕ}

lemma penalty_one (hj : 1 ≤ j) : 1 ≤ penalty j := by
  unfold penalty
  exact le_add_of_nonneg_right (by positivity)

lemma penalty_step (j e : ℕ) (hj : 1 ≤ j) :
    (1+(e : ℝ)/j)*unitRatio j =
    (1+((e+1 : ℕ) : ℝ)/j) * (1+e/((j : ℝ)*(j+e+1))) := by
  unfold unitRatio
  push_cast
  field_simp
  ring

lemma penalty_sandwich (he : 1 ≤ e) (hj : 1 ≤ j) :
    penalty j ≤ 1+e/((j : ℝ)*(j+e+1)) ∧
    1+e/((j : ℝ)*(j+e+1)) ≤ penalty j ^ e := by
  have he' : 1 ≤ (e : ℝ) := by exact_mod_cast he
  unfold penalty
  constructor
  · apply add_le_add_right
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr he') (show 0 ≤ (j : ℝ)^2 by positivity),
      mul_nonneg (sub_nonneg.mpr he') (show 0 ≤ (j : ℝ) by positivity)]
  · refine le_trans ?_ (one_add_mul_le_pow
      (show -2 ≤ 1/((j : ℝ)*(j+2)) from le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)) e)
    rw [mul_one_div]
    gcongr 1 + (e : ℝ) / ((j : ℝ) * ?_)
    linarith

lemma factor_penalty (e : ℕ) (hj : 1 ≤ j) :
    (1+(e : ℝ)/j) * penalty j ^ (e-1) ≤ unitRatio j ^ e ∧
    unitRatio j ^ e ≤ (1+(e : ℝ)/j) * penalty j ^ (e.choose 2) := by
  have hp := penalty_one hj
  induction e with
  | zero => simp
  | succ e ih =>
    by_cases he : e = 0
    · subst e; simp [unitRatio]
    obtain ⟨hl,hh⟩ := penalty_sandwich (show 1 ≤ e by omega) hj
    have hv : 0 ≤ unitRatio j := by unfold unitRatio; positivity
    have hpos : 0 ≤ (1+((e+1 : ℕ) : ℝ)/j) := by positivity
    rw [pow_succ (unitRatio j), Nat.choose_succ_succ e 1, Nat.choose_one_right, pow_add]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ih.1 hv)
      rw [mul_right_comm, penalty_step j e hj,
        show e+1-1=1+(e-1) by omega,pow_add,pow_one,← mul_assoc]
      gcongr
    · refine le_trans (mul_le_mul_of_nonneg_right ih.2 hv) ?_
      rw [mul_right_comm, penalty_step j e hj, ← mul_assoc]
      gcongr


lemma growth_pos (s : Multiset ℕ) (j : ℕ) : 0 < growth s j :=
  lt_of_lt_of_le (by positivity) (growth_min s j)

lemma growth_penalty (s : Multiset ℕ) (hj : 1 ≤ j) :
    growth s j * penalty j ^ loss s ≤ unitRatio j ^ s.sum ∧
    unitRatio j ^ s.sum ≤ growth s j * penalty j ^ cost s := by
  induction s using Multiset.induction_on with
  | empty => simp [growth,loss,cost]
  | cons a s ih =>
    have hp := penalty_one hj
    have hu : 0 ≤ unitRatio j := by unfold unitRatio; positivity
    have hg := growth_pos s j
    have hx := factor_penalty a hj
    rw [growth_cons, Multiset.sum_cons, show loss (a ::ₘ s) = a-1 + loss s by simp [loss],
      show cost (a ::ₘ s) = a.choose 2 + cost s by simp [cost], pow_add,pow_add,pow_add,
      mul_mul_mul_comm _ _ (penalty j ^ (a-1)),mul_mul_mul_comm _ _ (penalty j ^ (a.choose 2))]
    exact ⟨mul_le_mul hx.1 ih.1 (by positivity) (by positivity),
           mul_le_mul hx.2 ih.2 (by positivity) (by positivity)⟩

lemma growth_compare_loss {s t : Multiset ℕ} (hd : s.sum = t.sum) (hj : 1 ≤ j)
    (h : growth t j < growth s j) : loss s < cost t := by
  by_contra! hn
  have hw := (growth_penalty s hj).1
  rw [hd] at hw
  have hh := hw.trans (growth_penalty t hj).2
  have hp := penalty_one hj
  exact hh.not_gt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h
    (pow_le_pow_right₀ hp hn) (growth_pos _ _).le (by positivity))

lemma shifted_loss {s t w : Multiset ℕ} {u : ℝ} (h : MatchAt (s+w) (t+w) u) :
    loss s < cost t := by
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  have hd := h.hd
  rw [Multiset.sum_add,Multiset.sum_add] at hd
  refine growth_compare_loss (Nat.add_right_cancel hd) hj ?_
  simp only [growth,Multiset.map_add,Multiset.prod_add] at hgt
  exact lt_of_mul_lt_mul_right hgt (growth_pos w j).le

lemma MatchAt.loss_bound {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    loss s < cost t := by
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  exact growth_compare_loss h.hd hj hgt

end
end Granvik
