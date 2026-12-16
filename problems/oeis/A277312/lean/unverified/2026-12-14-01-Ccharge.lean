import Cvariance
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def universeAt (R : ℕ) := Nat.primesLE (sizeR R) \ smallMods R

lemma universe_size {R : ℕ} (hr : Ready R) :
    Real.exp (mass (smallMods R)) * subsetSum (universeAt R) ≤
      Real.exp 7 * Real.log (sizeR R) := by
  have hx : 2 ≤ sizeR R :=
    (level_ge R).trans (Nat.le_self_pow (by unfold exponentR; omega) _)
  have he : mass (universeAt R) + mass (smallMods R) = mass (Nat.primesLE (sizeR R)) :=
    sum_sdiff (small_bounded hr.toHigh)
  refine (mul_le_mul_of_nonneg_left (subsetSum_bound (le_refl (mass (universeAt R))))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,add_comm,he]
  refine (Real.exp_le_exp.mpr (prime_mass_upper hx)).trans ?_
  have hl := hr.large
  rw [Real.exp_add,Real.exp_log (by linarith),show (7:ℝ) = 1+6 by norm_num,Real.exp_add]
  nlinarith only [mul_le_mul_of_nonneg_right (show 1 + Real.log (sizeR R) ≤
    Real.exp 1 * Real.log (sizeR R) by nlinarith [Real.exp_one_gt_d9]) (Real.exp_pos 6).le]

lemma pool_rank {R Y i : ℕ} (hr : Ready R) (hi : i ∈ Icc 1 R) (hy : Y ≤ sizeR R)
    {A : Finset ℕ} (ha : A ⊆ fullPool R Y i) :
    Real.exp (mass (smallMods R)) * mass A ≤
      Real.exp (expCost - 4 * i) * Real.log (sizeR R) := by
  classical
  have hs := mass_le_primeMass (P:=(· ∈ smallMods R)) (small_bounded hr.toHigh) fun _ h => h
  have hx : 2 ≤ sizeR R :=
    (level_ge R).trans (Nat.le_self_pow (by unfold exponentR; omega) _)
  have hh : mass A ≤ factorSave R i (smallMods R) * Real.log (sizeR R) := by
    unfold mass
    simp only [one_div]
    apply rank_mass_co (capAt_ge hi) hx hr.large
    intro m hm
    obtain ⟨h,hsq,hd,hz,he,_⟩ := mem_filter.mp (mem_filter.mp (ha hm)).1
    exact ⟨hsq,((mem_Icc.mp h).2.trans (Nat.div_le_self ..)).trans hy,hd,hz,he⟩
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg _)
  unfold factorSave expCost
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hs]

noncomputable def tolerance (d : ℝ) :=
  d * Real.exp (-(3 * (expCost - Real.log d))) / (8 * Real.exp 7)

lemma tolerance_pos {d : ℝ} (hd : 0 < d) : 0 < tolerance d := by
  unfold tolerance; positivity

lemma budget_rare {R Y i : ℕ} (hr : Ready R) (hi : i ∈ Icc 1 R) (hy : Y ≤ sizeR R)
    {A : Finset ℕ} (ha : A ⊆ fullPool R Y i) {d : ℝ} (hd : 0 < d)
    (hm : mass A ≤ 8 * tolerance d * subsetSum (universeAt R)) :
    Budget R i d A := by
  by_cases hl : (i:ℝ) ≤ expCost - Real.log d
  · have he : 8 * tolerance d * Real.exp 7 ≤ d * Real.exp (-(3*(i:ℝ))) := by
      unfold tolerance
      rw [show ∀ a : ℝ, 8 * (a / (8 * Real.exp 7)) * Real.exp 7 = a by
        intro a; field_simp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hd.le
    refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (universe_size hr)
      (by have := tolerance_pos hd; positivity : 0 ≤ 8*tolerance d)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (log_nat_nonneg _)
  refine (pool_rank hr hi hy ha).trans ?_
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg _)
  nth_rw 1 [← Real.exp_log hd]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

#print axioms budget_rare
