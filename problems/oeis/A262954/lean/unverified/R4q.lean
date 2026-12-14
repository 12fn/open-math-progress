import R4p
open OMA.S_oeis_a262954
namespace A262954
namespace RedLog
open Finset Sift SplitSieve Straight
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d e : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}

def total (n Z H : ℕ) := ∑ i ∈ range H, mask n Z i * centered n Z i * sqRamp n Z i

theorem missed (hz : 0 < Z) (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ Z^K)
    (hk : K ≤ Z) (hf : ¬GoalAt n) :
    total n Z H + model n Z * (∑ i ∈ range H, mask n Z i * sqRamp n Z i) ≤
      3*Z*SplitSieve.budget Z (Real.log Z)*Real.log Z := by
  obtain ⟨T,hs,hc,ht⟩ := misses_subset (range H) hf
  let f := fun i => mask n Z i * score n Z i * sqRamp n Z i
  have hp := Real.log_nonneg (by exact_mod_cast hz : (1:ℝ) ≤ Z)
  have ha : scale n ≤ 3*Z*Real.log Z := by
    apply (log_bound (by omega) hy).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K ≤ 3*Z)) hp
  have he (i : ℕ) : f i ≤ 3*Z*SplitSieve.budget Z (Real.log Z)*Real.log Z := by
    rw [mul_right_comm (3*(Z:ℝ))]
    apply mul_le_mul _ (sqRamp_bound hz n i) (sq_nonneg _) (by positivity)
    exact (mul_le_of_le_one_left (score_bounds n Z i).1 (mask_le n Z i)).trans
      ((score_bounds n Z i).2.trans ha)
  have h₁ : (∑ i ∈ range H \ T, f i) ≤ 3*Z*SplitSieve.budget Z (Real.log Z)*Real.log Z := by
    apply le_trans (sum_le_sum fun i _ => he i)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by positivity) (budget_nonneg ..)) hp)
    rw [card_sdiff_of_subset hs]
    exact_mod_cast (by omega : (range H).card-T.card ≤ 1)
  have h₂ : ∑ i ∈ T, f i ≤ 0 := sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg
    (mask_score hn (mem_range.mp (hs hi)) (ht i hi)) (sq_nonneg _)
  have h₃ : (∑ i ∈ range H, f i) =
      total n Z H + model n Z*(∑ i ∈ range H, mask n Z i*sqRamp n Z i) := by
    rw [total,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold f centered; ring
  rw [← h₃,← sum_sdiff hs]
  exact (add_le_add h₁ h₂).trans (by simp)


structure Range (n Z H K : ℕ) : Prop where
  pos : 0 < K
  fine : MainWeight.Fine K Z
  large : 2000000*D ≤ Real.log Z
  small : K ≤ Z
  lower : Z ≤ 8*n+1
  upper : 8*n+1 ≤ Z^K
  fits : (2*H)^4 ≤ n
  length : Real.exp (3.02 * Real.log Z) ≤ H

theorem deficit (g : Range n Z H K) (hf : ¬GoalAt n) :
    total n Z H ≤ -(0.010 * H * B Z * (Real.log Z)^3) := by
  have hz : 0 < Z := g.pos.trans_le g.small
  have ht : 100000*D ≤ Real.log Z := by linarith only [g.large,D_ge]
  have hp : 0 ≤ Real.log Z := le_trans (by norm_num) g.fine.2.1
  have hb := B_pos Z
  have h₁ := mask_lower n hz g.large g.length
  have h₂ := mul_le_mul_of_nonneg_right (single_budget hz ht g.length) hp
  have h₃ := (model_bounds g.pos g.fine g.lower g.upper).1
  have h₄ := mul_le_mul h₃ h₁ (by positivity) (hp.trans h₃)
  linarith only [missed hz g.fits g.upper g.small hf,h₄,h₂]

def quota (Z H : ℕ) : ℝ := H/(1000*B Z^7)

theorem solve_rows (g : Range n Z H K)
    (hr : OnRows Z H (Z^3) (centered n Z) (quota Z H)) : GoalAt n := by
  by_contra hf
  have hz : 0 < Z := g.pos.trans_le g.small
  have ht : 100000*D ≤ Real.log Z := by linarith only [g.large,D_ge]
  have hp : 0 < Real.log Z := lt_of_lt_of_le (by norm_num) g.fine.2.1
  have hb := B_pos Z
  have hH := (Real.exp_pos _).trans_le g.length
  have hq : 0 ≤ quota Z H := by unfold quota; positivity
  have hw := (abs_le.mp (ramp_rows_bound (mask_rows hr hq hz ht n) (by positivity) hz n)).1
  have he : B Z ^ 8 * ((Real.log Z)^2 * (6*Real.log Z*quota Z H)) =
      0.006 * H * B Z * (Real.log Z)^3 := by
    unfold quota
    field_simp
    ring
  rw [he] at hw
  change _ ≤ total n Z H at hw
  linarith only [hw,deficit g hf,show 0 < (H:ℝ)*B Z*(Real.log Z)^3 by positivity]

theorem row_failure (g : Range n Z H K) (hf : ¬GoalAt n) :
    ∃ s ⊆ primes Z, modulus s ≤ Z^3 ∧ ∃ r < modulus s,
      quota Z H/modulus s < |row H (modulus s) r (centered n Z)| := by
  have he := mt (solve_rows g) hf
  unfold OnRows Rows at he
  push Not at he
  exact he

end
end RedLog


end A262954
