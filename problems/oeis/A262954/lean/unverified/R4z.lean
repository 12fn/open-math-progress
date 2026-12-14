import R4y
open OMA.S_oeis_a262954
namespace A262954
namespace RedCut
open RedLog
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

variable {f : ℕ → ℝ}

theorem mask_any (hi : i < H) (h : 0 ≤ f i) (hl : i ∈ live n Z H → f i = 0) :
    mask n Z i * f i ≤ 0 := by
  by_cases he : i ∈ live n Z H
  · rw [hl he,mul_zero]
  rw [live_spec,not_and] at he
  specialize he hi
  push Not at he
  obtain ⟨p,hp,hb⟩ := he
  apply mul_nonpos_of_nonpos_of_nonneg _ h
  apply sub_nonpos.mpr
  apply le_trans _ (single_le_sum (s:=primes Z) (f:=fun q => I n q (point n i))
    (fun q _ => I_nn ..) hp)
  rw [I,if_pos hb]

theorem weighted_miss (hz : 0 < Z) (hf : ¬GoalAt n) (ha : 0 ≤ t)
    (hb : ∀ i < H, 0 ≤ f i ∧ f i ≤ t)
    (hl : ∀ i ∈ live n Z H, (¬∃ y, P n (point n i) y) → f i = 0) :
    ∑ i ∈ range H, mask n Z i * f i * sqRamp n Z i ≤ t*SplitSieve.budget Z (Real.log Z) := by
  obtain ⟨U,hs,hc,ht⟩ := misses_subset (range H) hf
  let v := fun i => mask n Z i * f i * sqRamp n Z i
  have he (i : ℕ) (hi : i ∈ range H \ U) : v i ≤ t*SplitSieve.budget Z (Real.log Z) := by
    obtain ⟨h₁,h₂⟩ := hb i (mem_range.mp (mem_sdiff.mp hi).1)
    exact mul_le_mul ((mul_le_of_le_one_left h₁ (mask_le n Z i)).trans h₂)
      (sqRamp_bound hz n i) (sq_nonneg _) ha
  have h₁ : (∑ i ∈ range H \ U, v i) ≤ t*SplitSieve.budget Z (Real.log Z) := by
    apply le_trans (sum_le_sum he)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_of_le_one_left (mul_nonneg ha (budget_nonneg ..))
    rw [card_sdiff_of_subset hs]
    exact_mod_cast (by omega : (range H).card-U.card ≤ 1)
  have h₂ : ∑ i ∈ U, v i ≤ 0 := sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg
    (mask_any (mem_range.mp (hs hi)) (hb i (mem_range.mp (hs hi))).1
      fun h => hl i h (ht i hi)) (sq_nonneg _)
  rw [← sum_sdiff hs]
  exact (add_le_add h₁ h₂).trans (by simp)


def targetSize (Z H : ℕ) (u : ℝ) := (H:ℝ)*u/(1000*Real.log Z*B Z^7)

theorem any_row (g : RedLog.Range n Z H K) (hf : ¬GoalAt n) (hu : 0 < u)
    (hb : ∀ i < H, 0 ≤ f i ∧ f i ≤ 3*Z*u)
    (hl : ∀ i ∈ live n Z H, (¬∃ y, P n (point n i) y) → f i = 0) :
    ∃ s ⊆ primes Z, modulus s ≤ Z^3 ∧ ∃ r < modulus s,
      targetSize Z H u/modulus s < |row H (modulus s) r (fun i => f i-u)| := by
  suffices he : ¬OnRows Z H (Z^3) (fun i => f i-u) (targetSize Z H u) by
    unfold OnRows Rows at he
    push Not at he
    exact he
  intro hr
  have hz : 0 < Z := g.pos.trans_le g.small
  have ht : 100000*D ≤ Real.log Z := by linarith only [g.large,D_ge]
  have hp : 0 < Real.log Z := lt_of_lt_of_le (by norm_num) g.fine.2.1
  have hB := B_pos Z
  have hH := (Real.exp_pos _).trans_le g.length
  have hq : 0 ≤ targetSize Z H u := by unfold targetSize; positivity
  have hw := (abs_le.mp (ramp_rows_bound (mask_rows hr hq hz ht n) (by positivity) hz n)).1
  have he : B Z ^ 8 * ((Real.log Z)^2 * (6*Real.log Z*targetSize Z H u)) =
      0.006 * H * B Z * (Real.log Z)^2 * u := by
    unfold targetSize
    field_simp
    ring
  rw [he] at hw
  have ha : (∑ i ∈ range H, mask n Z i * (f i-u) * sqRamp n Z i) =
      (∑ i ∈ range H, mask n Z i*f i*sqRamp n Z i) -
        (∑ i ∈ range H, mask n Z i*sqRamp n Z i)*u := by
    rw [sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [ha] at hw
  have h₁ := mul_le_mul_of_nonneg_right (mask_lower n hz g.large g.length) hu.le
  have h₂ := mul_le_mul_of_nonneg_right (single_budget hz ht g.length) hu.le
  have h₃ := weighted_miss hz hf (by positivity : 0 ≤ 3*(Z:ℝ)*u) hb hl
  linarith only [hw,h₁,h₂,h₃,show 0 < (H:ℝ)*B Z*(Real.log Z)^2*u by positivity]

theorem cut_row (g : RedLog.Range n Z H K) (hf : ¬GoalAt n) (hs : Covers n Z S)
    (hk : 1 ≤ Z*floorWeight K) :
    ∃ s ⊆ primes Z, modulus s ≤ Z^3 ∧ ∃ r < modulus s,
      targetSize Z H (meanValue n S)/modulus s < |row H (modulus s) r (fluct n S)| := by
  have hu := (floor_pos g.pos).trans_le (mean_bounds g hs).1
  refine any_row (f:=fun i => sieve n i S) g hf hu (fun i _ => ?_) (fun i hi h => ?_)
  · refine ⟨(sieve_bounds hs i).1,(sieve_bounds hs i).2.trans ?_⟩
    apply hk.trans
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) Z]) (mean_bounds g hs).1
      (floor_pos g.pos).le (by positivity)
  rw [sieve_id hs,if_pos (miss_hit hs g.fits hi h)]

end
end RedCut


end A262954
