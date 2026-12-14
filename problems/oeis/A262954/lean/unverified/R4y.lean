import R4x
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

def sieve (n i : ℕ) (S : Finset ℕ) := part (hits n i S) RedLog.mu (scale n)
def meanValue (n : ℕ) (S : Finset ℕ) := part S (negRate n) (scale n)

theorem hit_sub (hs : Covers n Z S) (i : ℕ) : hits n i S ⊆ factors n Z i :=
  filter_subset_filter _ hs.2

theorem sieve_id (hs : Covers n Z S) (i : ℕ) :
    sieve n i S = if (hits n i S).Nonempty then 0 else 1 := by
  have he : sieve n i S = ∑ d ∈ (hits n i S).powerset, w RedLog.mu d := by
    refine sum_congr rfl fun d hd => ?_
    have hu := (height_le (factors_pos n Z i) ((mem_powerset.mp hd).trans
      (hit_sub hs i))).trans (factors_le n Z i)
    rw [cut,if_pos hu,mul_one]
  rw [he]
  split
  next h => exact sign_zero h
  next h => simp [not_nonempty_iff_eq_empty.mp h,w]

theorem sieve_bounds (hs : Covers n Z S) (i : ℕ) :
    0 ≤ sieve n i S ∧ sieve n i S ≤ 1 := by
  rw [sieve_id hs]
  split <;> norm_num

theorem mean_bounds (g : RedLog.Range n Z H K) (hs : Covers n Z S) :
    floorWeight K ≤ meanValue n S ∧ meanValue n S ≤ 1 :=
  ⟨part_floor g.pos g.fine (by omega) g.upper hs.2 (scale_nn n) le_rfl n,
    part_upper g.pos g.fine (by omega) g.upper hs.2 le_rfl n⟩


theorem sieve_eq (n i : ℕ) (S : Finset ℕ) :
    sieve n i S = part S (negRate n+localDiff n i) (scale n) := by
  have hs : hits n i S ⊆ S := filter_subset ..
  rw [sieve,part,part,← restrict_sum hs]
  refine sum_congr rfl fun d hd => congrArg (· * cut (scale n) (height d)) ?_
  refine prod_congr rfl fun p hp => ?_
  have hu := mem_powerset.mp hd hp
  simp only [RedLog.restrict,hits,mem_filter,hu,true_and,RedLog.mu,Pi.add_apply,negRate,localDiff]
  split <;> ring

def fluct (n : ℕ) (S : Finset ℕ) (i : ℕ) := sieve n i S - meanValue n S

def coeff (n : ℕ) (S d : Finset ℕ) :=
  part (S \ d) (negRate n) (scale n-height d)

def terms (n : ℕ) (S : Finset ℕ) :=
  (S.powerset.erase ∅).filter fun d => height d ≤ scale n

theorem terms_mem : d ∈ terms n S ↔ d ≠ ∅ ∧ d ⊆ S ∧ height d ≤ scale n := by
  simp only [terms,mem_filter,mem_erase,mem_powerset,and_assoc]

theorem support_sub (hs : Covers n Z S) : terms n S ⊆ RedLog.support n Z := by
  intro d hd
  obtain ⟨h₁,h₂,h₃⟩ := terms_mem.mp hd
  exact support_mem.mpr ⟨h₁,h₂.trans hs.2,h₃⟩

theorem coeff_bounds (g : RedLog.Range n Z H K) (hs : Covers n Z S) (hd : d ∈ terms n S) :
    floorWeight K ≤ coeff n S d ∧ coeff n S d ≤ 1 := by
  have ht := sub_nonneg.mpr (terms_mem.mp hd).2.2
  have hu := sub_le_self (scale n)
    (height_nn ps_pos (mem_powerset.mpr (support_ps (support_sub hs hd))))
  exact ⟨part_floor g.pos g.fine (by omega) g.upper (sdiff_subset.trans hs.2) ht hu n,
    part_upper g.pos g.fine (by omega) g.upper (sdiff_subset.trans hs.2) hu n⟩

theorem fluct_eq (hs : Covers n Z S) (i : ℕ) :
    fluct n S i = ∑ d ∈ terms n S, w (localDiff n i) d * coeff n S d := by
  rw [fluct,sieve_eq,part_expand,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _))]
  simp only [w,prod_empty,one_mul,sdiff_empty,height,sum_empty,sub_zero,meanValue,add_sub_cancel_left]
  symm
  apply sum_subset (filter_subset ..)
  intro d hd he
  have h : scale n < height d := lt_of_not_ge fun h => he (mem_filter.mpr ⟨hd,h⟩)
  have hv : S \ d ⊆ ps Z (8*n+1) := sdiff_subset.trans (hs.2.trans (pool_sub ..))
  rw [coeff,part_neg (fun p hp => ps_pos p (hv hp)) _ (sub_neg.mpr h),mul_zero]

end
end RedCut


end A262954
