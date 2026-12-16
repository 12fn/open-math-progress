import PairMass
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def segments (f : ℕ → ℝ) (H : ℕ) (ε : ℝ) :=
  ∀ a b, a≤b → b≤H → |∑ i ∈ Ico a b, f i| ≤ ε

variable {f g : ℕ → ℝ}

theorem segments.nn (h : segments f H ε) : 0 ≤ ε := by
  simpa using h 0 0 le_rfl (Nat.zero_le _)

theorem split_floor (hf : segments f H ε) (ha : a≤b) (hb : b≤H) (ht : 0≤t)
    (hh : |∑ i ∈ Ico a b, (g i-t)*f i| ≤ (u-t)*ε) :
    |∑ i ∈ Ico a b, g i*f i| ≤ u*ε := by
  have he : (∑ i ∈ Ico a b, g i*f i) = (∑ i ∈ Ico a b, (g i-t)*f i) +
      t*∑ i ∈ Ico a b, f i := by simp_rw [sub_mul,sum_sub_distrib,← mul_sum];ring
  rw [he]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg ht]
  linarith only [hh,mul_le_mul_of_nonneg_left (hf a b ha hb) ht]

theorem dec_sum (hf : segments f H ε) (ha : a≤b) (hb : b≤H) (hu : 0≤u)
    (hg : ∀ i, a≤ i → i<b → 0≤g i ∧ g i≤u)
    (hm : ∀ i j, a≤ i → i≤j → j<b → g j≤g i) :
    |∑ i ∈ Ico a b, g i*f i| ≤ u*ε := by
  induction b,ha using Nat.le_induction generalizing g u with
  | base => simpa using mul_nonneg hu hf.nn
  | succ b h ih =>
    have he := hg b h (Nat.lt_succ_self _)
    apply split_floor hf (by omega) hb he.1
    rw [sum_Ico_succ_top h,sub_self,zero_mul,add_zero]
    exact ih (g:=fun i => g i-g b) (by omega) (sub_nonneg.mpr he.2)
      (fun i ha hi => ⟨sub_nonneg.mpr (hm i b ha hi.le (Nat.lt_succ_self _)),
        sub_le_sub (hg i ha (by omega)).2 le_rfl⟩)
      (fun i j ha hi hj => sub_le_sub (hm i j ha hi (by omega)) le_rfl)

theorem inc_sum (hf : segments f H ε) (ha : a≤b) (hb : b≤H) (hu : 0≤u)
    (hg : ∀ i, a≤ i → i<b → 0≤g i ∧ g i≤u)
    (hm : ∀ i j, a≤ i → i≤j → j<b → g i≤g j) :
    |∑ i ∈ Ico a b, g i*f i| ≤ u*ε := by
  induction ha using Nat.decreasingInduction generalizing g u with
  | self => simpa using mul_nonneg hu hf.nn
  | of_succ a h ih =>
    have he := hg a le_rfl h
    apply split_floor hf (by omega) hb he.1
    rw [sum_eq_sum_Ico_succ_bot h,sub_self,zero_mul,zero_add]
    exact ih (g:=fun i => g i-g a) (sub_nonneg.mpr he.2)
      (fun i ha hi => ⟨sub_nonneg.mpr (hm a i le_rfl (by omega) hi),
        sub_le_sub (hg i (by omega) hi).2 le_rfl⟩)
      (fun i j ha hi hj => sub_le_sub (hm i j (by omega) hi hj) le_rfl)

end
end A262954.Wide
