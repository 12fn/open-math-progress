import RowLoss
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)

def floorSum (f : ℕ → ℝ) (H : ℕ) (E : ℝ) :=
  ∀ a b, a≤b → b≤H → -E ≤ ∑ i ∈ Ico a b, f i

theorem floorSum.nn (hf : floorSum f H ε) : 0≤ε := by
  have h := hf 0 0 le_rfl (Nat.zero_le _)
  simpa using h

theorem floorSum.valley (hf : floorSum f H ε) (ha : a≤b) (hb : b≤H) :
    ∃ z : ℝ, -ε≤z ∧ z≤0 ∧ (∀ j, a≤j → j≤b → z≤∑ i ∈ Ico a j,f i) ∧
      ∃ j, a≤j ∧ j≤b ∧ z=∑ i ∈ Ico a j, f i := by
  obtain ⟨j,hj,hu⟩ := exists_min_image (Icc a b) (fun j => ∑ i ∈ Ico a j,f i)
    (nonempty_Icc.mpr ha)
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  exact ⟨_,hf _ _ h₁ (h₂.trans hb), by simpa using hu _ (left_mem_Icc.mpr ha),
     fun k hl hr => hu k (mem_Icc.mpr ⟨hl,hr⟩), j,h₁,h₂,rfl⟩

theorem floorSum.jordan (hf : floorSum f H ε) {p v : ℕ → ℝ}
    (hg : ∀ i, i≤H → 0≤v i ∧ v i ≤ p i)
    (hm : ∀ i, i<H → v (i+1) ≤ v i ∧ p (i+1) ≤ p i)
    (ha : a≤b) (hb : b≤H) :
    ∃ z : ℝ, -ε≤z ∧ z≤0 ∧ (∃ j, a≤j ∧ j≤b ∧ z=∑ i ∈ Ico a j,f i) ∧
      (p a-v a)*z - ε*v a ≤ ∑ i ∈ Ico a b,(p i-v i)*f i := by
  induction ha using Nat.decreasingInduction with
  | self =>
    refine ⟨0,neg_nonpos.mpr hf.nn,le_rfl,⟨b,le_rfl,le_rfl,by simp⟩,?_⟩
    simpa using mul_nonneg hf.nn (hg b hb).1
  | of_succ a ha ih =>
    obtain ⟨w,hw,hw',⟨j,h₁,h₂,rfl⟩,hi⟩ := ih
    obtain ⟨z,hz,hz',he,h⟩ := hf.valley ha.le hb
    refine ⟨z,hz,hz',h,?_⟩
    have hh := he j (by omega) h₂
    rw [sum_eq_sum_Ico_succ_bot h₁] at hh
    rw [sum_eq_sum_Ico_succ_bot ha]
    obtain ⟨hx,hy⟩ := hm a (ha.trans_le hb)
    linarith only [hi,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (hg a (by omega)).2),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) hw',
      mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hx)]

theorem floorSum.weigh (hf : floorSum f H ε) {p v : ℕ → ℝ}
    (hg : ∀ i, i≤H → 0≤v i ∧ v i ≤ p i)
    (hm : ∀ i, i<H → v (i+1) ≤ v i ∧ p (i+1) ≤ p i)
    (hu : ∀ i, i≤H → p i≤u) : floorSum (fun i => (p i-v i)*f i) H (u*ε) := by
  intro a b ha hb
  obtain ⟨z,hl,_,_,he⟩ := hf.jordan hg hm ha hb
  have hh := ha.trans hb
  linarith only [he,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (hg a hh).2),
    mul_le_mul_of_nonneg_right (hu a hh) hf.nn]

end
end A262954.Window
