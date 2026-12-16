import Chip
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem slice_ico {f : ℕ → ℝ}
    (hm : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, i≤j → f i≤f j) (t : ℝ) :
    ∃ c, (Ico a b).filter (fun i => f i≤t) = Ico a c := by
  let S := (Ico a b).filter (fun i => f i≤t)
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨a,by rw [Ico_self]; exact h⟩
  have hz := mem_filter.mp (S.max'_mem h)
  refine ⟨S.max' h+1,Subset.antisymm ?_ ?_⟩
  · intro i hi
    exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hi).1).1,Nat.lt_succ_of_le (S.le_max' i hi)⟩
  intro i hi
  obtain ⟨hi,hl⟩ := mem_Ico.mp hi
  have hx := mem_Ico.mpr ⟨hi,lt_of_le_of_lt (Nat.le_of_lt_succ hl) (mem_Ico.mp hz.1).2⟩
  exact mem_filter.mpr ⟨hx,(hm _ hx _ hz.1 (Nat.le_of_lt_succ hl)).trans hz.2⟩

theorem freq_mono (hi : i<q) (hj : j<q) (he : 2*i<q ↔ 2*j<q) (hl : i≤j) :
    freq ⟨q,i⟩ ≤ freq ⟨q,j⟩ := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Int.cast_le.mpr
  change (i:ℤ).bmod q ≤ (j:ℤ).bmod q
  rw [bmod_short hi,bmod_short hj]
  split_ifs <;> omega

theorem chip_intervals (q W : ℕ) (t : ℝ) :
    (∃ a b, (firstBand q W).filter (fun h => freq ⟨q,h⟩≤t) = Ico a b) ∧
    (∃ a b, (lastBand q W).filter (fun h => freq ⟨q,h⟩≤t) = Ico a b) := by
  unfold firstBand lastBand
  constructor
  · refine ⟨_,slice_ico ?_ _⟩
    intro i hi j hj hl
    rw [mem_Ico] at hi hj
    exact freq_mono (by omega) (by omega) (by omega) hl
  · refine ⟨_,slice_ico ?_ _⟩
    intro i hi j hj hl
    rw [mem_Ico] at hi hj
    exact freq_mono (by omega) (by omega) (by omega) hl

def selectBand (q W : ℕ) (t : ℝ) := (band q W).filter (fun h => freq ⟨q,h⟩≤t)

theorem chip_expand (q W x : ℕ) (t : ℝ) :
    chipAll W t x q = ∑ h ∈ selectBand q W t, Wave.e (((0:ℝ)-x)*(h/(q:ℝ))) := by
  have he : (range q).filter (fun b => b∈band q W ∧ freq ⟨q,b⟩≤t)=selectBand q W t := by
    ext b
    rw [selectBand,mem_filter,mem_filter,and_iff_right_of_imp]
    exact fun h => (mem_erase.mp (mem_filter.mp h.1).1).2
  unfold chipAll chip
  rw [← sum_filter,he]
  apply sum_congr rfl
  intro h _
  simpa [chord] using Wide.chord_exponential q h 0 x

theorem chip_cap_dist (hq : 0<q) (hw : 0<W) (t : ℝ) (x : ℕ) :
    ‖chipAll W t x q‖ * dist q 0 x ≤ 2*q := by
  obtain ⟨⟨a,b,h₁⟩,⟨c,d,h₂⟩⟩ := chip_intervals q W t
  have hh := (band_disjoint q W).mono (filter_subset (fun h => freq ⟨q,h⟩≤t) _)
    (filter_subset (fun h => freq ⟨q,h⟩≤t) _)
  rw [chip_expand,selectBand,band_union hq hw,filter_union,sum_union hh,h₁,h₂]
  apply (mul_le_mul_of_nonneg_right (norm_add_le ..) (Nat.cast_nonneg _)).trans
  rw [add_mul,two_mul]
  simpa only [Nat.cast_zero] using add_le_add (arc_bound hq 0 x a b) (arc_bound hq 0 x c d)

end
end A262954.Window

