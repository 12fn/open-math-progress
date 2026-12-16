import Segments
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
variable {f : ℕ → ℝ}

theorem location_nn (n i : ℕ) : 0 ≤ coord 1 (height n) i := by rw [location];positivity

theorem location_le (h : i≤j) (n : ℕ) :
    coord 1 (height n) i ≤ coord 1 (height n) j := by rw [location,location];gcongr

theorem coord_upper (hi : i<height n) : coord 1 (height n) i ≤ 1 :=
  (le_abs_self _).trans (coord_le hi)

theorem segments.masked (h : segments f (height n) ε) (hr : r<height n) :
    segments (fun i => square n r i*f i) (height n) ε := by
  intro a b ha hb
  let j := min b (max r a)
  let z := coord 1 (height n) r
  have hl : a ≤ j := by unfold j;omega
  have hu : j ≤ b := by unfold j;omega
  have he : 0 ≤ z := location_nn ..
  have he' : z ≤ 1 := coord_upper hr
  have h₁ : |∑ i ∈ Ico a j, square n r i*f i| ≤ z^2*ε := by
    apply dec_sum h hl (hu.trans hb) (sq_nonneg z)
    · intro i hi hi'
      have hz : coord 1 (height n) i ≤ z := location_le (by unfold j at hi';omega) n
      rw [Wide.square,sub_sq_comm]
      exact ⟨sq_nonneg _,pow_le_pow_left₀ (sub_nonneg.mpr hz)
        (sub_le_self z (location_nn ..)) 2⟩
    intro i k hi hk hk'
    rw [Wide.square,Wide.square,sub_sq_comm,sub_sq_comm _ (coord 1 (height n) r)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (location_le (by unfold j at hk';omega) n))
      (sub_le_sub le_rfl (location_le hk n)) 2
  have h₂ : |∑ i ∈ Ico j b, square n r i*f i| ≤ (1-z)^2*ε := by
    apply inc_sum h hu hb (sq_nonneg _)
    · intro i hi hi'
      have hz : z ≤ coord 1 (height n) i := location_le (by unfold j at hi;omega) n
      exact ⟨sq_nonneg _,pow_le_pow_left₀ (sub_nonneg.mpr hz)
        (sub_le_sub (coord_upper (hi'.trans_le hb)) le_rfl) 2⟩
    intro i k hi hk hk'
    exact pow_le_pow_left₀ (sub_nonneg.mpr (location_le (by unfold j at hi;omega : r≤ i) n))
      (sub_le_sub (location_le hk n) le_rfl) 2
  rw [← sum_Ico_consecutive _ hl hu]
  apply (abs_add_le ..).trans
  apply (add_le_add h₁ h₂).trans
  rw [← add_mul]
  exact mul_le_of_le_one_left h.nn (by nlinarith only [he,he'])

end
end A262954.Wide
