import LorenzFull.CertA
import LorenzFull.CertB
import LorenzFull.CertC
import LorenzFull.CertD
import LorenzFull.CertE
import LorenzFull.CertF
import LorenzFull.CertG
import LorenzFull.CertH
import LorenzFull.CertI
import LorenzFull.CertJ

open Set
namespace LorenzMean

/-- **Upper bound.** For `1 < r ≤ 71/2` every solution has mean `x² z` at most `β (r-1)²`. -/
theorem mean_x2z_le_full {r : ℝ} (hr : 1 < r) (hr' : r ≤ 71/2) {x y z : ℝ → ℝ}
    (h : IsLorenzSolution r x y z) : meanX2Z x z ≤ ((8 / 3 * (r - 1) ^ 2 : ℝ) : EReal) := by
  rcases le_total r (49/2) with hA | hA
  · exact mean_le_of_check certA certA_check hr (by norm_num [certA]; linarith) (by norm_num [certA]; linarith) h
  rcases le_total r (25) with hB | hB
  · exact mean_le_of_check certB certB_check hr (by norm_num [certB]; linarith) (by norm_num [certB]; linarith) h
  rcases le_total r (29) with hC | hC
  · exact mean_le_of_check certC certC_check hr (by norm_num [certC]; linarith) (by norm_num [certC]; linarith) h
  rcases le_total r (30) with hD | hD
  · exact mean_le_of_check certD certD_check hr (by norm_num [certD]; linarith) (by norm_num [certD]; linarith) h
  rcases le_total r (32) with hE | hE
  · exact mean_le_of_scheck certE certE_check certE_nonneg hr (by norm_num [certE]; linarith) (by norm_num [certE]; linarith) h
  rcases le_total r (34) with hF | hF
  · exact mean_le_of_scheck certF certF_check certF_nonneg hr (by norm_num [certF]; linarith) (by norm_num [certF]; linarith) h
  rcases le_total r (69/2) with hG | hG
  · exact mean_le_of_scheck certG certG_check certG_nonneg hr (by norm_num [certG]; linarith) (by norm_num [certG]; linarith) h
  rcases le_total r (35) with hH | hH
  · exact mean_le_of_scheck certH certH_check certH_nonneg hr (by norm_num [certH]; linarith) (by norm_num [certH]; linarith) h
  rcases le_total r (141/4) with hI | hI
  · exact mean_le_of_scheck certI certI_check certI_nonneg hr (by norm_num [certI]; linarith) (by norm_num [certI]; linarith) h
  exact mean_le_of_scheck certJ certJ_check certJ_nonneg hr (by norm_num [certJ]; linarith) (by norm_num [certJ]; linarith) h

/-- **Main theorem.** For σ = 10, β = 8/3 and every `1 < r ≤ 71/2`, the maximum over all solutions
of the long-time mean of `x² z` is exactly `β (r-1)²`. -/
theorem isGreatest_mean_x2z_full {r : ℝ} (hr : 1 < r) (hr' : r ≤ 71/2) :
    IsGreatest {m : EReal | ∃ x y z : ℝ → ℝ, IsLorenzSolution r x y z ∧ m = meanX2Z x z}
      ((8 / 3 * (r - 1) ^ 2 : ℝ) : EReal) := by
  refine ⟨⟨_, _, _, equilibrium_isSolution hr, (equilibrium_mean hr).symm⟩, ?_⟩
  rintro m ⟨x, y, z, h, rfl⟩
  exact mean_x2z_le_full hr hr' h

end LorenzMean

#print axioms LorenzMean.isGreatest_mean_x2z_full
