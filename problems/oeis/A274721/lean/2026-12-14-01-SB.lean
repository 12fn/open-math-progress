import SA
namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

def fstP (v : Col l → ℂ) := block (fun i => v (.inl i))
def sndP (v : Col l → ℂ) := block (fun i => v (.inr i))

theorem blocks_zero {v : Col l → ℂ} (h : fstP v = 0 ∧ sndP v = 0) : v = 0 := by
  funext i
  cases i with
  | inl j =>
    have t := block_coeff (fun i => v (.inl i)) j
    rw [← t,show block _ = 0 from h.1,coeff_zero]
    rfl
  | inr j =>
    have t := block_coeff (fun i => v (.inr i)) j
    rw [← t,show block _ = 0 from h.2,coeff_zero]
    rfl

theorem degree_drop {P : ℂ[X]} (hl : 1 < l) (h : P.natDegree < l)
    (he : P.coeff (l-1) = 0) : P.natDegree < l-1 := by
  by_contra! hc
  have e : P.natDegree = l-1 := by omega
  rw [← e,coeff_natDegree,leadingCoeff_eq_zero] at he
  simp [he] at e
  omega

theorem fits_of_kernel (hc : c ≠ 0) (hk : 0 < k)
    (v : Col l → ℂ) (hv : ((mat n l k D c).map ι).mulVec v = 0) :
    Fits n k D (twist n c) (fstP v) (sndP v) := by
  constructor
  · apply blocks_dvd hk
    intro j
    rw [remBlock_coeff,remBlock_coeff]
    have e := congrFun hv (.inl j)
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.zero_apply] at e
    exact e
  · apply jets_dvd hc
    intro j
    have e := congrFun hv (.inr j)
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.zero_apply] at e
    exact e

theorem vanish (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < D) (hl : l ≤ n)
    (he : 2*k+D+2 = 2*l) (v : Col l → ℂ)
    (hv : Fits n k D (twist n c) (fstP v) (sndP v))
    (hf : (fstP v).natDegree < l-2) (hg : (sndP v).natDegree < l-2) : v = 0 := by
  apply blocks_zero
  exact inject_q (twist_ne n hc) (by omega : l-2 ≤ n) hf hg hk hd (by omega) hv.1 hv.2

end
end OMA.A274721.Interpolation.Prefix
