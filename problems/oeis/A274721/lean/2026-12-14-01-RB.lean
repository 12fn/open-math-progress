import RA
namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

variable {β γ : Type} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  {ι₀ R : Type} [DecidableEq ι₀] [CommRing R]
open scoped Matrix
variable [Fintype ι₀]

theorem mixed_det (M : Matrix ι₀ ι₀ R) (s : Finset ι₀) (r : ι₀ → ℕ)
    (p : R) (v : (ℕ × β) ⊕ γ → ι₀ → R) (a : ι₀ → β ⊕ γ → R) (z : ι₀ → ι₀ → R)
    (h : ∀ i : ι₀, Mᵀ i = p • z i + ∑ j, a i j • v (tag (r i) j)) :
    p^(s.card - ((s.image r).card * Fintype.card β + Fintype.card γ)) ∣ M.det := by
  let F : (ι₀ → R) [⋀^ι₀]→ₗ[R] R := Matrix.detRowAlternating
  let b (i : ι₀) : Option (β ⊕ γ) → R
    | none => p
    | some j => a i j
  let u (i : ι₀) : Option (β ⊕ γ) → ι₀ → R
    | none => z i
    | some j => v (tag (r i) j)
  have he : M.det = F.toMultilinearMap (fun i => ∑ j, b i j • u i j) := by
    have ee : (fun i => ∑ j, b i j • u i j) = Mᵀ := by
      funext i
      rw [Fintype.sum_option,h i]
    rw [ee,← Matrix.det_transpose]
    rfl
  rw [he,MultilinearMap.map_sum]
  apply Finset.dvd_sum
  intro t _
  change _ ∣ F (fun i => b i (t i) • u i (t i))
  rw [F.map_smul_univ,smul_eq_mul]
  by_cases hz : F (fun i => u i (t i)) = 0
  · rw [hz,mul_zero]; exact dvd_zero _
  apply dvd_mul_of_dvd_left
  have hb := count s r t F (fun i => u i (t i)) hz v (by
    intro i a e
    rw [e])
  let w := s.filter fun i => t i = none
  apply dvd_trans (pow_dvd_pow p hb)
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset w Finset.univ (fun i => b i (t i))
    (Finset.subset_univ _))
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

end
end OMA.A274721.Interpolation.Layers
