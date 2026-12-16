import PrA
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

section
open scoped Matrix
variable {ι₀ R : Type} [Fintype ι₀] [DecidableEq ι₀] [CommRing R]

theorem det_residues (M : Matrix ι₀ ι₀ R) (s : Finset ι₀) (r : ι₀ → ℕ)
    (p : R) (v : ℕ → Fin 3 → ι₀ → R) (a : ι₀ → Fin 3 → R) (z : ι₀ → ι₀ → R)
    (h : ∀ i : ι₀, Mᵀ i = p • z i + ∑ j, a i j • v (r i) j) :
    p^(s.card - 3*(s.image r).card) ∣ M.det := by
  let F : (ι₀ → R) [⋀^ι₀]→ₗ[R] R := Matrix.detRowAlternating
  let b (i : ι₀) : Option (Fin 3) → R
    | none => p
    | some j => a i j
  let u (i : ι₀) : Option (Fin 3) → ι₀ → R
    | none => z i
    | some j => v (r i) j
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
  have hb := term_bound s r t F (fun i => u i (t i)) hz v (by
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

end
end OMA.A274721.Interpolation.PrimeFactor
