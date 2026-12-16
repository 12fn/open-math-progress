import Check7
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

section
variable {β : Type} [DecidableEq β] [Fintype β] {ι₀ R : Type} [DecidableEq ι₀] [CommRing R]

theorem term_bound (s : Finset ι₀) (r : ι₀ → ℕ) (t : ι₀ → Option β)
    (F : (ι₀ → R) [⋀^ι₀]→ₗ[R] R) (w : ι₀ → ι₀ → R) (hw : F w ≠ 0)
    (v : ℕ → β → ι₀ → R)
    (hv : ∀ i a, t i = some a → w i = v (r i) a) :
    s.card - (s.image r).card * Fintype.card β ≤ (s.filter fun i => t i = none).card := by
  let u := s.filter fun i => t i ≠ none
  let b := (s.image r) ×ˢ (Finset.univ : Finset (Option β)).erase none
  let g (i : ι₀) := (r i,t i)
  have hc : u.card ≤ b.card := by
    apply Finset.card_le_card_of_injOn g
    · intro i hi
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1,
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2,Finset.mem_univ _⟩⟩
    · intro i hi j hj eq
      have er := congrArg Prod.fst eq
      have ea := congrArg Prod.snd eq
      change r i = r j at er
      change t i = t j at ea
      by_contra ne
      apply hw
      apply F.map_eq_zero_of_eq w _ ne
      cases ei : t i with
      | none => exact False.elim ((Finset.mem_filter.mp hi).2 ei)
      | some a =>
        cases ej : t j with
        | none => exact False.elim ((Finset.mem_filter.mp hj).2 ej)
        | some d =>
          simp only [ei,ej,Option.some.injEq] at ea
          rw [hv i a ei,hv j d ej,er,ea]
  simp [b,Finset.card_erase_of_mem] at hc
  have h := Finset.card_filter_add_card_filter_not (s:=s) (fun i => t i = none)
  change _ + u.card = _ at h
  omega

open scoped Matrix
variable [Fintype ι₀]

theorem det_residues (M : Matrix ι₀ ι₀ R) (s : Finset ι₀) (r : ι₀ → ℕ)
    (p : R) (v : ℕ → β → ι₀ → R) (a : ι₀ → β → R) (z : ι₀ → ι₀ → R)
    (h : ∀ i : ι₀, Mᵀ i = p • z i + ∑ j, a i j • v (r i) j) :
    p^(s.card - (s.image r).card * Fintype.card β) ∣ M.det := by
  let F : (ι₀ → R) [⋀^ι₀]→ₗ[R] R := Matrix.detRowAlternating
  let b (i : ι₀) : Option β → R
    | none => p
    | some j => a i j
  let u (i : ι₀) : Option β → ι₀ → R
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
