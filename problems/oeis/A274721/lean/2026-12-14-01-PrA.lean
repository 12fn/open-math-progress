import Check7
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

section
variable {ι₀ R : Type} [DecidableEq ι₀] [CommRing R]

theorem term_bound (s : Finset ι₀) (r : ι₀ → ℕ) (t : ι₀ → Option (Fin 3))
    (F : (ι₀ → R) [⋀^ι₀]→ₗ[R] R) (w : ι₀ → ι₀ → R) (hw : F w ≠ 0)
    (v : ℕ → Fin 3 → ι₀ → R)
    (hv : ∀ i a, t i = some a → w i = v (r i) a) :
    s.card - 3*(s.image r).card ≤ (s.filter fun i => t i = none).card := by
  let u := s.filter fun i => t i ≠ none
  let b := (s.image r) ×ˢ (Finset.univ : Finset (Fin 3))
  let g (i : ι₀) := (r i,(t i).getD 0)
  have hc : u.card ≤ b.card := by
    apply Finset.card_le_card_of_injOn g
    · intro i hi
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1,
        Finset.mem_univ _⟩
    · intro i hi j hj eq
      have er := congrArg Prod.fst eq
      have ea := congrArg Prod.snd eq
      change r i = r j at er
      change (t i).getD 0 = (t j).getD 0 at ea
      by_contra ne
      apply hw
      apply F.map_eq_zero_of_eq w _ ne
      cases ei : t i with
      | none => exact False.elim ((Finset.mem_filter.mp hi).2 ei)
      | some a =>
        cases ej : t j with
        | none => exact False.elim ((Finset.mem_filter.mp hj).2 ej)
        | some d =>
          simp only [ei,ej,Option.getD_some] at ea
          rw [hv i a ei,hv j d ej,er,ea]
  simp only [b,Finset.card_product,Finset.card_univ,Fintype.card_fin] at hc
  have h := Finset.card_filter_add_card_filter_not (s:=s) (fun i => t i = none)
  change _ + u.card = _ at h
  omega

end

end
end OMA.A274721.Interpolation.PrimeFactor
