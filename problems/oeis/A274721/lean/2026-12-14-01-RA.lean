import QF
namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

variable {β γ : Type} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  {ι₀ R : Type} [DecidableEq ι₀] [CommRing R]

def tag (x : ℕ) : β ⊕ γ → (ℕ × β) ⊕ γ
  | .inl a => .inl (x,a)
  | .inr b => .inr b

theorem count (s : Finset ι₀) (r : ι₀ → ℕ) (t : ι₀ → Option (β ⊕ γ))
    (F : (ι₀ → R) [⋀^ι₀]→ₗ[R] R) (w : ι₀ → ι₀ → R) (hw : F w ≠ 0)
    (v : (ℕ × β) ⊕ γ → ι₀ → R)
    (hv : ∀ i a, t i = some a → w i = v (tag (r i) a)) :
    s.card - ((s.image r).card * Fintype.card β + Fintype.card γ) ≤
      (s.filter fun i => t i = none).card := by
  let u := s.filter fun i => t i ≠ none
  let b := ((s.image r) ×ˢ (Finset.univ : Finset β)).disjSum (Finset.univ : Finset γ)
  let g (i : ι₀) := (t i).map (tag (r i))
  have hc : u.card ≤ (b.image some).card := by
    apply Finset.card_le_card_of_injOn g
    · intro i hi
      obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
      cases e : t i with
      | none => exact False.elim (he e)
      | some a =>
        refine Finset.mem_image.mpr ⟨tag (r i) a,?_,by simp [g,e]⟩
        cases a <;> simp [b,tag,Finset.mem_image_of_mem r hi]
    · intro i hi j hj eq
      by_contra ne
      apply hw
      apply F.map_eq_zero_of_eq w _ ne
      cases ei : t i with
      | none => exact False.elim ((Finset.mem_filter.mp hi).2 ei)
      | some a =>
        cases ej : t j with
        | none => exact False.elim ((Finset.mem_filter.mp hj).2 ej)
        | some d =>
          simp only [g,ei,ej,Option.map_some,Option.some.injEq] at eq
          rw [hv i a ei,hv j d ej,eq]
  have he := hc.trans Finset.card_image_le
  simp [b] at he
  have h := Finset.card_filter_add_card_filter_not (s:=s) (fun i => t i = none)
  change _ + u.card = _ at h
  omega

end
end OMA.A274721.Interpolation.Layers
