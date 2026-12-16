import SI
namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

theorem signed {f g : Col l ↪ Row k D} (h : Set.range f = Set.range g) (s : ℕ) :
    minorPoly s f = minorPoly s g ∨ minorPoly s f = -minorPoly s g := by
  let a := Equiv.ofInjective f f.injective
  let b := Equiv.ofInjective g g.injective
  let u := a.trans (Equiv.setCongr h)
  let σ := u.trans b.symm
  have e : (g : Col l → Row k D) ∘ σ = f := by
    funext i
    exact congrArg Subtype.val (b.apply_symm_apply (u i))
  have q := Matrix.det_permute σ ((model s l k D).submatrix g id)
  rw [Matrix.submatrix_submatrix,e,Function.id_comp] at q
  unfold minorPoly
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with t|t
  · left
    simpa [t] using q
  · right
    simpa [t] using q

theorem bound_eq {f g : Col l ↪ Row k (D+4)} (hs : Set.range (keep k D) ⊆ Set.range f)
    (he : 2*k+D+2=2*l) (h : Set.range f = Set.range g) (s n : ℕ) :
    Shifted.bound s n f = Shifted.bound s n g := by
  have hg : Set.range (keep k D) ⊆ Set.range g := h ▸ hs
  rw [Shifted.bound,Shifted.bound,selected_card hs he,selected_card hg he]
  rcases signed h s with e|e
  · rw [e]
  · simp [e,weight]

end
end OMA.A274721.Interpolation.Prefix
