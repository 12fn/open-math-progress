import SE
namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

def keep (k D : ℕ) : Row k D ↪ Row k (D+4) :=
  Function.Embedding.sumMap (Function.Embedding.refl _)
    ⟨fun i => ⟨i.val,by omega⟩, by intro i j e; exact Fin.ext (congrArg (@Fin.val (D+4)) e)⟩

theorem nonzero_minor (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < D) (hl : l ≤ n)
    (he : 2*k+D+2=2*l) :
    ∃ f : Col l ↪ Row k (D+4), Set.range (keep k D) ⊆ Set.range f ∧
      ((mat n l k (D+4) c).submatrix f id).det ≠ 0 := by
  apply minor_extending _ (keep k D) (mat_inj hc (by omega) hl hk (by omega) (by omega))
  have eq : (((mat n l k (D+4) c).map ι).row ∘ keep k D) =
      ((mat n l k D c).map ι).row := by
    funext j i
    cases j <;> cases i <;> rfl
  rw [eq]
  exact full_rows hc hk hd hl he

end
end OMA.A274721.Interpolation.Prefix
