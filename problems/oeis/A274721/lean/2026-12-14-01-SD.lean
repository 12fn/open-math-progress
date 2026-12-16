import SC
namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

theorem independent {m r : Type} [Fintype m] [Fintype r] (A : Matrix r m ℂ)
    (hc : Fintype.card r + 2 = Fintype.card m)
    (h : ∃ i j : m, ∀ v, A.mulVec v = 0 → v i = 0 → v j = 0 → v = 0) :
    LinearIndependent ℂ A.row := by
  obtain ⟨i,j,hij⟩ := h
  let K := LinearMap.ker A.mulVecLin
  let f : K →ₗ[ℂ] ℂ × ℂ :=
    ((LinearMap.proj i).prod (LinearMap.proj j)).comp K.subtype
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    have h1 : v.val i = 0 := congrArg Prod.fst hv
    have h2 : v.val j = 0 := congrArg Prod.snd hv
    exact Subtype.ext (hij _ v.property h1 h2)
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_prod,Module.finrank_self] at hle
  have hr := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hr
  rw [linearIndependent_iff_card_le_finrank_span,Set.finrank,← Matrix.rank_eq_finrank_span_row]
  change Fintype.card r ≤ Module.finrank ℂ (LinearMap.range A.mulVecLin)
  unfold K at hle
  omega

theorem full_rows (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < D) (hl : l ≤ n)
    (he : 2*k+D+2 = 2*l) :
    LinearIndependent ℂ ((mat n l k D c).map ι).row := by
  apply independent _ _ (control hc hk hd hl he)
  simp [Row,Col]
  omega

end
end OMA.A274721.Interpolation.Prefix
