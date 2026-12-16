import SB
namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

theorem control (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < D) (hl : l ≤ n)
    (he : 2*k+D+2 = 2*l) :
    ∃ i j : Col l, ∀ v, ((mat n l k D c).map ι).mulVec v = 0 →
      v i = 0 → v j = 0 → v = 0 := by
  have h3 : 3 ≤ l := by omega
  let u : Fin l := ⟨l-1,by omega⟩
  let w : Fin l := ⟨l-2,by omega⟩
  have fb (v : Col l → ℂ) : (fstP v).natDegree < l := block_deg _ (by omega)
  have gb (v : Col l → ℂ) : (sndP v).natDegree < l := block_deg _ (by omega)
  have fd (v : Col l → ℂ) (hv : v (.inl u) = 0) : (fstP v).natDegree < l-1 :=
    degree_drop (by omega) (fb v) ((block_coeff _ u).trans hv)
  have gd (v : Col l → ℂ) (hv : v (.inr u) = 0) : (sndP v).natDegree < l-1 :=
    degree_drop (by omega) (gb v) ((block_coeff _ u).trans hv)
  by_cases h : ∀ v, ((mat n l k D c).map ι).mulVec v = 0 →
      v (.inl u) = 0 → v (.inr u) = 0 → v = 0
  · exact ⟨_,_,h⟩
  push Not at h
  obtain ⟨x,hx,hf,hg,hne⟩ := h
  have xfit := fits_of_kernel hc hk x hx
  have h1 := fd x hf
  have h2 := gd x hg
  have alt : (fstP x ≠ 0 ∧ (sndP x).natDegree ≤ (fstP x).natDegree) ∨
      (sndP x ≠ 0 ∧ (fstP x).natDegree ≤ (sndP x).natDegree) := by
    by_cases ef : fstP x = 0
    · exact Or.inr ⟨fun eg => hne (blocks_zero ⟨ef,eg⟩),by simp [ef]⟩
    rcases le_or_gt (sndP x).natDegree (fstP x).natDegree with ho|ho
    · exact Or.inl ⟨ef,ho⟩
    · exact Or.inr ⟨by intro eg; simp [eg] at ho, ho.le⟩
  rcases alt with ⟨hn,ht⟩|⟨hn,ht⟩
  · refine ⟨.inl u,.inl w,?_⟩
    intro v hv hu hw
    have vf := fits_of_kernel hc hk v hv
    have e := same he (by omega) (by omega) (fb v) (gb v) xfit vf
    have ht' : (fstP v).natDegree < l-2 :=
      degree_drop (l:=l-1) (by omega) (fd v hu) ((block_coeff _ w).trans hw)
    exact vanish hc hk hd hl he v vf ht' ((companion hn ht e).trans_lt ht')
  · refine ⟨.inr u,.inr w,?_⟩
    intro v hv hu hw
    have vf := fits_of_kernel hc hk v hv
    have e := same he (by omega) (by omega) (fb v) (gb v) xfit vf
    have ht' : (sndP v).natDegree < l-2 :=
      degree_drop (l:=l-1) (by omega) (gd v hu) ((block_coeff _ w).trans hw)
    exact vanish hc hk hd hl he v vf ((companion hn ht e.symm).trans_lt ht') ht'

end
end OMA.A274721.Interpolation.Prefix
