import Interpolate
namespace HeightSwitch.Endpoints
open Real Bounds Records OMA.S_oeis_a259899
noncomputable section

theorem law_iff_h2 : Law ↔ OMA.R_oeis_a259899_R2.H2 := by
  constructor
  · rintro ⟨K,q,r,hk,hM,hf⟩ J hj hN
    have he := scale_unique.unique (y₁ := K) (y₂ := J) ⟨hk,hM⟩ ⟨hj,hN⟩
    subst J
    exact ⟨q,r,hf⟩
  · intro h
    obtain ⟨K, ⟨hk,hm⟩,_⟩ := scale_unique
    obtain ⟨q,r,hf⟩ := h K hk hm
    exact ⟨K,q,r,hk,hm,hf⟩

def Extreme (s : ℝ) (m h : ℕ) : Prop :=
  Required s m h ∧ ((∀ i, Required s m i → h ≤ i) ∨ (∀ i, Required s m i → i ≤ h))

lemma at_most_two {s : ℝ} {m i j k : ℕ} (hi : Extreme s m i)
    (hj : Extreme s m j) (hk : Extreme s m k) (hij : i < j) (hjk : j < k) :
    False := by
  rcases hj.2 with h|h
  · exact hij.not_ge (h _ hi.1)
  · exact hjk.not_ge (h _ hk.1)

variable {K : ℝ} {m h : ℕ}

theorem all_of_extremes (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m) (hl : 10^198 < m)
    (ht : ∀ i, Extreme (K^2) m i → lateTest (K^2) i)
    (hh : Required (K^2) m h) : lateTest (K^2) h := by
  classical
  let T := (finite_step hk hm m hr).toFinset
  have mem (i) : i ∈ T ↔ Required (K^2) m i := Set.Finite.mem_toFinset _
  have H : h ∈ T := (mem _).mpr hh
  have ht' : T.Nonempty := ⟨_,H⟩
  let i := T.min' ht'
  let k := T.max' ht'
  have hi : Required (K^2) m i := (mem _).mp (T.min'_mem ht')
  have hk' : Required (K^2) m k := (mem _).mp (T.max'_mem ht')
  have ti := ht i ⟨hi,.inl (fun j hj => T.min'_le _ ((mem j).mpr hj))⟩
  have tk := ht k ⟨hk',.inr (fun j hj => T.le_max' _ ((mem j).mpr hj))⟩
  rcases (T.min'_le _ H).eq_or_lt with he|he
  · exact he ▸ ti
  rcases (T.le_max' _ H).eq_or_lt with hf|hf
  · exact hf.symm ▸ tk
  exact interior hk hm hr hl hi hh hk' he hf ti tk

def ExtremesPass (s : ℝ) :=
  ∀ m : ℕ, 10^198 < m → Record (1/s) m → ∀ h, Extreme s m h → lateTest s h

theorem h2_iff_extremes (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔ ExtremesPass (K^2) := by
  rw [← law_iff_h2]
  constructor
  · intro H m _ _ h hh
    have := hh.1.1
    exact (law_iff_late hk hm).mp H h (by omega)
  · intro ht
    apply (sparse_criterion hk hm).mpr
    intro m hl hr h hh
    have hh' := all_of_extremes hk hm hr hl (ht m hl hr) hh
    exact ⟨(Threshold.sharp_late hk hm hh.1 Threshold.tight_cert).1 hh', fun _ => hh'⟩

theorem h2_iff_two_per_convergent (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
    ∀ t : ℕ, let m := ((1/K^2 : ℝ).convergent t).den
      10^198 < m → Record (1/K^2) m → ∀ h, Extreme (K^2) m h →
        dyckHeightCount (previous (K^2) h) (h+1) ≤ dyckHeightCount (previous (K^2) h) h := by
  rw [h2_iff_extremes hk hm]
  constructor
  · intro H t m hl hr h hh
    have := hh.1.1
    exact (late_iff hk hm (by omega : 100 < h)).mp (H m hl hr h hh)
  · intro H m hl hr h hh
    obtain ⟨t,he⟩ := record_convergent (by omega : 1 < m) hr
    have ht := H t
    dsimp only at ht
    rw [he] at ht
    have := hh.1.1
    exact (late_iff hk hm (by omega : 100 < h)).mpr (ht hl hr h hh)

end
end HeightSwitch.Endpoints
#print axioms HeightSwitch.Endpoints.h2_iff_two_per_convergent
