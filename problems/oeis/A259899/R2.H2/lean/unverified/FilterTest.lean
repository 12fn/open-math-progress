import Separation
namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real Records Bounds Last Rapid.Fast
noncomputable section
attribute [local instance] Rapid.High.config Rapid.High.quality
variable {K : ℝ} {i j m : ℕ}

def Survivor (s : ℝ) (m j : ℕ) :=
  Keep s m j ∧ Spaced s j ∧ grid s j < centerCut s + 10^90/X j

def Check (s : ℝ) (m h : ℕ) : Prop :=
  Survivor s m h ∧ ((∀ i, Survivor s m i → h ≤ i) ∨ (∀ i, Survivor s m i → i ≤ h))

lemma survivor_pass (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m) (hl : 10^198 < m)
    (ht : ∀ i, Check (K^2) m i → lateTest (K^2) i)
    (hh : Survivor (K^2) m j) : lateTest (K^2) j := by
  classical
  have hf : {i | Survivor (K^2) m i}.Finite :=
    (finite_step hk hm m hr).subset fun _ h => h.1.1
  let T := hf.toFinset
  have mem (i) : i ∈ T ↔ Survivor (K^2) m i := Set.Finite.mem_toFinset _
  have H : j ∈ T := (mem _).mpr hh
  have ht' : T.Nonempty := ⟨_,H⟩
  let i := T.min' ht'
  let k := T.max' ht'
  have hi : Survivor (K^2) m i := (mem _).mp (T.min'_mem ht')
  have hk' : Survivor (K^2) m k := (mem _).mp (T.max'_mem ht')
  have ti := ht i ⟨hi,.inl (fun j hj => T.min'_le _ ((mem j).mpr hj))⟩
  have tk := ht k ⟨hk',.inr (fun j hj => T.le_max' _ ((mem j).mpr hj))⟩
  rcases (T.min'_le _ H).eq_or_lt with he|he
  · exact he ▸ ti
  rcases (T.le_max' _ H).eq_or_lt with he'|he'
  · exact he'.symm ▸ tk
  exact interior hk hm hr hl hi.1.1 hh.1.1 hk'.1.1 he he' ti tk


theorem root_test (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ m : ℕ, den ≤ m → Record (1/K^2) m →
        ∀ j, Check (K^2) m j →
        max (cutoff (-2)) (centerCut (K^2) - 10^90/X j) < grid (K^2) j ∧
        dyckHeightCount (previous (K^2) j) (j+1) ≤ dyckHeightCount (previous (K^2) j) j := by
  constructor
  · intro h m _ _ j hj
    have hlarge := hj.1.1.1.1
    have ht := (law_iff_late hk hm).mp (law_iff_h2.mpr h) j (by omega)
    exact ⟨max_lt ((sharp_late hk hm hlarge tight_cert).1 ht)
      ((refine_test hk hm hlarge).1 ht),(late_iff hk hm (by omega : 100 < j)).mp ht⟩
  intro ht
  apply law_iff_h2.mp
  apply (law_iff_late hk hm).mpr
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hh
    by_cases hl : (j+2)^2 < den
    · apply (late_bounds hk hm hh).2
      exact Rapid.Fast.grid_prefix Rapid.High.valid 19295 pass19295 hk hm j hh hl
    by_contra hf
    have hj : 18*10^99 < j+2 := by
      by_contra! he
      exact hf ((late_bounds hk hm hh).2
        (Lattice.grid_prefix hk hm j hh (he.trans_lt Lattice.covered)))
    have hmin : Minimum (K^2) (j+2) := by
      intro L hL
      by_contra! he
      rcases le_or_gt L (18*10^99) with h|h
      · exact hf (prefix_level hk hm h hj he)
      let i := L-2
      have hi : i+2 = L := by unfold i; omega
      rw [← hi] at he
      exact hf (inherit_rem hk hm (by omega) (by omega) (ih i (by omega) (by omega)) he)
    have hg := lt_of_not_ge (mt (sharp_late hk hm hj tight_cert).2 hf)
    have hb : grid (K^2) j < 0.11 := hg.trans (by linarith only [edge_bounds.2.2.2])
    obtain ⟨m,hm',hr,hc⟩ := candidate_exists hk hm hj hb
    have hden := Last.lower (scale_bounds hk hm).1 Last.certificate.1 (den_error hk hm) hr.1
      (le_of_not_gt hl) hc.2.1
    have hs : Survivor (K^2) m j := ⟨⟨⟨hj,hc,hb⟩,le_of_not_gt hl,hmin,hg⟩,
      first_spaced hk hm hj hf (fun i h₁ h₂ => ih i h₂ h₁),
      lt_of_not_ge (mt (refine_test hk hm hj).2 hf)⟩
    apply hf
    apply survivor_pass hk hm hr hm' _ hs
    intro i hi
    have := hi.1.1.1.1
    exact (late_iff hk hm (by omega : 100 < i)).mpr (ht m hden hr i hi).2

end
end HeightSwitch.Root
