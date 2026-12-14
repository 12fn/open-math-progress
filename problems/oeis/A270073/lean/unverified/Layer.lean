import HalfTriple
namespace FourSquareRefinement.Spin
open Point

def rad (k : ℕ) : ℤ := 2^k * cutoff

def Layer : ℕ → Set Point
  | 0 => {v | v.Q=0 ∧ 0 < v.N ∧ v.N ≤ cutoff}
  | k+1 => Layer k ∪ {v | ∃ u ∈ Layer k, ∃ w ∈ Layer k, u.polar w=0 ∧
      u.comb w 1 1=v ∧ 2*u.N ≤ v.N ∧ 2*w.N ≤ v.N ∧ v.N ≤ rad (k+1)}

lemma radStep (k : ℕ) : rad (k+1)=2*rad k := by unfold rad; rw [pow_succ]; ring

lemma radBase (k : ℕ) : cutoff ≤ rad k := by
  induction k with
  | zero => simp [rad]
  | succ k ih => rw [radStep]; unfold cutoff at *; omega

theorem layerIff (k : ℕ) (v : Point) :
    v ∈ Layer k ↔ v.Q=0 ∧ 0 < v.N ∧ v.N ≤ rad k := by
  induction k generalizing v with
  | zero => simp [Layer,rad]
  | succ k ih =>
    rw [Layer]
    constructor
    · rintro (h|⟨u,hu,w,hw,ho,he,h₁,_,hl⟩)
      · obtain ⟨hq,hp,hb⟩ := (ih _).mp h
        exact ⟨hq,hp,by rw [radStep]; omega⟩
      obtain ⟨hu',hp,_⟩ := (ih _).mp hu
      exact ⟨he ▸ cone_comb hu' ((ih _).mp hw).1 ho 1 1,by omega,hl⟩
    rintro ⟨hq,hp,hl⟩
    rcases le_or_gt v.N (rad k) with h|h
    · exact Or.inl ((ih _).mpr ⟨hq,hp,h⟩)
    obtain ⟨u,w,hu,hw,ho,he,ha,hb,hc,hd⟩ := balancedLarge hq ((radBase k).trans_lt h)
    have ht := radStep k
    exact Or.inr ⟨u,(ih u).mpr ⟨hu,ha,by omega⟩,w,(ih w).mpr ⟨hw,hc,by omega⟩,
      ho,he,hb,hd,hl⟩

end FourSquareRefinement.Spin
