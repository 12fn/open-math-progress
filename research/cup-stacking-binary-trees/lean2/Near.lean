import Relay

namespace Cup.Large

/-- A stack which can visit an opposite leaf before visiting the target.
W is the distance from this leaf to the target. At local depth i in
the target half, the distance to the leaf is W - t + i. -/
def Detour (W t i x : ℕ) : Prop :=
  i+4 ≤ t ∧ t ≤ i+8 ∧ x+t = W+i

/-- An off-path subtree and the common parent. The local target depth
in the *other* child is t, hence the direct distance is t+2+i. -/
def Route (W m t : ℕ) : Prop :=
  ∃ b, Reach (m+1) (stem 1 (init m)) (below 1 b) ∧
    ∀ p, b p ≠ 0 → b p = t+2+p.length ∨ Detour W t p.length (b p)

lemma Route.shave {W m t L} (r : Route W (m-4) t)
    (hm : 4 ≤ m) (hl : L ≤ m) (h : Band (m+(t+2)) 3 L) :
    Route W m t := by
  obtain ⟨a,ra,wa⟩ := r
  obtain ⟨_,X,⟨b,rb,top,pb⟩,hw⟩ := h.lift hl
  have sep : Apart (init (m-4)) (cut m b) := by
    intro p hp
    simp [init] at hp
    simp [cut, show p.length+3 < m by omega]
  have play := rb.stem 1
  rw [cut_split hm top,stem_add] at play
  refine ⟨a+cut m b,?_,?_⟩
  · rw [below_add]
    exact play.trans' ((ra.frame (sep.stem 1)).mono (by omega))
  intro p hp
  by_cases e : a p = 0
  · simp only [Pi.add_apply,e,zero_add] at hp ⊢
    simp [cut] at hp
    have plen : p.length ≤ m := by
      by_contra hn
      exact hp.2 (rb.zero_stays p (by simp [init, hn]))
    have ht := pop_of_vertex 3 m b p plen (by omega) hp.2
    rw [pb] at ht
    have := hw _ ht
    simp only at this
    left
    simp [cut,show ¬ p.length + 3 < m by omega]
    omega
  · have z : init (m-4) p ≠ 0 := by
      intro ez;apply e
      simpa only [below_get] using ra.zero_stays (line 1++p) (by rw [stem_get,ez])
    simpa only [Pi.add_apply,sep p z,add_zero] using wa p e

/-- Peel down to one of four consecutive heights t-7 through t-4.
The last conversion aims at a remote leaf, not at the target. -/
theorem route (W m t : ℕ) (hw : 5408 ≤ W) (hu : W < 2^20)
    (ht : 100 ≤ t) (htw : t+2 < W) (hm : t ≤ m+7) : Route W m t := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases e : m+4 ≤ t
    · have r := harvest m 1 (W-t) (by omega) (by omega) (by omega) (by omega)
        [] (by simp) (by simp)
      rw [Multiset.coe_nil,loads_nil] at r
      obtain ⟨a,ra,ha⟩ := r.sharp
      refine ⟨a,ra,fun p hp => Or.inr ?_⟩
      obtain ⟨eq,lo,hi⟩ := ha p hp
      unfold Detour
      omega
    obtain ⟨l,b,hl⟩ := shortBands (m+(t+2)) (by omega)
    exact (ih (m-4) (by omega) (by omega)).shave (by omega) (by omega) b

end Cup.Large
