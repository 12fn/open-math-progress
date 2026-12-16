import ShortTrial
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma short_all {d : ℕ} (hl : 18 ≤ d) (hu : d < 245) : ShortGood d := by
  exact tailChecks_good (by decide : 0 < 100000000) batch18 hl
    (by change d < 18+227; exact hu)

lemma MatchAt.three_done {a : ℕ} {s t : Multiset ℕ} {u : ℝ}
    (h : MatchAt (a ::ₘ s) t u) (hs : s.sum=3) : False := by
  obtain ⟨b,hb,hle⟩ := t.toFinset.exists_max_image id (by simpa using h.tn)
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp hb)
  have hl : ∀ i ∈ t, i ≤ b :=
    fun i hi => hle _ (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem hi))
  have hd := h.large_weight
  rw [Multiset.sum_cons,hs] at hd
  apply h.check_three hs hl
  apply short_all hd
  by_contra! hu
  obtain ⟨ht,ht'⟩ := h.three_range hs hl
  exact hu.not_gt (h.three_high hs ht (h.three_limit hs ht' (by omega)))

lemma MatchAt.deep_four {a : ℕ} {s t : Multiset ℕ} {u : ℝ}
    (h : MatchAt s t u) (ha : a ∈ s) : a+4 ≤ s.sum := by
  have hd := h.deep ha
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.sum_cons] at hd ⊢
  by_contra! hu
  exact h.three_done (by omega)

end
end Granvik
