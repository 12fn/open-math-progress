import ExTri
import ExFour
import FiniteG
import LiftG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.deep (h : MatchAt s t u) (ha : a ∈ s) : a+3 ≤ s.sum := by
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.sum_cons]
  by_contra! hlt
  obtain ⟨rfl, b, k, rfl, hkb⟩ := h.two_tail (by omega)
  change MatchAt ({a,1,1} : Multiset ℕ) {b,k} u at h
  obtain ⟨hd,h3,he⟩ := h.crossing_pair hkb
  rcases he with rfl | ⟨rfl,h6⟩
  · obtain rfl : a=b+1 := by omega
    rcases le_or_gt 6 b with hb|hb
    · exact tri_large hb h
    · exact tri_small hkb (by omega) h
  · obtain rfl : a=b+2 := by omega
    exact four_exclude hkb h6 h

lemma MatchAt.weight_six (h : MatchAt s t u) : 6 ≤ s.sum := by
  rcases h.large_part with ⟨a,ha,h3⟩ | ⟨a,ha,h3⟩
  · have := h.deep ha; omega
  · rw [h.hd]
    have := h.flip.deep ha; omega

end
end Granvik
