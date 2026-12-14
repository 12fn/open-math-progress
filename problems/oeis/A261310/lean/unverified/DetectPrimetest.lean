import DetectA
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

theorem rate_odd_divisor (hs : 0 < s) (hl : s ≤ 2) (hq : 1 < q) (hc : q.Coprime 10) :
    ∃ e, q = 1+s*e := by
  have hn : ¬2 ∣ q := fun h => absurd (hc.of_dvd_left h) (by decide)
  interval_cases s
  · exact ⟨q-1,by omega⟩
  · exact ⟨q/2,by omega⟩

namespace Cycle
variable (h : Cycle b n)
include h

theorem detect_prime (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hs : 0 < s) (hl : s ≤ 2) :
    g j = (detector b n s t j).minFac ∧ (g j).Prime := by
  let D := detector b n s t j
  have hv := h.detect_left hj hr
  have hc := (candidate_clean j).of_dvd_left (detect_right b n s t j)
  have hg := (mem_events.mp hj).2
  have hp := Nat.minFac_prime (show D ≠ 1 by
    intro he
    change g j ∣ D at hv
    rw [he] at hv
    exact hg.ne' (Nat.eq_one_of_dvd_one hv))
  obtain ⟨e,he⟩ := rate_odd_divisor hs hl hp.one_lt (hc.of_dvd_left (Nat.minFac_dvd D))
  have heq : g j = D.minFac := le_antisymm
    (h.detect_least hj hr ht hp.one_lt (Nat.minFac_dvd _) he) (Nat.minFac_le_of_dvd hg hv)
  exact ⟨heq,heq.symm ▸ hp⟩

theorem detect_square (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hs : 0 < s) (hl : s ≤ 2) :
    detector b n s t j = g j ∨ g j ^ 2 ≤ detector b n s t j := by
  rw [(h.detect_prime hj hr ht hs hl).1]
  by_cases hp : (detector b n s t j).Prime
  · exact Or.inl hp.minFac_eq.symm
  right
  have h₁ := (h.detect_prime hj hr ht hs hl).1
  have h₂ := (mem_events.mp hj).2
  exact Nat.minFac_sq_le_self (by intro he;rw [he] at h₁;simp at h₁;omega) hp

theorem natural_min (hj : j ∈ events b n) (hr : fixedRate b n 1 1 j) :
    g j = (C j).minFac := by
  obtain ⟨⟨hl,hn⟩,hg⟩ := mem_events.mp hj
  have hp := Nat.minFac_prime (show C j ≠ 1 by unfold C X;omega)
  have hd := Nat.minFac_dvd (C j)
  have hw := h.gap_window hl hn.le _ hp.one_lt hd
  have he := (candidate_clean j).of_dvd_left hd
  have hg' := size_clean j
  have hn : ¬2 ∣ (C j).minFac := fun hx => absurd (he.of_dvd_left hx) (by decide)
  have hu : ¬2 ∣ g j := fun hx => absurd (hg'.of_dvd_left hx) (by decide)
  have ht := Nat.minFac_le_of_dvd hg (jump_coords.mp (dvd_refl (g j))).2
  unfold fixedRate at hr
  omega

end Cycle
end ZeroSpacing

