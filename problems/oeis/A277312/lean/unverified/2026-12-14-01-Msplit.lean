import Mentry
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma split_band {m q k d R : ℕ} {c : ℝ} (hk : 0 < k) (hq : q.Prime)
    (he : k = m*q) (hd : d ∣ k)
    (hb : |Real.log d - c*Real.log k| ≤ (R:ℝ)^2) :
    (d ∣ m) ∨ (k/d ∣ m ∧ |Real.log (k/d:ℕ) - (1-c)*Real.log k| ≤ (R:ℝ)^2) := by
  have hv := Nat.mul_div_cancel' hd
  have hqk : q ∣ d * (k/d) := by rw [hv,he]; exact dvd_mul_left _ _
  rcases hq.dvd_mul.mp hqk with h|h
  · right
    constructor
    · apply Nat.dvd_of_mul_dvd_mul_right hq.pos
      rw [← he]
      exact (Nat.mul_dvd_mul_left (k/d) h).trans (dvd_of_eq (Nat.div_mul_cancel hd))
    have hd0 := Nat.pos_of_dvd_of_pos hd hk
    have h0 := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) hk
    have hl : Real.log d + Real.log (k/d:ℕ) = Real.log k := by
      rw [← Real.log_mul (by positivity) (by positivity),← Nat.cast_mul,hv]
    rw [show Real.log (k/d:ℕ) - (1-c)*Real.log k = -(Real.log d - c*Real.log k)
      by linarith,abs_neg]
    exact hb
  · left
    apply Nat.dvd_of_mul_dvd_mul_right hq.pos
    rw [← he,← hv]
    exact Nat.mul_dvd_mul_left _ h

lemma no_union_cover {a b : Finset ℕ} {X V p : ℕ}
    (h : p ∉ anyCover X V a ∧ p ∉ anyCover X V b) :
    p ∉ anyCover X V (a ∪ b) := by
  intro hh
  obtain ⟨m,hm,hh⟩ := mem_biUnion.mp hh
  rcases mem_union.mp hm with h'|h'
  · exact h.1 (mem_biUnion.mpr ⟨m,h',hh⟩)
  · exact h.2 (mem_biUnion.mpr ⟨m,h',hh⟩)
#print axioms split_band
end OMA.A277312
