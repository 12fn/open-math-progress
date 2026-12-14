import DetectMin
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem previous_clean (hj : j ∈ events b n) :
    (g (prevJump b n j)).Coprime (C j) := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  have hi : b ≤ prevJump b n j ∧ prevJump b n j < j := previousAt_bound _ hl
  rw [←(h.previous_candidate hl hn.le).2,h.candidate_post hi.1 (hi.2.trans hn),
    add_comm,Nat.coprime_add_mul_right_right]
  exact size_clean _

theorem detect_factor (hj : j ∈ events b n) {A : ℕ}
    (ha : A*g j = s*denom (prevJump b n j)+t*heightAfter (prevJump b n j)) :
    detector b n s t j = Nat.gcd A (heightBefore j)*g j := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  have hi : b ≤ prevJump b n j ∧ prevJump b n j < j := previousAt_bound _ hl
  rw [detector,h.rate_factor hi.1 (hi.2.trans hn),←ha,(h.previous_clean hj).gcd_mul_right_cancel,
    h.candidate_pre hl hn,Nat.gcd_mul_right]

theorem detect_extra (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (he : detector b n s t j = r*g j) (ht : 0 < t) :
    r ∣ heightBefore j ∧
    (r = 1 ∨ (gapTime b n j ≤ r ∧ ∀ e, r = 1+s*e → g j ≤ r)) := by
  obtain ⟨⟨hl,hn⟩,hg⟩ := mem_events.mp hj
  have hv := detect_right b n s t j
  rw [he,h.candidate_pre hl hn] at hv
  have hd : r ∣ heightBefore j := (Nat.mul_dvd_mul_iff_right (g_positive j)).mp hv
  have hu : 0 < heightBefore j := by unfold heightBefore;omega
  have hh := Nat.pos_of_dvd_of_pos hd hu
  refine ⟨hd,or_iff_not_imp_left.mpr fun hne => ?_⟩
  have hp : 1 < r := by omega
  have := h.height_wait hj hp hd
  exact ⟨this,fun e => h.detect_least hj hr ht hp (by rw [he];exact dvd_mul_right _ _)⟩

end Cycle
end ZeroSpacing
#check Nat.mul_dvd_mul_iff_right
#check Nat.coprime_add_mul_right_right
