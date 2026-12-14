import Detector
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

theorem rate_plus (_hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    s*gapTime b n j+t=t*g j := by
  rw [show s*gapTime b n j = t*(g j-1) from hr,←Nat.mul_succ,Nat.succ_eq_add_one,
    Nat.sub_add_cancel (g_positive j)]

theorem divisor_linear (hu : q = 1+s*e) : q.Coprime s := by
  rw [hu,Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

namespace Cycle
variable (h : Cycle b n)
include h

theorem detect_wait (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (hq : 1 < q) (hd : q ∣ detector b n s t j) (hs : q.Coprime s)
    (hw : 0 < w) (he : q ∣ s*w+t) : gapTime b n j ≤ w := by
  by_contra! hh
  have hv := hd.trans (h.detect_value hj hr)
  have hu := Nat.dvd_sub hv he
  rw [←rate_plus hj hr,show s*a j+(s*gapTime b n j+t)-(s*w+t) =
      s*(a j+(gapTime b n j-w)) by
        rw [mul_add,Nat.mul_sub];have := Nat.mul_le_mul_left s hh.le;omega] at hu
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  exact (h.gap_window hl hn.le).forbid hq (hd.trans (detect_right _ _ _ _ _))
    (by omega : 0 < gapTime b n j-w) (by omega) (hs.dvd_of_dvd_mul_left hu)

theorem detect_least (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hq : 1 < q) (hd : q ∣ detector b n s t j) (he : q = 1+s*e) :
    g j ≤ q := by
  have hp : 0 < e := Nat.pos_of_mul_pos_left (show 0 < s*e by omega)
  have hv : q ∣ s*(t*e)+t := by
    rw [he,show s*(t*e)+t=t*(1+s*e) by ring]
    exact dvd_mul_left _ _
  have hh := h.detect_wait hj hr hq hd (divisor_linear he) (Nat.mul_pos ht hp) hv
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [←rate_plus hj hr,he,show t*(1+s*e)=s*(t*e)+t by ring]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _

end Cycle
end ZeroSpacing
