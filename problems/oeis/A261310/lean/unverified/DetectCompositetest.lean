import DetectPrime
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

theorem factor_scale {x p k : ℕ} (hx : x=p*k) (hp : p≤k) (ht : t<p)
    (he : t*x ≤ s*p+t) : t^2*x ≤ s^2 := by
  have hh : t*k ≤ s := by
    by_contra! h
    have hu := Nat.mul_le_mul_right p h
    rw [Nat.succ_mul,mul_right_comm t k p, mul_assoc t p k,←hx] at hu
    omega
  rw [hx,show t^2*(p*k)=t*p*(t*k) by ring,sq]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ hp).trans hh) hh

namespace Cycle
variable (h : Cycle b n)
include h

theorem comp_scale (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hc : s.Coprime t) (hp : ¬(g j).Prime) :
    (g j = s+1 ∧ t = (g j).minFac) ∨ t^2*g j ≤ s^2 := by
  have hg := (mem_events.mp hj).2
  have hw := h.wait_minFac hj
  have he := rate_plus hj hr
  have hd := hc.dvd_of_dvd_mul_left (show s ∣ t*(g j-1) from
    hr ▸ (dvd_mul_right _ (gapTime b n j)))
  rcases lt_or_ge t (g j).minFac with hl|hl
  · right
    obtain ⟨k,hk⟩ := Nat.minFac_dvd (g j)
    have hh := Nat.minFac_sq_le_self (g_positive j) hp
    rw [sq] at hh
    have hu := Nat.le_of_mul_le_mul_left (hh.trans_eq hk)
      (Nat.minFac_pos (g j))
    apply factor_scale hk hu hl
    rw [←he]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left s hw) _
  left
  obtain ⟨d,hd⟩ := hd
  have hs : 0<s := Nat.pos_of_mul_pos_right (show 0<s*d by omega)
  have hw' : gapTime b n j=t*d := by
    apply Nat.eq_of_mul_eq_mul_left hs
    rw [show s*gapTime b n j=t*(g j-1) from hr,hd,mul_left_comm]
  have hh : d=1 := by
    have := Nat.le_of_mul_le_mul_left
      (show t*d ≤ t*1 by omega) ht
    have := Nat.pos_of_mul_pos_left (show 0<s*d by omega)
    omega
  rw [hh,mul_one] at hd hw'
  omega

end Cycle
end ZeroSpacing


