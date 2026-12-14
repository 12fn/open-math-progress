import DeleteClock
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

namespace Cycle
variable (h : Cycle b n)
include h
theorem delete_step {c k N v : ℕ} (hc : ¬(X n).Prime)
    (hR : 24*kept E b n ≤ B b) (ht : 1 ≤ t)
    (hk : E.card ≤ k) (hp : i ≤ highCount b n 9) (hq : j ≤ highCount b n 257)
    (hr : s ≤ highCount b n t)
    (hs : 256*(12+(11+t)*k) ≤ 256*c+11*(224*i+31*j)+256*t*s)
    (hn : 1200 ≤ N) (hx : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂)
    (hv : 3875*v ≤ N^2+3874) :
    v ≤ highCount b n t := by
  have hd : expense (aboveSize b n (t*B b)) b n ≤ c*B b := by
    have he : 256*(12+(11+t)*E.card) ≤ 256*c+11*(224*highCount b n 9+
        31*highCount b n 257)+256*t*highCount b n t := by
      apply (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)).trans
      exact hs.trans (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add
          (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq))) _)
        (Nat.mul_le_mul_left _ hr))
    unfold expense
    change 20+11*T b n+_ ≤ _
    linarith only [h.delete_clock hc hR, deleted_cap hR ht, hR, Nat.mul_le_mul_right (B b) he,
      h.many_units_scale hc]
  have hh := h.sharp_number hc hd hn hx
  unfold highCount
  omega
end Cycle
end ZeroSpacing


