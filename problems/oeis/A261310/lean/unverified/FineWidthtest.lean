import FineCount
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem fine_thin {N k j w : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ j)
    (hj : j ≤ 2^k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*((14+2*w*k)*(j+1)))^2 ≤ (20^N)^2*X N₂)
    (hw : thin b n w) : N^2 ≤ 4830*(w+1) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw.large 1))
  apply h.fine_number hc _ hN hv
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X
    omega
  have h2 : T b n ≤ (j+1)*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _))
  have h3 := (hw.mass h.lt (hk.trans hj)).trans (Nat.mul_le_mul_left _ h2)
  unfold T at h2
  unfold expense
  linarith only [h1,h2,h3,Nat.le_mul_of_pos_left (B b) (show 0 < j+1 by omega)]

theorem width177 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) : ¬ thin b n 176 := by
  intro hw
  have := h.fine_thin hc hk (by decide : 10^9 ≤ 2^30) (by decide : 160 ≤ 926)
    (by decide +kernel) hw
  omega

theorem width237 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) : ¬ thin b n 236 := by
  intro hw
  have := h.fine_thin hc hk (by decide : 10^6 ≤ 2^20) (by decide : 160 ≤ 1070)
    (by decide +kernel) hw
  omega

end Cycle
end ZeroSpacing

