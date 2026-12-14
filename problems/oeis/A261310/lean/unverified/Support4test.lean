import LocalPack
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem short_power_check :
    100000001^(32*(6*(6+1))+(35-1)*35) ≤ (2^161)^(35*(2*6)) := by decide +kernel

theorem short_support_math {P d B : ℕ} (hp : X N₂ ≤ P) (hb : 2^100*B ≤ P)
    (hd : d ≤ 20 + 11*(10^6+1)*B + 10^6*2^161) :
    2*21^569*d ≤ 20^569*P := by
  have h₀ : 2^100 ≤ X N₂ := by decide +kernel
  have h₁ : 4*(2^42*(20+11*(10^6+1)*B)) ≤ P := by omega
  have h₂ : 2*21^569 ≤ 2^42*20^569 := by decide +kernel
  have h₃ : 4*(2*21^569*(10^6*2^161)) ≤ 3*20^569*X N₂ := by decide +kernel
  have hs {a b p t v r d : ℕ} (hd : d ≤ t+r) (hh : 4*(v*t) ≤ p)
      (ha : a ≤ v*b) (hv : 4*(a*r) ≤ 3*b*p) : a*d ≤ b*p := by
    linarith only [Nat.mul_le_mul_left a hd,Nat.mul_le_mul_left b hh,
      Nat.mul_le_mul_right t ha,hv]
  exact hs hd h₁ h₂ (h₃.trans (Nat.mul_le_mul_left _ hp))

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem support33 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6)
    (hr : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ 100 ∧ q ∣ g i) :
    33 ≤ (bases b n).card := by
  by_contra! hh
  have hs : spans b n (fun _ => 100000001) := by
    intro p hp i hi j hj h₁ h₂
    have ht : j ≤ i+(1+K b n*100) := h.time_spans hr p hp i hi j hj h₁ h₂
    dsimp;omega
  have hm := span_bound hs (by decide) (show (bases b n).card ≤ 32 by omega)
    (by decide : 0 < 35) (by decide : 0 < 6) short_power_check
  have hp : X N₂ ≤ X b := by have := h.starts_after hc;unfold X;omega
  have hb := sieve_sqrt_bound ((show 13*(2^100)^2 ≤ X N₂ by decide +kernel).trans hp)
  have ht : n-(b+1) ≤ (10^6+1)*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _))
  have hu := (above_kept (A:=2^161) h.lt).trans (Nat.mul_le_mul_right _ hk)
  have hd : expense (aboveSize b n (2^161)) b n ≤ 20+11*(10^6+1)*B b+10^6*2^161 := by
    unfold expense;linarith only [ht,hu]
  have := h.fine_square_cost (short_support_math hp hb hd) (by decide)
  omega

end Cycle
end ZeroSpacing


