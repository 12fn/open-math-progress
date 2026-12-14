import Layers4
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def cubicMass (v : ℕ) := v*(v+1)*(v+2)

theorem cubic_step (v : ℕ) : cubicMass (v+2) = cubicMass v + 6*(v+2)^2 := by
  unfold cubicMass;ring

theorem cubic_mono : Monotone cubicMass := by
  intro i j hij
  exact Nat.mul_le_mul (Nat.mul_le_mul hij (by omega)) (by omega)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem fast_square {k u s : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b)) (hu : 20 ≤ u) :
    u^2 < 100 * (fast b n s).card := by
  have h₁ := h.fast_log hc hk s
  have h₂ : u < 10*(fast b n s).card.sqrt := by omega
  have hv := Nat.pow_lt_pow_left h₂ (by decide : 2 ≠ 0)
  rw [mul_pow] at hv
  exact hv.trans_le (Nat.mul_le_mul_left _ (Nat.le_sqrt'.mp le_rfl))

theorem fast_cubic {k u s t : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b)) (ht : u ≤ t) :
    cubicMass u ≤ 300 * fastTotal b n s t + cubicMass 19 := by
  induction t generalizing u s with
  | zero =>
    exact le_trans (cubic_mono (by omega : u ≤ 19)) (Nat.le_add_left _ _)
  | succ t ih =>
    by_cases hu : 20 ≤ u
    · have he := h.fast_square hc hk hl hu
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ u)
      have hv := ih (u:=v) (s:=s+1) (by omega) (by omega)
      rw [cubic_step,fastTotal_step]
      omega
    · exact le_trans (cubic_mono (by omega : u ≤ 19)) (Nat.le_add_left _ _)

theorem exponent_lower {k u s t : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b)) (ht : u ≤ t) (hu : 20 ≤ u) (hs : 2 ≤ s) :
    cubicMass u + 6*(s-1)*u^2 < 300 * exponentSum b n s t + cubicMass 19 := by
  have hh := h.fast_cubic hc hk hl ht
  have he := Nat.mul_lt_mul_of_pos_left (h.fast_square hc hk hl hu)
    (show 0 < 6*(s-1) by omega)
  unfold exponentSum
  linarith only [hh,he]

end Cycle
end ZeroSpacing

