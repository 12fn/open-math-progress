import Omit4
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem cutoff_nine {B : ℕ} (hb : 2^112 ≤ B) :
    2^30*B ≤ (B/2^96)^9 := by
  have hr : 2^16 ≤ B/2^96 := by omega
  have hh : 2^127 ≤ (B/2^96)^8 :=
    (by decide : 2^127 ≤ ((2:ℕ)^16)^8).trans (Nat.pow_le_pow_left hr _)
  rw [pow_succ]
  exact le_trans (by omega) (Nat.mul_le_mul_right _ hh)

theorem cost_nine {P B : ℕ} (hb : 2^112 ≤ B) (hp : B*B ≤ 12*P) :
    2^31*(20+11*(2^30*B)+2^30*(2^30*B*(B/2^96))) ≤ P := by
  have h1 := Nat.mul_le_mul_left B (show 2^96*(B/2^96) ≤ B by omega)
  have h2 := Nat.mul_le_mul_left B hb
  linarith only [h1,h2,hp,hb]

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem few_failure {D R H s : ℕ} (ht : T b n ≤ D) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s+2) (hu : 11*B b ≤ D*R^s) :
    X b < 2^(5*(max ((s+2)*(H^s+1)).sqrt 2+1)+1)*(20+11*D+K b n*(D*R^s)) := by
  unfold T at ht
  have hs : spans b n (fun _ => D) := by
    intro _ _ i hi j hj _ _
    have := (mem_events.mp hi).1
    have := (mem_events.mp hj).1
    dsimp only;omega
  have hm := h.fewer_nonfirst hs hd hh hr hb hu
  have hv := h.precise_drop (aboveSize b n (D*R^s))
  apply hv.trans_le
  apply Nat.mul_le_mul
  · have := Nat.sqrt_le_sqrt hm
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold expense
  exact Nat.add_le_add (by omega) (above_kept h.lt)

theorem root112 (hc : ¬(X n).Prime) : 2^112 ≤ B b := by
  have hp : X N₂ ≤ X b := by have := h.starts_after hc;unfold X;omega
  exact le_trans (by decide +kernel : 2^112 ≤ B N₂) (Nat.sqrt_le_sqrt (by omega))

theorem support_four (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^30) :
    4 ≤ (bases b n).card := by
  by_contra! hv
  have hb := h.root112 hc
  have ht : T b n ≤ 2^30*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ hk)
  have hu : 11*B b ≤ 2^30*B b*(B b/2^96)^1 := by
    rw [pow_one]
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hh := h.few_failure ht (by omega) (by decide) (cutoff_nine hb)
    (show (bases b n).card ≤ 1+2 by omega) hu
  have hs : B b*B b ≤ 12*X b := (Nat.sqrt_le _).trans (by have := h.pos;unfold X;omega)
  simp only [pow_one] at hh
  have h31 : 5*(max (Nat.sqrt ((1+2)*(9+1))) 2+1)+1 = 31 := by decide +kernel
  rw [h31] at hh
  exact hh.not_ge (le_trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show K b n ≤ 2^30 by omega)) _))
      (cost_nine hb hs))

end Cycle
end ZeroSpacing




