import TrioScale
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n D R H m : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem speed_support (hc : ¬(X n).Prime) (hf : ∀ p ∈ bases b n, p < R) :
    T b n ≤ B b + R*K b n := by
  have hm : ∑ i ∈ events b n, gapTime b n i ≤ ∑ _i ∈ events b n, R := by
    apply sum_le_sum
    intro i hi
    exact (h.wait_minFac hi).trans (hf _ (uses_bases hi _
      (Nat.minFac_prime (mem_events.mp hi).2.ne') (Nat.minFac_dvd _))).le
  rw [sum_const,smul_eq_mul,card_events h.lt,mul_comm] at hm
  have hh := h.final_post hc
  have hv := h.previous_value h.lt le_rfl
  rw [h.stop] at hv
  have := waits_full h.lt
  unfold T
  omega

theorem three_counts (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3)
    (hm : tenth b=m) :
    2^(max (49+4*m) (8+9*m)) < (m+1)*(K b n+1) := by
  obtain ⟨h₁,h₂⟩ := tenth_root _ _ (h.log_lower hc) hm
  have hb := h.root112 hc
  have hn : 2^(49+4*m) < (m+1)*(K b n+1) := by
    by_contra! hk
    obtain ⟨hr,hu⟩ := tenth_control hk h₁ h₂
    have hg := h.jumps467 hc
    have hv := Nat.mul_le_mul_right (B b) (show 11 ≤ K b n+1 by omega)
    have hd := h.three_drift hs (by omega) hv (h.time_bound hc) hr
    have ht : B b*B b ≤ 11*X b+10 := Nat.sqrt_le _
    have hh := h.pos
    unfold X at ht hd hh
    omega
  have hf : 2^(8+9*m) < (m+1)*(K b n+1) := by
    by_contra! hk
    obtain ⟨hr,hu⟩ := tenth_far hk h₂
    have ht := h.speed_support hc (h.three_small hc hs).2
    have hd : T b n ≤ 11*B b+2^153*(K b n+1) := by rw [mul_add];omega
    have hv := h.three_drift hs (by omega) (by omega) hd hr
    exact hv.not_ge (hu.trans (tenth_pow b m (h.log_lower hc) hm).1)
  rcases le_total (49+4*m) (8+9*m) with h'|h'
  · rwa [max_eq_right h']
  rwa [max_eq_left h']

theorem three_huge (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    2^49 ≤ K b n := by
  have hh := h.three_counts hc hs rfl
  have hm := Nat.lt_two_pow_self (n:=tenth b)
  by_contra! hn
  have hu : (tenth b+1)*(K b n+1) ≤ 2^(max (49+4*tenth b) (8+9*tenth b)) := by
    apply (Nat.mul_le_mul (show tenth b+1 ≤ 2^tenth b from hm) (show K b n+1 ≤ 2^49 by omega)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact hh.not_ge hu

end Cycle
end ZeroSpacing

