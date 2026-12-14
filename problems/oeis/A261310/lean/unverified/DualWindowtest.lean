import BetterCount
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def highCount (b n t : ℕ) := (aboveSize b n (t*B b)).card

theorem high_bound (hl : b < n) (t : ℕ) : highCount b n t ≤ K b n :=
  (card_le_card (filter_subset _ _)).trans_eq (card_events hl)

theorem high_kept (hl : b < n) (t : ℕ) :
    kept (aboveSize b n (t*B b)) b n + highCount b n t*(t*B b) ≤ K b n*(t*B b) := by
  rw [kept_complement]
  have ht : (∑ i ∈ events b n \ aboveSize b n (t*B b), g i) ≤
      ∑ _i ∈ events b n \ aboveSize b n (t*B b), t*B b := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hh,hf⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun hv => hf (mem_filter.mpr ⟨hh,hv⟩)
  apply (Nat.add_le_add_right ht _).trans
  rw [sum_const,smul_eq_mul,highCount,←add_mul,card_sdiff_add_card_eq_card
    (show aboveSize b n (t*B b) ⊆ events b n from filter_subset _ _),card_events hl]

namespace Cycle
variable (h : Cycle b n)
include h

theorem dual_wait (hc : ¬(X n).Prime) (hi : i ∈ events b n) :
    256 * gapTime b n i + (if 9 * B b < g i then 224 * B b else 0) +
      (if 257 * B b < g i then 31 * B b else 0) ≤ 256 * B b := by
  have hv := h.wait_product hi
  have ht : 1000 ≤ B b := le_trans (by decide) (h.root112 hc)
  have hh := Nat.mul_le_mul_left (B b) ht
  by_cases ha : 257 * B b < g i
  · have hx := (Nat.mul_le_mul_left (gapTime b n i) ha.le).trans_lt hv
    rw [if_pos ha,if_pos (by omega : 9*B b < g i)]
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 257 * B b)
    nlinarith only [hx,ht,hh]
  rw [if_neg ha]
  split
  · rename_i he
    have hx := (Nat.mul_le_mul_left (gapTime b n i) he.le).trans_lt hv
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 9 * B b)
    nlinarith only [hx,ht,hh]
  have := h.wait_root hi
  omega

theorem dual_clock (hc : ¬(X n).Prime) :
    256*T b n + (224*highCount b n 9 + 31*highCount b n 257)*B b ≤
      (256+256*K b n)*B b := by
  have hh := sum_le_sum (s:=events b n) (fun i hi => h.dual_wait hc hi)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,←sum_filter,
    sum_const,smul_eq_mul,sum_const,smul_eq_mul,sum_const,smul_eq_mul,card_events h.lt] at hh
  have hv := h.final_post hc
  have ha := h.previous_value h.lt le_rfl
  rw [h.stop] at ha
  have ht := waits_full h.lt
  have hx : T b n ≤ (∑ i ∈ events b n, gapTime b n i) + B b := by unfold T;omega
  unfold highCount aboveSize
  linarith only [hh,hx]
end Cycle
end ZeroSpacing

