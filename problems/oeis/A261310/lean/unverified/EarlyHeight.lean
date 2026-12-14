import EarlyMass
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem event_height (hi : i ∈ events b n) :
    eventMass b i ≤ H i ∧ H i ≤ 10+12*eventMass b i+11*B b := by
  have ht := h.event_time hi
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hi
  have hm := h.mass_identity hl hr.le
  unfold H X at *
  omega

theorem event_height_kept (hi : i ∈ events b n) (E : Finset ℕ) :
    H i ≤ 2^E.card*(10+22*B b+12*kept E b i) := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
  have hp : 1 < C i := by unfold C X;omega
  have hq := (Nat.minFac_prime hp.ne').one_lt
  have hsq : (C i).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self hp.le (h.jump_comp hl hr hg))).trans
      (Nat.sqrt_le_sqrt (h.candidate_cap hl hr.le))
  have ht := h.kept_bound E hl hr.le _ hq (Nat.minFac_dvd _)
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show ignored E i ≤ E.card from card_filter_le _ _)))
  omega

variable (cut : EarlyCut b n j)
include cut

theorem early_low (hc : ¬(X n).Prime) : X b < 209*eventMass b j := by
  have ht := h.root_thirty hc
  have hp := h.root112 hc
  have hh := (h.event_height cut.at_event).2
  have hu := cut.after
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp cut.at_event
  have := (h.hstep hl hr).2
  omega

theorem early_omit (hc : ¬(X n).Prime) (E : Finset ℕ) :
    X b < 209*(2^E.card*(10+22*B b+12*kept E b j)) :=
  (h.early_low cut hc).trans_le (Nat.mul_le_mul_left _
    ((h.event_height cut.at_event).1.trans (h.event_height_kept cut.at_event E)))

theorem early_ranges (hc : ¬(X n).Prime) (hi : b < i) (hij : i ≤ j) :
    17*X b < 20*a i ∧ 3*X i < 5*X b ∧ X i < 2*a i := by
  have ht := h.event_time cut.at_event
  have hm := h.mass_identity hi (hij.trans (mem_events.mp cut.at_event).1.2.le)
  have hb := h.root_thirty hc
  have hh := cut.before
  have := eventMass_mono b hij
  unfold X at *
  omega

theorem early_quotient (hc : ¬(X n).Prime) (hi : b < i) (hij : i ≤ j) :
    2*hQuot i < denom i := by
  have ht := (h.early_ranges cut hc hi hij).2.2
  apply Nat.lt_of_mul_lt_mul_right (a:=g i)
  rw [mul_assoc,←hQuot_eq,←denom_eq,H]
  have := (h.size hi (hij.trans (mem_events.mp cut.at_event).1.2.le)).1
  omega

end Cycle
end ZeroSpacing
