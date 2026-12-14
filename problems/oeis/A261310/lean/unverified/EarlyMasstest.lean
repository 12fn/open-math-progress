import BalanceLimits
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def eventMass (b t : ℕ) := kept ∅ b t

theorem eventMass_sum (b t : ℕ) : eventMass b t = ∑ i ∈ events b t, g i := by
  rw [eventMass,kept_complement,sdiff_empty]

theorem eventMass_mono (b : ℕ) : Monotone (eventMass b) := mono_kept ∅ b

theorem eventMass_next (ht : b < t) :
    eventMass b (t+1) = eventMass b t + if 1 < g t then g t else 0 := by
  simp only [eventMass,next_kept _ ht,notMem_empty,not_false_eq_true,and_true]

theorem eventMass_nil (b : ℕ) : eventMass b (b+1) = 0 := by
  simp [eventMass,kept]

structure EarlyCut (b n j : ℕ) : Prop where
  at_event : j ∈ events b n
  before : 16*eventMass b j < X b
  after : X b ≤ 16*(eventMass b j+g j)

namespace Cycle
variable (h : Cycle b n)
include h

theorem mass_identity (ht : b < t) (hn : t ≤ n) :
    a t + eventMass b t ≤ X b ∧ X b ≤ a t+eventMass b t+(t-(b+1)) := by
  induction t,ht using Nat.le_induction with
  | base =>
    rw [eventMass_nil,reset h.pos h.start]
    omega
  | succ t ht ih =>
    specialize ih (by omega)
    have := h.advance ht hn
    rw [eventMass_next ht]
    split <;> omega

theorem mass_half (hc : ¬(X n).Prime) : 499*X b < 1000*eventMass b n := by
  have ht := h.time501 hc
  have hm := (h.mass_identity h.lt le_rfl).2
  rw [h.stop] at hm
  unfold T at ht
  omega

theorem early_exists (hc : ¬(X n).Prime) : ∃ j, EarlyCut b n j := by
  have hm := h.mass_half hc
  have hh (t : ℕ) (ht : b < t) (hn : t ≤ n) (hx : X b ≤ 16*eventMass b t) :
      ∃ j, EarlyCut b n j := by
    induction t,ht using Nat.le_induction with
    | base =>
      rw [eventMass_nil] at hx
      unfold X at hx
      omega
    | succ t ht ih =>
      by_cases hb : X b ≤ 16*eventMass b t
      · exact ih (by omega) hb
      rw [eventMass_next ht] at hx
      split at hx
      · rename_i hg
        exact ⟨t,mem_events.mpr ⟨⟨ht,hn⟩,hg⟩,not_le.mp hb,hx⟩
      · omega
  exact hh n h.lt le_rfl (by omega)

theorem event_time (hi : i ∈ events b n) : i-b ≤ eventMass b i+B b := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
  have hp : 1 < C i := by unfold C X;omega
  have hq := (Nat.minFac_prime hp.ne').one_lt
  have hsq : (C i).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self hp.le (h.jump_comp hl hr hg))).trans
      (Nat.sqrt_le_sqrt (h.candidate_cap hl hr.le))
  have ht := h.duration_at ∅ hl hr.le hq (Nat.minFac_dvd _)
  simp only [ignored,filter_empty,card_empty,zero_mul] at ht
  unfold eventMass
  omega

end Cycle
end ZeroSpacing

