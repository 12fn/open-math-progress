import JointFive
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem first_above (he : (aboveSize b n w).Nonempty) :
    ∃ j ∈ aboveSize b n w, ignored (aboveSize b n w) j = 0 ∧
      g j ≤ 10+11*B b+12*kept (aboveSize b n w) b j := by
  let E := aboveSize b n w
  let j := E.min' he
  have hj : j ∈ E := min'_mem E he
  obtain ⟨⟨hb,hn⟩,hg⟩ := mem_events.mp (mem_filter.mp hj).1
  have ho : ignored E j = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun i hi =>
      (mem_filter.mp hi).2.not_ge (min'_le E i (mem_filter.mp hi).1)
  have hp : 1 < C j := by unfold C X;omega
  have hq := (Nat.minFac_prime hp.ne').one_lt
  have hsq : (C j).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self hp.le (h.jump_comp hb hn hg))).trans
      (Nat.sqrt_le_sqrt (h.candidate_cap hb hn.le))
  have hu := h.kept_bound E hb hn.le _ hq (Nat.minFac_dvd _)
  rw [ho,pow_zero,one_mul] at hu
  have := (h.hstep hb hn).2
  refine ⟨j,hj,ho,?_⟩
  change g j ≤ 10+11*B b+12*kept E b j
  omega

theorem small_before (hc : ¬(X n).Prime) (hw : w < X b) :
    w < 10+22*B b+12*kept (aboveSize b n w) b n := by
  rcases (aboveSize b n w).eq_empty_or_nonempty with he|he
  · have hh := h.kept_necessary hc (aboveSize b n w)
    rw [card_eq_zero.mpr he,pow_zero,one_mul] at hh
    exact hw.trans_le hh
  obtain ⟨j,hj,_,hh⟩ := h.first_above he
  obtain ⟨hi,hg⟩ := mem_filter.mp hj
  have := mono_kept (aboveSize b n w) b (mem_events.mp hi).1.2.le
  omega

end Cycle
end ZeroSpacing

