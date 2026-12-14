import SpanSum
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle

variable {b n D R H s i : ℕ} (h : Cycle b n)
include h

theorem wait_root (hi : i ∈ events b n) : gapTime b n i ≤ B b := by
  by_contra! hh
  have ht := Nat.mul_le_mul hh (Nat.le_trans hh (h.gap_control hi).1)
  exact (h.wait_product hi).not_ge (by rw [sq];exact ht)

theorem span_wait (hs : spans b n (fun _ => D)) :
    ∑ i ∈ events b n, gapTime b n i ≤ (bases b n).card*(D+B b) := by
  let f := fun i => (g i).minFac
  have hh (i) (hi : i ∈ events b n) : f i ∈ bases b n := by
    have hp := Nat.minFac_prime (mem_events.mp hi).2.ne'
    exact mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
      ⟨hp,Nat.minFac_dvd _,(g_positive i).ne'⟩⟩
  rw [←sum_fiberwise_of_maps_to (s:=events b n) (t:=bases b n) (g:=f) hh (gapTime b n)]
  refine le_trans (b:=∑ _p ∈ bases b n, (D+B b)) ?_ (by rw [sum_const,smul_eq_mul])
  apply sum_le_sum
  intro p hp
  apply weighted_span hs (filter_subset _ _) (bases_prime hp).1.one_lt
  · intro i hi
    rw [←(mem_filter.mp hi).2]
    exact Nat.minFac_dvd _
  · intro i hi
    obtain ⟨he,hf⟩ := mem_filter.mp hi
    rw [←hf]
    exact ⟨h.wait_minFac he,h.wait_root he⟩

theorem time_by_span (hc : ¬(X n).Prime) (hs : spans b n (fun _ => D))
    (hb : (bases b n).card ≤ s) : T b n ≤ s*(D+B b)+B b := by
  have hu := (h.span_wait hs).trans (Nat.mul_le_mul_right _ hb)
  have hh := h.final_post hc
  have hv := h.previous_value h.lt le_rfl
  rw [h.stop] at hv
  have ht := waits_full h.lt
  unfold T
  omega

theorem digit_drop (hc : ¬(X n).Prime) (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s) :
    X b < 2^(5*(max (s+H^s).sqrt 2+1)+1) *
      (20+11*(s*(D+B b)+B b)+(H*R)^s*(D+D*R^s)) := by
  obtain ⟨hu,hv⟩ := digit_counts hs hd hh hr hb
  apply (h.precise_drop (digitExceptions b n D R s)).trans_le
  have hh := Nat.sqrt_le_sqrt hu
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 11 (h.time_by_span hc hs hb)) _) hv)

end Cycle
end ZeroSpacing
