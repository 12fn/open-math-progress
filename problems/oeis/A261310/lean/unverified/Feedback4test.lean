import Counts4
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def giant (b n : ℕ) := (events b n).filter (fun i => 25 * B b < g i)

theorem giant_subset (b n : ℕ) : giant b n ⊆ events b n := filter_subset _ _
theorem giant_count (b n : ℕ) (hl : b < n) : (giant b n).card ≤ K b n :=
  (card_le_card (giant_subset b n)).trans_eq (card_events hl)

theorem event_interval (b n : ℕ) : events b n ⊆ Ico (b+1) n :=
  fun _ hi => mem_Ico.mpr (mem_events.mp hi).1

theorem waits_full {b n : ℕ} (hl : b < n) :
    (∑ i ∈ events b n, gapTime b n i) + gapTime b n n + b = n := by
  have ht := gap_telescopes (n:=n) hl
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (event_interval _ _)] at ht
  have := previousAt_bound (events b n) hl
  rw [gapTime.eq_def b n n];omega

theorem kept_complement (b n : ℕ) (E : Finset ℕ) :
    kept E b n = ∑ i ∈ events b n \ E, g i := by
  unfold kept
  rw [←sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_Ico,mem_sdiff,mem_events,← Nat.succ_le_iff]
  tauto

theorem giant_kept {b n : ℕ} (hl : b < n) :
    kept (giant b n) b n + (giant b n).card*(25*B b) ≤ K b n*(25*B b) := by
  rw [kept_complement]
  have ht : (∑ i ∈ events b n \ giant b n, g i) ≤
      ∑ _i ∈ events b n \ giant b n, 25*B b := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hh,hf⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun hv => hf (mem_filter.mpr ⟨hh,hv⟩)
  apply (Nat.add_le_add_right ht _).trans
  rw [sum_const,smul_eq_mul,←add_mul,card_sdiff_add_card_eq_card (giant_subset _ _),card_events hl]


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem many_units_scale (hc : ¬(X n).Prime) : 100 ≤ B b := by
  have := h.starts_after hc
  apply Nat.le_sqrt.mpr
  unfold X
  unfold N₂ at this
  omega

theorem wait_product {i : ℕ} (hi : i ∈ events b n) : gapTime b n i * g i < (B b+1)^2 := by
  obtain ⟨⟨hb,hn⟩,_⟩ := mem_events.mp hi
  exact (h.gap_control hi).2.trans_lt ((h.candidate_cap hb hn.le).trans_lt
      (by rw [sq];exact Nat.lt_succ_sqrt _))

theorem wait_scaled (hc : ¬(X n).Prime) {i : ℕ} (hi : i ∈ events b n) :
    24 * gapTime b n i + (if 25 * B b < g i then 23 * B b else 0) ≤ 24 * B b := by
  have hv := h.wait_product hi
  have ht := h.many_units_scale hc
  split
  · rename_i he
    have hx := (Nat.mul_le_mul_left (gapTime b n i) he.le).trans_lt hv
    have hy : 24 * gapTime b n i ≤ B b := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 25 * B b)
      nlinarith only [hx,ht,Nat.mul_le_mul_left (B b) ht]
    omega
  · have hh : gapTime b n i ^ 2 < (B b+1)^2 := by
      rw [sq];exact (Nat.mul_le_mul_left _ (h.gap_control hi).1).trans_lt hv
    have : gapTime b n i < B b+1 := lt_of_not_ge fun he => hh.not_ge (Nat.pow_le_pow_left he _)
    omega

theorem time_feedback (hc : ¬(X n).Prime) :
    24*T b n + 23*(giant b n).card*B b ≤ (24+24*K b n)*B b := by
  have hh := sum_le_sum (s:=events b n) (fun i hi => h.wait_scaled hc hi)
  rw [sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul,sum_const,smul_eq_mul,
    card_events h.lt] at hh
  have hv := h.final_post hc
  have ha := h.previous_value h.lt le_rfl
  rw [h.stop] at ha
  have ht := waits_full h.lt
  have hx : T b n ≤ (∑ i ∈ events b n, gapTime b n i) + B b := by unfold T;omega
  unfold giant
  linarith only [hh,hx]


theorem expense_feedback (hc : ¬(X n).Prime) :
    24*expense (giant b n) b n + 853*(giant b n).card*B b ≤ (288+864*K b n)*B b := by
  have ht := h.time_feedback hc
  have hv := giant_kept h.lt
  have hh := h.many_units_scale hc
  unfold T at ht
  unfold expense
  linarith only [ht,hv,hh]

theorem feedback {k j c N : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k)
    (hj : j ≤ (giant b n).card) (hs : 288+864*k ≤ 24*c + 853*j)
    (hN : 1200 ≤ N) (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) :
    N^2 < 4350*(giant b n).card := by
  apply h.profile_number hc _ hN hv
  have ht := h.expense_feedback hc
  have hh : 288+864*K b n ≤ 24*c+853*(giant b n).card := by omega
  linarith only [ht,Nat.mul_le_mul_right (B b) hh]

end Cycle
end ZeroSpacing

