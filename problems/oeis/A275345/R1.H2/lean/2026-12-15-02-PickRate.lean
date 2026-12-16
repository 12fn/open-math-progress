import Rates
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {n : ℕ}

lemma ladder_congr (hd : s.sum = t.sum)
    (he : ∀ i ≤ s.sum, counts s i = counts t i) (j : ℕ) :
    counts s j = counts t j := by
  rw [newton_counts s,newton_counts t,← hd]
  apply Finset.sum_congr rfl
  intro k hk
  apply congrArg ((j.choose k : ℤ) * ·)
  rw [ladder,ladder,fwdDiff_iter_eq_sum_shift,fwdDiff_iter_eq_sum_shift]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hk hi
  simp only [smul_eq_mul,mul_one,zero_add,he i (by omega)]

lemma first_mismatch (hs : ∀ e ∈ s, 1 ≤ e) (ht : ∀ e ∈ t, 1 ≤ e)
    (hd : s.sum = t.sum) (hne : s ≠ t) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ s.sum+1 ∧ sigPolyVal s j ≠ sigPolyVal t j := by
  by_contra! h
  apply hne
  apply signature_eq_of_sigPolyVal_eq hs ht
  rintro (_|j) hj
  · omega
  have hh := ladder_congr hd (fun i hi => by
    by_cases hi' : i = 0
    · simp [counts,hi',sigPolyVal_one]
    · simp [counts,h (i+1) (by omega) (by omega)]) j
  simpa [counts] using hh

lemma pick_rate (hs : ∀ e ∈ s, 1 ≤ e) (ht : ∀ e ∈ t, 1 ≤ e)
    (hd : s.sum = t.sum) (hne : s ≠ t) :
    ∃ m, 2 ≤ m ∧ m ≤ s.sum+6 ∧ sigPolyVal s m ≠ sigPolyVal t m ∧
      ∀ j, 2 ≤ j → j ≠ m → sigPolyVal s j ≠ sigPolyVal t j → rate j ≤ 19/20 * rate m := by
  let I := (Finset.Icc 2 (s.sum+6)).filter fun j => sigPolyVal s j ≠ sigPolyVal t j
  obtain ⟨k,hk,hk',he⟩ := first_mismatch hs ht hd hne
  have hkI : k ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk,by omega⟩,he⟩
  obtain ⟨m,hm,hmax⟩ := I.exists_max_image rate ⟨k,hkI⟩
  obtain ⟨hm,hne'⟩ := Finset.mem_filter.mp hm
  obtain ⟨hm,hm'⟩ := Finset.mem_Icc.mp hm
  refine ⟨m,hm,hm',hne',?_⟩
  intro j hj hne hdif
  apply rate_gap hj hm hne
  by_cases hj' : j ≤ s.sum+6
  · exact hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj,hj'⟩,hdif⟩)
  apply le_trans _ (hmax k hkI)
  by_cases hk4 : 4 ≤ k
  · exact rate_dec hk4 (by omega)
  exact (rate_dec (i := 6) (by omega) (by omega : 6 ≤ j)).trans
    (by interval_cases k <;> norm_num [rate])

end
end Granvik
