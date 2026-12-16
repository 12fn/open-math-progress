import D127
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

noncomputable def active (n j D : ℕ) : Finset ℕ :=
  (range j).filter fun i => (D:ℝ) < changeAt n i

theorem active_iff {j : ℕ} : i ∈ active n j D ↔ i < j ∧ 2*F n i+2*D*2^i < F n (i+1) := by
  rw [active,mem_filter,mem_range,changeAt,lt_div_iff₀ (by positivity),excess]
  push_cast
  rw [pow_succ (2:ℝ)]
  have ht : (2:ℝ)*F n i+2*D*2^i < F n (i+1) ↔ 2*F n i+2*D*2^i < F n (i+1) := by
    norm_cast
  rw [← ht]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h,by linarith⟩
  · rintro ⟨h,h'⟩
    exact ⟨h,by linarith⟩

noncomputable def required (n j D : ℕ) : ℝ := (F n j:ℝ)/2^j - 2 - (j:ℝ)*D

theorem collect (ha : a n ≤ 1) (j D : ℕ) :
    required n j D ≤ ∑ i ∈ active n j D, changeAt n i := by
  have hh : active n j D ⊆ range j := filter_subset .. 
  have ht : ∑ i ∈ range j \ active n j D, changeAt n i ≤ (j:ℝ)*D := by
    have h₁ : (range j \ active n j D).card ≤ j :=
      (card_le_card sdiff_subset).trans_eq (card_range _)
    have h₂ (i) (hi : i ∈ range j \ active n j D) : changeAt n i ≤ ↑D := by
      obtain ⟨h,h'⟩ := mem_sdiff.mp hi
      exact le_of_not_gt (fun he => h' (mem_filter.mpr ⟨h,he⟩))
    apply (sum_le_sum h₂).trans
    rw [sum_const,nsmul_eq_mul]
    gcongr
  have ho : ((ordered n).card:ℝ) ≤ 2 := by exact_mod_cast ordered_small ha
  unfold required
  linarith only [sum_sdiff hh (f:=changeAt n),total_change n j,ht,ho]

end A239428.Point
