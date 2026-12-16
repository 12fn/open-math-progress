import Expense
namespace A270706.Interval
open Finset Real Filter
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid

lemma seven : (small 49).card = 7 := by decide +kernel

lemma smaller {m : ℕ} (hm : 0 < m) (hu : m ≤ 5001*100000^4) (h5 : ¬5 ∣ m) :
    (distinct m).card ≤ 17 := by
  let s := (distinct m).filter fun p => p ≤ 49
  let u := (distinct m).filter fun p => ¬p ≤ 49
  have hs (p : ℕ) (hp : p ∈ s) : p ∈ small 49 ∧ 7 ≤ p := by
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    obtain ⟨hp1,hpi⟩ := mem_filter.mp h
    have hn : p ≠ 5 := by rintro rfl; exact h5 (Nat.mem_primeFactors.mp hp1).2.1
    have h7 : 7 ≤ p := by have := hpi.2;omega
    exact ⟨small_spec.mpr ⟨hp,hpi,by omega⟩,h7⟩
  have hl : s.card ≤ 7 := (card_le_card (fun p hp => (hs p hp).1)).trans_eq seven
  have hcard : s.card + u.card = (distinct m).card := card_filter_add_card_filter_not _
  by_contra! h
  have h1 : 7^s.card * 50^u.card ≤ m := by
    rw [←prod_const,←prod_const]
    apply le_trans _ (Nat.le_of_dvd hm (dvd_trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (show distinct m ⊆ m.primeFactors from filter_subset ..))
      (Nat.prod_primeFactors_dvd m)))
    rw [←prod_filter_mul_prod_filter_not (distinct m) (fun p => p ≤ 49) (fun p => p)]
    exact Nat.mul_le_mul (prod_le_prod' fun p hp => (hs p hp).2)
      (prod_le_prod' fun p hp => Nat.lt_of_not_ge (mem_filter.mp hp).2)
  have h2 : 7^7*50^11 ≤ 7^s.card*50^u.card := by
    rw [show 7^7 = 7^s.card*7^(7-s.card) by rw [←pow_add,Nat.add_sub_of_le hl],mul_assoc]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 7 ≤ 50) _)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (by decide : ¬7^7*50^11 ≤ 5001*100000^4) (h2.trans (h1.trans hu))

lemma bound_weight {m n H i : ℕ} (ht : 100000 ≤ H) (hm : 0 < m)
    (hu : log m ≤ 6*L H) (he : shift n (i+1) = m)
    (hf : ∀ p ∈ distinct m, 5 < p ∧ bound H < p) :
    ((distinct m).card:ℝ) ≤ 6 + mark n H i := by
  have hL := L_min ht
  have hl : 0 < L H := by linarith
  let f := fun p : ℕ => if (p:ℤ) ∣ shift n (i+1) then price (L H) p else 0
  have h1 : ((distinct m).card:ℝ) ≤
      ∑ p ∈ distinct m, (log p / L H + if p ∈ mid H then f p else 0) := by
    rw [←mul_one ((distinct m).card:ℝ),←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨h5,hb⟩ := hf p hp
    obtain ⟨h1,hpi⟩ := mem_filter.mp hp
    have hdiv : (p:ℤ) ∣ shift n (i+1) := by
      rw [he]; exact_mod_cast (Nat.mem_primeFactors.mp h1).2.1
    by_cases hc : (p:ℝ) ≤ exp (L H)
    · rw [if_pos (mid_spec.mpr ⟨hpi,hb,h5,hc⟩),show f p = price (L H) p by exact if_pos hdiv,
        price]
      linarith
    have hh : L H < log p := (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_of_not_ge hc)
    rw [if_neg (fun h => hc (mid_spec.mp h).2.2.2),add_zero,le_div_iff₀ hl]
    linarith
  rw [sum_add_distrib,←sum_div,←sum_filter] at h1
  apply h1.trans
  apply add_le_add
  · rw [div_le_iff₀ hl]
    apply le_trans _ hu
    rw [←Real.log_prod (fun p hp => by
      have h := Nat.pos_of_mem_primeFactors (mem_filter.mp hp).1
      positivity)]
    rw [←Nat.cast_prod]
    have hsub : distinct m ⊆ m.primeFactors := filter_subset ..
    have hpos : 0 < ∏ p ∈ distinct m, p := prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
    exact Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_of_dvd hm (dvd_trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd m))))
  · exact sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
      (fun p hp _ => ite_nonneg (mid_pos hp) le_rfl)

end
end A270706.Interval
