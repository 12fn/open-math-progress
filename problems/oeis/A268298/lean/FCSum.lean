import FCDyadic
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_multiple (T d : ℕ) (hd : 0<d) :
    (↑(#{n ∈ Icc 1 T | d ∣ n}):ℝ) ≤ (T:ℝ)/d := by
  have hs : {n ∈ Icc 1 T | d ∣ n} ⊆ (Icc 1 (T/d)).image (fun i => i*d) := by
    intro n hn
    obtain ⟨h,⟨i,rfl⟩⟩ := mem_filter.mp hn
    rw [mem_Icc] at h
    exact mem_image.mpr ⟨i,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h.1,
      (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];exact h.2)⟩,mul_comm _ _⟩
  have hc := (card_le_card hs).trans card_image_le
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hc

lemma fc_div_sum (T : ℕ) :
    ∑ n ∈ Icc 1 T, (n.divisors.card:ℝ) ≤ T*(1+Real.log T) := by
  have hu (n : ℕ) (hn : n ∈ Icc 1 T) :
      (n.divisors.card:ℝ) = ∑ d ∈ Icc 1 T, if d ∣ n then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext d
    rw [mem_filter,Nat.mem_divisors,mem_Icc]
    obtain ⟨hn0,hnt⟩ := mem_Icc.mp hn
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn0,(Nat.le_of_dvd hn0 h.1).trans hnt⟩,h.1⟩,
      fun h => ⟨h.2,by omega⟩⟩
  rw [sum_congr rfl hu,sum_comm]
  apply le_trans (b:=∑ d ∈ Icc 1 T, (T:ℝ)/d)
  · apply sum_le_sum
    intro d hd
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact fc_multiple _ _ (mem_Icc.mp hd).1
  simp_rw [div_eq_mul_inv]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log T
