import ADfiber
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma share_tiny {r R : ℕ} (hr : r.Prime) (hR : 1 ≤ R) (h : R^8 < r) :
    logShare r ≤ 4/(R:ℝ)^4 := by
  have hh := hr.two_le
  have hr1 : 0 < r-1 := by omega
  have h1 : 0 < (r:ℝ) := by positivity
  have h2 : (R:ℝ)^4 ≤ Real.sqrt r :=
    (Real.le_sqrt (by positivity) h1.le).mpr (by
      rw [←pow_mul]; exact_mod_cast h.le)
  have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h1)
  rw [Real.log_sqrt h1.le] at h3
  have h4 : (r:ℝ) ≤ 2*↑(r-1:ℕ) := by exact_mod_cast (show r ≤ 2*(r-1) by omega)
  rw [logShare,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h4,mul_le_mul_of_nonneg_left h2 (log_nat_nonneg r),
    mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (r:ℝ)),
    Real.sq_sqrt h1.le, Real.sqrt_nonneg (r:ℝ)]

noncomputable def tailCost (X R k : ℕ) :=
  ∑ r ∈ abovePrimes X (R^8), if r ∈ (joint k).primeFactors then logShare r else 0

lemma localCost_split {R X k : ℕ} (hr : 2 ≤ R) (hk : 0 < k) (hkX : k ≤ X) :
    localCost k ≤ (16*Real.log R + 10) + tailCost X R k := by
  have hs : (joint k).primeFactors ⊆ Nat.primesLE X := by
    rw [joint_factors hk]
    intro r h
    have hh {n : ℕ} (hn : 0 < n) (hu : n ≤ X) (hr : r ∈ n.primeFactors) :
        r ∈ Nat.primesLE X := Nat.mem_primesLE.mpr ⟨
      (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)).trans hu,Nat.prime_of_mem_primeFactors hr⟩
    exact (mem_union.mp h).elim (hh hk hkX) (hh (lam_pos hk) ((lam_le_self hk).trans hkX))
  rw [localCost,←sum_filter_add_sum_filter_not _ (· ≤ R^8),tailCost,←sum_filter]
  apply add_le_add
  · have he : 2 ≤ R^8 := hr.trans (Nat.le_self_pow (by decide) _)
    have h1 := logShare_upper he
    have h2 := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos
      (log_nat_nonneg (R^8)))
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h1 h2
    refine le_trans (b:=∑ r ∈ Nat.primesLE (R^8), logShare r) ?_ (by linarith only [h1,h2])
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => logShare_nn _)
    exact fun r h => Nat.mem_primesLE.mpr ⟨(mem_filter.mp h).2,
      Nat.prime_of_mem_primeFactors (mem_filter.mp h).1⟩
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => logShare_nn _)
  intro r h
  obtain ⟨hm,hl⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hm,lt_of_not_ge hl⟩,hm⟩
#print axioms localCost_split

end OMA.A277312
