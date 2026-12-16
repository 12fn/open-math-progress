import FourGap
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {s t : Multiset ℕ} {u : ℝ} {k j : ℕ}

lemma MatchAt.rate_sum (h : MatchAt s t u) : HasSum (rayRate s u) (1-u)⁻¹ := by
  have hh := (summable_sigPolyVal_norm s h.hu.le h.hv).hasSum
  rw [tsum_sigPolyVal_of_HR_eq_one h.hs h.sn h.hu h.hv h.es] at hh
  have ht := (hasSum_nat_add_iff' 1).mpr hh
  rw [Finset.sum_range_one,sigPolyVal_zero_of_ne_zero h.hs h.sn,Nat.cast_zero,
    zero_mul,sub_zero] at ht
  have he := ht.mul_right u
  rw [mul_inv,mul_right_comm,inv_mul_cancel₀ h.hu.ne',one_mul] at he
  apply he.congr_fun
  intro j
  rw [rayRate,pow_succ u (j+1),mul_assoc]

lemma MatchAt.rate_upper (h : MatchAt s t u) (i : ℕ) :
    rayRate s u i ≤ (1-u)⁻¹ ∧ (1-u)⁻¹ ≤ 5 := by
  have he := h.rate_sum.summable.le_tsum i (fun j _ => (rayRate_pos _ h.hu j).le)
  rw [h.rate_sum.tsum_eq] at he
  have h4 : u ≤ 4/5 := by
    by_contra! hlt
    have hl := HR_strictMono h.hs h.sn (by norm_num : (0:ℝ) ≤ 4/5) hlt h.hv
    exact (HR_four_fifths_gt_one h.hs h.sn).not_ge (hl.le.trans h.es.le)
  exact ⟨he,by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith⟩

lemma MatchAt.rate_bound (h : MatchAt s t u) (i : ℕ) :
    rayRate s u i ≤ 5 := (h.rate_upper i).1.trans (h.rate_upper i).2

lemma MatchAt.four_early (h : MatchAt s t u) (hs : Quartet s)
    (hn : 100*(k+1) ≤ s.card) (hj : j ≤ 2) :
    rayRate s u j ≤ 5*(1/2:ℝ)^k := by
  have hu := h.hu
  have hl := hs.early (j := j+1) (by omega) (by omega)
  have hp := rayRate_pos s h.hu 3
  have ht : rayRate s u 3 ^ (j+2) ≤ (5:ℝ)^5 :=
    (pow_le_pow_left₀ hp.le (h.rate_bound 3) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hh : (19/20:ℝ)^s.card ≤ ((1/2:ℝ)^k)^5 := by
    linarith [four_power hn, show 0 ≤ (19/20:ℝ)^s.card by positivity]
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ (19/20:ℝ)^s.card * rayRate s u 3 ^ (j+2) := by
      unfold rayRate
      rw [mul_pow,mul_pow,← mul_assoc,← pow_mul,← pow_mul,mul_comm (j+2) 5]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by
      rw [mul_pow, mul_comm ((5:ℝ)^5)]
      exact mul_le_mul hh ht (by positivity) (by positivity)

lemma MatchAt.four_late (h : MatchAt s t u) (hs : Quartet s)
    (hn : 100*(k+1) ≤ s.card) (hj : 3 ≤ j) :
    rayRate s u (j+1) ≤ rayRate s u j * (1/2:ℝ)^k := by
  have hu := h.hu
  have hg : growth s (j+1) * u ≤ (1/2:ℝ)^k := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    rw [mul_pow]
    calc
      _ ≤ (19/20:ℝ)^s.card * rayRate s u 3 := by
        rw [rayRate,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hs.late (by omega)) (by positivity)
      _ ≤ (19/20:ℝ)^s.card * 5 := mul_le_mul_of_nonneg_left (h.rate_bound _) (by positivity)
      _ ≤ _ := four_power hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (rayRate_pos s hu j).le)
  unfold rayRate
  rw [growth_step s (j+1) (by omega),show j+1+2=j+2+1 by omega,pow_succ u (j+2)]
  exact le_of_eq (by ring)

end
end Granvik
