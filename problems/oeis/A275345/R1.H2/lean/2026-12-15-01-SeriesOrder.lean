import Separation
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma pair_formula {s : Multiset ℕ} (hp : ∀ e ∈ s, 1 ≤ e) (hb : ∀ e ∈ s, e ≤ 2)
    {j : ℕ} (hj : 1 ≤ j) :
    (sigPolyVal s j : ℝ) = (j : ℝ)^s.sum * (((j : ℝ)+1)/(2*j))^(s.count 2) := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons a s ih =>
    have ha := hp a (Multiset.mem_cons_self _ _)
    have hu := hb a (Multiset.mem_cons_self _ _)
    have ht := ih (fun e he => hp e (Multiset.mem_cons_of_mem he))
      (fun e he => hb e (Multiset.mem_cons_of_mem he))
    have hc : sigPolyVal (a ::ₘ s) j = (a+j-1).choose a * sigPolyVal s j := by
      simp [sigPolyVal]
    rw [hc, Nat.cast_mul, ht, Multiset.sum_cons, pow_add, Multiset.count_cons]
    rcases show a = 1 ∨ a = 2 by omega with rfl | rfl
    · simp [show 1+j-1 = j by omega, mul_assoc]
    · rw [show 2+j-1 = j+1 by omega]
      have he : (((j+1).choose 2 : ℕ) : ℝ) * 2 = (j+1 : ℝ)*j := by
        have h := (Nat.add_one_mul_choose_eq j 1).symm
        rw [Nat.choose_one_right] at h
        exact_mod_cast h
      have hj' : (j : ℝ) ≠ 0 := by positivity
      simp only [if_true, pow_succ]
      field_simp
      linear_combination he

structure MatchAt (s t : Multiset ℕ) (u : ℝ) : Prop where
  hs : ∀ e ∈ s, 1 ≤ e
  ht : ∀ e ∈ t, 1 ≤ e
  sn : s ≠ 0
  tn : t ≠ 0
  hd : s.sum = t.sum
  ne : s ≠ t
  hu : 0 < u
  hv : u < 1
  es : HR s u = 1
  et : HR t u = 1

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.flip (h : MatchAt s t u) : MatchAt t s u :=
  ⟨h.ht, h.hs, h.tn, h.sn, h.hd.symm, h.ne.symm, h.hu, h.hv, h.et, h.es⟩

lemma MatchAt.above (h : MatchAt s t u) :
    ∃ j : ℕ, 1 ≤ j ∧ sigPolyVal t j < sigPolyVal s j := by
  by_contra! hle
  have ho (i : ℕ) : sigPolyVal s i ≤ sigPolyVal t i := by
    cases i with
    | zero => simp [sigPolyVal_zero_of_ne_zero h.hs h.sn, sigPolyVal_zero_of_ne_zero h.ht h.tn]
    | succ i => exact hle _ (by omega)
  apply h.ne
  apply signature_eq_of_sigPolyVal_eq h.hs h.ht
  intro j _
  refine (ho j).eq_of_not_lt (fun hj => ?_)
  have hs := summable_sigPolyVal_norm s h.hu.le h.hv
  have ht := summable_sigPolyVal_norm t h.hu.le h.hv
  have he := Summable.tsum_lt_tsum (i := j)
    (fun i => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ho i)) (pow_nonneg h.hu.le i))
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj) (pow_pos h.hu j)) hs ht
  rw [tsum_sigPolyVal_of_HR_eq_one h.hs h.sn h.hu h.hv h.es,
    tsum_sigPolyVal_of_HR_eq_one h.ht h.tn h.hu h.hv h.et] at he
  exact lt_irrefl _ he

lemma MatchAt.fewer (h : MatchAt s t u) (hs : ∀ e ∈ s, e ≤ 2) (ht : ∀ e ∈ t, e ≤ 2) :
    s.count 2 < t.count 2 := by
  obtain ⟨j,hj,hlt⟩ := h.above
  have hx : (sigPolyVal t j : ℝ) < sigPolyVal s j := by exact_mod_cast hlt
  rw [pair_formula h.hs hs hj, pair_formula h.ht ht hj, h.hd] at hx
  by_contra! hc
  apply hx.not_ge
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by positivity) _ hc
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith

lemma MatchAt.integral (h : MatchAt s t u) : IsIntegral ℤ u := by
  by_cases hs : ∀ e ∈ s, e ≤ 2
  · by_cases ht : ∀ e ∈ t, e ≤ 2
    · exact ((h.fewer hs ht).not_ge (h.flip.fewer ht hs).le).elim
    push Not at ht
    obtain ⟨e,he,hl⟩ := ht
    exact integral_reciprocal he hl (radix_eval h.ht h.tn h.hu h.hv h.et)
  push Not at hs
  obtain ⟨e,he,hl⟩ := hs
  exact integral_reciprocal he hl (radix_eval h.hs h.sn h.hu h.hv h.es)

end
end Granvik
