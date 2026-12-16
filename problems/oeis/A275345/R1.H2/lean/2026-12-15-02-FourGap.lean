import FourVal
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {s t : Multiset ℕ} {u : ℝ} {k j : ℕ}

lemma Quartet.early (h : Quartet s) (hj : 1 ≤ j) (hj' : j ≤ 3) :
    (sigPolyVal s j : ℝ)^5 ≤ (19/20:ℝ)^s.card * (sigPolyVal s 4 : ℝ)^(j+1) := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    obtain ⟨⟨he,hf⟩,hh⟩ := h.cons
    have hl : ((e+j-1).choose e : ℝ)^5 ≤ 19/20 * ((e+4-1).choose e : ℝ)^(j+1) := by
      interval_cases e <;> interval_cases j <;> norm_num [Nat.choose]
    rw [value_cons,value_cons,Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow,
      Multiset.card_cons,pow_succ' (19/20:ℝ),mul_mul_mul_comm (19/20:ℝ)]
    exact mul_le_mul hl (ih hh) (by positivity) (by positivity)

lemma Quartet.late (h : Quartet s) (hj : 4 ≤ j) :
    (growth s j)^5 ≤ (19/20:ℝ)^s.card * sigPolyVal s 4 := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal,growth]
  | cons e s ih =>
    obtain ⟨⟨he,hf⟩,hh⟩ := h.cons
    have hl : (1+(e:ℝ)/j)^5 ≤ 19/20 * ((e+4-1).choose e : ℝ) := by
      have h4 : (4:ℝ) ≤ j := by exact_mod_cast hj
      calc
        _ ≤ (1+(e:ℝ)/4)^5 := by gcongr
        _ ≤ _ := by interval_cases e <;> norm_num [Nat.choose]
    have hp := growth_min s j
    have hn : 0 ≤ growth s j := le_trans (by positivity) hp
    rw [show growth (e ::ₘ s) j = (1+(e:ℝ)/j) * growth s j by simp [growth],
      value_cons,Nat.cast_mul,mul_pow,Multiset.card_cons,pow_succ' (19/20:ℝ),mul_mul_mul_comm (19/20:ℝ)]
    exact mul_le_mul hl (ih hh) (by positivity) (by positivity)

lemma four_power {n : ℕ} (hn : 100*(k+1) ≤ n) :
    (19/20:ℝ)^n * 5 ≤ ((1/2:ℝ)^k)^5 := by
  have hm : (19/20:ℝ)^100 ≤ (1/2:ℝ)^5 := by norm_num
  calc
    _ ≤ (19/20:ℝ)^(100*(k+1))*5 := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num)
    _ ≤ ((1/2:ℝ)^5)^(k+1)*5 := by rw [pow_mul]; gcongr
    _ ≤ _ := by
      rw [pow_succ,← pow_mul,mul_comm 5 k,pow_mul]
      linarith [show 0 ≤ ((1/2:ℝ)^k)^5 by positivity]

end
end Granvik
