import Irank
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def trusted (t : ℝ) (q : ℕ) :=
  if (1-2*t)*Real.log (Real.log q) ≤ ((q-1).primeFactors.card:ℝ) then primeRank q else 0

lemma trusted_bounds (t : ℝ) (q : ℕ) : 0 ≤ trusted t q ∧ trusted t q ≤ primeRank q := by
  unfold trusted
  split <;> simp [rank_nonneg]

lemma trusted_shift {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) {q : ℕ} (hp : q.Prime) :
    (1-2*t) * trusted t q ≤ ((q-1).primeFactors.card:ℝ) + 10 := by
  unfold trusted
  split
  · rename_i hh
    linarith only [mul_le_mul_of_nonneg_left (rank_upper hp)
      (by linarith : 0 ≤ 1-2*t),hh,ht]
  · rw [mul_zero]; positivity

lemma trusted_total {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, primeRank X^2/2 - C*primeRank X ≤
      ∑ q ∈ Nat.primesLE X, trusted t q / q := by
  classical
  let P := fun _ q : ℕ => (1-2*t)*Real.log (Real.log q) ≤ ((q-1).primeFactors.card:ℝ)
  have hs : Summable (badWeight P) := (shift_lower ht ht').summable
  have hn (q : ℕ) : 0 ≤ badWeight P q := by unfold badWeight; split <;> positivity
  refine ⟨∑' q, badWeight P q,tsum_nonneg hn,?_⟩
  intro X
  have hsum := hs.sum_le_tsum (Nat.primesLE X) fun q _ => hn q
  have he (q : ℕ) (hq : q ∈ Nat.primesLE X) :
      primeRank q / q ≤ trusted t q / q + badWeight P q * primeRank X := by
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hq
    unfold trusted badWeight P
    split
    · rename_i h
      simp [h]
    · rename_i h
      simp only [h,hpr,not_false_eq_true,and_self,if_true,zero_div,zero_add,one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (rank_mono hle) (by positivity)
  have hh := sum_le_sum he
  rw [sum_add_distrib,← sum_mul] at hh
  linarith only [hh,rank_triangle X,mul_le_mul_of_nonneg_right hsum (rank_nonneg X)]
#print axioms trusted_total

end OMA.A277312
