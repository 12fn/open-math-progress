import Hbands
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma beyond_price {X R m T : ℕ} {A D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) (ht : 0 < T)
    (hT : (R:ℝ)*Real.log R ≤ T) (hdm : radLog R m ≤ D * R * Real.log R) :
    ∑ l ∈ m.primeFactors with l ≤ R^10, mainPrice X l ≤
      ∑ l ∈ Nat.primesLE T, mainPrice X l + 2*A*D := by
  let S := m.primeFactors.filter (· ≤ R^10)
  rw [← sum_filter_add_sum_filter_not S (fun l => l ≤ T)]
  refine add_le_add (part_sum (fun l hl => Nat.prime_of_mem_primeFactors
    (mem_filter.mp (mem_filter.mp hl).1).1) (fun l hl => (mem_filter.mp hl).2)
    (fun l => mul_nonneg (log_nat_nonneg _) (mass_nonneg _))) ?_
  let U := S.filter fun l => ¬l ≤ T
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < T by positivity)
  rw [mul_sum]
  refine (sum_le_sum (g:=fun l : ℕ => 2*A*Real.log l) ?_).trans ?_
  · intro l hl
    obtain ⟨hl,hlt⟩ := mem_filter.mp hl
    have hp := Nat.prime_of_mem_primeFactors (mem_filter.mp hl).1
    have hh : mass (apPrimes X l) ≤ A / l.totient := h _ hp.pos (Nat.coprime_one_right _)
    rw [Nat.totient_prime hp] at hh
    have h1 : 0 < l-1 := by omega
    have hlT : (T:ℝ) ≤ ((l-1:ℕ):ℝ) := by exact_mod_cast (show T ≤ l-1 by omega)
    have h2 := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) T)).trans
      ((mul_le_mul_of_nonneg_right hlT (by positivity)).trans_eq (mul_div_cancel₀ _
        (by positivity : ((l-1:ℕ):ℝ) ≠ 0)))
    unfold mainPrice
    linarith only [mul_le_mul_of_nonneg_right (h2.trans (by linarith : A ≤ 2*A))
      (log_nat_nonneg l)]
  · rw [← mul_sum]
    have hm : ∑ l ∈ U, Real.log l ≤ radLog R m :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => log_nat_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left (hm.trans hdm) (by positivity : 0 ≤ 2*A),
      mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 2*A*D)]

lemma main_split {X R m : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) (hr : 1 < R)
    (hm : 0 < m) (hs : Supported R m) :
    meanGcd X m ≤ (∑ l ∈ m.primeFactors with l ≤ R^10, mainPrice X l) +
      2*A*mass (Nat.primesLE (R^10)) + 20*A*242 := by
  refine (meanGcd_le ha h hm).trans ?_
  rw [← sum_filter_add_sum_filter_not _ (fun l => l ≤ R^10)]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum fun l hl => price_power ha
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hl).1) X).trans ?_
    rw [sum_add_distrib,← mul_sum]
    apply add_le_add_right
    refine mul_le_mul_of_nonneg_left (part_sum ?_ ?_ ?_) (by positivity)
    · exact fun _ hl => Nat.prime_of_mem_primeFactors (mem_filter.mp hl).1
    · exact fun _ hl => (mem_filter.mp hl).2
    · intro; positivity
  · refine (sum_le_sum fun l hl => price_far ha
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hl).1) h).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (outer_sum hr le_rfl hs.1 hs.2) (by positivity)
#print axioms main_split

end OMA.A277312
