import R6y
open OMA.S_oeis_a262954
namespace A262954
namespace Eight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable (c : Bool)

variable {Z N : ℕ}
def primeLog (p : ℕ) := if p.Prime then symb c p * Real.log p / p else 0
def limit : ℝ := 108+surplus

theorem limit_pos : 0 < limit := by unfold limit; linarith [surplus_nn]

theorem prime_bounded (hn : 0 < N) :
    |∑ p ∈ Icc 1 N, primeLog c p| ≤ limit := by
  have he : |(∑ p ∈ Icc 1 N, primeLog c p) - twisted c N| ≤ surplus := by
    rw [twisted,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (extra_sum (Icc 1 N)))
    refine sum_le_sum fun p hp => ?_
    by_cases h : p.Prime
    · simp [primeLog,h,vonMangoldt_apply_prime h,extra]
    rw [primeLog,if_neg h,zero_sub,abs_neg,abs_div,abs_mul,abs_of_nonneg vonMangoldt_nonneg,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p),extra,if_neg h]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left vonMangoldt_nonneg (symb_abs c p)) (by positivity)
  unfold limit
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans he,twisted_le c hn]

theorem interval_bounded (hz : 0 < Z) (hn : Z ≤ N) :
    |∑ p ∈ Ioc Z N, primeLog c p| ≤ 2*limit := by
  have he : Icc 1 N = Icc 1 Z ∪ Ioc Z N := by
    ext; simp; omega
  have hd : Disjoint (Icc 1 Z) (Ioc Z N) := by
    rw [disjoint_left]
    intro p hp h
    exact (mem_Ioc.mp h).1.not_ge (mem_Icc.mp hp).2
  have h := abs_le.mp (prime_bounded c (hz.trans_le hn))
  rw [he,sum_union hd] at h
  rw [abs_le]
  constructor <;> linarith only [h,abs_le.mp (prime_bounded c hz)]

theorem abel {f g : ℕ → ℝ} {C : ℝ} (hg : ∀ n ≥ Z, g (n+1) ≤ g n)
    (hp : ∀ n ≥ Z, 0 ≤ g n) (h : ∀ n ≥ Z, |∑ p ∈ Ioc Z n, f p| ≤ C) (hn : Z ≤ N) :
    |∑ p ∈ Ioc Z N, f p*g p| ≤ C*g Z := by
  have hi : |(∑ p ∈ Ioc Z N, f p*g p) - (∑ p ∈ Ioc Z N, f p)*g N| ≤ C*(g Z-g N) := by
    induction N,hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn,sum_Ioc_succ_top hn,add_mul]
      have hd := mul_le_mul_of_nonneg_right (h n hn) (sub_nonneg.mpr (hg n hn))
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp ih,
        mul_le_mul_of_nonneg_right (neg_abs_le (∑ p ∈ Ioc Z n, f p)) (sub_nonneg.mpr (hg n hn)),
        mul_le_mul_of_nonneg_right (le_abs_self (∑ p ∈ Ioc Z n, f p)) (sub_nonneg.mpr (hg n hn)),hd]
  have hj : |(∑ p ∈ Ioc Z N, f p)*g N| ≤ C*g N := by
    rw [abs_mul,abs_of_nonneg (hp _ hn)]
    exact mul_le_mul_of_nonneg_right (h N hn) (hp _ hn)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hi,abs_le.mp hj]

end
end Eight
namespace Eight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable (c : Bool)

variable {Z N : ℕ}
open Straight
theorem reciprocal_primes (hz : 1 < Z) (N : ℕ) :
    |∑ p ∈ ps Z N, symb c p / p| ≤ 2*limit/Real.log Z := by
  have hp (n : ℕ) (hn : Z ≤ n) : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast hz.trans_le hn)
  have hv := hp Z le_rfl
  by_cases h : Z ≤ N
  · have hg (n) (hn : Z ≤ n) : 1/Real.log (n+1:ℕ) ≤ 1/Real.log n :=
      one_div_le_one_div_of_le (hp _ hn)
        (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
          (by exact_mod_cast Nat.le_succ n))
    rw [ps,sum_filter,div_eq_mul_one_div (2*limit)]
    apply le_trans _ (abel (g:=fun n => 1/Real.log n) hg
      (fun n hn => by have := hp n hn; positivity) (fun n hn => interval_bounded c (by omega : 0 < Z) hn) h)
    apply le_of_eq; congr 1
    refine sum_congr rfl fun p hp' => ?_
    have hh := hp p (mem_Ioc.mp hp').1.le
    unfold primeLog
    split <;> field_simp <;> simp
  rw [ps,Ioc_eq_empty_of_le (le_of_not_ge h),filter_empty,sum_empty,abs_zero]
  have := limit_pos
  positivity

def model (p : ℕ) := symb true p / p - symb false p / p
theorem model_sum (hz : 1 < Z) (N : ℕ) :
    |∑ p ∈ ps Z N, model p| ≤ 4*limit/Real.log Z := by
  unfold model
  rw [sum_sub_distrib]
  have h := (abs_sub ..).trans (add_le_add (reciprocal_primes true hz N) (reciprocal_primes false hz N))
  exact h.trans_eq (by ring)

end
end Eight

end A262954
