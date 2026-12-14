import blocks

open OMA.S_oeis_a234429 Finset

namespace A234429

def centered (k n : ℕ) : ℤ := 2*(digitSum n : ℤ)-9*k

lemma centered_append (k n d : ℕ) (hd : d<10) :
    centered (k+1) (n*10+d) = centered k n + (2*(d:ℤ)-9) := by
  rw [centered,← pow_one 10,decimal_join _ _ 1 (by simpa using hd)]
  have h1 : digitSum d = d := by interval_cases d <;> decide
  rw [h1,centered]
  push_cast
  ring

lemma sum_decimal_blocks (f : ℕ → ℤ) (N : ℕ) :
    (∑ x ∈ range (N*10), f x) = ∑ n ∈ range N, ∑ d ∈ range 10, f (n*10+d) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ (n := N)]

lemma digit_moment_two (x : ℤ) :
    (∑ d ∈ range 10, (x+(2*(d:ℤ)-9))^2) = 10*x^2+330 := by
  norm_num [Finset.sum_range_succ]
  ring

lemma digit_moment_four (x : ℤ) :
    (∑ d ∈ range 10, (x+(2*(d:ℤ)-9))^4) = 10*x^4+1980*x^2+19338 := by
  norm_num [Finset.sum_range_succ]
  ring

lemma block_second_moment (k : ℕ) :
    (∑ n ∈ range (10^k), (centered k n)^2) = (10:ℤ)^k * (33*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 10 k,sum_decimal_blocks]
    simp_rw [Finset.sum_congr rfl (fun d (hd : d ∈ range 10) =>
      congrArg (·^2) (centered_append k _ d (mem_range.mp hd)))]
    simp_rw [digit_moment_two, Finset.sum_add_distrib,← Finset.mul_sum,ih]
    simp
    ring

lemma block_fourth_moment (k : ℕ) :
    5*(∑ n ∈ range (10^k), (centered k n)^4) =
      (10:ℤ)^k * (16335*(k:ℤ)^2-6666*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 10 k,sum_decimal_blocks]
    simp_rw [Finset.sum_congr rfl (fun d (hd : d ∈ range 10) =>
      congrArg (·^4) (centered_append k _ d (mem_range.mp hd)))]
    simp_rw [digit_moment_four, Finset.sum_add_distrib,← Finset.mul_sum,block_second_moment k]
    simp
    linear_combination 10*ih

def badBlocks (k t : ℕ) : Finset ℕ :=
  (range (10^k)).filter (fun n => t ≤ (centered k n).natAbs)

lemma badBlocks_bound (k t : ℕ) :
    (badBlocks k t).card * t^4 ≤ 3267 * k^2 * 10^k := by
  have hsum : ((badBlocks k t).card : ℤ) * (t:ℤ)^4 ≤
      ∑ n ∈ range (10^k), (centered k n)^4 := calc
    _ = ∑ _n ∈ badBlocks k t, (t:ℤ)^4 := by simp
    _ ≤ ∑ n ∈ badBlocks k t, (centered k n)^4 := by
      apply Finset.sum_le_sum
      intro n hn
      have ht := (mem_filter.mp hn).2
      change t ≤ (centered k n).natAbs at ht
      have hle : (t:ℤ) ≤ |centered k n| := by rw [← Int.natCast_natAbs]; exact_mod_cast ht
      simpa only [Even.pow_abs (by decide : Even 4)] using
        pow_le_pow_left₀ (Int.natCast_nonneg t) hle 4
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros; positivity)
  have hfour := block_fourth_moment k
  have hn : 0 ≤ (10:ℤ)^k*(k:ℤ) := by positivity
  zify
  nlinarith

end A234429
