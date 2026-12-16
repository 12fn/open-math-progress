import Low
import Tail
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

def kept (n : ℕ) := if Nat.gcd 210 n = 1 then wt n else 0

lemma kept_nonneg (n : ℕ) : 0 ≤ kept n := by
  unfold kept
  split
  · exact (wt_pos n).le
  · exact le_rfl

lemma kept_block (a i : ℕ) (hi : i < 729) :
    kept (729*a+i) = wt a * (lowTerm a i : ℚ) / 7^12 := by
  unfold kept lowTerm
  split
  · have hw := wt_block 6 a i hi
    change wt (729*a+i) = _ at hw
    rw [hw]
    have hs : (Nat.digits 3 i).sum ≤ 12 := s_le (w := 6) hi
    have e : (7:ℚ)^12 = 7^(Nat.digits 3 i).sum * 7^(12-(Nat.digits 3 i).sum) := by
      rw [← pow_add, Nat.add_sub_of_le hs]
    dsimp
    push_cast
    rw [e]
    unfold wt
    rw [div_pow, div_pow]
    field_simp
  · simp

lemma kept_sum (m : ℕ) :
    ∑ i ∈ range (729*m), kept i ≤ (169/49 : ℚ)^6 / 4 * mass m := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, mass_step, mul_add]
    refine add_le_add ih ?_
    have h : (4:ℚ) * ∑ i ∈ range 729, (lowTerm m i : ℚ) ≤ 169^6 := by
      exact_mod_cast low_bound m
    calc
      _ = ∑ i ∈ range 729, wt m * (lowTerm m i : ℚ) / 7^12 :=
        sum_congr rfl fun i hi => kept_block m i (mem_range.mp hi)
      _ ≤ _ := by
        rw [← sum_div, ← mul_sum]
        linarith only [mul_le_mul_of_nonneg_left h (wt_pos m).le]

lemma kept_prefix {w n : ℕ} (hw : 6 ≤ w) (hn : n ≤ 3^w) :
    ∑ i ∈ range n, kept i ≤ (n+729 : ℚ) / 4 * (169/147 : ℚ)^w := by
  let m := (n+728)/729
  have h₁ : n ≤ 729*m := by dsimp [m]; omega
  have h₂ : 729*m ≤ n+729 := by dsimp [m]; omega
  have h₃ : m ≤ 3^(w-6) := by
    have he : 3^w = 729 * 3^(w-6) := by
      nth_rw 1 [← Nat.add_sub_of_le hw]
      rw [pow_add]
      rfl
    dsimp [m]
    omega
  have hm : 729*(m:ℚ) ≤ n+729 := by exact_mod_cast h₂
  calc
    _ ≤ ∑ i ∈ range (729*m), kept i :=
      sum_le_sum_of_subset_of_nonneg (range_mono h₁) (fun i _ _ => kept_nonneg i)
    _ ≤ (169/49 : ℚ)^6 / 4 * mass m := kept_sum m
    _ ≤ (169/49 : ℚ)^6 / 4 * (m * (169/147 : ℚ)^(w-6)) :=
      mul_le_mul_of_nonneg_left (mass_prefix _ _ h₃) (by positivity)
    _ = 729*(m:ℚ)/4 * (169/147 : ℚ)^w := by
      rw [show (169/147 : ℚ)^w = (169/147)^6 * (169/147)^(w-6) by
            rw [← pow_add, Nat.add_sub_of_le hw]]
      ring
    _ ≤ _ := by gcongr

lemma prime_major {p c : ℕ} (hp : p.Prime) (hc : 10 ≤ c) :
    ((Nat.digits 3 p).sum : ℚ) ≤ c + 3 / (8/7 : ℚ)^c * kept p := by
  by_cases h : p ∣ 210
  · have sm := Nat.le_of_dvd (by decide : 0 < 210) h
    have hs := (s_le (w := 5) (n := p) (by norm_num; omega)).trans hc
    exact (Nat.cast_le.mpr hs).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (kept_nonneg p)))
  · have e : Nat.gcd 210 p = 1 := (hp.coprime_iff_not_dvd.mpr h).symm
    rw [kept, if_pos e]
    exact linear_major _ _

theorem moment_major {w n c : ℕ} (hw : 6 ≤ w) (hc : 10 ≤ c) (hn : n ≤ 3^w) :
    (digitSumPrimesBelow n : ℚ) ≤
      ((range n).filter Nat.Prime).card * (c : ℚ) +
      (3 / (8/7 : ℚ)^c) * ((n+729 : ℚ) / 4 * (169/147 : ℚ)^w) := by
  have sums := sum_le_sum (s := (range n).filter Nat.Prime)
    (fun p hp => prime_major (mem_filter.mp hp).2 hc)
  have small := sum_le_sum_of_subset_of_nonneg (f := kept)
    (filter_subset Nat.Prime (range n)) (fun i _ _ => kept_nonneg i)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at sums
  rw [digitSumPrimesBelow, Nat.cast_sum]
  exact sums.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (small.trans (kept_prefix hw hn)) (by positivity)))

