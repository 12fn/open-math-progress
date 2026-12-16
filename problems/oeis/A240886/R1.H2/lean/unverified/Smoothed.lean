import Base
import Coeff
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

lemma excess_sum {m w c : ℕ} (hw : w ≤ 1800) (hw' : 750 ≤ w)
    (hc : w ≤ c) (hm : m ≤ 3^(w-750)) :
    ((∑ i ∈ range (3^750*m), extraDigit c i : ℕ) : ℚ) ≤
      23/100 * (169/49 : ℚ)^750 / (8/7 : ℚ)^c * mass m := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, Nat.cast_add, mass_step, mul_add]
    refine add_le_add (ih (by omega)) ?_
    have sm := s_le (show m < 3^(w-750) by omega)
    have bound : (Nat.digits 3 m).sum+1500-c ≤ 1800 := by omega
    refine le_trans ?_ (trinum_rat bound)
    exact Nat.cast_le.mpr (window_le 744 c m)

lemma rounded {b n t : ℕ} (hb : 0 < b) (hn : n ≤ b*t) :
    ∃ m, n ≤ b*m ∧ b*m ≤ n+b ∧ m ≤ t := by
  refine ⟨(n+b-1)/b, ?_, ?_, ?_⟩
  · have h := Nat.lt_mul_div_succ (n+b-1) hb
    rw [Nat.mul_succ] at h
    omega
  · exact (Nat.mul_div_le _ _).trans (by omega)
  · rw [Nat.div_le_iff_le_mul hb, mul_comm t b]
    omega

lemma recombine (w k m c : ℕ) (hk : k ≤ w) :
    23/100 * (169/49 : ℚ)^k / (8/7 : ℚ)^c * (m * (169/147 : ℚ)^(w-k)) =
    23/100 * (3^k*m : ℚ) * ((169/147 : ℚ)^w / (8/7 : ℚ)^c) := by
  rw [show (169/49 : ℚ) = 3*(169/147) by norm_num, mul_pow,
      show (169/147 : ℚ)^w = (169/147)^k * (169/147)^(w-k) by
        rw [← pow_add, Nat.add_sub_of_le hk]]
  ring

lemma smooth_prefix {w n c : ℕ} (hw : 750 ≤ w) (hu : w ≤ 1800)
    (hc : w ≤ c) (hn : n ≤ 3^w) :
    ((∑ i ∈ range n, extraDigit c i : ℕ) : ℚ) ≤
      23/100 * ((n:ℚ)+3^750) * ((169/147 : ℚ)^w / (8/7 : ℚ)^c) := by
  have h : n ≤ 3^750 * 3^(w-750) := by rw [← pow_add, Nat.add_sub_of_le hw]; exact hn
  obtain ⟨m,lo,hi,hm⟩ := rounded (by positivity) h
  have hi' : (3:ℚ)^750*m ≤ (n:ℚ)+3^750 := by exact_mod_cast hi
  calc
    _ ≤ ((∑ i ∈ range (3^750*m), extraDigit c i : ℕ) : ℚ) :=
      Nat.cast_le.mpr (sum_le_sum_of_subset (range_mono lo))
    _ ≤ _ := excess_sum hu hw hc hm
    _ ≤ 23/100 * (169/49 : ℚ)^750 / (8/7 : ℚ)^c * (m * (169/147 : ℚ)^(w-750)) :=
      mul_le_mul_of_nonneg_left (mass_prefix _ _ hm) (by positivity)
    _ = _ := recombine w 750 m c hw
    _ ≤ _ := by gcongr

theorem primes_excess (n c : ℕ) (hc : 10 ≤ c) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card*c +
    ∑ i ∈ range n, extraDigit c i := by
  let ps := (range n).filter Nat.Prime
  calc
    _ ≤ ∑ i ∈ ps, (c + extraDigit c i) := by
      apply sum_le_sum
      intro i hi
      have hp := (mem_filter.mp hi).2
      by_cases h : i ∣ 210
      · have sm := Nat.le_of_dvd (by decide : 0 < 210) h
        have hs := (s_le (w := 5) (n := i) (by norm_num; omega)).trans hc
        omega
      · have e : Nat.gcd 210 i = 1 := (hp.coprime_iff_not_dvd.mpr h).symm
        rw [extraDigit, if_pos e]
        omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul]
      exact Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _

