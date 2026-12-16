import Paired
namespace A270706.Grid
open Finset Real Filter
noncomputable section
open scoped Classical

def splitCount (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, if Inert p then 1 else 1+m.factorization p

lemma splitProd_one (m : ℕ) : splitProd 1 m = splitCount m := by
  simp [splitProd,splitCount,Nat.cast_prod,apply_ite]

lemma coeff_zero {d : ℕ} (hd : d ≠ 0) : coeff 0 1 d = (chi d:ℂ) := by
  simp [coeff_formula _ _ hd,modifier]

lemma total_exact {m : ℕ} (hm : m%8 = 1) :
    total m = if (offending m).card = 0 then (splitCount m:ℤ) else 0 := by
  have he := weighted_expansion hm 0 1
  have h : ∑ d ∈ m.divisors, coeff 0 1 d = (total m:ℂ) := by
    rw [total,Int.cast_sum]
    exact sum_congr rfl fun d hd => coeff_zero (Nat.pos_of_mem_divisors hd).ne'
  rw [h,splitProd_one] at he
  split
  · rename_i hh;rw [hh,pow_zero,one_mul] at he;exact_mod_cast he
  · rename_i hh;rw [zero_pow hh,zero_mul] at he;exact_mod_cast he

def waveRoot (r : ℝ) := Complex.I * Real.sqrt r

lemma wave_pow {r : ℝ} (hr : 0 ≤ r) {e : ℕ} (he : Even e) :
    waveRoot r ^ e = ((-r)^(e/2):ℝ) := by
  obtain ⟨j,hj⟩ := he
  rw [show e/2 = j by omega,show e=2*j by omega,pow_mul,waveRoot,mul_pow,
    Complex.I_sq,←Complex.ofReal_pow,Real.sq_sqrt hr]
  push_cast;ring

def twistedSum (r : ℝ) (m : ℕ) : ℝ := (∑ d ∈ m.divisors,coeff (waveRoot r) 1 d).re

lemma twisted_exact {m : ℕ} (hm : m%8=1) {r : ℝ} (hr : 0 ≤ r) :
    twistedSum r m = (-r)^((offending m).card/2)*splitCount m := by
  rw [twistedSum,weighted_expansion hm,wave_pow hr (odd_even hm),splitProd_one,
    ←Complex.ofReal_natCast,←Complex.ofReal_mul,Complex.ofReal_re]

lemma twisted_bound {m : ℕ} (hm : m%8=1) {r : ℝ} (hr : 0 ≤ r) (hl : r ≤ 1) :
    twistedSum r m - r^2*splitCount m ≤ (1-r^2)*(total m:ℝ) := by
  rw [twisted_exact hm hr,total_exact hm]
  have hh := mul_le_mul_of_nonneg_right (damp_term hr hl (odd_even hm))
    (Nat.cast_nonneg (α:=ℝ) (splitCount m))
  split_ifs at hh ⊢ <;> push_cast <;> linarith


def adjusted (r : ℝ) (m : ℕ) :=
  twistedSum r m - r^2*splitCount m - (1-r^2)*(axisCount m:ℝ)

lemma adjusted_le {m : ℕ} (hm : m%8 = 1) {r : ℝ} (hr : 0 ≤ r) (hl : r ≤ 1) :
    adjusted r m ≤ (1-r^2)*↑(total m-axisCount m) := by
  rw [adjusted,Int.cast_sub,mul_sub]
  linarith [twisted_bound hm hr hl]

theorem adjusted_failure {n : ℕ} {s : Finset ℤ} (hs : s ⊆ A270706.active n)
    (hf : ¬DoubleRep n) {r : ℝ} (hr : 0 ≤ r) (hl : r ≤ 1) :
    ∑ x ∈ s, adjusted r (shift n x).toNat ≤ 2*(1-r^2) := by
  have h1 : score n ≤ 2 := by
    have h0 : ¬4 ≤ score n := fun h => hf ((score_four n).mp h)
    rw [score_eq] at h0 ⊢
    omega
  have h2 := (Int.cast_le (R:=ℝ)).mpr ((score_subset hs).trans h1)
  rw [Int.cast_sum,Int.cast_ofNat] at h2
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 (by nlinarith : 0 ≤ 1-r^2))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have := (mem_filter.mp (hs hx)).2.2
  exact adjusted_le (by have := shift_mod n x;omega) hr hl

lemma odd_expanded {n H B : ℕ} (h : fits n H B) {r : ℝ} (hr : 0 ≤ r) :
    oddDamp n H B r =
      ∑ x ∈ nonsquares n H B, (∑ d ∈ (shift n x).toNat.divisors, coeff (waveRoot r) 0 d).re := by
  apply sum_congr rfl
  intro x hx
  have := (signed_info h (mem_filter.mp hx).1).2.1
  have hm : (shift n x).toNat%8=1 := by have := shift_mod n x;omega
  rw [odd_expansion hm,wave_pow hr (odd_even hm),Complex.ofReal_re]
  rfl

#print axioms adjusted_failure

end
end A270706.Grid
