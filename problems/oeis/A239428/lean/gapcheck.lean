import AvgCore
namespace A239428.Gaps
open OMA.S_oeis_a239428 Nat Filter Finset

theorem tot_mul_le (d : ℕ) : ∀ a : ℕ, totient (d*a) ≤ d * totient a := by
  induction d using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    intro a
    by_cases h : p ∣ a
    · exact (totient_mul_of_prime_of_dvd hp h).le
    · rw [totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (by omega)
  | mul m n hm hn =>
    intro a
    rw [mul_assoc, mul_assoc]
    exact (hm _).trans (Nat.mul_le_mul_left _ (hn a))

theorem small_totient (C : ℕ) : ∃ A : ℕ, 0 < A ∧ C * A.totient ≤ A := by
  obtain ⟨M,hM⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (C : ℝ))).exists
  let A := M.factorial
  have ha : 0 < A := Nat.factorial_pos _
  refine ⟨A,ha,?_⟩
  have h : (C : ℝ) * A.totient ≤ A := calc
    _ ≤ (∑ i ∈ range M, 1 / ((i : ℝ)+1)) * A.totient :=
      mul_le_mul_of_nonneg_right hM (by positivity)
    _ ≤ ∑ i ∈ range M, (↑(totient (A/(i+1))) : ℝ) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have hd : i+1 ∣ A := dvd_factorial (by omega) (mem_range.mp hi)
      have hh := tot_mul_le (i+1) (A/(i+1))
      rw [Nat.mul_div_cancel' hd] at hh
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast hh
    _ = ∑ i ∈ Icc 1 M, (↑(totient (A/i)) : ℝ) := by
      apply sum_bij (fun i _ => i+1)
      · intro i hi; exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
      · intro i _ j _ hij; omega
      · intro i hi
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        exact ⟨i-1, mem_range.mpr (by omega), by omega⟩
      · intro i hi; rfl
    _ ≤ ∑ i ∈ A.divisors, (↑(totient (A/i)) : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        exact Nat.mem_divisors.mpr ⟨dvd_factorial hl hu, ha.ne'⟩
      · intros; positivity
    _ = A := by rw [← Nat.cast_sum, Nat.sum_div_divisors, sum_totient]
  exact_mod_cast h

theorem short_rise {r A C n k : ℕ} (ha : 0 < A) (hn : A ≤ 2*(n-k))
    (hφ : 4*C*A.totient ≤ A) (hr : 2*A.totient ≤ r) (hk : k ≤ C*r)
    (hkn : k ≤ n) : intervalCount n ≤ intervalCount (n-k) + r := by
  have hp := primeCounting_add_le ha.ne' hn (2*k)
  rw [show 2*(n-k)+2*k=2*n by omega] at hp
  have hs : A.totient * (2*k/A+1) ≤ r := by
    have h₁ := Nat.mul_le_mul_left A.totient (Nat.mul_div_le (2*k) A)
    have h₂ := Nat.mul_le_mul_left (2*A.totient) hk
    have h₃ := Nat.mul_le_mul_right r hφ
    have h₄ := Nat.mul_le_mul_left A hr
    apply Nat.le_of_mul_le_mul_left _ ha
    linarith only [h₁,h₂,h₃,h₄]
  have hm := monotone_primeCounting (Nat.sub_le n k)
  unfold intervalCount
  omega

/-- A restriction on the size of the smaller summand which would suffice for
    the eventual version of Legendre's conjecture. -/
theorem small_witness_implies_prime_between_squares (C : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, ∃ k ∈ reps n, k ≤ C * (intervalCount n).sqrt) :
    ∀ᶠ r : ℕ in atTop, ∃ p, p.Prime ∧ r^2 < p ∧ p < (r+1)^2 := by
  obtain ⟨A,hA,hφ⟩ := small_totient (4*C)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop A,
    eventually_ge_atTop (2*A.totient), eventually_gt_atTop 0] with r hn ha hr hr0
  obtain ⟨n,hsize,he,hfirst⟩ := first_hit (r^2 + 2*r)
  obtain ⟨k,hk,hsmall⟩ := hN n (by omega)
  obtain ⟨hm,_,hp⟩ := mem_filter.mp hk
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hm
  have hs : (intervalCount n).sqrt ≤ r := by
    have := Nat.sqrt_le (intervalCount n)
    nlinarith
  have hu := hsmall.trans (Nat.mul_le_mul_left C hs)
  have hf := hfirst (n-k) (by omega)
  have hl := short_rise hA (by omega : A ≤ 2*(n-k)) hφ hr hu (by omega)
  exact ⟨intervalCount (n-k),hp,by omega,by nlinarith⟩
end A239428.Gaps
