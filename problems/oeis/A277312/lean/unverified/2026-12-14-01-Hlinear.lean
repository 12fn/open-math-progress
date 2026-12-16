import Hshare
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def meanGcd (X m : ℕ) :=
  ∑ q ∈ Nat.primesLE X, Real.log ((q-1).gcd m) / q

lemma log_pow_gcd {l : ℕ} (hl : l.Prime) (n a : ℕ) :
    Real.log (n.gcd (l^a)) =
      ∑ j ∈ range a, if l^(j+1) ∣ n then Real.log l else 0 := by
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hl).mp (Nat.gcd_dvd_right n (l^a))
  have hh : (range a).filter (fun j => l^(j+1) ∣ n) = range i := by
    ext j
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨hj, hd⟩
      have hd' := Nat.dvd_gcd hd (pow_dvd_pow l (show j+1 ≤ a by omega))
      rw [he,Nat.pow_dvd_pow_iff_le_right hl.one_lt] at hd'
      exact hd'
    · intro hj
      exact ⟨hj.trans_le hi,(pow_dvd_pow l (show j+1 ≤ i from hj)).trans
        (he ▸ Nat.gcd_dvd_left n (l^a) : l^i ∣ n)⟩
  rw [← sum_filter,hh,sum_const,nsmul_eq_mul,card_range,he,Nat.cast_pow,Real.log_pow]

lemma meanGcd_pow {l : ℕ} (hl : l.Prime) (X a : ℕ) :
    meanGcd X (l^a) = Real.log l * ∑ j ∈ range a, mass (apPrimes X (l^(j+1))) := by
  unfold meanGcd
  simp only [log_pow_gcd hl,sum_div,ite_div,zero_div]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,mass,mul_sum]
  simp only [mul_one_div,apPrimes]

lemma meanGcd_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (X : ℕ) :
    meanGcd X (m*n) = meanGcd X m + meanGcd X n := by
  unfold meanGcd
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  have h0 := Nat.gcd_pos_of_pos_right (q-1) hm
  have h1 := Nat.gcd_pos_of_pos_right (q-1) hn
  rw [hc.gcd_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

lemma ap_power_sum {X l : ℕ} {A : ℝ} (ha : 0 ≤ A) (hl : l.Prime)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) (a : ℕ) :
    ∑ j ∈ range a, mass (apPrimes X (l^(j+1))) ≤
      mass (apPrimes X l) + A / ((l-1:ℕ):ℝ)^2 := by
  have h0 := hl.pos
  have h1 : 0 < l-1 := by have := hl.two_le; omega
  have he (i : ℕ) :
      mass (apPrimes X (l^(i+2))) ≤ A / ((l-1:ℕ):ℝ)^2 *
        ((1/(l:ℝ)^i) - 1/(l:ℝ)^(i+1)) := by
    refine (h (l^(i+2)) (by positivity) (Nat.coprime_one_right _)).trans_eq ?_
    rw [Nat.totient_prime_pow hl (by omega),Nat.cast_mul,Nat.cast_pow,show i+2-1 = i+1 by omega,
      pow_succ]
    field_simp
    rw [Nat.cast_sub hl.one_lt.le,Nat.cast_one]
  cases a with
  | zero =>
    rw [sum_range_zero]
    exact add_nonneg (mass_nonneg _) (by positivity)
  | succ n =>
    rw [sum_range_succ',zero_add,pow_one,add_comm]
    refine add_le_add_right ((sum_le_sum (s:=range n) (fun i _ => he i)).trans ?_) _
    rw [← mul_sum,sum_range_sub' (fun i => 1/(l:ℝ)^i),pow_zero,div_one]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
#print axioms ap_power_sum

end OMA.A277312
