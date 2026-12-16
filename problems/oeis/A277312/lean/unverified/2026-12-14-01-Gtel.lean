import Gap
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def tilt (t : ℝ) (m : ℕ) := Real.exp (t * Real.log m)

lemma tilt_ge {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 0 < m) : 1 ≤ tilt t m :=
  Real.one_le_exp (mul_nonneg ht (Real.log_nonneg (by exact_mod_cast hm)))

lemma tilt_mul (t : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    tilt t (m*n) = tilt t m * tilt t n := by
  unfold tilt
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),mul_add,Real.exp_add]

lemma tilt_pow_gcd (t : ℝ) {l : ℕ} (hl : l.Prime) (n a : ℕ) :
    tilt t (n.gcd (l^a)) = 1 + ∑ j ∈ range a,
      if l^(j+1) ∣ n then (tilt t l - 1) * tilt t l ^ j else 0 := by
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
  rw [← sum_filter,hh,← mul_sum,mul_geom_sum,he]
  unfold tilt
  rw [Nat.cast_pow,Real.log_pow,mul_left_comm,Real.exp_nat_mul]
  ring

lemma tilt_ratio {t : ℝ} (ht : t ≤ 1/10) {l : ℕ} (hl : l.Prime) :
    tilt t l / l ≤ 3/4 := by
  have h2 : (2:ℝ) ≤ l := by exact_mod_cast hl.two_le
  have h : 0 < (l:ℝ) := by linarith
  have he := Real.log_le_log (by norm_num) h2
  rw [tilt,div_le_iff₀ h,← Real.le_log_iff_exp_le (by positivity),
    Real.log_mul (by norm_num) (by positivity),show (3:ℝ)/4 = (4/3)⁻¹ by norm_num,
    Real.log_inv]
  nlinarith [Real.log_two_gt_d9,Real.log_le_sub_one_of_pos (show (0:ℝ)<4/3 by norm_num)]

def ProgressionBound (X D : ℕ) (A : ℝ) (w : ℕ → ℝ) :=
  ∀ d : ℕ, 0 < d → d.Coprime D → ∑ q ∈ apPrimes X d, w q ≤ A / (d.totient:ℝ)

end OMA.A277312
