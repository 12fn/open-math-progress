import OrN
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

variable {L : ℕ}

theorem e_linear (hk : 20000 ≤ K) : (K:ℝ) ≤ ε^K := by
  induction K, hk using Nat.le_induction with
  | base =>
    exact le_trans (by norm_num : ((20000:ℕ):ℝ) ≤ 2^20) (exp_bound (by decide))
  | succ k hk ih =>
    rw [Nat.cast_succ,pow_succ]
    have a : (20000:ℝ) ≤ k := by exact_mod_cast hk
    apply le_trans _ (mul_le_mul_of_nonneg_right ih epos.le)
    unfold ε
    linarith

theorem exp_cost (hk : 2000000 ≤ K) :
    (17:ℝ)^200 * (3*K) * (2*K)^2 * 2^49 ≤ (201/200:ℝ)^K := by
  have x := e_linear (show 20000 ≤ K by omega)
  have hp := epos
  have t : (17:ℝ)^200 * 12 * 2^49 ≤ ε^K := by
    apply le_trans _ (exp_bound (a:=1060) (by omega))
    rw [show 1060=10*106 by decide,pow_mul]
    norm_num
  calc
    _ = ((17:ℝ)^200 * 12 * 2^49) * (K:ℝ)^3 := by ring
    _ ≤ ε^K * (ε^K)^3 := by gcongr
    _ = (ε^4)^K := by rw [← pow_mul ε 4,Nat.mul_comm 4 K,pow_mul]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by unfold ε; norm_num) _

theorem final_factor (hl : 3000000 ≤ L) (he : K = 12*L) :
    (17:ℝ)^(8*L+200) * (27/25)^K * (3*K) * (2*K)^2 *
      2^(K+49) * (1/42)^K * 72^(3*L) < 1 := by
  have a := exp_cost (show 2000000 ≤ K by omega)
  calc
    _ = (17^200 * (3*(K:ℝ)) * (2*K)^2 * 2^49) *
          (17^(8*L) * 72^(3*L) * (2*(27/25)*(1/42))^K) := by
      rw [pow_add,pow_add]
      simp only [mul_pow]
      ring
    _ ≤ (201/200:ℝ)^K * (17^(8*L) * 72^(3*L) * (2*(27/25)*(1/42))^K) :=
      mul_le_mul_of_nonneg_right a (by positivity)
    _ < 1 := by
      rw [he,pow_mul,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow]
      apply pow_lt_one₀ (by positivity) _ (by omega)
      norm_num

set_option maxRecDepth 4000 in
theorem total_est {z : ℝ} (hl : 3000000 ≤ L) (he : K = 12*L)
    (hz : 0 ≤ z) (hc : z ≤ (27/25:ℝ)^K) :
    ((17:ℝ)^(8*L+200) * z)^K * cost (2*K+23) K (6*L) < 1 := by
  have e : ((2*K).factorial:ℝ) ≤ ((2*(K:ℝ))^2)^K := by
    rw [← pow_mul]
    exact_mod_cast Nat.factorial_le_pow (2*K)
  have e1' : ((↑(2*K+23:ℕ):ℝ) + 2) ≤ 3*K := by
    have a : (25:ℝ) ≤ K := by exact_mod_cast (show 25 ≤ K by omega)
    push_cast
    linarith
  have e2 : K*K+24*K+12*(2*K+23) ≤ (K+49)*K := by
    rw [Nat.add_mul K 49 K]
    rw [Nat.add_assoc]
    apply Nat.add_le_add_left
    linarith
  have e3 : 6*L*(6*L) = 3*L*K := by rw [he]; ring
  unfold cost
  rw [e3]
  calc
    _ ≤ (17^(8*L+200) * (27/25:ℝ)^K)^K * ((3*(K:ℝ))^K * (((2*(K:ℝ))^2)^K *
        (2^((K+49)*K) * (((1/42:ℝ)^K)^K * 72^(3*L*K))))) := by gcongr <;> norm_num
    _ = ((17:ℝ)^(8*L+200) * (27/25)^K * (3*K) * (2*K)^2 *
        2^(K+49) * (1/42)^K * 72^(3*L))^K := by
      rw [pow_mul (2:ℝ) (K+49),pow_mul (72:ℝ) (3*L)]
      simp only [mul_pow]
      ring
    _ < 1 := pow_lt_one₀ (by positivity) (final_factor hl he) (by omega)

end
end OMA.A274721.Rotation
