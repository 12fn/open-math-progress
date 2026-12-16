import SvM
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem raw_lt (hr : 1500000 ≤ R) (hk : K = 24*R) : raw K R < 1 := by
  have h0 := bpos
  have hp : 0 < baseRate := by unfold baseRate; norm_num
  have fac : ((2*K).factorial:ℝ) ≤ ((2*(K:ℝ))^2)^K := by
    rw [← pow_mul]
    exact_mod_cast Nat.factorial_le_pow (2*K)
  have a : ((↑(2*K+23:ℕ):ℝ) + 2) ≤ 3*K := by
    have t : (25:ℝ) ≤ K := by exact_mod_cast (show 25 ≤ K by omega)
    push_cast
    linarith
  have j : K*K+24*K+12*(2*K+23) ≤ K*K+49*K := by
    rw [Nat.add_assoc]
    apply Nat.add_le_add_left
    linarith
  have c := frac hr hk
  have f := sqrt_bound hr
  have p := exp_cost (show 2000000 ≤ K by omega)
  unfold raw cost
  calc
    _ ≤ ((17:ℝ)^(16*R+200))^K * ((80^R)^K * (2^7)^K) *
      ((3*K:ℝ)^(K+K) * (((2*(K:ℝ))^2)^K * (2^(K*K+49*K) *
        ((1/45^K)^K * (96^(11*R*(11*R)) * 2^(61*(R*R))))))) := by
      gcongr
      norm_num
    _ = ((17:ℝ)^200 * (3*K)^2 * (2*K)^2 * 2^56)^K *
        ((17^(16*R))^K * (80^R)^K * 2^(K*K) * (1/45^K)^K *
          96^(11*R*(11*R)) * 2^(61*(R*R))) := by
      rw [pow_add (17:ℝ),mul_pow,pow_add (3*(K:ℝ)),pow_add (2:ℝ) (K*K),
        show (56:ℕ) = 7+49 by decide,pow_add (2:ℝ) 7,pow_mul (2:ℝ) 49]
      simp only [mul_pow,pow_two]
      ring
    _ ≤ (baseRate^K)^K * ((17^(16*R))^K * (80^R)^K * 2^(K*K) * (1/45^K)^K *
          96^(11*R*(11*R)) * 2^(61*(R*R))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) p _) (by positivity)
    _ = rate^(R*R) := by
      unfold rate
      simp only [mul_pow,div_pow,one_pow,← pow_mul,hk]
      rw [show 637*(R*R)=24*R*(24*R)+61*(R*R) by ring,pow_add]
      ring
    _ < 1 := pow_lt_one₀ (by unfold rate;positivity) rate_lt (by positivity)

theorem exponential {c : GaussianInt} (sc : (J^(64*R)*c).im = -1)
    (hr : 1500000 ≤ R) : B^(64*R) < mag c := by
  by_contra! hc
  exact (raw_lt hr rfl).not_ge (compare sc hr rfl hc)

end
end OMA.A274721.Split
