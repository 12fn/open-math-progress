import PB
namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

theorem L_approx {d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    |L (n/d) - primitive ((n:ℝ)/d)| ≤ log ((n:ℝ)+1)+1 := by
  let m := n/d
  let x := (n:ℝ)/d
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hn)
  have hmx : (m:ℝ) ≤ x := Nat.cast_div_le
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 ≤ x := hm'.trans hmx
  have hxy : x ≤ (m:ℝ)+1 := by
    have h : n < (m+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self m)
    exact (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr (by exact_mod_cast h.le)
  have hmy : (m:ℝ)+1 ≤ (n:ℝ)+1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_self n d) 1
  obtain ⟨l,u⟩ := L_bound hm
  have h₁ := (tangent (show 0 < (m:ℝ) by positivity) (show 0 < x by linarith)).trans
    (mul_le_mul (show x-m ≤ 1 by linarith) (log_le_log (by linarith) (hxy.trans hmy))
      (log_nonneg hx) (by norm_num))
  have h₂ := (tangent (show 0 < x by linarith) (show 0 < (m:ℝ)+1 by positivity)).trans
    (mul_le_mul (show (m:ℝ)+1-x ≤ 1 by linarith) (log_le_log (by positivity) hmy)
      (log_nonneg (by linarith)) (by norm_num))
  change |L m - primitive x| ≤ _
  rw [abs_le]
  constructor <;> linarith

def constant := (14*log 2 + 9*log 3 + 5*log 5)/30

theorem rate : 921/1000 ≤ constant ∧ constant ≤ 922/1000 := by
  have l : (2:ℝ)^1156 ≤ (2^14 * 3^9 * 5^5)^29 := by
    exact_mod_cast (by decide +kernel : (2:ℕ)^1156 ≤ (2^14 * 3^9 * 5^5)^29)
  have u : (2^14 * 3^9 * 5^5:ℝ)^29 ≤ 2^1157 := by
    exact_mod_cast (by decide +kernel : (2^14 * 3^9 * 5^5:ℕ)^29 ≤ 2^1157)
  have a := log_le_log (by positivity) l
  have b := log_le_log (by positivity) u
  rw [log_pow,log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at a b
  push_cast at a b
  unfold constant
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem log_linear {x : ℝ} (h : 0 < x) : log x ≤ x / 10000 + 10 := by
  have hb := log_le_log (by norm_num) (by norm_num : (10000:ℝ) ≤ 2^14)
  rw [log_pow] at hb
  push_cast at hb
  have ht := log_le_sub_one_of_pos (show 0 < x / 10000 by positivity)
  rw [log_div h.ne' (by norm_num)] at ht
  linarith [Real.log_two_lt_d9]

end
end OMA.A274721.Gap.Primes
