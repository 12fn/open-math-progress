import SharpD
import SharpE
namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation
variable {K n r : ℕ}

theorem factor_est (hk : 5000 ≤ K) : 16 * (K:ℝ)^2 ≤ (101/100:ℝ)^K := by
  induction K, hk using Nat.le_induction with
  | base =>
    rw [show 5000=100*50 by decide,pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (2:ℝ) ≤ (101/100:ℝ)^100) 50)
    norm_num
  | succ k hk ih =>
    rw [pow_succ (101/100:ℝ),Nat.cast_succ]
    have a : (5000:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (by positivity : (0:ℝ) ≤ k)]

theorem score : (17:ℝ)^111*(3/2)^676*((101/100)*(7/5)*coeffBase)^128 < 1 := by
  rw [show 676 = 4*169 by decide,pow_mul (3/2:ℝ)]
  unfold coeffBase
  norm_num

theorem final_factor (hr : 10000 ≤ r) (he : K = 128*r) :
    16*(K:ℝ)^2 * (17^(111*r) * (3/2)^(676*r) * ((7/5)*coeffBase)^K) < 1 := by
  have hp : 0 < coeffBase := by unfold coeffBase; positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (factor_est (show 5000 ≤ K by omega)) (by positivity))
  rw [he,pow_mul,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow]
  apply pow_lt_one₀ (by positivity) _ (by omega)
  rw [mul_left_comm,← mul_pow,← mul_assoc (101/100:ℝ)]
  exact score

theorem total_est {z : ℝ} (hr : 10000 ≤ r) (he : K = 128*r)
    (hz : 0 ≤ z) (hc : z ≤ (7/5:ℝ)^K) :
    (17^(111*r) * z)^K * (((2*K).factorial:ℝ) *
      (((3/2:ℝ)^(676*r))^K * (4*coeffBase^K)^K)) < 1 := by
  have e : ((2*K).factorial:ℝ) ≤ ((2*(K:ℝ))^2)^K := by
    rw [← pow_mul]
    exact_mod_cast Nat.factorial_le_pow (2*K)
  have hp : 0 < coeffBase := by unfold coeffBase; positivity
  calc
    _ ≤ (17^(111*r) * (7/5:ℝ)^K)^K * (((2*(K:ℝ))^2)^K *
        (((3/2:ℝ)^(676*r))^K * (4*coeffBase^K)^K)) := by gcongr
    _ = (16*(K:ℝ)^2 * (17^(111*r) * (3/2)^(676*r) * ((7/5)*coeffBase)^K))^K := by
      rw [← mul_pow,← mul_pow,← mul_pow]
      congr 1
      simp only [mul_pow]
      ring
    _ < 1 := pow_lt_one₀ (by positivity) (final_factor hr he) (by omega)

theorem exponential {c : GaussianInt} (sc : (J^n*c).im = -1) (hn : 105000000 < n) :
    (7/5:ℝ)^(128*((n-9)/1152)) < mag c ^ 34 := by
  let r := (n-9)/1152
  let K := 128*r
  have hr : 10000 ≤ r := by unfold r; omega
  have hlo : 9*K+9 ≤ n := by unfold K r; omega
  have hhi : n ≤ 1153*r := by unfold r; omega
  obtain ⟨f,hf⟩ := lower_grid sc hr (rfl : K = 128*r) (by omega)
  have b := upper_grid sc hr (rfl : K = 128*r) hlo hhi f
  by_contra! hc
  have hm : 0 ≤ mag c := norm_nonneg _
  have e := total_est hr (rfl : K = 128*r) (pow_nonneg hm 34) hc
  exact e.not_ge (hf.trans (mul_le_mul_of_nonneg_left b (by positivity)))

theorem small_base : (100109/100000:ℝ)^307 < 7/5 := by
  rw [show 307=3*102+1 by decide,pow_succ,pow_mul]
  norm_num

theorem mag_floor {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (100109/100000:ℝ)^n < mag c := by
  apply lt_of_pow_lt_pow_left₀ 34 (norm_nonneg _)
  rw [← pow_mul]
  apply lt_trans _ (exponential sc hn)
  calc
    _ ≤ (100109/100000:ℝ)^(307*(128*((n-9)/1152))) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((100109/100000:ℝ)^307)^(128*((n-9)/1152)) := pow_mul _ _ _
    _ < _ := pow_lt_pow_left₀ small_base (by positivity) (by omega)

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (100109/100000)^2:ℝ)^n < (x:ℝ)^2 + 1 := by
  obtain ⟨z,hz,⟨c,e⟩,_⟩ := oriented (by omega) hd
  have bn := mag_floor (c:=c) (by rw [← e]; simp [I]) hn
  have eq := norm_quot e
  rw [hz] at eq
  have t : (x:ℝ)^2+1 = 17^n * (c.norm:ℝ) := by
    rw [← GaussianInt.abs_natCast_norm]
    exact_mod_cast eq
  rw [mul_pow,t,← mag_sq]
  rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bn (by positivity) (by decide : (2:ℕ) ≠ 0)) (by positivity)


theorem root_size {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (41275/10000:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 41275/10000
  let b : ℝ := 17 * (100109/100000)^2
  have h1 := Near.power_diff (by unfold r; norm_num : 1 ≤ r^2)
    (show r^2 ≤ b by unfold r b; norm_num) n
  have h2 : (1:ℝ) ≤ n*(b-r^2) := by
    have ht : (105000000:ℝ) < n := by exact_mod_cast hn
    unfold r b
    linarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  change (r^n)^2 < (x:ℝ)^2
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  change b^n < _ at h
  linarith

end
end OMA.A274721.Sharp

