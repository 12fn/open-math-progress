import Expo
namespace OMA.A274721.Near
noncomputable section

theorem small_base : (100001 / 100000 : ℝ)^14250 < 6/5 := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -1/100001 by norm_num) 14250
  have e : (5/6:ℝ) < (100000/100001:ℝ)^14250 := by
    rw [show (100000/100001:ℝ) = 1 + (-1)/100001 by norm_num]
    apply lt_of_lt_of_le _ h
    norm_num
  have t := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<5/6) e
  rw [one_div,one_div,← inv_pow,inv_div,inv_div] at t
  exact t

theorem norm_floor {c : GaussianInt} {n : ℕ} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (100001/100000:ℝ)^n < mag c ^ 2 := by
  have h := exponential sc hn
  apply lt_of_pow_lt_pow_left₀ 950 (by positivity)
  rw [← pow_mul,← pow_mul]
  apply lt_trans _ h
  calc
    _ ≤ (100001/100000:ℝ)^(14250*(n/14)) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((100001/100000:ℝ)^14250)^(n/14) := pow_mul _ _ _
    _ < _ := pow_lt_pow_left₀ small_base (by positivity) (by omega)

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (100001/100000):ℝ)^n < (x:ℝ)^2 + 1 := by
  obtain ⟨z,hz,⟨c,e⟩,_⟩ := oriented (by omega) hd
  have bn := norm_floor (c:=c) (by rw [← e]; simp [I]) hn
  have eq := norm_quot e
  rw [hz] at eq
  have t : (x:ℝ)^2+1 = 17^n * (c.norm:ℝ) := by
    rw [← GaussianInt.abs_natCast_norm]
    exact_mod_cast eq
  rw [mul_pow,t,← mag_sq]
  exact mul_lt_mul_of_pos_left bn (by positivity)


theorem power_diff {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a^n + n*(b-a) ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 1 ≤ a^n := one_le_pow₀ ha
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have ht := mul_le_mul_of_nonneg_right ih (show 0 ≤ b by linarith)
    have hq := mul_nonneg (show 0 ≤ (n:ℝ)*(b-a) by
      exact mul_nonneg (by positivity) (by linarith)) (show 0 ≤ b-1 by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hab)]

theorem root_size {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (412312/100000:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 412312/100000
  let b : ℝ := 17 * (100001/100000)
  have h1 := power_diff (by unfold r; norm_num : 1 ≤ r^2)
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
end OMA.A274721.Near

#print axioms OMA.A274721.Near.root_size
