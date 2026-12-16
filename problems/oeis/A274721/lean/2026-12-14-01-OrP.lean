import OrO
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation
variable {L : ℕ}

theorem exponential {c : GaussianInt} (sc : (J^(32*L)*c).im = -1)
    (hl : 3000000 ≤ L) : (27/25:ℝ)^(12*L) < mag c ^ 7 := by
  obtain ⟨f,hf⟩ := lower_grid sc (by omega : 10 ≤ L) (rfl : 12*L = 12*L) (by omega)
  have b := upper_grid sc (by omega) (rfl : 12*L = 12*L) f
  by_contra! hc
  have hm : 0 ≤ mag c := norm_nonneg _
  have e := total_est hl (rfl : 12*L = 12*L) (pow_nonneg hm 7) hc
  exact e.not_ge (hf.trans (mul_le_mul_of_nonneg_left b (by positivity)))

theorem small_base : (10041/10000:ℝ)^224 * ε ≤ (27/25:ℝ)^12 := by
  rw [show 224=56*4 by decide,pow_mul]
  unfold ε
  norm_num

theorem absorb (hl : 3000000 ≤ L) (hn : n ≤ 32*L+31) :
    ((5:ℝ)^31 * (10041/10000)^n)^7 ≤ (27/25:ℝ)^(12*L) := by
  have t : ((5:ℝ)^31 * (10041/10000)^31)^7 ≤ ε^L := by
    rw [← mul_pow,← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (5:ℝ)*(10041/10000) ≤ 2^3) _).trans ?_
    rw [← pow_mul]
    exact exp_bound (by omega)
  calc
    _ ≤ ((5:ℝ)^31 * (10041/10000)^(32*L+31))^7 := by gcongr <;> norm_num
    _ = ((10041/10000:ℝ)^224)^L * ((5:ℝ)^31 * (10041/10000)^31)^7 := by
      rw [pow_add,mul_left_comm,mul_pow,← pow_mul,← pow_mul]
      rw [show 32*L*7 = 224*L by ring]
    _ ≤ ((10041/10000:ℝ)^224)^L * ε^L := mul_le_mul_of_nonneg_left t (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,pow_mul (27/25:ℝ)]
      exact pow_le_pow_left₀ (by have := epos; positivity) small_base _

theorem mag_floor {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (10041/10000:ℝ)^n < mag c := by
  let L := n/32
  have hl : 3000000 ≤ L := by unfold L; omega
  have hb : n ≤ 32*L+31 := by unfold L; omega
  have he : 32*L+(n-32*L) = n := by unfold L; omega
  have sc' : (J^(32*L)*(J^(n-32*L)*c)).im = -1 := by
    rw [← mul_assoc,← pow_add,he]; exact sc
  have a := (absorb hl hb).trans_lt (exponential sc' hl)
  rw [mag_mul,show mag (J^(n-32*L)) = mag J ^ (n-32*L) by simp [mag]] at a
  have hm : 0 ≤ mag c := norm_nonneg _
  have hj : 0 ≤ mag J := norm_nonneg _
  have ht : mag J ≤ 5 := by
    have : mag J ^ 2 = 17 := Near.norm_pi
    nlinarith
  by_contra! h
  apply a.not_ge
  have j : mag J^(n-32*L) ≤ 5^31 := (pow_le_pow_left₀ hj ht _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  gcongr

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (10041/10000)^2:ℝ)^n < (x:ℝ)^2 + 1 := by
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
    (414/100:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 414/100
  let b : ℝ := 17 * (10041/10000)^2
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
end OMA.A274721.Rotation

