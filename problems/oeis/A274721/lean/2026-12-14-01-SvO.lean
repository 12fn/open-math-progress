import SvN
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

def G : ℝ := 101139/100000

theorem absorb (hr : 1500000 ≤ R) (hn : n ≤ 64*R+63) :
    (5:ℝ)^63 * G^n ≤ B^(64*R) := by
  have h : (5:ℝ)^63 * G^63 ≤ Real.sqrt ε ^ R := by
    apply le_of_sq_le_sq _ (by have := epos; positivity)
    rw [← pow_mul,Nat.mul_comm R 2,pow_mul,Real.sq_sqrt epos.le,← mul_pow,← pow_mul]
    refine le_trans ?_ (exp_bound (a:=3*(63*2)) (by omega))
    rw [pow_mul (2:ℝ) 3]
    exact pow_le_pow_left₀ (by unfold G; positivity) (by unfold G; norm_num) _
  have v : Real.sqrt ε * G^64 ≤ B^64 := by
    apply le_of_sq_le_sq _ (by have := bpos; positivity)
    rw [mul_pow,Real.sq_sqrt epos.le]
    unfold G ε B
    norm_num
  have g : 1 ≤ G := by unfold G; norm_num
  have gp := zero_lt_one.trans_le g
  calc
    _ ≤ (5:ℝ)^63 * G^(64*R+63) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g hn) (by positivity)
    _ = (5^63 * G^63) * (G^64)^R := by rw [pow_add,pow_mul]; ring
    _ ≤ (Real.sqrt ε * G^64)^R := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [pow_mul B]
      exact pow_le_pow_left₀ (by have := epos; positivity) v _

theorem mag_floor {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (101139/100000:ℝ)^n < mag c := by
  let R := n/64
  have hr : 1500000 ≤ R := by unfold R; omega
  have hb : n ≤ 64*R+63 := by unfold R; omega
  have he : 64*R+(n-64*R) = n := by unfold R; omega
  have sc' : (J^(64*R)*(J^(n-64*R)*c)).im = -1 := by
    rw [← mul_assoc,← pow_add,he]; exact sc
  have a := (absorb hr hb).trans_lt (exponential sc' hr)
  rw [mag_mul,show mag (J^(n-64*R)) = mag J ^ (n-64*R) by simp [mag]] at a
  have hm : 0 ≤ mag c := norm_nonneg _
  have hj : 0 ≤ mag J := norm_nonneg _
  have ht : mag J ≤ 5 := by
    have : mag J ^ 2 = 17 := Near.norm_pi
    nlinarith
  have j : mag J^(n-64*R) ≤ 5^63 := (pow_le_pow_left₀ hj ht _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  by_contra! h
  exact a.not_ge (mul_le_mul j h hm (by positivity))

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (101139/100000)^2:ℝ)^n < (x:ℝ)^2 + 1 := by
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
    (417/100:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 417/100
  let b : ℝ := 17 * (101139/100000)^2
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
end OMA.A274721.Split
