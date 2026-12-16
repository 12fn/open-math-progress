import DBlocks
open Real Finset OMA.S_oeis_a259899
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds

set_option exponentiation.threshold 400 in
lemma cost : (2:ℝ)*32^114*Nat.factorial 115*27 ≤ (10^185)^2 := by
  exact_mod_cast (show 2*32^114*Nat.factorial 115*27 ≤ (10^185)^2 by decide +kernel)

lemma decay {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
    2*((j:ℝ)+1)^2 * bound s (j+1) ≤ (10^185:ℝ)^2*(1/2)^(j+1) := by
  let a := (j:ℝ)+1
  have ha : 1 ≤ a := by unfold a; simp
  have he : exp s ≤ 27 := by
    refine (exp_le_exp.mpr hs).trans ?_
    have h := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 3
    rwa [← exp_nat_mul, Nat.cast_ofNat, mul_one,show (3:ℝ)^3=27 by norm_num] at h
  have hf : exp (s-(3/2)*a^2) ≤ 27*(1/2)^(j+1) := by
    have h₁ : exp (-a) ≤ (1/2)^(j+1) := by
      rw [show -a = (↑(j+1:ℕ):ℝ)*(-1) by unfold a; push_cast; ring,exp_nat_mul]
      apply pow_le_pow_left₀ (exp_pos _).le
      rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp 1]
    refine le_trans ?_ (mul_le_mul he h₁ (exp_pos _).le (by norm_num))
    rw [← exp_add,exp_le_exp]
    nlinarith
  have hg := Real.pow_div_factorial_le_exp _ (sq_nonneg a) 115
  rw [div_le_iff₀ (by positivity)] at hg
  calc
    _ = 2*32^114*(a^2)^115*exp (s-5/2*a^2) := by
      change 2*a^2 * bound s a = _
      unfold bound base sharpWeight
      rw [← exp_sub,show -(5/2*a^2) - -s = s-5/2*a^2 by ring]
      rw [mul_pow, pow_succ (a^2) 114]; ac_rfl
    _ ≤ 2*32^114*(exp (a^2)*Nat.factorial 115)*exp (s-5/2*a^2) := by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) (exp_pos _).le
    _ = 2*32^114*Nat.factorial 115*exp (s-3/2*a^2) := by
      rw [show s-3/2*a^2 = a^2+(s-5/2*a^2) by ring, exp_add]
      ring
    _ ≤ 2*32^114*Nat.factorial 115*(27*(1/2)^(j+1)) := by exact mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; gcongr; exact cost

lemma compare {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h N H : ℕ} (h₁ : State (K^2) n h) (h₂ : State (K^2) N H) (hn : n ≤ N) :
    width n * |adjustment (K^2) n h - adjustment (K^2) N H| ≤ (10^185:ℝ)^2 := by
  have he := ((measured_sum hk hm h₁.lo h₁.hi).sub
    (measured_sum hk hm h₂.lo h₂.hi)).mul_left (width n)
  have hg := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left ((10^185)^2/2)
  have hh (j : ℕ) :
      |width n * (measured (K^2) n h j-measured (K^2) N H j)| ≤
        (10^185:ℝ)^2/2*(1/2)^j := by
    rw [abs_mul,abs_of_pos (width_pos _)]
    refine (compare_block h₁ h₂ hn j).trans ((decay h₁.sharp.sr j).trans_eq ?_)
    rw [pow_succ]
    ring
  have hl := hasSum_le (fun j => (abs_le.mp (hh j)).1) hg.neg he
  have hr := hasSum_le (fun j => (abs_le.mp (hh j)).2) he hg
  rw [← abs_of_pos (width_pos n), ← abs_mul,abs_le]
  constructor <;> linarith only [hl,hr]

end
end HeightSwitch.Uniform
