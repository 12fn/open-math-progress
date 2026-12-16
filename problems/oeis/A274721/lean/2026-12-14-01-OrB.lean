import OrA
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

def T (N i : ℕ) (a b : ℂ) := block N i b a a b

theorem reciprocal (hi : i ≤ N) (a b : ℂ) (h : ℕ) :
    (N.choose i:ℂ)*(T N i a b).coeff h =
    (N.choose h:ℂ)*(T N h a b).coeff i := by
  have key : ∑ j ∈ Finset.range (N+1), C ((N.choose j:ℂ)*(T N j a b).coeff h) * X^j =
      C (N.choose h:ℂ) * T N h a b := by
    apply Polynomial.funext
    intro z
    rw [eval_finsetSum]
    simp only [eval_mul,eval_C,eval_pow,eval_X]
    have g := weighted N h b a a b z 1
    simp only [one_pow,mul_one,one_mul] at g
    rw [T,block,lin,lin]
    simp only [eval_mul,eval_pow,eval_add,eval_X,eval_C]
    rw [show b+a*z=z*a+b by ring,show a+b*z=z*b+a by ring,← mul_assoc,← g]
    apply Finset.sum_congr rfl
    intro j _
    unfold T
    ring
  have u := congrArg (fun p : ℂ[X] => p.coeff i) key
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow] at u
  simpa [Finset.sum_ite_eq',hi,Nat.lt_succ_of_le hi] using u

theorem append_lin {y M : ℝ} (hy : 0 ≤ y) (p : ℂ[X])
    (hp : ∀ h, ‖p.coeff h‖ * y^h ≤ M) (a b : ℂ) (h : ℕ) :
    ‖(lin a b * p).coeff h‖ * y^h ≤ (‖a‖+‖b‖*y)*M := by
  rw [lin,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity))
  rw [norm_mul,norm_mul,add_mul,add_mul,mul_assoc ‖a‖]
  apply add_le_add (mul_le_mul_of_nonneg_left (hp h) (norm_nonneg _))
  cases h with
  | zero =>
    have hm := hp 0
    rw [pow_zero,mul_one] at hm
    simp only [coeff_X_mul_zero,norm_zero,mul_zero,zero_mul]
    exact mul_nonneg (by positivity) ((norm_nonneg _).trans hm)
  | succ h =>
    rw [coeff_X_mul,pow_succ]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (hp h) (show 0 ≤ ‖b‖*y by positivity))

theorem append_many {y M : ℝ} (hy : 0 ≤ y) (p : ℂ[X])
    (hp : ∀ h, ‖p.coeff h‖ * y^h ≤ M) (a b : ℂ) (m h : ℕ) :
    ‖((lin a b)^m * p).coeff h‖ * y^h ≤ (‖a‖+‖b‖*y)^m*M := by
  induction m generalizing h with
  | zero => simpa using hp h
  | succ m ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact append_lin hy _ ih a b h

theorem row_norm (N i h : ℕ) (a b : ℂ) {y : ℝ} (hy : 0 ≤ y) :
    ‖(T N i a b).coeff h‖ * y^h ≤ (‖b‖+‖a‖*y)^i * (‖a‖+‖b‖*y)^(N-i) := by
  have hu (l : ℕ) : ‖(1:ℂ[X]).coeff l‖ * y^l ≤ 1 := by
    by_cases hl : l=0 <;> simp [coeff_one,hl]
  have hv := append_many hy 1 hu a b (N-i)
  simp only [mul_one] at hv
  exact append_many hy _ hv b a i h

def q : ℝ := 77/100
def p : ℝ := 13/10
theorem qpos : 0 < q := by unfold q; norm_num
theorem ppos : 0 < p := by unfold p; norm_num

theorem forward {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1/136)
    (hi : i ≤ N) (h : ℕ) :
    ‖(T N i a b).coeff h‖ * (q/72)^h ≤ (1001/1000:ℝ)^N * (p/72)^i := by
  have hq := qpos
  have hp := ppos
  apply (row_norm _ _ _ _ _ (by positivity)).trans
  calc
    _ ≤ ((1001/1000)*(p/72))^i * ((1001/1000):ℝ)^(N-i) := by
      gcongr
      · unfold q p; linarith
      · unfold q; linarith
    _ = _ := by rw [mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le hi]

theorem backward {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1/136)
    (hh : h ≤ N) (i : ℕ) :
    ‖(T N h a b).coeff i‖ * (72*p)^i ≤ (1698/1000:ℝ)^N * (72*q)^h := by
  have hq := qpos
  have hp := ppos
  apply (row_norm _ _ _ _ _ (by positivity)).trans
  calc
    _ ≤ ((1698/1000)*(72*q))^h * ((1698/1000):ℝ)^(N-h) := by
      gcongr
      · unfold q p; linarith
      · unfold p; linarith
    _ = _ := by rw [mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le hh]

end
end OMA.A274721.Rotation
