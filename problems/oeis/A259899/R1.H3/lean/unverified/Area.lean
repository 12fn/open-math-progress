import Curved
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation

lemma integer_area (s : ℝ) (L d : ℕ) :
    let a := r s (L+d)+1
    let b := r s (L+2*d)
    let c := r s (L+3*d)+1
    ∃ z : ℤ, (z:ℝ) = d*(4*b-3*a-c) - 2*(L+d:ℝ)*(c-2*b+a) := by
  let i : ℤ := 1-first (L+d)
  let j : ℤ := -(first (L+2*d):ℤ)
  let k : ℤ := 1-first (L+3*d)
  refine ⟨(d:ℤ)*(4*j-3*i-k)-2*((L:ℤ)+d)*(k-2*j+i),?_⟩
  dsimp only [r,x,i,j,k]
  push_cast
  ring

lemma identity (s : ℝ) (L d : ℕ) :
    (third L d : ℝ) = r s L - 3*r s (L+d)+3*r s (L+2*d)-r s (L+3*d) := by
  unfold third r x
  push_cast
  ring

lemma small_area {L d u a b c : ℝ}
    (hl : huge ≤ L) (hd : 0 ≤ d) (hd' : 32*d ≤ L^2)
    (hu : L^2*u < 0.105) (hb : L^2*b < 0.105)
    (ha : 0 < a) (hc : 0 < c) (ht : 3*a+c ≤ u+3*b) :
    |d*(4*b-3*a-c) - 2*(L+d)*(c-2*b+a)| < 1 := by
  have hL : 32 ≤ L := (by norm_num [huge] : (32:ℝ) ≤ huge).trans hl
  have h₁ := mul_le_mul_of_nonneg_left ht (sq_nonneg L)
  have h₂ := mul_pos (show 0 < L^2 by have : 0 < L := (by linarith); positivity) ha
  have h₃ := mul_pos (show 0 < L^2 by have : 0 < L := (by linarith); positivity) hc
  have h₄ : |L^2*(4*b-3*a-c)| ≤ 8 := by
    rw [abs_le]; constructor <;> linarith only [hu,hb,h₁,h₂,h₃]
  have h₅ : |L^2*(c-2*b+a)| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith only [hu,hb,h₁,h₂,h₃]
  apply lt_of_mul_lt_mul_left (a := L^2) _ (sq_nonneg _)
  rw [← abs_of_nonneg (sq_nonneg L),← abs_mul,abs_of_nonneg (sq_nonneg L),
    show L^2*(d*(4*b-3*a-c)-2*(L+d)*(c-2*b+a)) =
      d*(L^2*(4*b-3*a-c))-2*(L+d)*(L^2*(c-2*b+a)) by ring]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_mul (2*(L+d)),abs_of_nonneg hd,abs_of_nonneg (by linarith : 0 ≤ 2*(L+d))]
  nlinarith only [hd',hL,mul_le_mul_of_nonneg_left h₄ hd,
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*(L+d) by linarith)]

set_option exponentiation.threshold 2100 in
lemma size {L d : ℕ} (h : 10^2048 ≤ L) (ht : L+Dual.D < L+3*d) :
    huge ≤ (L:ℝ) ∧ huge ≤ (d:ℝ) := by
  have h₁ : 10^500 ≤ (10:ℕ)^2048 := Nat.pow_le_pow_right (by decide) (by decide)
  have h₂ : 3*10^500 ≤ Dual.D := by unfold Dual.D; rw [← pow_mul]; norm_num
  have hb : 10^500 ≤ d := by omega
  unfold huge
  rw [← pow_mul]
  exact ⟨by exact_mod_cast h₁.trans h,by exact_mod_cast hb⟩

end
end HeightSwitch.Four
