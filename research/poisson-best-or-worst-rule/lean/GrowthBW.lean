import CoreBW
namespace BW
set_option maxHeartbeats 900000

lemma bern2 (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    1 + n*a + n*((n:ℝ)-1)*a^2/2 ≤ (1+a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ n]
    push_cast
    have hn : 0 ≤ (n:ℝ)*(n-1) := by
      cases n with
      | zero => simp
      | succ n => push_cast; rw [add_sub_cancel_right]; positivity
    linarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+a by positivity),
      mul_nonneg hn (pow_nonneg ha 3)]

lemma growStep {l : ℕ} (hl : 28 ≤ l) :
    (12/5:ℝ)*(2*l)^l ≤ (2*((l:ℝ)+1))^l := by
  have h : (28:ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 < (l:ℝ) := by linarith
  have hh : (12/5:ℝ) ≤ (1+(1:ℝ)/l)^l := by
    apply le_trans _ (bern2 _ (by positivity) l)
    field_simp
    linarith
  rw [show (2:ℝ)*(l+1)=(1+1/(l:ℝ))*(2*l) by field_simp, mul_pow (1+1/(l:ℝ))]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

lemma growth {l : ℕ} (hl : 28 ≤ l) :
    4*(l:ℝ)^2*(↑(2*l).factorial:ℝ) < (2*(l:ℝ))^l*l.factorial := by
  induction l,hl using Nat.le_induction with
  | base =>
    exact_mod_cast (show 4*28^2*(2*28).factorial < (2*28)^28*Nat.factorial 28 by decide +kernel)
  | succ n hn ih =>
    have h : (28:ℝ) ≤ n := by exact_mod_cast hn
    have hn' : (0:ℝ) < n := by linarith
    rw [show 2*(n+1)=2*n+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ (2*n),
      Nat.factorial_succ n, pow_succ _ n]
    push_cast
    have h1 : (2*(n:ℝ)+1)*(n+1) ≤ (12/5:ℝ)*n^2 := by nlinarith
    have h2 : (4:ℝ)*(n+1)^2*((2*n+1+1)*((2*n+1)*(↑(2*n).factorial:ℝ))) ≤
        (12/5:ℝ)*(4*(n:ℝ)^2*(↑(2*n).factorial:ℝ))*(2*(n+1)^2) := by
      linarith only [mul_le_mul_of_nonneg_right h1 (by positivity :
        (0:ℝ) ≤ 8*(n+1)^2*(↑(2*n).factorial:ℝ))]
    refine lt_of_le_of_lt h2 ?_
    have h3 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ih
      (by norm_num : (0:ℝ)<12/5)) (by positivity : (0:ℝ) < 2*(n+1)^2)
    refine h3.trans_le ?_
    linarith only [mul_le_mul_of_nonneg_right (growStep hn) (by positivity :
      (0:ℝ) ≤ 2*(n+1)^2*n.factorial)]

lemma boundary {l : ℕ} (hl : 28 ≤ l) :
    let x := 2*(l:ℝ)+1
    ((l:ℝ)+2)*b x l < (4/(2*(l:ℝ)-2))*b x (2*l) := by
  have h : (28:ℝ) ≤ l := by exact_mod_cast hl
  have hp : (0:ℝ) < l := by linarith
  have ha : (0:ℝ) < l-1 := by linarith
  have hc : (0:ℝ) < 2*l-1 := by linarith
  have hd : (0:ℝ) < 2*l-2 := by linarith
  have hg := (growth hl).trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : 2*(l:ℝ) ≤ 2*l+1) l) (by positivity))
  dsimp only [b]
  rw [two_mul l, pow_add]
  push_cast
  have he : (0:ℝ) < l+l := by positivity
  have hf : (0:ℝ) < l+l-1 := by linarith
  rw [← two_mul l, ← two_mul (l:ℝ)]
  field_simp
  rw [lt_div_iff₀ (by linarith)]
  ring_nf at hg ⊢
  linarith only [hg, mul_pos (by nlinarith : (0:ℝ) <
    4*(l:ℝ)^2 - (l+2)*(2*l-1)) (show (0:ℝ) < (↑(l*2).factorial:ℝ) by positivity)]
