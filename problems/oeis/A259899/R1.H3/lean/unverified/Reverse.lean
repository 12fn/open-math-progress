import Stride
open OMA.S_oeis_a259899
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation _root_.HeightSwitch.Uniform

lemma area0 (s : ℝ) (L d : ℕ) :
    let a := r s L+1
    let b := r s (L+d)
    let c := r s (L+2*d)+1
    ∃ z : ℤ, (z:ℝ) = d*(4*b-3*a-c) - 2*L*(c-2*b+a) := by
  let i : ℤ := 1-first L
  let j : ℤ := -(first (L+d):ℤ)
  let k : ℤ := 1-first (L+2*d)
  refine ⟨(d:ℤ)*(4*j-3*i-k)-2*(L:ℤ)*(k-2*j+i),?_⟩
  dsimp only [r,x,i,j,k]
  push_cast
  ring

lemma area0_bound {L d a b c : ℝ}
    (hl : 0 ≤ L) (hd : huge ≤ d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : (L+d)^2*(a+3*c) < 0.42) (hv : (L+d)^2*b < 0.105) :
    |d*(4*b-3*a-c) - 2*L*(c-2*b+a)| < 1 := by
  have hD : 32 ≤ d := (by norm_num [huge] : (32:ℝ)≤huge).trans hd
  have hp : 0 < d := by linarith
  have hq : 0 < (L+d)^2 := by positivity
  have x := mul_pos hq ha
  have y := mul_pos hq hb
  have z := mul_pos hq hc
  have h₄ : |(L+d)^2*(4*b-3*a-c)| ≤ 8 := by
    rw [abs_le]; constructor <;> linarith only [x,y,z,hu,hv]
  have h₅ : |(L+d)^2*(c-2*b+a)| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith only [x,y,z,hu,hv]
  apply lt_of_mul_lt_mul_left (a := (L+d)^2) _ hq.le
  rw [← abs_of_nonneg hq.le,← abs_mul,abs_of_nonneg hq.le,
    show (L+d)^2*(d*(4*b-3*a-c)-2*L*(c-2*b+a)) =
      d*((L+d)^2*(4*b-3*a-c))-2*L*((L+d)^2*(c-2*b+a)) by ring]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_mul (2*L),abs_of_pos hp,abs_of_nonneg (by linarith : 0 ≤ 2*L)]
  nlinarith only [show 32 ≤ L+d by linarith,mul_le_mul_of_nonneg_left h₄ hp.le,
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*L by linarith)]

lemma first_lower {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {L : ℕ} (hl : 3 ≤ L) : 0.08 < ((L:ℝ)^2+10)*(r (K^2) L+1) := by
  have hh := first_pos hl
  have hh' : width (first L-1) ≤ width (first L) := by unfold width; gcongr; omega
  have ht := (mul_le_mul_of_nonneg_right hh' (sq_nonneg K)).trans (lengths hk hm hl).2
  have h₁ := up_scaled hk hm (by omega : 1 ≤ first L-1)
  have h₂ := mul_le_mul_of_nonneg_left (ends (sq_pos_of_pos hk) hl).2 (width_pos (first L-1)).le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ht (right_positive hk hm hl).le]

lemma curved0 {L d c x y z : ℝ} (hl : huge ≤ L) (hd : huge ≤ d) (hc : 0.08 ≤ c)
    (hx : c-eps L ≤ L^2*x) (hy : (L+d)^2*y ≤ c+eps L)
    (hz : c-eps L ≤ (L+2*d)^2*z) :
    d*(4*y-3*x-z) - 2*L*(z-2*y+x) ≠ 0 := by
  intro h
  have hL := huge_pos.trans_le hl
  have hD := huge_pos.trans_le hd
  have h₁ : d*(L+d) ≤ (L+d)^2-L^2 := by nlinarith [mul_pos hL hD]
  have h₂ : d*(L+d) ≤ (L+2*d)^2-(L+d)^2 := by nlinarith [mul_pos hL hD]
  have hp : 0 < d*(L+d) := by positivity
  have h₃ : ((L+2*d)^2-L^2)*y =
      ((L+2*d)^2-(L+d)^2)*x+((L+d)^2-L^2)*z := by
    linear_combination d*h
  have h₄ := convex (by positivity : 0 < L^2)
    (by linarith only [hp,h₁] : L^2 < (L+d)^2)
    (by linarith only [hp,h₂] : (L+d)^2 < (L+2*d)^2) hx hy hz h₃
  obtain ⟨h₅,h₆⟩ := strong hl hd
  have h₇ := mul_le_mul h₁ h₂ hp.le (hp.le.trans h₁)
  have h₈ : L^2*(L+2*d)^2 ≤ (L+d)^2*(3*(L+d))^2 := by gcongr <;> linarith
  have he : 0 < eps L := by unfold eps; have := Uniform.cpos; positivity
  linarith only [h₄,mul_le_mul (show 0.07 ≤ c-eps L by linarith) h₇
      (mul_pos hp hp).le (by linarith),
    mul_le_mul_of_nonneg_left h₈ he.le,mul_lt_mul_of_pos_right h₆ (show 0 < (L+d)^2 by positivity)]

end
end HeightSwitch.Four
