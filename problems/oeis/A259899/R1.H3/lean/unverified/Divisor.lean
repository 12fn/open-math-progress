import Integral
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation _root_.HeightSwitch.Uniform

lemma integral_multiple (s : ℝ) (L d g : ℕ) (gl : g ∣ L) (gd : g ∣ d) :
    let a := r s (L+d)+1
    let b := r s (L+2*d)
    let c := r s (L+3*d)+1
    ∃ z : ℤ, (g:ℝ)*z = d*(4*b-3*a-c) - 2*(L+d:ℝ)*(c-2*b+a) := by
  let i : ℤ := 1-first (L+d)
  let j : ℤ := -(first (L+2*d):ℤ)
  let k : ℤ := 1-first (L+3*d)
  obtain ⟨l,hl⟩ := gl
  obtain ⟨t,ht⟩ := gd
  refine ⟨(t:ℤ)*(4*j-3*i-k)-2*((l:ℤ)+t)*(k-2*j+i),?_⟩
  subst L d
  dsimp only [r,x,i,j,k]
  push_cast
  ring

lemma multiple_bound {L d g u a b c : ℝ}
    (hl : huge ≤ L) (hd : 0 ≤ d) (hg : 1 ≤ g) (hd' : 32*d ≤ g*L^2)
    (hu : L^2*u < 0.105) (hb : L^2*b < 0.105)
    (ha : 0 < a) (hc : 0 < c) (ht : 3*a+c ≤ u+3*b) :
    |d*(4*b-3*a-c) - 2*(L+d)*(c-2*b+a)| < g := by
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
  have hh : 32*L ≤ g*L^2 := by
    have hf := mul_le_mul_of_nonneg_left hL (show 0 ≤ L by linarith)
    linarith only [hf,le_mul_of_one_le_left (sq_nonneg L) hg]
  linarith only [hd',hh,hL,mul_le_mul_of_nonneg_left h₄ hd,
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*(L+d) by linarith)]

theorem common_step (L d g : ℕ) (hg : 1 ≤ g) (gl : g ∣ L) (gd : g ∣ d) (hl : 3 ≤ L) (hd : 32*d ≤ g*L^2) :
    third L d ≤ 3 := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  by_contra! hh
  obtain ⟨he,ht⟩ := ordered hk hm hl (by omega : 4 ≤ third L d)
  obtain ⟨h₁,h₂⟩ := forward_order hk hm hl (by omega) he.le
  obtain ⟨hL,hD⟩ := size h₁ h₂
  have hu : (L:ℝ)^2 * r (K^2) (L+2*d) < 0.105 := by
    rcases le_total 0 (r (K^2) (L+2*d)) with h|h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr; omega) h)
        (left_small hk hm (by omega : 3 ≤ L+2*d))
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans_lt (by norm_num)
  have ha := multiple_bound hL (Nat.cast_nonneg (α := ℝ) d) (by exact_mod_cast hg : (1:ℝ) ≤ g) (by exact_mod_cast hd)
    (left_small hk hm hl) hu (right_positive hk hm (by omega : 3 ≤ L+d))
    (right_positive hk hm (by omega : 3 ≤ L+3*d)) ht
  obtain ⟨z,hz⟩ := integral_multiple (K^2) L d g gl gd
  rw [← hz] at ha
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g)] at ha
  have hp : (0:ℝ) < g := by exact_mod_cast hg
  have ht' : |(z:ℝ)| < 1 := lt_of_mul_lt_mul_left (by rwa [mul_one]) hp.le
  have hb : |z| < 1 := by exact_mod_cast ht'
  rw [abs_lt] at hb
  have hf : z = 0 := by omega
  rw [hf,Int.cast_zero,mul_zero] at hz
  obtain ⟨c,hc⟩ := common hk hm
  have hx := (transport hk hm hl (by omega : L ≤ L+d) hc).2
  have hy := (transport hk hm hl (by omega : L ≤ L+2*d) hc).1
  have h₃ := (transport hk hm hl (by omega : L ≤ L+3*d) hc).2
  push_cast at hx hy h₃
  exact curved hL hD hc.1 hx hy h₃ hz.symm


theorem cubic {L t : ℕ} (hl : 3 ≤ L) (ht : 32*t ≤ L^2) : third L (t*L) ≤ 3 :=
  common_step L (t*L) L (by omega) dvd_rfl (dvd_mul_left L t) hl
    (by linarith only [Nat.mul_le_mul_left L ht])

end
end HeightSwitch.Four
