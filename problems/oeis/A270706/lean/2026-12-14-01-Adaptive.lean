import Pick
namespace A270706.Selective
open Finset Real Filter A270706.Interval
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def e (W D : ℝ) := 4*(9*W/D)^15
lemma e_nn {W D : ℝ} (hw : 0 < W) (hd : 0 < D) : 0 ≤ e W D := by unfold e;positivity

lemma e_base {W N : ℝ} (hw : 2 ≤ W) (hn : 1 ≤ N) : 1 ≤ N*e W (1+log N) := by
  have hn0 : 0 < N := by linarith
  have hl := log_nonneg hn
  have hl' : 0 < 1 + log N := by linarith
  let t := N^((↑(15:ℕ):ℝ)⁻¹)
  have ht := Real.rpow_inv_natCast_pow hn0.le (by decide : (15:ℕ) ≠ 0)
  have ht' : 0 < t := Real.rpow_pos_of_pos hn0 _
  have hle := Real.log_le_sub_one_of_pos ht'
  have htlog : log t = (1/15)*log N := by unfold t; rw [Real.log_rpow hn0]; norm_num
  rw [htlog] at hle
  have h : 1 ≤ t * (9*W/(1+log N)) := by
    rw [←mul_div_assoc,le_div_iff₀ hl']
    nlinarith
  have h1 := one_le_pow₀ h (n := 15)
  rw [mul_pow,show t^15=N from ht] at h1
  unfold e
  linarith

lemma e_shift {w D d : ℝ} (hw : 0 < w) (hd : 0 ≤ d) (hL : 9*d < D) :
    e w (D-d) ≤ 6*e w D := by
  have hL0 : 0 < D := by linarith
  have hld : 0 < D-d := by linarith
  have h1 := pow_le_pow_left₀ hL0.le (show D ≤ 9/8*(D-d) by linarith) 15
  rw [mul_pow] at h1
  have hh : D^15 ≤ 6*(D-d)^15 := h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  rw [e,e,div_pow,div_pow,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*(9*w)^15) using 1 <;> ring

lemma first_growth {l : ℝ} (hl : 0 < l) {q : ℕ}
    (hq : 0 < q) (hi : Inert q) (hx : log q ≤ l/25) :
    1+48/(25*(q:ℝ)) ≤ (1+w l q)/(1-w l q) := by
  have h : 0 < 1-w l q := by simpa [Interval.V] using V_pos hl (s := {q}) (by simpa using hi)
  have h1 : 24/25 ≤ taper l q := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [neg_div]
    linarith [(div_le_iff₀ hl).mpr (show log q ≤ (1/25)*l by linarith)]
  have h2 : 48/(25*(q:ℝ)) ≤ 2*w l q := by
    rw [w]
    field_simp
    linarith
  rw [le_div_iff₀ h]
  nlinarith [w_nn l q,mul_nonneg (by positivity : 0 ≤ 48/(25*(q:ℝ))) (w_nn l q)]

lemma grow_algebra {p : ℝ} (hp : 7 ≤ p) :
    1+24/p ≤ (1-4/p)*(1+48/(25*p))^15 := by
  have hp0 : 0 < p := by linarith
  have h1 := one_add_mul_le_pow (a := 48/(25*p)) (by
    have : (0:ℝ)<48/(25*p) := by positivity
    linarith) 5
  rw [show 15 = 5*3 by decide,pow_mul]
  have h2 : 0 ≤ 1-4/p := by field_simp;linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h1 3) h2)
  norm_num
  field_simp
  apply sub_nonneg.mp
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hp
  ring_nf
  positivity


lemma W_min {l : ℝ} (hl : 0 < l) (b : ℕ) : 2 ≤ W l b := by
  have h1 : level l 0 = 1 := by
    have he : headSet 0 = ∅ := by
      ext p
      rw [head_iff]
      simp [Inert];omega
    simp [level,he,U,Interval.V]
  unfold W
  linarith [level_mono hl (Nat.zero_le b)]

lemma e_mono {l D : ℝ} (hl : 0 < l) (hd : 0 < D) :
    Monotone (fun b => e (W l b) D) := by
  intro i j h
  have h1 := level_mono hl h
  have h2 := level_pos hl i
  dsimp only [e,W]
  gcongr

lemma e_grow {l D : ℝ} (hl : 0 < l) (hd : 0 < D) {p : ℕ} (hp : Inert (p+1))
    (h : log (↑(p+1:ℕ):ℝ) ≤ l/25) :
    (1+48/(25*(↑(p+1:ℕ):ℝ)))^15 * e (W l p) D ≤ e (W l (p+1)) D := by
  have h0 := W_pos hl p
  have h1 : (1+48/(25*(↑(p+1:ℕ):ℝ)))*W l p ≤ W l (p+1) := by
    unfold W
    rw [level_step hp,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (first_growth hl hp.1.pos hp h) (level_pos hl p).le) (by norm_num)
  unfold e
  rw [mul_left_comm _ (4:ℝ),←mul_pow,←mul_div_assoc,mul_left_comm _ (9:ℝ)]
  gcongr

lemma factor {p t f F : ℝ} (hp : 7 ≤ p) (ht : 0 ≤ t) (htp : t*p ≤ 4)
    (hf : 0 ≤ f) (hF : (1+48/(25*p))^15*f ≤ F) :
    (1+6*t)*f ≤ (1-t)*F ∧ (4 ≤ F → 1+f ≤ (1-t)*(1+F)) := by
  have ht7 : 7*t ≤ 4 := by nlinarith
  have ht1 : 0 < 1-t := by linarith
  have hp0 : 0 < p := by linarith
  have ht' : t ≤ 4/p := (le_div_iff₀ hp0).mpr htp
  have h : 1+6*t ≤ (1-t)*(1+48/(25*p))^15 := by
    apply le_trans _ ((grow_algebra hp).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ht' _) (by positivity)))
    field_simp;linarith
  have h1 := (mul_le_mul_of_nonneg_right h hf).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hF ht1.le :
      (1-t)*(1+48/(25*p))^15*f ≤ (1-t)*F)
  refine ⟨h1,fun h4 => ?_⟩
  by_cases hh : 1 ≤ 6*f
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h4 ht1.le]

lemma long {a b T p f F : ℝ} (s : Finset ℕ) (g : ℕ → ℝ)
    (hT : 0 ≤ T) (hb : |b-T| ≤ T*f)
    (hg : ∀ i ∈ s, |g i - T/p| ≤ T/p*(6*f))
    (ha : a + ∑ j ∈ s, g j = b)
    (he : (1+6*((s.card:ℝ)/p))*f ≤ (1-(s.card:ℝ)/p)*F) :
    |a - T*(1-(s.card:ℝ)/p)| ≤ T*(1-(s.card:ℝ)/p)*F := by
  have h : |∑ i ∈ s, (g i-T/p)| ≤ (s.card:ℝ)*(T/p*(6*f)) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa [nsmul_eq_mul] using sum_le_sum hg
  have h1 : a - T*(1-(s.card:ℝ)/p) = b-T-∑ i ∈ s, (g i-T/p) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←ha]
    ring
  rw [h1]
  refine (abs_sub ..).trans ((add_le_add hb h).trans ?_)
  convert mul_le_mul_of_nonneg_left he hT using 1 <;> ring

end
end A270706.Selective
