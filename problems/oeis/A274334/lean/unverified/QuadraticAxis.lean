import Affine

namespace FourPositiveCubes

theorem quadratic_primary_rigidity (u v : Fin 3 → ℝ) (b c D : ℝ)
    (h : ∀ t : ℝ, (t^2+D)^3=(t^2+b*t+c)^3+∑ i, (u i*t+v i)^3) :
    b=0 ∧ c=D := by
  have h0 := h 0
  have h1 := h 1
  have hn1 := h (-1)
  have h2 := h 2
  have hn2 := h (-2)
  have h3 := h 3
  have hn3 := h (-3)
  simp only [sum_affine_cube] at h0 h1 hn1 h2 hn2 h3 hn3
  have hb : b=0 := by
    linear_combination -(h3-hn3-4*(h2-hn2)+5*(h1-hn1))/720
  refine ⟨hb, ?_⟩
  rw [hb] at h0 h1 hn1 h2 hn2
  linear_combination -(h2+hn2-4*(h1+hn1)+6*h0)/72

theorem no_monic_quadratic_with_three_affine (u v : Fin 3 → ℝ) (b c D T : ℝ)
    (hpos : ∀ i, 0<u i*T+v i) :
    ¬ (∀ t : ℝ, (t^2+D)^3=(t^2+b*t+c)^3+∑ i, (u i*t+v i)^3) := by
  intro h
  obtain ⟨rfl,rfl⟩ := quadratic_primary_rigidity u v b c D h
  have hT := h T
  have hs : 0 < ∑ i, (u i*T+v i)^3 := by
    apply Finset.sum_pos
    · intro i _
      exact pow_pos (hpos i) _
    · exact Finset.univ_nonempty
  simp only [zero_mul, add_zero] at hT
  linarith

theorem norm_three_identity (u v : ℤ) :
    (u^2+3*v^2)^3=(u^2-21*v^2)^3+(u^2-12*u*v+39*v^2)^3+
      (-u^2+12*u*v-15*v^2)^3+(12*u*v-36*v^2)^3 := by ring

theorem norm_three_sector (b t : ℕ) (hb : 0<b) (ht : t≤b) :
    IsTerm (t^2+10*t*b+28*b^2) := by
  refine ⟨t^2+10*b*t+4*b^2, t^2+4*b^2-2*b*t,
    20*b^2+2*b*t-t^2, 24*b^2+12*b*t, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · have hb2 : 0<b^2 := pow_pos hb _
    have hbt : b*t≤b*b := Nat.mul_le_mul_left b ht
    have : 2*b*t<t^2+4*b^2 := by nlinarith
    omega
  · have hb2 : 0<b^2 := pow_pos hb _
    have ht2 := Nat.pow_le_pow_left ht 2
    have : t^2<20*b^2+2*b*t := by nlinarith
    omega
  · positivity
  · have hbt : b*t≤b*b := Nat.mul_le_mul_left b ht
    have ht2 := Nat.pow_le_pow_left ht 2
    have hsub1 : 2*b*t≤t^2+4*b^2 := by nlinarith
    have hsub2 : t^2≤20*b^2+2*b*t := by nlinarith
    zify
    rw [Nat.cast_sub hsub1, Nat.cast_sub hsub2]
    push_cast
    ring


theorem constant_coefficient_residual (h j : ℤ) :
    let D := 21*h^2+18*h*j+3*j^2
    (D-6*h^2)^3+(3*(h^2+j^2))^3+(3*(h^2-j^2))^3+(6*h*j)^3-D^3 =
      -216*h^3*(2*j+3*h)^3 := by dsimp; ring

theorem pell_extension_constant_obstruction (h j D : ℤ) (hh : h≠0)
    (hD : D=21*h^2+18*h*j+3*j^2)
    (hc : (D-6*h^2)^3+(3*(h^2+j^2))^3+(3*(h^2-j^2))^3+(6*h*j)^3=D^3) :
    2*j+3*h=0 := by
  have he := constant_coefficient_residual h j
  dsimp only at he
  rw [← hD, hc, sub_self] at he
  have hmul : h^3*(2*j+3*h)^3=0 := by nlinarith [he]
  have hz : (2*j+3*h)^3=0 := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hh)
  exact eq_zero_of_pow_eq_zero hz

end FourPositiveCubes
