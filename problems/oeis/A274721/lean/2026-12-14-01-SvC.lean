import SvB
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

variable {a b c f : ℂ} {l r : ℝ}

theorem mixed (hf : Frame a b c f l r) (z : ℂ) :
    (conj a+conj b*z)*b+(conj c+conj f*z)*f = r*z ∧
    (conj a+conj b*z)*a+(conj c+conj f*z)*c = l := by
  rcases hf with ⟨h₁,h₂,h₃⟩
  have g := congrArg (starRingEnd ℂ) h₃
  simp only [map_add,map_mul,map_zero,starRingEnd_self_apply] at g
  constructor
  · linear_combination h₃ + z * h₂
  · linear_combination h₁ + z * g

theorem ortho_frame (hf : Frame a b c f l r) (hh : h ≤ N) :
    ∑ e ∈ Finset.range (N+1), (N.choose e : ℝ) * ‖(block N e a b c f).coeff h‖^2 =
      (N.choose h:ℝ)*r^h*l^(N-h) := by
  have ha : ∑ e ∈ Finset.range (N+1),
      C ((N.choose e:ℂ)*(block N e a b c f).coeff h) *
        (block N e a b c f).map (starRingEnd ℂ) =
      C ((N.choose h:ℂ)*r^h*l^(N-h)) * X^h := by
    apply Polynomial.funext
    intro z
    rw [eval_finsetSum]
    have t := weighted N h a b c f (conj a+conj b*z) (conj c+conj f*z)
    rw [(mixed hf z).1,(mixed hf z).2,mul_pow] at t
    simp [Rotation.block,lin] at t ⊢
    convert t using 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · ring
  have ht := congrArg (fun p : ℂ[X] => p.coeff h) ha
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,if_true,mul_one,coeff_map] at ht
  apply Complex.ofReal_injective
  push_cast
  refine Eq.trans ?_ ht
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]

theorem frame_bound (hf : Frame a b c f l r) (hi : i ≤ N) (hh : h ≤ N) :
    (W N i * ‖(block N i a b c f).coeff h‖)^2 ≤ W N h ^ 2 * r^h * l^(N-h) := by
  rw [mul_pow,ws,ws,← ortho_frame hf hh]
  exact Finset.single_le_sum (f:=fun i => (N.choose i:ℝ)*‖(block N i a b c f).coeff h‖^2)
    (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))

def cap (N d h : ℕ) : ℝ := Real.sqrt 2 ^ (N-2*min h d)

theorem cap_pos (N d h : ℕ) : 0 < cap N d h := by unfold cap; positivity

theorem frame_up (hf : Frame a b c f l (↑(l⁻¹):ℂ)) (hl : 1 ≤ l ∧ l ≤ 2)
    (hi : i ≤ N) (hh : h ≤ N) (hd : 2*d ≤ N) :
    W N i * ‖(block N i a b c f).coeff h‖ ≤ W N h * cap N d h := by
  have hl0 := zero_lt_one.trans_le hl.1
  have q := min_le_left h d
  have u := min_le_right h d
  have wh := wp hh
  apply le_of_sq_le_sq _ (mul_nonneg wh.le (cap_pos _ _ _).le)
  refine (frame_bound (l:=l) (r:=l⁻¹) hf hi hh).trans ?_
  rw [mul_pow,cap,← pow_mul,Nat.mul_comm _ 2,pow_mul,Real.sq_sqrt (by norm_num),
    mul_assoc,inv_pow,inv_mul_eq_div]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  have y : l^(N-h) ≤ 2^(N-2*min h d)*l^h := by
    calc
      _ ≤ l^(N-2*min h d+h) := pow_le_pow_right₀ hl.1 (by omega)
      _ ≤ _ := by rw [pow_add]; gcongr; exact hl.2
  exact y

end
end OMA.A274721.Split
