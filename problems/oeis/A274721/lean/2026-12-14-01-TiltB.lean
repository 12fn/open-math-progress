import TiltA
namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
structure Factors (N d : ℕ) where
  U : Fin (N+1) → Fin (N+1) → ℂ
  V : Fin (N+1) → ℕ → ℂ
  ub : ∀ i j, W N i.val * ‖U i j‖ ≤ W N j.val * cap N d j.val / ((91/τ)^i.val*τ^N)
  vb : ∀ j h, h ≤ N → W N j.val * ‖V j h‖ ≤ W N h * (91*τ)^h
  identity : ∀ (i : Fin (N+1)) h, (T N i.val ((1+A₀)/2) ((1-A₀)/2)).coeff h = ∑ j, U i j * V j h

theorem exists_factors (hd : 2*d ≤ N) : Nonempty (Factors N d) := by
  let a := (1+A₀)/2
  let b := (1-A₀)/2
  have ua : ‖a‖^2+‖b‖^2=1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,← cn,← cn,Complex.ofReal_one]
    have x : conj A₀ * A₀ = 1 := by rw [cn,unit_a,one_pow,Complex.ofReal_one]
    simp [a,b,div_eq_mul_inv,map_ofNat]
    linear_combination x / 2
  have e : ‖91*b*(b/91)-(a/(τ:ℂ))*((τ:ℂ)*a)‖ = 1 := by
    rw [show 91*b*(b/91)-(a/(τ:ℂ))*((τ:ℂ)*a) = -A₀ by
      have := τ_ne
      unfold a b
      field_simp
      ring,norm_neg,unit_a]
  obtain ⟨y,t⟩ := shear ua a_bounds.2.2
  obtain ⟨L,u,w,hL,hu,hf⟩ := svd _ _ _ _ e y t
  have tp := τ_pos
  let X (i : Fin (N+1)) := Rotation.block N i.val
    (91*b*u+(a/(τ:ℂ))*w) (-(91*b)*conj w+(a/(τ:ℂ))*conj u)
    ((τ:ℂ)*a*u+b/91*w) (-((τ:ℂ)*a)*conj w+b/91*conj u)
  let Y (j : Fin (N+1)) := Rotation.block N j.val (-w) u (conj u) (conj w)
  refine ⟨⟨fun i j => (X i).coeff j.val / (((91:ℂ)/(τ:ℂ))^i.val*(τ:ℂ)^N),fun j h => (Y j).coeff h * (91*(τ:ℂ))^h,
    ?_,?_,?_⟩⟩
  · intro i j
    rw [norm_div,norm_mul,norm_pow,norm_pow,norm_div,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos τ_pos,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (frame_up hf hL (by omega) (by omega) hd) (by positivity)
  · intro j h hh
    have hf' : Frame (-w) u (conj u) (conj w) 1 1 := by
      simp only [Frame,map_neg,starRingEnd_self_apply]
      refine ⟨?_,?_,?_⟩
      · linear_combination hu
      · linear_combination hu
      · ring
    have g := frame_bound (l:=1) (r:=1) (by simpa using hf') (show j.val ≤ N by omega) hh
    simp only [one_pow,mul_one] at g
    rw [norm_mul,norm_pow,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos τ_pos,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_sq_le_sq g (wp hh).le) (by positivity)
  · intro i h
    change (T N i.val a b).coeff h = _
    have tn := τ_ne
    have rn := div_ne_zero (by norm_num : (91:ℂ) ≠ 0) tn
    apply mul_left_cancel₀ (show ((91:ℂ)/(τ:ℂ))^i.val * (τ:ℂ)^N ≠ 0 from
      mul_ne_zero (pow_ne_zero _ rn) (pow_ne_zero _ tn))
    rw [scaling _ _ _ (by omega),product_formula hu _ _ _ _ (by omega),Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (X i).coeff j.val * (Y j).coeff h * (91*(τ:ℂ))^h = _
    field_simp

theorem action {E : ℕ} (g : Factors N d) (he : E ≤ N) (h : ℕ) :
    A₀^E * (Rotation.P N E).coeff h =
      ∑ j, (∑ i : Fin (N+1), (Rotation.P N E).coeff i.val * g.U i j) * g.V j h := by
  rw [transfer he _ _ a_bounds.2.1,
    ← Fin.sum_univ_eq_sum_range (fun i => (Rotation.P N E).coeff i *
      (T N i ((1+A₀)/2) ((1-A₀)/2)).coeff h)]
  simp only [g.identity,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm


end
end OMA.A274721.Tilt
