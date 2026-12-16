import SvD
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

structure Factors (N d : ℕ) where
  U : Fin (N+1) → Fin (N+1) → ℂ
  V : Fin (N+1) → ℕ → ℂ
  ub : ∀ i j, W N i.val * ‖U i j‖ ≤ W N j.val * cap N d j.val / 96^i.val
  vb : ∀ j h, h ≤ N → W N j.val * ‖V j h‖ ≤ W N h * 96^h
  identity : ∀ (i : Fin (N+1)) h, (T N i.val ((1+A₀)/2) ((1-A₀)/2)).coeff h = ∑ j, U i j * V j h

theorem exists_factors (hd : 2*d ≤ N) : Nonempty (Factors N d) := by
  let a := (1+A₀)/2
  let b := (1-A₀)/2
  have bs : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr a_one.symm) (by norm_num)
  have ua : ‖a‖^2+‖b‖^2=1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,← cn,← cn,Complex.ofReal_one]
    have x : conj A₀ * A₀ = 1 := by rw [cn,unit_a,one_pow,Complex.ofReal_one]
    simp [a,b,div_eq_mul_inv,map_ofNat]
    linear_combination x / 2
  have e : ‖96*b*(b/96)-a*a‖ = 1 := by
    rw [show 96*b*(b/96)-a*a = -A₀ by unfold a b;ring,norm_neg,unit_a]
  obtain ⟨y,t⟩ := shear ua a_bounds.2.2 bs
  obtain ⟨L,u,w,hL,hu,hf⟩ := svd _ _ _ _ e y t
  let X (i : Fin (N+1)) := Rotation.block N i.val
    (96*b*u+a*w) (-(96*b)*conj w+a*conj u) (a*u+b/96*w) (-a*conj w+b/96*conj u)
  let Y (j : Fin (N+1)) := Rotation.block N j.val (-w) u (conj u) (conj w)
  refine ⟨⟨fun i j => (X i).coeff j.val / 96^i.val,fun j h => (Y j).coeff h * 96^h,
    ?_,?_,?_⟩⟩
  · intro i j
    rw [norm_div,norm_pow,Complex.norm_ofNat,← mul_div_assoc]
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
    rw [norm_mul,norm_pow,Complex.norm_ofNat,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_sq_le_sq g (wp hh).le) (by positivity)
  · intro i h
    change (T N i.val a b).coeff h = _
    apply mul_left_cancel₀ (show (96:ℂ)^i.val ≠ 0 by exact pow_ne_zero _ (by norm_num))
    rw [scaling,product_formula hu _ _ _ _ (by omega),Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (X i).coeff j.val * (Y j).coeff h * 96^h = _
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
end OMA.A274721.Split
