import TiltC
namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
def ratio (d : ℕ) (s : Pick K N) (t : Take K N) (h : Fin K) :=
  ((91/τ)^(2*d+h.val)/(91/τ)^(t h).val *
    (τ^(2*d+2*h.val) / τ^(2*K))) * (cap N d (pickVal s h) / Real.sqrt 2^(N-2*d))

def weight (d : ℕ) (D : ℝ) (s : Pick K N) (t : Take K N) : Col K → ℝ :=
  Sum.elim (fun _ => 1) (fun h => D * if h ∈ good s then ratio d s t h else 1)

theorem weight_pos {D : ℝ} (hD : 0 < D) (d : ℕ) (s : Pick K N) (t : Take K N)
    (j : Col K) : 0 < weight d D s t j := by
  cases j <;> simp only [weight,Sum.elim_inl,Sum.elim_inr]
  · exact one_pos
  · unfold ratio cap
    have := τ_pos
    split <;> positivity

theorem weight_total {D : ℝ} (hD : 0 < D) {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (h1 : (first g E err s).det ≠ 0)
    (h2 : (second g E err s t).det ≠ 0) (hd : 2*d ≤ N) :
    ∏ j, weight d D s t j ≤ D^K * (91^(d*d) * Real.sqrt 2^(d*(d+1))) := by
  rw [Fintype.prod_sum_type]
  simp only [weight,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  unfold ratio cap

  have := τ_pos
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  conv_rhs => rw [show (91:ℝ) = 91/τ*τ by exact (div_mul_cancel₀ _ τ_pos.ne').symm,mul_pow]
  simp only [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Finset.sum_const,smul_eq_mul]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply mul_le_mul _ _ (by positivity) (by positivity)
    · rw [div_le_iff₀ (by positivity),← pow_add,Nat.add_comm (d*d)]
      exact pow_le_pow_right₀ ratio_ge (i_total h2)
    · rw [div_le_iff₀ (by positivity),← pow_add,Nat.add_comm (d*d)]
      exact pow_le_pow_right₀ τ_ge (h_total s d)
  · rw [div_le_iff₀ (by positivity),mul_comm,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (j_total h1 hd)

theorem pair_cost {D : ℝ} (hD : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (s : Pick K N) (t : Take K N) (h : Fin K) (j : Index N) (hs : s h = some j) :
    cap N d j.val / ((91/τ)^(t h).val * τ^N) * (91*τ)^h.val ≤ D * ratio d s t h := by
  unfold ratio
  rw [pickVal,hs,Option.elim_some]
  have hp := cap_pos N d j.val
  have tp := τ_pos
  let w := cap N d j.val / ((91/τ)^(t h).val * τ^N) * (91*τ)^h.val /
    (Real.sqrt 2^(N-2*d) * τ^(2*K))
  calc
    _ = Real.sqrt 2^(N-2*d) * τ^(2*K) * w := by unfold w; field_simp
    _ ≤ D * 91^(2*d) * τ^N * w := mul_le_mul_of_nonneg_right hD (by unfold w; positivity)
    _ = _ := by
      unfold w
      simp only [pow_add,div_pow,mul_pow,two_mul h.val,pow_add]
      field_simp

end
end OMA.A274721.Tilt
