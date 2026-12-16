import SvG
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

def ratio (d : ℕ) (s : Pick K N) (t : Take K N) (h : Fin K) :=
  (96:ℝ)^(2*d+h.val)/96^(t h).val * (cap N d (pickVal s h) / Real.sqrt 2^(N-2*d))

def weight (d : ℕ) (D : ℝ) (s : Pick K N) (t : Take K N) : Col K → ℝ :=
  Sum.elim (fun _ => 1) (fun h => D * if h ∈ good s then ratio d s t h else 1)

theorem weight_pos {D : ℝ} (hD : 0 < D) (d : ℕ) (s : Pick K N) (t : Take K N)
    (j : Col K) : 0 < weight d D s t j := by
  cases j <;> simp only [weight,Sum.elim_inl,Sum.elim_inr]
  · exact one_pos
  · unfold ratio cap
    split <;> positivity

theorem weight_total {D : ℝ} (hD : 0 < D) {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (h1 : (first g E err s).det ≠ 0)
    (h2 : (second g E err s t).det ≠ 0) (hd : 2*d ≤ N) :
    ∏ j, weight d D s t j ≤ D^K * (96^(d*d) * Real.sqrt 2^(d*(d+1))) := by
  rw [Fintype.prod_sum_type]
  simp only [weight,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  unfold ratio cap
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,
    Finset.prod_const]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [div_le_iff₀ (by positivity),← pow_add,Nat.add_comm (d*d)]
    exact pow_le_pow_right₀ (by norm_num) (i_total h2)
  · rw [div_le_iff₀ (by positivity),← pow_mul,mul_comm,← pow_add,Nat.mul_comm (N-2*d)]
    exact pow_le_pow_right₀ (by norm_num) (j_total h1 hd)

theorem pair_cost {D : ℝ} (hD : Real.sqrt 2^(N-2*d) ≤ D * 96^(2*d))
    (s : Pick K N) (t : Take K N) (h : Fin K) (j : Index N) (hs : s h = some j) :
    cap N d j.val / 96^(t h).val * 96^h.val ≤ D * ratio d s t h := by
  unfold ratio
  rw [pickVal,hs,Option.elim_some,pow_add]
  have hp := cap_pos N d j.val
  calc
    _ = Real.sqrt 2^(N-2*d) * (cap N d j.val / 96^(t h).val * 96^h.val /
        Real.sqrt 2^(N-2*d)) := by field_simp
    _ ≤ D * 96^(2*d) * (cap N d j.val / 96^(t h).val * 96^h.val /
        Real.sqrt 2^(N-2*d)) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by ring

theorem atom_bound {D : ℝ} (hD : Real.sqrt 2^(N-2*d) ≤ D * 96^(2*d))
    (g : Factors N d) (s : Pick K N) (t : Take K N) (h : Fin K) (j : Index N)
    (hs : s h = some j) (he : e ≤ N) (hh : h.val ≤ N) :
    W N e * ‖(Rotation.P N e).coeff (t h).val * g.U (t h) j * g.V j h.val‖ ≤
      Z N * W N h.val * (D * ratio d s t h) := by
  have hf := wp (show (t h).val ≤ N by have := (t h).isLt; omega)
  have hw := wp hh
  have hz := zp N
  rw [norm_mul,norm_mul,← mul_assoc,← mul_assoc]
  calc
    _ ≤ Z N * W N (t h).val * ‖g.U (t h) j‖ * ‖g.V j h.val‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p_bound he (by omega))
        (norm_nonneg _)) (norm_nonneg _)
    _ = Z N * (W N (t h).val * ‖g.U (t h) j‖) * ‖g.V j h.val‖ := by ring
    _ ≤ Z N * (W N j.val * cap N d j.val / 96^(t h).val) * ‖g.V j h.val‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g.ub _ _) hz.le) (norm_nonneg _)
    _ = Z N * (cap N d j.val / 96^(t h).val) * (W N j.val * ‖g.V j h.val‖) := by ring
    _ ≤ Z N * (cap N d j.val / 96^(t h).val) * (W N h.val * 96^h.val) :=
      mul_le_mul_of_nonneg_left (g.vb _ _ hh) (by have := cap_pos N d j.val; positivity)
    _ = Z N * W N h.val * (cap N d j.val / 96^(t h).val * 96^h.val) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pair_cost hD s t h j hs) (by positivity)

end
end OMA.A274721.Split
