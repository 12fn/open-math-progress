import OrF
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation

def loss (s : Pick K N) : Col K → ℝ := Sum.elim (fun _ => 1)
  (fun h => (1/42:ℝ)^K * if h ∈ good s then 72^(K+h.val) / 72^pickVal s h else 1)

theorem loss_pos (s : Pick K N) (j : Col K) : 0 < loss s j := by
  cases j <;> simp only [loss,Sum.elim_inl,Sum.elim_inr]
  · exact one_pos
  · split <;> positivity

theorem loss_total {s : Pick K N} {E : Col K → ℕ} {err : Col K → ℂ} {A : ℂ}
    (hne : (pieces s E err A).det ≠ 0) {d : ℕ} (hd : K = 2*d) :
    ∏ j, loss s j ≤ ((1/42:ℝ)^K)^K * 72^(d*d) := by
  rw [Fintype.prod_sum_type]
  simp only [loss,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,
    div_le_iff₀ (by positivity),mul_comm,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (index_bound hne hd)

theorem entry_bound {A : ℂ} {E : Col K → ℕ} {err : Col K → ℂ} (s : Pick K N)
    (ha : ‖(1+A)/2‖ ≤ 1) (hb : ‖(1-A)/2‖ ≤ 1/136)
    (hk : K ≤ N) (hc : H N ≤ (1/42:ℝ)^K * 72^K)
    (hE : ∀ r, E r ≤ N) (herr : ∀ r, ‖err r‖ ≤ (1/42:ℝ)^K)
    (r j : Col K) :
    W N (E r) * ‖pieces s E err A r j‖ ≤ Z N * W N (idx j) * loss s j := by
  cases j with
  | inl h =>
    simpa [pieces,part,scale,idx,loss] using p_bound (hE r) (show h.val ≤ N by omega)
  | inr h =>
    have hh : h.val ≤ N := by omega
    have we := wp (hE r)
    have wh := wp hh
    have z := zp N
    simp only [pieces,part,scale,Matrix.of_apply,idx,loss,Sum.elim_inr]
    cases hs : s h with
    | none =>
      simp [good,hs, -one_div]
      calc
        _ = W N (E r) * ‖(P N (E r)).coeff h.val‖ * ‖err r‖ := by ring
        _ ≤ _ := mul_le_mul (p_bound (hE r) hh) (herr r) (norm_nonneg _) (by positivity)
    | some i =>
      have hi : i.val ≤ N := by omega
      simp [good,hs,pickVal, -one_div]
      let u := ‖(T N i.val ((1+A)/2) ((1-A)/2)).coeff h.val‖
      rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
      calc
        _ = (W N (E r) * ‖(P N (E r)).coeff i.val‖) * u * 72^i.val := by unfold u; ring
        _ ≤ Z N * W N i.val * u * 72^i.val := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p_bound (hE r) hi)
            (norm_nonneg _)) (by positivity)
        _ = Z N * (W N i.val * u * 72^i.val) := by ring
        _ ≤ Z N * (H N * W N h.val * 72^h.val) :=
          mul_le_mul_of_nonneg_left (t_bound ha hb hi hh) z.le
        _ ≤ Z N * ((1/42:ℝ)^K * 72^K * W N h.val * 72^h.val) := by gcongr
        _ = _ := by rw [pow_add]; ring

end
end OMA.A274721.Rotation
