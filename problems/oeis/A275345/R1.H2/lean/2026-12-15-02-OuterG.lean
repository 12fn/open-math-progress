import LadderBin
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


lemma root_large_bound {s : Multiset ℕ} {a : ℕ} (ha : a ∈ s) (ha' : 3 ≤ a)
    {w : ℂ} (he : aeval w (radix s) = 0) :
    ‖w‖^(a-2) ≤ (6*(s.card : ℝ))^s.sum := by
  have hc : 1 ≤ (s.card : ℝ) := by
    exact_mod_cast (Multiset.card_pos.mpr (show s ≠ 0 by intro h; simp [h] at ha))
  have hle := Multiset.le_sum_of_mem ha
  rcases le_or_gt ‖w‖ 2 with hw|hw
  · exact (pow_le_pow_left₀ (norm_nonneg _) (hw.trans (by linarith : (2:ℝ) ≤ 6*s.card)) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have hw0 := norm_pos_iff.mp (show 0 < ‖w‖ by linarith)
  have h2 : ‖w‖ ≤ 2 * ‖1-w‖ := by
    have hl := norm_sub_le (1:ℂ) (1-w)
    rw [sub_sub_cancel,norm_one] at hl
    linarith
  have hz : ‖(1-w)/w‖ ≤ 2 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hw0)]
    have hl := norm_sub_le (1:ℂ) w
    rw [norm_one] at hl
    linarith
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  have ht := (head_tower_card r a hz).trans (mul_le_mul
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (show r.sum ≤ (a ::ₘ r).sum by simp)) (ladder_card _)
    (by linarith [ladder_big (a ::ₘ r)]) (by positivity))
  rw [radix,map_sub,map_pow,map_sub,map_one,aeval_X,map_mul,map_pow,aeval_X,
    head_eval _ _ w hw0,sub_eq_zero] at he
  have hh := congrArg norm he
  rw [norm_pow,norm_mul,norm_mul,norm_pow,norm_pow] at hh
  have hh' := pow_le_pow_left₀ (norm_nonneg _) h2 (a ::ₘ r).sum
  rw [mul_pow,hh] at hh'
  apply le_of_mul_le_mul_left _ (show 0 < ‖w‖^2 * ‖w‖^r.sum from
    mul_pos (pow_pos (norm_pos_iff.mpr hw0) _) (pow_pos (norm_pos_iff.mpr hw0) _))
  rw [← pow_add,← pow_add,show 2+r.sum+(a-2)=(a ::ₘ r).sum by rw [Multiset.sum_cons];omega]
  apply hh'.trans
  rw [show (6:ℝ)=2*3 by norm_num, mul_pow,mul_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ‖w‖^r.sum))
    (by positivity : 0 ≤ ‖w‖^2)) (by positivity : 0 ≤ (2:ℝ)^(a ::ₘ r).sum)).trans
  exact le_of_eq (by ring)

lemma monic_endpoint {P : ℂ[X]} {C₀ : ℝ} {n : ℕ} (hm : P.Monic) (hc : 0 ≤ C₀)
    (h : ∀ w : ℂ, P.eval w = 0 → ‖w‖^n ≤ C₀) :
    ‖P.eval 0‖^n ≤ C₀^P.natDegree := by
  have hs := IsAlgClosed.splits P
  rw [← coeff_zero_eq_eval_zero,hs.coeff_zero_eq_prod_roots_of_monic hm,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,one_mul,hs.natDegree_eq_card_roots]
  have hh : ∀ w ∈ P.roots, ‖w‖^n ≤ C₀ := fun w hw =>
    h w ((mem_roots hm.ne_zero).mp hw)
  generalize P.roots = l at hh ⊢
  induction l using Multiset.induction_on with
  | empty => simp
  | cons w l ih =>
    rw [Multiset.prod_cons,norm_mul,mul_pow,Multiset.card_cons,pow_succ']
    exact mul_le_mul (hh w (Multiset.mem_cons_self _ _))
      (ih (fun z hz => hh z (Multiset.mem_cons_of_mem hz))) (by positivity) hc


lemma MatchAt.outer_power {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u)
    {a : ℕ} (ha : a ∈ s) (ha' : 3 ≤ a) :
    (u⁻¹)^(a-2) ≤ (6*(s.card : ℝ))^(s.sum*((minpoly ℤ u).natDegree-1)) := by
  let q := minpoly ℤ u
  let P := q.map (Int.castRingHom ℂ)
  have hm : q.Monic := minpoly.monic h.integral
  have hm' : P.Monic := hm.map _
  have hP : P.eval (u : ℂ) = 0 := by
    have hv := congrArg (Complex.ofRealHom) (minpoly.aeval ℤ u)
    simp only [map_zero, aeval_def, ← eval_map, ← eval_map_apply, map_map] at hv
    exact hv
  have h0 : ‖P.eval 0‖ = 1 := by
    rw [← coeff_zero_eq_eval_zero,show P = q.map _ from rfl,coeff_map,coeff_zero_eq_eval_zero]
    rcases Int.isUnit_iff.mp (show IsUnit (q.eval 0) from factor_unit h.left_dvd) with he|he <;>
      simp [he]
  obtain ⟨R,hr⟩ := dvd_iff_isRoot.mpr (show P.IsRoot (u:ℂ) from hP)
  have hmR : R.Monic := (monic_X_sub_C _).of_mul_monic_left (by rwa [← hr])
  have hd : (minpoly ℤ u).natDegree-1 = R.natDegree := by
    change q.natDegree-1 = _
    rw [← hm.natDegree_map (Int.castRingHom ℂ),show q.map _ = P from rfl,hr,
      natDegree_mul (X_sub_C_ne_zero _) hmR.ne_zero,natDegree_X_sub_C]
    omega
  rw [hr,eval_mul,eval_sub,eval_X,eval_C,zero_sub,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg h.hu.le] at h0
  have hu : u⁻¹ = ‖R.eval 0‖ := inv_eq_of_mul_eq_one_right h0
  rw [hu,hd,pow_mul]
  apply monic_endpoint hmR (by positivity)
  intro w hw
  apply root_large_bound ha ha'
  have he : aeval w (minpoly ℤ u) = 0 := by
    rw [aeval_def,← eval_map]
    change P.eval w = 0
    rw [hr,eval_mul,hw,mul_zero]
  obtain ⟨T,hT⟩ := h.left_dvd
  rw [hT,map_mul,he,zero_mul]

end
end Granvik
