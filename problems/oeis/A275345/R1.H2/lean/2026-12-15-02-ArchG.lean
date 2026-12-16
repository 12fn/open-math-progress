import DiskG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma endpoints_bound {P : ℂ[X]} {C₀ : ℝ} (hc : 0 ≤ C₀)
    (h : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ C₀ * ‖1-w‖) :
    ‖P.eval 0‖ ≤ C₀^P.natDegree * ‖P.eval 1‖ := by
  by_cases hd : P.natDegree = 0
  · rw [hd,pow_zero,one_mul]
    have he : P.eval 0 = P.eval 1 := by rw [eq_C_of_natDegree_eq_zero hd]; simp
    exact he ▸ le_rfl
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root P (fun hz => hd (by simp [natDegree,hz]))
  have hle := h w hw
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hw
  have hn : Q ≠ 0 := by intro hz; simp [hQ,hz] at hd
  have hd' : P.natDegree = 1 + Q.natDegree := by
    rw [hQ,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C]
  have hr : ∀ z : ℂ, Q.eval z = 0 → ‖z‖ ≤ C₀ * ‖1-z‖ := by
    intro z hz
    apply h
    rw [hQ,eval_mul,hz,mul_zero]
  have hq := endpoints_bound hc hr
  rw [hd',pow_add,pow_one,hQ,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_X,eval_C,
    eval_C,norm_mul,norm_mul,zero_sub,norm_neg]
  apply le_trans (mul_le_mul hle hq (norm_nonneg _) (by positivity))
  exact le_of_eq (by ring)
termination_by P.natDegree
decreasing_by omega

lemma shift_bound {P : ℂ[X]} {C₀ : ℝ} (hc : 0 ≤ C₀)
    (h : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ C₀ * ‖1-w‖) {u : ℂ}
    (hn : P ≠ 0) (hu : P.eval u = 0) :
    ‖1-u‖ * ‖P.eval 0‖ ≤ ‖u‖ * (C₀^(P.natDegree-1) * ‖P.eval 1‖) := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot P u from hu)
  have hn' : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hn)
  have hd' : P.natDegree = 1 + Q.natDegree := by
    rw [hQ,natDegree_mul (X_sub_C_ne_zero _) hn',natDegree_X_sub_C]
  have hr : ∀ z : ℂ, Q.eval z = 0 → ‖z‖ ≤ C₀ * ‖1-z‖ := by
    intro z hz
    apply h
    rw [hQ,eval_mul,hz,mul_zero]
  rw [hd',Nat.add_sub_cancel_left,hQ,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_X,
    eval_C,eval_C,norm_mul,norm_mul,zero_sub,norm_neg]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (endpoints_bound hc hr) (norm_nonneg _)) (norm_nonneg _))
  exact le_of_eq (by ring)


lemma MatchAt.radius_norm {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    1-u ≤ u*((4*(s.sum : ℝ))^((minpoly ℤ u).natDegree-1) *
      ((minpoly ℤ u).eval 1).natAbs) := by
  let q := minpoly ℤ u
  let P := q.map (Int.castRingHom ℂ)
  have hm : q.Monic := minpoly.monic h.integral
  have hm' : P.Monic := hm.map _
  have hP : P.eval (u : ℂ) = 0 := by
    have hv := congrArg (Complex.ofRealHom) (minpoly.aeval ℤ u)
    simp only [map_zero, aeval_def, ← eval_map, ← eval_map_apply, map_map] at hv
    exact hv
  have hbound : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ 4*(s.sum : ℝ)*‖1-w‖ := by
    intro w hw
    have he : aeval w q = 0 := by rw [aeval_def, ← eval_map]; exact hw
    apply disk_bound (by have := h.degree_bounds; omega)
    obtain ⟨R,hR⟩ := h.left_dvd
    rw [hR,map_mul,show aeval w (minpoly ℤ u) = 0 from he,zero_mul]
  have h0 : ‖P.eval 0‖ = 1 := by
    rw [← coeff_zero_eq_eval_zero,show P = q.map _ from rfl,coeff_map,coeff_zero_eq_eval_zero]
    rcases Int.isUnit_iff.mp (show IsUnit (q.eval 0) from factor_unit h.left_dvd) with he|he <;>
      simp [he]
  have h1 : ‖P.eval 1‖ = ((q.eval 1).natAbs : ℝ) := by
    have he : P.eval 1 = ((q.eval 1 : ℤ) : ℂ) := by
      simpa [P] using (eval_map_apply (p := q) (Int.castRingHom ℂ) 1)
    rw [he,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have hb := shift_bound (by positivity) hbound hm'.ne_zero hP
  rw [h0,h1,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h.hu,abs_of_pos
      (sub_pos.mpr h.hv),show P.natDegree = q.natDegree from hm.natDegree_map _] at hb
  exact hb

def radiusBound (d g : ℕ) := 1 + (4*d)^(g-1)*normBound d g

lemma MatchAt.radius_bound {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    1 ≤ u * radiusBound s.sum (minpoly ℤ u).natDegree := by
  have hh := Nat.le_of_dvd (normBound_pos _ _) h.norm_divides
  rw [radiusBound]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_add,mul_one,← sub_le_iff_le_add']
  exact h.radius_norm.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity)) h.hu.le)

end
end Granvik
