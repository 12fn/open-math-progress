import Mathlib
namespace PrimeCollision.TranslateDet
open Polynomial Finset Matrix
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R] [DecidableEq R] {S T : ℕ}

def nz (f : R[X]) := if f = 0 then (1:R[X]) else f

theorem nz_ne (f : R[X]) : nz f ≠ 0 := by
  unfold nz
  split <;> simp [*]

omit [IsDomain R] in
theorem nz_degree (f : R[X]) : (nz f).natDegree = f.natDegree := by
  unfold nz
  split <;> simp [*]

def column (F : Fin S → R[X]) (a b : Fin S → R) : Matrix (Fin S) (Fin S) R[X] :=
  Matrix.of fun i j => C (b i^j.val) * taylor (a i) (nz (F j))

theorem entry_degree (F : Fin S → R[X]) (a b : Fin S → R) (hb : ∀ i, b i ≠ 0)
    (i j : Fin S) :
    (column F a b i j).natDegree = (F j).natDegree := by
  rw [column,Matrix.of_apply,natDegree_C_mul (pow_ne_zero _ (hb i)),natDegree_taylor,nz_degree]

theorem entry_lead (F : Fin S → R[X]) (a b : Fin S → R) (i j : Fin S) :
    (column F a b i j).leadingCoeff = (nz (F j)).leadingCoeff * vandermonde b i j := by
  rw [column,Matrix.of_apply,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_taylor,vandermonde_apply,mul_comm]

theorem entry_ne (F : Fin S → R[X]) (a b : Fin S → R) (hb : ∀ i, b i ≠ 0)
    (i j : Fin S) : column F a b i j ≠ 0 := by
  rw [← leadingCoeff_ne_zero,entry_lead,vandermonde_apply]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr (nz_ne _)) (pow_ne_zero _ (hb i))

theorem column_top (F : Fin S → R[X]) (a b : Fin S → R) (hb : ∀ i, b i ≠ 0) :
    (column F a b).det.coeff (∑ j, (F j).natDegree) =
      (∏ j, (nz (F j)).leadingCoeff) * (vandermonde b).det := by
  rw [← det_mul_row,det_apply,det_apply,finsetSum_coeff]
  apply sum_congr rfl
  intro σ _
  rw [coeff_smul]
  have he : (∏ j, column F a b (σ j) j).natDegree = ∑ j, (F j).natDegree := by
    rw [natDegree_prod _ _ (fun j _ => entry_ne _ _ _ hb _ _)]
    simp only [entry_degree F a b hb]
  rw [← he,← leadingCoeff,leadingCoeff_prod]
  simp only [entry_lead,Matrix.of_apply]

theorem column_nonzero (F : Fin S → R[X]) (a b : Fin S → R) (hb : ∀ i, b i ≠ 0)
    (hinj : Function.Injective b) : (column F a b).det ≠ 0 := by
  intro he
  have h := column_top F a b hb
  rw [he,coeff_zero] at h
  exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => leadingCoeff_ne_zero.mpr (nz_ne _)))
    (det_vandermonde_ne_zero_iff.mpr hinj) h.symm

omit [IsDomain R] [DecidableEq R] in
theorem det_degree (M : Matrix (Fin S) (Fin S) R[X])
    (hb : ∀ i j, (M i j).natDegree ≤ T) : M.det.natDegree ≤ S*T := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (sum_le_card_nsmul _ _ T (fun i _ => hb (σ i) i)).trans_eq (by simp)



omit [IsDomain R] [DecidableEq R] in
theorem eval_shift (φ : R →+* ℚ) (a : R) (u : ℚ) (f : R[X]) :
    eval₂ φ u (taylor a f) = eval₂ φ (u+φ a) f := by
  rw [taylor_apply,eval₂_eq_eval_map,eval₂_eq_eval_map,map_comp,eval_comp]
  simp

omit [IsDomain R] in
theorem column_root (φ : R →+* ℚ) (F : Fin S → R[X]) (a b : Fin S → R)
    (x y : ℚ) (hy : y ≠ 0) (hne : ∃ j, F j ≠ 0)
    (he : ∀ i, ∑ j : Fin S, eval₂ φ (x+φ (a i)) (F j) * (φ (b i)*y)^j.val = 0) :
    eval₂ φ x (column F a b).det = 0 := by
  let v (j : Fin S) := if F j = 0 then (0:ℚ) else y^j.val
  have hv : v ≠ 0 := by
    obtain ⟨j,hj⟩ := hne
    intro h
    have h0 := congrFun h j
    exact (pow_ne_zero _ hy) (by simpa [v,hj] using h0 : y^j.val = 0)
  let ψ := eval₂RingHom φ x
  change ψ _ = _
  rw [RingHom.map_det]
  by_contra h
  apply hv
  apply Matrix.eq_zero_of_mulVec_eq_zero h
  funext i
  change ∑ j, ψ (column F a b i j) * v j = 0
  rw [← he i]
  apply sum_congr rfl
  intro j _
  rw [column,Matrix.of_apply,map_mul]
  by_cases hj : F j = 0
  · simp [hj,v]
  simp only [v,nz,if_neg hj,ψ,coe_eval₂RingHom,eval₂_C,eval_shift,map_pow,mul_pow]
  ring



end
end PrimeCollision.TranslateDet

