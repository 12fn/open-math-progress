import SharpB
import SharpC
namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Near Polynomial

variable {K n r : ℕ}

def upper (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun a h => if a.val ≤ h.val then factor K h.val a.val else 0

def lower (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun t h => -(shift K t.val h.val * d^t.val)

def trMat (K : ℕ) : Matrix (Col K) (Col K) ℂ :=
  Matrix.fromBlocks 1 (lower K) 0 (upper K)

theorem det_trMat (K : ℕ) : ‖(trMat K).det‖ = ∏ h : Fin K, ‖d‖^h.val := by
  have ht : (upper K).IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    exact if_neg (not_le_of_gt hij)
  rw [trMat,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,
    Matrix.det_of_isUpperTriangular ht,norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [upper,factor,shift_zero,unit_a]

theorem upper_act (K e : ℕ) (h : Fin K) (z : ℂ) :
    ∑ a : Fin K, (A₀^e * z * bin e a.val) * upper K a h =
      z * totalTerm K e h.val := by
  let g (a : ℕ) := if a ≤ h.val then factor K h.val a * (A₀^e * bin e a) else 0
  have e1 : ∑ a ∈ Finset.range K, g a = totalTerm K e h.val := by
    rw [← total_identity]
    have e2 : ∑ a ∈ Finset.range (h.val+1), g a = ∑ a ∈ Finset.range K, g a := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro a _ ha
      simp only [Finset.mem_range] at ha
      exact if_neg (by omega)
    rw [← e2]
    apply Finset.sum_congr rfl
    intro a ha
    exact if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  rw [← e1,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [upper,Matrix.of_apply,g]
  split <;> ring

theorem lower_act (K e : ℕ) (h : Fin K) :
    ∑ t : Fin K, bin e t.val * lower K t h = -firstTerm K e h.val := by
  rw [firstTerm,← Fin.sum_univ_eq_sum_range,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lower,Matrix.of_apply,term]
  ring

def sub (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) :=
  (grid n K c).submatrix f id

theorem left_col (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) (i : Col K)
    (h : Fin K) : (sub n c f * trMat K) i (.inl h) = bin (arg n (f i)) h.val := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,trMat,Matrix.one_apply,sub,grid]

theorem right_col (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) (i : Col K)
    (h : Fin K) : (sub n c f * trMat K) i (.inr h) =
      twist n c ^ (f i).1.val * totalTerm K (arg n (f i)) h.val -
        firstTerm K (arg n (f i)) h.val := by
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,trMat,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₂,sub,Matrix.submatrix_apply,id_eq,
    grid,Matrix.of_apply,osc,lower_act,upper_act]
  ring


theorem det_estimate {I : Type} [Fintype I] [DecidableEq I] (B : Matrix I I ℂ)
    (B₀ W : I → ℝ) (hb : ∀ i j, ‖B i j‖ ≤ B₀ i * W j) :
    ‖B.det‖ ≤ (Fintype.card I).factorial * ((∏ i, B₀ i) * ∏ j, W j) := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, ((∏ i, B₀ i) * ∏ j, W j) := by
      apply Finset.sum_le_sum
      intro σ _
      have es : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
      rw [norm_mul,es,one_mul,norm_prod]
      rw [← Equiv.prod_comp σ B₀,← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb (σ i) i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]

def widths (K : ℕ) : Col K → ℝ :=
  Sum.elim (fun i => 2^i.val) (fun i => 4 * U K * v^(K+i.val))

theorem width_bound {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : 100000 ≤ K)
    (hn : 9*K+9 ≤ n) (f : Col K ↪ Lines K) (i j : Col K) :
    ‖(sub n c f * trMat K) i j‖ ≤ M (arg n (f i)) * widths K j := by
  cases j with
  | inl h => rw [left_col]; exact bin_bound _ _
  | inr h =>
    rw [right_col]
    apply (combined_bound sc (by omega) hn (by omega) (f i).1.isLt).trans_eq
    simp only [widths,Sum.elim_inr,tailSize]
    ring

def coeffBase : ℝ := 101/100 * (2*2/579)

theorem width_product (K : ℕ) :
    ∏ j : Col K, widths K j ≤ (4*coeffBase^K)^K * ‖(trMat K).det‖ := by
  let S := ∑ h : Fin K, h.val
  have e : S*2 = K*(K-1) := by
    unfold S
    rw [Fin.sum_univ_eq_sum_range (fun j => j),Finset.sum_range_id_mul_two]
  have v1 : ∏ h : Fin K, (2:ℝ)^(h.val*2) ≤ (2^K)^K := by
    rw [Finset.prod_pow_eq_pow_sum,← Finset.sum_mul,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    change S*2 ≤ _
    rw [e]
    exact Nat.mul_le_mul_left _ (by omega)
  have vb : U K * v^K * 2^K ≤ coeffBase^K := by
    rw [U,← mul_pow,← mul_pow]
    have := v_pos
    apply pow_le_pow_left₀ (by positivity)
    unfold v coeffBase
    linarith [return_est.2]
  rw [det_trMat,Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  let T := 4 * (U K * v^K)
  have id1 (h : Fin K) : widths K (.inl h) * widths K (.inr h) =
      T * 2^(h.val*2) * ‖d‖^h.val := by
    change 2^h.val * (4 * U K * v^(K+h.val)) = _
    rw [pow_add,pow_mul]
    unfold T
    rw [show v^h.val = 2^h.val * ‖d‖^h.val from mul_pow _ _ _]
    ring
  simp only [id1,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht : 0 ≤ T := by have := U_ge K; have := v_pos; unfold T; positivity
  apply (mul_le_mul_of_nonneg_left v1 (pow_nonneg ht K)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show T * 2^K = 4 * (U K * v^K * 2^K) by unfold T; ring]
  gcongr


theorem upper_grid {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hr : 10000 ≤ r) (he : K = 128*r) (hlo : 9*K+9 ≤ n) (hhi : n ≤ 1153*r)
    (f : Col K ↪ Lines K) :
    ‖(sub n c f).det‖ ≤ ((2*K).factorial:ℝ) *
      (((3/2:ℝ)^(676*r))^K * (4*coeffBase^K)^K) := by
  have hk : 100000 ≤ K := by omega
  have h := det_estimate _ _ _ (width_bound sc hk hlo f)
  rw [Matrix.det_mul,norm_mul,show Fintype.card (Col K) = 2*K by simp [Col,two_mul]] at h
  have pos : 0 < ‖(trMat K).det‖ := by
    rw [det_trMat]
    apply Finset.prod_pos
    exact fun i _ => pow_pos (norm_pos_iff.mpr d_ne) _
  have hM : ∏ i, M (arg n (f i)) ≤ ((3/2:ℝ)^(676*r))^K := by
    simp only [M,Finset.prod_pow_eq_pow_sum,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (arg_sum hr he hhi f)
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [mul_assoc _ _ ‖(trMat K).det‖,mul_assoc _ _ ‖(trMat K).det‖]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have cp : 0 ≤ coeffBase := by unfold coeffBase; positivity
  exact (mul_le_mul_of_nonneg_left (width_product K)
    (Finset.prod_nonneg fun _ _ => (M_pos _).le)).trans
      (mul_le_mul_of_nonneg_right hM (by positivity))


end
end OMA.A274721.Sharp
