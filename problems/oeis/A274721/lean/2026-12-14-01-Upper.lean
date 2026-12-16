import Grid
import TailBound
namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation
variable {K n : ℕ}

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
    (W : I → ℝ) (hb : ∀ i j, ‖B i j‖ ≤ W j) :
    ‖B.det‖ ≤ (Fintype.card I).factorial * ∏ j, W j := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, ∏ j, W j := by
      apply Finset.sum_le_sum
      intro σ _
      have es : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
      rw [norm_mul,es,one_mul,norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb (σ i) i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]

def widths (K : ℕ) : Col K → ℝ :=
  Sum.elim (fun i => M K * 16^i.val) (fun i => tailSize K i.val)

theorem width_bound {c : GaussianInt} (sc : Short n c) (hk : 100000 ≤ K) (hn : n/14 = K)
    (f : Col K ↪ Lines K) (i j : Col K) : ‖(sub n c f * trMat K) i j‖ ≤ widths K j := by
  have he := arg_upper (f i) hk hn
  cases j with
  | inl h => rw [left_col]; exact bin_bound he h.val
  | inr h =>
    rw [right_col]
    exact combined_bound sc he (by omega) (by omega) (by omega) (f i).1.isLt

def coeffBase : ℝ := (5/2)^2 * (101/100) * (16*16/44000)

theorem width_product (K : ℕ) :
    ∏ j : Col K, widths K j ≤ (4*coeffBase^K)^K * ‖(trMat K).det‖ := by
  let S := ∑ h : Fin K, h.val
  have e : S*2 = K*(K-1) := by
    unfold S
    rw [Fin.sum_univ_eq_sum_range (fun j => j),Finset.sum_range_id_mul_two]
  have v1 : ∏ h : Fin K, (16:ℝ)^(h.val*2) ≤ (16^K)^K := by
    rw [Finset.prod_pow_eq_pow_sum,← Finset.sum_mul,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    change S*2 ≤ _
    rw [e]
    exact Nat.mul_le_mul_left _ (by omega)
  have vb : M K * M K * U K * v^K * 16^K ≤ coeffBase^K := by
    rw [M,U,← mul_pow,← mul_pow,← mul_pow,← mul_pow]
    have := v_pos
    apply pow_le_pow_left₀ (by positivity)
    unfold v coeffBase
    linarith [return_est.2]
  rw [det_trMat,Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  let T := 4 * (M K * M K * U K * v^K)
  have id1 (h : Fin K) : widths K (.inl h) * widths K (.inr h) =
      T * 16^(h.val*2) * ‖d‖^h.val := by
    change M K * 16^h.val * tailSize K h.val = _
    rw [tailSize,pow_add,pow_mul]
    unfold T
    rw [show v^h.val = 16^h.val * ‖d‖^h.val from mul_pow _ _ _]
    ring
  simp only [id1,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht : 0 ≤ T := by have := M_pos K; have := U_ge K; have := v_pos; unfold T; positivity
  apply (mul_le_mul_of_nonneg_left v1 (pow_nonneg ht K)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show T * 16^K = 4 * (M K * M K * U K * v^K * 16^K) by unfold T; ring]
  gcongr


theorem upper_grid {c : GaussianInt} (sc : Short n c) (hk : 100000 ≤ K)
    (hn : n/14 = K) (f : Col K ↪ Lines K) :
    ‖(sub n c f).det‖ ≤ ((2*K).factorial:ℝ) * (4*coeffBase^K)^K := by
  have h := det_estimate _ _ (width_bound sc hk hn f)
  rw [Matrix.det_mul,norm_mul,show Fintype.card (Col K) = 2*K by simp [Col,two_mul]] at h
  have pos : 0 < ‖(trMat K).det‖ := by
    rw [det_trMat]
    apply Finset.prod_pos
    exact fun i _ => pow_pos (norm_pos_iff.mpr d_ne) _
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [mul_assoc _ _ ‖(trMat K).det‖]
  exact h.trans (mul_le_mul_of_nonneg_left (width_product K) (by positivity))

theorem factor_est (hk : 200 ≤ K) : 16 * (K:ℝ)^2 ≤ (11/10:ℝ)^K := by
  induction K, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (11/10:ℝ),Nat.cast_succ]
    have a : (200:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (by positivity : (0:ℝ) ≤ k)]

theorem total_est {z : ℝ} (hk : 100000 ≤ K) (hz : 0 ≤ z) (hc : z ≤ (6/5:ℝ)^K) :
    (17^K * z)^K * (((2*K).factorial:ℝ) * (4*coeffBase^K)^K) < 1 := by
  have e : ((2*K).factorial:ℝ) ≤ ((2*(K:ℝ))^2)^K := by
    rw [← pow_mul]
    exact_mod_cast Nat.factorial_le_pow (2*K)
  have hp : 0 < coeffBase := by unfold coeffBase; positivity
  have a : 0 < K := by omega
  calc
    _ ≤ (17^K * (6/5:ℝ)^K)^K * (((2*(K:ℝ))^2)^K * (4*coeffBase^K)^K) := by gcongr
    _ = (16 * (K:ℝ)^2 * (17*(6/5)*coeffBase)^K)^K := by
      rw [← mul_pow,← mul_pow,← mul_pow]
      congr 1
      simp only [mul_pow]
      ring
    _ ≤ ((11/10:ℝ)^K * (17*(6/5)*coeffBase)^K)^K := by
      have h := factor_est (show 200 ≤ K by omega)
      gcongr
    _ < 1 := by
      rw [← mul_pow,← pow_mul]
      exact pow_lt_one₀ (by positivity) (by unfold coeffBase; norm_num)
        (Nat.mul_ne_zero a.ne' a.ne')

theorem exponential {c : GaussianInt} (sc : Short n c) (hn : 105000000 < n) :
    (6/5:ℝ)^(n/14) < mag c ^ 1900 := by
  let K := n/14
  have hk : 100000 ≤ K := by unfold K; omega
  obtain ⟨f,hf⟩ := lower_grid sc hk (by unfold K; omega)
  have b := upper_grid sc hk rfl f
  by_contra! hc
  have hm : 0 ≤ mag c := norm_nonneg _
  have e := total_est hk (pow_nonneg hm 1900) hc
  exact e.not_ge (hf.trans (mul_le_mul_of_nonneg_left b (by positivity)))

end
end OMA.A274721.Near


