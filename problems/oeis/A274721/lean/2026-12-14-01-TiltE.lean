import TiltD
namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
theorem atom_bound {D : ℝ} (hD : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (g : Factors N d) (s : Pick K N) (t : Take K N) (h : Fin K) (j : Index N)
    (hs : s h = some j) (he : e ≤ N) (hh : h.val ≤ N) :
    W N e * ‖(Rotation.P N e).coeff (t h).val * g.U (t h) j * g.V j h.val‖ ≤
      Z N * W N h.val * (D * ratio d s t h) := by
  have tp := τ_pos
  have hf := wp (show (t h).val ≤ N by have := (t h).isLt; omega)
  have hw := wp hh
  have hz := zp N
  rw [norm_mul,norm_mul,← mul_assoc,← mul_assoc]
  calc
    _ ≤ Z N * W N (t h).val * ‖g.U (t h) j‖ * ‖g.V j h.val‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p_bound he (by omega))
        (norm_nonneg _)) (norm_nonneg _)
    _ = Z N * (W N (t h).val * ‖g.U (t h) j‖) * ‖g.V j h.val‖ := by ring
    _ ≤ Z N * (W N j.val * cap N d j.val / ((91/τ)^(t h).val * τ^N)) * ‖g.V j h.val‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g.ub _ _) hz.le) (norm_nonneg _)
    _ = Z N * (cap N d j.val / ((91/τ)^(t h).val * τ^N)) * (W N j.val * ‖g.V j h.val‖) := by ring
    _ ≤ Z N * (cap N d j.val / ((91/τ)^(t h).val * τ^N)) * (W N h.val * (91*τ)^h.val) :=
      mul_le_mul_of_nonneg_left (g.vb _ _ hh) (by have := cap_pos N d j.val; positivity)
    _ = Z N * W N h.val * (cap N d j.val / ((91/τ)^(t h).val * τ^N) * (91*τ)^h.val) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pair_cost hD s t h j hs) (by positivity)

theorem coefficient {E : Col K → ℕ} {err : Col K → ℂ} (g : Factors N d)
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (hk : K ≤ N) (hE : ∀ r, E r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (t : Take K N) (r j : Col K) :
    W N (E r) * ‖second g E err s t r j‖ ≤ Z N * W N (idx j) * weight d D s t j := by
  cases j with
  | inl h =>
    simpa [second,two,idx,weight,left] using p_bound (hE r) (show h.val ≤ N by omega)
  | inr h =>
    have hh : h.val ≤ N := by omega
    have we := wp (hE r)
    have wh := wp hh
    have z := zp N
    simp only [second,two,Matrix.of_apply,idx,weight,Sum.elim_inr,atoms]
    cases hs : s h with
    | none =>
      have hn : h ∉ good s := by simp [good,hs]
      rw [if_neg hn,mul_one]
      change W N (E r) * ‖if t h = 0 then err r * left N E r h else (0:ℂ)‖ ≤ _
      split
      · simp only [norm_mul]
        calc
          _ = W N (E r) * ‖(Rotation.P N (E r)).coeff h.val‖ * ‖err r‖ := by unfold left;ring
          _ ≤ _ := mul_le_mul (p_bound (hE r) hh) (herr r) (norm_nonneg _) (by positivity)
      · rw [norm_zero,mul_zero]; positivity
    | some i =>
      rw [if_pos (show h ∈ good s by simp [good,hs])]
      exact atom_bound hq g s t h i hs (hE r) hh

open OMA.A274721.Bands (Rows E wprod)
theorem inner {Y : Col K → ℕ} {err : Col K → ℂ} (g : Factors N d)
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (hd : 2*d ≤ N) (hn : N+1 = 92*Q) (hu : 0 < Q) (hk : K+72=36*Q)
    (f : Col K ↪ Rows Q) (he : Y = E ∘ f)
    (hE : ∀ r, Y r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (h1 : (first g Y err s).det ≠ 0) (t : Take K N) :
    ‖(second g Y err s t).det‖ ≤ (2*K).factorial *
      (Z N^(2*K+144) / 2^(300*(Q*Q)) * (D^K * (91^(d*d) * Real.sqrt 2^(d*(d+1))))) := by
  have zp' := zp N
  by_cases hne : (second g Y err s t).det = 0
  · rw [hne,norm_zero]; positivity
  have v := Sharp.det_estimate (second g Y err s t) (fun r => Z N / W N (Y r))
    (fun j => W N (idx j) * weight d D s t j) (by
      intro r j
      rw [div_mul_eq_mul_div,le_div_iff₀ (wp (hE r)),mul_comm,← mul_assoc]
      exact coefficient g hD hq (by omega) hE herr s t r j)
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    card_col,← mul_assoc (_ / _),div_mul_eq_mul_div] at v
  refine v.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (weight_total hD h1 hne hd)
    (Finset.prod_nonneg fun j _ => (weight_pos hD d s t j).le) (by positivity)) (by positivity))
  have b := wprod hn hu hk f
  rw [div_le_iff₀ (Finset.prod_pos fun i _ => wp (hE i)),pow_add,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [he]
  refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
  exact (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ Z N^(2*K))).trans_eq
    (by simp only [Function.comp_apply];ring)

def cost (N K d Q : ℕ) (D : ℝ) : ℝ :=
  (N+2:ℝ)^(K+K) * ((2*K).factorial *
    (2^(K*(N+1-K)+72*N) / 2^(300*(Q*Q)) * (D^K * (91^(d*d) * Real.sqrt 2^(d*(d+1))))))

theorem det_bound {Y : Col K → ℕ} {err : Col K → ℂ}
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (hd : 2*d ≤ N) (hn : N+1 = 92*Q) (hu : 0 < Q) (hk : K+72=36*Q)
    (f : Col K ↪ Rows Q) (he : Y = E ∘ f)
    (hE : ∀ r, Y r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D) :
    ‖(m0 Y (fun r => A₀^Y r + err r)).det‖ ≤ cost N K d Q D := by
  obtain ⟨g⟩ := exists_factors hd
  have h (s : Pick K N) : ‖(first g Y err s).det‖ ≤
      (N+1:ℝ)^K * ((2*K).factorial *
        (Z N^(2*K+144) / 2^(300*(Q*Q)) * (D^K * (91^(d*d) * Real.sqrt 2^(d*(d+1)))))) := by
    have := zp N
    by_cases h1 : (first g Y err s).det = 0
    · rw [h1,norm_zero]; positivity
    rw [step2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun t _ => inner g hD hq hd hn hu hk f he hE herr s h1 t)).trans_eq ?_)
    simp [Take,Index]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(K*(K-1)) by positivity)
  rw [← det_m1 _ _ hE,step1 g _ _ hE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ => h s)).trans ?_)
  have hc' : Fintype.card (Pick K N) = (N+2)^K := by
    simp [Pick]
  have z : Z N^(2*K+144) = (2:ℝ)^(K*(N+1-K)+72*N)*2^(K*(K-1)) := by
    rw [show 2*K+144 = 2*(K+72) by omega,pow_mul,Z,Real.sq_sqrt (by positivity),
      ← pow_mul,← pow_add]
    congr 1
    have a : K*(N+1-K)+K*(K-1) = K*N := by
      rw [← Nat.mul_add]
      by_cases b : K=0
      · simp [b]
      rw [show N+1-K+(K-1)=N by omega]
    rw [Nat.add_right_comm _ (72*N),a]; ring
  rw [Finset.sum_const,Finset.card_univ,hc',nsmul_eq_mul,z,cost,pow_add (N+2:ℝ)]
  push_cast
  have hh : ((N:ℝ)+1)^K ≤ (N+2:ℝ)^K := by gcongr; linarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))
  exact le_of_eq (by ring)


end
end OMA.A274721.Tilt
