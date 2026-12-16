import SvH
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

theorem coefficient {E : Col K → ℕ} {err : Col K → ℂ} (g : Factors N d)
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) ≤ D * 96^(2*d))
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

theorem inner {E : Col K → ℕ} {err : Col K → ℂ} (g : Factors N d)
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) ≤ D * 96^(2*d))
    (hd : 2*d ≤ N) (hn : N = 2*K+23)
    (hE : ∀ r, E r ≤ N) (hi : Function.Injective E) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (h1 : (first g E err s).det ≠ 0) (t : Take K N) :
    ‖(second g E err s t).det‖ ≤ (2*K).factorial *
      (Z N^(2*K+24) * (D^K * (96^(d*d) * Real.sqrt 2^(d*(d+1))))) := by
  have zp' := zp N
  by_cases hne : (second g E err s t).det = 0
  · rw [hne,norm_zero]; positivity
  have v := Sharp.det_estimate (second g E err s t) (fun r => Z N / W N (E r))
    (fun j => W N (idx j) * weight d D s t j) (by
      intro r j
      rw [div_mul_eq_mul_div,le_div_iff₀ (wp (hE r)),mul_comm,← mul_assoc]
      exact coefficient g hD hq (by omega) hE herr s t r j)
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    card_col,← mul_assoc (_ / _),div_mul_eq_mul_div] at v
  refine v.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (weight_total hD h1 hne hd)
    (Finset.prod_nonneg fun j _ => (weight_pos hD d s t j).le) (by positivity)) (by positivity))
  rw [div_le_iff₀ (Finset.prod_pos fun i _ => wp (hE i)),pow_add,mul_assoc,
    mul_comm (Z N ^ 24)]
  exact mul_le_mul_of_nonneg_left (wprod hn hE hi) (by positivity)


def cost (N K d : ℕ) (D : ℝ) : ℝ :=
  (N+2:ℝ)^(K+K) * ((2*K).factorial *
    (2^(K*K+24*K+12*N) * (D^K * (96^(d*d) * Real.sqrt 2^(d*(d+1))))))

theorem det_bound {E : Col K → ℕ} {err : Col K → ℂ}
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) ≤ D * 96^(2*d))
    (hd : 2*d ≤ N) (hn : N = 2*K+23)
    (hE : ∀ r, E r ≤ N) (hi : Function.Injective E) (herr : ∀ r, ‖err r‖ ≤ D) :
    ‖(m0 E (fun r => A₀^E r + err r)).det‖ ≤ cost N K d D := by
  obtain ⟨g⟩ := exists_factors hd
  have h (s : Pick K N) : ‖(first g E err s).det‖ ≤
      (N+1:ℝ)^K * ((2*K).factorial *
        (Z N^(2*K+24) * (D^K * (96^(d*d) * Real.sqrt 2^(d*(d+1)))))) := by
    have := zp N
    by_cases h1 : (first g E err s).det = 0
    · rw [h1,norm_zero]; positivity
    rw [step2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun t _ => inner g hD hq hd hn hE hi herr s h1 t)).trans_eq ?_)
    simp [Take,Index]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(K*(K-1)) by positivity)
  rw [← det_m1 _ _ hE,step1 g _ _ hE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ => h s)).trans ?_)
  have hc' : Fintype.card (Pick K N) = (N+2)^K := by
    simp [Pick]
  have z : Z N^(2*K+24) = (2:ℝ)^(K*K+24*K+12*N)*2^(K*(K-1)) := by
    rw [show 2*K+24 = 2*(K+12) by omega,pow_mul,Z,Real.sq_sqrt (by positivity),
      ← pow_mul,← pow_add]
    congr 1
    rw [hn]
    cases K with
    | zero => norm_num
    | succ k => rw [Nat.succ_sub_one]; ring
  rw [Finset.sum_const,Finset.card_univ,hc',nsmul_eq_mul,z,cost,pow_add (N+2:ℝ)]
  push_cast
  have hh : ((N:ℝ)+1)^K ≤ (N+2:ℝ)^K := by gcongr; linarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))
  exact le_of_eq (by ring)

end
end OMA.A274721.Split
