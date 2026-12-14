namespace A264946Proof
open PowerSeries
noncomputable section

def CoeffNonneg (p : PowerSeries ℝ) : Prop := ∀ n, 0≤coeff n p
lemma CoeffNonneg.absLE {p : PowerSeries ℝ} (hp : CoeffNonneg p) : AbsCoeffLE p p :=
  fun n => le_of_eq (abs_of_nonneg (hp n))
lemma CoeffNonneg.mul {p q : PowerSeries ℝ} (hp : CoeffNonneg p) (hq : CoeffNonneg q) : CoeffNonneg (p*q) :=
  (hp.absLE.mul hq.absLE).nonneg
lemma CoeffNonneg.pow {p : PowerSeries ℝ} (hp : CoeffNonneg p) (k : ℕ) : CoeffNonneg (p^k) :=
  (hp.absLE.pow k).nonneg
lemma CoeffNonneg.inv_one_sub {p : PowerSeries ℝ} (hp : CoeffNonneg p) (hp0 : constantCoeff p=0) : CoeffNonneg (1-p)⁻¹ := by
  rw [←coeff_inverse_geometric p hp0]
  intro n
  rw [coeff_subst_range _ _ hp0]
  apply Finset.sum_nonneg
  intro k hk
  simp only [coeff_mk,one_mul]
  exact hp.pow k n

lemma scaled_subst_majorant (p q b : PowerSeries ℝ) (hq : constantCoeff q=0) (hb : constantCoeff b=0)
    (hqb : AbsCoeffLE q b) (C : ℝ) (hC : 0≤C)
    (hp : ∀ m, |coeff m p|≤C*(27:ℝ)^m) :
    AbsCoeffLE (p.subst q) (PowerSeries.C C*(1-PowerSeries.C 27*b)⁻¹) := by
  have hb27 : constantCoeff (PowerSeries.C 27*b)=0 := by simp [hb]
  intro n
  rw [coeff_C_mul,←coeff_inverse_geometric _ hb27,coeff_subst_range _ _ hq,coeff_subst_range _ _ hb27,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [abs_mul]
  calc
    _ ≤ (C*(27:ℝ)^m)*coeff n (b^m) :=
      mul_le_mul (hp m) (hqb.pow m n) (abs_nonneg _) (by positivity)
    _ = C*(coeff m (mk (fun _ : ℕ => (1:ℝ)))*coeff n ((PowerSeries.C 27*b)^m)) := by
      rw [mul_pow,←map_pow,coeff_C_mul,coeff_mk]
      ring
end
end A264946Proof
