namespace A264946Proof
open PowerSeries Finset
noncomputable section

def AbsCoeffLE (p q : PowerSeries ℝ) : Prop := ∀ n, |coeff n p| ≤ coeff n q
lemma AbsCoeffLE.nonneg {p q : PowerSeries ℝ} (h : AbsCoeffLE p q) (n : ℕ) : 0≤coeff n q := (abs_nonneg _).trans (h n)
lemma AbsCoeffLE.mul {p q r s : PowerSeries ℝ} (h : AbsCoeffLE p q) (g : AbsCoeffLE r s) : AbsCoeffLE (p*r) (q*s) := by
  intro n
  simp only [coeff_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ij _ => by
    rw [abs_mul]
    exact mul_le_mul (h ij.1) (g ij.2) (abs_nonneg _) (h.nonneg _)))
lemma AbsCoeffLE.one : AbsCoeffLE (1:PowerSeries ℝ) 1 := by
  intro n
  simp only [coeff_one]
  split_ifs <;> norm_num
lemma AbsCoeffLE.pow {p q : PowerSeries ℝ} (h : AbsCoeffLE p q) (m : ℕ) : AbsCoeffLE (p^m) (q^m) := by
  induction m with
  | zero => simpa using AbsCoeffLE.one
  | succ m ih => simpa only [pow_succ] using ih.mul h
lemma AbsCoeffLE.subst {p q r s : PowerSeries ℝ} (h : AbsCoeffLE p q) (g : AbsCoeffLE r s)
    (hr : constantCoeff r=0) (hs : constantCoeff s=0) : AbsCoeffLE (p.subst r) (q.subst s) := by
  intro n
  rw [coeff_subst_range _ _ hr,coeff_subst_range _ _ hs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m _ => by
    rw [abs_mul]
    exact mul_le_mul (h m) (g.pow m n) (abs_nonneg _) (h.nonneg _)))

lemma coeff_mul_range (p q : PowerSeries ℝ) (n : ℕ) :
    coeff n (p*q)=∑ k ∈ range (n+1), coeff k p*coeff (n-k) q := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma coeff_inverse_geometric (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    (PowerSeries.mk (fun _ : ℕ => (1:ℝ))).subst q = (1-q)⁻¹ := by
  have hh : (1-(X:PowerSeries ℝ))*(PowerSeries.mk (fun _ : ℕ => (1:ℝ)))=(1:PowerSeries ℝ) := by
    ext n
    cases n <;> simp [sub_mul, coeff_succ_X_mul, coeff_C]
  have h := congrArg (fun p : PowerSeries ℝ => p.subst q) hh
  have hq' := HasSubst.of_constantCoeff_zero hq
  have hone : (1:PowerSeries ℝ).subst q=1 := by rw [←coe_substAlgHom hq',map_one]
  rw [subst_mul hq',subst_sub hq',hone,subst_X hq'] at h
  calc
    _ = (1-q)⁻¹*((1-q)*(PowerSeries.mk (fun _ : ℕ => (1:ℝ))).subst q) := by
      rw [←mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [hq]),one_mul]
    _ = _ := by rw [h,mul_one]

lemma geometric_subst_majorant (p q : PowerSeries ℝ) (hq : constantCoeff q=0)
    (C : ℝ) (hC : 0≤C) (hp : ∀ m, |coeff m p|≤C)
    (hqn : ∀ n, 0≤coeff n q) :
    AbsCoeffLE (p.subst q) (PowerSeries.C C*(1-q)⁻¹) := by
  have hqq : AbsCoeffLE q q := fun n => by rw [abs_of_nonneg (hqn n)]
  have h := AbsCoeffLE.subst (p:=p) (q:=PowerSeries.mk (fun _ => C)) (by simpa [AbsCoeffLE] using hp) hqq hq hq
  have he : PowerSeries.mk (fun _ : ℕ => C) = PowerSeries.C C*PowerSeries.mk (fun _ : ℕ => (1:ℝ)) := by ext n; simp
  rw [he,subst_mul (HasSubst.of_constantCoeff_zero hq),subst_C,coeff_inverse_geometric q hq] at h
  exact h
end
end A264946Proof
