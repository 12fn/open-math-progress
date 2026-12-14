namespace A264946Proof
open PowerSeries
noncomputable section

def rationalPolynomial : Polynomial ℝ := -15*Polynomial.X^3*(44*Polynomial.X^2-48*Polynomial.X+37)
def betaFPolynomial : Polynomial ℝ := 18*Polynomial.X^2*(1-2*Polynomial.X)*(4*Polynomial.X+1)^2*(10*Polynomial.X^3-6*Polynomial.X^2+12*Polynomial.X+1)
def betaHPolynomial : Polynomial ℝ := -3*(1-2*Polynomial.X)*(4*Polynomial.X+1)^2*(96*Polynomial.X^8-1088*Polynomial.X^7-704*Polynomial.X^6-984*Polynomial.X^5-1090*Polynomial.X^4-406*Polynomial.X^3-54*Polynomial.X^2-2*Polynomial.X+1)
def geomMinusTwo : PowerSeries ℝ := mk (fun n => (-2:ℝ)^n)
def rationalShift : PowerSeries ℝ := rationalPolynomial.eval₂ C X*geomTwo*geomMinusTwo
def betaShift : PowerSeries ℝ :=
  betaFPolynomial.eval₂ C X*geomMinusTwo*(baseA⁻¹)^2*hyperSeries.subst betaPull+
  betaHPolynomial.eval₂ C X*geomMinusTwo^3*(baseA⁻¹)^2*hyperTheta.subst betaPull

lemma geom_inverse (r : ℝ) : (1-C r*X)*mk (fun n => r^n)=(1:PowerSeries ℝ) := by
  ext n
  cases n with
  | zero => simp [sub_mul]
  | succ n => simp only [sub_mul,one_mul,map_sub,mul_assoc,coeff_C_mul,coeff_succ_X_mul,coeff_mk,pow_succ,coeff_one]; norm_num; ring

lemma geomTwo_bound : ExpBound geomTwo := by
  have he : geomTwo=mk (fun n => (2:ℝ)^n) := by
    ext n
    simp [geomTwo,coeff_rescale,invOneSubPow_val_succ_eq_mk_add_choose ℝ 0]
  rw [he]
  exact ExpBound.geom 2 (by norm_num)
lemma cubeD_inverse_bound : ExpBound (cubeD⁻¹) := by
  apply ExpBound.of_bound 1 (by norm_num)
  intro n
  simp only [one_mul]
  apply inverse_coefficient_bound (C 8*X^3) (by simp) _ n
  intro m
  have he (k : ℕ) : |coeff (k+1) (C (8:ℝ)*X^3)|/7^(k+1) = if k=2 then 8/343 else 0 := by
    simp only [coeff_C_mul,coeff_X_pow]
    by_cases hk : k=2
    · subst k; norm_num
    · have h : k+1≠3 := by omega
      simp [hk,h]
  simp_rw [he]
  simp only [Finset.sum_ite_eq',Finset.mem_range]
  split_ifs <;> norm_num
lemma baseA_inverse_bound : ExpBound (baseA⁻¹) := by
  have hA : baseA≠0 := by intro h; have hc:=congrArg constantCoeff h; norm_num [baseA] at hc
  have he : baseA⁻¹=(1-2*X)*cubeD⁻¹ := by
    apply mul_left_cancel₀ hA
    have hh : baseA*(1-2*X)=cubeD := by simp only [baseA,cubeD,map_ofNat]; ring
    rw [PowerSeries.mul_inv_cancel _ (by simp [baseA]),←mul_assoc,hh,PowerSeries.mul_inv_cancel _ (by rw [cubeD_constant]; norm_num)]
  rw [he]
  have hp : ExpBound (1-2*X) := by simpa only [map_one,map_ofNat] using (ExpBound.C 1).sub ((ExpBound.C 2).mul ExpBound.X)
  exact hp.mul cubeD_inverse_bound

lemma beta_hyper_bounds : ExpBound (hyperSeries.subst betaPull) ∧ ExpBound (hyperTheta.subst betaPull) := by
  obtain ⟨C,hC,hF,hH⟩ := hyperCoeff_bounds
  have hinv : ExpBound (1-PowerSeries.C 27*betaMajor)⁻¹ := by
    rw [betaMajor_inverse]
    have hd : ExpBound cubeD := (by simpa [cubeD] using (ExpBound.C 1).sub ((ExpBound.C 8).mul (ExpBound.X.pow 3)))
    exact (hd.pow 3).mul (ExpBound.of_bound 1 (by norm_num) (by simpa using betaMajor_inverse_bound))
  have hm := (ExpBound.C C).mul hinv
  exact ⟨ExpBound.of_absLE (scaled_subst_majorant _ _ _ betaPull_constant betaMajor_constant betaPull_majorant C hC hF) hm,
    ExpBound.of_absLE (scaled_subst_majorant _ _ _ betaPull_constant betaMajor_constant betaPull_majorant C hC hH) hm⟩

lemma rationalShift_bound : ExpBound rationalShift :=
  ((ExpBound.polynomial rationalPolynomial).mul geomTwo_bound).mul (ExpBound.geom (-2) (by norm_num))
lemma betaShift_bound : ExpBound betaShift := by
  have hg : ExpBound geomMinusTwo := ExpBound.geom (-2) (by norm_num)
  exact ((((ExpBound.polynomial betaFPolynomial).mul hg).mul (baseA_inverse_bound.pow 2)).mul beta_hyper_bounds.1).add
    ((((ExpBound.polynomial betaHPolynomial).mul (hg.pow 3)).mul (baseA_inverse_bound.pow 2)).mul beta_hyper_bounds.2)
end
end A264946Proof
