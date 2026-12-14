namespace A264946Proof
open PowerSeries
noncomputable section
lemma normalize_subst (f : PowerSeries ℝ) (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    (mk (fun m => coeff m f/(27:ℝ)^m)).subst (C 27*q)=f.subst q := by
  ext n
  rw [coeff_subst_range _ _ (by simp [hq]),coeff_subst_range _ _ hq]
  apply Finset.sum_congr rfl
  intro m hm
  rw [coeff_mk,mul_pow,←map_pow,coeff_C_mul]
  field_simp
lemma normalized_alpha : normalizedHyperSeries.subst alphaNorm=hyperSeries.subst alphaPull := by
  have he : alphaNorm=C 27*alphaPull := by simp only [alphaNorm,alphaPull,map_ofNat]; ring
  rw [he]
  simpa only [normalizedHyperSeries,hyperSeries,coeff_mk] using normalize_subst hyperSeries alphaPull alphaPull_constant
lemma lower_alpha : normalizedLowerSeries.subst alphaNorm=
    (1-C 27*alphaPull)*hyperTheta.subst alphaPull := by
  have he : alphaNorm=C 27*alphaPull := by simp only [alphaNorm,alphaPull,map_ofNat]; ring
  rw [he]
  have hn := normalize_subst (mk lowerCoeff) alphaPull alphaPull_constant
  simp only [coeff_mk] at hn
  change normalizedLowerSeries.subst (C 27*alphaPull)=(mk lowerCoeff).subst alphaPull at hn
  rw [hn,←hyperTheta_identity]
  have ha := HasSubst.of_constantCoeff_zero alphaPull_constant
  have hone : (1:PowerSeries ℝ).subst alphaPull=1 := by rw [←coe_substAlgHom ha,map_one]
  rw [subst_mul ha,subst_sub ha,hone,subst_mul ha,subst_C,subst_X ha]
  rfl
end
end A264946Proof
