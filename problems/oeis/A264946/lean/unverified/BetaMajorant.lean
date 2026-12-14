namespace A264946Proof
open PowerSeries
noncomputable section

def betaSigned : PowerSeries ℝ := 1-C 2*X-C 8*X^2+C 16*X^3+C 16*X^4-C 32*X^5
def betaAbsolute : PowerSeries ℝ := 1+C 2*X+C 8*X^2+C 16*X^3+C 16*X^4+C 32*X^5
def cubeD : PowerSeries ℝ := 1-C 8*X^3
def betaMajor : PowerSeries ℝ := X^2*betaAbsolute*(cubeD⁻¹)^3

lemma betaSigned_abs : AbsCoeffLE betaSigned betaAbsolute := by
  intro n
  by_cases hn : n≤5
  · interval_cases n <;> (simp only [betaSigned,betaAbsolute,map_add,map_sub,coeff_C_mul,coeff_X_pow,coeff_one,coeff_X]; norm_num)
  · have h0 : n≠0 := by omega
    have h1 : n≠1 := by omega
    have h2 : n≠2 := by omega
    have h3 : n≠3 := by omega
    have h4 : n≠4 := by omega
    have h5 : n≠5 := by omega
    simp only [betaSigned,betaAbsolute,map_add,map_sub,coeff_C_mul,coeff_X_pow,coeff_one,coeff_X]
    simp [h0,h1,h2,h3,h4,h5]

lemma cubeD_constant : constantCoeff cubeD=1 := by simp [cubeD]
lemma cubeD_inverse_nonneg : CoeffNonneg (cubeD⁻¹) := by
  apply CoeffNonneg.inv_one_sub
  · intro n
    simp only [coeff_C_mul,coeff_X_pow]
    split_ifs <;> norm_num
  · simp

lemma betaPull_signed : betaPull=X^2*betaSigned*(cubeD⁻¹)^3 := by
  have hA : baseA≠0 := by intro h; have hc:=congrArg constantCoeff h; norm_num [baseA] at hc
  have hbase : baseA*(1-2*X)=cubeD := by simp only [baseA,cubeD,map_ofNat]; ring
  have hInv : baseA⁻¹=(1-2*X)*cubeD⁻¹ := by
    apply mul_left_cancel₀ hA
    rw [PowerSeries.mul_inv_cancel _ (by simp [baseA]),←mul_assoc,hbase,PowerSeries.mul_inv_cancel _ (by rw [cubeD_constant]; norm_num)]
  have hs : (1+2*X)^2*(1-2*X)^3=betaSigned := by
    simp only [betaSigned,map_ofNat]
    ring
  unfold betaPull
  rw [hInv,mul_pow]
  rw [show X^2*(1+2*X)^2*((1-2*X)^3*(cubeD⁻¹)^3)=X^2*((1+2*X)^2*(1-2*X)^3)*(cubeD⁻¹)^3 by ring,hs]

lemma betaPull_majorant : AbsCoeffLE betaPull betaMajor := by
  rw [betaPull_signed]
  have hX : AbsCoeffLE (X:PowerSeries ℝ) X := by
    intro n
    simp only [coeff_X]
    split_ifs <;> norm_num
  exact ((hX.pow 2).mul betaSigned_abs).mul ((cubeD_inverse_nonneg.pow 3).absLE)

lemma betaMajor_constant : constantCoeff betaMajor=0 := by simp [betaMajor]

lemma betaMajor_inverse : (1-C 27*betaMajor)⁻¹=cubeD^3*(1-betaMajorP)⁻¹ := by
  have hi : cubeD⁻¹*cubeD=1 := PowerSeries.inv_mul_cancel _ (by rw [cubeD_constant]; norm_num)
  have hd : (1-C 27*betaMajor)*cubeD^3=1-betaMajorP := by
    calc
      _ = cubeD^3-C 27*X^2*betaAbsolute*(cubeD⁻¹*cubeD)^3 := by unfold betaMajor; ring
      _ = cubeD^3-C 27*X^2*betaAbsolute := by rw [hi]; ring
      _ = _ := by simp only [cubeD,betaAbsolute,betaMajorP,map_ofNat]; ring
  have hz : (1-C 27*betaMajor)≠0 := by
    intro h
    have hc:=congrArg constantCoeff h
    norm_num [betaMajor_constant] at hc
  apply mul_left_cancel₀ hz
  rw [PowerSeries.mul_inv_cancel _ (by simp [betaMajor_constant]),←mul_assoc,hd,
    PowerSeries.mul_inv_cancel _ (by simp [betaMajorP])]

lemma hyperCoeff_bounds : ∃ C : ℝ, 0≤C ∧
    (∀ m, |coeff m hyperSeries|≤C*(27:ℝ)^m) ∧ (∀ m, |coeff m hyperTheta|≤C*(27:ℝ)^m) := by
  obtain ⟨A,hA,hboundA⟩ := (Metric.isBounded_range_of_tendsto _ hyperCoeff_scaled_limit_zero).exists_pos_norm_le
  obtain ⟨B,hB,hboundB⟩ := (Metric.isBounded_range_of_tendsto _ hyperCoeff_limit).exists_pos_norm_le
  refine ⟨A+B,by positivity,?_,?_⟩
  · intro m
    have h := hboundA _ ⟨m,rfl⟩
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)<27^m)] at h
    have hh := (div_le_iff₀ (by positivity : (0:ℝ)<27^m)).mp h
    simp only [hyperSeries,coeff_mk]
    nlinarith [show (0:ℝ)<27^m by positivity]
  · intro m
    have h := hboundB _ ⟨m,rfl⟩
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)<27^m)] at h
    have hh := (div_le_iff₀ (by positivity : (0:ℝ)<27^m)).mp h
    simp only [hyperTheta,coeff_mk]
    rw [mul_comm] at hh
    nlinarith [show (0:ℝ)<27^m by positivity]
end
end A264946Proof
