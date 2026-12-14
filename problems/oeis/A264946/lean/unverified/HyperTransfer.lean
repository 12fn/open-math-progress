namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

def normalizedHyperSeries : PowerSeries ℝ := mk (fun m => hyperCoeff m / 27^m)
def normalizedLowerSeries : PowerSeries ℝ := mk (fun m => lowerCoeff m / 27^m)

lemma dominant_hyper_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (normalizedHyperSeries.subst alphaNorm)/8^n)
      atTop (𝓝 (Real.sqrt 3/(2*Real.pi))) := by
  apply alpha_coefficient_transfer
  convert hyperCoeff_limit using 1
  ext m
  simp only [normalizedHyperSeries, coeff_mk]
  ring

lemma lower_hyper_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (normalizedLowerSeries.subst alphaNorm)/8^n)
      atTop (𝓝 0) := by
  apply alpha_coefficient_transfer
  convert lowerCoeff_limit using 1
  ext m
  simp only [normalizedLowerSeries, coeff_mk]
  ring
end
end A264946Proof
