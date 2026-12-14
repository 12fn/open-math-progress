namespace A264946Proof
open Finset HahnSeries
noncomputable section
abbrev LSeries := LaurentSeries ℝ
instance : CharZero LSeries := charZero_of_injective_ringHom HahnSeries.C_injective

def laurentThetaLinear : LSeries →ₗ[ℝ] LSeries where
  toFun f := ⟨fun n => (n:ℝ)*f.coeff n, f.isPWO_support.mono (by
    intro n hn
    exact fun he => hn (by simp [he]))⟩
  map_add' f g := by ext n; simp [mul_add]
  map_smul' r f := by ext n; simp; ring

@[simp] lemma laurentTheta_coeff (f : LSeries) (n : ℤ) :
    (laurentThetaLinear f).coeff n=(n:ℝ)*f.coeff n := rfl

lemma laurentTheta_support (f : LSeries) : (laurentThetaLinear f).support ⊆ f.support := by
  intro n hn
  exact fun he => hn (by simp [he])

lemma laurentTheta_mul (f g : LSeries) :
    laurentThetaLinear (f*g)=f*laurentThetaLinear g+g*laurentThetaLinear f := by
  rw [mul_comm g (laurentThetaLinear f)]
  ext n
  rw [laurentTheta_coeff, coeff_add, coeff_mul,
    coeff_mul_right' g.isPWO_support (laurentTheta_support g),
    coeff_mul_left' f.isPWO_support (laurentTheta_support f)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have hij' := (Finset.mem_antidiagonal.mp hij).2.2
  simp only [laurentTheta_coeff]
  rw [← hij', Int.cast_add]
  ring

def laurentTheta : Derivation ℝ LSeries LSeries where
  toFun := fun f => laurentThetaLinear f
  map_add' f g := by ext n; simp [mul_add]
  map_smul' c f := by
    change laurentThetaLinear (algebraMap ℝ LSeries c*f)=c • laurentThetaLinear f
    ext n
    simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul]
  map_one_eq_zero' := by ext n; simp [laurentTheta_coeff, HahnSeries.coeff_one]
  leibniz' f g := by
    change laurentThetaLinear (f*g)=f*laurentThetaLinear g+g*laurentThetaLinear f
    exact laurentTheta_mul f g

lemma laurentTheta_single (n : ℤ) (r : ℝ) :
    laurentTheta (single n r) = single n ((n:ℝ)*r) := by
  ext m
  change (m:ℝ)*(single n r : LSeries).coeff m = _
  simp only [coeff_single]
  split_ifs with h <;> simp_all

lemma laurentTheta_X : laurentTheta (HahnSeries.ofPowerSeries ℤ ℝ PowerSeries.X) =
    HahnSeries.ofPowerSeries ℤ ℝ PowerSeries.X := by
  rw [HahnSeries.ofPowerSeries_X, laurentTheta_single]
  norm_num
end
end A264946Proof
