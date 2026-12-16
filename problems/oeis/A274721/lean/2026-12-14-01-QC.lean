import QA
import QB
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m i : ℕ} {c a b : GaussianInt} {P : GaussianInt[X]}

theorem coeff_powers (ha : a ≠ 0) (hd : P.natDegree ≤ d)
    (hp : (C a * X - C b)^m ∣ P) (i : ℕ) :
    a^(m+i-d) * b^(m-i) ∣ P.coeff i := by
  obtain ⟨Q,rfl⟩ := hp
  by_cases hq : Q = 0
  · simp [hq]
  have hn : (C a*X-C b).natDegree = 1 := by
    rw [natDegree_sub_C,natDegree_C_mul_X _ ha]
  have hz : C a * X - C b ≠ 0 := by intro e; simp [e] at hn
  rw [natDegree_mul (pow_ne_zero m hz) hq,natDegree_pow,hn,mul_one] at hd
  rw [coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨j,k⟩ hj
  have h : j+k=i := by simpa using hj
  change _ ∣ ((C a * X - C b)^m).coeff j * Q.coeff k
  by_cases hk : Q.natDegree < k
  · rw [coeff_eq_zero_of_natDegree_lt hk,mul_zero]
    exact dvd_zero _
  apply dvd_mul_of_dvd_left
  rw [sub_eq_add_neg,add_comm (C a * X),← map_neg,coeff_affine]
  have he : a^(m+i-d) ∣ a^j := pow_dvd_pow _ (by omega)
  have hf : b^(m-i) ∣ (-b)^(m-j) := by
    rw [neg_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  rw [mul_comm _ (a^j)]
  exact mul_dvd_mul he (dvd_mul_of_dvd_left hf _)

theorem lead_power (ha : a ≠ 0) (hp : (C a * X - C b)^m ∣ P) :
    a^m ∣ P.leadingCoeff := by
  have h := coeff_powers ha le_rfl hp P.natDegree
  rw [Nat.add_sub_cancel,coeff_natDegree] at h
  exact (dvd_mul_right _ _).trans h

end
end OMA.A274721.Interpolation.SmallPoly
