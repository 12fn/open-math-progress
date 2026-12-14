namespace A264946Proof
open MvPolynomial
noncomputable section

lemma mixed_power_1 (m : ℕ) :
  coeff (exponent3 (2*m+1) (2*m+1) (2*m+1))
    ((X 0+X 1+X 2)^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) =
    1*triCoeff (m+0) (m+0) (m+1)+1*triCoeff (m+0) (m+1) (m+0)+1*triCoeff (m+1) (m+0) (m+0) := by
  have h0 := coeff_mixed_X 0 0 1 m
  rw [show 2*m+0+0+1=2*m+1 by omega, show 3*m+0+0+1=3*m+1 by omega] at h0
  have h1 := coeff_mixed_X 0 1 0 m
  rw [show 2*m+0+1+0=2*m+1 by omega, show 3*m+0+1+0=3*m+1 by omega] at h1
  have h2 := coeff_mixed_X 1 0 0 m
  rw [show 2*m+1+0+0=2*m+1 by omega, show 3*m+1+0+0=3*m+1 by omega] at h2
  have hp : ((X 0+X 1+X 2)^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) =
    C (1:ℝ)*(X 0^0*X 1^0*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1))+C (1:ℝ)*(X 0^0*X 1^1*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1))+C (1:ℝ)*(X 0^1*X 1^0*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) := by norm_num only [map_ofNat, map_one]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, h0, h1, h2]

lemma mixed_power_2 (m : ℕ) :
  coeff (exponent3 (2*m+2) (2*m+2) (2*m+2))
    ((X 0+X 1+X 2)^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) =
    1*triCoeff (m+0) (m+0) (m+2)+2*triCoeff (m+0) (m+1) (m+1)+1*triCoeff (m+0) (m+2) (m+0)+2*triCoeff (m+1) (m+0) (m+1)+2*triCoeff (m+1) (m+1) (m+0)+1*triCoeff (m+2) (m+0) (m+0) := by
  have h0 := coeff_mixed_X 0 0 2 m
  rw [show 2*m+0+0+2=2*m+2 by omega, show 3*m+0+0+2=3*m+2 by omega] at h0
  have h1 := coeff_mixed_X 0 1 1 m
  rw [show 2*m+0+1+1=2*m+2 by omega, show 3*m+0+1+1=3*m+2 by omega] at h1
  have h2 := coeff_mixed_X 0 2 0 m
  rw [show 2*m+0+2+0=2*m+2 by omega, show 3*m+0+2+0=3*m+2 by omega] at h2
  have h3 := coeff_mixed_X 1 0 1 m
  rw [show 2*m+1+0+1=2*m+2 by omega, show 3*m+1+0+1=3*m+2 by omega] at h3
  have h4 := coeff_mixed_X 1 1 0 m
  rw [show 2*m+1+1+0=2*m+2 by omega, show 3*m+1+1+0=3*m+2 by omega] at h4
  have h5 := coeff_mixed_X 2 0 0 m
  rw [show 2*m+2+0+0=2*m+2 by omega, show 3*m+2+0+0=3*m+2 by omega] at h5
  have hp : ((X 0+X 1+X 2)^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) =
    C (1:ℝ)*(X 0^0*X 1^0*X 2^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (2:ℝ)*(X 0^0*X 1^1*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (1:ℝ)*(X 0^0*X 1^2*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (2:ℝ)*(X 0^1*X 1^0*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (2:ℝ)*(X 0^1*X 1^1*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (1:ℝ)*(X 0^2*X 1^0*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) := by norm_num only [map_ofNat, map_one]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, h0, h1, h2, h3, h4, h5]

lemma mixed_power_3 (m : ℕ) :
  coeff (exponent3 (2*m+3) (2*m+3) (2*m+3))
    ((X 0+X 1+X 2)^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) =
    1*triCoeff (m+0) (m+0) (m+3)+3*triCoeff (m+0) (m+1) (m+2)+3*triCoeff (m+0) (m+2) (m+1)+1*triCoeff (m+0) (m+3) (m+0)+3*triCoeff (m+1) (m+0) (m+2)+6*triCoeff (m+1) (m+1) (m+1)+3*triCoeff (m+1) (m+2) (m+0)+3*triCoeff (m+2) (m+0) (m+1)+3*triCoeff (m+2) (m+1) (m+0)+1*triCoeff (m+3) (m+0) (m+0) := by
  have h0 := coeff_mixed_X 0 0 3 m
  rw [show 2*m+0+0+3=2*m+3 by omega, show 3*m+0+0+3=3*m+3 by omega] at h0
  have h1 := coeff_mixed_X 0 1 2 m
  rw [show 2*m+0+1+2=2*m+3 by omega, show 3*m+0+1+2=3*m+3 by omega] at h1
  have h2 := coeff_mixed_X 0 2 1 m
  rw [show 2*m+0+2+1=2*m+3 by omega, show 3*m+0+2+1=3*m+3 by omega] at h2
  have h3 := coeff_mixed_X 0 3 0 m
  rw [show 2*m+0+3+0=2*m+3 by omega, show 3*m+0+3+0=3*m+3 by omega] at h3
  have h4 := coeff_mixed_X 1 0 2 m
  rw [show 2*m+1+0+2=2*m+3 by omega, show 3*m+1+0+2=3*m+3 by omega] at h4
  have h5 := coeff_mixed_X 1 1 1 m
  rw [show 2*m+1+1+1=2*m+3 by omega, show 3*m+1+1+1=3*m+3 by omega] at h5
  have h6 := coeff_mixed_X 1 2 0 m
  rw [show 2*m+1+2+0=2*m+3 by omega, show 3*m+1+2+0=3*m+3 by omega] at h6
  have h7 := coeff_mixed_X 2 0 1 m
  rw [show 2*m+2+0+1=2*m+3 by omega, show 3*m+2+0+1=3*m+3 by omega] at h7
  have h8 := coeff_mixed_X 2 1 0 m
  rw [show 2*m+2+1+0=2*m+3 by omega, show 3*m+2+1+0=3*m+3 by omega] at h8
  have h9 := coeff_mixed_X 3 0 0 m
  rw [show 2*m+3+0+0=2*m+3 by omega, show 3*m+3+0+0=3*m+3 by omega] at h9
  have hp : ((X 0+X 1+X 2)^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) =
    C (1:ℝ)*(X 0^0*X 1^0*X 2^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^0*X 1^1*X 2^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^0*X 1^2*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (1:ℝ)*(X 0^0*X 1^3*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^1*X 1^0*X 2^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (6:ℝ)*(X 0^1*X 1^1*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^1*X 1^2*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^2*X 1^0*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^2*X 1^1*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (1:ℝ)*(X 0^3*X 1^0*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) := by norm_num only [map_ofNat, map_one]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
end
end A264946Proof
