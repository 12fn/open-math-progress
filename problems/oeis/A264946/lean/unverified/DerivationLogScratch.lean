import Mathlib
namespace A264946Proof
variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
lemma derivation_log_mul (D : Derivation ℝ K K) (a b : K) (ha : a≠0) (hb : b≠0) :
    D (a*b)/(a*b)=D a/a+D b/b := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring
lemma derivation_log_div (D : Derivation ℝ K K) (a b : K) (ha : a≠0) (hb : b≠0) :
    D (a/b)/(a/b)=D a/a-D b/b := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring
lemma derivation_log_two (D : Derivation ℝ K K) (a : K) (ha : a≠0) :
    D (a^2)/(a^2)=2*D a/a := by
  rw [Derivation.leibniz_pow]
  norm_num only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
  field_simp
lemma derivation_log_three (D : Derivation ℝ K K) (a : K) (ha : a≠0) :
    D (a^3)/(a^3)=3*D a/a := by
  rw [Derivation.leibniz_pow]
  norm_num only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub]
  field_simp
end A264946Proof
