import Mathlib
namespace A264946Proof
open PowerSeries Finset
noncomputable section
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

def seriesLinear (f : K →ₗ[R] R) (p : PowerSeries K) : PowerSeries R :=
  mk (fun n => f (coeff n p))

@[simp] lemma coeff_seriesLinear (f : K →ₗ[R] R) (p : PowerSeries K) (n : ℕ) :
    coeff n (seriesLinear f p) = f (coeff n p) := coeff_mk _ _

lemma seriesLinear_add (f : K →ₗ[R] R) (p q : PowerSeries K) :
    seriesLinear f (p+q) = seriesLinear f p + seriesLinear f q := by ext; simp
lemma seriesLinear_sub (f : K →ₗ[R] R) (p q : PowerSeries K) :
    seriesLinear f (p-q) = seriesLinear f p - seriesLinear f q := by ext; simp

lemma seriesLinear_scalar_mul (f : K →ₗ[R] R) (p : PowerSeries R) (q : PowerSeries K) :
    seriesLinear f (p.map (algebraMap R K)*q) = p*seriesLinear f q := by
  ext n
  simp only [coeff_seriesLinear, coeff_mul, map_sum, coeff_map]
  apply sum_congr rfl
  intro i hi
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma coeff_subst_range_general (p q : PowerSeries K) (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n (p.subst q) = ∑ m ∈ range (n+1), coeff m p * coeff n (q^m) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hq)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro m hm
  by_contra hn
  have hmn : n < m := by simpa using hn
  have he : coeff n (q^m) = 0 := coeff_of_lt_order _
    ((show (n:ℕ∞) < m by exact_mod_cast hmn).trans_le (le_order_pow_of_constantCoeff_eq_zero m hq))
  exact hm (by simp [he])

lemma seriesLinear_subst (f : K →ₗ[R] R) (p : PowerSeries K) (q : PowerSeries R)
    (hq : constantCoeff q = 0) :
    seriesLinear f (p.subst (q.map (algebraMap R K))) = (seriesLinear f p).subst q := by
  have hq' : constantCoeff (q.map (algebraMap R K)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hq, map_zero]
  ext n
  simp only [coeff_seriesLinear, coeff_subst_range_general _ _ hq',
    coeff_subst_range_general _ _ hq, map_sum, ← map_pow, coeff_map]
  apply sum_congr rfl
  intro m hm
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
end
end A264946Proof
