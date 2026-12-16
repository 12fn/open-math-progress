import Bridge
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def denominator (s : Multiset ℕ) := (s.map Nat.factorial).prod

lemma count_exact (s : Multiset ℕ) : (sigPoly s).natDegree = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons a s ih =>
    have h (i : ℕ) (_ : i ∈ Finset.range a) : (X + C (i : ℚ)) ≠ 0 := by
      simpa using X_sub_C_ne_zero (-(i : ℚ))
    have hn := sigPoly_ne_zero s
    unfold sigPoly at ih hn ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      natDegree_mul (factor_ne_zero a) hn, ih,
      natDegree_mul (C_ne_zero.mpr (inv_ne_zero (by positivity))) (Finset.prod_ne_zero_iff.mpr h),
      natDegree_C, zero_add, natDegree_prod _ _ h]
    simp only [natDegree_X_add_C]
    simp

lemma leading_count (s : Multiset ℕ) : (sigPoly s).leadingCoeff * (denominator s : ℚ) = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPoly, denominator]
  | cons a s ih =>
    unfold sigPoly denominator at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Nat.cast_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_prod]
    simp only [leadingCoeff_X_add_C, Finset.prod_const_one, mul_one]
    rw [mul_mul_mul_comm, inv_mul_cancel₀ (by positivity), one_mul, ih]

lemma gen_at_one (d : ℕ) (f : ℕ → ℤ) :
    (gen d f).eval 1 = (fwdDiff 1)^[d] f 0 := by
  induction d generalizing f with
  | zero => simp [gen]
  | succ d ih => simp [gen, Function.iterate_succ_apply, ih]

lemma count_discrete (s : Multiset ℕ) (k i : ℕ) :
    (((fwdDiff 1)^[k] (counts s) i : ℤ) : ℚ) =
      (fwdDiff 1)^[k] (sigPoly s).eval ((i : ℚ)+1) := by
  induction k generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply, ← Nat.cast_succ, sigPoly_eval_nat s (Nat.succ_pos i)]
    simp [counts]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [fwdDiff, Int.cast_sub, ih, Nat.cast_add, Nat.cast_one]

lemma top_count (s : Multiset ℕ) :
    (gen s.sum (counts s)).eval 1 * (denominator s : ℤ) = s.sum.factorial := by
  rw [gen_at_one]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, count_discrete, ← count_exact s,
    Polynomial.fwdDiff_iter_degree_eq_factorial, Pi.smul_apply, smul_eq_mul,
    count_exact, Int.cast_natCast, Int.cast_natCast]
  rw [mul_right_comm, leading_count, one_mul]
  simp


lemma radix_at_one {s : Multiset ℕ} (hd : 0 < s.sum) :
    (radix s).eval 1 * (denominator s : ℤ) = -(s.sum.factorial : ℤ) := by
  simp [radix, zero_pow hd.ne', top_count]

lemma radix_at_zero (s : Multiset ℕ) : (radix s).eval 0 = 1 := by
  simp [radix]

lemma factor_unit {s : Multiset ℕ} {q : ℤ[X]} (hq : q ∣ radix s) :
    IsUnit (q.eval 0) := by
  obtain ⟨g,hg⟩ := hq
  have h := radix_at_zero s
  rw [hg, eval_mul] at h
  exact isUnit_iff_dvd_one.mpr ⟨_,h.symm⟩

end
end Granvik
