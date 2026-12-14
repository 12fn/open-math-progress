import Mathlib
namespace A401895
open Polynomial

/-- An integer polynomial with coefficients of absolute value less than
the evaluation base cannot vanish there unless all coefficients vanish. -/
theorem poly_radix_injective {f : ℤ[X]} {q : ℤ} (qp : 1 < q)
    (bound : ∀ i, |f.coeff i| < q) (zero : f.eval q = 0) : f = 0 := by
  have peel (h : ℤ[X]) (hv : h.eval q = 0) (hb : ∀ i, |h.coeff i| < q) :
      h.coeff 0=0 ∧ h.divX.eval q=0 := by
    have e := congrArg (Polynomial.eval q) h.divX_mul_X_add
    simp only [eval_add,eval_mul,eval_X,eval_C,hv] at e
    have div : q ∣ h.coeff 0 := ⟨-h.divX.eval q,by linarith⟩
    have cn : h.coeff 0=0 := by
      by_contra hn
      exact (not_le_of_gt (hb 0)) (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr div))
    rw [cn,add_zero] at e
    exact ⟨cn,(mul_eq_zero.mp e).resolve_right (by omega)⟩
  have all (n : ℕ) (h : ℤ[X]) (hv : h.eval q = 0) (hb : ∀ i, |h.coeff i| < q) : h.coeff n=0 := by
    induction n generalizing h with
    | zero => exact (peel h hv hb).1
    | succ n ih =>
      simpa only [coeff_divX] using ih h.divX (peel h hv hb).2 (fun i => by rw [coeff_divX];exact hb _)
  ext i
  simpa only [coeff_zero] using all i f zero bound

private theorem equal_factor_abs {a b c d : ℤ} (prod : |a| * |b|=|c| * |d|)
    (apos : a ≠ 0) (bpos : b ≠ 0) (ca : c ∣ a) (db : d ∣ b) : |c|=|a| := by
  have cle := Int.le_of_dvd (abs_pos.mpr apos) ((abs_dvd _ _).mpr ((dvd_abs _ _).mpr ca))
  have dle := Int.le_of_dvd (abs_pos.mpr bpos) ((abs_dvd _ _).mpr ((dvd_abs _ _).mpr db))
  by_contra hn
  have low : |c| < |a| := by omega
  have high := mul_lt_mul_of_pos_right low (abs_pos.mpr bpos)
  have le := mul_le_mul_of_nonneg_left dle (abs_nonneg c)
  linarith only [high,le,prod]

/-- The constant and leading coefficients of any integral factor of a
scalar multiple of X^m−1 have the same absolute value. -/
theorem geometric_factor_ends {u v : ℤ[X]} {c : ℤ} {m : ℕ} (mp : 0 < m) (cp : c ≠ 0)
    (fact : u*v=C c*(X^m-1)) : |u.coeff 0|=|u.leadingCoeff| := by
  have mon : (X^m-1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 mp.ne'
  have lc := congrArg Polynomial.leadingCoeff fact
  simp only [leadingCoeff_mul, leadingCoeff_C, mon.leadingCoeff, mul_one] at lc
  have coeff := congrArg (fun f : ℤ[X] => f.coeff 0) fact
  simp [Ne.symm mp.ne'] at coeff
  have content := congrArg (fun f : ℤ[X] => |f.content|) fact
  rw [content_mul,content_C_mul,mon.isPrimitive.content_eq_one,mul_one] at content
  simp only [abs_mul] at content
  have norm : |normalize c| = |c| := by rw [←Int.abs_eq_normalize, abs_abs]
  rw [norm] at content
  have led : |u.leadingCoeff| * |v.leadingCoeff|=|u.content| * |v.content| := by rw [content,←abs_mul,lc]
  have bot : |u.coeff 0| * |v.coeff 0|=|u.content| * |v.content| := by rw [content,←abs_mul,coeff,abs_neg]
  have ulc : u.leadingCoeff ≠ 0 := by intro e;rw [e,zero_mul] at lc;exact cp lc.symm
  have vlc : v.leadingCoeff ≠ 0 := by intro e;rw [e,mul_zero] at lc;exact cp lc.symm
  have u0 : u.coeff 0 ≠ 0 := by intro e; rw [e,zero_mul] at coeff;exact cp (by omega)
  have v0 : v.coeff 0 ≠ 0 := by intro e; rw [e,mul_zero] at coeff;exact cp (by omega)
  exact (equal_factor_abs bot u0 v0 (content_dvd_coeff 0) (content_dvd_coeff 0)).symm.trans
    (equal_factor_abs led ulc vlc (content_dvd_coeff u.natDegree) (content_dvd_coeff v.natDegree))

theorem bounded_factor_ends {u v : ℤ[X]} {c q : ℤ} {m : ℕ} (mp : 0 < m) (cp : c ≠ 0)
    (qp : 1 < q) (bound : ∀ i, |(u*v-C c*(X^m-1)).coeff i| < q)
    (product : u.eval q*v.eval q=c*(q^m-1)) : |u.coeff 0|=|u.leadingCoeff| := by
  apply geometric_factor_ends mp cp
  apply sub_eq_zero.mp
  apply poly_radix_injective qp bound
  simpa using sub_eq_zero.mpr product

end A401895
