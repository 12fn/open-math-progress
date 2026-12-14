namespace A264946Proof
open PowerSeries
noncomputable section
lemma coeff_nat_mul (k n : ℕ) (p : PowerSeries ℝ) :
    coeff n ((k:PowerSeries ℝ)*p) = (k:ℝ)*coeff n p := by
  rw [← map_natCast C k, coeff_C_mul]

lemma momentSeries_zero : mk (momentScalar 0) = hyperSeries := by
  ext n
  simp [momentScalar_zero, hyperSeries]

lemma moment_identity_one :
    X*mk (momentScalar 1) = C 9*X*hyperSeries+(C 27*X-1)*hyperTheta := by
  ext n
  cases n with
  | zero => simp [hyperSeries, hyperTheta]
  | succ n =>
    simp only [sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
      coeff_succ_X_mul, coeff_mk, hyperSeries, hyperTheta, momentScalar_one,
      Nat.cast_add, Nat.cast_one]
    ring

lemma moment_identity_two :
    C 6*X^2*mk (momentScalar 2) = C 18*X*hyperSeries+(C 27*X-1)*hyperTheta-C 12*X := by
  ext n
  rcases n with _ | _ | n
  · simp [hyperSeries, hyperTheta]
  · norm_num [sub_mul, add_mul, mul_add, mul_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul, hyperSeries, hyperTheta, hyperCoeff]
  · simp only [sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
      coeff_X_pow_mul', coeff_succ_X_mul, coeff_mk, hyperSeries, hyperTheta,
      coeff_X, show n+2≠1 by omega, if_false, mul_zero, sub_zero,
      show 2≤n+2 by omega, if_true, Nat.add_sub_cancel, Nat.add_sub_cancel_left, show n+1+1-2=n by omega, momentScalar_two,
      Nat.cast_add, Nat.cast_one]
    ring

lemma moment_identity_three :
    C 30*X^2*mk (momentScalar 3) =
      C 6*X*(C 108*X+1)*hyperSeries+(C 27*X-1)*(C 81*X+1)*hyperTheta := by
  ext n
  rcases n with _ | _ | n
  · simp [hyperSeries, hyperTheta]
  · norm_num [sub_mul, add_mul, mul_add, mul_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul, hyperSeries, hyperTheta, hyperCoeff]
  · have he : C 6*X*(C 108*X+1)*hyperSeries+(C 27*X-1)*(C 81*X+1)*hyperTheta =
        C 648*X^2*hyperSeries+C 6*X*hyperSeries+C 2187*X^2*hyperTheta-C 54*X*hyperTheta-hyperTheta := by norm_num only [map_ofNat]; ring
    rw [he]
    simp only [mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul',
      coeff_succ_X_mul, coeff_mk, hyperSeries, hyperTheta, show 2≤n+2 by omega,
      if_true, Nat.add_sub_cancel, Nat.add_sub_cancel_left, show n+1+1-2=n by omega, momentScalar_three, Nat.cast_add, Nat.cast_one]
    ring

lemma moment_subst_identities (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    q*(mk (momentScalar 1)).subst q = 9*q*hyperSeries.subst q+(27*q-1)*hyperTheta.subst q ∧
    6*q^2*(mk (momentScalar 2)).subst q = 18*q*hyperSeries.subst q+(27*q-1)*hyperTheta.subst q-12*q ∧
    30*q^2*(mk (momentScalar 3)).subst q =
      6*q*(108*q+1)*hyperSeries.subst q+(27*q-1)*(81*q+1)*hyperTheta.subst q := by
  have hq' := HasSubst.of_constantCoeff_zero hq
  have h1 := congrArg (substAlgHom hq') moment_identity_one
  have h2 := congrArg (substAlgHom hq') moment_identity_two
  have h3 := congrArg (substAlgHom hq') moment_identity_three
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, substAlgHom_X,
    coe_substAlgHom] at h1 h2 h3
  exact ⟨h1,h2,h3⟩
end
end A264946Proof
