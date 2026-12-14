namespace A264946Proof
open PowerSeries
noncomputable section

lemma constantTerm_algebraMap (r : ℝ) :
    constantTerm (algebraMap ℝ LaurentRing r) = r := by
  change (AddMonoidAlgebra.single 0 r : LaurentRing).coeff 0=r
  simp

lemma seriesLinear_scalar (p : PowerSeries ℝ) :
    seriesLinear constantTerm (p.map (algebraMap ℝ LaurentRing)) = p := by
  ext n
  simp only [coeff_seriesLinear, coeff_map, constantTerm_algebraMap]

lemma seriesLinear_moment (i : ℕ) :
    seriesLinear constantTerm (momentSeries laurentU laurentV i) = mk (momentScalar i) := by
  ext n
  simp [seriesLinear, momentSeries, momentScalar]

def arraySeries : PowerSeries ℝ :=
  seriesLinear constantTerm (mk (fun n => doubledRow laurentU laurentV n^3))

lemma arraySeries_coeff (n : ℕ) (hn : 2 ≤ n) :
    coeff n arraySeries = 48*(OMA.S_oeis_a264946.a n:ℝ) := by
  simp only [arraySeries, coeff_seriesLinear, coeff_mk]
  exact doubledRow_count n hn

lemma arraySeries_partial : partialE X*arraySeries = partialQ X +
    partialA0 X*(mk (momentScalar 0)).subst alphaPull +
    partialA1 X*(mk (momentScalar 1)).subst alphaPull +
    partialA2 X*(mk (momentScalar 2)).subst alphaPull +
    partialA3 X*(mk (momentScalar 3)).subst alphaPull +
    partialB0 X*(mk (momentScalar 0)).subst betaPull +
    partialB1 X*(mk (momentScalar 1)).subst betaPull +
    partialB2 X*(mk (momentScalar 2)).subst betaPull +
    partialB3 X*(mk (momentScalar 3)).subst betaPull := by
  have h := congrArg (seriesLinear constantTerm) (cube_partial_decomposition laurentU laurentV)
  have h_partialE : (partialE (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialE X := by
    simp only [partialE, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialQ : (partialQ (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialQ X := by
    simp only [partialQ, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialA0 : (partialA0 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialA0 X := by
    simp only [partialA0, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialA1 : (partialA1 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialA1 X := by
    simp only [partialA1, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialA2 : (partialA2 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialA2 X := by
    simp only [partialA2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialA3 : (partialA3 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialA3 X := by
    simp only [partialA3, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialB0 : (partialB0 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialB0 X := by
    simp only [partialB0, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialB1 : (partialB1 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialB1 X := by
    simp only [partialB1, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialB2 : (partialB2 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialB2 X := by
    simp only [partialB2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialB3 : (partialB3 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialB3 X := by
    simp only [partialB3, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  rw [←h_partialE, ←h_partialQ, ←h_partialA0, ←h_partialA1, ←h_partialA2, ←h_partialA3, ←h_partialB0, ←h_partialB1, ←h_partialB2, ←h_partialB3] at h
  simpa only [seriesLinear_add, seriesLinear_scalar_mul, seriesLinear_scalar,
    seriesLinear_subst _ _ _ alphaPull_constant, seriesLinear_subst _ _ _ betaPull_constant,
    seriesLinear_moment, arraySeries] using h
end
end A264946Proof
