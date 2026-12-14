namespace A264946Proof
open PowerSeries
noncomputable section

abbrev SeriesField := FractionRing (PowerSeries ℝ)
def seriesEmbedding : PowerSeries ℝ →+* SeriesField := algebraMap _ _
lemma seriesEmbedding_injective : Function.Injective seriesEmbedding := IsFractionRing.injective _ _

lemma seriesEmbedding_ne_zero (p : PowerSeries ℝ) (hp : p≠0) : seriesEmbedding p≠0 := by
  intro h
  apply hp
  apply seriesEmbedding_injective
  simpa using h

set_option maxHeartbeats 5000000 in
lemma arraySeries_hypergeometric :
    finalMultiplier X*arraySeries = finalR X+
      finalFA X*hyperSeries.subst alphaPull+finalTA X*hyperTheta.subst alphaPull+
      finalFB X*hyperSeries.subst betaPull+finalTB X*hyperTheta.subst betaPull := by
  letI : CharZero (PowerSeries ℝ) := charZero_of_injective_ringHom PowerSeries.C_injective
  letI : CharZero SeriesField := charZero_of_injective_ringHom seriesEmbedding_injective
  let j := seriesEmbedding
  let t := j X
  have ht : t≠0 := seriesEmbedding_ne_zero _ X_ne_zero
  have hd : 1-2*t≠0 := by
    have h := seriesEmbedding_ne_zero (1-2*X) (series_ne_zero_of_constant_one (by simp))
    simpa only [map_sub, map_one, map_mul, map_ofNat] using h
  have he : 1+2*t≠0 := by
    have h := seriesEmbedding_ne_zero (1+2*X) (series_ne_zero_of_constant_one (by simp))
    simpa only [map_add, map_one, map_mul, map_ofNat] using h
  have hA : 1+2*t+4*t^2≠0 := by
    have h := seriesEmbedding_ne_zero (1+2*X+4*X^2) (series_ne_zero_of_constant_one (by simp))
    simpa only [map_add, map_one, map_mul, map_pow, map_ofNat] using h
  have hp : 1+t≠0 := by
    have h := seriesEmbedding_ne_zero (1+X) (series_ne_zero_of_constant_one (by simp))
    simpa only [map_add, map_one] using h
  have hE : partialE t≠0 := by
    unfold partialE
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (by simpa [add_comm] using hp))
      · simpa [add_comm] using he
    · apply pow_ne_zero
      convert hA using 1 <;> ring
  have ha : j alphaPull=t^2/(1-2*t)^3 := by
    apply (eq_div_iff (pow_ne_zero _ hd)).mpr
    have h := congrArg j alphaPull_relation
    simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using h
  have hb : j betaPull=t^2*(1+2*t)^2/(1+2*t+4*t^2)^3 := by
    apply (eq_div_iff (pow_ne_zero _ hA)).mpr
    have h := congrArg j betaPull_relation
    simpa only [baseA, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat] using h
  have ha0 : j alphaPull≠0 := by rw [ha]; exact div_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hd)
  have hb0 : j betaPull≠0 := by rw [hb]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ he)) (pow_ne_zero _ hA)
  have has := moment_subst_identities alphaPull alphaPull_constant
  have hbs := moment_subst_identities betaPull betaPull_constant
  have h1a := congrArg j has.1
  have h2a := congrArg j has.2.1
  have h3a := congrArg j has.2.2
  have h1b := congrArg j hbs.1
  have h2b := congrArg j hbs.2.1
  have h3b := congrArg j hbs.2.2
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] at h1a h2a h3a h1b h2b h3b
  obtain ⟨h1a,h2a,h3a⟩ := compact_from_relations _ _ _ _ _ _ ha0 h1a h2a h3a
  obtain ⟨h1b,h2b,h3b⟩ := compact_from_relations _ _ _ _ _ _ hb0 h1b h2b h3b
  have hcount := congrArg j arraySeries_partial
  simp only [map_mul, map_add, map_partialE, map_partialQ, map_partialA0,map_partialA1,
    map_partialA2,map_partialA3,map_partialB0,map_partialB1,map_partialB2,map_partialB3,
    momentSeries_zero] at hcount
  rw [h1a,h2a,h3a,h1b,h2b,h3b,ha,hb,inv_div,inv_div] at hcount
  rw [mul_comm (partialE t)] at hcount
  have hsolve := (eq_div_iff hE).mpr hcount
  apply seriesEmbedding_injective
  simp only [map_mul, map_add, map_finalMultiplier,map_finalR,map_finalFA,map_finalTA,map_finalFB,map_finalTB]
  rw [hsolve]
  exact final_algebra t _ _ _ _ ht hd he hA hp
end
end A264946Proof
