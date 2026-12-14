namespace A126326GeneratingFunction
open PowerSeries OMA.S_oeis_a126326

noncomputable def F : PowerSeries ℚ := mk fun n => if n = 0 then 0 else (a n : ℚ)
noncomputable def denominator : PowerSeries ℚ := 1 - 2*X^2 - 4*X^4 + 2*X^6
noncomputable def numerator : PowerSeries ℚ :=
  X * (1-X) * (1+3*X+6*X^2+11*X^3+10*X^4+15*X^5+6*X^6+
    4*X^7+10*X^8+166*X^10+52*X^11+236*X^12-236*X^13-210*X^14)

theorem numerator_expanded : numerator =
  X + C (2 : ℚ) * X^2 + C (3 : ℚ) * X^3 + C (5 : ℚ) * X^4 - X^5 + C (5 : ℚ) * X^6 - C (9 : ℚ) * X^7 -
    C (2 : ℚ) * X^8 + C (6 : ℚ) * X^9 - C (10 : ℚ) * X^10 + C (166 : ℚ) * X^11 - C (114 : ℚ) * X^12 +
    C (184 : ℚ) * X^13 - C (472 : ℚ) * X^14 + C (26 : ℚ) * X^15 + C (210 : ℚ) * X^16 := by
  simp only [numerator, map_ofNat]
  ring

theorem coefficient_product (n : ℕ) : coeff n (F*denominator) =
    (if n=0 then 0 else (a n : ℚ)) -
    2 * (if 2≤n then (if n-2=0 then 0 else (a (n-2):ℚ)) else 0) -
    4 * (if 4≤n then (if n-4=0 then 0 else (a (n-4):ℚ)) else 0) +
    2 * (if 6≤n then (if n-6=0 then 0 else (a (n-6):ℚ)) else 0) := by
  have h : F*denominator = F - C (2 : ℚ) * (F*X^2) - C (4 : ℚ) * (F*X^4) + C (2 : ℚ) * (F*X^6) := by
    simp only [denominator,map_ofNat]
    ring
  rw [h]
  simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',F,coeff_mk]

theorem numerator_high (n : ℕ) (hn : 16<n) : coeff n numerator = 0 := by
  rw [numerator_expanded]
  have h1 : n≠1 := by omega
  have h2 : n≠2 := by omega
  have h3 : n≠3 := by omega
  have h4 : n≠4 := by omega
  have h5 : n≠5 := by omega
  have h6 : n≠6 := by omega
  have h7 : n≠7 := by omega
  have h8 : n≠8 := by omega
  have h9 : n≠9 := by omega
  have h10 : n≠10 := by omega
  have h11 : n≠11 := by omega
  have h12 : n≠12 := by omega
  have h13 : n≠13 := by omega
  have h14 : n≠14 := by omega
  have h15 : n≠15 := by omega
  have h16 : n≠16 := by omega
  simp [map_add,map_sub,coeff_C_mul,coeff_X,coeff_X_pow,h1,h2,h3,h4,h5,h6,h7,h8,
    h9,h10,h11,h12,h13,h14,h15,h16]

theorem gf_of_recurrence
    (hr : ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6)) :
    F*denominator = numerator := by
  apply PowerSeries.ext
  intro n
  by_cases hn : 16<n
  · rw [coefficient_product,numerator_high n hn]
    have hq : (a n : ℚ)=2*a (n-2)+4*a (n-4)-2*a (n-6) := by exact_mod_cast hr n hn
    have h0 : n≠0 := by omega
    have h2 : 2≤n := by omega
    have h4 : 4≤n := by omega
    have h6 : 6≤n := by omega
    have hz2 : n-2≠0 := by omega
    have hz4 : n-4≠0 := by omega
    have hz6 : n-6≠0 := by omega
    simp only [h0,h2,h4,h6,hz2,hz4,hz6,if_true,if_false]
    linarith
  · have hn' : n≤16 := by omega
    rw [coefficient_product,numerator_expanded]
    interval_cases n <;>
      norm_num [map_add,map_sub,coeff_C_mul,coeff_X,coeff_X_pow,
        A126326Certificate.value1,A126326Certificate.value2,A126326Certificate.value3,
        A126326Certificate.value4,A126326Certificate.value5,A126326Certificate.value6,
        A126326Certificate.value7,A126326Certificate.value8,A126326Certificate.value9,
        A126326Certificate.value10,A126326Certificate.value11,A126326Certificate.value12,
        A126326Certificate.value13,A126326Certificate.value14,A126326Certificate.value15,
        A126326Certificate.value16]

end A126326GeneratingFunction

namespace A126326GeneratingFunction
open PowerSeries OMA.S_oeis_a126326

theorem recurrence_of_gf (hf : F*denominator=numerator) (n : ℕ) (hn : 16<n) :
    (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6) := by
  have hc := congrArg (coeff n) hf
  rw [coefficient_product,numerator_high n hn] at hc
  have h0 : n≠0 := by omega
  have h2 : 2≤n := by omega
  have h4 : 4≤n := by omega
  have h6 : 6≤n := by omega
  have hz2 : n-2≠0 := by omega
  have hz4 : n-4≠0 := by omega
  have hz6 : n-6≠0 := by omega
  simp only [h0,h2,h4,h6,hz2,hz4,hz6,if_true,if_false] at hc
  have hq : (a n : ℚ)=2*a (n-2)+4*a (n-4)-2*a (n-6) := by linarith
  exact_mod_cast hq

theorem gf_iff_recurrence : F*denominator=numerator ↔
    ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6) :=
  ⟨recurrence_of_gf,gf_of_recurrence⟩

end A126326GeneratingFunction
