namespace A264946Proof
open PowerSeries
noncomputable section
lemma arraySeries_coeff_pos (n : ℕ) (hn : 1≤n) : coeff n arraySeries=48*(OMA.S_oeis_a264946.a n:ℝ) := by
  by_cases h : 2≤n
  · exact arraySeries_coeff n h
  have hn1 : n=1 := by omega
  subst n
  rw [a_one]
  simp only [arraySeries,coeff_seriesLinear,coeff_mk,doubledRow,mul_pow]
  have he : (2:LaurentRing)^3=algebraMap ℝ LaurentRing 8 := by simp only [map_ofNat]; norm_num
  rw [he,←Algebra.smul_def,map_smul,smul_eq_mul]
  have hm : constantTerm (laurentU^3)=6 := by
    have hh := momentScalar_three 0
    norm_num [momentScalar,hyperCoeff] at hh
    exact hh
  rw [hm]
  norm_num

lemma recurrenceReal_cast (n : ℕ) (b : ℕ → ℤ) :
    recurrenceReal (n:ℝ) (fun k => (b k:ℝ))=(OMA.S_oeis_a264946.R n b:ℝ) := by
  simp only [recurrenceReal,OMA.S_oeis_a264946.R]
  push_cast
  ring

set_option maxHeartbeats 2000000 in
lemma counting_recurrence (n : ℕ) (hn : 1≤n) :
    OMA.S_oeis_a264946.R n (fun k => (OMA.S_oeis_a264946.a (n+k):ℤ))=0 := by
  have hc := congrArg (coeff (n+9)) arraySeries_operator
  rw [coeff_operatorAction] at hc
  have hz : coeff (n+9) (-96768*X*(1032930540*X^6+303677248*X^5+79068360*X^4+3445600*X^3-3224455*X^2+2918400*X+3570848):PowerSeries ℝ)=0 := by
    have he : (-96768*X*(1032930540*X^6+303677248*X^5+79068360*X^4+3445600*X^3-3224455*X^2+2918400*X+3570848):PowerSeries ℝ)=
        C (-96768)*(C 1032930540*X^7+C 303677248*X^6+C 79068360*X^5+C 3445600*X^4-C 3224455*X^3+C 2918400*X^2+C 3570848*X) := by
      simp only [map_neg,map_ofNat]; ring
    rw [he]
    simp only [coeff_C_mul,map_add,map_sub,coeff_X_pow,coeff_X]
    split_ifs <;> norm_num at * <;> omega
  rw [hz] at hc
  have he : recurrenceReal (n:ℝ) (fun k => coeff (n+k) arraySeries)=
      48*recurrenceReal (n:ℝ) (fun k => (OMA.S_oeis_a264946.a (n+k):ℝ)) := by
    have hcoef (k : ℕ) := arraySeries_coeff_pos (n+k) (by omega)
    simp only [hcoef,recurrenceReal]
    ring
  rw [he] at hc
  have hr : recurrenceReal (n:ℝ) (fun k => (OMA.S_oeis_a264946.a (n+k):ℝ))=0 := by linarith
  have hcast := recurrenceReal_cast n (fun k => (OMA.S_oeis_a264946.a (n+k):ℤ))
  simp only [Int.cast_natCast] at hcast
  rw [hcast] at hr
  exact_mod_cast hr
end
end A264946Proof
