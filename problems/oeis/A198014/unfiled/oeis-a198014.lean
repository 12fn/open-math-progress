import OMAStatements.S_oeis_a198014

namespace OMA.A198014Work
open PowerSeries OMA.S_oeis_a198014

def predicted (n : ℕ) : ℕ :=
  let k := n / 6
  match n % 6 with
  | 0 => 72*k^3 + 24*k^2 + 8*k
  | 1 => 72*k^3 + 60*k^2 + 19*k + 2
  | 2 => 72*k^3 + 96*k^2 + 48*k + 8
  | 3 => 72*k^3 + 132*k^2 + 83*k + 18
  | 4 => 72*k^3 + 168*k^2 + 136*k + 37
  | _ => 72*k^3 + 204*k^2 + 195*k + 63

@[simp] theorem predicted_zero : predicted 0 = 0 := by norm_num [predicted]

theorem predicted_pos {n : ℕ} (hn : 0 < n) : 0 < predicted n := by
  have hm : n % 6 < 6 := Nat.mod_lt _ (by decide)
  have hd := Nat.mod_add_div n 6
  generalize hk : n / 6 = k at *
  generalize hr : n % 6 = r at *
  unfold predicted
  rw [hk, hr]
  interval_cases r <;> simp only
  · have : 0 < k := by omega
    positivity
  all_goals positivity

theorem predicted_rec (n : ℕ) :
    (predicted (n+8) : ℤ) - predicted (n+7) - 2*predicted (n+6) +
      predicted (n+5) + 2*predicted (n+4) + predicted (n+3) -
      2*predicted (n+2) - predicted (n+1) + predicted n = 0 := by
  let k := n / 6
  let j := n % 6
  have hn : n = 6*k+j := by dsimp [k,j]; omega
  have hj : j < 6 := Nat.mod_lt _ (by decide)
  rw [hn]
  interval_cases j <;>
    norm_num [predicted, Nat.add_assoc, Nat.mul_add_mod, Nat.mul_add_div,
      Nat.mul_div_right, Nat.mul_mod_right] <;> ring

noncomputable def predictedSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (predicted n : ℚ)

theorem predicted_series_identity :
    predictedSeries * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) =
      (3*X^5 + 2*X^4 + 5*X^3 + 6*X^2 + 6*X + 2)*X := by
  have den : ((1-X)^4 * (1+X)^2 * (1+X+X^2) : PowerSeries ℚ) =
      1-X-2*X^2+X^3+2*X^4+X^5-2*X^6-X^7+X^8 := by ring
  have num : ((3*X^5 + 2*X^4 + 5*X^3 + 6*X^2 + 6*X + 2)*X : PowerSeries ℚ) =
      (2:ℕ) • X + (6:ℕ) • X^2 + (6:ℕ) • X^3 + (5:ℕ) • X^4 +
        (2:ℕ) • X^5 + (3:ℕ) • X^6 := by simp [nsmul_eq_mul]; ring
  have expand : predictedSeries * (1-X-2*X^2+X^3+2*X^4+X^5-2*X^6-X^7+X^8) =
      predictedSeries-predictedSeries*X-(2:ℕ)•(predictedSeries*X^2)+
        predictedSeries*X^3+(2:ℕ)•(predictedSeries*X^4)+predictedSeries*X^5-
        (2:ℕ)•(predictedSeries*X^6)-predictedSeries*X^7+predictedSeries*X^8 := by
    simp [nsmul_eq_mul]; ring
  have h0 (j : ℕ) : coeff j predictedSeries = (predicted j : ℚ) := by
    simp [predictedSeries]
  have h1 (j : ℕ) : coeff j (predictedSeries*X) =
      if 1≤j then coeff (j-1) predictedSeries else 0 := by
    simpa using coeff_mul_X_pow' predictedSeries 1 j
  rw [den, num, expand]
  ext k
  simp only [map_add, map_sub, map_nsmul, h1, coeff_mul_X_pow', h0,
    coeff_X, coeff_X_pow]
  by_cases hk : k < 8
  · interval_cases k <;> norm_num [predicted]
  · obtain ⟨n,rfl⟩ : ∃ n, k=n+8 := ⟨k-8,by omega⟩
    have hr : (predicted (n+8) : ℚ) - predicted (n+7) - 2*predicted (n+6) +
        predicted (n+5) + 2*predicted (n+4) + predicted (n+3) -
        2*predicted (n+2) - predicted (n+1) + predicted n = 0 := by
      exact_mod_cast predicted_rec n
    simpa [show 1≤n+8 by omega, show 2≤n+8 by omega, show 3≤n+8 by omega,
      show 4≤n+8 by omega, show 5≤n+8 by omega, show 6≤n+8 by omega,
      show 7≤n+8 by omega, show 8≤n+8 by omega,
      show 1≠n+8 by omega, show 2≠n+8 by omega, show 3≠n+8 by omega,
      show 4≠n+8 by omega, show 5≠n+8 by omega, show 6≠n+8 by omega,
      show n+8≠1 by omega, show n+8≠2 by omega, show n+8≠3 by omega,
      show n+8≠4 by omega, show n+8≠5 by omega, show n+8≠6 by omega,
      nsmul_eq_mul] using hr

theorem series_eq_predicted_iff : series = predictedSeries ↔
    ∀ n : ℕ, 0 < n → Nat.card (Classes (boundary n)) = predicted n := by
  constructor
  · intro h n hn
    have hc := congrArg (coeff n) h
    simpa [series, predictedSeries, Nat.ne_of_gt hn] using hc
  · intro hc
    ext n
    by_cases hn : n = 0
    · simp [hn, series, predictedSeries]
    · simpa [series, predictedSeries, hn] using
        congrArg (fun k : ℕ => (k : ℚ)) (hc n (Nat.pos_of_ne_zero hn))

theorem finite_of_count_formula
    (h : ∀ n : ℕ, 0 < n → Nat.card (Classes (boundary n)) = predicted n)
    (n : ℕ) (hn : 0 < n) : Finite (Classes (boundary n)) := by
  exact (Nat.card_pos_iff.mp (h n hn ▸ predicted_pos hn)).2

theorem identity_iff_count_formula :
    series * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) =
      (3*X^5 + 2*X^4 + 5*X^3 + 6*X^2 + 6*X + 2)*X ↔
    ∀ n : ℕ, 0 < n → Nat.card (Classes (boundary n)) = predicted n := by
  rw [← series_eq_predicted_iff]
  constructor
  · intro h
    have hd : ((1-X)^4 * (1+X)^2 * (1+X+X^2) : PowerSeries ℚ) ≠ 0 := by
      intro hz
      have hh := congrArg (constantCoeff (R := ℚ)) hz
      norm_num at hh
    exact mul_right_cancel₀ hd (h.trans predicted_series_identity.symm)
  · intro h
    rw [h]
    exact predicted_series_identity

theorem target_iff_count_formula :
    ((∀ n : ℕ, 0 < n → Finite (Classes (boundary n))) ∧
      series * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) =
        (3*X^5 + 2*X^4 + 5*X^3 + 6*X^2 + 6*X + 2)*X) ↔
    ∀ n : ℕ, 0 < n → Nat.card (Classes (boundary n)) = predicted n := by
  constructor
  · exact fun h => identity_iff_count_formula.mp h.2
  · intro h
    exact ⟨finite_of_count_formula h, identity_iff_count_formula.mpr h⟩

end OMA.A198014Work

-- The remaining obligation is the geometric enumeration of the patch classes.
theorem OMA.solution : type_of% @OMA.S_oeis_a198014.main := by
  apply OMA.A198014Work.target_iff_count_formula.mpr
  intro n hn
  change Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) =
    OMA.A198014Work.predicted n
