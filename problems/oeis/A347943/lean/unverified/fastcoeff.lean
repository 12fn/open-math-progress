import Mathlib
namespace OMA.S_oeis_a347943

lemma sqrt_pentagonal (k : ℤ) : Nat.sqrt (24*pentagonal k+1) = (6*k-1).natAbs := by
  have he := two_mul_natCast_pentagonal k
  have hs : ((24*pentagonal k+1 : ℕ) : ℤ) = (6*k-1)^2 := by push_cast; nlinarith
  have hn : 24*pentagonal k+1 = (6*k-1).natAbs^2 := by
    have hh := congrArg Int.natAbs hs
    simpa only [Int.natAbs_natCast, Int.natAbs_pow] using hh
  rw [hn, pow_two, Nat.sqrt_eq]

lemma pentagonal_candidates (k : ℤ) :
    k = ((Nat.sqrt (24*pentagonal k+1)+1)/6 : ℕ) ∨
    k = -(((Nat.sqrt (24*pentagonal k+1)-1)/6 : ℕ) : ℤ) := by
  rw [sqrt_pentagonal]
  by_cases hk : 1 ≤ k
  · left
    have hh := Int.natAbs_of_nonneg (show 0 ≤ 6*k-1 by omega)
    omega
  · right
    have hh := Int.ofNat_natAbs_of_nonpos (show 6*k-1 ≤ 0 by omega)
    omega

def fastECoeff (n : ℕ) : ℤ :=
  let s := Nat.sqrt (24*n+1)
  let kp : ℤ := (((s+1)/6 : ℕ) : ℤ)
  let km : ℤ := -(((s-1)/6 : ℕ) : ℤ)
  if pentagonal kp = n then (Int.negOnePow kp : ℤ)
  else if pentagonal km = n then (Int.negOnePow km : ℤ) else 0

lemma fastECoeff_eq (n : ℕ) : fastECoeff n = (PowerSeries.pentagonalSeries ℤ).coeff n := by
  unfold fastECoeff
  dsimp only
  split_ifs with hp hm
  · simpa only [hp, Int.cast_id] using
      (PowerSeries.coeff_pentagonalSeries_pentagonal ℤ
        (((Nat.sqrt (24*n+1)+1)/6 : ℕ) : ℤ)).symm
  · simpa only [hm, Int.cast_id] using
      (PowerSeries.coeff_pentagonalSeries_pentagonal ℤ
        (-(((Nat.sqrt (24*n+1)-1)/6 : ℕ) : ℤ))).symm
  · symm
    apply PowerSeries.coeff_pentagonalSeries_eq_zero
    rintro ⟨k, hk⟩
    have hc := pentagonal_candidates k
    rw [hk] at hc
    rcases hc with hc | hc
    · apply hp
      rw [← hc]
      exact hk
    · apply hm
      rw [← hc]
      exact hk

end OMA.S_oeis_a347943
