import Mathlib
namespace OMA.S_oeis_a347943

def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

open PowerSeries
open scoped PowerSeries.WithPiTopology

noncomputable def qSeries : ℤ⟦X⟧ := PowerSeries.mk (fun n => (q n : ℤ))

lemma qSeries_hasProd : HasProd (fun i : ℕ => (1 + X^(i+1) : ℤ⟦X⟧)) qSeries := by
  simpa [qSeries, q, Nat.Partition.countRestricted_two, Finset.sum_range_succ] using
    (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide))

lemma expanded_pentagonal_hasProd :
    HasProd (fun i : ℕ => (1 - X^((i+1)*2) : ℤ⟦X⟧))
      (PowerSeries.expand 2 (by decide) (pentagonalSeries ℤ)) := by
  have h := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h ⊢
  intro n
  have hprod (s : Finset ℕ) :
      (∏ i ∈ s, (1-X^((i+1)*2) : ℤ⟦X⟧)) =
        PowerSeries.expand 2 (by decide) (∏ i ∈ s, (1-X^(i+1) : ℤ⟦X⟧)) := by
    simp only [map_prod, map_sub, map_one, map_pow, expand_X]
    congr 1
    funext i
    rw [← pow_mul, Nat.mul_comm 2]
  simp_rw [hprod, PowerSeries.coeff_expand]
  by_cases hn : 2 ∣ n
  · simpa only [if_pos hn] using h (n/2)
  · simp only [if_neg hn]
    exact tendsto_const_nhds

lemma qSeries_mul_pentagonal :
    qSeries * pentagonalSeries ℤ = PowerSeries.expand 2 (by decide) (pentagonalSeries ℤ) := by
  have h := qSeries_hasProd.mul (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ)
  have h' : HasProd (fun i : ℕ => (1-X^((i+1)*2) : ℤ⟦X⟧))
      (qSeries * pentagonalSeries ℤ) := by
    have he : (fun i : ℕ => (1-X^((i+1)*2) : ℤ⟦X⟧)) =
        (fun i : ℕ => (1+X^(i+1))*(1-X^(i+1))) := by
      funext i
      simp only [pow_mul]
      ring
    rw [he]
    exact h
  exact h'.unique expanded_pentagonal_hasProd


lemma q_pentagonal_recurrence (n : ℕ) :
    (q n : ℤ) =
      (if 2 ∣ n then (pentagonalSeries ℤ).coeff (n/2) else 0) -
        ∑ i ∈ Finset.range n, (q i : ℤ) * (pentagonalSeries ℤ).coeff (n-i) := by
  have h := congrArg (PowerSeries.coeff (R := ℤ) n) qSeries_mul_pentagonal
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_expand, Finset.sum_range_succ] at h
  have h0 : (pentagonalSeries ℤ).coeff 0 = 1 := by
    simpa [pentagonal] using PowerSeries.coeff_pentagonalSeries_pentagonal ℤ 0
  simp only [qSeries, PowerSeries.coeff_mk, Nat.sub_self, h0, mul_one] at h
  omega



lemma pentagonal_index_bound (k : ℤ) :
    -(pentagonal k : ℤ) ≤ k ∧ k ≤ (pentagonal k : ℤ) := by
  have he := two_mul_natCast_pentagonal k
  have hs := sq_nonneg k
  constructor
  · by_cases hk : 0 ≤ k
    · nlinarith
    · have hk' : k ≤ -1 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -k by omega) (show 0 ≤ -k-1 by omega)]
  · by_cases hk : k ≤ 0
    · nlinarith
    · have hk' : 1 ≤ k := by omega
      nlinarith [mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k-1 by omega)]

def eCoeff (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2*n+1),
    if pentagonal ((i : ℤ) - n) = n then (Int.negOnePow ((i : ℤ) - n) : ℤ) else 0

lemma eCoeff_eq (n : ℕ) : eCoeff n = (pentagonalSeries ℤ).coeff n := by
  by_cases hn : ∃ k, pentagonal k = n
  · obtain ⟨k, rfl⟩ := hn
    obtain ⟨hlo,hhi⟩ := pentagonal_index_bound k
    let i := (k + (pentagonal k : ℤ)).toNat
    have hi : i ∈ Finset.range (2*pentagonal k+1) := by
      simp only [Finset.mem_range]
      dsimp [i]
      omega
    have hie : (i : ℤ) - pentagonal k = k := by dsimp [i]; omega
    unfold eCoeff
    rw [Finset.sum_eq_single i]
    · rw [hie, if_pos rfl, PowerSeries.coeff_pentagonalSeries_pentagonal]
      simp only [Int.cast_id]
    · intro j hj hji
      apply if_neg
      intro he
      have hk := pentagonal_injective he
      have : j = i := by omega
      exact hji this
    · exact fun h => (h hi).elim
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn]
    apply Finset.sum_eq_zero
    intro k hk
    exact if_neg (fun h => hn ⟨_,h⟩)

lemma q_euler_recurrence (n : ℕ) :
    (q n : ℤ) = (if 2 ∣ n then eCoeff (n/2) else 0) -
      ∑ i ∈ Finset.range n, (q i : ℤ) * eCoeff (n-i) := by
  simp only [eCoeff_eq]
  exact q_pentagonal_recurrence n

end OMA.S_oeis_a347943
