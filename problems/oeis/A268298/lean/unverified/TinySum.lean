import LengthEven
open Finset OMA.S_oeis_a268298
namespace A268298

def tailMass (P b : ℕ) : ℤ := ↑(∑ i ∈ Ico 1 (b+1), mag P i : ℕ)

lemma mass_lt {P b d : ℕ} (h : 9*d^2 ≤ P) (hb : b < d) :
    tailMass P b < mag P d := by
  unfold tailMass
  apply Nat.cast_lt.mpr
  exact lt_of_le_of_lt (sum_le_sum_of_subset (Ico_subset_Ico_right (by omega : b+1 ≤ d)))
    (mag_total (by omega) h)

lemma tailBound {M t b : ℕ} (h3 : ¬3 ∣ M) (ht : 2 < t) (ht3 : 3 ∣ t)
    (hb : 9*b^2 ≤ t*M) :
    |∑ z ∈ M.divisorsAntidiagonal, if min (t*z.2) z.1 ≤ b then G (t*z.2) z.1 else 0| ≤
      tailMass (t*M) b := by
  let S := M.divisorsAntidiagonal.filter fun z => min (t*z.2) z.1 ≤ b
  let Z := fun z : ℕ × ℕ => min (t*z.2) z.1
  have hs : S.image Z ⊆ Ico 1 (b+1) := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    have h1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal h)
    have h2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal h)
    exact mem_Ico.mpr ⟨lt_min (by positivity) h1,Nat.lt_succ_of_le h'⟩
  have h0 := sum_le_sum_of_subset (f:=mag (t*M)) hs
  rw [sum_image ((min_inj (by omega : 0 < t) ht3 h3).mono
    (show (S:Set (ℕ × ℕ)) ⊆ ↑M.divisorsAntidiagonal from filter_subset _ _))] at h0
  rw [← sum_filter]
  apply (abs_sum_le_sum_abs _ S).trans
  apply le_trans _ (Nat.cast_le.mpr h0 : (↑(∑ x ∈ S,mag (t*M) (Z x) : ℕ):ℤ) ≤ tailMass _ _)
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨h,h'⟩ := mem_filter.mp hz
  have h1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal h)
  have h2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal h)
  exact abs_G_small ht h1 h2 (by rw [← (Nat.mem_divisorsAntidiagonal.mp h).1];ring)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' 2)).trans hb)
