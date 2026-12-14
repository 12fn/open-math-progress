import Cofactor
namespace PiPrefix.Extension
open Polynomial OMA.S_oeis_a175799 Coeffs

noncomputable def interleave (m : ℕ) (f : ℕ → ℤ[X]) : ℤ[X] :=
  ∑ j ∈ Finset.range m, (Polynomial.expand ℤ m (f j))*X^j

theorem interleave_coeff {m : ℕ} (hm : 0 < m) (f : ℕ → ℤ[X]) (k : ℕ) :
    (interleave m f).coeff k = (f (k%m)).coeff (k/m) := by
  rw [interleave, finsetSum_coeff, Finset.sum_eq_single (k%m)]
  · have hx := Nat.mod_add_div k m
    rw [coeff_mul_X_pow', if_pos (Nat.mod_le _ _), show k-k%m=m*(k/m) by omega,
      coeff_expand_mul' hm]
  · intro j hj hdiff
    have hlt := Finset.mem_range.mp hj
    rw [coeff_mul_X_pow']
    split
    · rename_i hk
      rw [coeff_expand hm, if_neg]
      intro hd
      apply hdiff
      have hh := Nat.mod_eq_zero_of_dvd hd
      have hsum := congrArg (· % m) (show j+(k-j)=k by omega)
      simpa only [Nat.add_mod j (k-j), hh, Nat.mod_eq_of_lt hlt, Nat.add_zero,
        Nat.mod_eq_of_lt hlt] using hsum
    · rfl
  · simp [Nat.mod_lt _ hm]

theorem interleave_square {m : ℕ} (f : ℕ → ℤ[X]) (h : ℤ[X]) (hd : ∀j, h*h ∣ f j) :
    (Polynomial.expand ℤ m h)*(Polynomial.expand ℤ m h) ∣ interleave m f := by
  apply Finset.dvd_sum
  intro j hj
  exact dvd_mul_of_dvd_left (by simpa only [map_mul] using map_dvd (Polynomial.expand ℤ m) (hd j)) _

theorem nonseparable_of_square {F H : ℤ[X]} (hd : H*H ∣ F) (hg : H.natDegree ≠ 0) :
    ¬(F.map (algebraMap ℤ ℚ)).Separable := by
  intro h
  have hunit := (PerfectField.separable_iff_squarefree.mp h) (H.map (algebraMap ℤ ℚ))
    (by simpa only [Polynomial.map_mul] using Polynomial.map_dvd (algebraMap ℤ ℚ) hd)
  exact hg (by simpa only [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] using
    natDegree_eq_zero_of_isUnit hunit)
end PiPrefix.Extension
