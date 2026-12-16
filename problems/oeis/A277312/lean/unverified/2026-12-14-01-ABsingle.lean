import ABblocks
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def mangoldtWeight (k : ℕ) :=
  vonMangoldt (gapPrime k) / (k:ℝ)

lemma mangoldtWeight_nn (k : ℕ) : 0 ≤ mangoldtWeight k :=
  div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)

lemma witness_charge {p k : ℕ} (hp : p.Prime) (hk : k < p^2) (he : gapPrime k=p) :
    logShare p ≤ mangoldtWeight k + shareLoss (scale p) p := by
  have hl := logShare_nn p
  by_cases h : Fast (scale p) p
  · refine le_trans ?_ (add_le_add le_rfl
      (show logShare p / ((scale p:ℝ)+1)^2 ≤ shareLoss (scale p) p from
        le_add_of_nonneg_right (by split <;> positivity)))
    have hp2 := hp.two_le
    have hpk : p ≤ k := he ▸ Nat.sub_le _ _
    have hk0 : 0 < k := by omega
    have hp0 : 0 < p-1 := by omega
    have hh : ((scale p:ℝ)+1)^2 * ↑(k-p+1:ℕ) ≤ k := by exact_mod_cast h k hk he
    have he1 : (↑(k-p+1:ℕ):ℝ) = ↑k - ↑(p-1:ℕ) := by
      rw [Nat.cast_add,Nat.cast_sub hpk,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
      ring
    rw [he1] at hh
    rw [mangoldtWeight,he,vonMangoldt_apply_prime hp,logShare]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh (log_nat_nonneg p)]
  have he' := mem_omitted Fast hp rfl h
  rw [shareLoss,if_pos he']
  exact le_add_of_nonneg_of_le (mangoldtWeight_nn k) (le_add_of_nonneg_left (by positivity))
#print axioms witness_charge

end OMA.A277312
