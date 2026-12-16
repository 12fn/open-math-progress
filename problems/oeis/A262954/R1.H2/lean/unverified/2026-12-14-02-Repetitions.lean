import SimplePrime
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

theorem no_repeats (hp : p.Prime) (hq : ¬p∣8*n+1) (D d : ℕ) :
    partialAt n D d p = stepB n p * series (D/(d*p)) := by
  rw [partialAt,sum_range_succ',Nat.zero_add,pow_one]
  have hh : (∑ i ∈ range 3, stepB n (p ^ (i + 1 + 1)) * series (D / (d * p ^ (i + 1 + 1)))) = 0 :=
    sum_eq_zero fun i _ => by rw [repeated_zero hp hq (Nat.succ_pos _),zero_mul]
  rw [hh,zero_add]

theorem repetitions (hz : 0<Z) (n D d : ℕ) :
    |(∑ p ∈ recent Z D d,partialAt n D d p) -
      ∑ p ∈ recent Z D d,stepB n p * series (D/(d*p))| ≤ (bits n+3:ℝ)*(48/Z) := by
  let f := fun p => partialAt n D d p - stepB n p * series (D/(d*p))
  let S := (recent Z D d).filter (fun p => p∣8*n+1)
  have hs : S ⊆ (8*n+1).primeFactors := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2.1,hq,by omega⟩
  have hc : (S.card:ℝ)≤bits n+3 := by
    have hb := Majority.precision n
    exact_mod_cast (card_le_card hs).trans (Typical.size_factors (by omega : n<2^(bits n)))
  have he : ∑ p ∈ recent Z D d,f p = ∑ p ∈ S,f p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hh
    have hq : ¬p∣8*n+1 := fun h => hh (mem_filter.mpr ⟨hp,h⟩)
    exact sub_eq_zero.mpr (no_repeats (mem_filter.mp hp).2.1 hq _ _)
  rw [← sum_sub_distrib]
  change |∑ p ∈ recent Z D d,f p| ≤ _
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ _p ∈ S, (48:ℝ)/Z)
  · refine sum_le_sum fun p hp => ?_
    have hh := mem_filter.mp (mem_filter.mp hp).1
    exact repeated_le hh.2.1 hz (mem_Ioc.mp hh.1).1 _ _ _
  rw [sum_const,nsmul_eq_mul]
  gcongr

end
end A262954.Window
