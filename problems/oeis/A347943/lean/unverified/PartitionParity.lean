import Base
namespace OMA.S_oeis_a347943
open PowerSeries
open scoped PowerSeries.WithPiTopology

lemma q_mod_two_eq_pentagonal (n : ℕ) :
    (q n : ZMod 2) = (pentagonalSeries (ZMod 2)).coeff n := by
  have hq : HasProd (fun i : ℕ => (1+X^(i+1) : (ZMod 2)⟦X⟧))
      (PowerSeries.mk (fun j => (q j : ZMod 2))) := by
    simpa [q, Nat.Partition.countRestricted_two, Finset.sum_range_succ] using
      (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted (ZMod 2) (m := 2) (by decide))
  have he := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 2)
  have hsub (i : ℕ) : (1-X^(i+1) : (ZMod 2)⟦X⟧) = 1+X^(i+1) := by
    ext k
    simp only [map_sub, map_add, CharTwo.sub_eq_add]
  simp_rw [hsub] at he
  have hh := hq.unique he
  simpa only [coeff_mk] using congrArg (PowerSeries.coeff n) hh

lemma q_odd_iff_pentagonal (n : ℕ) :
    Odd (q n) ↔ ∃ k : ℤ, pentagonal k = n := by
  have he : Even (q n) ↔ n ∉ Set.range pentagonal := by
    rw [← ZMod.natCast_eq_zero_iff_even, q_mod_two_eq_pentagonal,
      PowerSeries.coeff_pentagonalSeries_eq_zero_iff]
  simpa only [Nat.not_even_iff_odd, not_not, Set.mem_range] using not_congr he
end OMA.S_oeis_a347943
