import ACchain
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def smallRetained (X L B : ℕ) :=
  (Nat.primesLE B).biUnion fun q => clearOf X (blockers X L q)

lemma unpack_cover (X L B : ℕ) :
    Icc 1 X ⊆ packed X X ∪ largeSquares X B ∪ largeChains X L ∪ smallRetained X L B := by
  classical
  intro n hn
  obtain ⟨hn0,hnX⟩ := mem_Icc.mp hn
  obtain ⟨k,h⟩ := core_exists n
  by_cases hc : n ∈ largeChains X L
  · exact mem_union_left _ (mem_union_right _ hc)
  by_cases hp : n ∈ packed X X
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hp))
  obtain ⟨q,hq,hd⟩ := not_forall₂.mp (mt (h.packed_iff hn0 hnX).mpr hp)
  have hqp := Nat.prime_of_mem_primeFactors hq
  by_cases hb : B < q
  · have hqX := (Nat.le_of_dvd hn0 ((Nat.dvd_of_mem_primeFactors hq).trans h.dvd)).trans hnX
    have hs : n ∈ largeSquares X B := mem_biUnion.mpr ⟨q,abovePrimes_spec.mpr
      ⟨hqX,hqp,hb⟩,mem_filter.mpr ⟨hn,not_not.mp hd⟩⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ hs))
  exact mem_union_right _ (mem_biUnion.mpr ⟨q,Nat.mem_primesLE.mpr ⟨le_of_not_gt hb,hqp⟩,
    h.blockers hn hc hq⟩)

lemma unpack_mass {X : ℕ} (hx : 0 < X) (L B : ℕ) :
    Real.log X ≤ modelTotal X + mass (largeSquares X B) + mass (largeChains X L) +
      mass (smallRetained X L B) := by
  refine (mass_sides hx).1.trans ((mass_mono (unpack_cover X L B)).trans ?_)
  refine (mass_union_le _ _).trans (add_le_add_left ?_ _)
  refine (mass_union_le _ _).trans (add_le_add_left ?_ _)
  exact (mass_union_le _ _).trans (add_le_add_left (packed_upper hx) _)
#print axioms unpack_mass

end OMA.A277312
