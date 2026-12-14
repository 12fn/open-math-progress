import Obstruction
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace A211384Partial
open OMA.S_oeis_a211384
open scoped BigOperators

/-- Once each allowed base has a power whose term is divisible by three,
only finitely many corresponding odd products can need testing. -/
theorem smooth_product_tail (s : Finset ℕ) (e K : ℕ → ℕ)
    (hb : ∀ p ∈ s, 0 < p) (hw : ∀ p ∈ s, 3 ∣ a (p^(K p + 1)))
    (hodd : (∏ p ∈ s, p^(e p)) % 2 = 1)
    (hlarge : (∏ p ∈ s, p^(K p)) < ∏ p ∈ s, p^(e p)) :
    let m := ∏ p ∈ s, p^(e p)
    a m ≠ a (m-1)+1 ∧ a (m+1) ≠ a m+1 := by
  obtain ⟨p,hp,hk⟩ : ∃ p ∈ s, K p < e p := by
    by_contra! hall
    exact (not_le.mpr hlarge) (Finset.prod_le_prod' fun p hp =>
      Nat.pow_le_pow_right (hb p hp) (hall p hp))
  apply no_unit_around_odd_multiple (d := p^(K p+1)) hodd _ (hw p hp)
  exact dvd_trans (pow_dvd_pow p hk) (Finset.dvd_prod_of_mem (fun q => q^(e q)) hp)

end A211384Partial
