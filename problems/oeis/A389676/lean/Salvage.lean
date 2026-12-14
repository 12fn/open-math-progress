import Mathlib

namespace A389676Barrier

noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

noncomputable def pairExcess (n i : ℕ) : ℤ :=
  ((nthPrime (n - i) + nthPrime (n + i) : ℕ) : ℤ) - 2 * (nthPrime n : ℤ)

private theorem offsets_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (Finset.Ioo 0 n).Nonempty :=
  ⟨1, Finset.mem_Ioo.mpr ⟨by decide, by omega⟩⟩

noncomputable def excess (n : ℕ) : ℤ :=
  if h : 2 ≤ n then (Finset.Ioo 0 n).inf' (offsets_nonempty h) (pairExcess n) else 0

theorem lt_excess_iff {n N : ℕ} (hn : 2 ≤ n) :
    (N : ℤ) < excess n ↔ ∀ i : ℕ, 0 < i → i < n →
      2 * nthPrime n + N < nthPrime (n - i) + nthPrime (n + i) := by
  rw [excess, dif_pos hn, Finset.lt_inf'_iff]
  simp only [Finset.mem_Ioo, and_imp, pairExcess, Nat.cast_add]
  constructor
  · intro h i hi hin
    specialize h i hi hin
    omega
  · intro h i hi hin
    specialize h i hi hin
    omega

/-- The target is equivalent to exceeding every threshold in every tail. -/
theorem target_iff_unbounded_on_tails :
    (∀ N : ℕ, ∃ n : ℕ, 2 ≤ n ∧ ∀ i : ℕ, 0 < i → i < n →
      2 * nthPrime n + N < nthPrime (n - i) + nthPrime (n + i)) ↔
    ∀ N K : ℕ, ∃ n : ℕ, K ≤ n ∧ (N : ℤ) < excess n := by
  constructor
  · intro target N K
    let prefixBound := (Finset.range K).sup (fun j => (excess j).toNat)
    obtain ⟨n, hn, hpairs⟩ := target (max N prefixBound)
    have hlarge := (lt_excess_iff hn).2 hpairs
    have hN := le_max_left N prefixBound
    have hprefix := le_max_right N prefixBound
    refine ⟨n, ?_, by omega⟩
    by_contra! hsmall
    have hle : (excess n).toNat ≤ prefixBound :=
      Finset.le_sup (f := fun j => (excess j).toNat) (Finset.mem_range.mpr hsmall)
    omega
  · intro tails N
    obtain ⟨n, hn, h⟩ := tails N 2
    exact ⟨n, hn, (lt_excess_iff hn).1 h⟩

end A389676Barrier
