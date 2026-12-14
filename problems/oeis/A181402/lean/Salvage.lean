import Mathlib

-- Definitions copied verbatim from statements/oeis-a181402.lean.
namespace OMA.S_oeis_a181402
noncomputable def minCubes (m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ f : Fin k → ℕ, (∀ i, 0 < f i) ∧ ∑ i, (f i) ^ 3 = m}

noncomputable def a (n : ℕ) : ℕ :=
  {m : ℕ | 0 < m ∧ m < 10 ^ n ∧ minCubes m = 7}.ncard
end OMA.S_oeis_a181402

namespace OMA.A181402Barrier
open OMA.S_oeis_a181402

-- Adapted cardinality argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/reductions/oeis-a181402.R1.lean#L207-L232 (via LTS Wiki)
theorem no_seven_above_10000
    (h : ∀ n : ℕ, 1 ≤ n →
      a n = if n = 1 then 1 else if n = 2 then 10 else if n = 3 then 73 else 121)
    (m : ℕ) (hm : 10000 ≤ m) : minCubes m ≠ 7 := by
  intro hc
  let A : Set ℕ := {i | 0 < i ∧ i < 10^4 ∧ minCubes i = 7}
  let B : Set ℕ := {i | 0 < i ∧ i < 10^(m + 4) ∧ minCubes i = 7}
  have hpow : 10^4 ≤ 10^(m + 4) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hmB : m ∈ B := by
    refine ⟨by omega, ?_, hc⟩
    have h0 : m + 4 < 10^(m + 4) := Nat.lt_pow_self (by decide)
    omega
  have hsub : A ⊆ B := fun _ ⟨hp, hi, hv⟩ => ⟨hp, hi.trans_le hpow, hv⟩
  have hss : A ⊂ B := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro he
    have hlt : m < 10^4 := (show m ∈ A from he.symm ▸ hmB).2.1
    omega
  have ha : A.ncard = 121 := by
    change a 4 = 121
    simpa using h 4 (by decide)
  have hb : B.ncard = 121 := by
    change a (m + 4) = 121
    simpa [show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega,
      show m + 4 ≠ 3 by omega] using h (m + 4) (by omega)
  have hf : B.Finite := (Set.finite_lt_nat _).subset fun _ hi => hi.2.1
  have hlt := Set.ncard_lt_ncard hss hf
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/reductions/oeis-a181402.R1.lean#L7-L12 (via LTS Wiki)
theorem min_le_iff (m k : ℕ) :
    minCubes m ≤ k ↔ ∃ j ≤ k, ∃ f : Fin j → ℕ, (∀ i, 0 < f i) ∧ ∑ i, f i ^ 3 = m := by
  let S := {j : ℕ | ∃ f : Fin j → ℕ, (∀ i, 0 < f i) ∧ ∑ i, f i ^ 3 = m}
  have hm : m ∈ S := ⟨fun _ => 1, by simp, by simp⟩
  exact ⟨fun h => ⟨minCubes m, h, Nat.sInf_mem ⟨m, hm⟩⟩,
    fun ⟨_, hj, hf⟩ => (Nat.sInf_le hf).trans hj⟩

/-- The target together with the established seven-cubes bound implies
six-cube representations above the explicit threshold 10000. -/
theorem six_cubes_of_target_and_seven_cube_bound
    (h : ∀ n : ℕ, 1 ≤ n →
      a n = if n = 1 then 1 else if n = 2 then 10 else if n = 3 then 73 else 121)
    (seven : ∀ m : ℕ, 454 < m →
      ∃ k ≤ 7, ∃ f : Fin k → ℕ, (∀ i, 0 < f i) ∧ ∑ i, f i ^ 3 = m) :
    ∀ m : ℕ, 10000 ≤ m →
      ∃ k ≤ 6, ∃ f : Fin k → ℕ, (∀ i, 0 < f i) ∧ ∑ i, f i ^ 3 = m := by
  intro m hm
  have hle : minCubes m ≤ 7 := (min_le_iff m 7).mpr (seven m (by omega))
  have hne := no_seven_above_10000 h m hm
  exact (min_le_iff m 6).mp (by omega)

end OMA.A181402Barrier
