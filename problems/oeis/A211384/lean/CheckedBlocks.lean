import Blocks

namespace A211384Partial
open OMA.S_oeis_a211384

def numericalClaim (f : ℕ → ℕ) (i : ℕ) : Prop :=
  1 < i → ¬(2 ≤ i ∧ i.minFac = i) → (f i = f (i-1)+1 ↔ i=10 ∨ i=25)

instance (f : ℕ → ℕ) (i : ℕ) : Decidable (numericalClaim f i) := by
  unfold numericalClaim
  infer_instance

def verifiedRows (f : ℕ → ℕ) (stop : ℕ) : Prop :=
  ∀ i < stop, f i = valueFrom f i ∧ numericalClaim f i

def verifyBlock (f : ℕ → ℕ) (start len : ℕ) : Bool :=
  (List.range len).all (fun j => let i := start+j
    f i == valueFrom f i && decide (numericalClaim f i))

theorem verified_zero (f : ℕ → ℕ) : verifiedRows f 0 := by intro i h; omega

theorem verified_extend {f : ℕ → ℕ} {start len : ℕ} (prev : verifiedRows f start)
    (h : verifyBlock f start len = true) : verifiedRows f (start+len) := by
  intro i hi
  by_cases hb : i < start
  · exact prev i hb
  · obtain ⟨j, rfl⟩ : ∃ j, i=start+j := ⟨i-start, by omega⟩
    have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h j (List.mem_range.mpr (by omega)))
    exact ⟨beq_iff_eq.mp hh.1, of_decide_eq_true hh.2⟩

theorem verified_values {f : ℕ → ℕ} {s i : ℕ} (hv : verifiedRows f s) (hi : i < s) :
    f i = a i := rows_sound (fun j hj => (hv j hj).1) hi

theorem verified_classification {f : ℕ → ℕ} {s n : ℕ} (hv : verifiedRows f s) (hs : n < s)
    (hn : 1 < n) (hc : ¬ n.Prime) : a n = a (n-1)+1 ↔ n=10 ∨ n=25 := by
  rw [← verified_values hv hs, ← verified_values hv (show n-1<s by omega)]
  exact (hv n hs).2 hn fun hp => hc (Nat.prime_def_minFac.mpr hp)

end A211384Partial
