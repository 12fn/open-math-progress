import OMAStatements.S_oeis_a211384
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.IntervalCases

namespace A211384Partial
open OMA.S_oeis_a211384

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1751c502e584d17e6c0bd53a6de6c57fe607e006/reductions/oeis-a211384.R1.H1.R1.lean#L15 (via LTS Wiki)
private theorem table_size (s : ℕ) : (terms s).size = s + 3 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1751c502e584d17e6c0bd53a6de6c57fe607e006/reductions/oeis-a211384.R1.H1.R1.lean#L20 (via LTS Wiki)
private theorem table_prefix {i t s : ℕ} (h : t ≤ s) (hi : i < t + 3) :
    (terms s)[i]? = (terms t)[i]? := by
  induction s, h using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    have hb : i < (terms s).size := by rw [table_size]; omega
    rw [terms, Array.getElem?_push_lt hb]
    simpa only [getElem?_pos (terms s) i hb] using ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1751c502e584d17e6c0bd53a6de6c57fe607e006/reductions/oeis-a211384.R1.H1.R1.lean#L29 (via LTS Wiki)
private theorem table_entry {s i : ℕ} (hi : i < s + 3) :
    (terms s)[i]? = some (a i) := by
  have hb : i < (terms (i - 2)).size := by rw [table_size]; omega
  rw [table_prefix (show i - 2 ≤ s by omega) (by omega), a, getElem?_pos (terms (i - 2)) i hb]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1751c502e584d17e6c0bd53a6de6c57fe607e006/reductions/oeis-a211384.R1.H1.R1.lean#L36 (via LTS Wiki)
/-- The array fold in the definition rounds to the next multiple of the lcm of earlier terms. -/
theorem recurrence (n : ℕ) (hn : 3 ≤ n) :
    a n = (a (n - 1) / n.properDivisors.lcm a + 1) * n.properDivisors.lcm a := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 3 := ⟨n - 3, by omega⟩
  let step := fun (acc d : ℕ) =>
    if 0 < d ∧ (s + 3) % d = 0 then Nat.lcm acc ((terms s)[d]?.getD 1) else acc
  have spec (ds : List ℕ) (acc z : ℕ) (bounded : ∀ d ∈ ds, d < s + 3) :
      ds.foldl step acc ∣ z ↔ acc ∣ z ∧
        ∀ d ∈ ds, d ∈ (s + 3).properDivisors → a d ∣ z := by
    induction ds generalizing acc with
    | nil => simp
    | cons d ds ih =>
      have hd := bounded d (by simp)
      have ht : ∀ e ∈ ds, e < s + 3 := fun e he => bounded e (by simp [he])
      rw [List.foldl_cons, ih _ ht]
      by_cases hm : d ∈ (s + 3).properDivisors
      · have hp := Nat.pos_of_mem_properDivisors hm
        have hmod := Nat.mod_eq_zero_of_dvd (Nat.mem_properDivisors.mp hm).1
        simp [step, hp, hmod, table_entry hd, Nat.lcm_dvd_iff, (Nat.mem_properDivisors.mp hm).1, hd, and_assoc]
      · have hskip : ¬ (0 < d ∧ (s + 3) % d = 0) :=
          fun h => hm (Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.2, hd⟩)
        have hnd : ¬ d ∣ s + 3 := fun h => hm (Nat.mem_properDivisors.mpr ⟨h, hd⟩)
        simp [step, hskip, hnd]
  have eqv (z : ℕ) : (List.range (s + 3)).foldl step 1 ∣ z ↔
      (s + 3).properDivisors.lcm a ∣ z := by
    rw [spec _ _ _ (fun _ => List.mem_range.mp), Finset.lcm_dvd_iff]
    simp only [one_dvd, true_and, List.mem_range]
    exact ⟨fun h d hd => h d (Nat.mem_properDivisors.mp hd).2 hd, fun h d _ => h d⟩
  have hlcm := Nat.dvd_antisymm ((eqv _).mpr dvd_rfl) ((eqv _).mp dvd_rfl)
  have hp : (terms s)[s + 3 - 1]? = some (a (s + 3 - 1)) := table_entry (by omega)
  conv_lhs => rw [a, show s + 3 - 2 = s + 1 by omega, terms]
  change (((terms s).push ((_ / (List.range (s + 3)).foldl step 1 + 1) * _))[s + 3]?).getD 0 = _
  rw [hlcm, hp]
  simp only [Option.getD_some]
  rw [← table_size s, Array.getElem?_push_size]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1751c502e584d17e6c0bd53a6de6c57fe607e006/reductions/oeis-a211384.R1.H1.R1.lean#L80 (via LTS Wiki)
/-- Divisibility of positive indices is inherited by the sequence terms. -/
theorem term_dvd {d n : ℕ} (hd : d ∣ n) : a d ∣ a n := by
  by_cases hn : 3 ≤ n
  · have hle := Nat.le_of_dvd (by omega : 0 < n) hd
    rcases Nat.lt_or_ge d n with h | h
    · have hm := Finset.dvd_lcm (f := a) (Nat.mem_properDivisors.mpr ⟨hd, h⟩)
      rw [recurrence n hn]
      exact dvd_trans hm (dvd_mul_left _ _)
    · have heq : d = n := by omega
      simp [heq]
  · obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · exact dvd_zero _
    · simp [Nat.eq_one_of_dvd_one hd]
    · rcases (Nat.dvd_prime Nat.prime_two).mp hd with hd | hd <;> subst d <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1751c502e584d17e6c0bd53a6de6c57fe607e006/reductions/oeis-a211384.R1.H1.R1.lean#L98 (via LTS Wiki)
private theorem unit_iff_lcm {n : ℕ} (hn : 3 ≤ n) :
    a n = a (n - 1) + 1 ↔ n.properDivisors.lcm a ∣ a (n - 1) + 1 := by
  conv_lhs => rw [recurrence n hn]
  constructor
  · intro h
    rw [← h]
    exact dvd_mul_left _ _
  · intro h
    rw [← Nat.succ_div_of_dvd h, Nat.div_mul_cancel h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1751c502e584d17e6c0bd53a6de6c57fe607e006/reductions/oeis-a211384.R1.H1.R1.lean#L119 (via LTS Wiki)
/-- At a prime power the largest proper divisor alone gives the exact lcm. -/
theorem prime_power_lcm {p k : ℕ} (hp : p.Prime) :
    (p ^ (k + 1)).properDivisors.lcm a = a (p ^ k) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro d hd
    obtain ⟨j, hj, rfl⟩ := (Nat.mem_properDivisors_prime_pow hp _).mp hd
    exact term_dvd (pow_dvd_pow p (by omega : j ≤ k))
  · exact Finset.dvd_lcm ((Nat.mem_properDivisors_prime_pow hp _).mpr ⟨k, Nat.lt_succ_self k, rfl⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1751c502e584d17e6c0bd53a6de6c57fe607e006/reductions/oeis-a211384.R1.H1.R1.lean#L127 (via LTS Wiki)
theorem unit_iff_prime_power {p k : ℕ} (hp : p.Prime) (hn : 3 ≤ p ^ (k + 1)) :
    a (p ^ (k + 1)) = a (p ^ (k + 1) - 1) + 1 ↔
      a (p ^ k) ∣ a (p ^ (k + 1) - 1) + 1 := by
  rw [unit_iff_lcm hn, prime_power_lcm hp]

end A211384Partial
