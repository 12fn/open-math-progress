import Mathlib

/-! Salvage for OEIS A245621. The definitions are copied verbatim from the statement file
(`OMA.S_oeis_a245621`) so that this file checks on its own. The forward direction (no cube value
of `7 j^3 + 12 j^2 + 8 j + 2` implies the three claims) is the merged reduction
`reductions/oeis-a245621.R1.lean`; below is the converse, so the target is equivalent to that
Diophantine statement, together with two small facts about it. -/

namespace OMA.S_oeis_a245621
noncomputable def nextTerm (previous : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ previous ∧ ∃ k : ℕ, previous.sum + m = (previous.length + 1) * k ^ 3}
noncomputable def history : ℕ → List ℕ
  | 0 => []
  | n + 1 => let previous := history n; nextTerm previous :: previous
noncomputable def a (n : ℕ) : ℕ := (history n).headD 0
end OMA.S_oeis_a245621

namespace GreedyCubeConverse
open OMA.S_oeis_a245621

/-- The candidate set of `nextTerm` is never empty. -/
theorem cand_nonempty (l : List ℕ) :
    ∃ m, m ∉ l ∧ ∃ k : ℕ, l.sum + m = (l.length + 1) * k ^ 3 := by
  set k := 2 * l.sum + 1 with hk
  have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k
  have h2 : k ^ 3 ≤ (l.length + 1) * k ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨(l.length + 1) * k ^ 3 - l.sum, ?_, k, by omega⟩
  intro hm
  have := List.le_sum_of_mem hm
  omega

/-- The greedy term is unused. -/
theorem nextTerm_not_mem (l : List ℕ) : nextTerm l ∉ l :=
  (Nat.sInf_mem (s := {m : ℕ | m ∉ l ∧ ∃ k : ℕ, l.sum + m = (l.length + 1) * k ^ 3})
    (cand_nonempty l)).1

theorem history_succ (n : ℕ) : history (n + 1) = nextTerm (history n) :: history n := rfl

theorem a_succ (n : ℕ) : a (n + 1) = nextTerm (history n) := rfl

theorem a_mem (i m : ℕ) (h : i < m) : a (i + 1) ∈ history m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [history_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact List.mem_cons_of_mem _ (ih h)
    · rw [a_succ]; exact List.mem_cons_self

/-- Distinct positive indices carry distinct terms. -/
theorem a_ne {i j : ℕ} (hi : 0 < i) (hij : i < j) : a i ≠ a j := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  intro h
  have hm := a_mem i j (by omega)
  rw [h, a_succ] at hm
  exact nextTerm_not_mem _ hm

theorem a_inj {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h (a_ne hi h')
  · exact h'
  · exact absurd h.symm (a_ne hj h')

/-- The two closed forms force the cubic to avoid cubes: the Diophantine statement is
necessary, not only sufficient. -/
theorem no_cube_of_formulas
    (hodd : ∀ n : ℕ, a (2 * n + 1) = n ^ 3)
    (heven : ∀ n : ℕ, 0 < n →
      (a (2 * n) : ℤ) = 7 * (n : ℤ) ^ 3 - 9 * (n : ℤ) ^ 2 + 5 * (n : ℤ) - 1)
    (j k : ℕ) : 7 * j ^ 3 + 12 * j ^ 2 + 8 * j + 2 ≠ k ^ 3 := by
  intro h
  have he := heven (j + 1) (by omega)
  have he' : (a (2 * (j + 1)) : ℤ) = ((7 * j ^ 3 + 12 * j ^ 2 + 8 * j + 2 : ℕ) : ℤ) := by
    rw [he]; push_cast; ring
  have he'' : a (2 * (j + 1)) = k ^ 3 := by rw [← h]; exact_mod_cast he'
  have := a_inj (by omega) (by omega) (he''.trans (hodd k).symm)
  omega

/-- For every modulus the cubic is a cube modulo `M` at some natural `j` (the integral
point `(j, k) = (-1, -1)`), so no congruence argument alone can exclude cubes. -/
theorem no_congruence_obstruction (M : ℕ) (hM : 0 < M) :
    ∃ j k : ℕ, 7 * j ^ 3 + 12 * j ^ 2 + 8 * j + 2 ≡ k ^ 3 [MOD M] := by
  refine ⟨M - 1, M - 1, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  apply (Nat.modEq_iff_dvd).mpr
  refine ⟨-(6 * (m : ℤ) ^ 2 + 6 * m + 2), ?_⟩
  push_cast
  ring

/-- Any solution has `j` and `k` odd. -/
theorem parity (j k : ℕ) (h : 7 * j ^ 3 + 12 * j ^ 2 + 8 * j + 2 = k ^ 3) :
    j % 2 = 1 ∧ k % 2 = 1 := by
  have h' : 7 * (j : ZMod 8) ^ 3 + 12 * (j : ZMod 8) ^ 2 + 8 * (j : ZMod 8) + 2 = (k : ZMod 8) ^ 3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 8) h
  have key : ∀ x y : ZMod 8, 7 * x ^ 3 + 12 * x ^ 2 + 8 * x + 2 = y ^ 3 →
      x.val % 2 = 1 ∧ y.val % 2 = 1 := by decide
  have := key _ _ h'
  simp only [ZMod.val_natCast] at this
  omega

end GreedyCubeConverse
