/-
Small lemmas used by the generated chain files: a Bool checker for goodness (Definition 7.1) and the
extension of a range by one element.
-/
import Cup.StepThm

namespace Cup

/-- Checker for Definition 7.1, in natural-number arithmetic: `4 l ≤ v + 16` and
`4996 |n| ≤ 20000 n_j ≤ 5004 |n|` for every `j`. -/
def goodB (v l : ℕ) (n : V4) : Bool :=
  decide (4 * l ≤ v + 16) &&
    [n.n0, n.n1, n.n2, n.n3].all fun x =>
      decide (20000 * x ≤ 5004 * (n.n0 + n.n1 + n.n2 + n.n3)) &&
        decide (4996 * (n.n0 + n.n1 + n.n2 + n.n3) ≤ 20000 * x)

theorem goodB_sound {v l : ℕ} {n : V4} (h : goodB v l n = true) : Good v l n := by
  simp only [goodB, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨h0, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := h
  refine ⟨h0, ?_⟩
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, V4.get]
  rcases hk' with rfl | rfl | rfl | rfl <;> simp only [V4.get]
  · rcases abs_cases (4 * (n.n0 : ℤ) - ((n.n0 : ℤ) + n.n1 + n.n2 + n.n3)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
  · rcases abs_cases (4 * (n.n1 : ℤ) - ((n.n0 : ℤ) + n.n1 + n.n2 + n.n3)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
  · rcases abs_cases (4 * (n.n2 : ℤ) - ((n.n0 : ℤ) + n.n1 + n.n2 + n.n3)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
  · rcases abs_cases (4 * (n.n3 : ℤ) - ((n.n0 : ℤ) + n.n1 + n.n2 + n.n3)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega

theorem rangeNil {P : ℕ → Prop} (a : ℕ) : ∀ h, a ≤ h → h < a → P h :=
  fun _ h1 h2 => absurd h2 (by omega)

theorem rangeSucc {P : ℕ → Prop} {a k : ℕ} (hk : P k) (hprev : ∀ h, a ≤ h → h < k → P h) :
    ∀ h, a ≤ h → h < k + 1 → P h := by
  intro h h1 h2
  by_cases e : h = k
  · subst e; exact hk
  · exact hprev h h1 (by omega)

end Cup
