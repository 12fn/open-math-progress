import Grid

namespace Princes

private abbrev Cell (N : ℕ) := Fin 2 × Fin N

private def hits {N : ℕ} (p : Option (Cell N)) (l : ℕ) (w : Cell N) : Bool :=
  match p with
  | none => false
  | some v => Nat.dist v.1.val w.1.val + Nat.dist v.2.val w.2.val == l

private theorem two :
    ∀ a b : Option (Cell 2), ¬ ∀ w, hits a 1 w || hits b 2 w := by
  decide +kernel

-- Even allowing coincidences between the two pairs of labels does not suffice.
set_option maxHeartbeats 4000000 in
private theorem four :
    ∀ a b c d : Option (Cell 4), (a = none ∨ a ≠ b) → (c = none ∨ c ≠ d) →
      ¬ ∀ w, hits a 1 w || hits b 2 w || hits c 3 w || hits d 4 w := by
  decide +kernel

/-- Invert a labelling, recording unused labels as empty positions. -/
private lemma positions {N : ℕ} (h : Solvable N 2) :
    ∃ f : ℕ → Option (Cell N),
      (∀ i j, i ≠ j → f i = none ∨ f i ≠ f j) ∧
      ∀ w, ∃ i, 1 ≤ i ∧ i ≤ N ∧ hits (f i) i w := by
  classical
  obtain ⟨S, L, inj, bounds, cov⟩ := h
  let f (i : ℕ) := if h : ∃ v ∈ S, L v = i then some h.choose else none
  have spec (i) (v) (h : f i = some v) : L v = i := by
    unfold f at h
    split at h
    · rename_i hv
      rw [← Option.some.inj h]
      exact hv.choose_spec.2
    · contradiction
  refine ⟨f, ?_, ?_⟩
  · intro i j ne
    cases hi : f i with
    | none => exact Or.inl rfl
    | some v =>
      exact Or.inr fun he => ne ((spec i v hi).symm.trans (spec j v he.symm))
  · intro w
    obtain ⟨v, hv, he⟩ := cov w
    have b := bounds v hv
    refine ⟨L v, b.1, by omega, ?_⟩
    have h : ∃ u ∈ S, L u = L v := ⟨v, hv, rfl⟩
    have eq : h.choose = v := inj h.choose_spec.1 hv h.choose_spec.2
    rw [grid_dist] at he
    simp only [f, dif_pos h, eq, hits, beq_iff_eq, he]

theorem no_two : ¬ Solvable 2 2 := by
  intro h
  obtain ⟨f, _, cov⟩ := positions h
  apply two (f 1) (f 2)
  intro w
  obtain ⟨i, lo, hi, hit⟩ := cov w
  have : i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl <;> simp [hit]

theorem no_four : ¬ Solvable 4 2 := by
  intro h
  obtain ⟨f, sep, cov⟩ := positions h
  apply four (f 1) (f 2) (f 3) (f 4) (sep 1 2 (by decide)) (sep 3 4 (by decide))
  intro w
  obtain ⟨i, lo, hi, hit⟩ := cov w
  have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [hit]

end Princes
